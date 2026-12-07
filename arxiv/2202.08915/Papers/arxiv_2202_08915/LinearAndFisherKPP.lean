module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott W McCue, Bronwyn H Bradshaw-Hajek,
   Matthew J Simpson, "Exact time-dependent solutions of a Fisher-KPP-like equation obtained
   with nonclassical symmetry analysis", arXiv:2202.08915 (v1),
   https://arxiv.org/abs/2202.08915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselIntegral
public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import Papers.arxiv_2202_08915.Defs

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Papers.arxiv_2202_08915.Asymptotics
import Papers.arxiv_2202_08915.DiskComparisonHelpers
import Papers.arxiv_2202_08915.FisherKPPLateTimeHelpers
import Papers.arxiv_2202_08915.LateTimeHelpers
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Linear Problem, Fisher-KPP Threshold, and 2D Disk Extinction (`arxiv-2202.08915`)

Formalizes the linear comparison problem (`(10)`–`(13)`, lines 123–142), the critical
domain-length threshold `L = π / 2`, the 1D Fisher-KPP decay and late-time fundamental-mode
asymptotic (`(15)`–`(18)`, `(19)`, lines 185–209), and the 2D radially symmetric Bessel extinction
threshold `L < λ / √(1 + β)` (line 217) of `McCue__arXiv2020.tex`.

## Main declarations

* `Papers.arxiv_2202_08915.linearMode_satisfies_pde`,
  `Papers.arxiv_2202_08915.deriv_linearMode_zero`,
  `Papers.arxiv_2202_08915.linearMode_right_boundary`,
  `Papers.arxiv_2202_08915.linearCombo_satisfies_pde`,
  `Papers.arxiv_2202_08915.linearMode_proj_eq`
* `Papers.arxiv_2202_08915.linear_mode_zero_unbounded_of_gt_pi_div_two`,
  `Papers.arxiv_2202_08915.wirtinger_dirichlet_interval`,
  `Papers.arxiv_2202_08915.linear_l2_decay_of_lt_pi_div_two`,
  `Papers.arxiv_2202_08915.linear_h1_decay_of_lt_pi_div_two`,
  `Papers.arxiv_2202_08915.linear_combo_latetime_asymptotic`,
  `Papers.arxiv_2202_08915.linear_latetime_asymptotic`,
  `Papers.arxiv_2202_08915.tendsto_linear_div_latetime_atTop`
* `Papers.arxiv_2202_08915.exactSolution_latetime_asymptotic`,
  `Papers.arxiv_2202_08915.tendsto_exactSolution_div_latetime_atTop`,
  `Papers.arxiv_2202_08915.fisherKPP_l2_decay_of_lt_pi_div_two`,
  `Papers.arxiv_2202_08915.fisherKPP_fundamental_mode_limit`,
  `Papers.arxiv_2202_08915.fisherKPP_h1_decay_of_lt_pi_div_two`,
  `Papers.arxiv_2202_08915.fisherKPP_eq_zero_of_initial_eq_zero`,
  `Papers.arxiv_2202_08915.fisherKPP_U1_pos_of_nontrivial`,
  `Papers.arxiv_2202_08915.fisherKPP_latetime_asymptotic`,
  `Papers.arxiv_2202_08915.tendsto_fisherKPP_div_latetime_atTop`,
  `Papers.arxiv_2202_08915.ablowitzZeppetella_satisfies_fisherKPP1D`
* `Papers.arxiv_2202_08915.diskBesselMode`,
  `Papers.arxiv_2202_08915.besselJZero_one_div_sq_sub_one_gt_iff`,
  `Papers.arxiv_2202_08915.disk_dirichlet_weighted_decay`,
  `Papers.arxiv_2202_08915.disk_nonlin_dirichlet_comparison`,
  `Papers.arxiv_2202_08915.disk_nonlin_dirichlet_weighted_decay`,
  `Papers.arxiv_2202_08915.disk_nonlin_dirichlet_extinction`

## Formalization Notes

None in the results covered by this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Real Topology

/-! ### Private analytic helpers -/

private theorem hasDerivAt_mul_const_left (c s : ℝ) : HasDerivAt (fun r : ℝ ↦ c * r) c s :=
  ((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c)

private theorem hasDerivAt_exp_mul (c s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s :=
  ((hasDerivAt_mul_const_left c s).exp).congr_deriv (by ring)

private theorem le_mul_exp_of_deriv_le {f f' : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (hf_cont : ContinuousOn f (Icc 0 t)) (hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s)
    (hf_le : ∀ s ∈ Ioo 0 t, f' s ≤ c * f s) : f t ≤ Real.exp (c * t) * f 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * f s
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hf_cont
  have hg_anti : AntitoneOn g (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hg_cont
      (f' := fun s ↦ Real.exp (-c * s) * (f' s - c * f s)) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      exact (((hasDerivAt_exp_mul (-c) s).mul (hf_deriv s hs)).congr_deriv
        (by ring)).hasDerivWithinAt
    · intro s hs; rw [interior_Icc] at hs
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hf_le s hs))
  have hle := hg_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  dsimp [g] at hle; simp only [mul_zero, Real.exp_zero, one_mul] at hle
  calc f t = Real.exp (c * t) * (Real.exp (-c * t) * f t) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (c * t) * f 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

private theorem antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_deriv : ∀ s ∈ Ioi 0, HasDerivAt f (f' s) s)
    (hf_le : ∀ s ∈ Ioi 0, f' s ≤ 0) : AntitoneOn f (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have h1 : f (t₁ + (t₂ - t₁)) ≤ Real.exp (0 * (t₂ - t₁)) * f (t₁ + 0) :=
    le_mul_exp_of_deriv_le (f := fun s ↦ f (t₁ + s)) (f' := fun s ↦ f' (t₁ + s))
      (sub_nonneg.mpr hle)
      (hf_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        mem_Ici.mpr (by linarith [mem_Ici.mp ht₁, hs.1]))
      (fun s hs ↦ ((hf_deriv (t₁ + s) (mem_Ioi.mpr (by linarith [mem_Ici.mp ht₁, hs.1]))).comp
        s ((hasDerivAt_id s).const_add t₁)).congr_deriv (mul_one _))
      (fun s hs ↦ (zero_mul (f (t₁ + s))).symm ▸
        hf_le (t₁ + s) (mem_Ioi.mpr (by linarith [mem_Ici.mp ht₁, hs.1])))
  simpa [add_sub_cancel] using h1

private theorem continuousOn_fixed_intervalIntegral {L t : ℝ} (hL : 0 ≤ L)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc 0 L ×ˢ Icc 0 t)) :
    ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..L, F x s) (Icc 0 t) :=
  intervalIntegral.continuousOn_integral_of_continuousOn hF continuousOn_const continuousOn_const
    (fun _ _ ↦ left_mem_Icc.mpr hL) (fun _ _ ↦ right_mem_Icc.mpr hL)

private theorem hasDerivAt_fixed_intervalIntegral {L t : ℝ} (hL : 0 ≤ L) {F F' : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 L ×ˢ Icc 0 t))
    (hF' : ContinuousOn (Function.uncurry F') (Icc 0 L ×ˢ Icc 0 t))
    (hderiv : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun r ↦ F x r) (F' x s) (Icc 0 t) s) :
    ∀ s₀ ∈ Ioo 0 t,
      HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..L, F x s) (∫ x in (0 : ℝ)..L, F' x s₀) s₀ := by
  intro s₀ hs₀
  have hdw := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF hF' hderiv
    (Ioo_subset_Icc_self hs₀) (Eventually.of_forall fun _ ↦ left_mem_Icc.mpr hL)
    (Eventually.of_forall fun _ ↦ right_mem_Icc.mpr hL)
    (hasDerivWithinAt_const s₀ (Icc 0 t) 0) (hasDerivWithinAt_const s₀ (Icc 0 t) L)
  exact (hdw.congr_deriv (by ring)).hasDerivAt (Icc_mem_nhds hs₀.1 hs₀.2)

private theorem ibp_zero_right {L : ℝ} (hL : 0 ≤ L) {f f' g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hdf : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) (hdg : ∀ x ∈ Ioo 0 L, HasDerivAt g (g' x) x)
    (hf' : ContinuousOn f' (Icc 0 L)) (hg' : ContinuousOn g' (Icc 0 L))
    (h0 : f 0 * g 0 = 0) (hL_eq : f L * g L = 0) :
    ∫ x in (0 : ℝ)..L, f x * g' x = -∫ x in (0 : ℝ)..L, f' x * g x := by
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f) (u' := f') (v := g) (v' := g') (a := 0) (b := L)
    (by rw [uIcc_of_le hL]; exact hf) (by rw [uIcc_of_le hL]; exact hg)
    (by simpa [min_eq_left hL, max_eq_right hL] using hdf)
    (by simpa [min_eq_left hL, max_eq_right hL] using hdg)
    (hf'.intervalIntegrable_of_Icc hL) (hg'.intervalIntegrable_of_Icc hL)
  rw [h0, hL_eq, sub_zero] at h1; linarith

private theorem intervalIntegral_cauchy_schwarz_sq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2 := by
  set A : ℝ := ∫ x in a..b, g x ^ 2; set B : ℝ := ∫ x in a..b, f x * g x
  set C : ℝ := ∫ x in a..b, f x ^ 2
  have hA_nonneg : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (g x)
  have hf2 := (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hg2 := (hg.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hfg := (hf.mul hg).intervalIntegrable_of_Icc (μ := volume) hab
  have hquad : ∀ r : ℝ, 0 ≤ C + 2 * r * B + r ^ 2 * A := fun r ↦ by
    have hnonneg : 0 ≤ ∫ x in a..b, (f x + r * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hcongr : ∫ x in a..b, (f x + r * g x) ^ 2 =
        ∫ x in a..b, (f x ^ 2 + (2 * r * (f x * g x) + r ^ 2 * g x ^ 2)) :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    have hadd1 := intervalIntegral.integral_add hf2
      ((hfg.const_mul (2 * r)).add (hg2.const_mul (r ^ 2)))
    have hadd2 := intervalIntegral.integral_add (hfg.const_mul (2 * r)) (hg2.const_mul (r ^ 2))
    have hcm1 := intervalIntegral.integral_const_mul (μ := volume) (a := a) (b := b)
      (2 * r) (fun x ↦ f x * g x)
    have hcm2 := intervalIntegral.integral_const_mul (μ := volume) (a := a) (b := b)
      (r ^ 2) (fun x ↦ g x ^ 2)
    dsimp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply] at hadd1 hadd2 hcm1 hcm2
    rw [hcongr, hadd1, hadd2, hcm1, hcm2] at hnonneg; dsimp [A, B, C]; linarith
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hBne; have hq := hquad (-(C + 1) / (2 * B)); rw [← hA0, mul_zero, add_zero] at hq
      have hsimp : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hBne]
      linarith
    rw [hB0, ← hA0]; simp
  · have hq := hquad (-B / A)
    have hsimp : C + 2 * (-B / A) * B + (-B / A) ^ 2 * A = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp] at hq
    calc B ^ 2 = B ^ 2 / A * A := by field_simp [hA_pos.ne']
      _ ≤ C * A := mul_le_mul_of_nonneg_right (by linarith) hA_pos.le

private theorem point_sq_le_sub_mul_tail_deriv_sq {L x : ℝ} (hx : x ∈ Icc 0 L)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc 0 L))
    (hv_diff : ∀ y ∈ Ioo 0 L, DifferentiableAt ℝ v y)
    (hv'_cont : ContinuousOn (deriv v) (Icc 0 L)) (hvL : v L = 0) :
    v x ^ 2 ≤ (L - x) * ∫ y in x..L, deriv v y ^ 2 := by
  have hftc : ∫ y in x..L, deriv v y = v L - v x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      (hv_cont.mono (Icc_subset_Icc hx.1 le_rfl))
      (fun y hy ↦ (hv_diff y ⟨lt_of_le_of_lt hx.1 hy.1, hy.2⟩).hasDerivAt)
      ((hv'_cont.mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2)
  rw [hvL, zero_sub] at hftc
  have hcs := intervalIntegral_cauchy_schwarz_sq hx.2 (f := fun _ ↦ (1 : ℝ)) (g := deriv v)
    continuousOn_const (hv'_cont.mono (Icc_subset_Icc hx.1 le_rfl))
  have hvx_sq : v x ^ 2 = (∫ y in x..L, 1 * deriv v y) ^ 2 := by simp only [one_mul, hftc, neg_sq]
  have hint1 : (∫ _y in x..L, (1 : ℝ) ^ 2 ∂volume) = L - x := by
    rw [intervalIntegral.integral_const, smul_eq_mul, one_pow, mul_one]
  rw [hvx_sq, ← hint1]; exact hcs

private def eigenFreq (L : ℝ) (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) * Real.pi / (2 * L)

private theorem eigenFreq_mul_eq (L : ℝ) (n : ℕ) (x : ℝ) :
    eigenFreq L n * x = (2 * (n : ℝ) + 1) * Real.pi * x / (2 * L) := by dsimp [eigenFreq]; ring

private theorem cos_eigenFreq_right {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    Real.cos (eigenFreq L n * L) = 0 := by
  have h1 : eigenFreq L n * L = (n : ℝ) * Real.pi + Real.pi / 2 := by
    dsimp [eigenFreq]; field_simp [hL]
  rw [h1, Real.cos_add_pi_div_two]; simp

private theorem hasDerivAt_cos_eigenFreq (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (eigenFreq L n * y))
      (-eigenFreq L n * Real.sin (eigenFreq L n * x)) x :=
  ((hasDerivAt_mul_const_left (eigenFreq L n) x).cos).congr_deriv (by ring)

private theorem hasDerivAt_sin_eigenFreq (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -eigenFreq L n * Real.sin (eigenFreq L n * y))
      (-(eigenFreq L n) ^ 2 * Real.cos (eigenFreq L n * x)) x :=
  (((hasDerivAt_mul_const_left (eigenFreq L n) x).sin).const_mul (-eigenFreq L n)).congr_deriv
    (by ring)

private theorem cos_pi_div_two_L_bounds {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    0 ≤ Real.cos (Real.pi * x / (2 * L)) ∧ Real.cos (Real.pi * x / (2 * L)) ≤ 1 := by
  have hx0 : 0 ≤ x := hx.1
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by
    linarith [Real.pi_pos, (by positivity : 0 ≤ Real.pi * x / (2 * L))], by
    calc Real.pi * x / (2 * L) ≤ Real.pi * L / (2 * L) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le) (by positivity)
      _ = Real.pi / 2 := by field_simp [hL.ne']⟩, Real.cos_le_one _⟩

private theorem ibp_second_deriv_cos_eigenFreq {L : ℝ} (hL : 0 < L) (n : ℕ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 L)) (hv' : ContinuousOn (deriv v) (Icc 0 L))
    (hv'' : ContinuousOn (deriv (deriv v)) (Icc 0 L))
    (hd1 : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ v x)
    (hd2 : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv v) x)
    (hbc0 : deriv v 0 = 0) (hbcL : v L = 0) :
    ∫ x in (0 : ℝ)..L, deriv (deriv v) x * Real.cos (eigenFreq L n * x) =
      -(eigenFreq L n) ^ 2 * ∫ x in (0 : ℝ)..L, v x * Real.cos (eigenFreq L n * x) := by
  set k : ℝ := eigenFreq L n
  have hcos_c : Continuous (fun x : ℝ ↦ Real.cos (k * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_c : ContinuousOn (fun x : ℝ ↦ -k * Real.sin (k * x)) (Icc 0 L) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul (-k)).continuousOn
  have h1 := ibp_zero_right hL.le hcos_c.continuousOn hv'
    (fun x _ ↦ hasDerivAt_cos_eigenFreq L n x) (fun x hx ↦ (hd2 x hx).hasDerivAt)
    hsin_c hv'' (by rw [hbc0, mul_zero])
    (by dsimp [k]; rw [cos_eigenFreq_right hL.ne' n, zero_mul])
  have h2 := ibp_zero_right hL.le hsin_c hv
    (fun x _ ↦ hasDerivAt_sin_eigenFreq L n x) (fun x hx ↦ (hd1 x hx).hasDerivAt)
    (hcos_c.const_mul (-k ^ 2)).continuousOn hv'
    (by simp) (by rw [hbcL, mul_zero])
  have hcongr : ∫ x in (0 : ℝ)..L, (-k ^ 2 * Real.cos (k * x)) * v x =
      -k ^ 2 * ∫ x in (0 : ℝ)..L, v x * Real.cos (k * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hcomm : ∫ x in (0 : ℝ)..L, deriv (deriv v) x * Real.cos (k * x) =
      ∫ x in (0 : ℝ)..L, Real.cos (k * x) * deriv (deriv v) x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  dsimp [k] at h1 h2 hcongr hcomm ⊢; linarith

private theorem l2_decay_of_sublinear_lt_pi_div_two {L t : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    (ht : 0 ≤ t) {u : ℝ → ℝ → ℝ}
    (hu_dt : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (fun r ↦ u x r) s)
    (hu_dx : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (fun y ↦ u y s) x)
    (hu_dxx : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (deriv (fun y ↦ u y s)) x)
    (hu_sub : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t,
      2 * u x s * deriv (fun r ↦ u x r) s ≤
        2 * (u x s * deriv (deriv (fun y ↦ u y s)) x) + 2 * u x s ^ 2)
    (hu_bc0 : ∀ s ∈ Icc 0 t, deriv (fun y ↦ u y s) 0 = 0)
    (hu_bcL : ∀ s ∈ Icc 0 t, u L s = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Icc 0 t))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Icc 0 t))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Icc 0 t))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ u p.1 r) p.2) (Icc 0 L ×ˢ Icc 0 t))
    (hwirt_fn : ∀ s ∈ Icc 0 t, ∫ x in (0 : ℝ)..L, u x s ^ 2 ≤
      (2 * L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y s) x ^ 2) :
    0 < Real.pi ^ 2 / (4 * L ^ 2) - 1 ∧
    ∫ x in (0 : ℝ)..L, u x t ^ 2 ≤
      Real.exp (-2 * (Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) * ∫ x in (0 : ℝ)..L, u x 0 ^ 2 := by
  have hlam_pos : 0 < Real.pi ^ 2 / (4 * L ^ 2) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  refine ⟨hlam_pos, ?_⟩
  set E : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..L, u x s ^ 2
  set E' : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..L, 2 * u x s * deriv (fun r ↦ u x r) s
  have hu2_cont : ContinuousOn (Function.uncurry fun x s ↦ u x s ^ 2) (Icc 0 L ×ˢ Icc 0 t) :=
    hu_cont.pow 2
  have hut2_cont : ContinuousOn
      (Function.uncurry fun x s ↦ 2 * u x s * deriv (fun r ↦ u x r) s) (Icc 0 L ×ˢ Icc 0 t) :=
    (continuousOn_const.mul hu_cont).mul hut_cont
  refine le_mul_exp_of_deriv_le ht (continuousOn_fixed_intervalIntegral hL0.le hu2_cont)
    (hasDerivAt_fixed_intervalIntegral (F := fun x s ↦ u x s ^ 2)
      (F' := fun x s ↦ 2 * u x s * deriv (fun r ↦ u x r) s) hL0.le hu2_cont hut2_cont
      fun x hx r hr ↦
        (((hu_dt x hx r hr).hasDerivAt).pow 2).congr_deriv (by ring) |>.hasDerivWithinAt) ?_
  intro s hs; have hs_mem : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
  have hu_slice := intervalIntegral.continuousOn_slice_left hu_cont hs_mem
  have hux_slice := intervalIntegral.continuousOn_slice_left
    (F := fun x r ↦ deriv (fun y ↦ u y r) x) hux_cont hs_mem
  have huxx_slice := intervalIntegral.continuousOn_slice_left
    (F := fun x r ↦ deriv (deriv (fun y ↦ u y r)) x) huxx_cont hs_mem
  have hut_slice := intervalIntegral.continuousOn_slice_left
    (F := fun x r ↦ deriv (fun q ↦ u x q) r) hut_cont hs_mem
  have hibp : ∫ x in (0 : ℝ)..L, u x s * deriv (deriv (fun y ↦ u y s)) x =
      -∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y s) x ^ 2 := by
    simpa [sq] using ibp_zero_right hL0.le hu_slice hux_slice
      (fun x hx ↦ (hu_dx x (Ioo_subset_Icc_self hx) s hs_mem).hasDerivAt)
      (fun x hx ↦ (hu_dxx x (Ioo_subset_Icc_self hx) s hs_mem).hasDerivAt)
      hux_slice huxx_slice (by rw [hu_bc0 s hs_mem, mul_zero]) (by rw [hu_bcL s hs_mem, zero_mul])
  have hi0 : IntervalIntegrable (fun x ↦ 2 * u x s * deriv (fun q ↦ u x q) s) volume 0 L :=
    (((ContinuousOn.mul hu_slice hut_slice).const_mul 2).congr
      fun _ _ ↦ by dsimp; ring).intervalIntegrable_of_Icc (μ := volume) hL0.le
  have hi1 : IntervalIntegrable (fun x ↦ 2 * (u x s * deriv (deriv (fun y ↦ u y s)) x))
      volume 0 L :=
    ((ContinuousOn.mul hu_slice huxx_slice).const_mul 2).intervalIntegrable_of_Icc (μ := volume)
      hL0.le
  have hi2 : IntervalIntegrable (fun x ↦ 2 * u x s ^ 2) volume 0 L :=
    ((ContinuousOn.pow hu_slice 2).const_mul 2).intervalIntegrable_of_Icc (μ := volume) hL0.le
  have hmono : E' s ≤
      2 * (∫ x in (0 : ℝ)..L, u x s * deriv (deriv (fun y ↦ u y s)) x) + 2 * E s := by
    have hle := intervalIntegral.integral_mono_on hL0.le hi0 (hi1.add hi2)
      fun x hx ↦ hu_sub x hx s hs_mem
    rwa [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hle
  have hwirt_inv : Real.pi ^ 2 / (4 * L ^ 2) * E s ≤
      ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y s) x ^ 2 := by
    have h1 := (div_le_iff₀' (by positivity : 0 < (2 * L / Real.pi) ^ 2)).mpr (hwirt_fn s hs_mem)
    refine (le_of_eq ?_).trans h1; have hpi := Real.pi_ne_zero; field_simp [hL0.ne', hpi]; ring
  rw [hibp] at hmono; linarith

/-! ### Section 1: Linear problem (`(10)`–`(13)`, lines 123–142) -/

/-- Each separation-of-variables mode `linearMode L n` satisfies `u_t = u_xx + u`
(`(10)`). -/
theorem linearMode_satisfies_pde (L : ℝ) (n : ℕ) (x t : ℝ) :
    SatisfiesLinearGrowth1D (linearMode L n) x t := by
  rw [satisfiesLinearGrowth1D_iff]
  set k : ℝ := eigenFreq L n; set μ : ℝ := 1 - k ^ 2
  have hdef : linearMode L n = fun y s ↦ Real.exp (μ * s) * Real.cos (k * y) := by
    ext y s; rw [linearMode_apply, ← eigenFreq_mul_eq L n y]; rfl
  have hdt : HasDerivAt (fun s ↦ linearMode L n x s)
      (μ * Real.exp (μ * t) * Real.cos (k * x)) t := by
    rw [hdef]; exact ((hasDerivAt_exp_mul μ t).mul_const _).congr_deriv (by ring)
  have hdx : ∀ y : ℝ, HasDerivAt (fun z ↦ linearMode L n z t)
      (Real.exp (μ * t) * (-k * Real.sin (k * y))) y := fun y ↦ by
    rw [hdef]; exact (hasDerivAt_cos_eigenFreq L n y).const_mul (Real.exp (μ * t))
  have hdxx : HasDerivAt (deriv (fun z ↦ linearMode L n z t))
      (Real.exp (μ * t) * (-k ^ 2 * Real.cos (k * x))) x := by
    rw [show deriv (fun z ↦ linearMode L n z t) = _ from funext fun y ↦ (hdx y).deriv]
    exact (hasDerivAt_sin_eigenFreq L n x).const_mul (Real.exp (μ * t))
  refine ⟨hdt.differentiableAt, (hdx x).differentiableAt, hdxx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdxx.deriv, congr_fun₂ hdef x t]; dsimp only [μ]; ring

/-- Homogeneous Neumann boundary condition `∂_x (linearMode L n)(0, t) = 0`
(`(11)`). -/
theorem deriv_linearMode_zero (L : ℝ) (n : ℕ) (t : ℝ) :
    deriv (fun y ↦ linearMode L n y t) 0 = 0 := by
  have hfun : (fun y ↦ linearMode L n y t) =
      fun y ↦ Real.exp ((1 - eigenFreq L n ^ 2) * t) * Real.cos (eigenFreq L n * y) := by
    ext y; rw [linearMode_apply, ← eigenFreq_mul_eq L n y]; rfl
  rw [hfun, ((hasDerivAt_cos_eigenFreq L n 0).const_mul _).deriv]; simp

/-- Homogeneous Dirichlet boundary condition `linearMode L n L t = 0` (`(12)`). -/
theorem linearMode_right_boundary {L : ℝ} (hL : L ≠ 0) (n : ℕ) (t : ℝ) :
    linearMode L n L t = 0 := by
  rw [linearMode_apply, ← eigenFreq_mul_eq L n L, cos_eigenFreq_right hL n, mul_zero]

/-- Any finite superposition of modes satisfies `u_t = u_xx + u` and `(11)`–`(12)`. -/
theorem linearCombo_satisfies_pde {L : ℝ} (hL : L ≠ 0) (N : ℕ) (A : ℕ → ℝ) (x t : ℝ) :
    SatisfiesLinearGrowth1D (fun y s ↦ ∑ k ∈ Finset.range N, A k * linearMode L k y s) x t ∧
    deriv (fun y ↦ ∑ k ∈ Finset.range N, A k * linearMode L k y t) 0 = 0 ∧
    (∑ k ∈ Finset.range N, A k * linearMode L k L t) = 0 := by
  have hm : ∀ k y s, DifferentiableAt ℝ (fun r ↦ linearMode L k y r) s ∧
      DifferentiableAt ℝ (fun z ↦ linearMode L k z s) y ∧
      DifferentiableAt ℝ (deriv (fun z ↦ linearMode L k z s)) y ∧
      deriv (fun r ↦ linearMode L k y r) s =
        deriv (deriv (fun z ↦ linearMode L k z s)) y + linearMode L k y s := fun k y s ↦
    (satisfiesLinearGrowth1D_iff _ _ _).mp (linearMode_satisfies_pde L k y s)
  refine ⟨?_, ?_, Finset.sum_eq_zero fun k _ ↦ by rw [linearMode_right_boundary hL, mul_zero]⟩
  · rw [satisfiesLinearGrowth1D_iff]
    have hdt := HasDerivAt.fun_sum (u := Finset.range N)
      fun k _ ↦ ((hm k x t).1.hasDerivAt).const_mul (A k)
    have hdx_pt : ∀ y, HasDerivAt (fun z ↦ ∑ k ∈ Finset.range N, A k * linearMode L k z t)
        (∑ k ∈ Finset.range N, A k * deriv (fun z ↦ linearMode L k z t) y) y :=
      fun y ↦ HasDerivAt.fun_sum fun k _ ↦ ((hm k y t).2.1.hasDerivAt).const_mul (A k)
    have hdxx : HasDerivAt (deriv (fun z ↦ ∑ k ∈ Finset.range N, A k * linearMode L k z t))
        (∑ k ∈ Finset.range N, A k * deriv (deriv (fun z ↦ linearMode L k z t)) x) x := by
      rw [show deriv (fun z ↦ ∑ k ∈ Finset.range N, A k * linearMode L k z t) = _ from
        funext fun y ↦ (hdx_pt y).deriv]
      exact HasDerivAt.fun_sum fun k _ ↦ ((hm k x t).2.2.1.hasDerivAt).const_mul (A k)
    refine ⟨hdt.differentiableAt, (hdx_pt x).differentiableAt, hdxx.differentiableAt, ?_⟩
    rw [hdt.deriv, hdxx.deriv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(hm k x t).2.2.2]; ring
  · have hdx0 := HasDerivAt.fun_sum (u := Finset.range N)
      fun k _ ↦ ((hm k 0 t).2.1.hasDerivAt).const_mul (A k)
    rw [hdx0.deriv]; exact Finset.sum_eq_zero fun k _ ↦ by rw [deriv_linearMode_zero, mul_zero]

/-- Modal Fourier-cosine projection ODE and exact exponential evolution for classical solutions
of `(10)`–`(12)` on `[0, L] × [0, t]`. -/
theorem linearMode_proj_eq {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, SatisfiesLinearGrowth1D u x s)
    (hu_bc0 : ∀ s ∈ Icc 0 t, deriv (fun y ↦ u y s) 0 = 0)
    (hu_bcL : ∀ s ∈ Icc 0 t, u L s = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Icc 0 t))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Icc 0 t))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Icc 0 t))
    (n : ℕ) :
    (2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) =
      Real.exp ((1 - ((2 * (n : ℝ) + 1) * Real.pi / (2 * L)) ^ 2) * t) *
        ((2 / L) * ∫ x in (0 : ℝ)..L,
          u x 0 * Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L))) := by
  set k : ℝ := eigenFreq L n; set μ : ℝ := 1 - k ^ 2
  set φ : ℝ → ℝ := fun x ↦ Real.cos (k * x)
  set a : ℝ → ℝ := fun s ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x s * φ x
  have hφ_cont : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hut_eq : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t,
      deriv (fun r ↦ u x r) s = deriv (deriv (fun y ↦ u y s)) x + u x s := fun x hx s hs ↦
    ((satisfiesLinearGrowth1D_iff _ _ _).mp (hu_pde x hx s hs)).2.2.2
  have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ u p.1 r) p.2)
      (Icc 0 L ×ˢ Icc 0 t) :=
    (huxx_cont.add hu_cont).congr fun p hp ↦ hut_eq p.1 hp.1 p.2 hp.2
  have hF_cont : ContinuousOn (Function.uncurry fun x s ↦ u x s * φ x) (Icc 0 L ×ˢ Icc 0 t) :=
    ContinuousOn.mul hu_cont (hφ_cont.comp continuous_fst).continuousOn
  have hFt_cont : ContinuousOn (Function.uncurry fun x s ↦ deriv (fun r ↦ u x r) s * φ x)
      (Icc 0 L ×ˢ Icc 0 t) :=
    ContinuousOn.mul hut_cont (hφ_cont.comp continuous_fst).continuousOn
  have ha_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt a (μ * a s) s := by
    intro s hs; have hs_mem : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    have hint_diff := hasDerivAt_fixed_intervalIntegral hL.le hF_cont hFt_cont
      (fun x hx r hr ↦ ((((satisfiesLinearGrowth1D_iff _ _ _).mp
        (hu_pde x hx r hr)).1.hasDerivAt).mul_const (φ x)).hasDerivWithinAt) s hs
    have hu_slice := intervalIntegral.continuousOn_slice_left hu_cont hs_mem
    have hux_slice := intervalIntegral.continuousOn_slice_left
      (F := fun x r ↦ deriv (fun y ↦ u y r) x) hux_cont hs_mem
    have huxx_slice := intervalIntegral.continuousOn_slice_left
      (F := fun x r ↦ deriv (deriv (fun y ↦ u y r)) x) huxx_cont hs_mem
    have hibp := ibp_second_deriv_cos_eigenFreq hL n hu_slice hux_slice huxx_slice
      (fun x hx ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs_mem)).2.1)
      (fun x hx ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs_mem)).2.2.1)
      (hu_bc0 s hs_mem) (hu_bcL s hs_mem)
    have hsplit : ∫ x in (0 : ℝ)..L, deriv (fun r ↦ u x r) s * φ x =
        (∫ x in (0 : ℝ)..L, deriv (deriv (fun y ↦ u y s)) x * φ x) +
          ∫ x in (0 : ℝ)..L, u x s * φ x := by
      have hi1 := (ContinuousOn.mul huxx_slice hφ_cont.continuousOn).intervalIntegrable_of_Icc
        (μ := volume) hL.le
      have hi2 := (ContinuousOn.mul hu_slice hφ_cont.continuousOn).intervalIntegrable_of_Icc
        (μ := volume) hL.le
      have hcongr : ∫ x in (0 : ℝ)..L, deriv (fun r ↦ u x r) s * φ x =
          ∫ x in (0 : ℝ)..L, (deriv (deriv (fun y ↦ u y s)) x * φ x + u x s * φ x) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hL.le] at hx; rw [hut_eq x hx s hs_mem, add_mul]
      have hadd := intervalIntegral.integral_add hi1 hi2
      dsimp only [Pi.add_apply, Pi.mul_apply] at hadd; rw [hcongr, hadd]
    refine (hint_diff.const_mul (2 / L)).congr_deriv ?_
    dsimp [a, μ]; rw [hsplit]; dsimp [φ, k] at hibp ⊢; rw [hibp]; ring
  have ha_cont : ContinuousOn a (Icc 0 t) :=
    continuousOn_const.mul (continuousOn_fixed_intervalIntegral hL.le hF_cont)
  have hle1 := le_mul_exp_of_deriv_le ht ha_cont ha_deriv fun _ _ ↦ le_rfl
  have hle2 := le_mul_exp_of_deriv_le (f := fun s ↦ -a s) ht ha_cont.neg
    (fun s hs ↦ (ha_deriv s hs).neg) fun _ _ ↦ by ring_nf; exact le_rfl
  have heq : a t = Real.exp (μ * t) * a 0 := by linarith
  have hφ_eq : ∀ x, φ x = Real.cos ((2 * (n : ℝ) + 1) * Real.pi * x / (2 * L)) :=
    fun x ↦ by dsimp [φ, k]; rw [eigenFreq_mul_eq]
  dsimp [a, μ] at heq; simp_rw [← hφ_eq]; exact heq

/-! ### Critical threshold `L = π / 2` for the linear problem -/

/-- Supercritical growth (`L > π / 2`, line 141): if `a₀(0) > 0`, then `a₀(t) → +∞`
exponentially and `u` grows without bound on `[0, L]`. -/
theorem linear_mode_zero_unbounded_of_gt_pi_div_two {L : ℝ} (hL : Real.pi / 2 < L)
    {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesLinearGrowth1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (ha0_pos : 0 < (2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (Real.pi * x / (2 * L))) :
    Tendsto (fun t ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (Real.pi * x / (2 * L)))
      atTop atTop ∧
    ∀ M : ℝ, ∃ t ≥ 0, ∃ x ∈ Icc 0 L, M < u x t := by
  have hL_pos : 0 < L := lt_trans (div_pos Real.pi_pos two_pos) hL
  set a₀ : ℝ → ℝ := fun t ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (Real.pi * x / (2 * L))
  set γ : ℝ := 1 - (Real.pi / (2 * L)) ^ 2
  have hγ_pos : 0 < γ := by
    have hrat : Real.pi / (2 * L) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hrat_pos : 0 < Real.pi / (2 * L) := by positivity
    dsimp [γ]; nlinarith
  have ha₀_eq : ∀ t ≥ 0, a₀ t = Real.exp (γ * t) * a₀ 0 := fun t ht ↦ by
    simpa [a₀, γ] using linearMode_proj_eq hL_pos ht
      (fun x hx s hs ↦ hu_pde x hx s hs.1) (fun s hs ↦ hu_bc0 s hs.1)
      (fun s hs ↦ hu_bcL s hs.1) (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
      (hux_cont.mono (prod_mono_right Icc_subset_Ici_self))
      (huxx_cont.mono (prod_mono_right Icc_subset_Ici_self)) 0
  have htend : Tendsto a₀ atTop atTop :=
    ((Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hγ_pos tendsto_id)).atTop_mul_const
      ha0_pos).congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (ha₀_eq t ht).symm)
  refine ⟨htend, fun M ↦ ?_⟩
  set B : ℝ := max M 0 + 1
  obtain ⟨t, ht_ge⟩ := (tendsto_atTop.mp htend (2 * B)).exists_forall_of_atTop
  set T : ℝ := max t 0; have hT_nonneg : 0 ≤ T := le_max_right t 0
  have haT : 2 * B ≤ a₀ T := ht_ge T (le_max_left t 0)
  by_contra! hle
  have hu_slice := hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
    fun x hx ↦ ⟨hx, hT_nonneg⟩
  have hφ_cont : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * x / (2 * L))) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (2 * L))
  have hint_le : ∫ x in (0 : ℝ)..L, u x T * Real.cos (Real.pi * x / (2 * L)) ≤
      ∫ _x in (0 : ℝ)..L, max M 0 :=
    intervalIntegral.integral_mono_on hL_pos.le
      ((ContinuousOn.mul hu_slice hφ_cont.continuousOn).intervalIntegrable_of_Icc hL_pos.le)
      intervalIntegrable_const fun x hx ↦ by
        have hcb := cos_pi_div_two_L_bounds hL_pos hx
        calc u x T * Real.cos (Real.pi * x / (2 * L))
            ≤ max M 0 * Real.cos (Real.pi * x / (2 * L)) :=
              mul_le_mul_of_nonneg_right ((hle T hT_nonneg x hx).trans (le_max_left M 0)) hcb.1
          _ ≤ max M 0 := mul_le_of_le_one_right (le_max_right M 0) hcb.2
  have haT_le : a₀ T ≤ 2 * max M 0 := by
    dsimp [a₀]
    have hconst : (∫ _x in (0 : ℝ)..L, max M 0) = L * max M 0 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc (2 / L) * ∫ x in (0 : ℝ)..L, u x T * Real.cos (Real.pi * x / (2 * L))
        ≤ (2 / L) * (L * max M 0) :=
          mul_le_mul_of_nonneg_left (hint_le.trans_eq hconst) (by positivity)
      _ = 2 * max M 0 := by field_simp [hL_pos.ne']
  dsimp [B] at haT; linarith

/-- Elementary `tan`-shift Wirtinger inequality on `[0, L]` with `v L = 0`:
`∫_0^L v(x)² dx ≤ (2 L / π)² ∫_0^L v'(x)² dx`. -/
theorem wirtinger_dirichlet_interval {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 L))
    (hv_diff : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ v x)
    (hv'_cont : ContinuousOn (deriv v) (Icc 0 L)) (hvL : v L = 0) :
    ∫ x in (0 : ℝ)..L, v x ^ 2 ≤ (2 * L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..L, deriv v x ^ 2 := by
  set α : ℝ := Real.pi / (2 * L); have hα_pos : 0 < α := by positivity
  set D : ℝ := ∫ x in (0 : ℝ)..L, deriv v x ^ 2
  have hsub_le : ∀ ε ∈ Ioo (0 : ℝ) L, α ^ 2 * (∫ x in (0 : ℝ)..(L - ε), v x ^ 2) ≤
      D + α * Real.tan (α * (L - ε)) * v (L - ε) ^ 2 := by
    intro ε hε; set b : ℝ := L - ε
    have hb_pos : 0 < b := sub_pos.mpr hε.2; have hb_lt : b < L := sub_lt_self L hε.1
    have hcos_pos : ∀ x ∈ Icc (0 : ℝ) b, 0 < Real.cos (α * x) := fun x hx ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hα_pos.le hx.1], by
        calc α * x ≤ α * b := mul_le_mul_of_nonneg_left hx.2 hα_pos.le
          _ < α * L := mul_lt_mul_of_pos_left hb_lt hα_pos
          _ = Real.pi / 2 := by dsimp [α]; field_simp [hL.ne']⟩
    have htan_cont : ContinuousOn (fun x ↦ Real.tan (α * x)) (Icc 0 b) :=
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).div
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
        fun x hx ↦ (hcos_pos x hx).ne').congr fun x _ ↦ Real.tan_eq_sin_div_cos _
    have htan_deriv : ∀ x ∈ Ioo (0 : ℝ) b,
        HasDerivAt (fun y ↦ Real.tan (α * y)) (α / Real.cos (α * x) ^ 2) x := fun x hx ↦
      ((Real.hasDerivAt_tan (hcos_pos x (Ioo_subset_Icc_self hx)).ne').comp x
        (hasDerivAt_mul_const_left α x)).congr_deriv (by ring)
    have hv_sub := hv_cont.mono (Icc_subset_Icc_right hb_lt.le)
    have hv'_sub := hv'_cont.mono (Icc_subset_Icc_right hb_lt.le)
    have hF_cont : ContinuousOn (fun x ↦ α * Real.tan (α * x) * v x ^ 2) (Icc 0 b) :=
      (continuousOn_const.mul htan_cont).mul (hv_sub.pow 2)
    have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt (fun y ↦ α * Real.tan (α * y) * v y ^ 2)
        (α ^ 2 / Real.cos (α * x) ^ 2 * v x ^ 2 +
          2 * α * Real.tan (α * x) * v x * deriv v x) x := fun x hx ↦ by
      have hdv : HasDerivAt (fun y ↦ v y ^ 2) (2 * v x * deriv v x) x :=
        (((hv_diff x ⟨hx.1, lt_trans hx.2 hb_lt⟩).hasDerivAt).pow 2).congr_deriv (by ring)
      exact (((htan_deriv x hx).const_mul α).mul hdv).congr_deriv (by ring)
    have hF'_cont : ContinuousOn (fun x ↦ α ^ 2 / Real.cos (α * x) ^ 2 * v x ^ 2 +
        2 * α * Real.tan (α * x) * v x * deriv v x) (Icc 0 b) :=
      ((continuousOn_const.div ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).pow 2).continuousOn
        fun x hx ↦ pow_ne_zero 2 (hcos_pos x hx).ne').mul (hv_sub.pow 2)).add
        (((continuousOn_const.mul htan_cont).mul hv_sub).mul hv'_sub)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb_pos.le hF_cont hF_deriv
      (hF'_cont.intervalIntegrable_of_Icc hb_pos.le)
    simp only [mul_zero, Real.tan_zero, zero_mul, sub_zero] at hftc
    have hsq_nonneg : 0 ≤ ∫ x in (0 : ℝ)..b, (deriv v x + α * Real.tan (α * x) * v x) ^ 2 :=
      intervalIntegral.integral_nonneg hb_pos.le fun x _ ↦ sq_nonneg _
    have hsq_congr : ∀ x ∈ uIcc (0 : ℝ) b, (deriv v x + α * Real.tan (α * x) * v x) ^ 2 =
        (deriv v x ^ 2 - α ^ 2 * v x ^ 2) + (α ^ 2 / Real.cos (α * x) ^ 2 * v x ^ 2 +
          2 * α * Real.tan (α * x) * v x * deriv v x) := fun x hx ↦ by
      rw [uIcc_of_le hb_pos.le] at hx; have hc0 := (hcos_pos x hx).ne'
      have hsec : 1 + Real.tan (α * x) ^ 2 = 1 / Real.cos (α * x) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hc0]; linarith [Real.sin_sq_add_cos_sq (α * x)]
      calc (deriv v x + α * Real.tan (α * x) * v x) ^ 2
          = (deriv v x ^ 2 - α ^ 2 * v x ^ 2) + (α ^ 2 * (1 + Real.tan (α * x) ^ 2) * v x ^ 2 +
              2 * α * Real.tan (α * x) * v x * deriv v x) := by ring
        _ = _ := by rw [hsec]; ring
    have hi1 := (hv'_sub.pow 2).intervalIntegrable_of_Icc (μ := volume) hb_pos.le
    have hi2 := ((hv_sub.pow 2).const_mul (α ^ 2)).intervalIntegrable_of_Icc
      (μ := volume) hb_pos.le
    have hadd := intervalIntegral.integral_add (hi1.sub hi2)
      (hF'_cont.intervalIntegrable_of_Icc (μ := volume) hb_pos.le)
    have hsub := intervalIntegral.integral_sub hi1 hi2
    have hcm := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := b)
      (α ^ 2) (fun x ↦ v x ^ 2)
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply] at hadd hsub hcm
    rw [intervalIntegral.integral_congr hsq_congr, hadd, hsub, hcm, hftc] at hsq_nonneg
    have hD_mono : ∫ x in (0 : ℝ)..b, deriv v x ^ 2 ≤ D := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (f := fun x ↦ deriv v x ^ 2)
        (a := 0) (b := b) (c := L) hi1
        (((hv'_cont.mono (Icc_subset_Icc hb_pos.le le_rfl)).pow 2).intervalIntegrable_of_Icc
          (μ := volume) hb_lt.le)
      have hrem : 0 ≤ ∫ x in b..L, deriv v x ^ 2 :=
        intervalIntegral.integral_nonneg hb_lt.le fun x _ ↦ sq_nonneg _
      dsimp [D]; linarith
    linarith
  have hsub_tend : Tendsto (fun ε : ℝ ↦ L - ε) (𝓝[>] 0) (𝓝[Icc 0 L] L) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have ht0 : Tendsto (fun ε : ℝ ↦ L - ε) (𝓝 0) (𝓝 (L - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at ht0; exact tendsto_nhdsWithin_of_tendsto_nhds ht0
    · filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
      exact ⟨(sub_pos.mpr hε.2).le, (sub_lt_self L hε.1).le⟩
  have hprim : ContinuousOn (fun b ↦ ∫ x in (0 : ℝ)..b, v x ^ 2) (Icc 0 L) :=
    intervalIntegral.continuousOn_integral_upper_of_continuousOn
      (F := fun x (_ : ℝ) ↦ v x ^ 2) (A := 0) (B := L) (t₁ := 0) (t₂ := L) (a := 0)
      ((hv_cont.pow 2).comp continuous_fst.continuousOn fun p hp ↦ hp.1)
      (left_mem_Icc.mpr hL.le) continuousOn_id fun _ hb ↦ hb
  have hlim_lhs : Tendsto (fun ε ↦ α ^ 2 * ∫ x in (0 : ℝ)..(L - ε), v x ^ 2)
      (𝓝[>] 0) (𝓝 (α ^ 2 * ∫ x in (0 : ℝ)..L, v x ^ 2)) :=
    Tendsto.const_mul (α ^ 2) ((hprim L (right_mem_Icc.mpr hL.le)).tendsto.comp hsub_tend)
  have hlim_rhs : Tendsto (fun ε ↦ D + α * Real.tan (α * (L - ε)) * v (L - ε) ^ 2)
      (𝓝[>] 0) (𝓝 D) := by
    suffices hrem : Tendsto (fun ε ↦ α * Real.tan (α * (L - ε)) * v (L - ε) ^ 2)
        (𝓝[>] 0) (𝓝 0) by simpa using tendsto_const_nhds.add hrem
    have htail_cont : ContinuousOn (fun b ↦ ∫ x in b..L, deriv v x ^ 2) (Icc 0 L) :=
      intervalIntegral.continuousOn_integral_of_continuousOn
        (F := fun x (_ : ℝ) ↦ deriv v x ^ 2) (A := 0) (B := L) (t₁ := 0) (t₂ := L)
        ((hv'_cont.pow 2).comp continuous_fst.continuousOn fun p hp ↦ hp.1)
        continuousOn_id continuousOn_const (fun _ hb ↦ hb) (fun _ _ ↦ right_mem_Icc.mpr hL.le)
    have htail_tend : Tendsto (fun ε ↦ ∫ x in (L - ε)..L, deriv v x ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        (htail_cont L (right_mem_Icc.mpr hL.le)).tendsto.comp hsub_tend
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa using htail_tend.const_mul (Real.pi ^ 2 / 4))
    filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
    have hb_mem : L - ε ∈ Icc 0 L := ⟨(sub_pos.mpr hε.2).le, (sub_lt_self L hε.1).le⟩
    have hv_sq := point_sq_le_sub_mul_tail_deriv_sq hb_mem hv_cont hv_diff hv'_cont hvL
    rw [show L - (L - ε) = ε by ring] at hv_sq
    have hangle : α * (L - ε) = Real.pi / 2 - α * ε := by dsimp [α]; field_simp [hL.ne']
    have hαε_pos : 0 < α * ε := mul_pos hα_pos hε.1
    have hαε_lt : α * ε < Real.pi / 2 := by
      calc α * ε < α * L := mul_lt_mul_of_pos_left hε.2 hα_pos
        _ = Real.pi / 2 := by dsimp [α]; field_simp [hL.ne']
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hαε_pos (by linarith [Real.pi_pos])
    have hε_pos : 0 < ε := hε.1
    have htan_abs : |α * Real.tan (α * (L - ε))| ≤ Real.pi ^ 2 / (4 * ε) := by
      rw [Real.tan_eq_sin_div_cos, hangle, Real.cos_pi_div_two_sub, abs_mul,
        abs_of_pos hα_pos, abs_div, abs_of_pos hsin_pos]
      have hden_pos : 0 < 2 / Real.pi * (α * ε) := by positivity
      calc α * (|Real.sin (Real.pi / 2 - α * ε)| / Real.sin (α * ε))
          ≤ α * (1 / (2 / Real.pi * (α * ε))) := mul_le_mul_of_nonneg_left
            (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hden_pos
              (Real.mul_le_sin hαε_pos.le hαε_lt.le)) hα_pos.le
        _ = Real.pi / (2 * ε) := by
            have hpi := Real.pi_ne_zero; field_simp [hα_pos.ne', hpi, hε_pos.ne']
        _ ≤ Real.pi ^ 2 / (4 * ε) := by
            calc Real.pi / (2 * ε) = Real.pi * 2 / (4 * ε) := by ring
              _ ≤ Real.pi * Real.pi / (4 * ε) := div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left Real.two_le_pi Real.pi_pos.le) (by positivity)
              _ = Real.pi ^ 2 / (4 * ε) := by ring
    rw [abs_mul, abs_of_nonneg (sq_nonneg (v (L - ε)))]
    calc |α * Real.tan (α * (L - ε))| * v (L - ε) ^ 2
        ≤ (Real.pi ^ 2 / (4 * ε)) * (ε * ∫ x in (L - ε)..L, deriv v x ^ 2) :=
          mul_le_mul htan_abs hv_sq (sq_nonneg _) (by positivity)
      _ = Real.pi ^ 2 / 4 * ∫ x in (L - ε)..L, deriv v x ^ 2 := by field_simp [hε_pos.ne']
  have hineq := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_of_mem (Ioo_mem_nhdsGT hL) hsub_le)
  calc ∫ x in (0 : ℝ)..L, v x ^ 2
      = (2 * L / Real.pi) ^ 2 * (α ^ 2 * ∫ x in (0 : ℝ)..L, v x ^ 2) := by
        dsimp [α]; have hpi := Real.pi_ne_zero; field_simp [hL.ne', hpi]
    _ ≤ (2 * L / Real.pi) ^ 2 * D := mul_le_mul_of_nonneg_left hineq (sq_nonneg _)

/-- Subcritical exponential `L²` decay to extinction (`0 < L < π / 2`, line 141) for
`(10)`–`(12)` at rate `2 (π² / (4 L²) - 1) > 0`. -/
theorem linear_l2_decay_of_lt_pi_div_two {L t : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    (ht : 0 ≤ t) {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, SatisfiesLinearGrowth1D u x s)
    (hu_bc0 : ∀ s ∈ Icc 0 t, deriv (fun y ↦ u y s) 0 = 0) (hu_bcL : ∀ s ∈ Icc 0 t, u L s = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Icc 0 t))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Icc 0 t))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Icc 0 t)) :
    0 < Real.pi ^ 2 / (4 * L ^ 2) - 1 ∧
    ∫ x in (0 : ℝ)..L, u x t ^ 2 ≤
      Real.exp (-2 * (Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) * ∫ x in (0 : ℝ)..L, u x 0 ^ 2 := by
  have hut_eq : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t,
      deriv (fun r ↦ u x r) s = deriv (deriv (fun y ↦ u y s)) x + u x s := fun x hx s hs ↦
    ((satisfiesLinearGrowth1D_iff _ _ _).mp (hu_pde x hx s hs)).2.2.2
  refine l2_decay_of_sublinear_lt_pi_div_two hL0 hL ht
    (fun x hx s hs ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp (hu_pde x hx s hs)).1)
    (fun x hx s hs ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp (hu_pde x hx s hs)).2.1)
    (fun x hx s hs ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp (hu_pde x hx s hs)).2.2.1)
    (fun x hx s hs ↦ by rw [hut_eq x hx s hs]; linarith [show 2 * u x s *
      (deriv (deriv (fun y ↦ u y s)) x + u x s) =
        2 * (u x s * deriv (deriv (fun y ↦ u y s)) x) + 2 * u x s ^ 2 by ring])
    hu_bc0 hu_bcL hu_cont hux_cont huxx_cont
    ((huxx_cont.add hu_cont).congr fun p hp ↦ hut_eq p.1 hp.1 p.2 hp.2)
    fun s hs ↦ wirtinger_dirichlet_interval hL0
      (intervalIntegral.continuousOn_slice_left hu_cont hs)
      (fun x hx ↦ ((satisfiesLinearGrowth1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs)).2.1)
      (intervalIntegral.continuousOn_slice_left (F := fun x r ↦ deriv (fun y ↦ u y r) x)
        hux_cont hs) (hu_bcL s hs)

/-- Late-time fundamental-mode asymptotic (`t → ∞`, line 136) for any finite superposition
`∑ k ∈ range (N + 1), A k * linearMode L k x t` with `A 0 ≠ 0` on `x ∈ [0, L)`. -/
theorem linear_combo_latetime_asymptotic {L x : ℝ} (hL : 0 < L) (hx : x ∈ Ico 0 L)
    (N : ℕ) {A : ℕ → ℝ} (hA0 : A 0 ≠ 0) :
    Tendsto (fun t ↦
      (∑ k ∈ Finset.range (N + 1), A k * linearMode L k x t) /
        (A 0 * Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
          Real.cos (Real.pi * x / (2 * L))))
      atTop (𝓝 1) := by
  have hx0 : 0 ≤ x := hx.1
  have hcos_pos : 0 < Real.cos (Real.pi * x / (2 * L)) :=
    Real.cos_pos_of_mem_Ioo ⟨by
      linarith [Real.pi_pos, (by positivity : 0 ≤ Real.pi * x / (2 * L))], by
      calc Real.pi * x / (2 * L) < Real.pi * L / (2 * L) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hx.2 Real.pi_pos) (by positivity)
        _ = Real.pi / 2 := by field_simp [hL.ne']⟩
  have hmode0 : ∀ t : ℝ, linearMode L 0 x t =
      Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) * Real.cos (Real.pi * x / (2 * L)) :=
    fun t ↦ by rw [linearMode_apply]; congr 2; · congr 1; field_simp [hL.ne']; ring
               · ring
  have hsplit : ∀ t : ℝ, (∑ k ∈ Finset.range (N + 1), A k * linearMode L k x t) /
      (A 0 * Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * L))) =
      1 + ∑ j ∈ Finset.range N,
        (A (j + 1) * Real.cos ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi * x / (2 * L)) /
          (A 0 * Real.cos (Real.pi * x / (2 * L)))) *
          Real.exp (((Real.pi / (2 * L)) ^ 2 -
            ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * L)) ^ 2) * t) := by
    intro t; rw [Finset.sum_range_succ', hmode0 t]
    have hexp_ne : Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) ≠ 0 := (Real.exp_pos _).ne'
    rw [add_comm, add_div, ← mul_assoc (A 0),
      div_self (mul_ne_zero (mul_ne_zero hA0 hexp_ne) hcos_pos.ne'), Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [linearMode_apply]
    have hexp_div : Real.exp ((1 - ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * L)) ^ 2) * t) /
        Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) =
      Real.exp (((Real.pi / (2 * L)) ^ 2 -
        ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * L)) ^ 2) * t) := by
      rw [← Real.exp_sub]; congr 1; field_simp [hL.ne']; ring
    rw [← hexp_div]; field_simp [hA0, hcos_pos.ne', hexp_ne]
  simp_rw [hsplit]
  suffices hsum : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range N,
      (A (j + 1) * Real.cos ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi * x / (2 * L)) /
        (A 0 * Real.cos (Real.pi * x / (2 * L)))) *
        Real.exp (((Real.pi / (2 * L)) ^ 2 -
          ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * L)) ^ 2) * t)) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.add hsum
  induction Finset.range N using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      have hneg : (Real.pi / (2 * L)) ^ 2 -
          ((2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * L)) ^ 2 < 0 := by
        have h1 : 0 < Real.pi / (2 * L) := by positivity
        have hj1 : (1 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        have hlt : Real.pi / (2 * L) < (2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * L) := by
          simpa [div_eq_mul_inv, mul_assoc] using mul_lt_mul_of_pos_right hj1 h1
        nlinarith
      exact by simpa using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hneg tendsto_id))).add ih

/-- Subcritical exponential `H¹` decay (`0 < L < π / 2`, line 141) for general classical
solutions of `(10)`–`(12)` (`u_t = u_xx + u`, `u_x(0, s) = 0`, `u(L, s) = 0`). -/
theorem linear_h1_decay_of_lt_pi_div_two {L t : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    (ht : 0 ≤ t) {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, SatisfiesLinearGrowth1D u x s)
    (hu_bc0 : ∀ s ∈ Icc 0 t, deriv (fun y ↦ u y s) 0 = 0) (hu_bcL : ∀ s ∈ Icc 0 t, u L s = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Icc 0 t))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Icc 0 t))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Icc 0 t)) :
    0 < Real.pi ^ 2 / (4 * L ^ 2) - 1 ∧
    ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2 ≤
      Real.exp (-2 * (Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y 0) x ^ 2 :=
  linear_h1_decay_helper hL0 hL ht hu_pde hu_bc0 hu_bcL hu_cont hux_cont huxx_cont

/-- Uniform late-time fundamental-mode asymptotic (`t → ∞`, line 141) on `x ∈ [0, L)` for any
general classical solution of `(10)`–`(13)` with nonzero fundamental amplitude `A₁`. -/
theorem linear_latetime_asymptotic {L : ℝ} (hL0 : 0 < L) {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesLinearGrowth1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (ha0 : (2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (Real.pi * x / (2 * L)) ≠ 0) :
    let A1 : ℝ := (2 / L) * ∫ x in (0 : ℝ)..L, u x 0 * Real.cos (Real.pi * x / (2 * L))
    ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Ico 0 L,
      |u x t / (A1 * Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * L))) - 1| < ε :=
  linear_latetime_uniform_helper hL0 hu_pde hu_bc0 hu_bcL hu_cont hux_cont huxx_cont ha0

/-- Pointwise late-time fundamental-mode limit (`t → ∞`, line 141) at each `x ∈ [0, L)` for
any general classical solution of `(10)`–`(13)` with nonzero fundamental amplitude `A₁`. -/
theorem tendsto_linear_div_latetime_atTop {L x : ℝ} (hL0 : 0 < L) (hx : x ∈ Ico 0 L)
    {u : ℝ → ℝ → ℝ}
    (hu_pde : ∀ y ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesLinearGrowth1D u y t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (ha0 : (2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (Real.pi * y / (2 * L)) ≠ 0) :
    Tendsto (fun t ↦ u x t /
      (((2 / L) * ∫ y in (0 : ℝ)..L, u y 0 * Real.cos (Real.pi * y / (2 * L))) *
        Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * L)))) atTop (𝓝 1) :=
  linear_latetime_tendsto_helper hL0 hx hu_pde hu_bc0 hu_bcL hu_cont hux_cont huxx_cont ha0

/-! ### Section 2: 1D Fisher-KPP decay and `(19)` (lines 185–209) -/

private theorem pi_mul_div_two_exactDomainLength {β : ℝ} (hβ : -1 < β) (x : ℝ) :
    Real.pi * x / (2 * exactDomainLength β) = Real.sqrt (1 + β) * x := by
  rw [exactDomainLength_apply]; have h1 : 0 < 1 + β := by linarith
  have hpi := Real.pi_ne_zero; field_simp [hpi]

/-- Late-time form `(19)` (`u ~ U₁ exp(-(π² / (4 L²) - 1) t) cos(π x / (2 L))`)
for `exactSolution β u₀` with `L = exactDomainLength β` and `U₁ = β ln(1 + u₀ / β)`. -/
theorem exactSolution_latetime_asymptotic {β u₀ : ℝ} (hβ : 0 < β)
    (hu₀_dom : -β < u₀) (hu₀ : u₀ ≠ 0) :
    ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T,
      ∀ x ∈ Ico (0 : ℝ) (exactDomainLength β),
        |exactSolution β u₀ x t /
          ((β * Real.log (1 + u₀ / β)) *
            Real.exp (-(Real.pi ^ 2 / (4 * exactDomainLength β ^ 2) - 1) * t) *
            Real.cos (Real.pi * x / (2 * exactDomainLength β))) - 1| < ε := by
  intro ε hε; obtain ⟨T, hT⟩ := exactSolution_lateTime_fixed hβ hu₀_dom hu₀ ε hε
  refine ⟨T, fun t ht x hx ↦ ?_⟩
  rw [pi_sq_div_four_mul_exactDomainLength_sq_sub_one (by linarith),
    pi_mul_div_two_exactDomainLength (by linarith) x]
  exact hT t ht x hx

/-- Pointwise late-time limit in `(19)` form for `exactSolution β u₀`. -/
theorem tendsto_exactSolution_div_latetime_atTop {β u₀ x : ℝ} (hβ : 0 < β)
    (hu₀_dom : -β < u₀) (hu₀ : u₀ ≠ 0) (hx : x ∈ Ico (0 : ℝ) (exactDomainLength β)) :
    Tendsto (fun t ↦ exactSolution β u₀ x t /
      ((β * Real.log (1 + u₀ / β)) *
        Real.exp (-(Real.pi ^ 2 / (4 * exactDomainLength β ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * exactDomainLength β)))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, hT⟩ := exactSolution_latetime_asymptotic hβ hu₀_dom hu₀ ε hε
  exact ⟨T, fun t ht ↦ by simpa [Real.dist_eq] using hT t ht x hx⟩

/-- Subcritical exponential `L²` extinction (`0 < L < π / 2`, lines 185–208) for nonnegative
classical solutions of 1D Fisher-KPP `(15)`–`(17)`. -/
theorem fisherKPP_l2_decay_of_lt_pi_div_two {L t : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    (ht : 0 ≤ t) {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, 0 ≤ u x s)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t, SatisfiesFisherKPP1D u x s)
    (hu_bc0 : ∀ s ∈ Icc 0 t, deriv (fun y ↦ u y s) 0 = 0) (hu_bcL : ∀ s ∈ Icc 0 t, u L s = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Icc 0 t))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Icc 0 t))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Icc 0 t)) :
    0 < Real.pi ^ 2 / (4 * L ^ 2) - 1 ∧
    ∫ x in (0 : ℝ)..L, u x t ^ 2 ≤
      Real.exp (-2 * (Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) * ∫ x in (0 : ℝ)..L, u x 0 ^ 2 := by
  have hut_eq : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 t,
      deriv (fun r ↦ u x r) s = deriv (deriv (fun y ↦ u y s)) x + u x s * (1 - u x s) :=
    fun x hx s hs ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx s hs)).2.2.2
  refine l2_decay_of_sublinear_lt_pi_div_two hL0 hL ht
    (fun x hx s hs ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx s hs)).1)
    (fun x hx s hs ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx s hs)).2.1)
    (fun x hx s hs ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx s hs)).2.2.1)
    (fun x hx s hs ↦ by
      have hu3 : 0 ≤ u x s ^ 3 := pow_nonneg (hu_nonneg x hx s hs) 3
      rw [hut_eq x hx s hs]; linarith [show 2 * u x s *
        (deriv (deriv (fun y ↦ u y s)) x + u x s * (1 - u x s)) =
          2 * (u x s * deriv (deriv (fun y ↦ u y s)) x) + 2 * u x s ^ 2 - 2 * u x s ^ 3 by ring])
    hu_bc0 hu_bcL hu_cont hux_cont huxx_cont
    ((huxx_cont.add (hu_cont.mul (continuousOn_const.sub hu_cont))).congr
      fun p hp ↦ hut_eq p.1 hp.1 p.2 hp.2)
    fun s hs ↦ wirtinger_dirichlet_interval hL0
      (intervalIntegral.continuousOn_slice_left hu_cont hs)
      (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs)).2.1)
      (intervalIntegral.continuousOn_slice_left (F := fun x r ↦ deriv (fun y ↦ u y r) x)
        hux_cont hs) (hu_bcL s hs)

/-- Fundamental-mode amplitude convergence (`(19)`, lines 202–208) for global
nonnegative classical solutions of 1D Fisher-KPP on `[0, L] × [0, ∞)` (`0 < L < π / 2`). -/
theorem fisherKPP_fundamental_mode_limit {L : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0)) :
    let lam : ℝ := Real.pi ^ 2 / (4 * L ^ 2) - 1
    let a0 : ℝ → ℝ := fun t ↦
      (2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (Real.pi * x / (2 * L))
    let w : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * a0 t
    0 < lam ∧ AntitoneOn w (Ici 0) ∧ ∃ U1 ≥ 0, Tendsto w atTop (𝓝 U1) ∧
      ∀ t ≥ 0, 0 ≤ w t - U1 ∧
        w t - U1 ≤ (2 / (L * lam)) * Real.exp (-lam * t) * ∫ x in (0 : ℝ)..L, u x 0 ^ 2 := by
  intro lam a0 w
  have hlam : 0 < lam := by dsimp [lam]; rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  set k : ℝ := eigenFreq L 0; set φ : ℝ → ℝ := fun x ↦ Real.cos (k * x)
  have hφ_eq : ∀ x, φ x = Real.cos (Real.pi * x / (2 * L)) := fun x ↦ by
    dsimp [φ, k]; rw [eigenFreq_mul_eq]; congr 1; ring
  have hk_sq : k ^ 2 - 1 = lam := by dsimp [k, eigenFreq, lam]; field_simp [hL0.ne']; ring
  have hφ_cont : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hw_nonneg : ∀ t ≥ 0, 0 ≤ w t := fun t ht ↦
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hL0.le fun x hx ↦
        mul_nonneg (hu_nonneg x hx t ht) (cos_pi_div_two_L_bounds hL0 hx).1))
  have hw_cont : ContinuousOn w (Ici 0) := by
    intro t ht
    have hF_T : ContinuousOn (Function.uncurry fun x s ↦ u x s * φ x)
        (Icc 0 L ×ˢ Icc 0 (t + 1)) :=
      ContinuousOn.mul (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
        (hφ_cont.comp continuous_fst).continuousOn
    have hexp_c : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * s)) (Icc 0 (t + 1)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have ha_c : ContinuousOn (fun s ↦ (2 / L) * ∫ x in (0 : ℝ)..L, u x s * φ x)
        (Icc 0 (t + 1)) :=
      continuousOn_const.mul (continuousOn_fixed_intervalIntegral hL0.le hF_T)
    have hc_icc : ContinuousOn w (Icc 0 (t + 1)) :=
      (ContinuousOn.mul hexp_c ha_c).congr fun s _ ↦ by dsimp [w, a0]; simp_rw [← hφ_eq]
    have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp, fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩
    exact (hc_icc t ⟨ht, by linarith⟩).mono_left (nhdsWithin_le_iff.mpr hnhds)
  have hw_deriv : ∀ s > 0, HasDerivAt w
      (-Real.exp (lam * s) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x)) s := by
    intro s hs; set T : ℝ := s + 1
    have hut_eq : ∀ x ∈ Icc 0 L, ∀ r ∈ Icc 0 T,
        deriv (fun q ↦ u x q) r = deriv (deriv (fun y ↦ u y r)) x + u x r * (1 - u x r) :=
      fun x hx r hr ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp (hu_pde x hx r hr.1)).2.2.2
    have hF_T : ContinuousOn (Function.uncurry fun x r ↦ u x r * φ x) (Icc 0 L ×ˢ Icc 0 T) :=
      ContinuousOn.mul (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
        (hφ_cont.comp continuous_fst).continuousOn
    have hut_T : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun q ↦ u p.1 q) p.2)
        (Icc 0 L ×ˢ Icc 0 T) :=
      ((huxx_cont.mono (prod_mono_right Icc_subset_Ici_self)).add
        ((hu_cont.mono (prod_mono_right Icc_subset_Ici_self)).mul
          (continuousOn_const.sub (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))))).congr
        fun p hp ↦ hut_eq p.1 hp.1 p.2 hp.2
    have hFt_T : ContinuousOn (Function.uncurry fun x r ↦ deriv (fun q ↦ u x q) r * φ x)
        (Icc 0 L ×ˢ Icc 0 T) :=
      ContinuousOn.mul hut_T (hφ_cont.comp continuous_fst).continuousOn
    have ha_diff : HasDerivAt a0
        ((2 / L) * ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x) s := by
      have hd := hasDerivAt_fixed_intervalIntegral hL0.le hF_T hFt_T
        (fun x hx r hr ↦ ((((satisfiesFisherKPP1D_iff _ _ _).mp
          (hu_pde x hx r hr.1)).1.hasDerivAt).mul_const (φ x)).hasDerivWithinAt)
        s ⟨hs, by linarith⟩
      simpa [a0, hφ_eq] using hd.const_mul (2 / L)
    have hs_ici : s ∈ Ici (0 : ℝ) := hs.le
    have hu_slice := intervalIntegral.continuousOn_slice_left hu_cont hs_ici
    have hibp := ibp_second_deriv_cos_eigenFreq hL0 0 hu_slice
      (intervalIntegral.continuousOn_slice_left (F := fun x r ↦ deriv (fun y ↦ u y r) x)
        hux_cont hs_ici)
      (intervalIntegral.continuousOn_slice_left
        (F := fun x r ↦ deriv (deriv (fun y ↦ u y r)) x) huxx_cont hs_ici)
      (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs_ici)).2.1)
      (fun x hx ↦ ((satisfiesFisherKPP1D_iff _ _ _).mp
        (hu_pde x (Ioo_subset_Icc_self hx) s hs_ici)).2.2.1)
      (hu_bc0 s hs_ici) (hu_bcL s hs_ici)
    have hsplit : ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x =
        -lam * (∫ x in (0 : ℝ)..L, u x s * φ x) - ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x := by
      have hi1 := (ContinuousOn.mul (intervalIntegral.continuousOn_slice_left
        (F := fun x r ↦ deriv (deriv (fun y ↦ u y r)) x) huxx_cont hs_ici)
        hφ_cont.continuousOn).intervalIntegrable_of_Icc (μ := volume) hL0.le
      have hi2 := (ContinuousOn.mul hu_slice hφ_cont.continuousOn).intervalIntegrable_of_Icc
        (μ := volume) hL0.le
      have hi3 := (ContinuousOn.mul (ContinuousOn.pow hu_slice 2)
        hφ_cont.continuousOn).intervalIntegrable_of_Icc (μ := volume) hL0.le
      have hcongr : ∫ x in (0 : ℝ)..L, deriv (fun q ↦ u x q) s * φ x =
          ∫ x in (0 : ℝ)..L, (deriv (deriv (fun y ↦ u y s)) x * φ x + u x s * φ x -
            u x s ^ 2 * φ x) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hL0.le] at hx; rw [hut_eq x hx s ⟨hs.le, by linarith⟩]; ring
      have hsub := intervalIntegral.integral_sub (hi1.add hi2) hi3
      have hadd := intervalIntegral.integral_add hi1 hi2
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.mul_apply] at hsub hadd
      rw [hcongr, hsub, hadd]
      dsimp [φ, k] at hibp ⊢; rw [hibp, ← hk_sq]; ring
    refine ((hasDerivAt_exp_mul lam s).mul ha_diff).congr_deriv ?_
    dsimp [a0]; simp_rw [← hφ_eq]; rw [hsplit]; ring
  have hw_anti := antitoneOn_of_hasDerivAt_nonpos hw_cont hw_deriv fun s hs ↦ by
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, u x s ^ 2 * φ x :=
      intervalIntegral.integral_nonneg hL0.le fun x hx ↦
        mul_nonneg (sq_nonneg _) (hφ_eq x ▸ (cos_pi_div_two_L_bounds hL0 hx).1)
    linarith [mul_nonneg (Real.exp_pos (lam * s)).le (mul_nonneg (by positivity : 0 ≤ 2 / L)
      hnonneg)]
  have hbdd : BddBelow (w '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hw_nonneg t ht⟩
  have hbdd_idx : BddBelow (range fun x : Ici (0 : ℝ) ↦ w x) :=
    ⟨0, by rintro _ ⟨⟨r, hr⟩, rfl⟩; exact hw_nonneg r hr⟩
  set U1 : ℝ := ⨅ x : Ici (0 : ℝ), w x
  have htend : Tendsto w atTop (𝓝 U1) :=
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hw_anti hbdd
  refine ⟨hlam, hw_anti, U1, le_ciInf fun x ↦ hw_nonneg x.1 x.2, htend, fun t ht ↦ ?_⟩
  refine ⟨sub_nonneg.mpr (ciInf_le hbdd_idx ⟨t, ht⟩), ?_⟩
  set E0 : ℝ := ∫ x in (0 : ℝ)..L, u x 0 ^ 2; set C : ℝ := 2 / (L * lam) * E0
  have hC_nonneg : 0 ≤ C := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hL0.le fun x _ ↦ sq_nonneg _)
  have hdiff_le : ∀ T ≥ t, w t - w T ≤ C * Real.exp (-lam * t) := by
    intro T hT; let g : ℝ → ℝ := fun r ↦ w r - C * Real.exp (-lam * r)
    have hg_cont : ContinuousOn g (Icc t T) :=
      (hw_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))).sub
        (continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    have hg_mono : MonotoneOn g (Icc t T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t T) hg_cont
        (f' := fun r ↦ -Real.exp (lam * r) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x r ^ 2 * φ x) -
          C * (-lam * Real.exp (-lam * r))) ?_ ?_
      · intro r hr; rw [interior_Icc] at hr
        exact ((hw_deriv r (lt_of_le_of_lt ht hr.1)).sub
          ((hasDerivAt_exp_mul (-lam) r).const_mul C)).hasDerivWithinAt
      · intro r hr; rw [interior_Icc] at hr; have hr0 : 0 ≤ r := le_trans ht hr.1.le
        have hu_slice := intervalIntegral.continuousOn_slice_left hu_cont hr0
        have hphi_le : ∫ x in (0 : ℝ)..L, u x r ^ 2 * φ x ≤ ∫ x in (0 : ℝ)..L, u x r ^ 2 :=
          intervalIntegral.integral_mono_on hL0.le
            ((ContinuousOn.mul (hu_slice.pow 2) hφ_cont.continuousOn).intervalIntegrable_of_Icc
              (μ := volume) hL0.le)
            ((hu_slice.pow 2).intervalIntegrable_of_Icc (μ := volume) hL0.le)
            fun x hx ↦ mul_le_of_le_one_right (sq_nonneg _)
              (hφ_eq x ▸ (cos_pi_div_two_L_bounds hL0 hx).2)
        have hl2 := (fisherKPP_l2_decay_of_lt_pi_div_two hL0 hL hr0
          (fun x hx s hs ↦ hu_nonneg x hx s hs.1) (fun x hx s hs ↦ hu_pde x hx s hs.1)
          (fun s hs ↦ hu_bc0 s hs.1) (fun s hs ↦ hu_bcL s hs.1)
          (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
          (hux_cont.mono (prod_mono_right Icc_subset_Ici_self))
          (huxx_cont.mono (prod_mono_right Icc_subset_Ici_self))).2
        have hexp : Real.exp (lam * r) * Real.exp (-2 * lam * r) = Real.exp (-lam * r) := by
          rw [← Real.exp_add]; congr 1; ring
        have hupper : Real.exp (lam * r) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x r ^ 2 * φ x) ≤
            C * lam * Real.exp (-lam * r) := by
          calc Real.exp (lam * r) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x r ^ 2 * φ x)
              ≤ Real.exp (lam * r) * ((2 / L) * (Real.exp (-2 * lam * r) * E0)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hphi_le.trans hl2) (by positivity))
                  (Real.exp_pos _).le
            _ = C * lam * Real.exp (-lam * r) := by
                dsimp [C]; calc Real.exp (lam * r) * ((2 / L) * (Real.exp (-2 * lam * r) * E0))
                    = (2 / L) * E0 * (Real.exp (lam * r) * Real.exp (-2 * lam * r)) := by ring
                  _ = 2 / (L * lam) * E0 * lam * Real.exp (-lam * r) := by
                    rw [hexp]; field_simp [hlam.ne']
        have heq_sub : -Real.exp (lam * r) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x r ^ 2 * φ x) -
            C * (-lam * Real.exp (-lam * r)) =
            C * lam * Real.exp (-lam * r) -
              Real.exp (lam * r) * ((2 / L) * ∫ x in (0 : ℝ)..L, u x r ^ 2 * φ x) := by ring
        linarith
    have hgt := hg_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT; dsimp [g] at hgt
    have hC_exp_pos : 0 ≤ C * Real.exp (-lam * T) := mul_nonneg hC_nonneg (Real.exp_pos _).le
    linarith
  exact le_of_tendsto (tendsto_const_nhds.sub htend)
    ((eventually_ge_atTop t).mono fun T hT ↦ (hdiff_le T hT).trans_eq (by dsimp [C]; ring))

/-- Subcritical exponential `H¹` decay (`0 < L < π / 2`, lines 185–208) for global nonnegative
classical solutions of 1D Fisher–KPP `(15)`–`(18)`. -/
theorem fisherKPP_h1_decay_of_lt_pi_div_two {L : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0)) :
    0 < Real.pi ^ 2 / (4 * L ^ 2) - 1 ∧
    ∃ C₁ ≥ 0, ∀ t ≥ 0, ∫ x in (0 : ℝ)..L, deriv (fun y ↦ u y t) x ^ 2 ≤
      C₁ * Real.exp (-2 * (Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) :=
  fisherKPP_h1_decay_helper hL0 hL hu_nonneg hu_pde hu_bc0 hu_bcL hu_cont hux_cont huxx_cont

/-- Uniqueness of the zero solution for nonnegative classical solutions of 1D Fisher–KPP
`(15)`–`(18)` on `[0, L] × [0, ∞)`. -/
theorem fisherKPP_eq_zero_of_initial_eq_zero {L : ℝ} (hL0 : 0 < L) {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hu0 : ∀ x ∈ Icc 0 L, u x 0 = 0) :
    ∀ x ∈ Icc 0 L, ∀ t ≥ 0, u x t = 0 :=
  fisherKPP_eq_zero_of_initial_eq_zero_helper hL0 hu_nonneg hu_pde hu_bc0 hu_bcL hu_cont hu0

/-- Strict positivity `U₁ > 0` of the limiting fundamental-mode amplitude in `(19)` for any
nontrivial nonnegative classical solution of 1D Fisher–KPP `(15)`–`(18)` (`0 < L < π / 2`). -/
theorem fisherKPP_U1_pos_of_nontrivial {L U1 : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (hx_pos : ∃ x₀ ∈ Ico 0 L, 0 < u x₀ 0)
    (htend : Tendsto (fun t ↦ Real.exp ((Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
      ((2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (Real.pi * x / (2 * L)))) atTop (𝓝 U1)) :
    0 < U1 :=
  (fisherKPP_latetime_uniform_helper hL0 hL hu_nonneg hu_pde hu_bc0 hu_bcL hu_cont hux_cont
    huxx_cont hx_pos htend).1

/-- Uniform late-time fundamental-mode asymptotic `(19)` (`u ~ U₁ exp(-(π²/(4L²) - 1) t)
cos(π x / (2 L))` with `U₁ > 0`) on `x ∈ [0, L)` for every nontrivial nonnegative classical
solution of 1D Fisher–KPP `(15)`–`(18)` (`0 < L < π / 2`, lines 202–208). -/
theorem fisherKPP_latetime_asymptotic {L : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u x t)
    (hu_pde : ∀ x ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u x t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (hx_pos : ∃ x₀ ∈ Ico 0 L, 0 < u x₀ 0) :
    ∃ U1 > 0, Tendsto (fun t ↦ Real.exp ((Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        ((2 / L) * ∫ x in (0 : ℝ)..L, u x t * Real.cos (Real.pi * x / (2 * L))))
      atTop (𝓝 U1) ∧
      ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Ico 0 L,
        |u x t / (U1 * Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
          Real.cos (Real.pi * x / (2 * L))) - 1| < ε := by
  obtain ⟨_, _, U1, _, htend, _⟩ := fisherKPP_fundamental_mode_limit hL0 hL hu_nonneg hu_pde
    hu_bc0 hu_bcL hu_cont hux_cont huxx_cont
  obtain ⟨hU1, hunif⟩ := fisherKPP_latetime_uniform_helper hL0 hL hu_nonneg hu_pde hu_bc0 hu_bcL
    hu_cont hux_cont huxx_cont hx_pos htend
  exact ⟨U1, hU1, htend, hunif⟩

/-- Pointwise late-time fundamental-mode limit `(19)` (`t → ∞`) at each `x ∈ [0, L)` for any
nontrivial nonnegative classical solution of 1D Fisher–KPP `(15)`–`(18)` (`0 < L < π / 2`). -/
theorem tendsto_fisherKPP_div_latetime_atTop {L x : ℝ} (hL0 : 0 < L) (hL : L < Real.pi / 2)
    (hx : x ∈ Ico 0 L) {u : ℝ → ℝ → ℝ}
    (hu_nonneg : ∀ y ∈ Icc 0 L, ∀ t ≥ 0, 0 ≤ u y t)
    (hu_pde : ∀ y ∈ Icc 0 L, ∀ t ≥ 0, SatisfiesFisherKPP1D u y t)
    (hu_bc0 : ∀ t ≥ 0, deriv (fun y ↦ u y t) 0 = 0) (hu_bcL : ∀ t ≥ 0, u L t = 0)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (Icc 0 L ×ˢ Ici 0))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1)
      (Icc 0 L ×ˢ Ici 0))
    (hx_pos : ∃ x₀ ∈ Ico 0 L, 0 < u x₀ 0) :
    ∃ U1 > 0, Tendsto (fun t ↦ u x t /
      (U1 * Real.exp (-(Real.pi ^ 2 / (4 * L ^ 2) - 1) * t) *
        Real.cos (Real.pi * x / (2 * L)))) atTop (𝓝 1) := by
  obtain ⟨_, _, U1, _, htend, _⟩ := fisherKPP_fundamental_mode_limit hL0 hL hu_nonneg hu_pde
    hu_bc0 hu_bcL hu_cont hux_cont huxx_cont
  exact ⟨U1, fisherKPP_latetime_tendsto_helper hL0 hL hx hu_nonneg hu_pde hu_bc0 hu_bcL hu_cont
    hux_cont huxx_cont hx_pos htend⟩

/-- Non-vacuity witness for `SatisfiesFisherKPP1D` (`(2)` / `(15)`): the Ablowitz–Zeppetella
(1979) travelling wave `u(x, t) = (1 + exp(x / √6 - 5 t / 6))⁻²` (line 60) solves 1D
Fisher–KPP classically on `ℝ × ℝ` with `0 < u(x, t) < 1`. -/
theorem ablowitzZeppetella_satisfies_fisherKPP1D (x t : ℝ) :
    SatisfiesFisherKPP1D
      (fun y s ↦ (1 + Real.exp (y / Real.sqrt 6 - 5 * s / 6))⁻¹ ^ 2) x t :=
  ablowitzZeppetella_satisfies_fisherKPP1D_helper x t

/-! ### Section 3: 2D disk Bessel extinction threshold (`L < λ / √(1 + β)`, line 217) -/

/-- Ground radially symmetric Dirichlet eigenfunction `J₀(j_{0,1} ‖p‖ / L)` of `-Δ` on
`B(0, L) ⊂ ℝ²` (`line 217`). -/
@[expose] def diskBesselMode (L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p)

/-- Unapplied definitional identity for `diskBesselMode`. -/
theorem diskBesselMode_def (L : ℝ) :
    diskBesselMode L = fun p ↦ Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) :=
  rfl

/-- Evaluation of `diskBesselMode`. -/
@[simp]
theorem diskBesselMode_apply (L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    diskBesselMode L p = Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) :=
  rfl

/-- `diskBesselMode L` is smooth (`C^∞`) on `ℝ²`. -/
theorem contDiff_diskBesselMode (L : ℝ) : ContDiff ℝ ∞ (diskBesselMode L) :=
  (Real.contDiff_unitDiskBesselCosMode 0 (Real.besselJZero 1)).comp
    (contDiff_id.const_smul (1 / L))

/-- `diskBesselMode L` vanishes on `frontier (Metric.ball 0 L)` (`L > 0`). -/
theorem diskBesselMode_frontier_eq_zero {L : ℝ} (hL : 0 < L)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L)) :
    diskBesselMode L p = 0 := by
  rw [frontier_ball 0 hL.ne', Metric.mem_sphere, dist_zero_right] at hp
  have hq : (1 / L) • p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity), hp, one_div_mul_cancel hL.ne']
  exact Real.unitDiskBesselCosMode_frontier_eq_zero (n := 0)
    (by simpa using Real.besselJ_besselJZero le_rfl) hq

/-- `diskBesselMode L` is strictly positive throughout `Metric.ball 0 L`. -/
theorem diskBesselMode_pos {L : ℝ} (hL : 0 < L)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L) :
    0 < diskBesselMode L p := by
  rw [Metric.mem_ball, dist_zero_right] at hp
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [diskBesselMode_apply, Real.unitDiskBesselCosMode_zero_point]
  · set q : EuclideanSpace ℝ (Fin 2) := (1 / L) • p
    set z : ℂ := ⟨q 0, q 1⟩; set r : ℝ := ‖z‖; set θ : ℝ := Complex.arg z
    have hq_norm : ‖q‖ = ‖p‖ / L := by
      dsimp [q]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    have hz_norm : r = ‖q‖ := by
      dsimp [r, z]; rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, sq]
    have hr_pos : 0 < r := by rw [hz_norm, hq_norm]; exact div_pos (norm_pos_iff.mpr hp0) hL
    have hr_lt : r < 1 := by rw [hz_norm, hq_norm, div_lt_one hL]; exact hp
    have hq_eq : q = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by
      ext i; fin_cases i
      · change z.re = r * Real.cos (Complex.arg z); exact (Complex.norm_mul_cos_arg z).symm
      · change z.im = r * Real.sin (Complex.arg z); exact (Complex.norm_mul_sin_arg z).symm
    rw [diskBesselMode_apply]; change 0 < Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) q
    rw [hq_eq, Real.unitDiskBesselCosMode_polar]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have hj_pos := Real.besselJZero_pos le_rfl
    refine Real.besselJ_pos_of_pos_of_lt_first_zero (by norm_num) (mul_pos hj_pos hr_pos) ?_
    rw [Real.besselJOrderZero_zero_one_eq_besselJZero]
    exact mul_lt_of_lt_one_right hj_pos hr_lt

/-- Eigenvalue equation `Δ (diskBesselMode L) p = -(j_{0,1} / L)² diskBesselMode L p`. -/
theorem laplacian_diskBesselMode (L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (diskBesselMode L) p =
      -(Real.besselJZero 1 / L) ^ 2 * diskBesselMode L p := by
  rw [diskBesselMode_def, TauCeti.laplacian_comp_smul_right]; dsimp only
  rw [Real.laplacian_unitDiskBesselCosMode, smul_eq_mul]; ring

/-- Equivalence between `L < j_{0,1} / √(1 + β)` (`line 217`) and `β < (j_{0,1} / L)² - 1`. -/
theorem besselJZero_one_div_sq_sub_one_gt_iff {L β : ℝ} (hL : 0 < L) (hβ : -1 < β) :
    L < Real.besselJZero 1 / Real.sqrt (1 + β) ↔ β < (Real.besselJZero 1 / L) ^ 2 - 1 := by
  have h1 : 0 < 1 + β := by linarith
  have hs : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr h1
  have hj : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  have hpos : 0 ≤ L * Real.sqrt (1 + β) := by positivity
  have hsq_eq : (L * Real.sqrt (1 + β)) ^ 2 = L ^ 2 * (1 + β) := by
    rw [mul_pow, Real.sq_sqrt h1.le]
  constructor
  · intro hlt; have hmul := (lt_div_iff₀ hs).mp hlt
    have hsq : L ^ 2 * (1 + β) < Real.besselJZero 1 ^ 2 := by nlinarith
    rw [lt_sub_iff_add_lt', add_comm, div_pow, lt_div_iff₀ (sq_pos_of_pos hL)]; linarith
  · intro hgt
    have hsq : L ^ 2 * (1 + β) < Real.besselJZero 1 ^ 2 := by
      rw [lt_sub_iff_add_lt', add_comm, div_pow, lt_div_iff₀ (sq_pos_of_pos hL)] at hgt; linarith
    exact (lt_div_iff₀ hs).mpr (by nlinarith)

private theorem integrableOn_ball_mul_cont {L : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f (Metric.closedBall 0 L)) (hg : Continuous g) :
    IntegrableOn (fun p ↦ f p * g p) (Metric.ball 0 L) :=
  ((hf.mul hg.continuousOn).integrableOn_compact
    (isCompact_closedBall 0 L)).mono_set Metric.ball_subset_closedBall

/-- 2D disk extinction under `L < j_{0,1} / √(1 + β)` (`line 217`): for `β ≥ 0` and any
nonnegative classical solution `u` on `Metric.ball 0 L × [0, t]` of `∂_t u = Δ u + R(u)` with
`R(r) ≤ r` for `r ≥ 0` (covering `∂_t u = Δ u + u` and 2D Fisher-KPP `∂_t u = Δ u + u (1 - u)`),
the Bessel-weighted mass decays at rate `(j_{0,1} / L)² - 1 > β ≥ 0`. -/
theorem disk_dirichlet_weighted_decay {L β t : ℝ} (hβ : 0 ≤ β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β)) (ht : 0 ≤ t)
    {R : ℝ → ℝ} (hR_sub : ∀ r ≥ 0, R r ≤ r) (hR_cont : Continuous R)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_nonneg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t, 0 ≤ u p s)
    (hu_pde : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      SatisfiesReactionDiffusionND (fun _ ↦ 1) R u p s)
    (hu_bc : ∀ p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L),
      ∀ s ∈ Icc 0 t, u p s = 0)
    (hu_c2 : ∀ s ∈ Icc 0 t, ContDiff ℝ 2 (fun p ↦ u p s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t))
    (hulap_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Laplacian.laplacian (fun p ↦ u p q.2) q.1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t)) :
    β < (Real.besselJZero 1 / L) ^ 2 - 1 ∧
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, u p t * diskBesselMode L p ≤
      Real.exp (-((Real.besselJZero 1 / L) ^ 2 - 1) * t) *
        ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, u p 0 * diskBesselMode L p := by
  refine ⟨(besselJZero_one_div_sq_sub_one_gt_iff hL0 (by linarith)).mp hL, ?_⟩
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 L
  have hΩ := TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin 2)) hL0
  have hΩ_meas : MeasurableSet Ω := measurableSet_ball
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [Ω, measure_ball_lt_top]⟩
  set ψ := diskBesselMode L; have hψ_cd := contDiff_diskBesselMode L
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (-1 / L) / 2 * ⟪p, p⟫_ℝ + L / 2
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).add contDiff_const
  have hρ_pos : ∀ p ∈ Ω, 0 < ρ p := fun p hp ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hp; dsimp [ρ]; rw [real_inner_self_eq_norm_sq]
    have hdiff : 0 < L ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    calc 0 < (L ^ 2 - ‖p‖ ^ 2) / (2 * L) := by positivity
      _ = (-1 / L) / 2 * ‖p‖ ^ 2 + L / 2 := by field_simp [hL0.ne']; ring
  have hρ_zero : ∀ p ∈ frontier Ω, ρ p = 0 := fun p hp ↦ by
    rw [frontier_ball 0 hL0.ne', Metric.mem_sphere, dist_zero_right] at hp
    dsimp [ρ]; rw [real_inner_self_eq_norm_sq, hp]; field_simp [hL0.ne']; ring
  have hρ_norm : ∀ p ∈ frontier Ω, ‖gradient ρ p‖ = 1 := fun p hp ↦ by
    rw [frontier_ball 0 hL0.ne', Metric.mem_sphere, dist_zero_right] at hp
    have hρ_eq : ρ = fun q ↦ (-1 / L) / 2 * ‖q‖ ^ 2 + L / 2 := by
      ext q; dsimp [ρ]; rw [real_inner_self_eq_norm_sq]
    rw [hρ_eq, TauCeti.gradient_mul_norm_sq_add (-1 / L) (L / 2) p, norm_smul, hp,
      Real.norm_of_nonpos (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))]
    field_simp [hL0.ne']
  have hut_eq : ∀ p ∈ Ω, ∀ s ∈ Icc 0 t,
      deriv (fun r ↦ u p r) s = Laplacian.laplacian (fun q ↦ u q s) p + R (u p s) :=
    fun p hp s hs ↦ by
      simpa [divergenceFlux_const_one] using
        ((satisfiesReactionDiffusionND_iff _ _ _ _ _).mp (hu_pde p hp s hs)).2.2.2
  set M : ℝ → ℝ := fun s ↦ ∫ p in Ω, u p s * ψ p
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t) :=
    (isCompact_closedBall 0 L).prod isCompact_Icc
  have hM_cont : ContinuousOn M (Icc 0 t) := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (ContinuousOn.mul hu_cont (hψ_cd.continuous.comp continuous_fst).continuousOn)
    refine continuousOn_of_dominated (μ := volume.restrict Ω) (bound := fun _ ↦ B)
      (fun s hs ↦ ((hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun p hp ↦ ⟨Metric.ball_subset_closedBall hp, hs⟩).mul
        hψ_cd.continuous.continuousOn).aestronglyMeasurable hΩ_meas)
      (fun s hs ↦ (ae_restrict_mem hΩ_meas).mono fun p hp ↦
        hB (p, s) ⟨Metric.ball_subset_closedBall hp, hs⟩)
      (integrable_const B) ((ae_restrict_mem hΩ_meas).mono fun p hp ↦
        (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨Metric.ball_subset_closedBall hp, hs⟩).mul continuousOn_const)
  have hM_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt M (∫ p in Ω, deriv (fun r ↦ u p r) s * ψ p) s := by
    intro s₀ hs₀
    obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn
      (ContinuousOn.mul (hulap_cont.add (hR_cont.comp_continuousOn hu_cont))
        (hψ_cd.continuous.comp continuous_fst).continuousOn)
    have hmeas : ∀ r ∈ Ioo 0 t,
        AEStronglyMeasurable (fun p ↦ deriv (fun q ↦ u p q) r * ψ p) (volume.restrict Ω) := by
      intro r hr; have hr_m := Ioo_subset_Icc_self hr
      have hc : ContinuousOn (fun p ↦ (Laplacian.laplacian (fun q ↦ u q r) p + R (u p r)) * ψ p)
          Ω :=
        (((hulap_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun p hp ↦ ⟨Metric.ball_subset_closedBall hp, hr_m⟩).add
          (hR_cont.comp_continuousOn
            (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun p hp ↦ ⟨Metric.ball_subset_closedBall hp, hr_m⟩))).mul
          hψ_cd.continuous.continuousOn)
      exact (hc.congr fun p hp ↦ by rw [hut_eq p hp r hr_m]).aestronglyMeasurable hΩ_meas
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hs₀.1 hs₀.2)
      (eventually_of_mem (Ioo_mem_nhds hs₀.1 hs₀.2) fun r hr ↦
        ((hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun p hp ↦ ⟨Metric.ball_subset_closedBall hp, Ioo_subset_Icc_self hr⟩).mul
          hψ_cd.continuous.continuousOn).aestronglyMeasurable hΩ_meas)
      (integrableOn_ball_mul_cont
        (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun p hp ↦ ⟨hp, Ioo_subset_Icc_self hs₀⟩) hψ_cd.continuous)
      (hmeas s₀ hs₀)
      ((ae_restrict_mem hΩ_meas).mono fun p hp r hr ↦ by
        rw [hut_eq p hp r (Ioo_subset_Icc_self hr)]
        exact hB' (p, r) ⟨Metric.ball_subset_closedBall hp, Ioo_subset_Icc_self hr⟩)
      (integrable_const B')
      ((ae_restrict_mem hΩ_meas).mono fun p hp r hr ↦
        (((satisfiesReactionDiffusionND_iff _ _ _ _ _).mp
          (hu_pde p hp r (Ioo_subset_Icc_self hr))).1.hasDerivAt).mul_const (ψ p))).2
  refine le_mul_exp_of_deriv_le ht hM_cont hM_deriv fun s hs ↦ ?_
  have hs_mem : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
  have hgreen1 := TauCeti.PDE.greenFirstIdentity (by decide : 2 ≤ 2)
    hΩ hρ_cd hρ_pos hρ_zero hρ_norm (hu_c2 s hs_mem) (hψ_cd.of_le (by norm_num))
  have hgreen2 := TauCeti.PDE.greenFirstIdentity (by decide : 2 ≤ 2)
    hΩ hρ_cd hρ_pos hρ_zero hρ_norm (hψ_cd.of_le (by norm_num))
    ((hu_c2 s hs_mem).of_le (by norm_num))
  have hbnd1 : ∫ p, ψ p * ⟪gradient (fun q ↦ u q s) p, gradient ρ p⟫_ℝ
      ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 :=
    integral_eq_zero_of_ae ((TauCeti.PDE.ae_surfaceMeasure_frontier Ω).mono fun p hp ↦ by
      dsimp only [ψ, Pi.zero_apply]; rw [diskBesselMode_frontier_eq_zero hL0 hp, zero_mul])
  have hbnd2 : ∫ p, u p s * ⟪gradient ψ p, gradient ρ p⟫_ℝ
      ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 :=
    integral_eq_zero_of_ae ((TauCeti.PDE.ae_surfaceMeasure_frontier Ω).mono fun p hp ↦ by
      simp only [Pi.zero_apply, hu_bc p hp s hs_mem, zero_mul])
  have hlap_eq : ∫ p in Ω, Laplacian.laplacian (fun q ↦ u q s) p * ψ p =
      -(Real.besselJZero 1 / L) ^ 2 * M s := by
    have hinner : ∫ p in Ω, ⟪gradient (fun q ↦ u q s) p, gradient ψ p⟫_ℝ =
        ∫ p in Ω, ⟪gradient ψ p, gradient (fun q ↦ u q s) p⟫_ℝ :=
      setIntegral_congr_fun hΩ_meas fun p _ ↦ real_inner_comm _ _
    rw [hgreen1, hbnd1, sub_zero, hinner, ← sub_zero (-(∫ p in Ω, _)), ← hbnd2, ← hgreen2]
    dsimp [M]; rw [← integral_const_mul]
    exact setIntegral_congr_fun hΩ_meas fun p _ ↦ by
      change Laplacian.laplacian (diskBesselMode L) p * u p s =
        -(Real.besselJZero 1 / L) ^ 2 * (u p s * diskBesselMode L p)
      rw [laplacian_diskBesselMode]; ring
  have hi_lap := integrableOn_ball_mul_cont
    (hulap_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun p hp ↦ ⟨hp, hs_mem⟩) hψ_cd.continuous
  have hi_R := integrableOn_ball_mul_cont
    (hR_cont.comp_continuousOn (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun p hp ↦ ⟨hp, hs_mem⟩)) hψ_cd.continuous
  have hi_u := integrableOn_ball_mul_cont
    (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun p hp ↦ ⟨hp, hs_mem⟩) hψ_cd.continuous
  have hsplit : ∫ p in Ω, deriv (fun q ↦ u p q) s * ψ p =
      (∫ p in Ω, Laplacian.laplacian (fun q ↦ u q s) p * ψ p) + ∫ p in Ω, R (u p s) * ψ p := by
    rw [← integral_congr_ae ((ae_restrict_mem hΩ_meas).mono
      fun p hp ↦ by rw [hut_eq p hp s hs_mem, add_mul])]
    exact integral_add hi_lap hi_R
  have hR_le : ∫ p in Ω, R (u p s) * ψ p ≤ M s :=
    setIntegral_mono_on hi_R hi_u hΩ_meas fun p hp ↦
      mul_le_mul_of_nonneg_right (hR_sub (u p s) (hu_nonneg p hp s hs_mem))
        (diskBesselMode_pos hL0 hp).le
  rw [hsplit, hlap_eq]; linarith

/-- Kirchhoff parabolic comparison (`L < j_{0,1} / √(1 + β)`, line 217) on `B(0, L)` for
nonnegative classical solutions of `∂_t u = div(D(u) ∇u) + R(u)` (`D(u) = β / (u + β)`,
`R(u) = β (1 - u) ln(1 + u / β)`) with `u = 0` on `∂B(0, L)`. -/
theorem disk_nonlin_dirichlet_comparison {L β t u₀ : ℝ} (hβ : 0 < β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β)) (ht : 0 ≤ t) (hu₀ : 0 < u₀)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_nonneg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t, 0 ≤ u p s)
    (hu_pde : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β) u p s)
    (hu_bc : ∀ p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L),
      ∀ s ∈ Icc 0 t, u p s = 0)
    (hu_c2 : ∀ s ∈ Icc 0 t, ContDiff ℝ 2 (fun p ↦ u p s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t))
    (hu_init : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
      u p 0 ≤ β * (Real.exp (Real.log (1 + u₀ / β) *
        Real.besselJ 0 (Real.sqrt (1 + β) * ‖p‖)) - 1)) :
    ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      u p s ≤ β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * s) *
        Real.besselJ 0 (Real.sqrt (1 + β) * ‖p‖)) - 1) :=
  disk_nonlin_dirichlet_comparison_besselJ hβ hL0 hL ht hu₀ hu_nonneg hu_pde hu_bc hu_c2 hu_cont
    hu_init

/-- Finite-time Bessel-weighted mass decay (`exp(-β s)`) on `B(0, L)` (`L < j_{0,1}/√(1 + β)`,
line 217) for general nonnegative classical solutions of `∂_t u = div(D(u) ∇u) + R(u)` with
nonlinear diffusivity `D(u) = β / (u + β)` and reaction `R(u) = β (1 - u) ln(1 + u / β)`. -/
theorem disk_nonlin_dirichlet_weighted_decay {L β t : ℝ} (hβ : 0 < β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β)) (ht : 0 ≤ t)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_nonneg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t, 0 ≤ u p s)
    (hu_pde : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β) u p s)
    (hu_bc : ∀ p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L),
      ∀ s ∈ Icc 0 t, u p s = 0)
    (hu_c2 : ∀ s ∈ Icc 0 t, ContDiff ℝ 2 (fun p ↦ u p s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t)) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 t,
      ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, u p s * diskBesselMode L p ≤
        C * Real.exp (-β * s) *
          ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, diskBesselMode L p := by
  simpa only [diskBesselMode_apply] using disk_nonlin_dirichlet_weighted_decay_helper hβ hL0 hL ht
    hu_nonneg hu_pde hu_bc hu_c2 hu_cont

/-- Global uniform `O(exp(-β t))` extinction and Bessel-weighted mass decay on `B(0, L)`
(`L < j_{0,1} / √(1 + β)`, line 217) for general nonnegative classical solutions of
`∂_t u = div(D(u) ∇u) + R(u)` (`D(u) = β / (u + β)`, `R(u) = β (1 - u) ln(1 + u / β)`). -/
theorem disk_nonlin_dirichlet_extinction {L β : ℝ} (hβ : 0 < β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_nonneg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ t ≥ 0, 0 ≤ u p t)
    (hu_pde : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ t ≥ 0,
      SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β) u p t)
    (hu_bc : ∀ p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L),
      ∀ t ≥ 0, u p t = 0)
    (hu_c2 : ∀ t ≥ 0, ContDiff ℝ 2 (fun p ↦ u p t))
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Ici 0)) :
    ∃ C ≥ 0,
      (∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ t ≥ 0,
        u p t ≤ C * Real.exp (-β * t)) ∧
      (∀ t ≥ 0, ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
          u p t * diskBesselMode L p ≤
        C * Real.exp (-β * t) *
          ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, diskBesselMode L p) ∧
      (∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
        |u p t| < ε) := by
  simpa only [diskBesselMode_apply] using
    disk_nonlin_dirichlet_extinction_helper hβ hL0 hL hu_nonneg hu_pde hu_bc hu_c2 hu_cont

end Papers.arxiv_2202_08915

end
