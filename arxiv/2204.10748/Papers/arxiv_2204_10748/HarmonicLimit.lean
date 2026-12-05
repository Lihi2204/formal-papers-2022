/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10748.HarmonicDiscretization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Harmonic Oscillator Scaling Limit (`L_K → H`)

This module formalizes Proposition `convS` from Section 3.1 of Chazottes–Collet–Méléard
(`arXiv:2204.10748`): strong convergence in $L^2(\mathbb{R}; \mathbb{C})$ of the rescaled discrete
generator $Q_K \tilde{L}^{(K)} P_K f$ to the harmonic oscillator $\mathcal{H} f$ for $C^3$ functions
with exponentially decaying derivatives up to order $3$. It re-exports the discretization operators
$Q_K, P_K$ from `Papers.«arxiv-2204.10748».HarmonicDiscretization` and the harmonic oscillator
spectral theory from `Papers.«arxiv-2204.10748».HarmonicOperator`. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.discreteOpApply`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.memLp_diffHO_of_exp_decay`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.memℓp_discreteOpApply_projP`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_embedQ_discreteOpApply_projP_sub_diffHO`:
  convergence $\|Q_K \tilde{L}^{(K)} P_K f - \mathcal{H} f\|_{L^2} \to 0$ for $C^3$ functions
  with exponentially decaying derivatives up to order $3$.

## Source correspondence

* `\label{convS}`, `\label{LKL}`: `BirthDeathRates.discreteOpApply`,
  `BirthDeathRates.memℓp_discreteOpApply_projP`,
  `BirthDeathRates.tendsto_embedQ_discreteOpApply_projP_sub_diffHO`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2204_10748

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 0. Elementary Scaling and Calculus Helpers -/

private lemma rpow_quarter_mul_self (K : ℕ+) :
    (K : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt K := by
  rw [← Real.rpow_add (Nat.cast_pos.mpr K.pos), Real.sqrt_eq_rpow]; norm_num

private lemma rpow_quarter_pos (K : ℕ+) : 0 < (K : ℝ) ^ (1 / 4 : ℝ) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr K.pos) _

private lemma sqrt_pnat_pos (K : ℕ+) : 0 < Real.sqrt K :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr K.pos)

private lemma one_le_sqrt_pnat (K : ℕ+) : (1 : ℝ) ≤ Real.sqrt K :=
  Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast K.pos)

private lemma pnat_sub_one_cast {n : ℕ+} (hn : 1 < n) : ((n - 1 : ℕ+) : ℝ) = (n : ℝ) - 1 := by
  have h1 : 1 < (n : ℕ) := hn
  have hsub : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by simp [PNat.sub_coe, hn]
  rw [hsub, Nat.cast_sub (by omega : 1 ≤ (n : ℕ)), Nat.cast_one]

private lemma tendsto_pnatCast_atTop_atTop : Tendsto (fun K : ℕ+ ↦ (K : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  refine ⟨⟨Nat.ceil (max M 1), Nat.ceil_pos.mpr (by positivity)⟩, fun K hK ↦ ?_⟩
  have h3 : (Nat.ceil (max M 1) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  linarith [le_max_left M 1, Nat.le_ceil (max M 1)]

private lemma tendsto_log_pow_div_rpow (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun K : ℕ+ ↦ (Real.log K) ^ m / (K : ℝ) ^ s) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hs).tendsto_div_nhds_zero.comp
    tendsto_pnatCast_atTop_atTop
  exact h.congr fun K ↦ by simp only [Function.comp_apply, Real.rpow_natCast]

private lemma l2Fun_norm_sq_eq_integral (g : l2Fun) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖(g : ℝ → ℂ) x‖ ^ 2 := by
  have hint : Integrable (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ ^ 2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hinner : ⟪g, g⟫_ℂ = Complex.ofRealCLM (∫ x : ℝ, ‖(g : ℝ → ℂ) x‖ ^ 2) := by
    rw [L2.inner_def, ← Complex.ofRealCLM.integral_comp_comm hint]
    congr 1; ext x
    rw [inner_self_eq_norm_sq_to_K, Complex.ofRealCLM_apply]; push_cast; rfl
  have hre : (⟪g, g⟫_ℂ).re = ∫ x : ℝ, ‖(g : ℝ → ℂ) x‖ ^ 2 := by
    rw [hinner, Complex.ofRealCLM_apply, Complex.ofReal_re]
  rw [← hre]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm


/-! ### 3. Proposition `convS`: Strong Convergence $Q_K \tilde{L}^{(K)} P_K f \to \mathcal{H} f$ -/

section ConvergenceConvS

private lemma second_diff_sub_second_deriv_le {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f)
    {M : ℝ} (hM : ∀ z : ℝ, ‖iteratedDeriv 3 f z‖ ≤ M) (y : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖(f (y + h) - 2 * f y + f (y - h)) - ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) y‖ ≤ M * h ^ 3 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hf1 : ContDiff ℝ 2 (deriv f) := hf.deriv' (n := 2)
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := hf1.deriv' (n := 1)
  have h3eq : ∀ z : ℝ, deriv (deriv (deriv f)) z = iteratedDeriv 3 f z := fun z ↦ by
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hftc : ∀ c : ℝ, f (c + h) - f c = ∫ t in (0 : ℝ)..h, deriv f (c + t) := fun c ↦ by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ f (c + t)) (f' := fun t : ℝ ↦ deriv f (c + t)) (a := 0) (b := h)
      (fun t _ ↦ by
        have hd := (hf.differentiable (by norm_num) (c + t)).hasDerivAt.scomp t
          ((hasDerivAt_id t).const_add c)
        simpa only [Function.comp_def, one_smul] using hd)
      ((hf1.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h)
    simpa only [add_zero] using h1.symm
  have hconst_int : ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) y =
      ∫ _ in (0 : ℝ)..h, (h : ℂ) * deriv (deriv f) y := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, ← sq]
  have hint_a : IntervalIntegrable (fun t : ℝ ↦ deriv f (y + t)) volume 0 h :=
    (hf1.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  have hint_b : IntervalIntegrable (fun t : ℝ ↦ deriv f (y - h + t)) volume 0 h :=
    (hf1.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  have hdiff : (f (y + h) - 2 * f y + f (y - h)) - ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) y =
      ∫ t in (0 : ℝ)..h, ((deriv f (y + t) - deriv f (y - h + t)) -
        (h : ℂ) * deriv (deriv f) y) := by
    have h2 : f y - f (y - h) = ∫ t in (0 : ℝ)..h, deriv f (y - h + t) := by
      simpa only [sub_add_cancel] using hftc (y - h)
    rw [show f (y + h) - 2 * f y + f (y - h) = (f (y + h) - f y) - (f y - f (y - h)) by ring,
      hftc y, h2, hconst_int, ← intervalIntegral.integral_sub hint_a hint_b,
      ← intervalIntegral.integral_sub (hint_a.sub hint_b) intervalIntegrable_const]
  rw [hdiff]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * h ^ 2)
    fun t ht ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_pos hh]; ring)
  rw [Set.uIoc_of_le hh.le] at ht
  have hinner : deriv f (y + t) - deriv f (y - h + t) =
      ∫ u in (0 : ℝ)..h, deriv (deriv f) (y - h + t + u) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ deriv f (y - h + t + u))
      (f' := fun u : ℝ ↦ deriv (deriv f) (y - h + t + u)) (a := 0) (b := h)
      (fun u _ ↦ by
        have hd := (hf1.differentiable (by norm_num) _).hasDerivAt.scomp u
          ((hasDerivAt_id u).const_add (y - h + t))
        simpa only [Function.comp_def, one_smul, id_eq] using hd)
      ((hf2.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h)
    simpa only [show y - h + t + h = y + t by ring, add_zero] using h1.symm
  have hconst_u : (h : ℂ) * deriv (deriv f) y = ∫ _ in (0 : ℝ)..h, deriv (deriv f) y := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ deriv (deriv f) (y - h + t + u)) volume 0 h :=
    (hf2.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  rw [hinner, hconst_u, ← intervalIntegral.integral_sub hint_u intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * h) fun u hu ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_pos hh]; ring)
  rw [Set.uIoc_of_le hh.le] at hu
  have hmv := (convex_uIcc y (y - h + t + u)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hf2.differentiable one_ne_zero z) (fun z _ ↦ by rw [h3eq z]; exact hM z)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, show y - h + t + u - y = t + u - h by ring] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩) hM0)

private lemma exists_local_c2_bounds {g : ℝ → ℝ}
    (hg_diff : DifferentiableOn ℝ g (Set.Ici 0))
    (hg_diff2 : DifferentiableOn ℝ (derivWithin g (Set.Ici 0)) (Set.Ici 0))
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hg₀ : 0 < g x₀) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) x₀, ∃ L > 0, ∃ C₂ > 0, ∀ y ∈ Set.Icc (x₀ - δ) (x₀ + δ),
      g x₀ / 2 ≤ g y ∧ g y ≤ 2 * g x₀ ∧
        (∀ z ∈ Set.Icc (x₀ - δ) (x₀ + δ),
          |g y - g z| ≤ L * |y - z| ∧
            |(g y - g z) - deriv g x₀ * (y - z)| ≤ C₂ * max |y - x₀| |z - x₀| * |y - z|) := by
  have hd_diff2 := hg_diff2.differentiableAt (Ici_mem_nhds hx₀)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hd_diff2.hasDerivAt).bound zero_lt_one)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp
    (hg_diff.differentiableAt (Ici_mem_nhds hx₀)).continuousAt (g x₀ / 2) (half_pos hg₀)
  let δ : ℝ := min (min (x₀ / 2) (δ₀ / 2)) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hx₀) (half_pos hδ₀)) (half_pos hδ₁)
  have hδ_lt : δ < x₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hx₀)
  let C₂ : ℝ := |deriv (derivWithin g (Set.Ici 0)) x₀| + 1
  let L : ℝ := |deriv g x₀| + C₂ * δ + 1
  have hC₂_pos : 0 < C₂ := by positivity
  have hpos_Icc : ∀ u ∈ Set.Icc (x₀ - δ) (x₀ + δ), 0 < u := fun _ hu ↦
    lt_of_lt_of_le (sub_pos.mpr hδ_lt) hu.1
  have hdw_eq : ∀ u ∈ Set.Icc (x₀ - δ) (x₀ + δ), derivWithin g (Set.Ici 0) u = deriv g u :=
    fun u hu ↦ ((hg_diff.differentiableAt
      (Ici_mem_nhds (hpos_Icc u hu))).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 u (hpos_Icc u hu).le)
  have hderiv_sub : ∀ u ∈ Set.Icc (x₀ - δ) (x₀ + δ), |deriv g u - deriv g x₀| ≤ C₂ * |u - x₀| := by
    intro u hu
    have hb := hball (y := u) (by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, hdw_eq u hu,
      hdw_eq x₀ ⟨by linarith, by linarith⟩, smul_eq_mul] at hb
    calc |deriv g u - deriv g x₀|
        ≤ |deriv g u - deriv g x₀ - (u - x₀) * deriv (derivWithin g (Set.Ici 0)) x₀| +
            |(u - x₀) * deriv (derivWithin g (Set.Ici 0)) x₀| := by
          simpa only [sub_add_cancel] using abs_add_le
            (deriv g u - deriv g x₀ - (u - x₀) * deriv (derivWithin g (Set.Ici 0)) x₀)
            ((u - x₀) * deriv (derivWithin g (Set.Ici 0)) x₀)
      _ ≤ |u - x₀| + |u - x₀| * |deriv (derivWithin g (Set.Ici 0)) x₀| := by
          rw [abs_mul]; exact add_le_add hb le_rfl
      _ = C₂ * |u - x₀| := by dsimp only [C₂]; ring
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, L, by positivity, C₂, hC₂_pos, fun y hy ↦ ?_⟩
  have hgy := hball₁ (x := y) (by
    rw [Real.dist_eq, abs_lt]; have hle : δ ≤ δ₁ / 2 := min_le_right _ _
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [Real.dist_eq, abs_lt] at hgy
  refine ⟨by linarith [hgy.1], by linarith [hgy.2], fun z hz ↦ ?_⟩
  have hsub_Icc : Set.uIcc z y ⊆ Set.Icc (x₀ - δ) (x₀ + δ) := Set.uIcc_subset_Icc hz hy
  have hdiff_u : ∀ u ∈ Set.uIcc z y, DifferentiableAt ℝ g u := fun u hu ↦
    hg_diff.differentiableAt (Ici_mem_nhds (hpos_Icc u (hsub_Icc hu)))
  refine ⟨?_, ?_⟩
  · have hmv := (convex_uIcc z y).norm_image_sub_le_of_norm_deriv_le hdiff_u (C := L) (fun u hu ↦ by
      have huI := hsub_Icc hu
      have hud : |u - x₀| ≤ δ := abs_le.mpr ⟨by linarith [huI.1], by linarith [huI.2]⟩
      rw [Real.norm_eq_abs]
      have h1 := hderiv_sub u huI; have h2 := abs_sub_abs_le_abs_sub (deriv g u) (deriv g x₀)
      dsimp only [L]; nlinarith) Set.left_mem_uIcc Set.right_mem_uIcc
    simpa only [Real.norm_eq_abs] using hmv
  · let hfun : ℝ → ℝ := fun u ↦ g u - deriv g x₀ * u
    have hh_diff : ∀ u ∈ Set.uIcc z y, DifferentiableAt ℝ hfun u := fun u hu ↦
      (hdiff_u u hu).sub (differentiableAt_const _ |>.mul differentiableAt_id)
    have hh_deriv : ∀ u ∈ Set.uIcc z y, deriv hfun u = deriv g u - deriv g x₀ := fun u hu ↦ by
      have hd : HasDerivAt hfun (deriv g u - deriv g x₀ * 1) u :=
        (hdiff_u u hu).hasDerivAt.sub ((hasDerivAt_id u).const_mul (deriv g x₀))
      simpa only [mul_one] using hd.deriv
    have hmv := (convex_uIcc z y).norm_image_sub_le_of_norm_deriv_le hh_diff
      (C := C₂ * max |y - x₀| |z - x₀|) (fun u hu ↦ by
        rw [hh_deriv u hu, Real.norm_eq_abs]
        have hu_max : |u - x₀| ≤ max |y - x₀| |z - x₀| := by
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_le]; exact ⟨by linarith [neg_abs_le (z - x₀), le_max_right |y - x₀| |z - x₀|],
              by linarith [le_abs_self (y - x₀), le_max_left |y - x₀| |z - x₀|]⟩
          · rw [abs_le]; exact ⟨by linarith [neg_abs_le (y - x₀), le_max_left |y - x₀| |z - x₀|],
              by linarith [le_abs_self (z - x₀), le_max_right |y - x₀| |z - x₀|]⟩
        exact (hderiv_sub u (hsub_Icc hu)).trans (mul_le_mul_of_nonneg_left hu_max hC₂_pos.le))
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have heq : hfun y - hfun z = (g y - g z) - deriv g x₀ * (y - z) := by dsimp only [hfun]; ring
    rwa [heq] at hmv

private lemma abs_sqrt_mul_sub_le {b₀ u v η : ℝ} (hb₀ : 0 ≤ b₀ - η)
    (hu : |u - b₀| ≤ η) (hv : |v - b₀| ≤ η) : |Real.sqrt (u * v) - b₀| ≤ η := by
  rw [abs_le] at hu hv ⊢
  exact ⟨by linarith [Real.sqrt_sq hb₀ ▸ Real.sqrt_le_sqrt (by nlinarith : (b₀ - η) ^ 2 ≤ u * v)],
    by linarith [Real.sqrt_sq (by linarith : 0 ≤ b₀ + η) ▸
      Real.sqrt_le_sqrt (by nlinarith : u * v ≤ (b₀ + η) ^ 2)]⟩

private lemma convS_cell_avg_bounds {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) {A : ℝ} (hA : 0 < A)
    (hf0 : ∀ z, ‖f z‖ ≤ A) (hf1 : ∀ z, ‖deriv f z‖ ≤ A)
    (hf3 : ∀ z, ‖iteratedDeriv 3 f z‖ ≤ A) (hfLp : MemLp f 2 (volume : Measure ℝ))
    (K n : ℕ+) (hn : 1 < n) {x : ℝ} (hxn : x ∈ R.cellInterval K n) :
    let h : ℝ := (Real.sqrt K)⁻¹
    let U : ℕ+ → ℂ := fun m ↦ Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * (R.projP K (hfLp.toLp f)) m
    ‖(U (n + 1) - 2 * U n + U (n - 1)) - ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) x‖ ≤ 2 * A * h ^ 3 ∧
      ‖U (n + 1) - U (n - 1)‖ ≤ 2 * A * h ∧ ‖U n - f x‖ ≤ A * h ∧ ‖U n‖ ≤ A := by
  intro h U
  have hs := sqrt_pnat_pos K; have hh_pos : 0 < h := inv_pos.mpr hs
  let xn : ℝ := (n : ℝ) * h - R.xStar * Real.sqrt K
  have hxn_diff : |x - xn| ≤ h / 2 := R.cellInterval_abs_sub_center hxn
  have hU_shift : ∀ m : ℕ+, U m = Complex.ofReal h⁻¹ *
      ∫ s in (-(h / 2))..(h / 2), f (((m : ℝ) * h - R.xStar * Real.sqrt K) + s) := by
    intro m; dsimp only [U]
    rw [R.projP_toLp_apply_eq_setIntegral K hfLp m, ← mul_assoc, ← Complex.ofReal_mul,
      rpow_quarter_mul_self, show h⁻¹ = Real.sqrt K by dsimp only [h]; exact inv_inv _]
    congr 1; let cm : ℝ := (m : ℝ) * h - R.xStar * Real.sqrt K
    rw [R.cellInterval_def,
      show ((m : ℝ) - 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K = -(h / 2) + cm by
        dsimp only [cm, h]; ring,
      show ((m : ℝ) + 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K = (h / 2) + cm by
        dsimp only [cm, h]; ring,
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(h / 2) + cm ≤ h / 2 + cm),
      ← intervalIntegral.integral_comp_add_right (f := f) cm]
    congr 1; ext s; rw [add_comm]
  have hU_int : ∀ c : ℝ, IntervalIntegrable (fun s : ℝ ↦ f (c + s)) volume (-(h / 2)) (h / 2) :=
    fun c ↦ (hf.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have havg_bound : ∀ {g : ℝ → ℂ} {C : ℝ}, 0 ≤ C →
      (∀ s ∈ Set.Ioc (-(h / 2)) (h / 2), ‖g s‖ ≤ C) →
      ‖Complex.ofReal h⁻¹ * ∫ s in (-(h / 2))..(h / 2), g s‖ ≤ C := by
    intro g C _ hpt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s hs ↦
      hpt s (Set.uIoc_of_le (by linarith : -(h / 2) ≤ h / 2) ▸ hs)
    rw [show h / 2 - -(h / 2) = h by ring, abs_of_pos hh_pos] at hi
    exact (mul_le_mul_of_nonneg_left hi (inv_pos.mpr hh_pos).le).trans_eq
      (by field_simp [hh_pos.ne'])
  have hconst_int : ∀ c : ℂ, c = Complex.ofReal h⁻¹ * ∫ _ in (-(h / 2))..(h / 2), c := fun c ↦ by
    rw [intervalIntegral.integral_const, show h / 2 - -(h / 2) = h by ring, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hh_pos.ne', Complex.ofReal_one, one_mul]
  have hc_p : (((n + 1 : ℕ+) : ℝ) * h - R.xStar * Real.sqrt K) = xn + h := by
    simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; dsimp only [xn]; ring
  have hc_m : (((n - 1 : ℕ+) : ℝ) * h - R.xStar * Real.sqrt K) = xn - h := by
    rw [pnat_sub_one_cast hn]; dsimp only [xn]; ring
  have hdist_s : ∀ s ∈ Set.Ioc (-(h / 2)) (h / 2), |xn + s - x| ≤ h := fun s hs ↦ by
    rw [show xn + s - x = -(x - xn) + s by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; have hs_abs : |s| ≤ h / 2 := abs_le.mpr ⟨hs.1.le, hs.2⟩; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU_shift (n + 1), hU_shift n, hU_shift (n - 1), hc_p, hc_m,
      hconst_int (((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) x)]
    have hcomb : Complex.ofReal h⁻¹ * (∫ s in (-(h / 2))..(h / 2), f (xn + h + s)) -
          2 * (Complex.ofReal h⁻¹ * (∫ s in (-(h / 2))..(h / 2), f (xn + s))) +
          Complex.ofReal h⁻¹ * (∫ s in (-(h / 2))..(h / 2), f (xn - h + s)) -
          Complex.ofReal h⁻¹ * (∫ _ in (-(h / 2))..(h / 2), ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) x) =
        Complex.ofReal h⁻¹ * ∫ s in (-(h / 2))..(h / 2),
          (f (xn + h + s) - 2 * f (xn + s) + f (xn - h + s) -
            ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) x) := by
      rw [show Complex.ofReal h⁻¹ * (∫ s in (-(h / 2))..(h / 2), f (xn + h + s)) -
            2 * (Complex.ofReal h⁻¹ * (∫ s in (-(h / 2))..(h / 2), f (xn + s))) +
            Complex.ofReal h⁻¹ * (∫ s in (-(h / 2))..(h / 2), f (xn - h + s)) -
            Complex.ofReal h⁻¹ * (∫ _ in (-(h / 2))..(h / 2),
              ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) x) =
          Complex.ofReal h⁻¹ * ((∫ s in (-(h / 2))..(h / 2), f (xn + h + s)) -
            2 * (∫ s in (-(h / 2))..(h / 2), f (xn + s)) +
            (∫ s in (-(h / 2))..(h / 2), f (xn - h + s)) -
            (∫ _ in (-(h / 2))..(h / 2), ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) x)) by ring,
        ← intervalIntegral.integral_const_mul 2,
        ← intervalIntegral.integral_sub (hU_int (xn + h)) ((hU_int xn).const_mul 2),
        ← intervalIntegral.integral_add ((hU_int (xn + h)).sub ((hU_int xn).const_mul 2))
          (hU_int (xn - h)),
        ← intervalIntegral.integral_sub
          (((hU_int (xn + h)).sub ((hU_int xn).const_mul 2)).add (hU_int (xn - h)))
          intervalIntegrable_const]
    rw [hcomb]
    refine havg_bound (by positivity) fun s hs ↦ ?_
    have hsd := second_diff_sub_second_deriv_le hf hf3 (xn + s) hh_pos
    have hf2_diff : ‖deriv (deriv f) (xn + s) - deriv (deriv f) x‖ ≤ A * h := by
      have hmv := (convex_uIcc x (xn + s)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ ((hf.deriv' (n := 2)).deriv' (n := 1)).differentiable one_ne_zero z)
        (fun z _ ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hf3 z)
        Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left (hdist_s s hs) hA.le)
    rw [show f (xn + h + s) - 2 * f (xn + s) + f (xn - h + s) -
          ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) x =
        (f (xn + s + h) - 2 * f (xn + s) + f (xn + s - h) -
          ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) (xn + s)) +
          ((h ^ 2 : ℝ) : ℂ) * (deriv (deriv f) (xn + s) - deriv (deriv f) x) by
      rw [show xn + h + s = xn + s + h by ring, show xn - h + s = xn + s - h by ring]; ring]
    have h2_le : ‖((h ^ 2 : ℝ) : ℂ) * (deriv (deriv f) (xn + s) - deriv (deriv f) x)‖ ≤
        A * h ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
      exact (mul_le_mul_of_nonneg_left hf2_diff (sq_nonneg h)).trans_eq (by ring)
    exact (norm_add_le _ _).trans (by linarith)
  · rw [hU_shift (n + 1), hU_shift (n - 1), hc_p, hc_m, ← mul_sub,
      ← intervalIntegral.integral_sub (hU_int (xn + h)) (hU_int (xn - h))]
    refine havg_bound (by positivity) fun s _ ↦ ?_
    have hmv := (convex_uIcc (xn - h + s) (xn + h + s)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hf.differentiable (by norm_num) z) (fun z _ ↦ hf1 z)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, show xn + h + s - (xn - h + s) = 2 * h by ring,
      abs_of_pos (by positivity)] at hmv
    linarith
  · rw [hU_shift n, hconst_int (f x), ← mul_sub,
      ← intervalIntegral.integral_sub (hU_int xn) intervalIntegrable_const]
    refine havg_bound (by positivity) fun s hs ↦ ?_
    have hmv := (convex_uIcc x (xn + s)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hf.differentiable (by norm_num) z) (fun z _ ↦ hf1 z)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (hdist_s s hs) hA.le)
  · rw [hU_shift n]; exact havg_bound hA.le fun s _ ↦ hf0 (xn + s)

private lemma convS_coeff_bounds_ab {δb δd Lb Ld C2b C2d : ℝ}
    (hδb : δb ∈ Set.Ioo (0 : ℝ) R.xStar) (hδd : δd ∈ Set.Ioo (0 : ℝ) R.xStar)
    (hLb : 0 < Lb) (_hLd : 0 < Ld) (_hC2b : 0 < C2b) (_hC2d : 0 < C2d)
    (hloc_b : ∀ y ∈ Set.Icc (R.xStar - δb) (R.xStar + δb),
      R.b R.xStar / 2 ≤ R.b y ∧ R.b y ≤ 2 * R.b R.xStar ∧
        ∀ z ∈ Set.Icc (R.xStar - δb) (R.xStar + δb), |R.b y - R.b z| ≤ Lb * |y - z| ∧
          |(R.b y - R.b z) - deriv R.b R.xStar * (y - z)| ≤
            C2b * max |y - R.xStar| |z - R.xStar| * |y - z|)
    (hloc_d : ∀ y ∈ Set.Icc (R.xStar - δd) (R.xStar + δd),
      R.d R.xStar / 2 ≤ R.d y ∧ R.d y ≤ 2 * R.d R.xStar ∧
        ∀ z ∈ Set.Icc (R.xStar - δd) (R.xStar + δd), |R.d y - R.d z| ≤ Ld * |y - z| ∧
          |(R.d y - R.d z) - deriv R.d R.xStar * (y - z)| ≤
            C2d * max |y - R.xStar| |z - R.xStar| * |y - z|) :
    ∃ L > 0, L = max Lb Ld ∧ ∀ (K n : ℕ+), 1 < n → ∀ {x RK : ℝ}, 0 ≤ RK → |x| ≤ RK →
      x ∈ R.cellInterval K n →
      (RK + 2) / Real.sqrt K ≤ min (min δb δd) (R.b R.xStar / (2 * max Lb Ld)) →
      |(Real.sqrt K)⁻¹ ^ 2 *
          ((Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
            Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n)) / 2) - R.b R.xStar| ≤
        L * ((Real.sqrt K)⁻¹ * (RK + 2)) ∧
      |Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
          Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n)| ≤ 4 * L := by
  obtain ⟨L, hL_pos, hL_eq⟩ : ∃ L > 0, L = max Lb Ld :=
    ⟨_, lt_of_lt_of_le hLb (le_max_left _ _), rfl⟩
  obtain ⟨b₀, hb₀_pos, hb₀_eq⟩ : ∃ b₀ > 0, b₀ = R.b R.xStar := ⟨_, R.b_pos R.xStar_pos, rfl⟩
  refine ⟨L, hL_pos, hL_eq, fun K n hn {x RK} hRK hxR hxn hKδ ↦ ?_⟩
  rw [← hL_eq] at hKδ
  rw [← hb₀_eq]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hh_pos : 0 < (Real.sqrt K)⁻¹ := inv_pos.mpr (sqrt_pnat_pos K)
  have hh_le1 : (Real.sqrt K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt_pnat K)
  have hh_sq : ((Real.sqrt K)⁻¹) ^ 2 = (K : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hKpos.le]
  let xn : ℝ := (n : ℝ) * (Real.sqrt K)⁻¹ - R.xStar * Real.sqrt K
  have hxn_diff : |x - xn| ≤ (Real.sqrt K)⁻¹ / 2 := R.cellInterval_abs_sub_center hxn
  have hxn_le : |xn| ≤ RK + 1 := by
    have := abs_sub_abs_le_abs_sub xn x; rw [abs_sub_comm x xn] at hxn_diff; linarith
  let y0 : ℝ := (n : ℝ) / K; let yP : ℝ := ((n + 1 : ℕ+) : ℝ) / K
  let yM : ℝ := ((n - 1 : ℕ+) : ℝ) / K
  have hy0_eq : y0 - R.xStar = (Real.sqrt K)⁻¹ * xn := by
    dsimp only [y0, xn]
    have hsq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hKpos.le
    field_simp [(sqrt_pnat_pos K).ne', hKpos.ne']; nlinarith
  have hyp_eq : yP - R.xStar = (Real.sqrt K)⁻¹ * xn + ((Real.sqrt K)⁻¹) ^ 2 := by
    dsimp only [yP]; simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
    rw [add_div, ← hy0_eq, hh_sq]; dsimp only [y0]; ring
  have hym_eq : yM - R.xStar = (Real.sqrt K)⁻¹ * xn - ((Real.sqrt K)⁻¹) ^ 2 := by
    dsimp only [yM]; rw [pnat_sub_one_cast hn, sub_div, ← hy0_eq, hh_sq]; dsimp only [y0]; ring
  have hrad : (Real.sqrt K)⁻¹ * (RK + 2) ≤ min (min δb δd) (b₀ / (2 * L)) := by
    rw [hb₀_eq, mul_comm]; simpa only [div_eq_mul_inv] using hKδ
  have hsq_le : ((Real.sqrt K)⁻¹) ^ 2 ≤ (Real.sqrt K)⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_left hh_pos.le hh_le1
  have hy0_abs : |y0 - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) := by
    rw [hy0_eq, abs_mul, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
  have hyp_abs : |yP - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) := by
    rw [hyp_eq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hh_pos, abs_of_nonneg (sq_nonneg ((Real.sqrt K)⁻¹))]
    have h1 : (Real.sqrt K)⁻¹ * |xn| ≤ (Real.sqrt K)⁻¹ * (RK + 1) :=
      mul_le_mul_of_nonneg_left hxn_le hh_pos.le
    linarith
  have hym_abs : |yM - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) := by
    rw [hym_eq]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hh_pos, abs_of_nonneg (sq_nonneg ((Real.sqrt K)⁻¹))]
    have h1 : (Real.sqrt K)⁻¹ * |xn| ≤ (Real.sqrt K)⁻¹ * (RK + 1) :=
      mul_le_mul_of_nonneg_left hxn_le hh_pos.le
    linarith
  have hmem_b : ∀ y, |y - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) →
      y ∈ Set.Icc (R.xStar - δb) (R.xStar + δb) := fun _ hy ↦ by
    have h1 := abs_le.mp (hy.trans ((hrad.trans (min_le_left _ _)).trans (min_le_left _ _)))
    exact ⟨by linarith, by linarith⟩
  have hmem_d : ∀ y, |y - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) →
      y ∈ Set.Icc (R.xStar - δd) (R.xStar + δd) := fun _ hy ↦ by
    have h1 := abs_le.mp (hy.trans ((hrad.trans (min_le_left _ _)).trans (min_le_right _ _)))
    exact ⟨by linarith, by linarith⟩
  have hxstar_b : R.xStar ∈ Set.Icc (R.xStar - δb) (R.xStar + δb) :=
    ⟨by linarith [hδb.1], by linarith [hδb.1]⟩
  have hxstar_d : R.xStar ∈ Set.Icc (R.xStar - δd) (R.xStar + δd) :=
    ⟨by linarith [hδd.1], by linarith [hδd.1]⟩
  have hb_y0 := hloc_b y0 (hmem_b y0 hy0_abs); have hb_ym := hloc_b yM (hmem_b yM hym_abs)
  have hd_y0 := hloc_d y0 (hmem_d y0 hy0_abs); have hd_yp := hloc_d yP (hmem_d yP hyp_abs)
  have hLb_L : Lb ≤ L := hL_eq ▸ le_max_left _ _
  have hLd_L : Ld ≤ L := hL_eq ▸ le_max_right _ _
  have hby0_sub : |R.b y0 - b₀| ≤ L * ((Real.sqrt K)⁻¹ * (RK + 2)) :=
    hb₀_eq ▸ ((hb_y0.2.2 R.xStar hxstar_b).1).trans
      (mul_le_mul hLb_L hy0_abs (abs_nonneg _) hL_pos.le)
  have hbym_sub : |R.b yM - b₀| ≤ L * ((Real.sqrt K)⁻¹ * (RK + 2)) :=
    hb₀_eq ▸ ((hb_ym.2.2 R.xStar hxstar_b).1).trans
      (mul_le_mul hLb_L hym_abs (abs_nonneg _) hL_pos.le)
  have hdy0_sub : |R.d y0 - b₀| ≤ L * ((Real.sqrt K)⁻¹ * (RK + 2)) := by
    rw [hb₀_eq, R.b_eq_d_xStar]
    exact ((hd_y0.2.2 R.xStar hxstar_d).1).trans
      (mul_le_mul hLd_L hy0_abs (abs_nonneg _) hL_pos.le)
  have hdyp_sub : |R.d yP - b₀| ≤ L * ((Real.sqrt K)⁻¹ * (RK + 2)) := by
    rw [hb₀_eq, R.b_eq_d_xStar]
    exact ((hd_yp.2.2 R.xStar hxstar_d).1).trans
      (mul_le_mul hLd_L hyp_abs (abs_nonneg _) hL_pos.le)
  have hη_le : L * ((Real.sqrt K)⁻¹ * (RK + 2)) ≤ b₀ / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp (hrad.trans (min_le_right _ _))
    linarith
  have ha_sc : ∀ u v : ℝ,
      ((Real.sqrt K)⁻¹) ^ 2 * Real.sqrt ((K : ℝ) * u * ((K : ℝ) * v)) = Real.sqrt (u * v) :=
    fun u v ↦ by
      rw [hh_sq, show (K : ℝ) * u * ((K : ℝ) * v) = (K : ℝ) ^ 2 * (u * v) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKpos.le, ← mul_assoc,
        inv_mul_cancel₀ hKpos.ne', one_mul]
  have hap_sub : |((Real.sqrt K)⁻¹) ^ 2 * Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) - b₀| ≤
      L * ((Real.sqrt K)⁻¹ * (RK + 2)) := by
    rw [R.lambdaRate_def, R.muRate_def, ha_sc]
    exact abs_sqrt_mul_sub_le (by linarith) hby0_sub hdyp_sub
  have ham_sub : |((Real.sqrt K)⁻¹) ^ 2 * Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) - b₀| ≤
      L * ((Real.sqrt K)⁻¹ * (RK + 2)) := by
    rw [R.lambdaRate_def, R.muRate_def, ha_sc]
    exact abs_sqrt_mul_sub_le (by linarith) hbym_sub hdy0_sub
  refine ⟨?_, ?_⟩
  · rw [show ((Real.sqrt K)⁻¹) ^ 2 *
          ((Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
            Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n)) / 2) - b₀ =
        ((((Real.sqrt K)⁻¹) ^ 2 * Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) - b₀) +
          (((Real.sqrt K)⁻¹) ^ 2 * Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) - b₀)) / 2 by
        ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans (by linarith)
  · have haP_pos : 0 < R.lambdaRate K n * R.muRate K (n + 1) :=
      mul_pos (R.lambdaRate_pos K n) (R.muRate_pos K (n + 1))
    have haM_pos : 0 < R.lambdaRate K (n - 1) * R.muRate K n :=
      mul_pos (R.lambdaRate_pos K (n - 1)) (R.muRate_pos K n)
    have hsum_pos : 0 < Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
        Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) :=
      add_pos (Real.sqrt_pos.mpr haP_pos) (Real.sqrt_pos.mpr haM_pos)
    have hsum_ge : (K : ℝ) * b₀ ≤ Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
        Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) := by
      have h1 : b₀ / 2 ≤ ((Real.sqrt K)⁻¹) ^ 2 *
          Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) := by linarith [abs_le.mp hap_sub]
      have h2 : b₀ / 2 ≤ ((Real.sqrt K)⁻¹) ^ 2 *
          Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) := by linarith [abs_le.mp ham_sub]
      have h3 : (K : ℝ) * (((Real.sqrt K)⁻¹) ^ 2 *
          (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
            Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n))) =
          Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
            Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) := by
        rw [hh_sq, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
      have h12 : b₀ ≤ ((Real.sqrt K)⁻¹) ^ 2 *
          (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
            Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n)) := by linarith
      exact (mul_le_mul_of_nonneg_left h12 hKpos.le).trans_eq h3
    have hrat : Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
        Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) =
        (R.lambdaRate K n * R.muRate K (n + 1) -
          R.lambdaRate K (n - 1) * R.muRate K n) /
          (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
            Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n)) := by
      rw [eq_div_iff hsum_pos.ne', mul_comm, ← sq_sub_sq,
        Real.sq_sqrt haP_pos.le, Real.sq_sqrt haM_pos.le]
    have hd_step : |R.d yP - R.d y0| ≤ L * (K : ℝ)⁻¹ := by
      have h1 := ((hd_yp.2.2 y0 (hmem_d y0 hy0_abs)).1).trans
        (mul_le_mul_of_nonneg_right hLd_L (abs_nonneg _))
      rwa [show yP - y0 = (K : ℝ)⁻¹ by
          rw [← sub_sub_sub_cancel_right yP y0 R.xStar, hyp_eq, hy0_eq]; ring_nf; exact hh_sq,
        abs_of_pos (inv_pos.mpr hKpos)] at h1
    have hb_step : |R.b y0 - R.b yM| ≤ L * (K : ℝ)⁻¹ := by
      have h1 := ((hb_y0.2.2 yM (hmem_b yM hym_abs)).1).trans
        (mul_le_mul_of_nonneg_right hLb_L (abs_nonneg _))
      rwa [show y0 - yM = (K : ℝ)⁻¹ by
          rw [← sub_sub_sub_cancel_right y0 yM R.xStar, hy0_eq, hym_eq]; ring_nf; exact hh_sq,
        abs_of_pos (inv_pos.mpr hKpos)] at h1
    have hnum : |R.lambdaRate K n * R.muRate K (n + 1) -
        R.lambdaRate K (n - 1) * R.muRate K n| ≤ 4 * b₀ * L * (K : ℝ) := by
      rw [R.lambdaRate_def, R.muRate_def, R.lambdaRate_def, R.muRate_def]
      change |(K : ℝ) * R.b y0 * ((K : ℝ) * R.d yP) - (K : ℝ) * R.b yM * ((K : ℝ) * R.d y0)| ≤ _
      rw [show (K : ℝ) * R.b y0 * ((K : ℝ) * R.d yP) - (K : ℝ) * R.b yM * ((K : ℝ) * R.d y0) =
          (K : ℝ) ^ 2 * (R.b y0 * (R.d yP - R.d y0) + (R.b y0 - R.b yM) * R.d y0) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hby0_ub : |R.b y0| ≤ 2 * b₀ := by
        rw [abs_of_pos (by linarith [hb_y0.1, hb₀_eq])]; exact hb₀_eq ▸ hb_y0.2.1
      have hdy0_ub : |R.d y0| ≤ 2 * b₀ := by
        rw [abs_of_pos (by linarith [hd_y0.1, R.b_eq_d_xStar, hb₀_eq])]
        exact hb₀_eq ▸ R.b_eq_d_xStar ▸ hd_y0.2.1
      have htri : |R.b y0 * (R.d yP - R.d y0) + (R.b y0 - R.b yM) * R.d y0| ≤
          4 * b₀ * (L * (K : ℝ)⁻¹) :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          linarith [mul_le_mul hby0_ub hd_step (abs_nonneg _) (by positivity),
            mul_le_mul hb_step hdy0_ub (abs_nonneg _) (by positivity)])
      exact (mul_le_mul_of_nonneg_left htri (sq_nonneg _)).trans_eq (by field_simp [hKpos.ne'])
    rw [hrat, abs_div, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
    exact hnum.trans ((show 4 * b₀ * L * (K : ℝ) = 4 * L * ((K : ℝ) * b₀) by ring).le.trans
      (mul_le_mul_of_nonneg_left hsum_ge (by positivity)))

private lemma convS_pot_q_ratio {b₀ s₀ L C_p C_q rate1 K : ℝ} {xn h RK u v : ℝ}
    (hb₀_pos : 0 < b₀) (hs₀_pos : 0 < s₀) (hs₀_eq : s₀ = Real.sqrt b₀)
    (hs₀_sq : s₀ ^ 2 = b₀) (hKpos : 0 < K) (hRate : 0 < rate1)
    (hL_pos : 0 < L) (hh_pos : 0 < h) (hRK : 0 ≤ RK)
    (hCq_eq : C_q = (C_p * (2 * s₀) + rate1 * (2 * L / s₀)) / (2 * b₀))
    (hxn_le : |xn| ≤ RK + 1) (hη_le : L * (h * (RK + 2)) ≤ b₀ / 2)
    (hu_p : 0 < u) (hv_p : 0 < v)
    (hu_sub : |u - b₀| ≤ L * (h * (RK + 2))) (hv_sub : |v - b₀| ≤ L * (h * (RK + 2)))
    (hnum : |Real.sqrt K * (u - v) - (-rate1 * xn)| ≤ C_p * h * (RK + 2) ^ 2) :
    |(Real.sqrt (K * u) - Real.sqrt (K * v)) - (-(rate1 * xn) / (2 * s₀))| ≤
      C_q * h * (RK + 2) ^ 2 := by
  have hsqrt_sub : ∀ {w : ℝ}, 0 < w → |w - b₀| ≤ L * (h * (RK + 2)) →
      |Real.sqrt w - s₀| ≤ (L / s₀) * (h * (RK + 2)) := fun {w} hw hsub ↦ by
    have hsum_w : 0 < Real.sqrt w + s₀ := add_pos (Real.sqrt_pos.mpr hw) hs₀_pos
    rw [show Real.sqrt w - s₀ = (w - b₀) / (Real.sqrt w + s₀) by
      rw [eq_div_iff hsum_w.ne', mul_comm, ← sq_sub_sq, Real.sq_sqrt hw.le, hs₀_sq],
      abs_div, abs_of_pos hsum_w, div_le_iff₀ hsum_w]
    calc |w - b₀| ≤ L * (h * (RK + 2)) := hsub
      _ = (L / s₀) * (h * (RK + 2)) * s₀ := by field_simp [hs₀_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg w))
          (by positivity)
  have hden_ge : s₀ ≤ Real.sqrt u + Real.sqrt v := by
    have h3 : s₀ ≤ 2 * Real.sqrt (b₀ / 2) := by
      rw [hs₀_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (b₀ / 2))]
      exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
    linarith [Real.sqrt_le_sqrt (by linarith [abs_le.mp hu_sub] : b₀ / 2 ≤ u),
      Real.sqrt_le_sqrt (by linarith [abs_le.mp hv_sub] : b₀ / 2 ≤ v)]
  have hden_pos : 0 < Real.sqrt u + Real.sqrt v := lt_of_lt_of_le hs₀_pos hden_ge
  have hq_eq : Real.sqrt (K * u) - Real.sqrt (K * v) =
      (Real.sqrt K * (u - v)) / (Real.sqrt u + Real.sqrt v) := by
    rw [eq_div_iff hden_pos.ne', Real.sqrt_mul hKpos.le, Real.sqrt_mul hKpos.le]
    have hd : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hu_p.le, Real.sq_sqrt hv_p.le]
    linear_combination Real.sqrt K * hd
  have hden_sub : |(Real.sqrt u + Real.sqrt v) - 2 * s₀| ≤ (2 * L / s₀) * (h * (RK + 2)) := by
    rw [show Real.sqrt u + Real.sqrt v - 2 * s₀ = (Real.sqrt u - s₀) + (Real.sqrt v - s₀) by ring]
    exact (abs_add_le _ _).trans (by
      linarith [hsqrt_sub hu_p hu_sub, hsqrt_sub hv_p hv_sub,
        show (2 * L / s₀) * (h * (RK + 2)) = 2 * ((L / s₀) * (h * (RK + 2))) by ring])
  rw [hq_eq]
  rw [show (Real.sqrt K * (u - v)) / (Real.sqrt u + Real.sqrt v) - -(rate1 * xn) / (2 * s₀) =
      (((Real.sqrt K * (u - v)) - (-rate1 * xn)) * (2 * s₀) -
        (-rate1 * xn) * ((Real.sqrt u + Real.sqrt v) - 2 * s₀)) /
        ((Real.sqrt u + Real.sqrt v) * (2 * s₀)) by
          field_simp [hden_pos.ne', hs₀_pos.ne']; ring,
    abs_div, abs_of_pos (mul_pos hden_pos (mul_pos two_pos hs₀_pos))]
  have hden_prod : 2 * b₀ ≤ (Real.sqrt u + Real.sqrt v) * (2 * s₀) :=
    (by rw [show s₀ * (2 * s₀) = 2 * s₀ ^ 2 by ring, hs₀_sq] :
      2 * b₀ = s₀ * (2 * s₀)).trans_le (by gcongr)
  have hnum_le : |((Real.sqrt K * (u - v)) - (-rate1 * xn)) * (2 * s₀) -
      (-rate1 * xn) * ((Real.sqrt u + Real.sqrt v) - 2 * s₀)| ≤
      (C_p * (2 * s₀) + rate1 * (2 * L / s₀)) * (h * (RK + 2) ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hs₀_pos, abs_mul, abs_neg, abs_of_pos hRate]
    have h1 : |Real.sqrt K * (u - v) - -rate1 * xn| * (2 * s₀) ≤
        C_p * (2 * s₀) * (h * (RK + 2) ^ 2) :=
      (mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ 2 * s₀)).trans_eq (by ring)
    have h2 : rate1 * |xn| * |Real.sqrt u + Real.sqrt v - 2 * s₀| ≤
        rate1 * (2 * L / s₀) * (h * (RK + 2) ^ 2) :=
      (show rate1 * |xn| * |Real.sqrt u + Real.sqrt v - 2 * s₀| ≤
        rate1 * (RK + 2) * ((2 * L / s₀) * (h * (RK + 2))) by gcongr; linarith).trans_eq
        (by ring)
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hnum_rhs_nn : 0 ≤ (C_p * (2 * s₀) + rate1 * (2 * L / s₀)) * (h * (RK + 2) ^ 2) :=
    (abs_nonneg _).trans hnum_le
  calc |((Real.sqrt K * (u - v)) - (-rate1 * xn)) * (2 * s₀) -
          (-rate1 * xn) * ((Real.sqrt u + Real.sqrt v) - 2 * s₀)| /
          ((Real.sqrt u + Real.sqrt v) * (2 * s₀))
      ≤ (C_p * (2 * s₀) + rate1 * (2 * L / s₀)) * (h * (RK + 2) ^ 2) / (2 * b₀) :=
        div_le_div₀ hnum_rhs_nn hnum_le (mul_pos two_pos hb₀_pos) hden_prod
    _ = C_q * h * (RK + 2) ^ 2 := by rw [hCq_eq]; ring

private lemma convS_pot_q_sq_err {rate1 s₀ C_q C_q2 xn h RK q : ℝ}
    (hr_pos : 0 < rate1) (hs₀_pos : 0 < s₀) (hCq_pos : 0 < C_q) (hRK : 0 ≤ RK)
    (hCq2_eq : C_q2 = C_q * (2 * (rate1 / (2 * s₀)) + C_q))
    (hxn_le : |xn| ≤ RK + 1) (hhRK2 : h * (RK + 2) ^ 2 ≤ 1)
    (hq : |q - (-(rate1 * xn) / (2 * s₀))| ≤ C_q * h * (RK + 2) ^ 2) :
    |q ^ 2 - (-(rate1 * xn) / (2 * s₀)) ^ 2| ≤ C_q2 * h * (RK + 2) ^ 3 := by
  let qStar : ℝ := -(rate1 * xn) / (2 * s₀)
  have hqstar_abs : |qStar| ≤ (rate1 / (2 * s₀)) * (RK + 2) := by
    dsimp only [qStar]
    rw [abs_div, abs_neg, abs_mul, abs_of_pos hr_pos,
      abs_of_pos (by positivity : 0 < 2 * s₀), mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hq_add : |q + qStar| ≤ (2 * (rate1 / (2 * s₀)) + C_q) * (RK + 2) := by
    rw [show q + qStar = (q - qStar) + 2 * qStar by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hCq_le : C_q * h * (RK + 2) ^ 2 ≤ C_q * (RK + 2) := by
      calc C_q * h * (RK + 2) ^ 2 = C_q * (h * (RK + 2) ^ 2) := by ring
        _ ≤ C_q * 1 := mul_le_mul_of_nonneg_left hhRK2 hCq_pos.le
        _ ≤ C_q * (RK + 2) := mul_le_mul_of_nonneg_left (by linarith) hCq_pos.le
    linarith
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul hq_add hq (abs_nonneg _) (by positivity)).trans_eq (by rw [hCq2_eq]; ring)

private lemma convS_pot_num_bd {C2b C2d C₂ C_p K h RK xn yb yd c : ℝ}
    (hC₂_pos : 0 < C₂) (hC2b_C : C2b ≤ C₂) (hC2d_C : C2d ≤ C₂) (hKpos : 0 < K)
    (hh_eq : h = (Real.sqrt K)⁻¹) (hRK : 0 ≤ RK)
    (hCp_eq : C_p = 2 * C₂ + |deriv R.d R.xStar| + |deriv R.b R.xStar|)
    (hyb : |yb - R.xStar| ≤ h * (RK + 2)) (hyd : |yd - R.xStar| ≤ h * (RK + 2))
    (hbt : |R.b yb - R.b R.xStar - deriv R.b R.xStar * (yb - R.xStar)| ≤
      C2b * |yb - R.xStar| * |yb - R.xStar|)
    (hdt : |R.d yd - R.d R.xStar - deriv R.d R.xStar * (yd - R.xStar)| ≤
      C2d * |yd - R.xStar| * |yd - R.xStar|)
    (hc : |c| ≤ |deriv R.d R.xStar| + |deriv R.b R.xStar|)
    (hlin : deriv R.b R.xStar * (yb - R.xStar) - deriv R.d R.xStar * (yd - R.xStar) =
      -R.rate1 * (h * xn) - c * h ^ 2) :
    |Real.sqrt K * (R.b yb - R.d yd) - (-R.rate1 * xn)| ≤ C_p * h * (RK + 2) ^ 2 := by
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  rw [show Real.sqrt K * (R.b yb - R.d yd) - (-R.rate1 * xn) =
      Real.sqrt K * ((R.b yb - R.b R.xStar - deriv R.b R.xStar * (yb - R.xStar)) -
        (R.d yd - R.d R.xStar - deriv R.d R.xStar * (yd - R.xStar)) - c * h ^ 2) by
    have hsh : Real.sqrt K * h = 1 := hh_eq ▸ mul_inv_cancel₀ hsqrtK_pos.ne'
    linear_combination Real.sqrt K * (R.b_eq_d_xStar + hlin) - R.rate1 * xn * hsh,
    abs_mul, abs_of_pos hsqrtK_pos]
  have h1 : C2b * |yb - R.xStar| * |yb - R.xStar| ≤ C₂ * (h * (RK + 2)) ^ 2 := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul hC2b_C (pow_le_pow_left₀ (abs_nonneg _) hyb 2) (sq_nonneg _) hC₂_pos.le
  have h2 : C2d * |yd - R.xStar| * |yd - R.xStar| ≤ C₂ * (h * (RK + 2)) ^ 2 := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul hC2d_C (pow_le_pow_left₀ (abs_nonneg _) hyd 2) (sq_nonneg _) hC₂_pos.le
  have h3 : |c * h ^ 2| ≤ (|deriv R.d R.xStar| + |deriv R.b R.xStar|) *
      (h ^ 2 * (RK + 2) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    have h1_rk : (1 : ℝ) ≤ (RK + 2) ^ 2 := one_le_pow₀ (by linarith)
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg h)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg h) h1_rk) (by positivity))
  have htri : |(R.b yb - R.b R.xStar - deriv R.b R.xStar * (yb - R.xStar)) -
      (R.d yd - R.d R.xStar - deriv R.d R.xStar * (yd - R.xStar)) - c * h ^ 2| ≤
      C_p * (h ^ 2 * (RK + 2) ^ 2) := by
    have h12 := (abs_sub _ _).trans (add_le_add hbt hdt)
    have hsq_eq : (h * (RK + 2)) ^ 2 = h ^ 2 * (RK + 2) ^ 2 := mul_pow _ _ _
    rw [hsq_eq] at h1 h2
    exact (abs_sub _ _).trans (by rw [hCp_eq]; linarith [h12, h1, h2, h3])
  exact (mul_le_mul_of_nonneg_left htri hsqrtK_pos.le).trans_eq
    (by rw [hh_eq]; field_simp [hsqrtK_pos.ne'])

private lemma convS_pot_drift {C2b C2d C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC2b_C : C2b ≤ C₂) (hC2d_C : C2d ≤ C₂)
    (K n : ℕ+) (hn : 1 < n) {RK : ℝ} (hRK : 0 ≤ RK)
    (hy0_abs : |(n : ℝ) / K - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2))
    (hyp_abs : |((n + 1 : ℕ+) : ℝ) / K - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2))
    (hym_abs : |((n - 1 : ℕ+) : ℝ) / K - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2))
    (hd_step : |(R.d (((n + 1 : ℕ+) : ℝ) / K) - R.d ((n : ℝ) / K)) -
        deriv R.d R.xStar * (((n + 1 : ℕ+) : ℝ) / K - (n : ℝ) / K)| ≤
      C2d * max |((n + 1 : ℕ+) : ℝ) / K - R.xStar| |(n : ℝ) / K - R.xStar| *
        |((n + 1 : ℕ+) : ℝ) / K - (n : ℝ) / K|)
    (hb_step : |(R.b ((n : ℝ) / K) - R.b (((n - 1 : ℕ+) : ℝ) / K)) -
        deriv R.b R.xStar * ((n : ℝ) / K - ((n - 1 : ℕ+) : ℝ) / K)| ≤
      C2b * max |(n : ℝ) / K - R.xStar| |((n - 1 : ℕ+) : ℝ) / K - R.xStar| *
        |(n : ℝ) / K - ((n - 1 : ℕ+) : ℝ) / K|) :
    |((R.muRate K (n + 1) - R.muRate K n) -
      (R.lambdaRate K n - R.lambdaRate K (n - 1))) / 2 - R.rate1 / 2| ≤
      C₂ * (Real.sqrt K)⁻¹ * (RK + 2) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hstep : ∀ {g : ℝ → ℝ} {y z Cg : ℝ}, Cg ≤ C₂ → y - z = (K : ℝ)⁻¹ →
      |y - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) → |z - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) →
      |(g y - g z) - deriv g R.xStar * (y - z)| ≤ Cg * max |y - R.xStar| |z - R.xStar| * |y - z| →
      |(K : ℝ) * g y - (K : ℝ) * g z - deriv g R.xStar| ≤ C₂ * (Real.sqrt K)⁻¹ * (RK + 2) := by
    intro g y z Cg hCg hdiff hy hz hbd
    rw [hdiff, abs_of_pos (inv_pos.mpr hKpos)] at hbd
    have hmax : max |y - R.xStar| |z - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) := max_le hy hz
    rw [show (K : ℝ) * g y - (K : ℝ) * g z - deriv g R.xStar =
        (K : ℝ) * ((g y - g z) - deriv g R.xStar * (K : ℝ)⁻¹) by field_simp [hKpos.ne'],
      abs_mul, abs_of_pos hKpos]
    calc (K : ℝ) * |(g y - g z) - deriv g R.xStar * (K : ℝ)⁻¹|
        ≤ (K : ℝ) * (Cg * max |y - R.xStar| |z - R.xStar| * (K : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hbd hKpos.le
      _ ≤ (K : ℝ) * (C₂ * ((Real.sqrt K)⁻¹ * (RK + 2)) * (K : ℝ)⁻¹) := by
          have : 0 ≤ max |y - R.xStar| |z - R.xStar| := le_max_of_le_left (abs_nonneg _)
          have : 0 ≤ C₂ := hC₂_pos.le
          gcongr
      _ = C₂ * (Real.sqrt K)⁻¹ * (RK + 2) := by field_simp [hKpos.ne']
  have hd_diff : ((n + 1 : ℕ+) : ℝ) / K - (n : ℝ) / K = (K : ℝ)⁻¹ := by
    simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hKpos.ne']; ring
  have hb_diff : (n : ℝ) / K - ((n - 1 : ℕ+) : ℝ) / K = (K : ℝ)⁻¹ := by
    rw [pnat_sub_one_cast hn]; field_simp [hKpos.ne']; ring
  have hmu_d : |R.muRate K (n + 1) - R.muRate K n - deriv R.d R.xStar| ≤
      C₂ * (Real.sqrt K)⁻¹ * (RK + 2) := by
    rw [R.muRate_def, R.muRate_def]; exact hstep hC2d_C hd_diff hyp_abs hy0_abs hd_step
  have hlam_d : |R.lambdaRate K n - R.lambdaRate K (n - 1) - deriv R.b R.xStar| ≤
      C₂ * (Real.sqrt K)⁻¹ * (RK + 2) := by
    rw [R.lambdaRate_def, R.lambdaRate_def]; exact hstep hC2b_C hb_diff hy0_abs hym_abs hb_step
  rw [R.rate1_def,
    show ((R.muRate K (n + 1) - R.muRate K n) -
      (R.lambdaRate K n - R.lambdaRate K (n - 1))) / 2 -
        (deriv R.d R.xStar - deriv R.b R.xStar) / 2 =
      ((R.muRate K (n + 1) - R.muRate K n - deriv R.d R.xStar) -
        (R.lambdaRate K n - R.lambdaRate K (n - 1) - deriv R.b R.xStar)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hmu_d hlam_d))
    (by norm_num)).trans_eq (by ring)

private lemma convS_coeff_bounds_pot {δb δd Lb Ld C2b C2d : ℝ}
    (hδb : δb ∈ Set.Ioo (0 : ℝ) R.xStar) (hδd : δd ∈ Set.Ioo (0 : ℝ) R.xStar)
    (hLb : 0 < Lb) (hC2b : 0 < C2b)
    (hloc_b : ∀ y ∈ Set.Icc (R.xStar - δb) (R.xStar + δb),
      R.b R.xStar / 2 ≤ R.b y ∧ R.b y ≤ 2 * R.b R.xStar ∧
        ∀ z ∈ Set.Icc (R.xStar - δb) (R.xStar + δb), |R.b y - R.b z| ≤ Lb * |y - z| ∧
          |(R.b y - R.b z) - deriv R.b R.xStar * (y - z)| ≤
            C2b * max |y - R.xStar| |z - R.xStar| * |y - z|)
    (hloc_d : ∀ y ∈ Set.Icc (R.xStar - δd) (R.xStar + δd),
      R.d R.xStar / 2 ≤ R.d y ∧ R.d y ≤ 2 * R.d R.xStar ∧
        ∀ z ∈ Set.Icc (R.xStar - δd) (R.xStar + δd), |R.d y - R.d z| ≤ Ld * |y - z| ∧
          |(R.d y - R.d z) - deriv R.d R.xStar * (y - z)| ≤
            C2d * max |y - R.xStar| |z - R.xStar| * |y - z|) :
    ∃ C_pot > 0, ∀ (K n : ℕ+), 1 < n → ∀ {x RK : ℝ}, 0 ≤ RK → |x| ≤ RK →
      x ∈ R.cellInterval K n →
      (RK + 2) / Real.sqrt K ≤ min (min δb δd) (R.b R.xStar / (2 * max Lb Ld)) →
      (RK + 2) ^ 2 / Real.sqrt K ≤ 1 →
      |(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
            Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) -
            (R.lambdaRate K n + R.muRate K n)) -
          (-(R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2) + R.rate1 / 2)| ≤
        C_pot * (Real.sqrt K)⁻¹ * (RK + 2) ^ 3 := by
  obtain ⟨L, hL_pos, hL_eq⟩ : ∃ L > 0, L = max Lb Ld :=
    ⟨_, lt_of_lt_of_le hLb (le_max_left _ _), rfl⟩
  obtain ⟨C₂, hC₂_pos, hC₂_eq⟩ : ∃ C₂ > 0, C₂ = max C2b C2d :=
    ⟨_, lt_of_lt_of_le hC2b (le_max_left _ _), rfl⟩
  obtain ⟨b₀, hb₀_pos, hb₀_eq⟩ : ∃ b₀ > 0, b₀ = R.b R.xStar := ⟨_, R.b_pos R.xStar_pos, rfl⟩
  obtain ⟨s₀, hs₀_pos, hs₀_eq⟩ : ∃ s₀ > 0, s₀ = Real.sqrt b₀ := ⟨_, Real.sqrt_pos.mpr hb₀_pos, rfl⟩
  have hs₀_sq : s₀ ^ 2 = b₀ := hs₀_eq ▸ Real.sq_sqrt hb₀_pos.le
  have hr_pos : 0 < R.rate1 := R.rate1_pos
  obtain ⟨C_p, hCp_pos, hCp_eq⟩ :
      ∃ C_p > 0, C_p = 2 * C₂ + |deriv R.d R.xStar| + |deriv R.b R.xStar| :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_q, hCq_pos, hCq_eq⟩ :
      ∃ C_q > 0, C_q = (C_p * (2 * s₀) + R.rate1 * (2 * L / s₀)) / (2 * b₀) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_q2, hCq2_pos, hCq2_eq⟩ :
      ∃ C_q2 > 0, C_q2 = C_q * (2 * (R.rate1 / (2 * s₀)) + C_q) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_pot, hCpot_pos, hCpot_eq⟩ :
      ∃ C_pot > 0, C_pot = C₂ + C_q2 + (R.rate1 ^ 2 / (4 * b₀)) * 3 :=
    ⟨_, by positivity, rfl⟩
  refine ⟨C_pot, hCpot_pos, fun K n hn {x RK} hRK hxR hxn hKδ hK1 ↦ ?_⟩
  rw [← hL_eq] at hKδ
  rw [← hb₀_eq]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hh_pos : 0 < (Real.sqrt K)⁻¹ := inv_pos.mpr (sqrt_pnat_pos K)
  have hh_le1 : (Real.sqrt K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt_pnat K)
  have hh_sq : ((Real.sqrt K)⁻¹) ^ 2 = (K : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hKpos.le]
  let xn : ℝ := (n : ℝ) * (Real.sqrt K)⁻¹ - R.xStar * Real.sqrt K
  have hxn_diff : |x - xn| ≤ (Real.sqrt K)⁻¹ / 2 := R.cellInterval_abs_sub_center hxn
  have hxn_le : |xn| ≤ RK + 1 := by
    have := abs_sub_abs_le_abs_sub xn x; rw [abs_sub_comm x xn] at hxn_diff; linarith
  let y0 : ℝ := (n : ℝ) / K; let yP : ℝ := ((n + 1 : ℕ+) : ℝ) / K
  let yM : ℝ := ((n - 1 : ℕ+) : ℝ) / K
  have hy0_eq : y0 - R.xStar = (Real.sqrt K)⁻¹ * xn := by
    dsimp only [y0, xn]
    have hsq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hKpos.le
    field_simp [(sqrt_pnat_pos K).ne', hKpos.ne']; nlinarith
  have hyp_eq : yP - R.xStar = (Real.sqrt K)⁻¹ * xn + ((Real.sqrt K)⁻¹) ^ 2 := by
    dsimp only [yP]; simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
    rw [add_div, ← hy0_eq, hh_sq]; dsimp only [y0]; ring
  have hym_eq : yM - R.xStar = (Real.sqrt K)⁻¹ * xn - ((Real.sqrt K)⁻¹) ^ 2 := by
    dsimp only [yM]; rw [pnat_sub_one_cast hn, sub_div, ← hy0_eq, hh_sq]; dsimp only [y0]; ring
  have hrad : (Real.sqrt K)⁻¹ * (RK + 2) ≤ min (min δb δd) (b₀ / (2 * L)) := by
    rw [hb₀_eq, mul_comm]; simpa only [div_eq_mul_inv] using hKδ
  have hsq_le : ((Real.sqrt K)⁻¹) ^ 2 ≤ (Real.sqrt K)⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_left hh_pos.le hh_le1
  have hy0_abs : |y0 - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) := by
    rw [hy0_eq, abs_mul, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
  have hyp_abs : |yP - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) := by
    rw [hyp_eq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hh_pos, abs_of_nonneg (sq_nonneg ((Real.sqrt K)⁻¹))]
    have h1 : (Real.sqrt K)⁻¹ * |xn| ≤ (Real.sqrt K)⁻¹ * (RK + 1) :=
      mul_le_mul_of_nonneg_left hxn_le hh_pos.le
    linarith
  have hym_abs : |yM - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) := by
    rw [hym_eq]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hh_pos, abs_of_nonneg (sq_nonneg ((Real.sqrt K)⁻¹))]
    have h1 : (Real.sqrt K)⁻¹ * |xn| ≤ (Real.sqrt K)⁻¹ * (RK + 1) :=
      mul_le_mul_of_nonneg_left hxn_le hh_pos.le
    linarith
  have hmem_b : ∀ y, |y - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) →
      y ∈ Set.Icc (R.xStar - δb) (R.xStar + δb) := fun _ hy ↦ by
    have h1 := abs_le.mp (hy.trans ((hrad.trans (min_le_left _ _)).trans (min_le_left _ _)))
    exact ⟨by linarith, by linarith⟩
  have hmem_d : ∀ y, |y - R.xStar| ≤ (Real.sqrt K)⁻¹ * (RK + 2) →
      y ∈ Set.Icc (R.xStar - δd) (R.xStar + δd) := fun _ hy ↦ by
    have h1 := abs_le.mp (hy.trans ((hrad.trans (min_le_left _ _)).trans (min_le_right _ _)))
    exact ⟨by linarith, by linarith⟩
  have hxstar_b : R.xStar ∈ Set.Icc (R.xStar - δb) (R.xStar + δb) :=
    ⟨by linarith [hδb.1], by linarith [hδb.1]⟩
  have hxstar_d : R.xStar ∈ Set.Icc (R.xStar - δd) (R.xStar + δd) :=
    ⟨by linarith [hδd.1], by linarith [hδd.1]⟩
  have hb_y0 := hloc_b y0 (hmem_b y0 hy0_abs); have hb_ym := hloc_b yM (hmem_b yM hym_abs)
  have hd_y0 := hloc_d y0 (hmem_d y0 hy0_abs); have hd_yp := hloc_d yP (hmem_d yP hyp_abs)
  have hLb_L : Lb ≤ L := hL_eq ▸ le_max_left _ _
  have hLd_L : Ld ≤ L := hL_eq ▸ le_max_right _ _
  have hC2b_C : C2b ≤ C₂ := hC₂_eq ▸ le_max_left _ _
  have hC2d_C : C2d ≤ C₂ := hC₂_eq ▸ le_max_right _ _
  have hby0_sub : |R.b y0 - b₀| ≤ L * ((Real.sqrt K)⁻¹ * (RK + 2)) :=
    hb₀_eq ▸ ((hb_y0.2.2 R.xStar hxstar_b).1).trans
      (mul_le_mul hLb_L hy0_abs (abs_nonneg _) hL_pos.le)
  have hbym_sub : |R.b yM - b₀| ≤ L * ((Real.sqrt K)⁻¹ * (RK + 2)) :=
    hb₀_eq ▸ ((hb_ym.2.2 R.xStar hxstar_b).1).trans
      (mul_le_mul hLb_L hym_abs (abs_nonneg _) hL_pos.le)
  have hdy0_sub : |R.d y0 - b₀| ≤ L * ((Real.sqrt K)⁻¹ * (RK + 2)) := by
    rw [hb₀_eq, R.b_eq_d_xStar]
    exact ((hd_y0.2.2 R.xStar hxstar_d).1).trans
      (mul_le_mul hLd_L hy0_abs (abs_nonneg _) hL_pos.le)
  have hdyp_sub : |R.d yP - b₀| ≤ L * ((Real.sqrt K)⁻¹ * (RK + 2)) := by
    rw [hb₀_eq, R.b_eq_d_xStar]
    exact ((hd_yp.2.2 R.xStar hxstar_d).1).trans
      (mul_le_mul hLd_L hyp_abs (abs_nonneg _) hL_pos.le)
  have hη_le : L * ((Real.sqrt K)⁻¹ * (RK + 2)) ≤ b₀ / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp (hrad.trans (min_le_right _ _))
    linarith
  let h : ℝ := (Real.sqrt K)⁻¹
  let aP : ℝ := Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1))
  let aM : ℝ := Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n)
  let c0 : ℝ := R.lambdaRate K n + R.muRate K n
  let qP : ℝ := Real.sqrt (R.lambdaRate K n) - Real.sqrt (R.muRate K (n + 1))
  let qM : ℝ := Real.sqrt (R.lambdaRate K (n - 1)) - Real.sqrt (R.muRate K n)
  change |(aP + aM - c0) - (-(R.rate1 ^ 2 / (4 * b₀) * x ^ 2) + R.rate1 / 2)| ≤
    C_pot * h * (RK + 2) ^ 3
  have hpot_id : aP + aM - c0 =
      ((R.muRate K (n + 1) - R.muRate K n) - (R.lambdaRate K n - R.lambdaRate K (n - 1))) / 2 -
        (qP ^ 2 + qM ^ 2) / 2 := by
    have hsq_id : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        Real.sqrt (u * v) = (u + v) / 2 - (Real.sqrt u - Real.sqrt v) ^ 2 / 2 :=
      fun u v hu hv ↦ by
      rw [Real.sqrt_mul hu, sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]; ring
    dsimp only [aP, aM, c0, qP, qM]
    rw [hsq_id _ _ (R.lambdaRate_pos K n).le (R.muRate_pos K (n + 1)).le,
      hsq_id _ _ (R.lambdaRate_pos K (n - 1)).le (R.muRate_pos K n).le]; ring
  have hdrift : |((R.muRate K (n + 1) - R.muRate K n) -
      (R.lambdaRate K n - R.lambdaRate K (n - 1))) / 2 - R.rate1 / 2| ≤ C₂ * h * (RK + 2) :=
    R.convS_pot_drift hC₂_pos hC2b_C hC2d_C K n hn hRK hy0_abs hyp_abs hym_abs
      (hd_yp.2.2 y0 (hmem_d y0 hy0_abs)).2 (hb_y0.2.2 yM (hmem_b yM hym_abs)).2
  let qStar : ℝ := -(R.rate1 * xn) / (2 * s₀)
  have hqp_err : |qP - qStar| ≤ C_q * h * (RK + 2) ^ 2 := by
    have hqp_eq : qP = Real.sqrt ((K : ℝ) * R.b y0) - Real.sqrt ((K : ℝ) * R.d yP) := by
      dsimp only [qP, y0, yP]; rw [R.lambdaRate_def, R.muRate_def]
    rw [hqp_eq]
    exact convS_pot_q_ratio hb₀_pos hs₀_pos hs₀_eq hs₀_sq hKpos hr_pos hL_pos hh_pos hRK
      hCq_eq hxn_le hη_le (by linarith [hb_y0.1, hb₀_eq])
      (by linarith [hd_yp.1, R.b_eq_d_xStar, hb₀_eq]) hby0_sub hdyp_sub <|
        R.convS_pot_num_bd hC₂_pos hC2b_C hC2d_C hKpos rfl hRK hCp_eq hy0_abs hyp_abs
          (by simpa [sub_self, abs_zero] using (hb_y0.2.2 R.xStar hxstar_b).2)
          (by simpa [sub_self, abs_zero] using (hd_yp.2.2 R.xStar hxstar_d).2)
          (le_add_of_nonneg_right (abs_nonneg _)) (by rw [hy0_eq, hyp_eq, R.rate1_def]; ring)
  have hqm_err : |qM - qStar| ≤ C_q * h * (RK + 2) ^ 2 := by
    have hqm_eq : qM = Real.sqrt ((K : ℝ) * R.b yM) - Real.sqrt ((K : ℝ) * R.d y0) := by
      dsimp only [qM, yM, y0]; rw [R.lambdaRate_def, R.muRate_def]
    rw [hqm_eq]
    exact convS_pot_q_ratio hb₀_pos hs₀_pos hs₀_eq hs₀_sq hKpos hr_pos hL_pos hh_pos hRK
      hCq_eq hxn_le hη_le (by linarith [hb_ym.1, hb₀_eq])
      (by linarith [hd_y0.1, R.b_eq_d_xStar, hb₀_eq]) hbym_sub hdy0_sub <|
        R.convS_pot_num_bd hC₂_pos hC2b_C hC2d_C hKpos rfl hRK hCp_eq hym_abs hy0_abs
          (by simpa [sub_self, abs_zero] using (hb_ym.2.2 R.xStar hxstar_b).2)
          (by simpa [sub_self, abs_zero] using (hd_y0.2.2 R.xStar hxstar_d).2)
          (le_add_of_nonneg_left (abs_nonneg _)) (by rw [hym_eq, hy0_eq, R.rate1_def]; ring)
  have hhRK2 : h * (RK + 2) ^ 2 ≤ 1 := by simpa only [div_eq_mul_inv, mul_comm] using hK1
  have hqP_sq : |qP ^ 2 - qStar ^ 2| ≤ C_q2 * h * (RK + 2) ^ 3 :=
    convS_pot_q_sq_err hr_pos hs₀_pos hCq_pos hRK hCq2_eq hxn_le hhRK2 hqp_err
  have hqM_sq : |qM ^ 2 - qStar ^ 2| ≤ C_q2 * h * (RK + 2) ^ 3 :=
    convS_pot_q_sq_err hr_pos hs₀_pos hCq_pos hRK hCq2_eq hxn_le hhRK2 hqm_err
  have hqStar_sq : qStar ^ 2 = R.rate1 ^ 2 / (4 * b₀) * xn ^ 2 := by
    dsimp only [qStar]; rw [div_pow, neg_sq, mul_pow, mul_pow, hs₀_sq]; ring
  rw [hpot_id, show (((R.muRate K (n + 1) - R.muRate K n) -
        (R.lambdaRate K n - R.lambdaRate K (n - 1))) / 2 - (qP ^ 2 + qM ^ 2) / 2) -
        (-(R.rate1 ^ 2 / (4 * b₀) * x ^ 2) + R.rate1 / 2) =
      ((((R.muRate K (n + 1) - R.muRate K n) -
        (R.lambdaRate K n - R.lambdaRate K (n - 1))) / 2 - R.rate1 / 2) -
        ((qP ^ 2 - qStar ^ 2) + (qM ^ 2 - qStar ^ 2)) / 2) -
        (R.rate1 ^ 2 / (4 * b₀)) * (xn ^ 2 - x ^ 2) by rw [hqStar_sq]; ring]
  have hx_sq_diff : |xn ^ 2 - x ^ 2| ≤ 3 * h * (RK + 2) := by
    rw [sq_sub_sq, abs_mul]
    have hsum : |xn + x| ≤ 3 * (RK + 2) := (abs_add_le _ _).trans (by linarith)
    calc |xn + x| * |xn - x|
        ≤ 3 * (RK + 2) * (h / 2) :=
          mul_le_mul hsum (by rwa [abs_sub_comm]) (abs_nonneg _) (by positivity)
      _ ≤ 3 * h * (RK + 2) := by
          have : 0 ≤ h * (RK + 2) := mul_nonneg hh_pos.le (by linarith)
          linarith
  have hq_comb : |((qP ^ 2 - qStar ^ 2) + (qM ^ 2 - qStar ^ 2)) / 2| ≤
      C_q2 * h * (RK + 2) ^ 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add hqP_sq hqM_sq)) (by norm_num)).trans_eq (by ring)
  have hpow_le : RK + 2 ≤ (RK + 2) ^ 3 := le_self_pow₀ (by linarith) (by decide)
  have hcoeff_nn : 0 ≤ R.rate1 ^ 2 / (4 * b₀) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hb₀_pos.le)
  have h3 : R.rate1 ^ 2 / (4 * b₀) * |xn ^ 2 - x ^ 2| ≤
      (R.rate1 ^ 2 / (4 * b₀)) * 3 * h * (RK + 2) ^ 3 := by
    calc R.rate1 ^ 2 / (4 * b₀) * |xn ^ 2 - x ^ 2|
        ≤ R.rate1 ^ 2 / (4 * b₀) * (3 * h * (RK + 2)) :=
          mul_le_mul_of_nonneg_left hx_sq_diff hcoeff_nn
      _ = (R.rate1 ^ 2 / (4 * b₀)) * 3 * h * (RK + 2) := by ring
      _ ≤ (R.rate1 ^ 2 / (4 * b₀)) * 3 * h * (RK + 2) ^ 3 :=
          mul_le_mul_of_nonneg_left hpow_le
            (mul_nonneg (mul_nonneg hcoeff_nn (by norm_num)) hh_pos.le)
  have hdrift3 : C₂ * h * (RK + 2) ≤ C₂ * h * (RK + 2) ^ 3 :=
    mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC₂_pos.le hh_pos.le)
  have h12 := (abs_sub _ _).trans (add_le_add hdrift hq_comb)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hcoeff_nn, hCpot_eq]
  exact ((add_le_add h12 h3).trans
    (add_le_add (add_le_add hdrift3 le_rfl) le_rfl)).trans_eq (by ring)


private lemma convS_coeff_bounds {δb δd Lb Ld C2b C2d : ℝ}
    (hδb : δb ∈ Set.Ioo (0 : ℝ) R.xStar) (hδd : δd ∈ Set.Ioo (0 : ℝ) R.xStar)
    (hLb : 0 < Lb) (hLd : 0 < Ld) (hC2b : 0 < C2b) (hC2d : 0 < C2d)
    (hloc_b : ∀ y ∈ Set.Icc (R.xStar - δb) (R.xStar + δb),
      R.b R.xStar / 2 ≤ R.b y ∧ R.b y ≤ 2 * R.b R.xStar ∧
        ∀ z ∈ Set.Icc (R.xStar - δb) (R.xStar + δb), |R.b y - R.b z| ≤ Lb * |y - z| ∧
          |(R.b y - R.b z) - deriv R.b R.xStar * (y - z)| ≤
            C2b * max |y - R.xStar| |z - R.xStar| * |y - z|)
    (hloc_d : ∀ y ∈ Set.Icc (R.xStar - δd) (R.xStar + δd),
      R.d R.xStar / 2 ≤ R.d y ∧ R.d y ≤ 2 * R.d R.xStar ∧
        ∀ z ∈ Set.Icc (R.xStar - δd) (R.xStar + δd), |R.d y - R.d z| ≤ Ld * |y - z| ∧
          |(R.d y - R.d z) - deriv R.d R.xStar * (y - z)| ≤
            C2d * max |y - R.xStar| |z - R.xStar| * |y - z|) :
    ∃ L > 0, ∃ C_pot > 0, ∀ (K n : ℕ+), 1 < n → ∀ {x RK : ℝ}, 0 ≤ RK → |x| ≤ RK →
      x ∈ R.cellInterval K n →
      (RK + 2) / Real.sqrt K ≤ min (min δb δd) (R.b R.xStar / (2 * max Lb Ld)) →
      (RK + 2) ^ 2 / Real.sqrt K ≤ 1 →
      |(Real.sqrt K)⁻¹ ^ 2 *
          ((Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
            Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n)) / 2) - R.b R.xStar| ≤
        L * ((Real.sqrt K)⁻¹ * (RK + 2)) ∧
      |Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
          Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n)| ≤ 4 * L ∧
      |(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
            Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) -
            (R.lambdaRate K n + R.muRate K n)) -
          (-(R.rate1 ^ 2 / (4 * R.b R.xStar) * x ^ 2) + R.rate1 / 2)| ≤
        C_pot * (Real.sqrt K)⁻¹ * (RK + 2) ^ 3 := by
  obtain ⟨L, hL_pos, _, hab⟩ :=
    R.convS_coeff_bounds_ab hδb hδd hLb hLd hC2b hC2d hloc_b hloc_d
  obtain ⟨C_pot, hCpot_pos, hpot⟩ :=
    R.convS_coeff_bounds_pot hδb hδd hLb hC2b hloc_b hloc_d
  exact ⟨L, hL_pos, C_pot, hCpot_pos, fun K n hn {x RK} hRK hxR hxn hKδ hK1 ↦
    ⟨(hab K n hn hRK hxR hxn hKδ).1, (hab K n hn hRK hxR hxn hKδ).2,
      hpot K n hn hRK hxR hxn hKδ hK1⟩⟩

private lemma convS_interior_pointwise_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hbound : ∀ x : ℝ, ∑ j ∈ Finset.range 4, ‖iteratedDeriv j f x‖ ≤ A * Real.exp (-a * |x|))
    (hfLp : MemLp f 2 (volume : Measure ℝ)) :
    ∃ C_in > 0, ∀ᶠ K : ℕ+ in atTop, ∀ (x : ℝ) (n : ℕ+),
      |x| ≤ (Real.log K) ^ 2 → x ∈ R.cellInterval K n →
        ‖Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) *
            R.discreteOpApply K (R.projP K (hfLp.toLp f)) n - R.diffHO f x‖ ≤
          C_in * (Real.sqrt K)⁻¹ * ((Real.log K) ^ 2 + 2) ^ 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := exp_decay_derivs_of_sum hbound
  have hexp1 : ∀ z : ℝ, Real.exp (-a * |z|) ≤ 1 := fun z ↦
    Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg z])
  have hf0_A : ∀ z, ‖f z‖ ≤ A := fun z ↦ (h0 z).trans (by nlinarith [hexp1 z])
  have hf1_A : ∀ z, ‖deriv f z‖ ≤ A := fun z ↦ (h1 z).trans (by nlinarith [hexp1 z])
  have hf2_A : ∀ z, ‖deriv (deriv f) z‖ ≤ A := fun z ↦ (h2 z).trans (by nlinarith [hexp1 z])
  have hf3_A : ∀ z, ‖iteratedDeriv 3 f z‖ ≤ A := fun z ↦ (h3 z).trans (by nlinarith [hexp1 z])
  have hb₀_pos : 0 < R.b R.xStar := R.b_pos R.xStar_pos
  have hd₀_pos : 0 < R.d R.xStar := R.b_eq_d_xStar ▸ hb₀_pos
  obtain ⟨δb, hδb, Lb, hLb, C2b, hC2b, hloc_b⟩ :=
    exists_local_c2_bounds R.differentiableOn_b R.differentiableOn_derivWithin_b R.xStar_pos hb₀_pos
  obtain ⟨δd, hδd, Ld, hLd, C2d, hC2d, hloc_d⟩ :=
    exists_local_c2_bounds R.differentiableOn_d R.differentiableOn_derivWithin_d R.xStar_pos hd₀_pos
  obtain ⟨L, hL_pos, C_pot, hCpot_pos, hcoeff⟩ :=
    R.convS_coeff_bounds hδb hδd hLb hLd hC2b hC2d hloc_b hloc_d
  let b₀ : ℝ := R.b R.xStar; have hr_pos : 0 < R.rate1 := R.rate1_pos
  let C_in : ℝ := (4 * b₀ * A + L * A) + (4 * L * A) +
    (C_pot * A + (R.rate1 ^ 2 / (4 * b₀) + R.rate1 / 2) * A)
  refine ⟨C_in, by positivity, ?_⟩
  have ht_log4 : Tendsto (fun K : ℕ+ ↦ ((Real.log K) ^ 2 + 2) ^ 2 / Real.sqrt K) atTop (𝓝 0) := by
    have hmul : Tendsto (fun K : ℕ+ ↦ 4 * ((Real.log K) ^ 4 / (K : ℝ) ^ (1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_log_pow_div_rpow 4 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 4
    refine squeeze_zero_norm' ?_ hmul
    filter_upwards [(Real.tendsto_log_atTop.comp
      tendsto_pnatCast_atTop_atTop).eventually_ge_atTop 2]
      with K hK
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_eq_rpow, ← mul_div_assoc]
    have hlog2 : 2 ≤ Real.log K := hK
    have hle : ((Real.log K) ^ 2 + 2) ^ 2 ≤ 4 * (Real.log K) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) (by nlinarith : (Real.log K) ^ 2 + 2 ≤
        2 * (Real.log K) ^ 2) 2).trans_eq (by ring)
    exact div_le_div_of_nonneg_right hle (by positivity)
  let L_all : ℝ := max L (max Lb Ld)
  have hL_all_pos : 0 < L_all := lt_of_lt_of_le hL_pos (le_max_left _ _)
  let ε₀ : ℝ := min (min (min δb δd) (b₀ / (2 * L_all))) (R.xStar / 4)
  have hε₀ : 0 < ε₀ :=
    lt_min (lt_min (lt_min hδb.1 hδd.1) (div_pos hb₀_pos (by positivity)))
      (by linarith [R.xStar_pos])
  have hsmall_δ : ∀ᶠ K : ℕ+ in atTop, ((Real.log K) ^ 2 + 2) / Real.sqrt K ≤ ε₀ := by
    filter_upwards [ht_log4.eventually (Metric.ball_mem_nhds 0 hε₀)] with K hK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK
    exact (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log K)] :
      (Real.log K) ^ 2 + 2 ≤ ((Real.log K) ^ 2 + 2) ^ 2) (sqrt_pnat_pos K).le).trans hK.le
  have hsmall_1 : ∀ᶠ K : ℕ+ in atTop, ((Real.log K) ^ 2 + 2) ^ 2 / Real.sqrt K ≤ 1 := by
    filter_upwards [ht_log4.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with K hK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK; exact hK.le
  have hbig_K : ∀ᶠ K : ℕ+ in atTop, 4 / R.xStar ≤ Real.sqrt K :=
    (Real.tendsto_sqrt_atTop.comp tendsto_pnatCast_atTop_atTop).eventually_ge_atTop (4 / R.xStar)
  filter_upwards [hsmall_δ, hsmall_1, hbig_K] with K hKδ hK1 hKbig x n hxR hxn
  let h : ℝ := (Real.sqrt K)⁻¹; let RK : ℝ := (Real.log K) ^ 2
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hh_pos : 0 < h := inv_pos.mpr (sqrt_pnat_pos K)
  have hh_le1 : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt_pnat K)
  have hRK_nonneg : 0 ≤ RK := sq_nonneg _
  have hn_gt1 : 1 < n := by
    let xn : ℝ := (n : ℝ) * h - R.xStar * Real.sqrt K
    have hxn_diff : |x - xn| ≤ h / 2 := R.cellInterval_abs_sub_center hxn
    have hx_lo : -(RK + 2) ≤ xn := by
      have := abs_sub_abs_le_abs_sub xn x; rw [abs_sub_comm x xn] at hxn_diff
      linarith [neg_abs_le xn]
    have hstep1 : (RK + 2) * h ≤ R.xStar / 4 := by
      simpa only [div_eq_mul_inv] using hKδ.trans (min_le_right _ _)
    have hmul : (n : ℝ) / K = R.xStar + h * xn := by
      dsimp only [xn, h]
      have hsq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hKpos.le
      field_simp [(sqrt_pnat_pos K).ne', hKpos.ne']; nlinarith
    have hge_xstar : R.xStar / 2 ≤ (n : ℝ) / K := by
      have hlo := mul_le_mul_of_nonneg_left hx_lo hh_pos.le
      have hneg : h * -(RK + 2) = -((RK + 2) * h) := by ring
      have hxstar := R.xStar_pos
      linarith
    have h1 : R.xStar / 2 * (K : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hKpos).mp hge_xstar
    have h2 : 4 ≤ R.xStar * Real.sqrt K :=
      ((div_le_iff₀ R.xStar_pos).mp hKbig).trans_eq (mul_comm _ _)
    have h3 : (Real.sqrt K) ^ 2 = (K : ℝ) := Real.sq_sqrt hKpos.le
    have h4 : (1 : ℝ) ≤ Real.sqrt K := one_le_sqrt_pnat K
    change (1 : ℕ) < (n : ℕ); exact_mod_cast (by nlinarith : (1 : ℝ) < (n : ℝ))
  obtain ⟨hU2_err, hU1_le, hU0_err, hUn_le⟩ :=
    R.convS_cell_avg_bounds hf hA hf0_A hf1_A hf3_A hfLp K n hn_gt1 hxn
  have hKδ_min : (RK + 2) / Real.sqrt K ≤ min (min δb δd) (b₀ / (2 * max Lb Ld)) := by
    refine (hKδ.trans (min_le_left _ _)).trans (min_le_min le_rfl ?_)
    exact div_le_div_of_nonneg_left hb₀_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right L (max Lb Ld)) zero_le_two)
  obtain ⟨havg_sub, ha_diff, hpot_x_err⟩ :=
    hcoeff K n hn_gt1 hRK_nonneg hxR hxn hKδ_min hK1
  let U : ℕ+ → ℂ := fun m ↦ Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * (R.projP K (hfLp.toLp f)) m
  let aP : ℝ := Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1))
  let aM : ℝ := Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n)
  let c0 : ℝ := R.lambdaRate K n + R.muRate K n
  have havg_le : |h ^ 2 * ((aP + aM) / 2)| ≤ 2 * b₀ := by
    have hη : L * (h * (RK + 2)) ≤ b₀ / 2 := by
      have h1 : (RK + 2) / Real.sqrt K ≤ b₀ / (2 * L) :=
        ((hKδ.trans (min_le_left _ _)).trans (min_le_right _ _)).trans
          (div_le_div_of_nonneg_left hb₀_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left (le_max_left L (max Lb Ld)) zero_le_two))
      rw [div_le_div_iff₀ (sqrt_pnat_pos K) (by positivity)] at h1
      have h2 : (RK + 2) * (2 * L) / Real.sqrt K ≤ b₀ :=
        (div_le_iff₀ (sqrt_pnat_pos K)).mpr h1
      have h3 : (RK + 2) * (2 * L) * h = 2 * (L * (h * (RK + 2))) := by ring
      dsimp only [h] at h3; rw [div_eq_mul_inv] at h2; linarith
    have := abs_sub_abs_le_abs_sub (h ^ 2 * ((aP + aM) / 2)) b₀
    rw [abs_of_pos hb₀_pos] at this; linarith
  have hTerm1 : ‖(((aP + aM) / 2 : ℝ) : ℂ) * (U (n + 1) - 2 * U n + U (n - 1)) -
      (b₀ : ℂ) * deriv (deriv f) x‖ ≤ (4 * b₀ * A + L * A) * h * (RK + 2) := by
    let D2 : ℂ := (U (n + 1) - 2 * U n + U (n - 1)) - ((h ^ 2 : ℝ) : ℂ) * deriv (deriv f) x
    rw [show (((aP + aM) / 2 : ℝ) : ℂ) * (U (n + 1) - 2 * U n + U (n - 1)) -
          (b₀ : ℂ) * deriv (deriv f) x =
        (((aP + aM) / 2 : ℝ) : ℂ) * D2 +
          Complex.ofReal (h ^ 2 * ((aP + aM) / 2) - b₀) * deriv (deriv f) x by
      dsimp only [D2]; push_cast; ring]
    have hp1 : ‖(((aP + aM) / 2 : ℝ) : ℂ) * D2‖ ≤ 4 * b₀ * A * h := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hpos_avg : 0 ≤ (aP + aM) / 2 := by positivity
      calc |(aP + aM) / 2| * ‖D2‖
          ≤ ((aP + aM) / 2) * (2 * A * h ^ 3) := by
            rw [abs_of_nonneg hpos_avg]; exact mul_le_mul_of_nonneg_left hU2_err hpos_avg
        _ = (h ^ 2 * ((aP + aM) / 2)) * (2 * A * h) := by ring
        _ ≤ (2 * b₀) * (2 * A * h) :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans havg_le) (by positivity)
        _ = 4 * b₀ * A * h := by ring
    have hp2 : ‖Complex.ofReal (h ^ 2 * ((aP + aM) / 2) - b₀) * deriv (deriv f) x‖ ≤
        L * A * h * (RK + 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul havg_sub (hf2_A x) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h4b : 4 * b₀ * A * h ≤ 4 * b₀ * A * h * (RK + 2) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    exact (norm_add_le _ _).trans ((add_le_add (hp1.trans h4b) hp2).trans_eq (by ring))
  have hTerm2 : ‖(((aP - aM) / 2 : ℝ) : ℂ) * (U (n + 1) - U (n - 1))‖ ≤ 4 * L * A * h := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul (div_le_div_of_nonneg_right ha_diff (by norm_num)) hU1_le
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hTerm3 : ‖((aP + aM - c0 : ℝ) : ℂ) * U n -
      ((-(R.rate1 ^ 2 / (4 * b₀) * x ^ 2) + R.rate1 / 2 : ℝ) : ℂ) * f x‖ ≤
      (C_pot * A + (R.rate1 ^ 2 / (4 * b₀) + R.rate1 / 2) * A) * h * (RK + 2) ^ 3 := by
    let V : ℝ := -(R.rate1 ^ 2 / (4 * b₀) * x ^ 2) + R.rate1 / 2
    rw [show ((aP + aM - c0 : ℝ) : ℂ) * U n - (V : ℂ) * f x =
        (((aP + aM - c0) - V : ℝ) : ℂ) * U n + (V : ℂ) * (U n - f x) by push_cast; ring]
    have hV_le : |V| ≤ (R.rate1 ^ 2 / (4 * b₀) + R.rate1 / 2) * (RK + 2) ^ 3 := by
      dsimp only [V]; refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (by positivity), abs_of_pos (half_pos hr_pos)]
      have hx2 : x ^ 2 ≤ (RK + 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hxR.trans (le_add_of_nonneg_right zero_le_two)) 2
      have h1 : (1 : ℝ) ≤ (RK + 2) ^ 3 := one_le_pow₀ (by linarith)
      have h2 : (RK + 2) ^ 2 ≤ (RK + 2) ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
      have ha := mul_le_mul_of_nonneg_left (hx2.trans h2)
        (by positivity : 0 ≤ R.rate1 ^ 2 / (4 * b₀))
      have hb := mul_le_mul_of_nonneg_left h1 (half_pos hr_pos).le
      linarith
    have hp1 : ‖(((aP + aM - c0) - V : ℝ) : ℂ) * U n‖ ≤ C_pot * h * (RK + 2) ^ 3 * A := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hpot_x_err hUn_le (norm_nonneg _) (by positivity)
    have hp2 : ‖(V : ℂ) * (U n - f x)‖ ≤
        (R.rate1 ^ 2 / (4 * b₀) + R.rate1 / 2) * (RK + 2) ^ 3 * (A * h) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hV_le hU0_err (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  simp only [R.discreteOpApply_def, hn_gt1, ↓reduceIte, R.diffHO_def]
  rw [show Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * ((aP : ℂ) * (R.projP K (hfLp.toLp f)) (n + 1) +
        (aM : ℂ) * (R.projP K (hfLp.toLp f)) (n - 1) - (c0 : ℂ) * (R.projP K (hfLp.toLp f)) n) -
        ((b₀ : ℂ) * deriv (deriv f) x - ((R.rate1 ^ 2 / (4 * b₀) * x ^ 2 : ℝ) : ℂ) * f x +
          ((R.rate1 / 2 : ℝ) : ℂ) * f x) =
      ((((aP + aM) / 2 : ℝ) : ℂ) * (U (n + 1) - 2 * U n + U (n - 1)) -
        (b₀ : ℂ) * deriv (deriv f) x) +
        (((aP - aM) / 2 : ℝ) : ℂ) * (U (n + 1) - U (n - 1)) +
        (((aP + aM - c0 : ℝ) : ℂ) * U n -
          ((-(R.rate1 ^ 2 / (4 * b₀) * x ^ 2) + R.rate1 / 2 : ℝ) : ℂ) * f x) by
    dsimp only [U]; push_cast; ring]
  have hpow1 : (1 : ℝ) ≤ (RK + 2) ^ 3 := one_le_pow₀ (by linarith)
  have hpow2 : RK + 2 ≤ (RK + 2) ^ 3 := le_self_pow₀ (by linarith) (by decide)
  have h1' : (4 * b₀ * A + L * A) * h * (RK + 2) ≤ (4 * b₀ * A + L * A) * h * (RK + 2) ^ 3 :=
    mul_le_mul_of_nonneg_left hpow2 (by positivity)
  have h2' : 4 * L * A * h ≤ 4 * L * A * h * (RK + 2) ^ 3 :=
    le_mul_of_one_le_right (by positivity) hpow1
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add (hTerm1.trans h1') (hTerm2.trans h2')) hTerm3).trans_eq
      (by dsimp only [C_in]; ring))

/-- Proposition `\label{convS}`: for every $f \in C^3(\mathbb{R}; \mathbb{C})$ with
$\sum_{j=0}^3 \|f^{(j)}(x)\| \le A e^{-a|x|}$, the discretized operator converges strongly in
$L^2(\mathbb{R}; \mathbb{C})$ to the harmonic oscillator:
$\|Q_K \tilde{L}^{(K)} P_K f - \mathcal{H} f\|_{L^2} \to 0$ as $K \to \infty$. -/
theorem tendsto_embedQ_discreteOpApply_projP_sub_diffHO {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f)
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hbound : ∀ x : ℝ, ∑ j ∈ Finset.range 4, ‖iteratedDeriv j f x‖ ≤ A * Real.exp (-a * |x|))
    (hfLp : MemLp f 2 (volume : Measure ℝ)) :
    Tendsto (fun K : ℕ+ ↦
        ‖R.embedQ K ⟨R.discreteOpApply K (R.projP K (hfLp.toLp f)),
            R.memℓp_discreteOpApply_projP ha hA hbound hfLp K⟩ -
          (R.memLp_diffHO_of_exp_decay hf ha hA hbound).toLp (R.diffHO f)‖)
      atTop (𝓝 0) := by
  obtain ⟨M, hM, htail⟩ := R.discreteOpApply_tail_bound ha hA hbound hfLp
  obtain ⟨B, hB, hHO_dec⟩ := R.diffHO_exp_decay ha hA hbound
  obtain ⟨C_in, hC_in, hin⟩ := R.convS_interior_pointwise_bound hf ha hA hbound hfLp
  let hHO_Lp := R.memLp_diffHO_of_exp_decay hf ha hA hbound
  let uL : ℕ+ → l2Seq := fun K ↦
    ⟨R.discreteOpApply K (R.projP K (hfLp.toLp f)),
      R.memℓp_discreteOpApply_projP ha hA hbound hfLp K⟩
  let g : ℕ+ → l2Fun := fun K ↦ R.embedQ K (uL K) - hHO_Lp.toLp (R.diffHO f)
  suffices hsq : Tendsto (fun K : ℕ+ ↦ ‖g K‖ ^ 2) atTop (𝓝 0) by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun K ↦ by
      simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]; rfl
  let I₀ : ℝ := ∫ x : ℝ, Real.exp (-(a / 2) * |x|)
  have hI₀_int : Integrable (fun x : ℝ ↦ Real.exp (-(a / 2) * |x|)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_abs (half_pos ha)
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let C₁ : ℝ := M * Real.exp (3 * a / 4)
  let bd : ℕ+ → ℝ := fun K ↦
    2 * (Real.log K) ^ 2 * (C_in * (Real.sqrt K)⁻¹ * ((Real.log K) ^ 2 + 2) ^ 3) ^ 2 +
      (C₁ * (K : ℝ)⁻¹ + B * Real.exp (-(a / 4) * (Real.log K) ^ 2)) ^ 2 * I₀
  have hbd_tend : Tendsto bd atTop (𝓝 0) := by
    have ht1 : Tendsto (fun K : ℕ+ ↦
        2 * (Real.log K) ^ 2 * (C_in * (Real.sqrt K)⁻¹ * ((Real.log K) ^ 2 + 2) ^ 3) ^ 2)
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun K : ℕ+ ↦ 128 * C_in ^ 2 * ((Real.log K) ^ 14 / (K : ℝ) ^ (1 : ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_log_pow_div_rpow 14 zero_lt_one).const_mul (128 * C_in ^ 2)
      refine squeeze_zero_norm' ?_ hmul
      filter_upwards [(Real.tendsto_log_atTop.comp
        tendsto_pnatCast_atTop_atTop).eventually_ge_atTop 2]
        with K hK
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_one]
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
      have hsq_K : ((Real.sqrt K)⁻¹) ^ 2 = (K : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hKpos.le]
      have hlog2 : 2 ≤ Real.log K := hK
      have hpow6 : ((Real.log K) ^ 2 + 2) ^ 6 ≤ 64 * (Real.log K) ^ 12 :=
        (pow_le_pow_left₀ (by positivity) (by nlinarith : (Real.log K) ^ 2 + 2 ≤
          2 * (Real.log K) ^ 2) 6).trans_eq (by ring)
      rw [show 2 * (Real.log K) ^ 2 * (C_in * (Real.sqrt K)⁻¹ * ((Real.log K) ^ 2 + 2) ^ 3) ^ 2 =
          2 * C_in ^ 2 * ((Real.log K) ^ 2 * ((Real.log K) ^ 2 + 2) ^ 6) / (K : ℝ) by
        rw [mul_pow, mul_pow, hsq_K, ← pow_mul]; ring]
      calc 2 * C_in ^ 2 * ((Real.log K) ^ 2 * ((Real.log K) ^ 2 + 2) ^ 6) / (K : ℝ)
          ≤ 2 * C_in ^ 2 * ((Real.log K) ^ 2 * (64 * (Real.log K) ^ 12)) / (K : ℝ) := by gcongr
        _ = 128 * C_in ^ 2 * ((Real.log K) ^ 14 / (K : ℝ)) := by ring
    have ht2 : Tendsto (fun K : ℕ+ ↦
        (C₁ * (K : ℝ)⁻¹ + B * Real.exp (-(a / 4) * (Real.log K) ^ 2)) ^ 2 * I₀) atTop (𝓝 0) := by
      have ha1 : Tendsto (fun K : ℕ+ ↦ C₁ * (K : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_inv_atTop_zero.comp tendsto_pnatCast_atTop_atTop).const_mul C₁
      have ha2 : Tendsto (fun K : ℕ+ ↦ B * Real.exp (-(a / 4) * (Real.log K) ^ 2)) atTop (𝓝 0) := by
        have hneg : Tendsto (fun K : ℕ+ ↦ -(a / 4) * (Real.log K) ^ 2) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith)
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (Real.tendsto_log_atTop.comp tendsto_pnatCast_atTop_atTop))
        simpa only [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_atBot.comp hneg).const_mul B
      simpa only [add_zero, zero_pow two_ne_zero, zero_mul] using ((ha1.add ha2).pow 2).mul_const I₀
    simpa only [add_zero] using ht1.add ht2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hbd_tend
  have hlog_ge : ∀ᶠ K : ℕ+ in atTop, 4 / a ≤ Real.log K :=
    (Real.tendsto_log_atTop.comp tendsto_pnatCast_atTop_atTop).eventually_ge_atTop (4 / a)
  have hcov : ∀ᶠ K : ℕ+ in atTop, (Real.log K) ^ 2 + 1 ≤ R.xStar * Real.sqrt K := by
    have h1 := (tendsto_log_pow_div_rpow 2 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (Metric.ball_mem_nhds 0 (half_pos R.xStar_pos))
    have h2 := (Real.tendsto_sqrt_atTop.comp tendsto_pnatCast_atTop_atTop).eventually_ge_atTop
      (2 / R.xStar)
    filter_upwards [h1, h2] with K hK1 hK2
    change dist ((Real.log K) ^ 2 / (K : ℝ) ^ (1 / 2 : ℝ)) 0 < R.xStar / 2 at hK1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hK1
    have hsq2 : 2 / R.xStar ≤ Real.sqrt K := hK2
    have hlt := (div_lt_iff₀ (sqrt_pnat_pos K)).mp hK1
    have hge := (div_le_iff₀ R.xStar_pos).mp hsq2
    nlinarith
  filter_upwards [hin, hlog_ge, hcov] with K hKin hKlog hKcov
  rw [l2Fun_norm_sq_eq_integral (g K)]
  let RK : ℝ := (Real.log K) ^ 2; let S : Set ℝ := Set.Icc (-RK) RK
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hg_int : Integrable (fun x : ℝ ↦ ‖(g K : ℝ → ℂ) x‖ ^ 2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g K))).mp (Lp.memLp (g K))
  rw [← integral_add_compl hS_meas hg_int]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hae_g : (g K : ℝ → ℂ) =ᵐ[volume] fun x ↦ R.embedQFun K (uL K) x - R.diffHO f x := by
    filter_upwards [Lp.coeFn_sub (R.embedQ K (uL K)) (hHO_Lp.toLp (R.diffHO f)),
      R.coeFn_embedQ_ae K (uL K), hHO_Lp.coeFn_toLp] with x h1 h2 h3
    change ((R.embedQ K (uL K) - hHO_Lp.toLp (R.diffHO f) : l2Fun) : ℝ → ℂ) x = _
    rw [h1, Pi.sub_apply, h3]; exact congrArg (· - R.diffHO f x) h2
  have hae_sq : (fun x : ℝ ↦ ‖(g K : ℝ → ℂ) x‖ ^ 2) =ᵐ[volume]
      fun x : ℝ ↦ ‖R.embedQFun K (uL K) x - R.diffHO f x‖ ^ 2 :=
    hae_g.mono fun x hx ↦ by dsimp only; rw [hx]
  have hInt_in : ∫ x in S, ‖(g K : ℝ → ℂ) x‖ ^ 2 ≤
      2 * RK * (C_in * (Real.sqrt K)⁻¹ * (RK + 2) ^ 3) ^ 2 := by
    rw [setIntegral_congr_ae hS_meas (hae_sq.mono fun x hx _ ↦ hx)]
    have hpt : ∀ x ∈ S, ‖R.embedQFun K (uL K) x - R.diffHO f x‖ ^ 2 ≤
        (C_in * (Real.sqrt K)⁻¹ * (RK + 2) ^ 3) ^ 2 := by
      intro x hxS
      have hhalf : (1 / 2 : ℝ) / Real.sqrt K ≤ 1 := by
        rw [div_le_one (sqrt_pnat_pos K)]; linarith [one_le_sqrt_pnat K]
      have hx_mem : x ∈ ⋃ n : ℕ+, R.cellInterval K n := by
        rw [R.iUnion_cellInterval K, Set.mem_Ici]; linarith [hxS.1]
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx_mem
      rw [R.embedQFun_of_mem K (uL K) hxn]
      exact pow_le_pow_left₀ (norm_nonneg _) (hKin x n (abs_le.mpr hxS) hxn) 2
    have hS_fin : volume S < ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hS_volR : volume.real S = 2 * RK := by
      rw [Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [sq_nonneg (Real.log K)])]
      ring
    exact (setIntegral_mono_on (hg_int.integrableOn.congr_fun_ae (ae_restrict_of_ae hae_sq))
      (integrableOn_const (hs := hS_fin.ne)) hS_meas hpt).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, hS_volR])
  have hInt_out : ∫ x in Sᶜ, ‖(g K : ℝ → ℂ) x‖ ^ 2 ≤
      (C₁ * (K : ℝ)⁻¹ + B * Real.exp (-(a / 4) * RK)) ^ 2 * I₀ := by
    rw [setIntegral_congr_ae hS_meas.compl (hae_sq.mono fun x hx _ ↦ hx)]
    have hK_exp : (K : ℝ) * Real.exp (-(a / 2) * RK) ≤ (K : ℝ)⁻¹ := by
      have hlog_pos : 0 < Real.log K := lt_of_lt_of_le (by positivity) hKlog
      have h4a : 4 ≤ a * Real.log K := ((div_le_iff₀ ha).mp hKlog).trans_eq (mul_comm _ _)
      have h1 : 2 * Real.log K ≤ (a / 2) * RK := by dsimp only [RK]; rw [sq]; nlinarith
      calc (K : ℝ) * Real.exp (-(a / 2) * RK)
          = Real.exp (Real.log K + -(a / 2) * RK) := by rw [Real.exp_add, Real.exp_log hKpos]
        _ ≤ Real.exp (-Real.log K) := Real.exp_le_exp.mpr (by linarith)
        _ = (K : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hKpos]
    have hpt : ∀ x ∈ Sᶜ, ‖R.embedQFun K (uL K) x - R.diffHO f x‖ ^ 2 ≤
        (C₁ * (K : ℝ)⁻¹ + B * Real.exp (-(a / 4) * RK)) ^ 2 * Real.exp (-(a / 2) * |x|) := by
      intro x hxSc
      have hx_gt : RK < |x| := by
        rw [Set.mem_compl_iff, Set.mem_Icc] at hxSc; by_contra! hle; exact hxSc (abs_le.mp hle)
      have hQ_le : ‖R.embedQFun K (uL K) x‖ ≤ C₁ * (K : ℝ)⁻¹ * Real.exp (-(a / 4) * |x|) := by
        by_cases hx : ∃ n : ℕ+, x ∈ R.cellInterval K n
        · obtain ⟨n, hxn⟩ := hx
          rw [R.embedQFun_of_mem K (uL K) hxn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (rpow_quarter_pos K)]
          let xn : ℝ := (n : ℝ) / Real.sqrt K - R.xStar * Real.sqrt K
          have hdist : |x - xn| ≤ 1 := by
            rw [R.cellInterval_mem_iff] at hxn
            have hhalf : (1 / 2 : ℝ) / Real.sqrt K ≤ 1 := by
              rw [div_le_one (sqrt_pnat_pos K)]; linarith [one_le_sqrt_pnat K]
            dsimp only [xn]; rw [abs_le]; constructor <;> [
              linarith [show ((n : ℝ) - 1 / 2) / Real.sqrt K =
                (n : ℝ) / Real.sqrt K - (1 / 2) / Real.sqrt K by ring];
              linarith [show ((n : ℝ) + 1 / 2) / Real.sqrt K =
                (n : ℝ) / Real.sqrt K + (1 / 2) / Real.sqrt K by ring]]
          have habs : |x| - 1 ≤ |xn| := by have := abs_sub_abs_le_abs_sub x xn; linarith
          have hexp1 : Real.exp (-(3 * a / 4) * |xn|) ≤
              Real.exp (3 * a / 4) * Real.exp (-(3 * a / 4) * |x|) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          have hK_pow : (K : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) = (K : ℝ) := by
            rw [← Real.rpow_add hKpos]; norm_num
          have hsplit : Real.exp (-(3 * a / 4) * |x|) =
              Real.exp (-(a / 2) * |x|) * Real.exp (-(a / 4) * |x|) := by
            rw [← Real.exp_add]; congr 1; ring
          have hexp2 : Real.exp (-(a / 2) * |x|) ≤ Real.exp (-(a / 2) * RK) :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc (K : ℝ) ^ (1 / 4 : ℝ) * ‖(uL K) n‖
              ≤ (K : ℝ) ^ (1 / 4 : ℝ) * (M * (K : ℝ) ^ (3 / 4 : ℝ) *
                  (Real.exp (3 * a / 4) * Real.exp (-(3 * a / 4) * |x|))) :=
                mul_le_mul_of_nonneg_left
                  ((htail K n).trans (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
                  (rpow_quarter_pos K).le
            _ = C₁ * ((K : ℝ) * Real.exp (-(a / 2) * |x|)) * Real.exp (-(a / 4) * |x|) := by
                rw [hsplit]; dsimp only [C₁]
                calc _ = M * Real.exp (3 * a / 4) *
                      (((K : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ)) *
                        Real.exp (-(a / 2) * |x|)) * Real.exp (-(a / 4) * |x|) := by ring
                  _ = _ := by rw [hK_pow]
            _ ≤ C₁ * ((K : ℝ) * Real.exp (-(a / 2) * RK)) * Real.exp (-(a / 4) * |x|) := by gcongr
            _ ≤ C₁ * (K : ℝ)⁻¹ * Real.exp (-(a / 4) * |x|) := by gcongr
        · push Not at hx; rw [R.embedQFun_of_notMem K (uL K) hx, norm_zero]; positivity
      have hHO_le : ‖R.diffHO f x‖ ≤ B * Real.exp (-(a / 4) * RK) * Real.exp (-(a / 4) * |x|) := by
        have hsplit : Real.exp (-(a / 2) * |x|) =
            Real.exp (-(a / 4) * |x|) * Real.exp (-(a / 4) * |x|) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp2 : Real.exp (-(a / 4) * |x|) ≤ Real.exp (-(a / 4) * RK) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc ‖R.diffHO f x‖ ≤ B * Real.exp (-(a / 2) * |x|) := hHO_dec x
          _ = B * Real.exp (-(a / 4) * |x|) * Real.exp (-(a / 4) * |x|) := by rw [hsplit]; ring
          _ ≤ _ := by gcongr
      have hsum : ‖R.embedQFun K (uL K) x - R.diffHO f x‖ ≤
          (C₁ * (K : ℝ)⁻¹ + B * Real.exp (-(a / 4) * RK)) * Real.exp (-(a / 4) * |x|) :=
        (norm_sub_le _ _).trans (by linarith)
      exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans_eq (by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring)
    calc ∫ x in Sᶜ, ‖R.embedQFun K (uL K) x - R.diffHO f x‖ ^ 2
        ≤ ∫ x in Sᶜ, (C₁ * (K : ℝ)⁻¹ + B * Real.exp (-(a / 4) * RK)) ^ 2 *
            Real.exp (-(a / 2) * |x|) :=
          setIntegral_mono_on (hg_int.integrableOn.congr_fun_ae (ae_restrict_of_ae hae_sq))
            ((hI₀_int.const_mul _).integrableOn) hS_meas.compl hpt
      _ = (C₁ * (K : ℝ)⁻¹ + B * Real.exp (-(a / 4) * RK)) ^ 2 *
            ∫ x in Sᶜ, Real.exp (-(a / 2) * |x|) := integral_const_mul _ _
      _ ≤ _ := by
          gcongr
          exact setIntegral_le_integral hI₀_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  exact add_le_add hInt_in hInt_out

end ConvergenceConvS

end BirthDeathRates

end Papers.arxiv_2204_10748

end
