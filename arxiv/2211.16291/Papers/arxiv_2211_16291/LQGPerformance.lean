module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.StochasticLQGCost

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MIMO Plancherel `H₂` Theorem and Frequency-Domain LQG Cost Formula

This module formalizes the MIMO Parseval/Plancherel identity equating the squared `H₂` norm with
the controllability-Gramian trace (`h2Norm_transferMatrix_sq_eq_trace_gramian`), the block-sum
identity `h2Norm_fromBlocks_sq`, the canonical LQG cost functional `lqgCost`, and `arxiv.tex`
Lemma 2 (`lemma_LQG_cost` / `lemma_LQG_cost_canonical`).
-/

@[expose] public section

noncomputable section

open Complex Filter FourierTransform Matrix MeasureTheory Polynomial ProbabilityTheory SchwartzMap
  TauCeti TauCeti.Probability Topology
open scoped ComplexInnerProductSpace Matrix NNReal Polynomial

namespace Papers.arxiv_2211_16291

/-! ### 1. Plancherel Theorem for `transferMatrix` and Controllability Gramians -/

section MIMOPlancherel

private lemma fourier_toLp_ae_eq_of_integrable_of_memLp {f : ℝ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((Lp.fourierTransformₗᵢ ℝ ℂ (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕 f := by
  let f₂ : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  let g₂ : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f₂
  have hfhat_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  have hdiff_loc : LocallyIntegrable (fun ξ : ℝ ↦ (g₂ : ℝ → ℂ) ξ - 𝓕 f ξ) volume :=
    ((Lp.memLp g₂).locallyIntegrable one_le_two).sub hfhat_cont.locallyIntegrable
  have hdiff_ae : (fun ξ : ℝ ↦ (g₂ : ℝ → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun φ hφ_smooth hφ_cpt ↦ ?_
    have hψ_cpt : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
    let ψ : SchwartzMap ℝ ℂ := hψ_cpt.toSchwartzMap hψ_smooth
    have hψ_apply : ∀ ξ : ℝ, ψ ξ = (φ ξ : ℂ) := fun ξ ↦ by
      simp [ψ, HasCompactSupport.toSchwartzMap_toFun]
    have hint_L2 : Integrable (fun ξ : ℝ ↦ φ ξ • (g₂ : ℝ → ℂ) ξ) volume :=
      ((Lp.memLp g₂).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
        hφ_smooth.continuous hφ_cpt
    have hint_fhat : Integrable (fun ξ : ℝ ↦ φ ξ • 𝓕 f ξ) volume :=
      (Continuous.smul hφ_smooth.continuous hfhat_cont).integrable_of_hasCompactSupport
        hφ_cpt.smul_right
    have hsub_eq : (∫ ξ : ℝ, φ ξ • ((g₂ : ℝ → ℂ) ξ - 𝓕 f ξ)) =
        (∫ ξ : ℝ, φ ξ • (g₂ : ℝ → ℂ) ξ) - ∫ ξ : ℝ, φ ξ • 𝓕 f ξ := by
      simp_rw [smul_sub]
      exact integral_sub hint_L2 hint_fhat
    rw [hsub_eq, sub_eq_zero]
    let fψ : SchwartzMap ℝ ℂ := 𝓕 ψ
    have hlhs : (∫ ξ : ℝ, φ ξ • (g₂ : ℝ → ℂ) ξ) = ∫ x : ℝ, (fψ : ℝ → ℂ) x * f x := by
      have h1 : (∫ ξ : ℝ, φ ξ • (g₂ : ℝ → ℂ) ξ) = Lp.toTemperedDistribution g₂ ψ := by
        rw [Lp.toTemperedDistribution_apply]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        simp [hψ_apply ξ, Complex.real_smul]
      have hdist_eq : (g₂ : 𝓢'(ℝ, ℂ)) = 𝓕 (f₂ : 𝓢'(ℝ, ℂ)) :=
        (Lp.fourier_toTemperedDistribution_eq f₂).symm
      have h2 : Lp.toTemperedDistribution g₂ ψ = Lp.toTemperedDistribution f₂ fψ :=
        congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T ψ) hdist_eq
      rw [h1, h2, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      dsimp [f₂]; rw [hx]
    have hrhs : (∫ ξ : ℝ, φ ξ • 𝓕 f ξ) = ∫ x : ℝ, (fψ : ℝ → ℂ) x * f x := by
      have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hf1
      have hsymm : (innerₗ ℝ).flip = innerₗ ℝ := LinearMap.ext₂ fun x y ↦ by simp
      rw [hsymm] at hflip
      calc (∫ ξ : ℝ, φ ξ • 𝓕 f ξ)
          = ∫ ξ : ℝ, ψ ξ * 𝓕 f ξ := by
            refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
            simp [hψ_apply ξ, Complex.real_smul]
        _ = ∫ x : ℝ, 𝓕 (ψ : ℝ → ℂ) x * f x := hflip.symm
        _ = ∫ x : ℝ, (fψ : ℝ → ℂ) x * f x := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp [fψ]; rw [SchwartzMap.fourier_coe]
    rw [hlhs, hrhs]
  filter_upwards [hdiff_ae] with ξ hξ
  exact sub_eq_zero.mp hξ

private lemma plancherel_norm_sq_of_integrable_of_memLp {f : ℝ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume ∧
      (∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let f₂ : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  let g₂ : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f₂
  have hae : (g₂ : ℝ → ℂ) =ᵐ[volume] 𝓕 f := fourier_toLp_ae_eq_of_integrable_of_memLp hf1 hf2
  have hfhat_mem : MemLp (𝓕 f) 2 volume := (Lp.memLp g₂).ae_eq hae
  have hfhat_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hfhat_mem.aestronglyMeasurable).mp hfhat_mem
  have hnorm_sq : ∀ g : Lp ℂ 2 (volume : Measure ℝ), ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := fun g ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    change Complex.reCLM (∫ x : ℝ, ⟪(g : ℝ → ℂ) x, (g : ℝ → ℂ) x⟫) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [← Complex.ofReal_pow]
  have heq_norm : ‖g₂‖ ^ 2 = ‖f₂‖ ^ 2 := by rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f₂]
  rw [hnorm_sq g₂, hnorm_sq f₂] at heq_norm
  have hlhs : (∫ ξ : ℝ, ‖(g₂ : ℝ → ℂ) ξ‖ ^ 2) = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ; rw [hξ]
  have hrhs : (∫ x : ℝ, ‖(f₂ : ℝ → ℂ) x‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx]
  rw [hlhs, hrhs] at heq_norm
  exact ⟨hfhat_int, heq_norm⟩

private lemma fourier_causal_hurwitz_matrix_entry {n m p : Type*}
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (i : p) (j : m) :
    let h : ℝ → ℂ := fun t ↦
      if 0 ≤ t then Complex.ofReal ((C * NormedSpace.exp (t • A) * B) i j) else 0
    Integrable h volume ∧ MemLp h 2 volume ∧
      (∀ ξ : ℝ, 𝓕 h ξ = evalEntry (transferMatrix A B C i j) (Complex.I * (2 * Real.pi * ξ))) := by
  classical
  intro h
  obtain ⟨K₀, α, hK₀, hα, hdec⟩ := hA.exists_l2_opNorm_exp_smul_le
  let b : n → ℝ := fun a ↦ B a j
  let r : n → ℝ := C i
  let Lr : ℝ := ∑ a : n, |r a|
  let Lb : ℝ := ∑ a : n, |b a|
  let M : ℝ := Lr * (K₀ * Lb)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg hK₀.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hCEB_eq (t : ℝ) : (C * NormedSpace.exp (t • A) * B) i j =
      dotProduct r (NormedSpace.exp (t • A) *ᵥ b) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, r, b, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp_vec_decay (t : ℝ) (ht : 0 ≤ t) :
      ‖NormedSpace.exp (t • A) *ᵥ b‖ ≤ (K₀ * Lb) * Real.exp (-α * t) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [Real.norm_eq_abs]
    open scoped Matrix.Norms.L2Operator in
    calc |∑ k : n, NormedSpace.exp (t • A) a k * b k|
        ≤ ∑ k : n, |NormedSpace.exp (t • A) a k * b k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : n, (K₀ * Real.exp (-α * t)) * |b k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          have hk := (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (t • A)) a k).trans
            (hdec t ht)
          rw [Real.norm_eq_abs] at hk
          exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      _ = (K₀ * Lb) * Real.exp (-α * t) := by
          dsimp only [Lb]; rw [← Finset.mul_sum]; ring
  have hCEB_bound (t : ℝ) (ht : 0 ≤ t) :
      |(C * NormedSpace.exp (t • A) * B) i j| ≤ M * Real.exp (-α * t) := by
    rw [hCEB_eq t]
    calc |dotProduct r (NormedSpace.exp (t • A) *ᵥ b)|
        = |∑ a : n, r a * (NormedSpace.exp (t • A) *ᵥ b) a| := rfl
      _ ≤ ∑ a : n, |r a * (NormedSpace.exp (t • A) *ᵥ b) a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : n, |r a| * ‖(NormedSpace.exp (t • A) *ᵥ b) a‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ a : n, |r a| * ‖NormedSpace.exp (t • A) *ᵥ b‖ :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm _ a) (abs_nonneg _)
      _ = Lr * ‖NormedSpace.exp (t • A) *ᵥ b‖ := by rw [← Finset.sum_mul]
      _ ≤ Lr * ((K₀ * Lb) * Real.exp (-α * t)) :=
          mul_le_mul_of_nonneg_left (hexp_vec_decay t ht)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = M * Real.exp (-α * t) := by dsimp [M]; ring
  have hh_unif (t : ℝ) : ‖h t‖ ≤ M := by
    by_cases ht : 0 ≤ t
    · simp only [h, ht, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact (hCEB_bound t ht).trans
        (mul_le_of_le_one_right hM_nn (Real.exp_le_one_iff.mpr (by nlinarith)))
    · simp [h, ht, hM_nn]
  have hexp_vec_cont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ b :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Matrix.hasDerivAt_exp_smul_mulVec A b t).continuousAt
  have hh_cont_inner :
      Continuous fun t : ℝ ↦ Complex.ofReal ((C * NormedSpace.exp (t • A) * B) i j) := by
    have hdot : Continuous fun t : ℝ ↦ (C * NormedSpace.exp (t • A) * B) i j := by
      simp_rw [hCEB_eq]
      exact continuous_const.dotProduct hexp_vec_cont
    exact Complex.continuous_ofReal.comp hdot
  have hh_meas : AEStronglyMeasurable h volume := by
    have hind : h = Set.indicator (Set.Ici 0)
        (fun t ↦ Complex.ofReal ((C * NormedSpace.exp (t • A) * B) i j)) := by
      ext t; by_cases ht : 0 ≤ t <;> simp [h, ht]
    rw [hind]
    exact (hh_cont_inner.measurable.indicator measurableSet_Ici).aestronglyMeasurable
  have hh_int : Integrable h volume := by
    have hdom : Integrable (Set.indicator (Set.Ioi (0 : ℝ))
        (fun t : ℝ ↦ M * Real.exp (-α * t))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul M)
    refine hdom.mono' hh_meas ?_
    have hzero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hzero] with t ht0
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hn1 : ¬ (0 ≤ t) := not_le.mpr hneg
      have hn2 : t ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hneg.le
      simp [h, hn1, hn2]
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
      simpa [h, hpos.le, Complex.norm_real, Real.norm_eq_abs] using hCEB_bound t hpos.le
  have hh_l2 : MemLp h 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hh_meas]
    refine (hh_int.norm.const_mul M).mono'
      (hh_meas.norm.aemeasurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hh_unif t) (norm_nonneg _)
  refine ⟨hh_int, hh_l2, fun ξ ↦ ?_⟩
  set z : ℂ := Complex.I * (2 * Real.pi * ξ)
  set Aℂ : Matrix n n ℂ := A.map Complex.ofReal
  set bℂ : n → ℂ := Complex.ofReal ∘ b
  set rℂ : n → ℂ := Complex.ofReal ∘ r
  let w : ℝ → n → ℂ :=
    fun t ↦ Complex.exp (-(z * t)) • (Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b))
  have hcexp_norm (t : ℝ) : ‖Complex.exp (-(z * t))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-(z * (t : ℂ))).re = 0 := by simp [z, Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hw_norm (t : ℝ) (ht : 0 ≤ t) : ‖w t‖ ≤ (K₀ * Lb) * Real.exp (-α * t) := by
    rw [norm_smul, hcexp_norm t, one_mul]
    have hpi_eq : ‖(Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b) : n → ℂ)‖ =
        ‖NormedSpace.exp (t • A) *ᵥ b‖ := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ ?_)
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ ?_)
      · simpa using norm_le_pi_norm (NormedSpace.exp (t • A) *ᵥ b) a
      · simpa using norm_le_pi_norm (Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b)) a
    rw [hpi_eq]
    exact hexp_vec_decay t ht
  have hw_tendsto : Tendsto w atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (K₀ * Lb) * Real.exp (-α * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hw_norm t ht
    · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (K₀ * Lb)
  have hw_int : IntegrableOn w (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (K₀ * Lb) * Real.exp (-α * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (K₀ * Lb)
    have hw_cont : Continuous w :=
      Continuous.smul
        (Complex.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul Complex.continuous_ofReal)))
        (continuous_pi fun a ↦
          Complex.continuous_ofReal.comp ((continuous_apply a).comp hexp_vec_cont))
    refine hdom.mono' hw_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hw_norm t ht.le
  let Mz : Matrix n n ℂ := z • (1 : Matrix n n ℂ) - Aℂ
  let L_Mz : (n → ℂ) →L[ℝ] (n → ℂ) :=
    (Mz.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  have hw_deriv (t : ℝ) : HasDerivAt w (-(L_Mz (w t))) t := by
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(z * s)))
        (-z * Complex.exp (-(z * t))) t := by
      have hd_arg : HasDerivAt (fun ζ : ℂ ↦ -(z * ζ)) (-z) (t : ℂ) :=
        (((hasDerivAt_id (t : ℂ)).const_mul z).neg).congr_deriv (by ring)
      simpa [mul_comm] using ((Complex.hasDerivAt_exp _).comp (t : ℂ) hd_arg).comp_ofReal
    have hd_real : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ b)
        (A *ᵥ (NormedSpace.exp (t • A) *ᵥ b)) t := by
      simpa [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A b t
    have hd_vec : HasDerivAt
        (fun s : ℝ ↦ (Complex.ofReal ∘ (NormedSpace.exp (s • A) *ᵥ b) : n → ℂ))
        (Aℂ *ᵥ (Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b))) t := by
      refine hasDerivAt_pi.mpr fun a ↦ ?_
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pi.mp hd_real) a)
      refine hc.congr_deriv ?_
      simp [Aℂ, Matrix.mulVec, dotProduct]
    refine (hd_exp.smul hd_vec).congr_deriv ?_
    ext a
    simp [L_Mz, Mz, w]
    ring
  have hint_deriv : IntegrableOn (fun t : ℝ ↦ -(L_Mz (w t))) (Set.Ioi 0) volume :=
    (-L_Mz).integrable_comp hw_int
  have hioi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hw_deriv t) hint_deriv hw_tendsto
  have hw0 : w 0 = bℂ := by ext a; simp [w, bℂ]
  rw [hw0, zero_sub] at hioi
  have hpull : (∫ t in Set.Ioi (0 : ℝ), -(L_Mz (w t))) = -(L_Mz (∫ t in Set.Ioi 0, w t)) :=
    (-L_Mz).integral_comp_comm hw_int
  rw [hpull] at hioi
  have hMz_eq : Mz *ᵥ (∫ t in Set.Ioi (0 : ℝ), w t) = bℂ := neg_inj.mp hioi
  have hdet_ne : Mz.det ≠ 0 := by
    let ψ : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom z
    have hMc : Mz = (Matrix.charmatrix A).map ψ := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Mz, Aℂ, Matrix.charmatrix, ψ]
      · simp [Mz, Aℂ, Matrix.charmatrix, hab, ψ]
    have hdet_eq : Mz.det = (A.charpoly.map Complex.ofRealHom).eval z := by
      rw [hMc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp [Matrix.charpoly, ψ, Polynomial.eval_map]
    rw [hdet_eq]
    intro heval
    have haev : Polynomial.aeval z A.charpoly = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact heval
    have hre : z.re < 0 := Matrix.isHurwitzStable_iff.mp hA z haev
    have hz_re : z.re = 0 := by simp [z, Complex.mul_re]
    linarith
  have hdet_u : IsUnit Mz.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hint_w_eq : (∫ t in Set.Ioi (0 : ℝ), w t) = Mz⁻¹ *ᵥ bℂ := by
    rw [← hMz_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mz hdet_u, Matrix.one_mulVec]
  let φr : (n → ℂ) →L[ℝ] ℂ :=
    ({ toFun := fun x ↦ dotProduct rℂ x
       map_add' := fun x y ↦ dotProduct_add rℂ x y
       map_smul' := fun c x ↦ by
         simp [dotProduct_smul, Complex.real_smul] } : (n → ℂ) →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hf_eq : 𝓕 h ξ = ∫ t in Set.Ioi (0 : ℝ), φr (w t) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hind_eq :
        (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • h v) =
          Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ φr (w t)) := by
      ext t
      by_cases ht : 0 ≤ t
      · rw [Set.indicator_of_mem ht]
        change Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • h t = dotProduct rℂ (w t)
        simp only [h, ht, ↓reduceIte, w, dotProduct_smul, smul_eq_mul]
        have harg : (↑(-2 * Real.pi * t * ξ) : ℂ) * Complex.I = -(z * t) := by
          dsimp [z]; push_cast; ring
        have hdot_real : Complex.ofReal ((C * NormedSpace.exp (t • A) * B) i j) =
            dotProduct rℂ (Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b)) := by
          rw [hCEB_eq t]
          simp [rℂ, dotProduct]
        rw [harg, hdot_real]
      · rw [Set.indicator_of_notMem ht]
        simp [h, ht]
    rw [hind_eq, integral_indicator measurableSet_Ici,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have heval_eq : evalEntry (transferMatrix A B C i j) z = dotProduct rℂ (Mz⁻¹ *ᵥ bℂ) := by
    have hz_re : 0 ≤ z.re := by simp [z, Complex.mul_re]
    have htr := evalTransfer_transferMatrix_with_hurwitz A B C hA hz_re
    have hij := congrArg (fun M : Matrix p m ℂ ↦ M i j) htr
    rw [evalTransfer_apply, Matrix.pencilTransfer_apply] at hij
    change evalEntry (transferMatrix A B C i j) z =
      (C.map Complex.ofReal * Mz⁻¹ * B.map Complex.ofReal) i j at hij
    rw [hij]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, rℂ, bℂ, Function.comp_apply,
      Matrix.map_apply, Finset.mul_sum, Finset.sum_mul, r, b]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hf_eq, φr.integral_comp_comm hw_int, hint_w_eq, heval_eq]
  rfl

private lemma integrable_finset_sum_on {ι : Type*} (s : Finset ι) (μ : Measure ℝ)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω : ℝ ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma sum_sq_mul_exp_eq_trace {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (C : Matrix p n ℝ) (E : Matrix n n ℝ) (B : Matrix n m ℝ) :
    ∑ i : p, ∑ j : m, ((C * E * B) i j) ^ 2 = ((Cᵀ * C) * (E * (B * Bᵀ) * Eᵀ)).trace := by
  calc ∑ i : p, ∑ j : m, ((C * E * B) i j) ^ 2
      = ((C * E * B) * (C * E * B)ᵀ).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    _ = ((C * (E * (B * Bᵀ) * Eᵀ)) * Cᵀ).trace := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (Cᵀ * (C * (E * (B * Bᵀ) * Eᵀ))).trace := Matrix.trace_mul_comm _ _
    _ = ((Cᵀ * C) * (E * (B * Bᵀ) * Eᵀ)).trace := by simp only [Matrix.mul_assoc]

/-- **MIMO Plancherel / Gramian trace formula**: for any Hurwitz-stable state-space realization
`(A, B, C)`, `‖transferMatrix A B C‖_{H_2} ^ 2 = tr((Cᵀ C) infiniteControllabilityGramian A B)`.
-/
theorem h2Norm_transferMatrix_sq_eq_trace_gramian {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    h2Norm (transferMatrix A B C) ^ 2 =
      ((Cᵀ * C) * Matrix.infiniteControllabilityGramian A B).trace := by
  have hmem : MemRH2 (transferMatrix A B C) := memRH2_transferMatrix_of_isHurwitzStable A B C hA
  let h : p → m → ℝ → ℂ := fun i j t ↦
    if 0 ≤ t then Complex.ofReal ((C * NormedSpace.exp (t • A) * B) i j) else 0
  have hint_freq (i : p) (j : m) :
      Integrable (fun ω : ℝ ↦ ‖evalEntry (transferMatrix A B C i j) (Complex.I * ω)‖ ^ 2)
        volume :=
    integrable_normSq_evalEntry_imagAxis (hmem.1 i j) (hmem.2.hasNoImagPole i j)
  have hplanch (i : p) (j : m) :
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖evalEntry (transferMatrix A B C i j) (Complex.I * ω)‖ ^ 2 =
        ∫ t in Set.Ici (0 : ℝ), ((C * NormedSpace.exp (t • A) * B) i j) ^ 2 ∧
      IntegrableOn (fun t : ℝ ↦ ((C * NormedSpace.exp (t • A) * B) i j) ^ 2)
        (Set.Ici (0 : ℝ)) volume := by
    obtain ⟨hh_int, hh_l2, hF⟩ := fourier_causal_hurwitz_matrix_entry hA B C i j
    obtain ⟨_, hF_eq⟩ := plancherel_norm_sq_of_integrable_of_memLp hh_int hh_l2
    have hcomp := Measure.integral_comp_mul_left
      (fun ω : ℝ ↦ ‖evalEntry (transferMatrix A B C i j) (Complex.I * ω)‖ ^ 2) (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul] at hcomp
    have hcomp' :
        ∫ ξ : ℝ, ‖evalEntry (transferMatrix A B C i j) (Complex.I * (2 * Real.pi * ξ))‖ ^ 2 =
          (2 * Real.pi)⁻¹ *
            ∫ ω : ℝ, ‖evalEntry (transferMatrix A B C i j) (Complex.I * ω)‖ ^ 2 := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc] using hcomp
    have hfourier :
        (fun ξ : ℝ ↦ ‖evalEntry (transferMatrix A B C i j) (Complex.I * (2 * Real.pi * ξ))‖ ^ 2) =
          fun ξ : ℝ ↦ ‖𝓕 (h i j) ξ‖ ^ 2 := funext fun ξ ↦ by rw [hF ξ]
    have hind : (fun t : ℝ ↦ ‖h i j t‖ ^ 2) =
        Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ ((C * NormedSpace.exp (t • A) * B) i j) ^ 2) := by
      ext t; by_cases ht : 0 ≤ t <;> simp [h, ht, Complex.norm_real, sq_abs]
    have h_l2_int : Integrable (fun t : ℝ ↦ ‖h i j t‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hh_l2.aestronglyMeasurable).mp hh_l2
    rw [hind] at h_l2_int
    have h_on : IntegrableOn (fun t : ℝ ↦ ((C * NormedSpace.exp (t • A) * B) i j) ^ 2)
        (Set.Ici (0 : ℝ)) volume :=
      (integrable_indicator_iff measurableSet_Ici).mp h_l2_int
    have htime : ∫ t : ℝ, ‖h i j t‖ ^ 2 =
        ∫ t in Set.Ici (0 : ℝ), ((C * NormedSpace.exp (t • A) * B) i j) ^ 2 := by
      rw [hind, integral_indicator measurableSet_Ici]
    refine ⟨?_, h_on⟩
    rw [← hcomp', hfourier, hF_eq, htime]
  have hint_time (i : p) (j : m) :
      IntegrableOn (fun t : ℝ ↦ ((C * NormedSpace.exp (t • A) * B) i j) ^ 2)
        (Set.Ici (0 : ℝ)) volume :=
    (hplanch i j).2
  have hl2sq_eq : l2NormSq (transferMatrix A B C) =
      ∫ t in Set.Ici (0 : ℝ), ((Cᵀ * C) *
        (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ))).trace := by
    rw [l2NormSq_def]
    simp only [matrixFrobNormSq_def, evalTransfer_apply]
    have hsum1 : ∫ ω : ℝ, ∑ i : p, ∑ j : m,
        ‖evalEntry (transferMatrix A B C i j) (Complex.I * ω)‖ ^ 2 =
        ∑ i : p, ∫ ω : ℝ, ∑ j : m, ‖evalEntry (transferMatrix A B C i j) (Complex.I * ω)‖ ^ 2 :=
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finset_sum_on Finset.univ volume
          (fun j ω ↦ ‖evalEntry (transferMatrix A B C i j) (Complex.I * ω)‖ ^ 2)
          fun j _ ↦ hint_freq i j
    have hsum2 : ∑ i : p, ∫ ω : ℝ, ∑ j : m,
        ‖evalEntry (transferMatrix A B C i j) (Complex.I * ω)‖ ^ 2 =
        ∑ i : p, ∑ j : m, ∫ ω : ℝ, ‖evalEntry (transferMatrix A B C i j) (Complex.I * ω)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum Finset.univ fun j _ ↦ hint_freq i j
    rw [hsum1, hsum2, Finset.mul_sum]
    simp_rw [Finset.mul_sum, fun i j ↦ (hplanch i j).1]
    have htsum2 : ∑ i : p, ∑ j : m,
        ∫ t in Set.Ici (0 : ℝ), ((C * NormedSpace.exp (t • A) * B) i j) ^ 2 =
        ∑ i : p, ∫ t in Set.Ici (0 : ℝ), ∑ j : m, ((C * NormedSpace.exp (t • A) * B) i j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hint_time i j).symm
    have htsum1 : ∑ i : p, ∫ t in Set.Ici (0 : ℝ), ∑ j : m,
        ((C * NormedSpace.exp (t • A) * B) i j) ^ 2 =
        ∫ t in Set.Ici (0 : ℝ), ∑ i : p, ∑ j : m, ((C * NormedSpace.exp (t • A) * B) i j) ^ 2 :=
      (integral_finsetSum Finset.univ fun i _ ↦
        integrable_finset_sum_on Finset.univ (volume.restrict (Set.Ici 0))
          (fun j t ↦ ((C * NormedSpace.exp (t • A) * B) i j) ^ 2)
          fun j _ ↦ hint_time i j).symm
    rw [htsum2, htsum1]
    simp_rw [sum_sq_mul_exp_eq_trace C _ B, ← Matrix.exp_transpose, Matrix.transpose_smul]
  open scoped Matrix.Norms.L2Operator in
  let trQ : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ ((Cᵀ * C) * M).trace
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]
      cont := by
        have heq : (fun M : Matrix n n ℝ ↦ ((Cᵀ * C) * M).trace) =
            fun M ↦ ∑ a, ∑ b, (Cᵀ * C) a b * M b a := by
          ext M; simp [Matrix.trace, Matrix.mul_apply]
        have hcoord (a b : n) : Continuous (fun M : Matrix n n ℝ ↦ M b a) := by
          refine Metric.continuous_iff.mpr fun M ε hε ↦ ⟨ε, hε, fun N hN ↦ ?_⟩
          rw [dist_eq_norm] at hN
          have hle : dist (N b a) (M b a) ≤ ‖N - M‖ := by
            simpa only [Real.dist_eq, Real.norm_eq_abs, Matrix.sub_apply] using
              Matrix.norm_apply_le_l2_opNorm (N - M) b a
          exact hle.trans_lt hN
        rw [heq]
        exact continuous_finsetSum Finset.univ fun a _ ↦
          continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul (hcoord a b) }
  have htr_gram : ((Cᵀ * C) * Matrix.infiniteControllabilityGramian A B).trace =
      ∫ t in Set.Ici (0 : ℝ), ((Cᵀ * C) *
        (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ))).trace := by
    rw [Matrix.infiniteControllabilityGramian_def]
    exact (trQ.integral_comp_comm
      (hA.integrableOn_exp_smul_mul_exp_smul_transpose (B * Bᵀ))).symm
  rw [l2Norm_sq, hl2sq_eq, htr_gram]

end MIMOPlancherel

/-! ### 2. Block `H₂` Decomposition, `lqgCost`, and Lemma 2 (`lemma:LQG-cost`) -/

section LemmaLQGCost

/-- Block `2 × 2` matrices whose blocks lie in `RL_2` lie in `RL_2`. -/
theorem memRL2_fromBlocks {p₁ p₂ m₁ m₂ : Type*}
    {F₁₁ : Matrix p₁ m₁ (RatFunc ℝ)} {F₁₂ : Matrix p₁ m₂ (RatFunc ℝ)}
    {F₂₁ : Matrix p₂ m₁ (RatFunc ℝ)} {F₂₂ : Matrix p₂ m₂ (RatFunc ℝ)}
    (h₁₁ : MemRL2 F₁₁) (h₁₂ : MemRL2 F₁₂) (h₂₁ : MemRL2 F₂₁) (h₂₂ : MemRL2 F₂₂) :
    MemRL2 (Matrix.fromBlocks F₁₁ F₁₂ F₂₁ F₂₂) := by
  refine ⟨fun i j ↦ ?_, fun i j ω ↦ ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · simpa only [Matrix.fromBlocks_apply₁₁] using h₁₁.1 i j
    · simpa only [Matrix.fromBlocks_apply₁₂] using h₁₂.1 i j
    · simpa only [Matrix.fromBlocks_apply₂₁] using h₂₁.1 i j
    · simpa only [Matrix.fromBlocks_apply₂₂] using h₂₂.1 i j
  · rcases i with i | i <;> rcases j with j | j
    · simpa only [Matrix.fromBlocks_apply₁₁] using h₁₁.2 i j ω
    · simpa only [Matrix.fromBlocks_apply₁₂] using h₁₂.2 i j ω
    · simpa only [Matrix.fromBlocks_apply₂₁] using h₂₁.2 i j ω
    · simpa only [Matrix.fromBlocks_apply₂₂] using h₂₂.2 i j ω

/-- Squared `H₂` / `L₂` norm of a `2 × 2` block transfer matrix equals the sum of squared `H₂`
norms of its four blocks (`arxiv.tex` Lemma 2 and §3.2). -/
theorem h2Norm_fromBlocks_sq {p₁ p₂ m₁ m₂ : Type*}
    [Fintype p₁] [Fintype p₂] [Fintype m₁] [Fintype m₂]
    {F₁₁ : Matrix p₁ m₁ (RatFunc ℝ)} {F₁₂ : Matrix p₁ m₂ (RatFunc ℝ)}
    {F₂₁ : Matrix p₂ m₁ (RatFunc ℝ)} {F₂₂ : Matrix p₂ m₂ (RatFunc ℝ)}
    (h₁₁ : MemRL2 F₁₁) (h₁₂ : MemRL2 F₁₂) (h₂₁ : MemRL2 F₂₁) (h₂₂ : MemRL2 F₂₂) :
    h2Norm (Matrix.fromBlocks F₁₁ F₁₂ F₂₁ F₂₂) ^ 2 =
      h2Norm F₁₁ ^ 2 + h2Norm F₁₂ ^ 2 + h2Norm F₂₁ ^ 2 + h2Norm F₂₂ ^ 2 := by
  rw [l2Norm_sq, l2Norm_sq, l2Norm_sq, l2Norm_sq, l2Norm_sq,
    l2NormSq_def, l2NormSq_def, l2NormSq_def, l2NormSq_def, l2NormSq_def]
  have hfrob (ω : ℝ) :
      matrixFrobNormSq (evalTransfer (Matrix.fromBlocks F₁₁ F₁₂ F₂₁ F₂₂) (Complex.I * ω)) =
        matrixFrobNormSq (evalTransfer F₁₁ (Complex.I * ω)) +
          matrixFrobNormSq (evalTransfer F₁₂ (Complex.I * ω)) +
          matrixFrobNormSq (evalTransfer F₂₁ (Complex.I * ω)) +
          matrixFrobNormSq (evalTransfer F₂₂ (Complex.I * ω)) := by
    simp only [matrixFrobNormSq_def, evalTransfer_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib]
    ring
  simp_rw [hfrob]
  have i₁₁ := integrable_matrixFrobNormSq_evalTransfer_of_memRL2 h₁₁
  have i₁₂ := integrable_matrixFrobNormSq_evalTransfer_of_memRL2 h₁₂
  have i₂₁ := integrable_matrixFrobNormSq_evalTransfer_of_memRL2 h₂₁
  have i₂₂ := integrable_matrixFrobNormSq_evalTransfer_of_memRL2 h₂₂
  have i₁₂' : Integrable (fun ω : ℝ ↦ matrixFrobNormSq (evalTransfer F₁₁ (Complex.I * ω)) +
      matrixFrobNormSq (evalTransfer F₁₂ (Complex.I * ω))) volume := i₁₁.add i₁₂
  have i₁₂₃' : Integrable (fun ω : ℝ ↦ matrixFrobNormSq (evalTransfer F₁₁ (Complex.I * ω)) +
      matrixFrobNormSq (evalTransfer F₁₂ (Complex.I * ω)) +
      matrixFrobNormSq (evalTransfer F₂₁ (Complex.I * ω))) volume := i₁₂'.add i₂₁
  have hint :
      ∫ ω : ℝ, (matrixFrobNormSq (evalTransfer F₁₁ (Complex.I * ω)) +
          matrixFrobNormSq (evalTransfer F₁₂ (Complex.I * ω)) +
          matrixFrobNormSq (evalTransfer F₂₁ (Complex.I * ω)) +
          matrixFrobNormSq (evalTransfer F₂₂ (Complex.I * ω))) =
        (∫ ω : ℝ, matrixFrobNormSq (evalTransfer F₁₁ (Complex.I * ω))) +
          (∫ ω : ℝ, matrixFrobNormSq (evalTransfer F₁₂ (Complex.I * ω))) +
          (∫ ω : ℝ, matrixFrobNormSq (evalTransfer F₂₁ (Complex.I * ω))) +
          (∫ ω : ℝ, matrixFrobNormSq (evalTransfer F₂₂ (Complex.I * ω))) := by
    rw [integral_add i₁₂₃' i₂₂, integral_add i₁₂' i₂₁, integral_add i₁₁ i₁₂]
  rw [hint]
  ring

/-- Normalized LQG control cost `J(K) = ‖T(G, K)‖_{H_2} ^ 2` (`arxiv.tex` (5) and Lemma 2). -/
def lqgCost {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m]
    (G : Matrix p m (RatFunc ℝ)) (K : Matrix m p (RatFunc ℝ)) : ℝ :=
  h2Norm (closedLoopTransfer G K) ^ 2

theorem lqgCost_def {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m]
    (G : Matrix p m (RatFunc ℝ)) (K : Matrix m p (RatFunc ℝ)) :
    lqgCost G K = h2Norm (closedLoopTransfer G K) ^ 2 :=
  rfl

theorem lqgCost_nonneg {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m]
    (G : Matrix p m (RatFunc ℝ)) (K : Matrix m p (RatFunc ℝ)) :
    0 ≤ lqgCost G K :=
  sq_nonneg _

/-- Block-sum expansion of the normalized LQG cost `J(K)` for any strictly proper plant `G` and
strictly proper controller `K` with `closedLoopTransfer G K ∈ RH_∞`. -/
theorem lqgCost_eq_sum_blocks {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m]
    {G : Matrix p m (RatFunc ℝ)} {K : Matrix m p (RatFunc ℝ)}
    (hG : IsStrictlyProper G) (hK : IsStrictlyProper K)
    (hT : MemRHInf (closedLoopTransfer G K)) :
    lqgCost G K =
      h2Norm ((1 - G * K)⁻¹ * G) ^ 2 + h2Norm ((1 - G * K)⁻¹ * G * K) ^ 2 +
        h2Norm (K * (1 - G * K)⁻¹ * G) ^ 2 + h2Norm (K * (1 - G * K)⁻¹) ^ 2 := by
  obtain ⟨h11, h12, _, h21, h22⟩ := closedLoop_blocks_memRH_of_memRHInf hG hK hT
  rw [lqgCost_def, closedLoopTransfer_def]
  exact h2Norm_fromBlocks_sq h11.memRL2 h12.memRL2 h21.memRL2 h22.memRL2

/-- **`arxiv.tex` Lemma 2** (`lemma:LQG-cost`): under Assumption 2 (additive cross-orthogonal
white noise `(w, v)` driving the closed-loop Itô SDE) and internal stability
(`IsInternallyStabilizing`), the time-averaged expected LQG cost converges to `lqgCost G K =
‖closedLoopTransfer G K‖_{H_2} ^ 2` and splits as the sum of the squared `H₂` norms of its four
blocks. -/
theorem lemma_LQG_cost
    {Ω n q m p : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype m] [Fintype p] [DecidableEq p]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : (m ⊕ p) → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : m ⊕ p, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    {X₀ : Ω → EuclideanSpace ℝ (n ⊕ q)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (n ⊕ q)}
    (hX : IsLinearItoSDESolution ℱ W P hW
      (fun _ ↦ closedLoopA A B C A_K B_K C_K) 0 0
      (additiveNoiseDiff (closedLoopB B B_K)) X₀ X) :
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T,
      ((C *ᵥ lqgPlantState X t.toNNReal ω) ⬝ᵥ (C *ᵥ lqgPlantState X t.toNNReal ω) +
        (C_K *ᵥ lqgCtrlState X t.toNNReal ω) ⬝ᵥ (C_K *ᵥ lqgCtrlState X t.toNNReal ω))) ∂P)
      atTop (𝓝 (lqgCost G K)) ∧
      lqgCost G K =
        h2Norm ((1 - G * K)⁻¹ * G) ^ 2 + h2Norm ((1 - G * K)⁻¹ * G * K) ^ 2 +
          h2Norm (K * (1 - G * K)⁻¹ * G) ^ 2 + h2Norm (K * (1 - G * K)⁻¹) ^ 2 := by
  intro G K
  have hces := (tendsto_timeAverage_lqgCost_eq_trace_gramian hW_cont hW_orth hstab hX).2
  have hpl := h2Norm_transferMatrix_sq_eq_trace_gramian hstab
    (closedLoopB B B_K) (closedLoopC C C_K)
  rw [transferMatrix_closedLoop_eq] at hpl
  change h2Norm (closedLoopTransfer G K) ^ 2 = _ at hpl
  rw [← hpl, ← lqgCost_def] at hces
  refine ⟨hces, lqgCost_eq_sum_blocks (isStrictlyProper_transferMatrix A B C)
    (isStrictlyProper_transferMatrix A_K B_K C_K)
    (lemma_stability_frequency_forward hstab).2⟩

/-- Canonical specialization of `lemma_LQG_cost` to `closedLoopWhiteNoiseSDE` on
`MultiWienerSpace (m ⊕ p)`. -/
theorem lemma_LQG_cost_canonical
    {n q m p : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    {X₀ : MultiWienerSpace (m ⊕ p) → EuclideanSpace ℝ (n ⊕ q)}
    (hX₀_meas : StronglyMeasurable[multiWienerFiltration (m ⊕ p) 0] X₀)
    (hX₀_lp : MemLp X₀ 2 (multiWienerMeasure (m ⊕ p))) :
    let X := closedLoopWhiteNoiseSDE A B C A_K B_K C_K X₀
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T,
      ((C *ᵥ lqgPlantState X t.toNNReal ω) ⬝ᵥ (C *ᵥ lqgPlantState X t.toNNReal ω) +
        (C_K *ᵥ lqgCtrlState X t.toNNReal ω) ⬝ᵥ (C_K *ᵥ lqgCtrlState X t.toNNReal ω)))
      ∂multiWienerMeasure (m ⊕ p))
      atTop (𝓝 (lqgCost (transferMatrix A B C) (transferMatrix A_K B_K C_K))) :=
  (lemma_LQG_cost (fun k ↦ .of_forall (continuous_multiWienerCoord k))
    isCrossOrthogonalBrownian_multiWienerCoord hstab
    (closedLoopWhiteNoiseSDE_isSolution A B C A_K B_K C_K hX₀_meas hX₀_lp)).1

end LemmaLQGCost

end Papers.arxiv_2211_16291
