module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.CovarianceKernel
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Collapsed-Kernel Measurability, Deterministic Itô Moments, and $L^4$ Fluctuation Decay

Constructs a jointly measurable modification of the collapsed-kernel stochastic integral
$\int_0^s \psi_{\mathrm{collapse},n}(u, s)\,dW_u$ with uniform-in-$(n, s)$ $L^{2k}(P)$ bounds,
proves Gaussian laws, exact even moments, and bilinear/biquadratic covariance identities for
deterministic-integrand Itô integrals, and proves uniform $[a, b] \subseteq [0, T]$ $L^4(P)$
fluctuation decay for both the quadratic centered term and the linear collapsed term.

## Main declarations

* `Papers.«arxiv-2203.02460».memLp_collapseIto_two_mul_le_unif`: uniform-in-$(n, s)$ $L^{2k}(P)$
  bound $M n^{-(\alpha + 1/2)}$ for any process agreeing $P$-a.e. with the collapsed Itô integral.
* `Papers.«arxiv-2203.02460».exists_measurable_mod_psiCollapseIto`: constructs a jointly
  measurable modification `I_mod` on $\mathbb{R}_{\ge 0} \times \Omega$ via a grid step
  decomposition minus the continuous Volterra integral.
* `Papers.«arxiv-2203.02460».hasGaussianLaw_itoIntegral_det`,
  `Papers.«arxiv-2203.02460».integral_pow_two_mul_itoIntegral_det`,
  `Papers.«arxiv-2203.02460».integral_mul_itoIntegral_det`,
  `Papers.«arxiv-2203.02460».integral_mul_sq_sub_var_itoIntegral_det`: Gaussian law, even
  moments, covariance, and variance-centered squared covariance for deterministic Itô integrals.
* `Papers.«arxiv-2203.02460».tendsto_sup_integral_pow_four_collapseSq_sub_var`,
  `Papers.«arxiv-2203.02460».tendsto_sup_integral_pow_four_collapseLinear`: uniform-in-$[a, b]$
  $L^4(P)$ decay to $0$ as $n \to \infty$.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v2`), Section 4.3 (`L650–850`):
  collapsed-kernel fluctuation estimates in Proposition 4.2 / `\eqref{est1}`–`\eqref{est3}`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Jointly measurable modification and uniform $L^{2k}$ bounds -/

private lemma eLpNorm_const_one_le_cf {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) :
    (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (2 * k : ℕ) P).toReal ≤ 1 := by
  rw [eLpNorm_const (1 : ℝ) (Nat.cast_ne_zero.mpr (by omega)) (IsProbabilityMeasure.ne_zero P)]
  simp [measure_univ]

private lemma isStronglyPredictable_const_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) :
    IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
  stronglyMeasurable_const

private lemma brownianIntegrable_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℝ≥0} {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ u : ℝ, (t : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (t : ℝ)) :
    BrownianIntegrable ℱ P (fun u _ ↦ f (u : ℝ)) := by
  simpa only [mul_one] using brownianIntegrable_kernel_mul_const hf hf_zero
    (isStronglyPredictable_const_one ℱ) le_rfl (fun _ _ ↦ memLp_const 1)
    (fun _ _ ↦ eLpNorm_const_one_le_cf le_rfl) hf_int

private lemma memLp_itoIntegral_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ u : ℝ, (t : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (t : ℝ)) (k : ℕ) :
    MemLp (hW.itoIntegral (fun u _ ↦ f (u : ℝ)) t) (2 * k : ℕ) P := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [mul_zero, Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]
    have hbi := brownianIntegrable_det (ℱ := ℱ) (P := P) hf hf_zero hf_int
    exact (((hW.isStronglyPredictable_itoIntegral hc hbi).stronglyAdapted t).mono
      (ℱ.le t)).measurable.aestronglyMeasurable
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    simpa only [mul_one] using memLp_kernel_itoIntegral_two_mul_of_le hW hc hk hf hf_zero
      (isStronglyPredictable_const_one ℱ) (fun _ _ ↦ memLp_const 1) measurable_const
      (fun _ _ ↦ eLpNorm_const_one_le_cf hk) (by simpa only [mul_one] using hf_int)

private lemma exists_nat_ge_one_mul_gt_cf {γ : ℝ} (hγ : 0 < γ) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 < 2 * (k : ℝ) * γ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * γ))
  refine ⟨max m 1, le_max_right _ _, ?_⟩
  have hm_lt : 1 / (2 * γ) < ((max m 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
  linarith [(div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp hm_lt]

private lemma psiCollapseTrunc_eq_grid_sub_volterra {n : ℕ} (hn : 0 < n) (α : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    let j : ℕ := Nat.floor ((n : ℝ) * s)
    psiCollapseTrunc n α s u =
      (if u < (j : ℝ) / n then ((j : ℝ) / n - etaGrid n u) ^ α else 0) -
        volterraKernel α s u := by
  intro j
  have heta : etaGrid n s = (j : ℝ) / n := etaGrid_of_pos hn s
  have hj_le : (j : ℝ) / n ≤ s := heta ▸ etaGrid_le hn hs
  by_cases hus : u < s
  · rw [psiCollapseTrunc_def, ite_eq_left hus, psiCollapse_def, volterraKernel_def,
      ite_eq_left hus, heta]
    by_cases huj : u < (j : ℝ) / n
    · rw [ite_eq_left huj, ite_eq_left huj]
    · rw [ite_eq_right huj, ite_eq_right huj, zero_sub]
  · have huj : ¬u < (j : ℝ) / n := fun h ↦ hus (h.trans_le hj_le)
    rw [psiCollapseTrunc_def, ite_eq_right hus, volterraKernel_def, ite_eq_right hus,
      ite_eq_right huj, sub_zero]

private lemma intervalIntegrable_gridStep_sq {n : ℕ} (hn : 0 < n) (α : ℝ) (j : ℕ) :
    IntervalIntegrable
      (fun u ↦ (if u < (j : ℝ) / n then ((j : ℝ) / n - etaGrid n u) ^ α else 0) ^ 2)
      volume 0 ((j : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj_nn : 0 ≤ (j : ℝ) / n := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hj_nn]
  let B : ℝ := max ((n : ℝ) ^ (-α)) (((j : ℝ) / n) ^ α)
  have hmeas : Measurable (fun u ↦
      (if u < (j : ℝ) / n then ((j : ℝ) / n - etaGrid n u) ^ α else 0) ^ 2) :=
    (((measurable_const.sub (measurable_etaGrid n)).pow_const α).ite measurableSet_Iio
      measurable_const).pow_const 2
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hj_nn).mp
    (intervalIntegrable_const (c := B ^ 2))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have heta_sub := etaGrid_le_sub_of_lt hn hu.1.le ((etaGrid_natCast_div hn j).symm ▸ hu.2)
  rw [etaGrid_natCast_div hn j] at heta_sub
  have hinv_le : (n : ℝ)⁻¹ ≤ (j : ℝ) / n - etaGrid n u := by linarith
  have hgap_nn : 0 ≤ (j : ℝ) / n - etaGrid n u := le_trans (inv_nonneg.mpr hn_pos.le) hinv_le
  have hpow_le : ((j : ℝ) / n - etaGrid n u) ^ α ≤ B := by
    rcases le_or_gt 0 α with hα0 | hα0
    · exact (Real.rpow_le_rpow hgap_nn (sub_le_self _ (etaGrid_nonneg n u)) hα0).trans
        (le_max_right _ _)
    · have hle := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hn_pos) hinv_le hα0.le
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul hn_pos.le, neg_one_mul] at hle
      exact hle.trans (le_max_left _ _)
  rw [ite_eq_left hu.2, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hgap_nn _) hpow_le 2

/-- Uniform-in-$(n, s)$ $L^{2k}(P)$ bound `M * n^{-(α + 1/2)}` for any process `I_mod` agreeing
$P$-a.e. with the collapsed Itô integral on `[0, T]`. -/
theorem memLp_collapseIto_two_mul_le_unif {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ {T : ℝ≥0} {I_mod : ℝ≥0 → Ω → ℝ},
      (∀ s ≤ T, I_mod s =ᵐ[P] fun ω ↦
        hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω) →
      ∀ s ≤ T, MemLp (I_mod s) (2 * k : ℕ) P ∧
        (eLpNorm (I_mod s) (2 * k : ℕ) P).toReal ≤ M * (n : ℝ) ^ (-(α + 1 / 2)) := by
  obtain ⟨C_sq, hC_sq, h_sq⟩ := integral_psiCollapse_sq_le hα_lo hα_hi
  refine ⟨Real.sqrt (k * (2 * k - 1)) * Real.sqrt C_sq + 1, by positivity,
    fun {n} hn {T} {I_mod} hI_ae s hs ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf_zero : ∀ u : ℝ, (s : ℝ) ≤ u → psiCollapseTrunc n α (s : ℝ) u = 0 :=
    fun u hu ↦ by simp [not_lt.mpr hu]
  have hf_int := intervalIntegrable_psiCollapseTrunc_sq hn hα_lo s.coe_nonneg
  have h_mem_raw := memLp_itoIntegral_det hW hc s (measurable_psiCollapseTrunc n α (s : ℝ))
    hf_zero hf_int k
  have h_le_raw :
      (eLpNorm (hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s)
        (2 * k : ℕ) P).toReal ≤ Real.sqrt (k * (2 * k - 1)) * 1 *
          Real.sqrt (∫ u in (0 : ℝ)..(s : ℝ), psiCollapseTrunc n α (s : ℝ) u ^ 2) := by
    simpa only [mul_one] using eLpNorm_kernel_itoIntegral_two_mul_le_const hW hc hk
      (measurable_psiCollapseTrunc n α (s : ℝ)) hf_zero (isStronglyPredictable_const_one ℱ)
      (fun _ _ ↦ memLp_const 1) zero_le_one (fun _ _ ↦ eLpNorm_const_one_le_cf hk) hf_int
  have hint_le : ∫ u in (0 : ℝ)..(s : ℝ), psiCollapseTrunc n α (s : ℝ) u ^ 2 ≤
      C_sq * (n : ℝ) ^ (-(2 * α + 1)) := by
    rw [intervalIntegral_congr_Ioo_of_le s.coe_nonneg
      (g := fun u ↦ psiCollapse n α u (s : ℝ) ^ 2) fun _ hu ↦ by simp [hu.2]]
    exact le_mul_rpow_neg_of_rpow_mul_le hn (h_sq n hn (s : ℝ) s.coe_nonneg)
  have hsqrt_le : Real.sqrt (∫ u in (0 : ℝ)..(s : ℝ), psiCollapseTrunc n α (s : ℝ) u ^ 2) ≤
      Real.sqrt C_sq * (n : ℝ) ^ (-(α + 1 / 2)) := by
    refine (Real.sqrt_le_sqrt hint_le).trans_eq ?_
    rw [Real.sqrt_mul hC_sq.le, Real.sqrt_eq_rpow ((n : ℝ) ^ (-(2 * α + 1))),
      ← Real.rpow_mul hn_pos.le]
    congr 2; ring
  have hbd_raw := h_le_raw.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
  refine ⟨h_mem_raw.ae_eq (hI_ae s hs).symm, ?_⟩
  rw [eLpNorm_congr_ae (hI_ae s hs)]
  refine hbd_raw.trans ?_
  rw [mul_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg hn_pos.le _)

/-- Constructs a jointly measurable modification on $\mathbb{R}_{\ge 0} \times \Omega$ of the
collapsed-kernel stochastic integral $\int_0^s \psi_{\mathrm{collapse},n}(u, s)\,dW_u$ along with
uniform-in-$s$ $L^{2k}(P)$ bounds on `[0, T]`. -/
theorem exists_measurable_mod_psiCollapseIto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) :
    ∃ I_mod : ℝ≥0 → Ω → ℝ,
      Measurable (fun q : ℝ × Ω ↦ I_mod (Real.toNNReal q.1) q.2) ∧
      (∀ s ≤ T, I_mod s =ᵐ[P] fun ω ↦
        hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∃ M > 0, ∀ s ≤ T,
        MemLp (I_mod s) (2 * k : ℕ) P ∧
          (eLpNorm (I_mod s) (2 * k : ℕ) P).toReal ≤ M * (n : ℝ) ^ (-(α + 1 / 2))) := by
  let f_grid : ℕ → ℝ → ℝ := fun j u ↦
    if u < (j : ℝ) / n then ((j : ℝ) / n - etaGrid n u) ^ α else 0
  have hf_grid_meas : ∀ j : ℕ, Measurable (f_grid j) := fun j ↦
    ((measurable_const.sub (measurable_etaGrid n)).pow_const α).ite measurableSet_Iio
      measurable_const
  have hbi_grid : ∀ j : ℕ, BrownianIntegrable ℱ P (fun u _ ↦ f_grid j (u : ℝ)) := fun j ↦
    brownianIntegrable_det (t := ⟨(j : ℝ) / n, by positivity⟩) (hf_grid_meas j)
      (fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd hu h.not_ge)
      (intervalIntegrable_gridStep_sq hn α j)
  let G : ℕ → ℝ≥0 → Ω → ℝ := fun j s ω ↦ hW.itoIntegral (fun u _ ↦ f_grid j (u : ℝ)) s ω
  have hG_meas : ∀ j : ℕ, Measurable (fun q : ℝ × Ω ↦ G j (Real.toNNReal q.1) q.2) := fun j ↦
    (((hW.isStronglyPredictable_itoIntegral hc (hbi_grid j)).mono
      ℱ.predictable_le_prod).measurable).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let φ : ℝ × Ω → ℕ := fun q ↦ Nat.floor ((n : ℝ) * (Real.toNNReal q.1 : ℝ))
  have hφ_meas : Measurable φ := (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp
      (measurable_real_toNNReal.comp measurable_fst)))
  have hG_comp_meas : Measurable (fun q : ℝ × Ω ↦ G (φ q) (Real.toNNReal q.1) q.2) := by
    intro A hA
    have hpre : (fun q : ℝ × Ω ↦ G (φ q) (Real.toNNReal q.1) q.2) ⁻¹' A =
        ⋃ j : ℕ, (φ ⁻¹' {j}) ∩ ((fun q : ℝ × Ω ↦ G j (Real.toNNReal q.1) q.2) ⁻¹' A) := by
      ext q; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun j ↦
      (hφ_meas (measurableSet_singleton j)).inter (hG_meas j hA)
  have hbi_vol : ∀ s : ℝ≥0,
      BrownianIntegrable ℱ P (fun u _ ↦ volterraKernel α (s : ℝ) (u : ℝ)) := fun s ↦
    brownianIntegrable_det (t := s) (measurable_volterraKernel α (s : ℝ))
      (fun u hu ↦ by simp [volterraKernel_def, not_lt.mpr hu])
      (intervalIntegrable_volterraKernel_sq hα_lo s.coe_nonneg)
  let V_raw : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ hW.itoIntegral (fun u _ ↦ volterraKernel α (s : ℝ) (u : ℝ)) s ω
  have hV_adapt : StronglyAdapted ℱ V_raw :=
    fun s ↦ (hW.isStronglyPredictable_itoIntegral hc (hbi_vol s)).stronglyAdapted s
  obtain ⟨k₀, hk₀, hq⟩ := exists_nat_ge_one_mul_gt_cf (by linarith : 0 < α + 1 / 2)
  have hV_lp : ∀ s ≤ T, MemLp (V_raw s) (2 * k₀ : ℕ) P := fun s _ ↦
    memLp_itoIntegral_det hW hc s (measurable_volterraKernel α (s : ℝ))
      (fun u hu ↦ by simp [volterraKernel_def, not_lt.mpr hu])
      (intervalIntegrable_volterraKernel_sq hα_lo s.coe_nonneg) k₀
  obtain ⟨C_V, _, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  let C_inc : ℝ≥0 := ⟨Real.sqrt (k₀ * (2 * k₀ - 1)) * Real.sqrt C_V, by positivity⟩
  have hV_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ V_raw t ω - V_raw s ω) (2 * k₀ : ℕ) P).toReal ≤
        (C_inc : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := fun s t hst _ ↦ by
    have h := hker_V hk₀ hst (isStronglyPredictable_const_one ℱ)
      (fun _ _ ↦ memLp_const 1) zero_le_one (fun _ _ ↦ eLpNorm_const_one_le_cf hk₀)
    simp only [mul_one] at h
    exact h
  obtain ⟨V_mod, hV_pred, _, hV_ae⟩ :=
    exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le hV_adapt hk₀ hq hV_lp hV_inc
  have hV_meas : Measurable (fun q : ℝ × Ω ↦ V_mod (Real.toNNReal q.1) q.2) :=
    ((hV_pred.mono ℱ.predictable_le_prod).measurable).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let I_mod : ℝ≥0 → Ω → ℝ := fun s ω ↦ G (Nat.floor ((n : ℝ) * (s : ℝ))) s ω - V_mod s ω
  have hI_ae : ∀ s ≤ T, I_mod s =ᵐ[P] fun ω ↦
      hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω := fun s hs ↦ by
    let j : ℕ := Nat.floor ((n : ℝ) * (s : ℝ))
    have hsub := (hW.itoIntegral_sub_indist hc (hbi_grid j) (hbi_vol s)).ae_eq_eval s
    have hfun : (fun (u : ℝ≥0) (_ : Ω) ↦ f_grid j (u : ℝ)) -
        (fun (u : ℝ≥0) (_ : Ω) ↦ volterraKernel α (s : ℝ) (u : ℝ)) =
        fun (u : ℝ≥0) (_ : Ω) ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ) := by
      ext u _; exact (psiCollapseTrunc_eq_grid_sub_volterra hn α s.coe_nonneg (u : ℝ)).symm
    rw [hfun] at hsub
    filter_upwards [hV_ae s hs, hsub] with ω hVω hsω
    dsimp only [I_mod, G, V_raw, Pi.sub_apply] at hVω hsω ⊢
    rw [hVω, ← hsω]
  exact ⟨I_mod, hG_comp_meas.sub hV_meas, hI_ae, fun {k} hk ↦
    let ⟨M, hM, hbd⟩ := memLp_collapseIto_two_mul_le_unif hW hc hα_lo hα_hi hk
    ⟨M, hM, hbd hn hI_ae⟩⟩

/-! ### 2. Deterministic Itô integrals: Gaussian law, moments, and polarization -/

/-- Law of a deterministic-integrand Itô integral $\int_0^t f(u)\,dW_u$ is
$\mathcal{N}(0, \int_0^t f(u)^2\,du)$. -/
theorem hasGaussianLaw_itoIntegral_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ u : ℝ, (t : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (t : ℝ)) :
    P.map (hW.itoIntegral (fun u _ ↦ f (u : ℝ)) t) =
      gaussianReal 0 ⟨∫ u in (0 : ℝ)..(t : ℝ), f u ^ 2,
        intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _⟩ := by
  let H_det : ℝ≥0 → Ω → ℝ := fun u _ ↦ f (u : ℝ)
  let v : ℝ := ∫ u in (0 : ℝ)..(t : ℝ), f u ^ 2
  have hv_nn : 0 ≤ v := intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _
  let w : ℝ≥0 := ⟨v, hv_nn⟩
  change P.map (hW.itoIntegral H_det t) = gaussianReal 0 w
  have hbi : BrownianIntegrable ℱ P H_det := brownianIntegrable_det hf hf_zero hf_int
  have hX_meas : Measurable (hW.itoIntegral H_det t) :=
    (((hW.isStronglyPredictable_itoIntegral hc hbi).stronglyAdapted t).mono (ℱ.le t)).measurable
  refine Measure.ext_of_charFun (funext fun ξ : ℝ ↦ ?_)
  have hint_m : Measurable (fun x : ℝ ↦ Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const)
  rw [charFun_apply_real,
    integral_map (f := fun x : ℝ ↦ Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I))
      hX_meas.aemeasurable hint_m.aestronglyMeasurable,
    ProbabilityTheory.charFun_gaussianReal]
  let H : Unit → ℝ≥0 → Ω → ℝ := fun _ ↦ H_det
  let S : Ω → Matrix Unit Unit ℝ := fun _ ↦ Matrix.of fun _ _ ↦ v
  have hS_psd : ∀ ω, (S ω).PosSemidef := fun ω ↦ by
    have hvec : S ω = Matrix.vecMulVec (fun _ : Unit ↦ √v) (star fun _ : Unit ↦ √v) := by
      ext _ _; simp [S, Matrix.vecMulVec_apply, star_trivial, Real.mul_self_sqrt hv_nn]
    rw [hvec]; exact Matrix.posSemidef_vecMulVec_self_star _
  have hQ : ∀ i j : Unit, (fun ω ↦ itoCovariation (H i) (H j) t ω) =ᵐ[P] fun ω ↦ S ω i j := by
    rintro ⟨⟩ ⟨⟩
    refine .of_forall fun ω ↦ ?_
    dsimp only [S, Matrix.of_apply]
    rw [itoCovariation_apply]
    have hfn : (fun u : ℝ≥0 ↦ H PUnit.unit u ω * H PUnit.unit u ω) = fun u : ℝ≥0 ↦ f (u : ℝ) ^ 2 :=
      funext fun _ ↦ (sq _).symm
    rw [hfn]
    exact setIntegral_Ioc_nnvolume_eq_interval t (hf.pow_const 2)
  let u : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ ↦ ξ
  have hid := integral_indicator_cexp_vec_localItoIntegral_eq_multivariateGaussian
    hW hc (fun _ ↦ hbi.locallyBrownianIntegrable) t measurable_const hS_psd hQ
    MeasurableSet.univ u
  have hloc : hW.localItoIntegral (H ()) t =ᵐ[P] hW.itoIntegral H_det t :=
    (hW.localItoIntegral_eq_itoIntegral_indist hc hbi).ae_eq_eval t
  have hlhs :
      ∫ ω in Set.univ, Complex.exp ((inner ℝ (WithLp.toLp 2 fun i : Unit ↦
          hW.localItoIntegral (H i) t ω) u : ℂ) * Complex.I) ∂P =
        ∫ ω, Complex.exp ((ξ : ℂ) * (hW.itoIntegral H_det t ω : ℂ) * Complex.I) ∂P := by
    rw [setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [hloc] with ω hω
    simp only [u, PiLp.inner_apply, Fintype.sum_unique, RCLike.inner_apply,
      conj_trivial, hω, Complex.ofReal_mul]
  have hrhs :
      ∫ ω in Set.univ,
          Complex.exp (-((u.ofLp ⬝ᵥ Matrix.mulVec (fun _ _ : Unit ↦ v) u.ofLp : ℝ) : ℂ) / 2) ∂P =
        Complex.exp ((ξ : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((w : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / 2) := by
    have hdot : u.ofLp ⬝ᵥ Matrix.mulVec (fun _ _ : Unit ↦ v) u.ofLp = v * ξ ^ 2 := by
      simp [u, dotProduct, Matrix.mulVec]; ring
    simp_rw [hdot, setIntegral_univ, integral_const, probReal_univ, one_smul]
    congr 1; push_cast; rw [show ((w : ℝ) : ℂ) = (v : ℂ) from rfl]; ring
  exact hlhs.symm.trans (hid.trans hrhs)

/-- Even moments $\mathbb{E}[(\int_0^t f(u)\,dW_u)^{2m}] = (\int_0^t f(u)^2\,du)^m (2m - 1)!!$
for deterministic Itô integrals. -/
theorem integral_pow_two_mul_itoIntegral_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ u : ℝ, (t : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (t : ℝ)) (m : ℕ) :
    ∫ ω, (hW.itoIntegral (fun u _ ↦ f (u : ℝ)) t ω) ^ (2 * m) ∂P =
      (∫ u in (0 : ℝ)..(t : ℝ), f u ^ 2) ^ m * ((2 * m - 1).doubleFactorial : ℝ) := by
  let H_det : ℝ≥0 → Ω → ℝ := fun u _ ↦ f (u : ℝ)
  have hbi : BrownianIntegrable ℱ P H_det := brownianIntegrable_det hf hf_zero hf_int
  have hX_meas : Measurable (hW.itoIntegral H_det t) :=
    (((hW.isStronglyPredictable_itoIntegral hc hbi).stronglyAdapted t).mono (ℱ.le t)).measurable
  have hmap := integral_map (μ := P) hX_meas.aemeasurable
    ((continuous_pow (2 * m)).measurable.aestronglyMeasurable)
  rw [hasGaussianLaw_itoIntegral_det hW hc t hf hf_zero hf_int] at hmap
  rw [← hmap]
  have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
    0 ⟨∫ u in (0 : ℝ)..(t : ℝ), f u ^ 2,
      intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _⟩ m
  simp only [sub_zero] at hmom
  exact hmom

/-- Second moment $\mathbb{E}[(\int_0^t f(u)\,dW_u)^2] = \int_0^t f(u)^2\,du$. -/
theorem integral_sq_itoIntegral_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ u : ℝ, (t : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (t : ℝ)) :
    ∫ ω, (hW.itoIntegral (fun u _ ↦ f (u : ℝ)) t ω) ^ 2 ∂P =
      ∫ u in (0 : ℝ)..(t : ℝ), f u ^ 2 := by
  simpa [Nat.doubleFactorial] using integral_pow_two_mul_itoIntegral_det hW hc t hf hf_zero hf_int 1

/-- Fourth moment $\mathbb{E}[(\int_0^t f(u)\,dW_u)^4] = 3 (\int_0^t f(u)^2\,du)^2$. -/
theorem integral_pow_four_itoIntegral_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ u : ℝ, (t : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (t : ℝ)) :
    ∫ ω, (hW.itoIntegral (fun u _ ↦ f (u : ℝ)) t ω) ^ 4 ∂P =
      3 * (∫ u in (0 : ℝ)..(t : ℝ), f u ^ 2) ^ 2 := by
  have h := integral_pow_two_mul_itoIntegral_det hW hc t hf hf_zero hf_int 2
  have h3 : ((2 * 2 - 1).doubleFactorial : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
  rw [h3] at h; linarith

private lemma intervalIntegrable_sq_tail_det {t₁ t₂ : ℝ≥0} (h12 : t₁ ≤ t₂) {f : ℝ → ℝ}
    (hf_zero : ∀ u : ℝ, (t₁ : ℝ) ≤ u → f u = 0) :
    IntervalIntegrable (fun u ↦ f u ^ 2) volume (t₁ : ℝ) (t₂ : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (NNReal.coe_le_coe.mpr h12)]
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le (NNReal.coe_le_coe.mpr h12)).mp
    (intervalIntegrable_const (c := (0 : ℝ)))).congr_fun
    (fun u hu ↦ by simp [hf_zero u hu.1.le]) measurableSet_Ioo

private lemma intervalIntegral_sq_extend_det {t₁ t₂ : ℝ≥0} (h12 : t₁ ≤ t₂) {f : ℝ → ℝ}
    (hf_zero : ∀ u : ℝ, (t₁ : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (t₁ : ℝ)) :
    ∫ u in (0 : ℝ)..(t₂ : ℝ), f u ^ 2 = ∫ u in (0 : ℝ)..(t₁ : ℝ), f u ^ 2 := by
  have htail_eq : ∫ u in (t₁ : ℝ)..(t₂ : ℝ), f u ^ 2 = 0 := by
    rw [intervalIntegral_congr_Ioo_of_le (NNReal.coe_le_coe.mpr h12)
      (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ by simp [hf_zero u hu.1.le]),
      intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int
    (intervalIntegrable_sq_tail_det h12 hf_zero), htail_eq, add_zero]

private lemma itoIntegral_det_stop_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t₁ t₂ : ℝ≥0} (h12 : t₁ ≤ t₂) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_zero : ∀ u : ℝ, (t₁ : ℝ) ≤ u → f u = 0)
    (hf_int : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 (t₁ : ℝ)) :
    hW.itoIntegral (fun u _ ↦ f (u : ℝ)) t₂ =ᵐ[P] hW.itoIntegral (fun u _ ↦ f (u : ℝ)) t₁ := by
  have hbi := brownianIntegrable_det (ℱ := ℱ) (P := P) hf hf_zero hf_int
  have hcut : (fun (u : ℝ≥0) (_ : Ω) ↦ if u ≤ t₁ then f (u : ℝ) else 0) =
      fun (u : ℝ≥0) (_ : Ω) ↦ f (u : ℝ) := by
    ext u _; split_ifs with hut
    · rfl
    · exact (hf_zero (u : ℝ) (by exact_mod_cast (lt_of_not_ge hut).le)).symm
  have hind := (hW.itoIntegral_indicator_Iic_indist hc hbi t₁).ae_eq_eval t₂
  rwa [hcut, min_eq_right h12] at hind

private lemma intervalIntegral_mul_extend_det {t₁ t₂ : ℝ≥0} {f₁ f₂ : ℝ → ℝ}
    (hf₁_zero : ∀ u : ℝ, (t₁ : ℝ) ≤ u → f₁ u = 0)
    (hf₂_zero : ∀ u : ℝ, (t₂ : ℝ) ≤ u → f₂ u = 0)
    (hmul_t : IntervalIntegrable (fun u ↦ f₁ u * f₂ u) volume 0 (max t₁ t₂ : ℝ)) :
    ∫ u in (0 : ℝ)..(max t₁ t₂ : ℝ), f₁ u * f₂ u =
      ∫ u in (0 : ℝ)..(min (t₁ : ℝ) (t₂ : ℝ)), f₁ u * f₂ u := by
  have hm_le : min (t₁ : ℝ) (t₂ : ℝ) ≤ (max t₁ t₂ : ℝ) :=
    (min_le_left _ _).trans (NNReal.coe_le_coe.mpr (le_max_left t₁ t₂))
  have hmem_m : min (t₁ : ℝ) (t₂ : ℝ) ∈ Set.uIcc (0 : ℝ) (max t₁ t₂ : ℝ) :=
    Set.mem_uIcc.mpr (Or.inl ⟨le_min t₁.coe_nonneg t₂.coe_nonneg, hm_le⟩)
  have htail0 : ∫ u in (min (t₁ : ℝ) (t₂ : ℝ))..(max t₁ t₂ : ℝ), f₁ u * f₂ u = 0 := by
    rw [intervalIntegral_congr_Ioo_of_le hm_le (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_,
      intervalIntegral.integral_zero]
    rcases not_and_or.mp (le_min_iff.not.mp (not_le.mpr hu.1)) with h1 | h2
    · rw [hf₁_zero u (le_of_not_ge h1), zero_mul]
    · rw [hf₂_zero u (le_of_not_ge h2), mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hmul_t.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hmem_m))
      (hmul_t.mono_set (uIcc_subset_uIcc hmem_m Set.right_mem_uIcc)), htail0, add_zero]

private lemma itoIntegral_det_pair_setup {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t₁ t₂ : ℝ≥0) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Measurable f₁) (hf₁_zero : ∀ u : ℝ, (t₁ : ℝ) ≤ u → f₁ u = 0)
    (hf₁_int : IntervalIntegrable (fun u ↦ f₁ u ^ 2) volume 0 (t₁ : ℝ))
    (hf₂ : Measurable f₂) (hf₂_zero : ∀ u : ℝ, (t₂ : ℝ) ≤ u → f₂ u = 0)
    (hf₂_int : IntervalIntegrable (fun u ↦ f₂ u ^ 2) volume 0 (t₂ : ℝ)) :
    let t := max t₁ t₂
    (∀ u : ℝ, (t : ℝ) ≤ u → f₁ u = 0) ∧ (∀ u : ℝ, (t : ℝ) ≤ u → f₂ u = 0) ∧
    IntervalIntegrable (fun u ↦ f₁ u ^ 2) volume 0 (t : ℝ) ∧
    IntervalIntegrable (fun u ↦ f₂ u ^ 2) volume 0 (t : ℝ) ∧
    IntervalIntegrable (fun u ↦ f₁ u * f₂ u) volume 0 (t : ℝ) ∧
    IntervalIntegrable (fun u ↦ (f₁ u + f₂ u) ^ 2) volume 0 (t : ℝ) ∧
    IntervalIntegrable (fun u ↦ (f₁ u - f₂ u) ^ 2) volume 0 (t : ℝ) ∧
    ((fun ω ↦ hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ)) t₁ ω +
        hW.itoIntegral (fun u _ ↦ f₂ (u : ℝ)) t₂ ω) =ᵐ[P]
      hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ) + f₂ (u : ℝ)) t) ∧
    ((fun ω ↦ hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ)) t₁ ω -
        hW.itoIntegral (fun u _ ↦ f₂ (u : ℝ)) t₂ ω) =ᵐ[P]
      hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ) - f₂ (u : ℝ)) t) := by
  intro t
  have h1t : t₁ ≤ t := le_max_left _ _
  have h2t : t₂ ≤ t := le_max_right _ _
  have hf₁_zt : ∀ u : ℝ, (t : ℝ) ≤ u → f₁ u = 0 :=
    fun u hu ↦ hf₁_zero u ((NNReal.coe_le_coe.mpr h1t).trans hu)
  have hf₂_zt : ∀ u : ℝ, (t : ℝ) ≤ u → f₂ u = 0 :=
    fun u hu ↦ hf₂_zero u ((NNReal.coe_le_coe.mpr h2t).trans hu)
  have hf₁_it := hf₁_int.trans (intervalIntegrable_sq_tail_det h1t hf₁_zero)
  have hf₂_it := hf₂_int.trans (intervalIntegrable_sq_tail_det h2t hf₂_zero)
  have hmul_t : IntervalIntegrable (fun u ↦ f₁ u * f₂ u) volume 0 (t : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.coe_nonneg]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le t.coe_nonneg).mp
      (hf₁_it.add hf₂_it)).mono' (hf₁.mul hf₂).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|f₁ u| - |f₂ u|), sq_abs (f₁ u), sq_abs (f₂ u), abs_mul (f₁ u) (f₂ u)]
  have hadd_t : IntervalIntegrable (fun u ↦ (f₁ u + f₂ u) ^ 2) volume 0 (t : ℝ) := by
    rw [show (fun u ↦ (f₁ u + f₂ u) ^ 2) = fun u ↦ f₁ u ^ 2 + 2 * (f₁ u * f₂ u) + f₂ u ^ 2 by
      ext u; ring]
    exact (hf₁_it.add (hmul_t.const_mul 2)).add hf₂_it
  have hsub_t : IntervalIntegrable (fun u ↦ (f₁ u - f₂ u) ^ 2) volume 0 (t : ℝ) := by
    rw [show (fun u ↦ (f₁ u - f₂ u) ^ 2) = fun u ↦ f₁ u ^ 2 - 2 * (f₁ u * f₂ u) + f₂ u ^ 2 by
      ext u; ring]
    exact (hf₁_it.sub (hmul_t.const_mul 2)).add hf₂_it
  have hX₁_eq := itoIntegral_det_stop_ae_eq hW hc h1t hf₁ hf₁_zero hf₁_int
  have hX₂_eq := itoIntegral_det_stop_ae_eq hW hc h2t hf₂ hf₂_zero hf₂_int
  have hbi₁ := brownianIntegrable_det (ℱ := ℱ) (P := P) hf₁ hf₁_zt hf₁_it
  have hbi₂ := brownianIntegrable_det (ℱ := ℱ) (P := P) hf₂ hf₂_zt hf₂_it
  refine ⟨hf₁_zt, hf₂_zt, hf₁_it, hf₂_it, hmul_t, hadd_t, hsub_t, ?_, ?_⟩
  · filter_upwards [hX₁_eq, hX₂_eq, (hW.itoIntegral_add_indist hc hbi₁ hbi₂).ae_eq_eval t] with
      ω h1 h2 hs
    rw [← h1, ← h2]; exact hs.symm
  · filter_upwards [hX₁_eq, hX₂_eq, (hW.itoIntegral_sub_indist hc hbi₁ hbi₂).ae_eq_eval t] with
      ω h1 h2 hd
    rw [← h1, ← h2]; exact hd.symm

/-- Covariance $\mathbb{E}[(\int_0^{t_1} f_1\,dW)(\int_0^{t_2} f_2\,dW)] =
\int_0^{\min(t_1, t_2)} f_1(u) f_2(u)\,du$ for deterministic Itô integrals. -/
theorem integral_mul_itoIntegral_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t₁ t₂ : ℝ≥0) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Measurable f₁) (hf₁_zero : ∀ u : ℝ, (t₁ : ℝ) ≤ u → f₁ u = 0)
    (hf₁_int : IntervalIntegrable (fun u ↦ f₁ u ^ 2) volume 0 (t₁ : ℝ))
    (hf₂ : Measurable f₂) (hf₂_zero : ∀ u : ℝ, (t₂ : ℝ) ≤ u → f₂ u = 0)
    (hf₂_int : IntervalIntegrable (fun u ↦ f₂ u ^ 2) volume 0 (t₂ : ℝ)) :
    ∫ ω, hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ)) t₁ ω *
        hW.itoIntegral (fun u _ ↦ f₂ (u : ℝ)) t₂ ω ∂P =
      ∫ u in (0 : ℝ)..(min (t₁ : ℝ) (t₂ : ℝ)), f₁ u * f₂ u := by
  let t : ℝ≥0 := max t₁ t₂
  obtain ⟨hf₁_zt, hf₂_zt, hf₁_it, hf₂_it, hmul_t, hadd_t, _, hsum_eq, _⟩ :=
    itoIntegral_det_pair_setup hW hc t₁ t₂ hf₁ hf₁_zero hf₁_int hf₂ hf₂_zero hf₂_int
  have hX₁_lp := memLp_itoIntegral_det hW hc t₁ hf₁ hf₁_zero hf₁_int 1
  have hX₂_lp := memLp_itoIntegral_det hW hc t₂ hf₂ hf₂_zero hf₂_int 1
  let X₁ := hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ)) t₁
  let X₂ := hW.itoIntegral (fun u _ ↦ f₂ (u : ℝ)) t₂
  have hX₁_sq : Integrable (fun ω ↦ X₁ ω ^ 2) P := hX₁_lp.integrable_sq
  have hX₂_sq : Integrable (fun ω ↦ X₂ ω ^ 2) P := hX₂_lp.integrable_sq
  have hsum_sq : Integrable (fun ω ↦ (X₁ ω + X₂ ω) ^ 2) P := (hX₁_lp.add hX₂_lp).integrable_sq
  have hsub1 : Integrable (fun ω ↦ (X₁ ω + X₂ ω) ^ 2 - X₁ ω ^ 2) P := hsum_sq.sub hX₁_sq
  have hpol : ∀ ω, X₁ ω * X₂ ω = ((X₁ ω + X₂ ω) ^ 2 - X₁ ω ^ 2 - X₂ ω ^ 2) / 2 :=
    fun _ ↦ by ring
  change ∫ ω, X₁ ω * X₂ ω ∂P = _
  simp_rw [hpol, integral_div]
  rw [integral_sub hsub1 hX₂_sq, integral_sub hsum_sq hX₁_sq,
    integral_congr_ae (hsum_eq.mono fun _ h ↦ congrArg (· ^ 2) h),
    integral_sq_itoIntegral_det hW hc t (f := fun u ↦ f₁ u + f₂ u) (hf₁.add hf₂)
      (fun u hu ↦ by simp [hf₁_zt u hu, hf₂_zt u hu]) hadd_t,
    integral_sq_itoIntegral_det hW hc t₁ hf₁ hf₁_zero hf₁_int,
    integral_sq_itoIntegral_det hW hc t₂ hf₂ hf₂_zero hf₂_int,
    ← intervalIntegral_sq_extend_det (le_max_left t₁ t₂) hf₁_zero hf₁_int,
    ← intervalIntegral_sq_extend_det (le_max_right t₁ t₂) hf₂_zero hf₂_int]
  have hsq_exp : ∫ u in (0 : ℝ)..(t : ℝ), (f₁ u + f₂ u) ^ 2 =
      (∫ u in (0 : ℝ)..(t : ℝ), f₁ u ^ 2) + 2 * (∫ u in (0 : ℝ)..(t : ℝ), f₁ u * f₂ u) +
        ∫ u in (0 : ℝ)..(t : ℝ), f₂ u ^ 2 := by
    rw [show (fun u ↦ (f₁ u + f₂ u) ^ 2) = fun u ↦ f₁ u ^ 2 + 2 * (f₁ u * f₂ u) + f₂ u ^ 2 by
        ext u; ring,
      intervalIntegral.integral_add (hf₁_it.add (hmul_t.const_mul 2)) hf₂_it,
      intervalIntegral.integral_add hf₁_it (hmul_t.const_mul 2),
      intervalIntegral.integral_const_mul]
  rw [hsq_exp]; dsimp only [t]
  rw [NNReal.coe_max, intervalIntegral_mul_extend_det hf₁_zero hf₂_zero hmul_t]; ring

/-- Variance-centered squared covariance identity
$\mathbb{E}[(X_1^2 - \mathbb{E}[X_1^2])(X_2^2 - \mathbb{E}[X_2^2])] =
2 (\int_0^{\min(t_1, t_2)} f_1(u) f_2(u)\,du)^2$ for deterministic Itô integrals. -/
theorem integral_mul_sq_sub_var_itoIntegral_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t₁ t₂ : ℝ≥0) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Measurable f₁) (hf₁_zero : ∀ u : ℝ, (t₁ : ℝ) ≤ u → f₁ u = 0)
    (hf₁_int : IntervalIntegrable (fun u ↦ f₁ u ^ 2) volume 0 (t₁ : ℝ))
    (hf₂ : Measurable f₂) (hf₂_zero : ∀ u : ℝ, (t₂ : ℝ) ≤ u → f₂ u = 0)
    (hf₂_int : IntervalIntegrable (fun u ↦ f₂ u ^ 2) volume 0 (t₂ : ℝ)) :
    ∫ ω, ((hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ)) t₁ ω) ^ 2 -
          ∫ u in (0 : ℝ)..(t₁ : ℝ), f₁ u ^ 2) *
        ((hW.itoIntegral (fun u _ ↦ f₂ (u : ℝ)) t₂ ω) ^ 2 -
          ∫ u in (0 : ℝ)..(t₂ : ℝ), f₂ u ^ 2) ∂P =
      2 * (∫ u in (0 : ℝ)..(min (t₁ : ℝ) (t₂ : ℝ)), f₁ u * f₂ u) ^ 2 := by
  let t : ℝ≥0 := max t₁ t₂
  obtain ⟨hf₁_zt, hf₂_zt, hf₁_it, hf₂_it, hmul_t, hadd_t, hsub_t, hadd_ae, hsub_ae⟩ :=
    itoIntegral_det_pair_setup hW hc t₁ t₂ hf₁ hf₁_zero hf₁_int hf₂ hf₂_zero hf₂_int
  have hX₁_lp4 := memLp_itoIntegral_det hW hc t₁ hf₁ hf₁_zero hf₁_int 2
  have hX₂_lp4 := memLp_itoIntegral_det hW hc t₂ hf₂ hf₂_zero hf₂_int 2
  have h442 : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have h221 : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let X₁ := hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ)) t₁
  let X₂ := hW.itoIntegral (fun u _ ↦ f₂ (u : ℝ)) t₂
  have hsq1 : MemLp (fun ω ↦ X₁ ω ^ 2) 2 P := by
    simpa only [sq] using hX₁_lp4.fun_mul (hpqr := h442) hX₁_lp4
  have hsq2 : MemLp (fun ω ↦ X₂ ω ^ 2) 2 P := by
    simpa only [sq] using hX₂_lp4.fun_mul (hpqr := h442) hX₂_lp4
  have hprod_int : Integrable (fun ω ↦ X₁ ω ^ 2 * X₂ ω ^ 2) P :=
    memLp_one_iff_integrable.mp (hsq1.fun_mul (hpqr := h221) hsq2)
  have h4_int : ∀ {h : Ω → ℝ}, MemLp h 4 P → Integrable (fun ω ↦ h ω ^ 4) P := fun hh ↦
    (hh.fun_mul (hpqr := h442) hh).integrable_sq.congr (.of_forall fun ω ↦ by ring)
  let v₁ : ℝ := ∫ u in (0 : ℝ)..(t₁ : ℝ), f₁ u ^ 2
  let v₂ : ℝ := ∫ u in (0 : ℝ)..(t₂ : ℝ), f₂ u ^ 2
  let c : ℝ := ∫ u in (0 : ℝ)..(t : ℝ), f₁ u * f₂ u
  have hX₁_sq : Integrable (fun ω ↦ X₁ ω ^ 2) P := hsq1.integrable (by norm_num)
  have hX₂_sq : Integrable (fun ω ↦ X₂ ω ^ 2) P := hsq2.integrable (by norm_num)
  have hexp_cen :
      ∫ ω, (X₁ ω ^ 2 - v₁) * (X₂ ω ^ 2 - v₂) ∂P = (∫ ω, X₁ ω ^ 2 * X₂ ω ^ 2 ∂P) - v₁ * v₂ := by
    have hfun : (fun ω ↦ (X₁ ω ^ 2 - v₁) * (X₂ ω ^ 2 - v₂)) =
        fun ω ↦ X₁ ω ^ 2 * X₂ ω ^ 2 - v₁ * X₂ ω ^ 2 - v₂ * X₁ ω ^ 2 + v₁ * v₂ := by
      ext ω; ring
    have hs1 : Integrable (fun ω ↦ X₁ ω ^ 2 * X₂ ω ^ 2 - v₁ * X₂ ω ^ 2) P :=
      hprod_int.sub (hX₂_sq.const_mul v₁)
    have hs2 : Integrable (fun ω ↦ X₁ ω ^ 2 * X₂ ω ^ 2 - v₁ * X₂ ω ^ 2 - v₂ * X₁ ω ^ 2) P :=
      hs1.sub (hX₁_sq.const_mul v₂)
    rw [hfun, integral_add hs2 (integrable_const _), integral_sub hs1 (hX₁_sq.const_mul v₂),
      integral_sub hprod_int (hX₂_sq.const_mul v₁), integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_sq_itoIntegral_det hW hc t₁ hf₁ hf₁_zero hf₁_int,
      integral_sq_itoIntegral_det hW hc t₂ hf₂ hf₂_zero hf₂_int]
    ring
  have hpol : ∀ ω, X₁ ω ^ 2 * X₂ ω ^ 2 =
      ((X₁ ω + X₂ ω) ^ 4 + (X₁ ω - X₂ ω) ^ 4 - 2 * X₁ ω ^ 4 - 2 * X₂ ω ^ 4) / 12 :=
    fun _ ↦ by ring
  have hadd_i : Integrable (fun ω ↦ (X₁ ω + X₂ ω) ^ 4) P := h4_int (hX₁_lp4.add hX₂_lp4)
  have hsub_i : Integrable (fun ω ↦ (X₁ ω - X₂ ω) ^ 4) P := h4_int (hX₁_lp4.sub hX₂_lp4)
  have hx1_i : Integrable (fun ω ↦ X₁ ω ^ 4) P := h4_int hX₁_lp4
  have hx2_i : Integrable (fun ω ↦ X₂ ω ^ 4) P := h4_int hX₂_lp4
  have h12 : Integrable (fun ω ↦ (X₁ ω + X₂ ω) ^ 4 + (X₁ ω - X₂ ω) ^ 4) P := hadd_i.add hsub_i
  have h123 : Integrable (fun ω ↦ (X₁ ω + X₂ ω) ^ 4 + (X₁ ω - X₂ ω) ^ 4 - 2 * X₁ ω ^ 4) P :=
    h12.sub (hx1_i.const_mul 2)
  have hprod_eval : ∫ ω, X₁ ω ^ 2 * X₂ ω ^ 2 ∂P =
      ((∫ ω, (X₁ ω + X₂ ω) ^ 4 ∂P) + (∫ ω, (X₁ ω - X₂ ω) ^ 4 ∂P) -
        2 * (∫ ω, X₁ ω ^ 4 ∂P) - 2 * (∫ ω, X₂ ω ^ 4 ∂P)) / 12 := by
    simp_rw [hpol, integral_div]
    rw [integral_sub h123 (hx2_i.const_mul 2), integral_sub h12 (hx1_i.const_mul 2),
      integral_add hadd_i hsub_i, integral_const_mul, integral_const_mul]
  rw [integral_congr_ae (hadd_ae.mono fun _ h ↦ congrArg (· ^ 4) h),
    integral_congr_ae (hsub_ae.mono fun _ h ↦ congrArg (· ^ 4) h),
    integral_pow_four_itoIntegral_det hW hc t (f := fun u ↦ f₁ u + f₂ u) (hf₁.add hf₂)
      (fun u hu ↦ by simp [hf₁_zt u hu, hf₂_zt u hu]) hadd_t,
    integral_pow_four_itoIntegral_det hW hc t (f := fun u ↦ f₁ u - f₂ u) (hf₁.sub hf₂)
      (fun u hu ↦ by simp [hf₁_zt u hu, hf₂_zt u hu]) hsub_t,
    integral_pow_four_itoIntegral_det hW hc t₁ hf₁ hf₁_zero hf₁_int,
    integral_pow_four_itoIntegral_det hW hc t₂ hf₂ hf₂_zero hf₂_int] at hprod_eval
  have hv₁_t := intervalIntegral_sq_extend_det (le_max_left t₁ t₂) hf₁_zero hf₁_int
  have hv₂_t := intervalIntegral_sq_extend_det (le_max_right t₁ t₂) hf₂_zero hf₂_int
  have hadd_v : ∫ u in (0 : ℝ)..(t : ℝ), (f₁ u + f₂ u) ^ 2 = v₁ + 2 * c + v₂ := by
    rw [show (fun u ↦ (f₁ u + f₂ u) ^ 2) = fun u ↦ f₁ u ^ 2 + 2 * (f₁ u * f₂ u) + f₂ u ^ 2 by
        ext u; ring,
      intervalIntegral.integral_add (hf₁_it.add (hmul_t.const_mul 2)) hf₂_it,
      intervalIntegral.integral_add hf₁_it (hmul_t.const_mul 2),
      intervalIntegral.integral_const_mul, hv₁_t, hv₂_t]
  have hsub_v : ∫ u in (0 : ℝ)..(t : ℝ), (f₁ u - f₂ u) ^ 2 = v₁ - 2 * c + v₂ := by
    rw [show (fun u ↦ (f₁ u - f₂ u) ^ 2) = fun u ↦ f₁ u ^ 2 - 2 * (f₁ u * f₂ u) + f₂ u ^ 2 by
        ext u; ring,
      intervalIntegral.integral_add (hf₁_it.sub (hmul_t.const_mul 2)) hf₂_it,
      intervalIntegral.integral_sub hf₁_it (hmul_t.const_mul 2),
      intervalIntegral.integral_const_mul, hv₁_t, hv₂_t]
  rw [hadd_v, hsub_v] at hprod_eval
  change ∫ ω, (X₁ ω ^ 2 - v₁) * (X₂ ω ^ 2 - v₂) ∂P = _
  rw [hexp_cen, hprod_eval, ← intervalIntegral_mul_extend_det hf₁_zero hf₂_zero hmul_t]
  dsimp only [v₁, v₂, c, t]; rw [NNReal.coe_max]; ring

/-! ### 3. Uniform $[a, b]$ $L^4$ fluctuation decay -/

private lemma pow_six_eq_abs_pow_six_cf (x : ℝ) : x ^ 6 = |x| ^ 6 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]

private lemma pow_six_nonneg_cf (x : ℝ) : 0 ≤ x ^ 6 := by
  rw [pow_six_eq_abs_pow_six_cf]; exact pow_nonneg (abs_nonneg _) 6

private lemma integrable_norm_pow_six_of_memLp_cf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 6 P) :
    Integrable (fun ω ↦ |f ω| ^ 6) P := by
  refine (hf.integrable_norm_rpow (by norm_num) (by norm_num)).congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (6 : ℝ) = ((6 : ℕ) : ℝ) from by norm_num,
    Real.rpow_natCast]

private lemma abs_mul_le_two_add_pow_six_cf (x y : ℝ) :
    |x * y| ≤ 2 + |x| ^ 6 + |y| ^ 6 := by
  have h26 (z : ℝ) : z ^ 2 ≤ 1 + z ^ 6 := by
    rcases le_total (z ^ 2) 1 with hz | hz
    · linarith [pow_six_nonneg_cf z]
    · have h := le_self_pow₀ hz (by decide : 3 ≠ 0)
      rw [show (z ^ 2) ^ 3 = z ^ 6 by ring] at h; linarith
  have hxy : |x * y| ≤ |x| ^ 2 + |y| ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_nonneg |x|, sq_nonneg |y|]
  linarith [h26 |x|, h26 |y|]

private lemma integrableOn_prod_slice_cf {S T_s : Set ℝ} (hS : MeasurableSet S)
    (hT_s : MeasurableSet T_s) (hS_fin : volume S < ⊤) (hT_fin : volume T_s < ⊤)
    {C : ℝ} {K : ℝ → ℝ → ℝ} (hK_meas : Measurable (Function.uncurry K))
    (hK_bd : ∀ s₁ ∈ S, ∀ s₂ ∈ T_s, |K s₁ s₂| ≤ C) :
    (∀ s₁ ∈ S, IntegrableOn (K s₁) T_s volume) ∧
      IntegrableOn (fun s₁ ↦ ∫ s₂ in T_s, K s₁ s₂) S volume := by
  have h1 : ∀ s₁ ∈ S, IntegrableOn (K s₁) T_s volume := fun s₁ hs₁ ↦
    (integrableOn_const (C := C) (hs := hT_fin.ne)).mono'
      (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((ae_restrict_mem hT_s).mono fun s₂ hs₂ ↦ by
        rw [Real.norm_eq_abs]; exact hK_bd s₁ hs₁ s₂ hs₂)
  refine ⟨h1, ?_⟩
  have hsm : StronglyMeasurable (fun s₁ ↦ ∫ s₂ in T_s, K s₁ s₂) := by
    have hind : (Function.uncurry fun s₁ s₂ ↦ T_s.indicator (K s₁) s₂) =
        (Set.univ ×ˢ T_s).indicator (Function.uncurry K) := by
      ext ⟨s₁, s₂⟩; by_cases h : s₂ ∈ T_s <;> simp [Set.indicator, h]
    have hsm_ind : StronglyMeasurable (Function.uncurry fun s₁ s₂ ↦ T_s.indicator (K s₁) s₂) := by
      rw [hind]; exact (hK_meas.indicator (MeasurableSet.univ.prod hT_s)).stronglyMeasurable
    simpa only [integral_indicator hT_s] using hsm_ind.integral_prod_right (ν := volume)
  refine (integrableOn_const (C := C * volume.real T_s) (hs := hS_fin.ne)).mono'
    hsm.aestronglyMeasurable ((ae_restrict_mem hS).mono fun s₁ hs₁ ↦ ?_)
  rw [Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (h1 s₁ hs₁).abs
    (integrableOn_const (C := C) (hs := hT_fin.ne)) hT_s
    fun s₂ hs₂ ↦ hK_bd s₁ hs₁ s₂ hs₂).trans_eq ?_)
  rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma sup_integral_pow_four_le_of_kernel_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {g : ℝ → Ω → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) {T_r M₆ bound : ℝ}
    (hM₆ : 0 ≤ M₆) (hbound : 0 ≤ bound)
    (hg_lp6 : ∀ s ∈ Icc 0 T_r, MemLp (g s) 6 P)
    (hg_bd6 : ∀ s ∈ Icc 0 T_r, ∫ ω, |g s ω| ^ 6 ∂P ≤ M₆)
    (hK_bound : ∫ s₁ in Ioc 0 T_r, ∫ s₂ in Ioc 0 T_r, |∫ ω, g s₁ ω * g s₂ ω ∂P| ≤ bound) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T_r →
      ∫ ω, (∫ s in a..b, g s ω) ^ 4 ∂P ≤ Real.sqrt (bound * (T_r ^ 6 * M₆)) := by
  intro a b ha hab hbT
  rcases hab.eq_or_lt with rfl | h_lt
  · simp [Real.sqrt_nonneg]
  · let μ : Measure ℝ := volume.restrict (Ioc a b)
    have hμ_fin : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hg_abs_meas : Measurable (fun p : ℝ × Ω ↦ |g p.1 p.2| ^ 6) :=
      (continuous_abs.measurable.comp hg_meas).pow_const 6
    have hg_pow6_int : Integrable (fun p : ℝ × Ω ↦ |g p.1 p.2| ^ 6) (μ.prod P) := by
      refine (integrable_prod_iff hg_abs_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact integrable_norm_pow_six_of_memLp_cf (hg_lp6 s ⟨ha.trans hs.1.le, hs.2.trans hbT⟩)
      · refine (integrable_const M₆).mono'
            hg_abs_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        simpa only [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 6)] using
          hg_bd6 s ⟨ha.trans hs.1.le, hs.2.trans hbT⟩
    have hg_int : Integrable (Function.uncurry g) (μ.prod P) := by
      refine ((integrable_const (1 : ℝ)).add hg_pow6_int).mono'
        hg_meas.stronglyMeasurable.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      rcases le_total |g p.1 p.2| 1 with h1 | h1
      · exact h1.trans (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) 6))
      · exact (le_self_pow₀ h1 (by decide)).trans (le_add_of_nonneg_left zero_le_one)
    let Z : Ω → ℝ := fun ω ↦ ∫ s in a..b, g s ω
    have hZ_eq : ∀ ω, Z ω = ∫ s, g s ω ∂μ := fun ω ↦ by
      dsimp only [Z]; rw [intervalIntegral.integral_of_le h_lt.le]
    have hZ_sm : StronglyMeasurable Z := by
      rw [show Z = fun ω ↦ ∫ s, g s ω ∂μ from funext hZ_eq]
      exact hg_meas.stronglyMeasurable.integral_prod_left
    have hZ_pow6_ae : ∀ᵐ ω ∂P, Z ω ^ 6 ≤ (b - a) ^ 5 * ∫ s, |g s ω| ^ 6 ∂μ := by
      filter_upwards [hg_int.prod_left_ae, hg_pow6_int.prod_left_ae] with ω hω1 hω6
      have hω6' : IntegrableOn (fun s ↦ g s ω ^ 6) (Ioc a b) volume :=
        hω6.congr (.of_forall fun s ↦ (pow_six_eq_abs_pow_six_cf _).symm)
      have hconv := (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 6)).map_set_average_le
        (continuous_pow 6).continuousOn isClosed_univ
        (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h_lt)).ne')
        measure_Ioc_lt_top.ne (.of_forall fun _ ↦ mem_univ _) hω1 hω6'
      dsimp only [Function.uncurry] at hconv
      simp only [setAverage_eq, Real.volume_real_Ioc_of_le h_lt.le, smul_eq_mul] at hconv
      have hba : 0 < b - a := sub_pos.mpr h_lt
      have h6 := mul_le_mul_of_nonneg_left hconv (pow_nonneg hba.le 6)
      have hpow_l : (b - a) ^ 6 * ((b - a)⁻¹ * ∫ s in Ioc a b, g s ω) ^ 6 =
          (∫ s in Ioc a b, g s ω) ^ 6 := by
        rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 6 hba.ne'), one_mul]
      have hpow_r : (b - a) ^ 6 * ((b - a)⁻¹ * ∫ s in Ioc a b, g s ω ^ 6) =
          (b - a) ^ 5 * ∫ s in Ioc a b, |g s ω| ^ 6 := by
        have hp6 : (fun s ↦ g s ω ^ 6) = fun s ↦ |g s ω| ^ 6 :=
          funext fun s ↦ pow_six_eq_abs_pow_six_cf _
        rw [hp6, ← mul_assoc, show (b - a) ^ 6 * (b - a)⁻¹ = (b - a) ^ 5 by field_simp [hba.ne']]
      rw [hpow_l, hpow_r] at h6
      rwa [hZ_eq ω]
    have hZ6_dom : Integrable (fun ω ↦ (b - a) ^ 5 * ∫ s, |g s ω| ^ 6 ∂μ) P :=
      hg_pow6_int.integral_prod_right.const_mul _
    have hZ6_int : Integrable (fun ω ↦ Z ω ^ 6) P :=
      hZ6_dom.mono' (hZ_sm.pow 6).aestronglyMeasurable (hZ_pow6_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (pow_six_nonneg_cf _)]; exact hω)
    have hZ6_le : ∫ ω, Z ω ^ 6 ∂P ≤ T_r ^ 6 * M₆ := by
      have h1 : ∫ ω, Z ω ^ 6 ∂P ≤ (b - a) ^ 5 * ∫ s, (∫ ω, |g s ω| ^ 6 ∂P) ∂μ := by
        refine (integral_mono_ae hZ6_int hZ6_dom hZ_pow6_ae).trans_eq ?_
        rw [integral_const_mul, ← integral_integral_swap (f := fun s ω ↦ |g s ω| ^ 6) hg_pow6_int]
      have h_int_s : ∫ s, (∫ ω, |g s ω| ^ 6 ∂P) ∂μ ≤ (b - a) * M₆ := by
        refine (integral_mono_ae hg_pow6_int.integral_prod_left (integrable_const M₆)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            hg_bd6 s ⟨ha.trans hs.1.le, hs.2.trans hbT⟩)).trans_eq ?_
        rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr h_lt).le]
      calc ∫ ω, Z ω ^ 6 ∂P
          ≤ (b - a) ^ 5 * ∫ s, (∫ ω, |g s ω| ^ 6 ∂P) ∂μ := h1
        _ ≤ (b - a) ^ 5 * ((b - a) * M₆) :=
            mul_le_mul_of_nonneg_left h_int_s (pow_nonneg (sub_pos.mpr h_lt).le 5)
        _ = (b - a) ^ 6 * M₆ := by ring
        _ ≤ T_r ^ 6 * M₆ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_pos.mpr h_lt).le (by linarith) 6) hM₆
    have hZ_lp6 : MemLp Z 6 P := by
      refine memLp_iff.mpr ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hZ_sm.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have hcongr : (fun ω ↦ ‖Z ω‖ₑ ^ (6 : ℝ)) = fun ω ↦ ‖Z ω ^ 6‖ₑ := by
        ext ω
        rw [Real.eNorm_eq_ofReal_abs, show (6 : ℝ) = ((6 : ℕ) : ℝ) from by norm_num,
          ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), ← pow_six_eq_abs_pow_six_cf,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_six_nonneg_cf _)]
      rw [hcongr]
      exact (hasFiniteIntegral_iff_eNorm.mp hZ6_int.2).ne
    have hZ_lp3 : MemLp (fun ω ↦ Z ω ^ 3) 2 P :=
      (memLp_two_iff_integrable_sq (hZ_sm.pow 3).aestronglyMeasurable).mpr
        (hZ6_int.congr (.of_forall fun ω ↦ by dsimp only [Pi.pow_apply]; ring))
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (hZ_lp6.mono_exponent (by norm_num)) hZ_lp3
    simp_rw [show ∀ ω, Z ω * Z ω ^ 3 = Z ω ^ 4 by intro ω; ring,
      show ∀ ω, (Z ω ^ 3) ^ 2 = Z ω ^ 6 by intro ω; ring] at hcs
    let μ₂ : Measure (ℝ × ℝ) := μ.prod μ
    let Φ : (ℝ × ℝ) × Ω → ℝ := fun p ↦ g p.1.1 p.2 * g p.1.2 p.2
    have hΦ_meas : Measurable Φ :=
      (hg_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hg_meas.comp (measurable_fst.snd.prodMk measurable_snd))
    have hK_bd_all : ∀ s₁ ∈ Ioc 0 T_r, ∀ s₂ ∈ Ioc 0 T_r,
        ∫ ω, |g s₁ ω * g s₂ ω| ∂P ≤ 2 + 2 * M₆ := fun s₁ hs₁ s₂ hs₂ ↦ by
      have hi1 := integrable_norm_pow_six_of_memLp_cf (hg_lp6 s₁ ⟨hs₁.1.le, hs₁.2⟩)
      have hi2 := integrable_norm_pow_six_of_memLp_cf (hg_lp6 s₂ ⟨hs₂.1.le, hs₂.2⟩)
      have h01 : Integrable (fun ω ↦ 2 + |g s₁ ω| ^ 6) P := (integrable_const (2 : ℝ)).add hi1
      have h012 : Integrable (fun ω ↦ 2 + |g s₁ ω| ^ 6 + |g s₂ ω| ^ 6) P := h01.add hi2
      have hint_abs : Integrable (fun ω ↦ |g s₁ ω * g s₂ ω|) P :=
        h012.mono' ((continuous_abs.measurable.comp ((hg_meas.comp
          (measurable_const.prodMk measurable_id)).mul (hg_meas.comp
            (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_mul_le_two_add_pow_six_cf _ _)
      refine (integral_mono hint_abs h012 fun ω ↦ abs_mul_le_two_add_pow_six_cf _ _).trans ?_
      rw [integral_add h01 hi2, integral_add (integrable_const (2 : ℝ)) hi1, integral_const,
        smul_eq_mul, probReal_univ, one_mul]
      linarith [hg_bd6 s₁ ⟨hs₁.1.le, hs₁.2⟩, hg_bd6 s₂ ⟨hs₂.1.le, hs₂.2⟩]
    have hsub : Ioc a b ⊆ Ioc 0 T_r := Ioc_subset_Ioc ha hbT
    have hΦ_int : Integrable Φ (μ₂.prod P) := by
      have h221 : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
      have hprod_mem : ∀ᵐ s ∂μ₂, s ∈ Ioc a b ×ˢ Ioc a b := by
        dsimp only [μ₂, μ]; rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      refine (integrable_prod_iff hΦ_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · filter_upwards [hprod_mem] with s hs
        have hg1 := (hg_lp6 s.1 ⟨ha.trans hs.1.1.le, hs.1.2.trans hbT⟩).mono_exponent (p := 2)
          (by norm_num)
        have hg2 := (hg_lp6 s.2 ⟨ha.trans hs.2.1.le, hs.2.2.trans hbT⟩).mono_exponent (p := 2)
          (by norm_num)
        exact memLp_one_iff_integrable.mp (hg1.fun_mul (hpqr := h221) hg2)
      · refine (integrable_const (2 + 2 * M₆)).mono'
          hΦ_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
        filter_upwards [hprod_mem] with s hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        simpa only [Real.norm_eq_abs] using hK_bd_all s.1 (hsub hs.1) s.2 (hsub hs.2)
    let K₀ : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ ∫ ω, g s₁ ω * g s₂ ω ∂P
    let K : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ |K₀ s₁ s₂|
    have hK₀_meas : Measurable (Function.uncurry K₀) :=
      ((hg_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hg_meas.comp (measurable_fst.snd.prodMk
          measurable_snd))).stronglyMeasurable.integral_prod_right.measurable
    have hK_meas : Measurable (Function.uncurry K) := continuous_abs.measurable.comp hK₀_meas
    have hK₀_bd : ∀ s₁ ∈ Ioc 0 T_r, ∀ s₂ ∈ Ioc 0 T_r, |K₀ s₁ s₂| ≤ 2 + 2 * M₆ :=
      fun s₁ hs₁ s₂ hs₂ ↦ abs_integral_le_integral_abs.trans (hK_bd_all s₁ hs₁ s₂ hs₂)
    have hK_bd : ∀ s₁ ∈ Ioc 0 T_r, ∀ s₂ ∈ Ioc 0 T_r, |K s₁ s₂| ≤ 2 + 2 * M₆ :=
      fun s₁ hs₁ s₂ hs₂ ↦ by rw [abs_abs]; exact hK₀_bd s₁ hs₁ s₂ hs₂
    have hZ2_eq : ∫ ω, Z ω ^ 2 ∂P = ∫ s₁ in Ioc a b, ∫ s₂ in Ioc a b, K₀ s₁ s₂ := by
      have h1 : (fun ω ↦ Z ω ^ 2) = fun ω ↦ ∫ p : ℝ × ℝ, Φ (p, ω) ∂μ₂ := funext fun ω ↦ by
        rw [hZ_eq ω, sq, ← integral_prod_mul (μ := μ) (ν := μ) (fun s ↦ g s ω) (fun s ↦ g s ω)]
      rw [h1, ← integral_integral_swap (f := fun p ω ↦ Φ (p, ω)) hΦ_int,
        integral_prod (fun s : ℝ × ℝ ↦ K₀ s.1 s.2) hΦ_int.integral_prod_left]
    obtain ⟨hK₀_ab_1, hK₀_ab_2⟩ := integrableOn_prod_slice_cf measurableSet_Ioc measurableSet_Ioc
      measure_Ioc_lt_top measure_Ioc_lt_top hK₀_meas
      (fun s₁ hs₁ s₂ hs₂ ↦ hK₀_bd s₁ (hsub hs₁) s₂ (hsub hs₂))
    obtain ⟨hK_ab_1, hK_ab_2⟩ := integrableOn_prod_slice_cf measurableSet_Ioc measurableSet_Ioc
      measure_Ioc_lt_top measure_Ioc_lt_top hK_meas
      (fun s₁ hs₁ s₂ hs₂ ↦ hK_bd s₁ (hsub hs₁) s₂ (hsub hs₂))
    obtain ⟨hK_T_1, hK_T_2⟩ := integrableOn_prod_slice_cf measurableSet_Ioc measurableSet_Ioc
      measure_Ioc_lt_top measure_Ioc_lt_top hK_meas hK_bd
    have hZ2_le : ∫ ω, Z ω ^ 2 ∂P ≤ bound := by
      rw [hZ2_eq]
      calc ∫ s₁ in Ioc a b, ∫ s₂ in Ioc a b, K₀ s₁ s₂
          ≤ ∫ s₁ in Ioc a b, ∫ s₂ in Ioc a b, K s₁ s₂ :=
            setIntegral_mono_on hK₀_ab_2 hK_ab_2 measurableSet_Ioc fun s₁ hs₁ ↦
              setIntegral_mono_on (hK₀_ab_1 s₁ hs₁) (hK_ab_1 s₁ hs₁) measurableSet_Ioc
                fun s₂ _ ↦ le_abs_self _
        _ ≤ ∫ s₁ in Ioc a b, ∫ s₂ in Ioc 0 T_r, K s₁ s₂ :=
            setIntegral_mono_on hK_ab_2 (hK_T_2.mono_set hsub) measurableSet_Ioc fun s₁ hs₁ ↦
              setIntegral_mono_set (hK_T_1 s₁ (hsub hs₁)) (.of_forall fun _ ↦ abs_nonneg _)
                (Eventually.of_forall fun _ h ↦ hsub h)
        _ ≤ ∫ s₁ in Ioc 0 T_r, ∫ s₂ in Ioc 0 T_r, K s₁ s₂ :=
            setIntegral_mono_set hK_T_2
              (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ h ↦ hsub h)
        _ ≤ bound := hK_bound
    have hZ6_nn : 0 ≤ ∫ ω, Z ω ^ 6 ∂P := integral_nonneg fun _ ↦ pow_six_nonneg_cf _
    have hprod_le : (∫ ω, Z ω ^ 4 ∂P) ^ 2 ≤ bound * (T_r ^ 6 * M₆) :=
      hcs.trans (mul_le_mul hZ2_le hZ6_le hZ6_nn hbound)
    exact (Real.sqrt_sq (integral_nonneg fun _ ↦ by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt hprod_le)

private lemma integral_double_decay_of_diag_offdiag {T_r C_diag : ℝ} (hT : 0 < T_r)
    (hC : 0 ≤ C_diag) {B : ℕ → ℝ → ℝ → ℝ}
    (hB_meas : ∀ {n : ℕ}, 0 < n → Measurable (Function.uncurry (B n)))
    (hB_nn : ∀ {n : ℕ}, 0 < n → ∀ s₁ ∈ Ioc 0 T_r, ∀ s₂ ∈ Ioc 0 T_r, 0 ≤ B n s₁ s₂)
    (hB_diag : ∀ {n : ℕ}, 0 < n → ∀ s₁ ∈ Ioc 0 T_r, ∀ s₂ ∈ Ioc 0 T_r, B n s₁ s₂ ≤ C_diag)
    (hB_off : ∀ δ > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ s₁ ∈ Ioc 0 T_r, ∀ s₂ ∈ Ioc 0 T_r, δ < |s₁ - s₂| → B n s₁ s₂ ≤ η) :
    ∀ ε' > 0, ∃ N : ℕ, 1 ≤ N ∧
      ∀ n ≥ N, ∫ s₁ in Ioc 0 T_r, ∫ s₂ in Ioc 0 T_r, B n s₁ s₂ < ε' := by
  intro ε' hε'
  let δ : ℝ := ε' / (5 * T_r * (C_diag + 1))
  let η : ℝ := ε' / (5 * T_r ^ 2)
  have hδ : 0 < δ := div_pos hε' (by positivity)
  have hη : 0 < η := div_pos hε' (by positivity)
  obtain ⟨N₀, hN₀⟩ := hB_off δ hδ η hη
  refine ⟨max N₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hn)
  have hB_bd : ∀ s₁ ∈ Ioc 0 T_r, ∀ s₂ ∈ Ioc 0 T_r, |B n s₁ s₂| ≤ C_diag := fun s₁ hs₁ s₂ hs₂ ↦ by
    rw [abs_of_nonneg (hB_nn hn_pos s₁ hs₁ s₂ hs₂)]
    exact hB_diag hn_pos s₁ hs₁ s₂ hs₂
  obtain ⟨hB1, hB2⟩ := integrableOn_prod_slice_cf measurableSet_Ioc measurableSet_Ioc
    measure_Ioc_lt_top measure_Ioc_lt_top (hB_meas hn_pos) hB_bd
  have h_row : ∀ s₁ ∈ Ioc 0 T_r, ∫ s₂ in Ioc 0 T_r, B n s₁ s₂ ≤ 2 * δ * C_diag + T_r * η := by
    intro s₁ hs₁
    let S : Set ℝ := Icc (s₁ - δ) (s₁ + δ)
    have hdom_int : IntegrableOn (fun s₂ ↦ S.indicator (fun _ ↦ C_diag) s₂ + η) (Ioc 0 T_r)
        volume :=
      ((integrableOn_const (C := C_diag) (hs := measure_Ioc_lt_top.ne)).indicator
        measurableSet_Icc).add (integrableOn_const (C := η) (hs := measure_Ioc_lt_top.ne))
    have hpt : ∀ s₂ ∈ Ioc 0 T_r, B n s₁ s₂ ≤ S.indicator (fun _ ↦ C_diag) s₂ + η := by
      intro s₂ hs₂
      by_cases hs₂S : s₂ ∈ S
      · rw [Set.indicator_of_mem hs₂S]; linarith [hB_diag hn_pos s₁ hs₁ s₂ hs₂]
      · rw [Set.indicator_of_notMem hs₂S, zero_add]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs₂S
        have hgap : δ < |s₁ - s₂| := by
          rcases hs₂S with hlt | hlt
          · exact lt_abs.mpr (Or.inl (by linarith))
          · exact lt_abs.mpr (Or.inr (by linarith))
        exact hN₀ n ((le_max_left N₀ 1).trans hn) hn_pos s₁ hs₁ s₂ hs₂ hgap
    refine (setIntegral_mono_on (hB1 s₁ hs₁) hdom_int measurableSet_Ioc hpt).trans ?_
    rw [integral_add ((integrableOn_const (C := C_diag) (hs := measure_Ioc_lt_top.ne)).indicator
        measurableSet_Icc) (integrableOn_const (C := η) (hs := measure_Ioc_lt_top.ne)),
      setIntegral_indicator measurableSet_Icc, setIntegral_const, setIntegral_const, smul_eq_mul,
      smul_eq_mul, Real.volume_real_Ioc_of_le hT.le, sub_zero]
    have hvol_S : volume.real (Ioc 0 T_r ∩ S) ≤ 2 * δ := by
      refine (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans_eq ?_
      rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring
    nlinarith
  have houter : ∫ s₁ in Ioc 0 T_r, ∫ s₂ in Ioc 0 T_r, B n s₁ s₂ ≤
      T_r * (2 * δ * C_diag + T_r * η) := by
    refine (setIntegral_mono_on hB2
      (integrableOn_const (C := 2 * δ * C_diag + T_r * η) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc h_row).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]
  have h1 : T_r * (2 * δ * C_diag) ≤ 2 / 5 * ε' := by
    have hrat : C_diag / (C_diag + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc T_r * (2 * δ * C_diag)
        = (2 / 5 * ε') * (C_diag / (C_diag + 1)) := by dsimp only [δ]; field_simp [hT.ne']
      _ ≤ (2 / 5 * ε') * 1 := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = 2 / 5 * ε' := mul_one _
  have h2 : T_r * (T_r * η) = 1 / 5 * ε' := by dsimp only [η]; field_simp [hT.ne']
  linarith

private lemma measurable_psiCollapse_uncurry (n : ℕ) (α : ℝ) :
    Measurable (Function.uncurry fun u s ↦ psiCollapse n α u s) := by
  rw [show (Function.uncurry fun u s ↦ psiCollapse n α u s) = fun p : ℝ × ℝ ↦
      if p.1 < etaGrid n p.2 then (etaGrid n p.2 - etaGrid n p.1) ^ α - (p.2 - p.1) ^ α
      else -(p.2 - p.1) ^ α from funext fun p ↦ psiCollapse_def n α p.1 p.2]
  have h1 : Measurable fun p : ℝ × ℝ ↦ (etaGrid n p.2 - etaGrid n p.1) ^ α :=
    (((measurable_etaGrid n).comp measurable_snd).sub
      ((measurable_etaGrid n).comp measurable_fst)).pow_const α
  have h2 : Measurable fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ α :=
    (measurable_snd.sub measurable_fst).pow_const α
  exact (h1.sub h2).ite (measurableSet_lt measurable_fst ((measurable_etaGrid n).comp
    measurable_snd)) h2.neg

private lemma measurable_intervalIntegral_prod_cf {K : ℝ → ℝ → ℝ → ℝ}
    (hK : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ K q.1.1 q.1.2 q.2))
    {b : ℝ × ℝ → ℝ} (hb : Measurable b) :
    Measurable (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..(b p), K p.1 p.2 u) := by
  let F_pos : ℝ × ℝ → ℝ → ℝ := fun p u ↦ if 0 < u ∧ u ≤ b p then K p.1 p.2 u else 0
  let F_neg : ℝ × ℝ → ℝ → ℝ := fun p u ↦ if b p < u ∧ u ≤ 0 then K p.1 p.2 u else 0
  have hF_pos : Measurable (Function.uncurry F_pos) :=
    hK.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))) measurable_const
  have hF_neg : Measurable (Function.uncurry F_neg) :=
    hK.ite ((measurableSet_lt (hb.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) measurable_const
  have hm_pos : Measurable (fun p : ℝ × ℝ ↦ ∫ u, F_pos p u ∂volume) :=
    (hF_pos.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have hm_neg : Measurable (fun p : ℝ × ℝ ↦ ∫ u, F_neg p u ∂volume) :=
    (hF_neg.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have heq : (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..(b p), K p.1 p.2 u) = fun p ↦
      if 0 ≤ b p then ∫ u, F_pos p u else -∫ u, F_neg p u := by
    ext p; split_ifs with hbp
    · rw [intervalIntegral.integral_of_le hbp]
      refine (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 (b p)) fun u hu ↦ ?_)
      · dsimp only [F_pos]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hu h).symm
      · dsimp only [F_pos]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (not_le.mp hbp).le]
      congr 1
      refine (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (b p) 0) fun u hu ↦ ?_)
      · dsimp only [F_neg]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hu h).symm
      · dsimp only [F_neg]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
  rw [heq]; exact hm_pos.ite (measurableSet_le measurable_const hb) hm_neg.neg

private lemma measurable_integral_psiCollapse_sq (n : ℕ) (α : ℝ) :
    Measurable (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2) :=
  (measurable_intervalIntegral_prod_cf (K := fun s _ u ↦ psiCollapse n α u s ^ 2)
    (((measurable_psiCollapse_uncurry n α).comp
      (measurable_snd.prodMk measurable_fst.fst)).pow_const 2)
    measurable_fst).comp (measurable_id.prodMk measurable_id)

private def psiCollapseInner (n : ℕ) (α s₁ s₂ : ℝ) : ℝ :=
  (n : ℝ) ^ (2 * α + 1) * |∫ u in (0 : ℝ)..(min s₁ s₂), psiCollapse n α u s₁ * psiCollapse n α u s₂|

private lemma psiCollapseInner_nonneg (n : ℕ) (α s₁ s₂ : ℝ) :
    0 ≤ psiCollapseInner n α s₁ s₂ :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _)

private lemma measurable_psiCollapseInner (n : ℕ) (α : ℝ) :
    Measurable (Function.uncurry (psiCollapseInner n α)) :=
  measurable_const.mul (continuous_abs.measurable.comp (measurable_intervalIntegral_prod_cf
    (K := fun s₁ s₂ u ↦ psiCollapse n α u s₁ * psiCollapse n α u s₂)
    (((measurable_psiCollapse_uncurry n α).comp (measurable_snd.prodMk measurable_fst.fst)).mul
      ((measurable_psiCollapse_uncurry n α).comp (measurable_snd.prodMk measurable_fst.snd)))
    (measurable_fst.min measurable_snd)))

private lemma psiCollapseInner_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → 0 ≤ s₂ →
      psiCollapseInner n α s₁ s₂ ≤ C := by
  obtain ⟨C_sq, hC_sq, h_sq⟩ := integral_psiCollapse_sq_le hα_lo hα_hi
  refine ⟨C_sq, hC_sq, fun {n} hn {s₁ s₂} hs₁ hs₂ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m : ℝ := min s₁ s₂
  let μ : Measure ℝ := volume.restrict (Ioc 0 m)
  have h_mem (s : ℝ) (hms : m ≤ s) (hs : 0 ≤ s) :
      MemLp (fun u ↦ psiCollapse n α u s) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_psiCollapse n α s).aestronglyMeasurable).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp
        (intervalIntegrable_psiCollapse_sq hn hα_lo hs)).mono_set (Ioc_subset_Ioc_right hms))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (h_mem s₁ (min_le_left _ _) hs₁) (h_mem s₂ (min_le_right _ _) hs₂)
  have hbd (s : ℝ) (hms : m ≤ s) (hs : 0 ≤ s) :
      ∫ u, psiCollapse n α u s ^ 2 ∂μ ≤ C_sq * (n : ℝ) ^ (-(2 * α + 1)) := by
    refine (setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp
      (intervalIntegrable_psiCollapse_sq hn hα_lo hs)) (.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right hms h)).trans ?_
    rw [← intervalIntegral.integral_of_le hs]
    exact le_mul_rpow_neg_of_rpow_mul_le hn (h_sq n hn s hs)
  rw [← intervalIntegral.integral_of_le (le_min hs₁ hs₂)] at hcs
  change (∫ u in (0 : ℝ)..m, psiCollapse n α u s₁ * psiCollapse n α u s₂) ^ 2 ≤
    (∫ u, psiCollapse n α u s₁ ^ 2 ∂μ) * (∫ u, psiCollapse n α u s₂ ^ 2 ∂μ) at hcs
  have hsq_le : (∫ u in (0 : ℝ)..m, psiCollapse n α u s₁ * psiCollapse n α u s₂) ^ 2 ≤
      (C_sq * (n : ℝ) ^ (-(2 * α + 1))) ^ 2 := by
    rw [sq (C_sq * (n : ℝ) ^ (-(2 * α + 1)))]
    exact hcs.trans (mul_le_mul (hbd s₁ (min_le_left _ _) hs₁) (hbd s₂ (min_le_right _ _) hs₂)
      (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
  have habs_le : |∫ u in (0 : ℝ)..m, psiCollapse n α u s₁ * psiCollapse n α u s₂| ≤
      C_sq * (n : ℝ) ^ (-(2 * α + 1)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C_sq * (n : ℝ) ^ (-(2 * α + 1))), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  dsimp only [psiCollapseInner]
  refine (mul_le_mul_of_nonneg_left habs_le (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma psiCollapseInner_offdiag_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (hα_hi : α < 1 / 2) {T_r : ℝ} (hT : 0 ≤ T_r) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {δ s₁ s₂ : ℝ}, 2 * (n : ℝ)⁻¹ < δ →
      s₁ ∈ Ioc 0 T_r → s₂ ∈ Ioc 0 T_r → δ < |s₁ - s₂| →
      psiCollapseInner n α s₁ s₂ ≤ C * δ ^ (α - 1) * (n : ℝ) ^ (α - 1 / 2) := by
  obtain ⟨C, hC, h_off⟩ := abs_integral_psiCollapse_mul_le hα_lo hα_hi T_r hT
  refine ⟨C, hC, fun {n} hn {δ s₁ s₂} hδ hs₁ hs₂ hgap ↦ ?_⟩
  dsimp only [psiCollapseInner]
  rcases le_total s₁ s₂ with h12 | h21
  · have hlt : s₁ + δ < s₂ := by
      rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub] at hgap; linarith
    rw [min_eq_left h12]; exact h_off hn hδ hs₁.1.le hlt hs₂.2
  · have hlt : s₂ + δ < s₁ := by rw [abs_of_nonneg (sub_nonneg.mpr h21)] at hgap; linarith
    rw [min_eq_right h21]; simp_rw [mul_comm (psiCollapse n α _ s₁)]
    exact h_off hn hδ hs₂.1.le hlt hs₁.2

private lemma tendsto_double_integral_psiCollapseInner_pow {α : ℝ}
    (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) {T_r c : ℝ} (hT : 0 < T_r) (hc : 0 ≤ c)
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ ε' > 0, ∃ N : ℕ, 1 ≤ N ∧
      ∀ n ≥ N, ∫ s₁ in Ioc 0 T_r, ∫ s₂ in Ioc 0 T_r, c * psiCollapseInner n α s₁ s₂ ^ p < ε' := by
  obtain ⟨C_in, hC_in, h_in⟩ := psiCollapseInner_le hα_lo hα_hi
  obtain ⟨C_off, hC_off, h_off⟩ := psiCollapseInner_offdiag_le hα_lo hα_hi hT.le
  refine integral_double_decay_of_diag_offdiag hT (mul_nonneg hc (pow_nonneg hC_in.le p))
    (fun {n} _ ↦ show Measurable (Function.uncurry fun s₁ s₂ ↦
        c * psiCollapseInner n α s₁ s₂ ^ p) from
      measurable_const.mul ((measurable_psiCollapseInner n α).pow_const p))
    (fun {n} _ s₁ _ s₂ _ ↦ mul_nonneg hc (pow_nonneg (psiCollapseInner_nonneg n α s₁ s₂) p))
    (fun {n} hn_pos s₁ hs₁ s₂ hs₂ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (psiCollapseInner_nonneg n α s₁ s₂) (h_in hn_pos hs₁.1.le hs₂.1.le) p) hc)
    (fun δ hδ η hη ↦ ?_)
  have htend_base : Tendsto (fun n : ℕ ↦ C_off * δ ^ (α - 1) * (n : ℝ) ^ (α - 1 / 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa only [neg_sub, mul_zero] using h1.const_mul (C_off * δ ^ (α - 1))
  have htend : Tendsto (fun n : ℕ ↦ c * (C_off * δ ^ (α - 1) * (n : ℝ) ^ (α - 1 / 2)) ^ p)
      atTop (𝓝 0) := by
    simpa [zero_pow (Nat.pos_iff_ne_zero.mp hp)] using (htend_base.pow p).const_mul c
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hη))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
  refine ⟨max N₁ N₂, fun n hn hn_pos s₁ hs₁ s₂ hs₂ hgap ↦ ?_⟩
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h2n : 2 * (n : ℝ)⁻¹ < δ := by
    have hlt : 2 / δ < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (by exact_mod_cast (le_max_right N₁ N₂).trans hn)
    rw [div_lt_iff₀ hδ] at hlt
    rw [← div_eq_mul_inv, div_lt_iff₀ hn_r]; linarith
  have h_le := h_off hn_pos h2n hs₁ hs₂ hgap
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (psiCollapseInner_nonneg n α s₁ s₂) h_le p) hc).trans
    (hN₁ n ((le_max_left N₁ N₂).trans hn)).le

private lemma collapseIto_cov_ae_eq_cf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {I_mod : ℝ≥0 → Ω → ℝ}
    (hI_ae : ∀ s ≤ T, I_mod s =ᵐ[P] fun ω ↦
      hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioc 0 (T : ℝ)) (hs₂ : s₂ ∈ Ioc 0 (T : ℝ)) :
    (∫ ω, I_mod (Real.toNNReal s₁) ω * I_mod (Real.toNNReal s₂) ω ∂P =
      ∫ u in (0 : ℝ)..(min s₁ s₂), psiCollapse n α u s₁ * psiCollapse n α u s₂) ∧
    (∫ ω, (I_mod (Real.toNNReal s₁) ω ^ 2 - ∫ u in (0 : ℝ)..s₁, psiCollapse n α u s₁ ^ 2) *
        (I_mod (Real.toNNReal s₂) ω ^ 2 - ∫ u in (0 : ℝ)..s₂, psiCollapse n α u s₂ ^ 2) ∂P =
      2 * (∫ u in (0 : ℝ)..(min s₁ s₂), psiCollapse n α u s₁ * psiCollapse n α u s₂) ^ 2) := by
  let t₁ : ℝ≥0 := Real.toNNReal s₁
  let t₂ : ℝ≥0 := Real.toNNReal s₂
  have ht₁_coe : (t₁ : ℝ) = s₁ := Real.coe_toNNReal s₁ hs₁.1.le
  have ht₂_coe : (t₂ : ℝ) = s₂ := Real.coe_toNNReal s₂ hs₂.1.le
  let f₁ : ℝ → ℝ := psiCollapseTrunc n α s₁
  let f₂ : ℝ → ℝ := psiCollapseTrunc n α s₂
  have hf₁_z : ∀ u : ℝ, (t₁ : ℝ) ≤ u → f₁ u = 0 := fun u hu ↦ by
    dsimp only [f₁]; rw [psiCollapseTrunc_def, ite_eq_right (not_lt.mpr (ht₁_coe ▸ hu))]
  have hf₂_z : ∀ u : ℝ, (t₂ : ℝ) ≤ u → f₂ u = 0 := fun u hu ↦ by
    dsimp only [f₂]; rw [psiCollapseTrunc_def, ite_eq_right (not_lt.mpr (ht₂_coe ▸ hu))]
  have hf₁_i : IntervalIntegrable (fun u ↦ f₁ u ^ 2) volume 0 (t₁ : ℝ) := by
    rw [ht₁_coe]; exact intervalIntegrable_psiCollapseTrunc_sq hn hα_lo hs₁.1.le
  have hf₂_i : IntervalIntegrable (fun u ↦ f₂ u ^ 2) volume 0 (t₂ : ℝ) := by
    rw [ht₂_coe]; exact intervalIntegrable_psiCollapseTrunc_sq hn hα_lo hs₂.1.le
  have h1_ae : I_mod t₁ =ᵐ[P] fun ω ↦ hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ)) t₁ ω := by
    simpa only [f₁, ht₁_coe] using hI_ae t₁ (Real.toNNReal_le_iff_le_coe.mpr hs₁.2)
  have h2_ae : I_mod t₂ =ᵐ[P] fun ω ↦ hW.itoIntegral (fun u _ ↦ f₂ (u : ℝ)) t₂ ω := by
    simpa only [f₂, ht₂_coe] using hI_ae t₂ (Real.toNNReal_le_iff_le_coe.mpr hs₂.2)
  have hv₁ : ∫ u in (0 : ℝ)..(t₁ : ℝ), f₁ u ^ 2 = ∫ u in (0 : ℝ)..s₁, psiCollapse n α u s₁ ^ 2 := by
    rw [ht₁_coe]; exact intervalIntegral_congr_Ioo_of_le hs₁.1.le fun _ hu ↦ by simp [f₁, hu.2]
  have hv₂ : ∫ u in (0 : ℝ)..(t₂ : ℝ), f₂ u ^ 2 = ∫ u in (0 : ℝ)..s₂, psiCollapse n α u s₂ ^ 2 := by
    rw [ht₂_coe]; exact intervalIntegral_congr_Ioo_of_le hs₂.1.le fun _ hu ↦ by simp [f₂, hu.2]
  have hmin : ∫ u in (0 : ℝ)..(min (t₁ : ℝ) (t₂ : ℝ)), f₁ u * f₂ u =
      ∫ u in (0 : ℝ)..(min s₁ s₂), psiCollapse n α u s₁ * psiCollapse n α u s₂ := by
    rw [ht₁_coe, ht₂_coe]
    exact intervalIntegral_congr_Ioo_of_le (le_min hs₁.1.le hs₂.1.le) fun _ hu ↦ by
      simp [f₁, f₂, hu.2.trans_le (min_le_left _ _), hu.2.trans_le (min_le_right _ _)]
  refine ⟨?_, ?_⟩
  · have hcon : (fun ω ↦ I_mod t₁ ω * I_mod t₂ ω) =ᵐ[P] fun ω ↦
        hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ)) t₁ ω *
          hW.itoIntegral (fun u _ ↦ f₂ (u : ℝ)) t₂ ω := by
      filter_upwards [h1_ae, h2_ae] with ω hω1 hω2; rw [hω1, hω2]
    rw [integral_congr_ae hcon, integral_mul_itoIntegral_det hW hc t₁ t₂
      (measurable_psiCollapseTrunc n α s₁) hf₁_z hf₁_i
      (measurable_psiCollapseTrunc n α s₂) hf₂_z hf₂_i, hmin]
  · have hcon : (fun ω ↦ (I_mod t₁ ω ^ 2 - ∫ u in (0 : ℝ)..s₁, psiCollapse n α u s₁ ^ 2) *
        (I_mod t₂ ω ^ 2 - ∫ u in (0 : ℝ)..s₂, psiCollapse n α u s₂ ^ 2)) =ᵐ[P] fun ω ↦
        (hW.itoIntegral (fun u _ ↦ f₁ (u : ℝ)) t₁ ω ^ 2 - ∫ u in (0 : ℝ)..(t₁ : ℝ), f₁ u ^ 2) *
        (hW.itoIntegral (fun u _ ↦ f₂ (u : ℝ)) t₂ ω ^ 2 - ∫ u in (0 : ℝ)..(t₂ : ℝ), f₂ u ^ 2) := by
      filter_upwards [h1_ae, h2_ae] with ω hω1 hω2
      rw [hω1, hω2, hv₁, hv₂]
    rw [integral_congr_ae hcon, integral_mul_sq_sub_var_itoIntegral_det hW hc t₁ t₂
      (measurable_psiCollapseTrunc n α s₁) hf₁_z hf₁_i
      (measurable_psiCollapseTrunc n α s₂) hf₂_z hf₂_i, hmin]

private lemma sup_integral_pow_four_lt_of_kernel_decay {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {g : ℝ → Ω → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) {T_r M₆ ε : ℝ}
    (hT : 0 ≤ T_r) (hM₆ : 0 < M₆) (hε : 0 < ε)
    (hg_lp6 : ∀ s ∈ Icc 0 T_r, MemLp (g s) 6 P)
    (hg_bd6 : ∀ s ∈ Icc 0 T_r, ∫ ω, |g s ω| ^ 6 ∂P ≤ M₆)
    (hK_lt : ∫ s₁ in Ioc 0 T_r, ∫ s₂ in Ioc 0 T_r, |∫ ω, g s₁ ω * g s₂ ω ∂P| <
      ε ^ 2 / (2 * (T_r ^ 6 * M₆ + 1))) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T_r → ∫ ω, (∫ s in a..b, g s ω) ^ 4 ∂P < ε := by
  intro a b ha hab hbT
  let ε' : ℝ := ε ^ 2 / (2 * (T_r ^ 6 * M₆ + 1))
  have hε' : 0 ≤ ε' := div_nonneg (sq_nonneg _) (by positivity)
  refine (sup_integral_pow_four_le_of_kernel_bound hg_meas hM₆.le hε' hg_lp6 hg_bd6 hK_lt.le
    a b ha hab hbT).trans_lt ?_
  rw [Real.sqrt_lt' hε]
  have hden : T_r ^ 6 * M₆ < 2 * (T_r ^ 6 * M₆ + 1) := by
    linarith [mul_nonneg (pow_nonneg hT 6) hM₆.le]
  calc ε' * (T_r ^ 6 * M₆)
      = ε ^ 2 * (T_r ^ 6 * M₆ / (2 * (T_r ^ 6 * M₆ + 1))) := by dsimp only [ε']; ring
    _ < ε ^ 2 * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hden)
        (sq_pos_of_pos hε)
    _ = ε ^ 2 := mul_one _

/-- Uniform $[a, b] \subseteq [0, T]$ $L^4(P)$ fluctuation decay for the centered squared
collapsed integral $n^{2\alpha + 1} (I_n(s)^2 - \int_0^s \psi_{\mathrm{collapse},n}(u, s)^2\,du)$.
-/
theorem tendsto_sup_integral_pow_four_collapseSq_sub_var {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) {T : ℝ≥0}
    (I_mod : ℕ → ℝ≥0 → Ω → ℝ)
    (hI_meas : ∀ {n : ℕ}, 0 < n → Measurable (fun q : ℝ × Ω ↦ I_mod n (Real.toNNReal q.1) q.2))
    (hI_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, I_mod n s =ᵐ[P] fun ω ↦
      hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (T : ℝ) →
      ∫ ω, (∫ s in a..b,
        ((n : ℝ) ^ (2 * α + 1) * I_mod n (Real.toNNReal s) ω ^ 2 -
          (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2)) ^ 4 ∂P < ε := by
  intro ε hε
  rcases eq_or_lt_of_le T.coe_nonneg with hT0 | hT_pos
  · refine ⟨1, fun _ _ a b ha hab hbT ↦ ?_⟩
    have rfl_ab : a = b := by linarith
    simp [rfl_ab, hε]
  · obtain ⟨M₁₂, hM₁₂, hbd12⟩ := memLp_collapseIto_two_mul_le_unif hW hc hα_lo hα_hi (k := 6)
      (by norm_num)
    obtain ⟨C_sq, _, h_sq⟩ := integral_psiCollapse_sq_le hα_lo hα_hi
    let M₆ : ℝ := 64 * (M₁₂ ^ 12 + C_sq ^ 6)
    have hM₆ : 0 < M₆ := by positivity
    obtain ⟨N, hN1, hN⟩ := tendsto_double_integral_psiCollapseInner_pow hα_lo hα_hi hT_pos
      zero_le_two (p := 2) (by norm_num) (ε ^ 2 / (2 * ((T : ℝ) ^ 6 * M₆ + 1)))
      (div_pos (sq_pos_of_pos hε) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hN1.trans hn)
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let g : ℝ → Ω → ℝ := fun s ω ↦
      (n : ℝ) ^ (2 * α + 1) * I_mod n (Real.toNNReal s) ω ^ 2 -
        (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2
    have h12_6 : ENNReal.HolderTriple 12 12 6 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have hg_lp6 : ∀ s ∈ Icc 0 (T : ℝ), MemLp (g s) 6 P := fun s hs ↦ by
      have hmem := (hbd12 hn_pos (hI_ae hn_pos) (Real.toNNReal s)
        (Real.toNNReal_le_iff_le_coe.mpr hs.2)).1
      have hsq : MemLp (fun ω ↦ (n : ℝ) ^ (2 * α + 1) * I_mod n (Real.toNNReal s) ω ^ 2) 6 P := by
        simpa only [sq] using (hmem.fun_mul (hpqr := h12_6) hmem).const_mul ((n : ℝ) ^ (2 * α + 1))
      exact hsq.sub (memLp_const _)
    have hg_bd6 : ∀ s ∈ Icc 0 (T : ℝ), ∫ ω, |g s ω| ^ 6 ∂P ≤ M₆ := fun s hs ↦ by
      obtain ⟨hmem, hle⟩ := hbd12 hn_pos (hI_ae hn_pos) (Real.toNNReal s)
        (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      let U : Ω → ℝ := fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * I_mod n (Real.toNNReal s) ω
      have hU_le : (eLpNorm U 12 P).toReal ≤ M₁₂ := by
        rw [show U = (n : ℝ) ^ (α + 1 / 2) • I_mod n (Real.toNNReal s) from rfl,
          eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_r.le _)]
        refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hn_r.le _)).trans_eq ?_
        rw [mul_comm M₁₂, ← mul_assoc, ← Real.rpow_add hn_r, add_neg_cancel, Real.rpow_zero,
          one_mul]
      have hU12_int := integral_rpow_abs_le_of_eLpNorm_le (hmem.const_mul _) (k := 6) (p := 12)
        (by norm_num) (by norm_num) hM₁₂.le hU_le
      simp_rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hU12_int
      change ∫ ω, |U ω| ^ 12 ∂P ≤ M₁₂ ^ 12 at hU12_int
      have hU_sq_eq : ∀ ω, |((n : ℝ) ^ (2 * α + 1) * I_mod n (Real.toNNReal s) ω ^ 2)| ^ 6 =
          |U ω| ^ 12 := fun ω ↦ by
        have hpow : (n : ℝ) ^ (2 * α + 1) = ((n : ℝ) ^ (α + 1 / 2)) ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_mul hn_r.le]; congr 1; ring
        dsimp only [U]
        rw [hpow, ← mul_pow, abs_of_nonneg (sq_nonneg _), ← pow_mul, show 2 * 6 = 12 by rfl,
          show (12 : ℕ) = 2 * 6 by rfl, pow_mul, pow_mul, sq_abs]
      have hdet_nn : 0 ≤ (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2 :=
        mul_nonneg (Real.rpow_nonneg hn_r.le _)
          (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _)
      have hdet_le := pow_le_pow_left₀ hdet_nn (h_sq n hn_pos s hs.1) 6
      have hsub6 (x y : ℝ) : |x - y| ^ 6 ≤ 64 * (|x| ^ 6 + |y| ^ 6) := by
        have hle' : |x - y| ≤ 2 * max |x| |y| :=
          (abs_sub x y).trans (by linarith [le_max_left |x| |y|, le_max_right |x| |y|])
        calc |x - y| ^ 6 ≤ (2 * max |x| |y|) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hle' 6
          _ = 64 * (max |x| |y|) ^ 6 := by ring
          _ ≤ 64 * (|x| ^ 6 + |y| ^ 6) := by
              rcases le_total |x| |y| with hxy | hxy
              · rw [max_eq_right hxy]; linarith [pow_nonneg (abs_nonneg x) 6]
              · rw [max_eq_left hxy]; linarith [pow_nonneg (abs_nonneg y) 6]
      have hU_pow6_int : Integrable (fun ω ↦
          |((n : ℝ) ^ (2 * α + 1) * I_mod n (Real.toNNReal s) ω ^ 2)| ^ 6) P :=
        integrable_norm_pow_six_of_memLp_cf (by
          simpa only [sq] using (hmem.fun_mul (hpqr := h12_6) hmem).const_mul _)
      have hsum_int : Integrable (fun ω ↦
          |((n : ℝ) ^ (2 * α + 1) * I_mod n (Real.toNNReal s) ω ^ 2)| ^ 6 +
          |(n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2| ^ 6) P :=
        hU_pow6_int.add (integrable_const _)
      refine (integral_mono (integrable_norm_pow_six_of_memLp_cf (hg_lp6 s hs))
        (hsum_int.const_mul 64) fun ω ↦ hsub6 _ _).trans ?_
      rw [integral_const_mul, integral_add hU_pow6_int (integrable_const _), integral_const,
        smul_eq_mul, probReal_univ, one_mul, abs_of_nonneg hdet_nn]
      simp_rw [hU_sq_eq]; dsimp only [M₆]; linarith [hU12_int, hdet_le]
    have hK_eq : ∫ s₁ in Ioc 0 (T : ℝ), ∫ s₂ in Ioc 0 (T : ℝ), |∫ ω, g s₁ ω * g s₂ ω ∂P| =
        ∫ s₁ in Ioc 0 (T : ℝ), ∫ s₂ in Ioc 0 (T : ℝ), 2 * psiCollapseInner n α s₁ s₂ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s₁ hs₁ ↦
        setIntegral_congr_fun measurableSet_Ioc fun s₂ hs₂ ↦ ?_
      have hcov := (collapseIto_cov_ae_eq_cf hW hc hn_pos hα_lo (hI_ae hn_pos) hs₁ hs₂).2
      have heq : (∫ ω, g s₁ ω * g s₂ ω ∂P) = (n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (2 * α + 1) *
          ∫ ω, (I_mod n (Real.toNNReal s₁) ω ^ 2 - ∫ u in (0 : ℝ)..s₁, psiCollapse n α u s₁ ^ 2) *
            (I_mod n (Real.toNNReal s₂) ω ^ 2 - ∫ u in (0 : ℝ)..s₂, psiCollapse n α u s₂ ^ 2)
            ∂P := by
        rw [← integral_const_mul]; congr 1 with ω; dsimp only [g]; ring
      rw [heq, hcov, show (n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (2 * α + 1) *
          (2 * (∫ u in (0 : ℝ)..(min s₁ s₂), psiCollapse n α u s₁ * psiCollapse n α u s₂) ^ 2) =
          2 * ((n : ℝ) ^ (2 * α + 1) *
            (∫ u in (0 : ℝ)..(min s₁ s₂), psiCollapse n α u s₁ * psiCollapse n α u s₂)) ^ 2 by
          ring,
        abs_mul, abs_of_nonneg zero_le_two, abs_pow, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hn_r.le _)]
      rfl
    exact sup_integral_pow_four_lt_of_kernel_decay
      ((measurable_const.mul ((hI_meas hn_pos).pow_const 2)).sub
        (measurable_const.mul ((measurable_integral_psiCollapse_sq n α).comp measurable_fst)))
      T.coe_nonneg hM₆ hε hg_lp6 hg_bd6 (hK_eq ▸ hN n hn)

/-- Uniform $[a, b] \subseteq [0, T]$ $L^4(P)$ fluctuation decay for the scaled collapsed
stochastic integral $n^{\alpha + 1/2} I_n(s)$. -/
theorem tendsto_sup_integral_pow_four_collapseLinear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) {T : ℝ≥0}
    (I_mod : ℕ → ℝ≥0 → Ω → ℝ)
    (hI_meas : ∀ {n : ℕ}, 0 < n → Measurable (fun q : ℝ × Ω ↦ I_mod n (Real.toNNReal q.1) q.2))
    (hI_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, I_mod n s =ᵐ[P] fun ω ↦
      hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (T : ℝ) →
      ∫ ω, (∫ s in a..b, (n : ℝ) ^ (α + 1 / 2) * I_mod n (Real.toNNReal s) ω) ^ 4 ∂P < ε := by
  intro ε hε
  rcases eq_or_lt_of_le T.coe_nonneg with hT0 | hT_pos
  · refine ⟨1, fun _ _ a b ha hab hbT ↦ ?_⟩
    have rfl_ab : a = b := by linarith
    simp [rfl_ab, hε]
  · obtain ⟨M₆_lin, hM₆_lin, hbd6⟩ := memLp_collapseIto_two_mul_le_unif hW hc hα_lo hα_hi (k := 3)
      (by norm_num)
    let M₆ : ℝ := M₆_lin ^ 6
    have hM₆ : 0 < M₆ := by positivity
    obtain ⟨N, hN1, hN⟩ := tendsto_double_integral_psiCollapseInner_pow hα_lo hα_hi hT_pos
      zero_le_one (p := 1) le_rfl (ε ^ 2 / (2 * ((T : ℝ) ^ 6 * M₆ + 1)))
      (div_pos (sq_pos_of_pos hε) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hN1.trans hn)
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let g : ℝ → Ω → ℝ := fun s ω ↦ (n : ℝ) ^ (α + 1 / 2) * I_mod n (Real.toNNReal s) ω
    have hg_lp6 : ∀ s ∈ Icc 0 (T : ℝ), MemLp (g s) 6 P := fun s hs ↦
      (hbd6 hn_pos (hI_ae hn_pos) (Real.toNNReal s)
        (Real.toNNReal_le_iff_le_coe.mpr hs.2)).1.const_mul _
    have hg_bd6 : ∀ s ∈ Icc 0 (T : ℝ), ∫ ω, |g s ω| ^ 6 ∂P ≤ M₆ := fun s hs ↦ by
      obtain ⟨_, hle⟩ := hbd6 hn_pos (hI_ae hn_pos) (Real.toNNReal s)
        (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      have hU_le : (eLpNorm (g s) 6 P).toReal ≤ M₆_lin := by
        rw [show g s = (n : ℝ) ^ (α + 1 / 2) • I_mod n (Real.toNNReal s) from rfl,
          eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_r.le _)]
        refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hn_r.le _)).trans_eq ?_
        rw [mul_comm M₆_lin, ← mul_assoc, ← Real.rpow_add hn_r, add_neg_cancel, Real.rpow_zero,
          one_mul]
      simpa only [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        integral_rpow_abs_le_of_eLpNorm_le (hg_lp6 s hs) (k := 3) (p := 6) (by norm_num)
          (by norm_num) hM₆_lin.le hU_le
    have hK_eq : ∫ s₁ in Ioc 0 (T : ℝ), ∫ s₂ in Ioc 0 (T : ℝ), |∫ ω, g s₁ ω * g s₂ ω ∂P| =
        ∫ s₁ in Ioc 0 (T : ℝ), ∫ s₂ in Ioc 0 (T : ℝ), 1 * psiCollapseInner n α s₁ s₂ ^ 1 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s₁ hs₁ ↦
        setIntegral_congr_fun measurableSet_Ioc fun s₂ hs₂ ↦ ?_
      have hcov := (collapseIto_cov_ae_eq_cf hW hc hn_pos hα_lo (hI_ae hn_pos) hs₁ hs₂).1
      have hpow : (n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (α + 1 / 2) = (n : ℝ) ^ (2 * α + 1) := by
        rw [← Real.rpow_add hn_r]; congr 1; ring
      have heq : (∫ ω, g s₁ ω * g s₂ ω ∂P) = (n : ℝ) ^ (2 * α + 1) *
          ∫ ω, I_mod n (Real.toNNReal s₁) ω * I_mod n (Real.toNNReal s₂) ω ∂P := by
        rw [← integral_const_mul]; congr 1 with ω; dsimp only [g]; rw [← hpow]; ring
      rw [heq, hcov, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_r.le _), one_mul, pow_one]
      rfl
    exact sup_integral_pow_four_lt_of_kernel_decay (measurable_const.mul (hI_meas hn_pos))
      T.coe_nonneg hM₆ hε hg_lp6 hg_bd6 (hK_eq ▸ hN n hn)

end

end

end Papers.arxiv_2203_02460
