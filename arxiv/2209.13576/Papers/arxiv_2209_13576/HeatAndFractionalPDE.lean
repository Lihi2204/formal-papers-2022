module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2209_13576.Convolution
public import Papers.arxiv_2209_13576.Defs
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Papers.arxiv_2209_13576.MultiDimLevitan
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Heat, Fractional Diffusion-Wave, and Biharmonic Half-Space PDE Applications

Formalization of Subsection 3.2 (Applications 3.2.1–3.2.3) of B. Chaouchi, M. Kostić, and D.
Velinov (`arXiv:2209.13576v1`): Gaussian semigroup (`3.2.1`), Pskhu fractional diffusion-wave
Green kernel (`3.2.2`), and biharmonic half-space Poisson formula (`3.2.3`).

## Main declarations

- `gaussianSemigroup`, `gaussianSemigroup_def`, `gaussianSemigroup_apply`,
  `gaussianSemigroup_eq_integral`, `gaussianSemigroup_isLevitanNCAlmostPeriodic`,
  `gaussianSemigroup_isUniformlyPoissonCStable`, `gaussianSemigroup_isUniformlyPoissonStable`,
  `gaussianSemigroup_isLevitanNAlmostPeriodic`: Gaussian semigroup invariance results.
- `pskhuGamma`, `pskhuGamma_def`, `pskhuMajorant`, `pskhuMajorant_def`,
  `integrable_pskhuMajorant`, `greenKernelConv_isLevitanNCAlmostPeriodic`,
  `greenKernelConv_isUniformlyPoissonCStable`, `greenKernelConv_isUniformlyPoissonStable`,
  `greenKernelConv_isLevitanNAlmostPeriodic`: Pskhu majorant integrability and fractional
  diffusion-wave invariance results.
- `biharmonicPoissonKernel0`, `biharmonicPoissonKernel0_def`, `biharmonicPoissonKernel1`,
  `biharmonicPoissonKernel1_def`, `biharmonicHalfSpaceSol`, `biharmonicHalfSpaceSol_def`,
  `biharmonicHalfSpaceSol_apply`, `integrable_biharmonicPoissonKernel0`,
  `integrable_biharmonicPoissonKernel1`, `biharmonicHalfSpaceSol_isLevitanNCAlmostPeriodic`,
  `biharmonicHalfSpaceSol_isUniformlyPoissonCStable`,
  `biharmonicHalfSpaceSol_isUniformlyPoissonStable`,
  `biharmonicHalfSpaceSol_isLevitanNAlmostPeriodic`: biharmonic half-space Poisson formula and
  invariance results.

## Source correspondence

- `main.tex` lines 718–787 (Subsection 3.2, items 1–3).
-/

public section

namespace Papers.arxiv_2209_13576

open Filter MeasureTheory Metric Set

/-! ### 1. Application 3.2.1: Heat Equation and Gaussian Semigroup -/

section GaussianSemigroup

/-- Gaussian semigroup `(G(t)F)(x) = (4πt)^{-n/2} ∫_{ℝ^n} exp(-|y|^2 / (4t)) F(x - y) dy`
(`main.tex:726-727`). -/
noncomputable def gaussianSemigroup {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (t : ℝ) (F : EuclideanSpace ℝ (Fin n) → X) (x : EuclideanSpace ℝ (Fin n)) : X :=
  l1Conv (fun y ↦ (TauCeti.heatKernel t y : ℂ)) F x

/-- Function-level definitional formula for `gaussianSemigroup`. -/
theorem gaussianSemigroup_def {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (t : ℝ) (F : EuclideanSpace ℝ (Fin n) → X) :
    gaussianSemigroup t F = l1Conv (fun y ↦ (TauCeti.heatKernel t y : ℂ)) F := by rfl

/-- Pointwise evaluation formula for `gaussianSemigroup`. -/
@[simp] theorem gaussianSemigroup_apply {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (t : ℝ) (F : EuclideanSpace ℝ (Fin n) → X)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianSemigroup t F x = l1Conv (fun y ↦ (TauCeti.heatKernel t y : ℂ)) F x := by rfl

/-- Explicit integral representation matching `main.tex:727`. -/
theorem gaussianSemigroup_eq_integral {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (t : ℝ) (F : EuclideanSpace ℝ (Fin n) → X)
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussianSemigroup t F x = ∫ y : EuclideanSpace ℝ (Fin n),
      (((4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * t)) : ℝ) : ℂ) •
        F (x - y) := by
  rw [gaussianSemigroup_apply, l1Conv_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]

private lemma integrable_heatKernel_complex {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ)) volume :=
  Complex.ofRealCLM.integrable_comp (TauCeti.integrable_heatKernel ht)

/-- For fixed `t > 0`, `gaussianSemigroup t` preserves boundedness and Levitan `(N, Λ', c)`-almost
periodicity (`main.tex:729-731`). -/
theorem gaussianSemigroup_isLevitanNCAlmostPeriodic {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Λ' : Set (EuclideanSpace ℝ (Fin n))} {c : ℂ}
    {t : ℝ} (ht : 0 < t) {F : EuclideanSpace ℝ (Fin n) → X}
    (hF_bdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hF_ap : IsLevitanNCAlmostPeriodic Λ' c F) :
    (∃ C : ℝ, ∀ x, ‖gaussianSemigroup t F x‖ ≤ C) ∧
      IsLevitanNCAlmostPeriodic Λ' c (gaussianSemigroup t F) := by
  rw [gaussianSemigroup_def]
  exact l1Conv_isLevitanNCAlmostPeriodic (integrable_heatKernel_complex ht) hF_bdd hF_ap

/-- For fixed `t > 0`, `gaussianSemigroup t` preserves boundedness and uniform Poisson
`(Λ', c)`-stability (`main.tex:729-731`). -/
theorem gaussianSemigroup_isUniformlyPoissonCStable {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Λ' : Set (EuclideanSpace ℝ (Fin n))} {c : ℂ}
    {t : ℝ} (ht : 0 < t) {F : EuclideanSpace ℝ (Fin n) → X}
    (hF_bdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hF_ur : IsUniformlyPoissonCStable Λ' c F) :
    (∃ C : ℝ, ∀ x, ‖gaussianSemigroup t F x‖ ≤ C) ∧
      IsUniformlyPoissonCStable Λ' c (gaussianSemigroup t F) := by
  rw [gaussianSemigroup_def]
  exact l1Conv_isUniformlyPoissonCStable (integrable_heatKernel_complex ht) hF_bdd hF_ur

/-- For fixed `t > 0`, `gaussianSemigroup t` preserves boundedness and uniform Poisson stability
(`main.tex:729-731`). -/
theorem gaussianSemigroup_isUniformlyPoissonStable {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {t : ℝ} (ht : 0 < t)
    {F : EuclideanSpace ℝ (Fin n) → X} (hF_bdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C)
    (hF_ps : IsUniformlyPoissonStable F) :
    (∃ C : ℝ, ∀ x, ‖gaussianSemigroup t F x‖ ≤ C) ∧
      IsUniformlyPoissonStable (gaussianSemigroup t F) := by
  rw [gaussianSemigroup_def]
  exact l1Conv_isUniformlyPoissonStable (integrable_heatKernel_complex ht) hF_bdd hF_ps

/-- For fixed `t > 0`, `gaussianSemigroup t` preserves boundedness, continuity, and
multi-dimensional Levitan `N`-almost periodicity. -/
theorem gaussianSemigroup_isLevitanNAlmostPeriodic {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {t : ℝ} (ht : 0 < t) {F : EuclideanSpace ℝ (Fin n) → X}
    (hF_bdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (hF_ap : IsLevitanNAlmostPeriodic F) :
    (∃ C : ℝ, ∀ x, ‖gaussianSemigroup t F x‖ ≤ C) ∧ Continuous (gaussianSemigroup t F) ∧
      IsLevitanNAlmostPeriodic (gaussianSemigroup t F) := by
  rw [gaussianSemigroup_def]
  exact l1Conv_isLevitanNAlmostPeriodic (integrable_heatKernel_complex ht) hF_bdd hF_ap

end GaussianSemigroup

/-! ### 2. Application 3.2.2: Fractional Diffusion-Wave Green Kernel (`1 < β < 2`) -/

section FractionalDiffusionWave

/-- Radial factor `γ_n(z)` in Pskhu's Green-kernel estimate (`main.tex:755`). -/
noncomputable def pskhuGamma (n : ℕ) (z : ℝ) : ℝ :=
  if n = 1 then 1 else if n = 2 then |Real.log z| else z ^ (2 - (n : ℝ))

/-- Definitional formula for `pskhuGamma`. -/
theorem pskhuGamma_def (n : ℕ) (z : ℝ) :
    pskhuGamma n z =
      if n = 1 then 1 else if n = 2 then |Real.log z| else z ^ (2 - (n : ℝ)) := by rfl

/-- Pskhu's majorant `c t^{-nβ/2} γ_n(|x| t^{-β/2}) exp(-a (|x| t^{-β/2})^{2/(2-β)})`
for the fractional diffusion-wave Green kernel (`main.tex:753-755`). -/
noncomputable def pskhuMajorant (n : ℕ) (β c a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c * t ^ (-(n : ℝ) * β / 2) * pskhuGamma n (‖x‖ * t ^ (-β / 2)) *
    Real.exp (-a * (‖x‖ * t ^ (-β / 2)) ^ (2 / (2 - β)))

/-- Definitional formula for `pskhuMajorant`. -/
theorem pskhuMajorant_def (n : ℕ) (β c a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pskhuMajorant n β c a t x =
      c * t ^ (-(n : ℝ) * β / 2) * pskhuGamma n (‖x‖ * t ^ (-β / 2)) *
        Real.exp (-a * (‖x‖ * t ^ (-β / 2)) ^ (2 / (2 - β))) := by rfl

private lemma pskhuGamma_nonneg (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ pskhuGamma n z := by
  rw [pskhuGamma_def]; split_ifs; exacts [zero_le_one, abs_nonneg _, Real.rpow_nonneg hz _]

private lemma integrable_pskhuBase {n : ℕ} (hn : 1 ≤ n) {β a : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (ha : 0 < a) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      pskhuGamma n ‖y‖ * Real.exp (-a * ‖y‖ ^ (2 / (2 - β)))) volume := by
  let γ : ℝ := 2 / (2 - β)
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ pskhuGamma n ‖y‖ * Real.exp (-a * ‖y‖ ^ γ)
  have hγ_pos : 0 < γ := div_pos zero_lt_two (sub_pos.mpr hβ2)
  have hγ_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ pskhuGamma n ‖y‖) := by
    simp only [pskhuGamma_def]; split_ifs
    · exact measurable_const
    · exact continuous_abs.measurable.comp (Real.measurable_log.comp continuous_norm.measurable)
    · exact continuous_norm.measurable.pow_const _
  have hmeas_f₀ : AEStronglyMeasurable f₀ volume :=
    (hγ_meas.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_norm.rpow_const fun _ ↦ Or.inr hγ_pos.le))).measurable).aestronglyMeasurable
  have hB : IntegrableOn f₀ (ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
    have hle_g : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f₀ y‖ ≤ pskhuGamma n ‖y‖ := by
      intro y _
      have hexp : Real.exp (-a * ‖y‖ ^ γ) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
          (Real.rpow_nonneg (norm_nonneg y) γ))
      have hnn := mul_nonneg (pskhuGamma_nonneg n (norm_nonneg y)) (Real.exp_pos (-a * ‖y‖ ^ γ)).le
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (pskhuGamma_nonneg n (norm_nonneg y)) hexp
    by_cases hn1 : n = 1
    · refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono' hmeas_f₀.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      simpa [pskhuGamma_def, hn1] using hle_g y hy
    · by_cases hn2 : n = 2
      · refine (TauCeti.integrableOn_norm_rpow_ball (s := -1)
          (by rw [finrank_euclideanSpace_fin, hn2]; norm_num)).mono' hmeas_f₀.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        refine (hle_g y hy).trans ?_
        rw [pskhuGamma_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
          ite_eq_left_iff.mpr fun h ↦ absurd hn2 h]
        rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
        · simp [← h0]
        · rw [abs_of_neg (Real.log_neg hpos (mem_ball_zero_iff.mp hy)), ← Real.log_inv,
            Real.rpow_neg_one]
          linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)]
      · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        refine (TauCeti.integrableOn_norm_rpow_ball (s := 2 - (n : ℝ))
          (by rw [finrank_euclideanSpace_fin]; linarith)).mono' hmeas_f₀.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        simpa [pskhuGamma_def, hn1, hn2] using hle_g y hy
  have hC : IntegrableOn f₀ (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ volume := by
    let m : ℕ := n + 2; let C₀ : ℝ := (m.factorial : ℝ) * (2 / a) ^ m
    have hm_lt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 1 < 2 * (m : ℝ) := by
      rw [finrank_euclideanSpace_fin]; dsimp [m]; push_cast; linarith
    refine ((TauCeti.integrable_norm_rpow_mul_rpow_neg_one_add_norm_sq volume zero_le_one
      hm_lt).const_mul C₀).integrableOn.mono' hmeas_f₀.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy1 : 1 ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy
    have hgam : pskhuGamma n ‖y‖ ≤ ‖y‖ := by
      rw [pskhuGamma_def]; split_ifs with hn1 hn2
      · exact hy1
      · rw [abs_of_nonneg (Real.log_nonneg hy1)]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ‖y‖)]
      · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith : 2 - (n : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)
    have h2γ : (2 : ℝ) ≤ γ := (le_div_iff₀ (sub_pos.mpr hβ2)).mpr (by nlinarith)
    have hu_le : (a / 2) * (1 + ‖y‖ ^ 2) ≤ a * ‖y‖ ^ γ := by
      have hsq : ‖y‖ ^ (2 : ℝ) ≤ ‖y‖ ^ γ := Real.rpow_le_rpow_of_exponent_le hy1 h2γ
      rw [Real.rpow_two] at hsq; nlinarith [show (1 : ℝ) ≤ ‖y‖ ^ 2 by nlinarith]
    have hu_pos : 0 < (a / 2) * (1 + ‖y‖ ^ 2) := by positivity
    have h3 : Real.exp (-((a / 2) * (1 + ‖y‖ ^ 2))) ≤
        (m.factorial : ℝ) / ((a / 2) * (1 + ‖y‖ ^ 2)) ^ m := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos m), inv_mul_le_iff₀ (Real.exp_pos _)]
      have hfact : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      linarith [(div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp _ hu_pos.le m)]
    have h4 : (m.factorial : ℝ) / ((a / 2) * (1 + ‖y‖ ^ 2)) ^ m =
        C₀ * (1 + ‖y‖ ^ 2) ^ (-(2 * (m : ℝ)) / 2) := by
      rw [show -(2 * (m : ℝ)) / 2 = -(m : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.rpow_natCast, mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow,
        show (a / 2)⁻¹ = 2 / a by ring]
      dsimp [C₀]; ring
    have hexp : Real.exp (-a * ‖y‖ ^ γ) ≤ C₀ * (1 + ‖y‖ ^ 2) ^ (-(2 * (m : ℝ)) / 2) := by
      rw [neg_mul a]; exact (Real.exp_le_exp.mpr (neg_le_neg hu_le)).trans (h3.trans_eq h4)
    have hnn := mul_nonneg (pskhuGamma_nonneg n (norm_nonneg y)) (Real.exp_pos (-a * ‖y‖ ^ γ)).le
    rw [Real.norm_of_nonneg hnn]
    calc f₀ y ≤ ‖y‖ * (C₀ * (1 + ‖y‖ ^ 2) ^ (-(2 * (m : ℝ)) / 2)) :=
          mul_le_mul hgam hexp (Real.exp_pos _).le (by linarith)
      _ = C₀ * (‖y‖ ^ (1 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-(2 * (m : ℝ)) / 2)) := by
          rw [Real.rpow_one]; ring
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
  exact hB.union hC

/-- Integrability of Pskhu's majorant on `ℝ^n` for `1 ≤ n`, `1 < β < 2`, `a > 0`, `t > 0`
(`main.tex:751-757`). -/
theorem integrable_pskhuMajorant {n : ℕ} (hn : 1 ≤ n) {β c a t : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (ha : 0 < a) (ht : 0 < t) :
    Integrable (pskhuMajorant n β c a t) volume := by
  have hs_pos : 0 < t ^ (-β / 2) := Real.rpow_pos_of_pos ht _
  have heq : pskhuMajorant n β c a t = fun x : EuclideanSpace ℝ (Fin n) ↦
      (c * t ^ (-(n : ℝ) * β / 2)) * (pskhuGamma n ‖t ^ (-β / 2) • x‖ *
        Real.exp (-a * ‖t ^ (-β / 2) • x‖ ^ (2 / (2 - β)))) := by
    ext x; rw [pskhuMajorant_def, norm_smul, Real.norm_of_nonneg hs_pos.le,
      mul_comm (t ^ (-β / 2)) ‖x‖, mul_assoc]
  rw [heq]; exact ((integrable_pskhuBase hn hβ1 hβ2 ha).comp_smul hs_pos.ne').const_mul _

private lemma integrable_of_bound_pskhu {n : ℕ} (hn : 1 ≤ n) {β c a t : ℝ} (hβ1 : 1 < β)
    (hβ2 : β < 2) (ha : 0 < a) (ht : 0 < t) {G : EuclideanSpace ℝ (Fin n) → ℂ}
    (hG_meas : AEStronglyMeasurable G volume)
    (hG_le : ∀ᵐ ξ ∂volume, ‖G ξ‖ ≤ pskhuMajorant n β c a t ξ) : Integrable G volume :=
  (integrable_pskhuMajorant hn hβ1 hβ2 ha ht).mono' hG_meas hG_le

/-- Fractional diffusion-wave convolution `l1Conv G u₀` preserves boundedness and Levitan
`(N, Λ', c')`-almost periodicity whenever `G` satisfies Pskhu's bound (`main.tex:748-757`). -/
theorem greenKernelConv_isLevitanNCAlmostPeriodic {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (hn : 1 ≤ n) {β c a t : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (ha : 0 < a) (ht : 0 < t) {Λ' : Set (EuclideanSpace ℝ (Fin n))} {c' : ℂ}
    {G : EuclideanSpace ℝ (Fin n) → ℂ} (hG_meas : AEStronglyMeasurable G volume)
    (hG_le : ∀ᵐ ξ ∂volume, ‖G ξ‖ ≤ pskhuMajorant n β c a t ξ)
    {u₀ : EuclideanSpace ℝ (Fin n) → X} (hu₀_bdd : ∃ C : ℝ, ∀ x, ‖u₀ x‖ ≤ C)
    (hu₀_ap : IsLevitanNCAlmostPeriodic Λ' c' u₀) :
    (∃ C : ℝ, ∀ x, ‖l1Conv G u₀ x‖ ≤ C) ∧ IsLevitanNCAlmostPeriodic Λ' c' (l1Conv G u₀) :=
  l1Conv_isLevitanNCAlmostPeriodic
    (integrable_of_bound_pskhu hn hβ1 hβ2 ha ht hG_meas hG_le) hu₀_bdd hu₀_ap

/-- Fractional diffusion-wave convolution `l1Conv G u₀` preserves boundedness and uniform Poisson
`(Λ', c')`-stability whenever `G` satisfies Pskhu's bound (`main.tex:748-757`). -/
theorem greenKernelConv_isUniformlyPoissonCStable {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (hn : 1 ≤ n) {β c a t : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (ha : 0 < a) (ht : 0 < t) {Λ' : Set (EuclideanSpace ℝ (Fin n))} {c' : ℂ}
    {G : EuclideanSpace ℝ (Fin n) → ℂ} (hG_meas : AEStronglyMeasurable G volume)
    (hG_le : ∀ᵐ ξ ∂volume, ‖G ξ‖ ≤ pskhuMajorant n β c a t ξ)
    {u₀ : EuclideanSpace ℝ (Fin n) → X} (hu₀_bdd : ∃ C : ℝ, ∀ x, ‖u₀ x‖ ≤ C)
    (hu₀_ur : IsUniformlyPoissonCStable Λ' c' u₀) :
    (∃ C : ℝ, ∀ x, ‖l1Conv G u₀ x‖ ≤ C) ∧ IsUniformlyPoissonCStable Λ' c' (l1Conv G u₀) :=
  l1Conv_isUniformlyPoissonCStable
    (integrable_of_bound_pskhu hn hβ1 hβ2 ha ht hG_meas hG_le) hu₀_bdd hu₀_ur

/-- Fractional diffusion-wave convolution `l1Conv G u₀` preserves boundedness and uniform Poisson
stability whenever `G` satisfies Pskhu's bound (`main.tex:748-757`). -/
theorem greenKernelConv_isUniformlyPoissonStable {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (hn : 1 ≤ n) {β c a t : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (ha : 0 < a) (ht : 0 < t) {G : EuclideanSpace ℝ (Fin n) → ℂ}
    (hG_meas : AEStronglyMeasurable G volume)
    (hG_le : ∀ᵐ ξ ∂volume, ‖G ξ‖ ≤ pskhuMajorant n β c a t ξ)
    {u₀ : EuclideanSpace ℝ (Fin n) → X} (hu₀_bdd : ∃ C : ℝ, ∀ x, ‖u₀ x‖ ≤ C)
    (hu₀_ps : IsUniformlyPoissonStable u₀) :
    (∃ C : ℝ, ∀ x, ‖l1Conv G u₀ x‖ ≤ C) ∧ IsUniformlyPoissonStable (l1Conv G u₀) :=
  l1Conv_isUniformlyPoissonStable
    (integrable_of_bound_pskhu hn hβ1 hβ2 ha ht hG_meas hG_le) hu₀_bdd hu₀_ps

/-- Fractional diffusion-wave convolution `l1Conv G u₀` preserves boundedness, continuity, and
Levitan `N`-almost periodicity whenever `G` satisfies Pskhu's bound (`main.tex:748-757`). -/
theorem greenKernelConv_isLevitanNAlmostPeriodic {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hn : 1 ≤ n) {β c a t : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (ha : 0 < a) (ht : 0 < t) {G : EuclideanSpace ℝ (Fin n) → ℂ}
    (hG_meas : AEStronglyMeasurable G volume)
    (hG_le : ∀ᵐ ξ ∂volume, ‖G ξ‖ ≤ pskhuMajorant n β c a t ξ)
    {u₀ : EuclideanSpace ℝ (Fin n) → X} (hu₀_bdd : ∃ C : ℝ, ∀ x, ‖u₀ x‖ ≤ C)
    (hu₀_ap : IsLevitanNAlmostPeriodic u₀) :
    (∃ C : ℝ, ∀ x, ‖l1Conv G u₀ x‖ ≤ C) ∧ Continuous (l1Conv G u₀) ∧
      IsLevitanNAlmostPeriodic (l1Conv G u₀) :=
  l1Conv_isLevitanNAlmostPeriodic
    (integrable_of_bound_pskhu hn hβ1 hβ2 ha ht hG_meas hG_le) hu₀_bdd hu₀_ap

end FractionalDiffusionWave

/-! ### 3. Application 3.2.3: Biharmonic Half-Space Poisson Formula -/

section BiharmonicHalfSpace

/-- First Poisson kernel `2 Γ((n+3)/2) π^{-(n+1)/2} y^3 (‖ξ‖^2 + y^2)^{-(n+3)/2}` for the
biharmonic Cauchy problem in `ℝ^n × (0, ∞)` (`main.tex:782`). -/
noncomputable def biharmonicPoissonKernel0 (n : ℕ) (y : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.Gamma (((n : ℝ) + 3) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * y ^ 3 *
    (‖ξ‖ ^ 2 + y ^ 2) ^ (-((n : ℝ) + 3) / 2) : ℝ) : ℂ)

/-- Definitional formula for `biharmonicPoissonKernel0`. -/
theorem biharmonicPoissonKernel0_def (n : ℕ) (y : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    biharmonicPoissonKernel0 n y ξ =
      ((2 * Real.Gamma (((n : ℝ) + 3) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * y ^ 3 *
        (‖ξ‖ ^ 2 + y ^ 2) ^ (-((n : ℝ) + 3) / 2) : ℝ) : ℂ) := by rfl

/-- Second Poisson kernel `Γ((n+1)/2) π^{-(n+1)/2} y^2 (‖ξ‖^2 + y^2)^{-(n+1)/2}` for the
biharmonic Cauchy problem in `ℝ^n × (0, ∞)` (`main.tex:782`). -/
noncomputable def biharmonicPoissonKernel1 (n : ℕ) (y : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * y ^ 2 *
    (‖ξ‖ ^ 2 + y ^ 2) ^ (-((n : ℝ) + 1) / 2) : ℝ) : ℂ)

/-- Definitional formula for `biharmonicPoissonKernel1`. -/
theorem biharmonicPoissonKernel1_def (n : ℕ) (y : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    biharmonicPoissonKernel1 n y ξ =
      ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * y ^ 2 *
        (‖ξ‖ ^ 2 + y ^ 2) ^ (-((n : ℝ) + 1) / 2) : ℝ) : ℂ) := by rfl

/-- Biharmonic half-space Poisson solution `u(x, y)` (`main.tex:781-783`). -/
noncomputable def biharmonicHalfSpaceSol {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (g₀ g₁ : EuclideanSpace ℝ (Fin n) → X)
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : X :=
  l1Conv (biharmonicPoissonKernel0 n y) g₀ x + l1Conv (biharmonicPoissonKernel1 n y) g₁ x

/-- Function-level definitional formula for `biharmonicHalfSpaceSol`. -/
theorem biharmonicHalfSpaceSol_def {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g₀ g₁ : EuclideanSpace ℝ (Fin n) → X) :
    biharmonicHalfSpaceSol g₀ g₁ = fun x y ↦
      l1Conv (biharmonicPoissonKernel0 n y) g₀ x +
        l1Conv (biharmonicPoissonKernel1 n y) g₁ x := by rfl

/-- Pointwise evaluation formula for `biharmonicHalfSpaceSol`. -/
@[simp] theorem biharmonicHalfSpaceSol_apply {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (g₀ g₁ : EuclideanSpace ℝ (Fin n) → X)
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    biharmonicHalfSpaceSol g₀ g₁ x y =
      l1Conv (biharmonicPoissonKernel0 n y) g₀ x +
        l1Conv (biharmonicPoissonKernel1 n y) g₁ x := by rfl

private lemma integrable_biharmonicKernel_aux {n : ℕ} {r y C : ℝ} (hy : 0 < y)
    (hr : (n : ℝ) < r) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((C * (‖ξ‖ ^ 2 + y ^ 2) ^ (-r / 2) : ℝ) : ℂ)) volume := by
  have hr' : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < r := by
    rwa [finrank_euclideanSpace_fin]
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((C * (‖ξ‖ ^ 2 + y ^ 2) ^ (-r / 2) : ℝ) : ℂ)) =
      fun ξ ↦ Complex.ofRealCLM (C * (y ^ 2 + ‖ξ‖ ^ 2) ^ (-r / 2)) := by
    ext ξ; rw [add_comm (‖ξ‖ ^ 2) (y ^ 2)]; rfl
  rw [heq]
  exact Complex.ofRealCLM.integrable_comp
    ((TauCeti.integrable_rpow_neg_sq_add_norm_sq volume hy.ne' hr').const_mul C)

/-- Integrability of `biharmonicPoissonKernel0 n y` on `ℝ^n` for `y > 0`. -/
theorem integrable_biharmonicPoissonKernel0 {n : ℕ} {y : ℝ} (hy : 0 < y) :
    Integrable (biharmonicPoissonKernel0 n y) volume := by
  have heq : biharmonicPoissonKernel0 n y = fun ξ ↦
      (((2 * Real.Gamma (((n : ℝ) + 3) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * y ^ 3) *
        (‖ξ‖ ^ 2 + y ^ 2) ^ (-((n : ℝ) + 3) / 2) : ℝ) : ℂ) := by
    ext ξ; rw [biharmonicPoissonKernel0_def]
  rw [heq]; exact integrable_biharmonicKernel_aux hy (by linarith)

/-- Integrability of `biharmonicPoissonKernel1 n y` on `ℝ^n` for `y > 0`. -/
theorem integrable_biharmonicPoissonKernel1 {n : ℕ} {y : ℝ} (hy : 0 < y) :
    Integrable (biharmonicPoissonKernel1 n y) volume := by
  have heq : biharmonicPoissonKernel1 n y = fun ξ ↦
      (((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * y ^ 2) *
        (‖ξ‖ ^ 2 + y ^ 2) ^ (-((n : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    ext ξ; rw [biharmonicPoissonKernel1_def]
  rw [heq]; exact integrable_biharmonicKernel_aux hy (by linarith)

private lemma l1Conv_add_shift_setup {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {h₀ h₁ : EuclideanSpace ℝ (Fin n) → ℂ} (hh₀ : Integrable h₀ volume)
    (hh₁ : Integrable h₁ volume) (c : ℂ) {g₀ g₁ : EuclideanSpace ℝ (Fin n) → X}
    (hg₀_bdd : ∃ C : ℝ, ∀ x, ‖g₀ x‖ ≤ C) (hg₁_bdd : ∃ C : ℝ, ∀ x, ‖g₁ x‖ ≤ C)
    (hg₀_cont : Continuous g₀) (hg₁_cont : Continuous g₁)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ τ : EuclideanSpace ℝ (Fin n),
      (∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) N,
        ‖(g₀ (w + τ), g₁ (w + τ)) - c • (g₀ w, g₁ w)‖ ≤ δ) →
      ∀ t ∈ K, ‖(l1Conv h₀ g₀ (t + τ) + l1Conv h₁ g₁ (t + τ)) -
        c • (l1Conv h₀ g₀ t + l1Conv h₁ g₁ t)‖ ≤ ε := by
  have hcb : ∀ {g : EuclideanSpace ℝ (Fin n) → X}, (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
      ∃ C : ℝ, ∀ x, ‖(c • g) x‖ ≤ C := fun {g} ⟨B, hB⟩ ↦ ⟨‖c‖ * max B 0, fun x ↦ by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left ((hB x).trans (le_max_left _ _)) (norm_nonneg _)⟩
  rcases exists_ball_shift_bound_l1Conv hh₀ hg₀_bdd hg₀_cont (hcb hg₀_bdd)
    (continuous_const.smul hg₀_cont) hcK (half_pos hε) with ⟨N₀, hN₀, δ₀, hδ₀, hsh₀⟩
  rcases exists_ball_shift_bound_l1Conv hh₁ hg₁_bdd hg₁_cont (hcb hg₁_bdd)
    (continuous_const.smul hg₁_cont) hcK (half_pos hε) with ⟨N₁, hN₁, δ₁, hδ₁, hsh₁⟩
  refine ⟨max N₀ N₁, lt_of_lt_of_le hN₀ (le_max_left _ _), min δ₀ δ₁, lt_min hδ₀ hδ₁,
    fun τ hτ t ht ↦ ?_⟩
  have h0 := hsh₀ τ (fun w hw ↦ ((le_max_left _ _).trans
    (hτ w (closedBall_subset_closedBall (le_max_left _ _) hw))).trans (min_le_left _ _)) t ht
  have h1 := hsh₁ τ (fun w hw ↦ ((le_max_right _ _).trans
    (hτ w (closedBall_subset_closedBall (le_max_right _ _) hw))).trans (min_le_right _ _)) t ht
  rw [l1Conv_smul_right, Pi.smul_apply] at h0 h1; rw [smul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)

/-- For fixed `y > 0`, `biharmonicHalfSpaceSol g₀ g₁ · y` is bounded and Levitan
`(N, Λ', c)`-almost periodic when `(g₀, g₁)` is bounded and Levitan `(N, Λ', c)`-almost periodic
(`main.tex:784-786`). -/
theorem biharmonicHalfSpaceSol_isLevitanNCAlmostPeriodic {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Λ' : Set (EuclideanSpace ℝ (Fin n))} {c : ℂ} {y : ℝ} (hy : 0 < y)
    {g₀ g₁ : EuclideanSpace ℝ (Fin n) → X} (hg₀_bdd : ∃ C : ℝ, ∀ x, ‖g₀ x‖ ≤ C)
    (hg₁_bdd : ∃ C : ℝ, ∀ x, ‖g₁ x‖ ≤ C)
    (hg_ap : IsLevitanNCAlmostPeriodic Λ' c (fun x ↦ (g₀ x, g₁ x))) :
    (∃ C : ℝ, ∀ x, ‖biharmonicHalfSpaceSol g₀ g₁ x y‖ ≤ C) ∧
      IsLevitanNCAlmostPeriodic Λ' c (fun x ↦ biharmonicHalfSpaceSol g₀ g₁ x y) := by
  have hh₀ := integrable_biharmonicPoissonKernel0 (n := n) hy
  have hh₁ := integrable_biharmonicPoissonKernel1 (n := n) hy
  rcases isLevitanNCAlmostPeriodic_iff.mp hg_ap with ⟨hg_cont, hAP⟩
  have hg₀_c := continuous_fst.comp hg_cont; have hg₁_c := continuous_snd.comp hg_cont
  rcases bdd_l1Conv hh₀ hg₀_bdd hg₀_c with ⟨C₀, hC₀⟩
  rcases bdd_l1Conv hh₁ hg₁_bdd hg₁_c with ⟨C₁, hC₁⟩
  refine ⟨⟨C₀ + C₁, fun x ↦ (norm_add_le _ _).trans (add_le_add (hC₀ x) (hC₁ x))⟩,
    isLevitanNCAlmostPeriodic_iff.mpr ⟨(continuous_l1Conv hh₀ hg₀_bdd hg₀_c).add
      (continuous_l1Conv hh₁ hg₁_bdd hg₁_c), fun ε hε K hcK _ ↦ ?_⟩⟩
  rcases l1Conv_add_shift_setup hh₀ hh₁ c hg₀_bdd hg₁_bdd hg₀_c hg₁_c hcK hε with
    ⟨N, hN, δ, hδ, hsh⟩
  rcases hAP δ hδ (closedBall 0 N) (isCompact_closedBall 0 N) ⟨0, mem_closedBall_self hN.le⟩ with
    ⟨l, hl, hτ⟩
  exact ⟨l, hl, fun t₀ ht₀ ↦ let ⟨τ, hτm, hb⟩ := hτ t₀ ht₀; ⟨τ, hτm, hsh τ hb⟩⟩

/-- For fixed `y > 0`, `biharmonicHalfSpaceSol g₀ g₁ · y` is bounded and uniformly Poisson
`(Λ', c)`-stable when `(g₀, g₁)` is bounded and uniformly Poisson `(Λ', c)`-stable
(`main.tex:784-786`). -/
theorem biharmonicHalfSpaceSol_isUniformlyPoissonCStable {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Λ' : Set (EuclideanSpace ℝ (Fin n))} {c : ℂ} {y : ℝ} (hy : 0 < y)
    {g₀ g₁ : EuclideanSpace ℝ (Fin n) → X} (hg₀_bdd : ∃ C : ℝ, ∀ x, ‖g₀ x‖ ≤ C)
    (hg₁_bdd : ∃ C : ℝ, ∀ x, ‖g₁ x‖ ≤ C)
    (hg_ps : IsUniformlyPoissonCStable Λ' c (fun x ↦ (g₀ x, g₁ x))) :
    (∃ C : ℝ, ∀ x, ‖biharmonicHalfSpaceSol g₀ g₁ x y‖ ≤ C) ∧
      IsUniformlyPoissonCStable Λ' c (fun x ↦ biharmonicHalfSpaceSol g₀ g₁ x y) := by
  have hh₀ := integrable_biharmonicPoissonKernel0 (n := n) hy
  have hh₁ := integrable_biharmonicPoissonKernel1 (n := n) hy
  rcases isUniformlyPoissonCStable_iff_exists_seq.mp hg_ps with
    ⟨hg_cont, τ, hτm, hτn, hconv⟩
  have hg₀_c := continuous_fst.comp hg_cont; have hg₁_c := continuous_snd.comp hg_cont
  rcases bdd_l1Conv hh₀ hg₀_bdd hg₀_c with ⟨C₀, hC₀⟩
  rcases bdd_l1Conv hh₁ hg₁_bdd hg₁_c with ⟨C₁, hC₁⟩
  refine ⟨⟨C₀ + C₁, fun x ↦ (norm_add_le _ _).trans (add_le_add (hC₀ x) (hC₁ x))⟩,
    isUniformlyPoissonCStable_iff_exists_seq.mpr ⟨(continuous_l1Conv hh₀ hg₀_bdd hg₀_c).add
      (continuous_l1Conv hh₁ hg₁_bdd hg₁_c), τ, hτm, hτn, fun K hcK ε hε ↦ ?_⟩⟩
  rcases l1Conv_add_shift_setup hh₀ hh₁ c hg₀_bdd hg₁_bdd hg₀_c hg₁_c hcK hε with
    ⟨N, _, δ, hδ, hsh⟩
  rcases hconv (closedBall 0 N) (isCompact_closedBall 0 N) δ hδ with ⟨k₀, hk₀⟩
  exact ⟨k₀, fun k hk ↦ hsh (τ k) (hk₀ k hk)⟩

/-- For fixed `y > 0`, `biharmonicHalfSpaceSol g₀ g₁ · y` preserves boundedness and classical
uniform Poisson stability when `(g₀, g₁)` is bounded and uniformly Poisson stable. -/
theorem biharmonicHalfSpaceSol_isUniformlyPoissonStable {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {y : ℝ} (hy : 0 < y)
    {g₀ g₁ : EuclideanSpace ℝ (Fin n) → X} (hg₀_bdd : ∃ C : ℝ, ∀ x, ‖g₀ x‖ ≤ C)
    (hg₁_bdd : ∃ C : ℝ, ∀ x, ‖g₁ x‖ ≤ C)
    (hg_ps : IsUniformlyPoissonStable (fun x ↦ (g₀ x, g₁ x))) :
    (∃ C : ℝ, ∀ x, ‖biharmonicHalfSpaceSol g₀ g₁ x y‖ ≤ C) ∧
      IsUniformlyPoissonStable (fun x ↦ biharmonicHalfSpaceSol g₀ g₁ x y) := by
  rcases biharmonicHalfSpaceSol_isUniformlyPoissonCStable hy hg₀_bdd hg₁_bdd
    (isUniformlyPoissonCStable_univ_one_iff.mpr hg_ps) with ⟨hbdd, hps⟩
  exact ⟨hbdd, isUniformlyPoissonCStable_univ_one_iff.mp hps⟩

/-- For fixed `y > 0`, `biharmonicHalfSpaceSol g₀ g₁ · y` preserves boundedness, continuity, and
multi-dimensional Levitan `N`-almost periodicity when `g₀` and `g₁` are bounded and Levitan
`N`-almost periodic. -/
theorem biharmonicHalfSpaceSol_isLevitanNAlmostPeriodic {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {y : ℝ} (hy : 0 < y)
    {g₀ g₁ : EuclideanSpace ℝ (Fin n) → X} (hg₀_bdd : ∃ C : ℝ, ∀ x, ‖g₀ x‖ ≤ C)
    (hg₁_bdd : ∃ C : ℝ, ∀ x, ‖g₁ x‖ ≤ C) (hg₀_ap : IsLevitanNAlmostPeriodic g₀)
    (hg₁_ap : IsLevitanNAlmostPeriodic g₁) :
    (∃ C : ℝ, ∀ x, ‖biharmonicHalfSpaceSol g₀ g₁ x y‖ ≤ C) ∧
      Continuous (fun x ↦ biharmonicHalfSpaceSol g₀ g₁ x y) ∧
      IsLevitanNAlmostPeriodic (fun x ↦ biharmonicHalfSpaceSol g₀ g₁ x y) := by
  rcases l1Conv_isLevitanNAlmostPeriodic (integrable_biharmonicPoissonKernel0 (n := n) hy)
    hg₀_bdd hg₀_ap with ⟨⟨C₀, hC₀⟩, hcont₀, hap₀⟩
  rcases l1Conv_isLevitanNAlmostPeriodic (integrable_biharmonicPoissonKernel1 (n := n) hy)
    hg₁_bdd hg₁_ap with ⟨⟨C₁, hC₁⟩, hcont₁, hap₁⟩
  have heq : (fun x ↦ biharmonicHalfSpaceSol g₀ g₁ x y) =
      l1Conv (biharmonicPoissonKernel0 n y) g₀ + l1Conv (biharmonicPoissonKernel1 n y) g₁ := rfl
  rw [heq]
  exact ⟨⟨C₀ + C₁, fun x ↦ (norm_add_le _ _).trans (add_le_add (hC₀ x) (hC₁ x))⟩,
    hcont₀.add hcont₁, hap₀.add hap₁⟩

end BiharmonicHalfSpace

end Papers.arxiv_2209_13576
