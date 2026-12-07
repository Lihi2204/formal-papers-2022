module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2201_09411.MorozovDiscrepancy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2201_09411.MorozovLogarithmicRates
import Papers.arxiv_2201_09411.RegularizationRates

/-!
# Section 2.3 Theorem 3: Repaired Stochastic Morozov Rates

Proves the sharp repaired stochastic mean-square error (MSE) and stopping-time bounds for
Theorem 3 (Eqs. (33)–(34), `arXiv:2201.09411v1`, `ChenZhang.tex`) under both
the deterministic-mean Morozov rule `χ₁` (`stoppingTimeMean`) and the stochastic-MSE Morozov
rule `χ₂` (`stoppingTimeMSE`), for both Hölder (`holderIndex p`, `p > 0`) and logarithmic
(`concaveLogIndex μ`, `μ > 0`) source conditions.

As established in `MorozovStochasticRefutations.lean`, the literal statement of Theorem 3 fails
when `f(t)` decays only like `φ(1 / t)` without noise-level scaling (since `t*₁` grows only
logarithmically on single-mode data while `t*₂` overshoots). When `f` is scaled by the noise
level `δ` (`auxSupNorm f ≤ C_f * δ ^ (2p / (2p + 1))` for Hölder sources, or
`auxSupNorm f ≤ C_f * (log δ⁻¹) ^ (-μ)` for logarithmic sources; together with
`auxSupNorm f ≤ c_f * δ` with `(c_f ^ 2 / 2) * ∑' j, q j < (τ - 1) / 2` for `χ₂`), both `χ₁`
and `χ₂` achieve the optimal stopping-time and MSE convergence rates.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

section RepairedPosterioriRates

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- General deterministic Showalter Hölder bias-plus-noise error bound from arbitrary residual
and stopping-time upper bounds (Eqs. (35)–(45), lines 463–513). -/
theorem norm_showalterMean_sub_sq_le_holder_of_bounds
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {p ρ c₂ C_t : ℝ} (hp : 0 < p) (hc₂ : 0 ≤ c₂) (hCt : 0 ≤ C_t)
    (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ) :
    ∃ C > 0, ∀ {yδ : Y} {δ t : ℝ}, 0 < δ → 0 ≤ t → ‖yδ - y‖ ≤ δ →
      ‖A (showalterMean A x₀ yδ t) - yδ‖ ≤ c₂ * δ →
      t ≤ C_t * δ ^ (-2 / (2 * p + 1)) →
      ‖showalterMean A x₀ yδ t - x_dag‖ ^ 2 ≤ C * δ ^ (4 * p / (2 * p + 1)) := by
  obtain ⟨w, hw_norm, hxw⟩ := (hasSourceCondition_def _ _ _ _ _).mp hsrc
  have hρ_nn : 0 ≤ ρ := (norm_nonneg w).trans hw_norm
  have h2p1_pos : 0 < 2 * p + 1 := by linarith
  refine ⟨2 * ((c₂ + 1) ^ (4 * p / (2 * p + 1)) * ρ ^ (2 / (2 * p + 1)) +
      vainikkoConst ^ 2 * C_t) + 1, by positivity, fun {yδ δ t} hδ ht hyδ hres ht_ub ↦ ?_⟩
  let z : X := NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)
  have hAz_le := norm_apply_exp_neg_smul_gramOp_le_of_res_le hy ht hyδ hres
  have hz_mem : z ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u₀ hu₀
    have h_perp : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ :=
      hxw ▸ cfc_indexZeroExt_mem_ker_perp A (isIndexFunction_holderIndex hp) w
    dsimp only [z]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_exp_smul A.isSelfAdjoint_gramOp (-t)).star_eq,
      exp_smul_ker_eq_self A.isSelfAdjoint_gramOp
        (LinearMap.mem_ker.mp (A.ker_gramOp.symm ▸ hu₀)) (-t)]
    exact (Submodule.mem_orthogonal _ _).mp h_perp u₀ hu₀
  let a : ℕ → ℝ := fun j ↦ Real.exp (-(lam j) ^ 2 * t) * ⟪w, (u j : X)⟫_ℝ
  have hz_terms : ∀ j, ⟪z, (u j : X)⟫_ℝ ^ 2 = ((lam j) ^ 2) ^ (2 * p) * (a j) ^ 2 := fun j ↦ by
    dsimp only [z, a]
    rw [hxw, exp_smul_gramOp_cfc_inner_u hA (isIndexFunction_holderIndex hp) t w j,
      holderIndex_of_pos p (sq_pos_of_pos (hA.lam_pos j)), mul_pow, mul_pow,
      ← Real.rpow_natCast (((lam j) ^ 2) ^ p) 2, ← Real.rpow_mul (sq_nonneg _),
      show p * ((2 : ℕ) : ℝ) = 2 * p by ring]
    ring
  have hAz_terms : ∀ j, (lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2 =
      ((lam j) ^ 2) ^ (2 * p + 1) * (a j) ^ 2 := fun j ↦ by
    rw [hz_terms j, Real.rpow_add (sq_pos_of_pos (hA.lam_pos j)), Real.rpow_one]; ring
  obtain ⟨hw_sum, hw_tsum'⟩ := summable_tsum_inner_u_sq_le A u w
  have ha_le_w : ∀ j, (a j) ^ 2 ≤ ⟪w, (u j : X)⟫_ℝ ^ 2 := fun j ↦
    (mul_pow _ _ 2).trans_le (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [ht]))))
  have ha_sum : Summable (fun j ↦ (a j) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha_le_w hw_sum
  have ha_tsum : (∑' j, (a j) ^ 2) ≤ ρ ^ 2 :=
    (Summable.tsum_le_tsum ha_le_w ha_sum hw_sum).trans
      (hw_tsum'.trans (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2))
  set S₁ : ℝ := ‖A z‖ ^ 2
  set S₂ : ℝ := ∑' j, (a j) ^ 2
  have hz_sq_le : ‖z‖ ^ 2 ≤ S₁ ^ (2 * p / (2 * p + 1)) * S₂ ^ (1 / (2 * p + 1)) := by
    rw [← tsum_inner_u_sq_of_mem_ker_perp u hz_mem]
    have hsum_z := summable_inner_u_sq_of_mem_ker_perp u hz_mem
    have hsum_Az := summable_norm_apply_sq hA z
    have hzero_case : (∀ j, a j = 0) → (∑' j, ⟪z, (u j : X)⟫_ℝ ^ 2) ≤
        S₁ ^ (2 * p / (2 * p + 1)) * S₂ ^ (1 / (2 * p + 1)) := fun ha0 ↦ by
      simp_rw [hz_terms, ha0, zero_pow two_ne_zero, mul_zero, tsum_zero]
      exact mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _)
    rcases (sq_nonneg ‖A z‖).eq_or_lt with hS1 | hS1_pos
    · refine hzero_case fun j ↦ ?_
      have hterm0 : (lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2 = 0 :=
        le_antisymm (by
          have hle := hsum_Az.le_tsum j fun _ _ ↦ by positivity
          rwa [tsum_norm_apply_sq hA z, ← hS1] at hle) (by positivity)
      rw [hAz_terms j, mul_eq_zero] at hterm0
      exact sq_eq_zero_iff.mp (hterm0.resolve_left
        (Real.rpow_pos_of_pos (sq_pos_of_pos (hA.lam_pos j)) _).ne')
    rcases (tsum_nonneg (fun j ↦ sq_nonneg (a j))).eq_or_lt with hS2 | hS2_pos
    · exact hzero_case fun j ↦ sq_eq_zero_iff.mp (le_antisymm
        ((ha_sum.le_tsum j fun _ _ ↦ sq_nonneg _).trans_eq hS2.symm) (sq_nonneg _))
    have hsum1 : 2 * p / (2 * p + 1) + 1 / (2 * p + 1) = 1 := by field_simp [h2p1_pos.ne']
    set D : ℝ := S₁ ^ (2 * p / (2 * p + 1)) * S₂ ^ (1 / (2 * p + 1))
    have hD_pos : 0 < D :=
      mul_pos (Real.rpow_pos_of_pos hS1_pos _) (Real.rpow_pos_of_pos hS2_pos _)
    have hpt : ∀ j : ℕ, ⟪z, (u j : X)⟫_ℝ ^ 2 / D ≤
        (2 * p / (2 * p + 1)) * ((lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2 / S₁) +
          (1 / (2 * p + 1)) * ((a j) ^ 2 / S₂) := fun j ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
        (p₁ := ((lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2) / S₁) (p₂ := (a j) ^ 2 / S₂)
        (div_nonneg (by positivity) hS1_pos.le) (div_nonneg (sq_nonneg _) hS2_pos.le) hsum1
      have hlam_pos := sq_pos_of_pos (hA.lam_pos j)
      have ha_eq : (((lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2) / S₁) ^ (2 * p / (2 * p + 1)) *
          ((a j) ^ 2 / S₂) ^ (1 / (2 * p + 1)) = ⟪z, (u j : X)⟫_ℝ ^ 2 / D := by
        rw [hAz_terms j, Real.div_rpow (by positivity) hS1_pos.le,
          Real.div_rpow (sq_nonneg _) hS2_pos.le,
          Real.mul_rpow (Real.rpow_nonneg hlam_pos.le _) (sq_nonneg _),
          ← Real.rpow_mul hlam_pos.le,
          show (2 * p + 1) * (2 * p / (2 * p + 1)) = 2 * p by field_simp [h2p1_pos.ne'],
          hz_terms j]
        have heq_a : ((a j) ^ 2) ^ (2 * p / (2 * p + 1)) * ((a j) ^ 2) ^ (1 / (2 * p + 1)) =
            (a j) ^ 2 := by
          rw [← Real.rpow_add' (sq_nonneg _) (by positivity), hsum1, Real.rpow_one]
        conv_rhs => dsimp only [D]; rw [← heq_a]
        ring
      exact ha_eq ▸ hgm
    have h1 : Summable fun j ↦
        (2 * p / (2 * p + 1)) * ((lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2 / S₁) :=
      (hsum_Az.div_const S₁).mul_left _
    have h2 : Summable fun j ↦ (1 / (2 * p + 1)) * ((a j) ^ 2 / S₂) :=
      (ha_sum.div_const S₂).mul_left _
    refine (div_le_one hD_pos).mp ?_
    rw [← tsum_div_const]
    refine (Summable.tsum_le_tsum hpt (hsum_z.div_const D) (h1.add h2)).trans_eq ?_
    rw [Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const,
      tsum_norm_apply_sq hA z, div_self hS1_pos.ne', div_self hS2_pos.ne', mul_one, mul_one, hsum1]
  have hS1_le : S₁ ^ (2 * p / (2 * p + 1)) ≤
      (c₂ + 1) ^ (4 * p / (2 * p + 1)) * δ ^ (4 * p / (2 * p + 1)) := by
    refine (Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hAz_le 2)
      (by positivity : 0 ≤ 2 * p / (2 * p + 1))).trans_eq ?_
    rw [← Real.rpow_natCast ((c₂ + 1) * δ) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (2 * p / (2 * p + 1)) = 4 * p / (2 * p + 1) by ring,
      Real.mul_rpow (by positivity) hδ.le]
  have hS2_le : S₂ ^ (1 / (2 * p + 1)) ≤ ρ ^ (2 / (2 * p + 1)) := by
    refine (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ sq_nonneg _) ha_tsum
      (by positivity : 0 ≤ 1 / (2 * p + 1))).trans_eq ?_
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ_nn]; congr 1; push_cast; ring
  have hz_bound : ‖z‖ ^ 2 ≤
      (c₂ + 1) ^ (4 * p / (2 * p + 1)) * ρ ^ (2 / (2 * p + 1)) * δ ^ (4 * p / (2 * p + 1)) :=
    hz_sq_le.trans ((mul_le_mul hS1_le hS2_le (Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _)
      (by positivity)).trans_eq (by ring))
  have hnoise_sq : (vainikkoConst * Real.sqrt t * ‖yδ - y‖) ^ 2 ≤
      vainikkoConst ^ 2 * C_t * δ ^ (4 * p / (2 * p + 1)) := by
    have h1 : (vainikkoConst * Real.sqrt t * ‖yδ - y‖) ^ 2 ≤
        vainikkoConst ^ 2 * t * δ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyδ 2) (by positivity)
    have h2 : t * δ ^ 2 ≤ C_t * δ ^ (4 * p / (2 * p + 1)) := by
      refine (mul_le_mul_of_nonneg_right ht_ub (sq_nonneg δ)).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]
      congr 2; push_cast; field_simp [h2p1_pos.ne']; ring
    exact h1.trans (by rw [mul_assoc, mul_assoc (vainikkoConst ^ 2)]
                       exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hmaster := norm_showalterMean_sub_le hA x₀ x_dag hy ht (yδ := yδ)
  have hsq_sum : ‖showalterMean A x₀ yδ t - x_dag‖ ^ 2 ≤
      2 * (‖z‖ ^ 2 + (vainikkoConst * Real.sqrt t * ‖yδ - y‖) ^ 2) := by
    have hp2 := pow_le_pow_left₀ (norm_nonneg _) hmaster 2
    nlinarith [sq_nonneg (‖z‖ - vainikkoConst * Real.sqrt t * ‖yδ - y‖)]
  have hnonneg : 0 ≤ δ ^ (4 * p / (2 * p + 1)) := Real.rpow_nonneg hδ.le _
  linarith [hsq_sum.trans (mul_le_mul_of_nonneg_left (add_le_add hz_bound hnoise_sq) zero_le_two)]

private lemma sarMildSolutionL2_mse_le_of_det_and_supNorm
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ x_dag : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {t : ℝ≥0} {rate C_det C_f : ℝ} (hrate_nn : 0 ≤ rate)
    (hdet_le : ‖showalterMean A x₀ yδ (t : ℝ) - x_dag‖ ^ 2 ≤ C_det * rate)
    (hf_le : auxSupNorm f ≤ C_f * Real.sqrt rate) :
    ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
      (C_det + (1 / 2) * invGramTrace lam q * C_f ^ 2) * rate := by
  rw [bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag yδ hβ u hA.lam_pos hq htr hf t]
  have hvar := integral_norm_sarNoiseL2_sq_le_half_invGramTrace hβ u hA.lam_pos hq htr hf t
  have hsup_sq : (auxSupNorm f) ^ 2 ≤ C_f ^ 2 * rate := by
    have h1 := pow_le_pow_left₀ (auxSupNorm_nonneg f) hf_le 2
    rwa [mul_pow, Real.sq_sqrt hrate_nn] at h1
  have hvar' : ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P ≤
      (1 / 2) * invGramTrace lam q * C_f ^ 2 * rate := by
    calc ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P
        ≤ (1 / 2) * (auxSupNorm f) ^ 2 * invGramTrace lam q := hvar
      _ = (1 / 2) * invGramTrace lam q * (auxSupNorm f) ^ 2 := by ring
      _ ≤ (1 / 2) * invGramTrace lam q * (C_f ^ 2 * rate) :=
          mul_le_mul_of_nonneg_left hsup_sq
            (mul_nonneg (by norm_num) (invGramTrace_nonneg hq))
      _ = (1 / 2) * invGramTrace lam q * C_f ^ 2 * rate := by ring
  linarith

/-- **Repaired Theorem 3(i) stochastic MSE rate for `χ₁`**:
under Hölder source condition `HasSourceCondition A x₀ x_dag (holderIndex p) ρ` (`p > 0`),
when `auxSupNorm f ≤ C_f * δ ^ (2 * p / (2 * p + 1))`, the deterministic Morozov stopping
time `t*₁` satisfies `t*₁ ≤ C_t * δ ^ (-2 / (2 * p + 1))` and the SAR mild solution satisfies
`𝔼‖x^δ(t*₁) - x†‖² ≤ C * δ ^ (4 * p / (2 * p + 1))`. -/
theorem mse_stoppingTimeMean_le_holder
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {p ρ C_f : ℝ} (hp : 0 < p) (_hCf : 0 ≤ C_f)
    (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ) {τ : ℝ} (hτ : 1 < τ) :
    ∃ C > 0, ∃ C_t > 0, ∀ {yδ : Y} {δ : ℝ} {f : ℝ → ℝ},
      0 < δ → ‖yδ - y‖ ≤ δ → τ * δ < ‖A x₀ - yδ‖ →
      IsBoundedAuxFun f → auxSupNorm f ≤ C_f * δ ^ (2 * p / (2 * p + 1)) →
      let tStar : ℝ≥0 := (stoppingTimeMean A x₀ yδ τ δ).toNNReal
      (tStar : ℝ) ≤ C_t * δ ^ (-2 / (2 * p + 1)) ∧
        ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f tStar) ω - x_dag‖ ^ 2 ∂P ≤
          C * δ ^ (4 * p / (2 * p + 1)) := by
  obtain ⟨C_t, hCt_pos, ht_le⟩ := stoppingTimeMean_le_holder hA hy hp hsrc hτ
  obtain ⟨C_det, hCdet_pos, hdet_le⟩ :=
    norm_showalterMean_stoppingTimeMean_sub_sq_le_holder hA hy hp hsrc hτ
  refine ⟨C_det + (1 / 2) * invGramTrace lam q * C_f ^ 2,
    add_pos_of_pos_of_nonneg hCdet_pos (by positivity [invGramTrace_nonneg (lam := lam) hq]),
    C_t, hCt_pos, fun {yδ δ f} hδ hyδ hinit hf hf_bd ↦ ?_⟩
  obtain ⟨ht_pos, _, _⟩ := exists_unique_root_discrepancyMean hy hτ hδ hyδ hinit
  have ht_coe : ((stoppingTimeMean A x₀ yδ τ δ).toNNReal : ℝ) = stoppingTimeMean A x₀ yδ τ δ :=
    Real.coe_toNNReal _ ht_pos.le
  have hsqrt : Real.sqrt (δ ^ (4 * p / (2 * p + 1))) = δ ^ (2 * p / (2 * p + 1)) := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hδ.le (2 * p / (2 * p + 1))),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ.le]
    congr 1; push_cast; ring
  refine ⟨(ht_le hδ hyδ hinit).trans_eq' ht_coe.symm, ?_⟩
  have hdet' := hdet_le hδ hyδ hinit
  rw [← ht_coe] at hdet'
  exact sarMildSolutionL2_mse_le_of_det_and_supNorm hA hq htr x₀ x_dag yδ hβ hf
    (Real.rpow_nonneg hδ.le _) hdet' (hsqrt ▸ hf_bd)

/-- **Repaired Theorem 3(ii) stochastic MSE rate for `χ₁`**:
under logarithmic source condition `HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ`
(`μ > 0`), when `auxSupNorm f ≤ C_f * (Real.log δ⁻¹) ^ (-μ)`,
`t*₁ ≤ C_t * δ ^ (-2) * (Real.log δ⁻¹) ^ (-2 * μ)` and
`𝔼‖x^δ(t*₁) - x†‖² ≤ C * (Real.log δ⁻¹) ^ (-2 * μ)` for all small `δ > 0`. -/
theorem mse_stoppingTimeMean_le_concaveLog
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {μ ρ C_f : ℝ} (hμ : 0 < μ) (_hCf : 0 ≤ C_f)
    (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ)
    {τ : ℝ} (hτ : 1 < τ) (hne : A x₀ ≠ y) :
    ∃ C > 0, ∃ C_t > 0, ∃ δ₀ > 0, ∀ {yδ : Y} {δ : ℝ} {f : ℝ → ℝ},
      0 < δ → δ < δ₀ → ‖yδ - y‖ ≤ δ →
      IsBoundedAuxFun f → auxSupNorm f ≤ C_f * (Real.log δ⁻¹) ^ (-μ) →
      let tStar : ℝ≥0 := (stoppingTimeMean A x₀ yδ τ δ).toNNReal
      τ * δ < ‖A x₀ - yδ‖ ∧
        (tStar : ℝ) ≤ C_t * δ ^ (-2 : ℝ) * (Real.log δ⁻¹) ^ (-2 * μ) ∧
        ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f tStar) ω - x_dag‖ ^ 2 ∂P ≤
          C * (Real.log δ⁻¹) ^ (-2 * μ) := by
  obtain ⟨C_t, hCt_pos, δ₁, hδ₁_pos, ht_le⟩ :=
    stoppingTimeMean_le_concaveLog hA hy hμ hsrc hτ hne
  obtain ⟨C_det, hCdet_pos, δ₂, hδ₂_pos, hdet_le⟩ :=
    norm_showalterMean_stoppingTimeMean_sub_sq_le_concaveLog hA hy hμ hsrc hτ hne
  refine ⟨C_det + (1 / 2) * invGramTrace lam q * C_f ^ 2,
    add_pos_of_pos_of_nonneg hCdet_pos (by positivity [invGramTrace_nonneg (lam := lam) hq]),
    C_t, hCt_pos, min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁_pos hδ₂_pos) zero_lt_one,
    fun {yδ δ f} hδ hδ_lt hyδ hf hf_bd ↦ ?_⟩
  have hδ12 : δ < min δ₁ δ₂ := hδ_lt.trans_le (min_le_left _ _)
  obtain ⟨hinit, ht_ub⟩ := ht_le hδ (hδ12.trans_le (min_le_left _ _)) hyδ
  obtain ⟨_, hdet_ub⟩ := hdet_le hδ (hδ12.trans_le (min_le_right _ _)) hyδ
  obtain ⟨ht_pos, _, _⟩ := exists_unique_root_discrepancyMean hy hτ hδ hyδ hinit
  have ht_coe : ((stoppingTimeMean A x₀ yδ τ δ).toNNReal : ℝ) = stoppingTimeMean A x₀ yδ τ δ :=
    Real.coe_toNNReal _ ht_pos.le
  have hlog_nn : 0 ≤ Real.log δ⁻¹ :=
    (Real.log_pos ((one_lt_inv₀ hδ).mpr (hδ_lt.trans_le (min_le_right _ _)))).le
  have hsqrt : Real.sqrt ((Real.log δ⁻¹) ^ (-2 * μ)) = (Real.log δ⁻¹) ^ (-μ) := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hlog_nn (-μ)),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_nn]
    congr 1; push_cast; ring
  refine ⟨hinit, ht_ub.trans_eq' ht_coe.symm, ?_⟩
  rw [← ht_coe] at hdet_ub
  exact sarMildSolutionL2_mse_le_of_det_and_supNorm hA hq htr x₀ x_dag yδ hβ hf
    (Real.rpow_nonneg hlog_nn _) hdet_ub (hsqrt ▸ hf_bd)

private lemma residual_variance_tsum_le
    {lam q : ℕ → ℝ} (hlam : ∀ j, 0 < lam j) (hq : ∀ j, 0 ≤ q j) (hq_sum : Summable q)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    (∑' j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t) ≤
      ((auxSupNorm f) ^ 2 / 2) * (∑' j : ℕ, q j) := by
  have hterm : ∀ j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t ≤
      ((auxSupNorm f) ^ 2 / 2) * q j := fun j ↦ by
    have hnn : 0 ≤ (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t :=
      mul_nonneg (sq_nonneg _) (modalSarVariance_nonneg (hq j) _ _ _)
    exact (Real.norm_of_nonneg hnn).symm.trans_le
      (norm_sq_mul_modalSarVariance_le (hlam j) (hq j) hf t)
  have hsum_lhs : Summable (fun j : ℕ ↦ (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _)
      (modalSarVariance_nonneg (hq j) _ _ _)) hterm (hq_sum.mul_left _)
  exact (Summable.tsum_le_tsum hterm hsum_lhs (hq_sum.mul_left _)).trans_eq tsum_mul_left

private lemma stoppingTimeMSE_le_of_stoppingTimeMean
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y yδ : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {τ δ c_f : ℝ} (hτ : 1 < τ) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hinit : τ * δ < ‖A x₀ - yδ‖) (_hcf_nn : 0 ≤ c_f)
    (hcf_lt : (c_f ^ 2 / 2) * (∑' j : ℕ, q j) < (τ - 1) / 2)
    (hf_bd : auxSupNorm f ≤ c_f * δ) :
    let τ₁ : ℝ := Real.sqrt ((τ + 1) / 2)
    (stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ : ℝ) ≤ stoppingTimeMean A x₀ yδ τ₁ δ := by
  intro τ₁
  have hτ₁_gt : 1 < τ₁ := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have hτ₁_lt : τ₁ < τ := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hinit₁ : τ₁ * δ < ‖A x₀ - yδ‖ :=
    (mul_lt_mul_of_pos_right hτ₁_lt hδ).trans hinit
  obtain ⟨ht₁_pos, hroot₁, _⟩ := exists_unique_root_discrepancyMean hy hτ₁_gt hδ hyδ hinit₁
  set t₁_real : ℝ := stoppingTimeMean A x₀ yδ τ₁ δ
  let t₁ : ℝ≥0 := ⟨t₁_real, ht₁_pos.le⟩
  have hq_sum := summable_q_of_summableInvGramTrace hA.lam_pos hA.lam_antitone hq htr
  have hvar_le : (∑' j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t₁) ≤
      (c_f ^ 2 / 2) * (∑' j : ℕ, q j) * δ ^ 2 := by
    have h1 := residual_variance_tsum_le hA.lam_pos hq hq_sum hf t₁
    have hsup_sq : (auxSupNorm f) ^ 2 / 2 ≤ (c_f ^ 2 / 2) * δ ^ 2 := by
      have hsq := pow_le_pow_left₀ (auxSupNorm_nonneg f) hf_bd 2
      rw [mul_pow] at hsq
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_right hsup_sq
      (tsum_nonneg hq)).trans_eq (by ring))
  have hres_eq : ‖A (showalterMean A x₀ yδ t₁_real) - yδ‖ ^ 2 = ((τ + 1) / 2) * δ ^ 2 := by
    rw [discrepancyMean_def] at hroot₁
    have hnorm : ‖A (showalterMean A x₀ yδ t₁_real) - yδ‖ = τ₁ * δ := eq_of_sub_eq_zero hroot₁
    rw [hnorm, mul_pow, Real.sq_sqrt (by linarith)]
  have hdisc_neg : discrepancyMSE A x₀ yδ hβ u lam q f τ δ t₁ < 0 := by
    rw [discrepancyMSE_eq hA hq htr x₀ yδ hβ hf]
    change ‖A (showalterMean A x₀ yδ t₁_real) - yδ‖ ^ 2 +
      (∑' j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t₁) - τ * δ ^ 2 < 0
    have hgap : (c_f ^ 2 / 2) * (∑' j : ℕ, q j) * δ ^ 2 < ((τ - 1) / 2) * δ ^ 2 :=
      mul_lt_mul_of_pos_right hcf_lt (sq_pos_of_pos hδ)
    linarith
  have hle_nn : stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ ≤ t₁ := by
    rw [stoppingTimeMSE_def]
    exact csInf_le (OrderBot.bddBelow _) ⟨ht₁_pos, hdisc_neg⟩
  exact NNReal.coe_le_coe.mpr hle_nn

/-- **Repaired Theorem 3(i) stopping-time bound for `χ₂`**:
under Hölder source condition `HasSourceCondition A x₀ x_dag (holderIndex p) ρ` (`p > 0`),
when `auxSupNorm f ≤ c_f * δ` with `(c_f ^ 2 / 2) * (∑' j, q j) < (τ - 1) / 2`, the stochastic
Morozov stopping time satisfies `stoppingTimeMSE ... ≤ C_t * δ ^ (-2 / (2 * p + 1))`. -/
theorem stoppingTimeMSE_le_holder
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {p ρ c_f : ℝ} (hp : 0 < p)
    (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ) {τ : ℝ} (hτ : 1 < τ)
    (hcf_nn : 0 ≤ c_f) (hcf_lt : (c_f ^ 2 / 2) * (∑' j : ℕ, q j) < (τ - 1) / 2) :
    ∃ C_t > 0, ∀ {yδ : Y} {δ : ℝ} {f : ℝ → ℝ},
      0 < δ → ‖yδ - y‖ ≤ δ → τ * δ < ‖A x₀ - yδ‖ →
      IsBoundedAuxFun f → auxSupNorm f ≤ c_f * δ →
      (stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ : ℝ) ≤ C_t * δ ^ (-2 / (2 * p + 1)) := by
  let τ₁ : ℝ := Real.sqrt ((τ + 1) / 2)
  have hτ₁_gt : 1 < τ₁ := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  obtain ⟨C_t, hCt_pos, ht_le⟩ := stoppingTimeMean_le_holder hA hy hp hsrc hτ₁_gt
  refine ⟨C_t, hCt_pos, fun {yδ δ f} hδ hyδ hinit hf hf_bd ↦ ?_⟩
  have hτ₁_lt : τ₁ < τ := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hinit₁ : τ₁ * δ < ‖A x₀ - yδ‖ :=
    (mul_lt_mul_of_pos_right hτ₁_lt hδ).trans hinit
  exact (stoppingTimeMSE_le_of_stoppingTimeMean hA hq htr hy hβ hf hτ hδ hyδ hinit
    hcf_nn hcf_lt hf_bd).trans (ht_le hδ hyδ hinit₁)

/-- **Repaired Theorem 3(i) stochastic MSE rate for `χ₂`**:
under Hölder source condition `HasSourceCondition A x₀ x_dag (holderIndex p) ρ` (`p > 0`),
when `Tendsto f atTop (𝓝 0)`, `auxSupNorm f ≤ c_f * δ` with
`(c_f ^ 2 / 2) * (∑' j, q j) < (τ - 1) / 2`, and `auxSupNorm f ≤ C_f * δ ^ (2 * p / (2 * p + 1))`,
the stochastic Morozov stopping time `t*₂` satisfies `t*₂ ≤ C_t * δ ^ (-2 / (2 * p + 1))` and
`𝔼‖x^δ(t*₂) - x†‖² ≤ C * δ ^ (4 * p / (2 * p + 1))`. -/
theorem mse_stoppingTimeMSE_le_holder
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {p ρ c_f C_f : ℝ} (hp : 0 < p)
    (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ) {τ : ℝ} (hτ : 1 < τ)
    (hcf_nn : 0 ≤ c_f) (hcf_lt : (c_f ^ 2 / 2) * (∑' j : ℕ, q j) < (τ - 1) / 2) :
    ∃ C > 0, ∃ C_t > 0, ∀ {yδ : Y} {δ : ℝ} {f : ℝ → ℝ},
      0 < δ → ‖yδ - y‖ ≤ δ → τ * δ < ‖A x₀ - yδ‖ →
      IsBoundedAuxFun f → Tendsto f atTop (𝓝 0) →
      auxSupNorm f ≤ c_f * δ → auxSupNorm f ≤ C_f * δ ^ (2 * p / (2 * p + 1)) →
      let tStar : ℝ≥0 := stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ
      (tStar : ℝ) ≤ C_t * δ ^ (-2 / (2 * p + 1)) ∧
        ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f tStar) ω - x_dag‖ ^ 2 ∂P ≤
          C * δ ^ (4 * p / (2 * p + 1)) := by
  obtain ⟨C_t, hCt_pos, ht_le⟩ :=
    stoppingTimeMSE_le_holder hA hq htr hy hβ hp hsrc hτ hcf_nn hcf_lt
  obtain ⟨C_det, hCdet_pos, hdet_le⟩ :=
    norm_showalterMean_sub_sq_le_holder_of_bounds hA hy hp (c₂ := Real.sqrt τ)
      (Real.sqrt_nonneg _) hCt_pos.le hsrc
  refine ⟨C_det + (1 / 2) * invGramTrace lam q * C_f ^ 2,
    add_pos_of_pos_of_nonneg hCdet_pos (by positivity [invGramTrace_nonneg (lam := lam) hq]),
    C_t, hCt_pos, fun {yδ δ f} hδ hyδ hinit hf hf0 hf_lin hf_rate ↦ ?_⟩
  set tStar : ℝ≥0 := stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ
  have ht_ub := ht_le hδ hyδ hinit hf hf_lin
  obtain ⟨_, hroot⟩ := exists_root_discrepancyMSE hA hq htr hy hβ hf hf0 hτ hδ hyδ hinit
  rw [discrepancyMSE_eq hA hq htr x₀ yδ hβ hf] at hroot
  have hvar_nn : 0 ≤ ∑' j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f tStar :=
    tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (modalSarVariance_nonneg (hq j) _ _ _)
  have hres_sq : ‖A (showalterMean A x₀ yδ tStar) - yδ‖ ^ 2 ≤ (Real.sqrt τ * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hres_le : ‖A (showalterMean A x₀ yδ tStar) - yδ‖ ≤ Real.sqrt τ * δ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hres_sq
  have hdet_ub := hdet_le hδ tStar.coe_nonneg hyδ hres_le ht_ub
  have hsqrt : Real.sqrt (δ ^ (4 * p / (2 * p + 1))) = δ ^ (2 * p / (2 * p + 1)) := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hδ.le (2 * p / (2 * p + 1))),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ.le]
    congr 1; push_cast; ring
  exact ⟨ht_ub, sarMildSolutionL2_mse_le_of_det_and_supNorm hA hq htr x₀ x_dag yδ hβ hf
    (Real.rpow_nonneg hδ.le _) hdet_ub (hsqrt ▸ hf_rate)⟩

/-- **Repaired Theorem 3(ii) stopping-time bound for `χ₂`**:
under logarithmic source condition `HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ` (`μ > 0`),
when `auxSupNorm f ≤ c_f * δ` with `(c_f ^ 2 / 2) * (∑' j, q j) < (τ - 1) / 2`,
`stoppingTimeMSE ... ≤ C_t * δ ^ (-2) * (Real.log δ⁻¹) ^ (-2 * μ)` for all small `δ > 0`. -/
theorem stoppingTimeMSE_le_concaveLog
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {μ ρ c_f : ℝ} (hμ : 0 < μ)
    (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ) {τ : ℝ} (hτ : 1 < τ)
    (hne : A x₀ ≠ y) (hcf_nn : 0 ≤ c_f)
    (hcf_lt : (c_f ^ 2 / 2) * (∑' j : ℕ, q j) < (τ - 1) / 2) :
    ∃ C_t > 0, ∃ δ₀ > 0, ∀ {yδ : Y} {δ : ℝ} {f : ℝ → ℝ},
      0 < δ → δ < δ₀ → ‖yδ - y‖ ≤ δ →
      IsBoundedAuxFun f → auxSupNorm f ≤ c_f * δ →
      τ * δ < ‖A x₀ - yδ‖ ∧
        (stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ : ℝ) ≤
          C_t * δ ^ (-2 : ℝ) * (Real.log δ⁻¹) ^ (-2 * μ) := by
  let τ₁ : ℝ := Real.sqrt ((τ + 1) / 2)
  have hτ₁_gt : 1 < τ₁ := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  obtain ⟨C_t, hCt_pos, δ₁, hδ₁_pos, ht_le⟩ :=
    stoppingTimeMean_le_concaveLog hA hy hμ hsrc hτ₁_gt hne
  refine ⟨C_t, hCt_pos, min δ₁ (‖A x₀ - y‖ / (τ + 1)),
    lt_min hδ₁_pos (div_pos (norm_sub_pos_iff.mpr hne) (by linarith)),
    fun {yδ δ f} hδ hδ_lt hyδ hf hf_bd ↦ ?_⟩
  have hinit : τ * δ < ‖A x₀ - yδ‖ := by
    have hmul : (τ + 1) * δ < ‖A x₀ - y‖ := by
      rw [mul_comm]; exact (lt_div_iff₀ (by linarith : 0 < τ + 1)).mp
        (hδ_lt.trans_le (min_le_right _ _))
    have htri := norm_add_le (A x₀ - yδ) (yδ - y)
    rw [show (A x₀ - yδ) + (yδ - y) = A x₀ - y by abel] at htri; linarith
  obtain ⟨_, ht_ub⟩ := ht_le hδ (hδ_lt.trans_le (min_le_left _ _)) hyδ
  exact ⟨hinit, (stoppingTimeMSE_le_of_stoppingTimeMean hA hq htr hy hβ hf hτ hδ hyδ hinit
    hcf_nn hcf_lt hf_bd).trans ht_ub⟩

/-- **Repaired Theorem 3(ii) stochastic MSE rate for `χ₂`**:
under logarithmic source condition `HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ` (`μ > 0`),
when `Tendsto f atTop (𝓝 0)`, `auxSupNorm f ≤ c_f * δ` with
`(c_f ^ 2 / 2) * (∑' j, q j) < (τ - 1) / 2`, and `auxSupNorm f ≤ C_f * (Real.log δ⁻¹) ^ (-μ)`,
`t*₂ ≤ C_t * δ ^ (-2) * (Real.log δ⁻¹) ^ (-2 * μ)` and
`𝔼‖x^δ(t*₂) - x†‖² ≤ C * (Real.log δ⁻¹) ^ (-2 * μ)` for all small `δ > 0`. -/
theorem mse_stoppingTimeMSE_le_concaveLog
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {μ ρ c_f C_f : ℝ} (hμ : 0 < μ)
    (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ) {τ : ℝ} (hτ : 1 < τ)
    (hne : A x₀ ≠ y) (hcf_nn : 0 ≤ c_f)
    (hcf_lt : (c_f ^ 2 / 2) * (∑' j : ℕ, q j) < (τ - 1) / 2) :
    ∃ C > 0, ∃ C_t > 0, ∃ δ₀ > 0, ∀ {yδ : Y} {δ : ℝ} {f : ℝ → ℝ},
      0 < δ → δ < δ₀ → ‖yδ - y‖ ≤ δ →
      IsBoundedAuxFun f → Tendsto f atTop (𝓝 0) →
      auxSupNorm f ≤ c_f * δ → auxSupNorm f ≤ C_f * (Real.log δ⁻¹) ^ (-μ) →
      let tStar : ℝ≥0 := stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ
      τ * δ < ‖A x₀ - yδ‖ ∧
        (tStar : ℝ) ≤ C_t * δ ^ (-2 : ℝ) * (Real.log δ⁻¹) ^ (-2 * μ) ∧
        ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f tStar) ω - x_dag‖ ^ 2 ∂P ≤
          C * (Real.log δ⁻¹) ^ (-2 * μ) := by
  obtain ⟨C_t, hCt_pos, δ₁, hδ₁_pos, ht_le⟩ :=
    stoppingTimeMSE_le_concaveLog hA hq htr hy hβ hμ hsrc hτ hne hcf_nn hcf_lt
  obtain ⟨C_det, hCdet_pos, δ₂, hδ₂_pos, hdet_le⟩ :=
    norm_showalterMean_sub_sq_le_concaveLog_of_bounds hA hy hμ (c₂ := Real.sqrt τ)
      (Real.sqrt_nonneg _) hCt_pos.le hsrc
  refine ⟨C_det + (1 / 2) * invGramTrace lam q * C_f ^ 2,
    add_pos_of_pos_of_nonneg hCdet_pos (by positivity [invGramTrace_nonneg (lam := lam) hq]),
    C_t, hCt_pos, min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁_pos hδ₂_pos) zero_lt_one,
    fun {yδ δ f} hδ hδ_lt hyδ hf hf0 hf_lin hf_rate ↦ ?_⟩
  have hδ12 : δ < min δ₁ δ₂ := hδ_lt.trans_le (min_le_left _ _)
  set tStar : ℝ≥0 := stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ
  obtain ⟨hinit, ht_ub⟩ := ht_le hδ (hδ12.trans_le (min_le_left _ _)) hyδ hf hf_lin
  obtain ⟨_, hroot⟩ := exists_root_discrepancyMSE hA hq htr hy hβ hf hf0 hτ hδ hyδ hinit
  rw [discrepancyMSE_eq hA hq htr x₀ yδ hβ hf] at hroot
  have hvar_nn : 0 ≤ ∑' j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f tStar :=
    tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (modalSarVariance_nonneg (hq j) _ _ _)
  have hres_sq : ‖A (showalterMean A x₀ yδ tStar) - yδ‖ ^ 2 ≤ (Real.sqrt τ * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hres_le : ‖A (showalterMean A x₀ yδ tStar) - yδ‖ ≤ Real.sqrt τ * δ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hres_sq
  have hdet_ub :=
    hdet_le hδ (hδ12.trans_le (min_le_right _ _)) tStar.coe_nonneg hyδ hres_le ht_ub
  have hlog_nn : 0 ≤ Real.log δ⁻¹ :=
    (Real.log_pos ((one_lt_inv₀ hδ).mpr (hδ_lt.trans_le (min_le_right _ _)))).le
  have hsqrt : Real.sqrt ((Real.log δ⁻¹) ^ (-2 * μ)) = (Real.log δ⁻¹) ^ (-μ) := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hlog_nn (-μ)),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_nn]
    congr 1; push_cast; ring
  exact ⟨hinit, ht_ub, sarMildSolutionL2_mse_le_of_det_and_supNorm hA hq htr x₀ x_dag yδ hβ hf
    (Real.rpow_nonneg hlog_nn _) hdet_ub (hsqrt ▸ hf_rate)⟩

/-- Non-degenerate joint witness on `(greenOp, greenCovOp)` instantiating the repaired
stochastic Morozov `χ₂` rate theorems (`mse_stoppingTimeMSE_le_holder` and
`mse_stoppingTimeMSE_le_concaveLog`, which share the same source/operator setup as the `χ₁`
theorems) on `greenBenchX` (`p = 1 / 2`) and `greenSineLp 0` (`μ = 1`) with positive decaying
`f(s) = amp * (1 + max s 0)⁻¹`. -/
theorem nonvacuity_morozovStochasticRates_greenOp :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (β : ℕ → ℝ≥0 → Ω → ℝ)
      (hβ : @IsIndepBrownianFamily Ω mΩ β P) (c_f : ℝ),
      0 < c_f ∧ (c_f ^ 2 / 2) * (∑' j : ℕ, greenCovEigenval j) < (2 - 1) / 2 ∧
      (∃ C > 0, ∃ C_t > 0, ∀ {yδ : MeasureTheory.Lp ℝ 2 unitIccMeasure} {δ : ℝ},
        0 < δ → ‖yδ - greenBenchY‖ ≤ δ →
        2 * δ < ‖greenOp (0 : MeasureTheory.Lp ℝ 2 unitIccMeasure) - yδ‖ →
        let f : ℝ → ℝ := fun s ↦ min (c_f * δ) (δ ^ (1 / 2 : ℝ)) * (1 + max s 0)⁻¹
        let tStar : ℝ≥0 := stoppingTimeMSE greenOp 0 yδ hβ greenKerPerpBasis
          greenSingularVal greenCovEigenval f 2 δ
        (tStar : ℝ) ≤ C_t * δ ^ (-1 : ℝ) ∧
          ∫ ω, ‖(sarMildSolutionL2 greenOp 0 yδ hβ greenKerPerpBasis
            greenSingularVal greenCovEigenval f tStar) ω - greenBenchX‖ ^ 2 ∂P ≤ C * δ) ∧
      (∃ C > 0, ∃ C_t > 0, ∃ δ₀ > 0, ∀ {yδ : MeasureTheory.Lp ℝ 2 unitIccMeasure} {δ : ℝ},
        0 < δ → δ < δ₀ → ‖yδ - 0‖ ≤ δ →
        let f : ℝ → ℝ := fun s ↦ min (c_f * δ) ((Real.log δ⁻¹) ^ (-1 : ℝ)) * (1 + max s 0)⁻¹
        let tStar : ℝ≥0 := stoppingTimeMSE greenOp (greenSineLp 0) yδ hβ greenKerPerpBasis
          greenSingularVal greenCovEigenval f 2 δ
        2 * δ < ‖greenOp (greenSineLp 0) - yδ‖ ∧
          (tStar : ℝ) ≤ C_t * δ ^ (-2 : ℝ) * (Real.log δ⁻¹) ^ (-2 : ℝ) ∧
          ∫ ω, ‖(sarMildSolutionL2 greenOp (greenSineLp 0) yδ hβ greenKerPerpBasis
            greenSingularVal greenCovEigenval f tStar) ω - 0‖ ^ 2 ∂P ≤
            C * (Real.log δ⁻¹) ^ (-2 : ℝ)) := by
  obtain ⟨Ω, mΩ, P, hP, β, hβ⟩ := exists_isIndepBrownianFamily
  let _ := hP
  set Q : ℝ := ∑' j : ℕ, greenCovEigenval j
  have hQ_pos : 0 < Q := lt_of_lt_of_le (greenCovEigenval_pos 0)
    (summable_greenCovEigenval.le_tsum 0 fun j _ ↦ greenCovEigenval_nonneg j)
  let c_f : ℝ := 1 / (2 * Real.sqrt (Q + 1))
  have hcf_pos : 0 < c_f := by positivity
  have hcf_lt : (c_f ^ 2 / 2) * Q < (2 - 1) / 2 := by
    have hsq : c_f ^ 2 = 1 / (4 * (Q + 1)) := by
      dsimp only [c_f]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have h1 : (1 / (4 * (Q + 1))) / 2 * Q = (1 / 8) * (Q / (Q + 1)) := by field_simp; ring
    have hq_lt : Q / (Q + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [hsq, h1]; linarith
  have hbase_tend : Tendsto (fun s : ℝ ↦ (1 + max s 0)⁻¹) atTop (𝓝 0) := by
    have hmax : Tendsto (fun s : ℝ ↦ 1 + max s 0) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; exact (max_eq_left hs).symm))
    exact tendsto_inv_atTop_zero.comp hmax
  have hscaled_props : ∀ a : ℝ, 0 ≤ a →
      IsBoundedAuxFun (fun s : ℝ ↦ a * (1 + max s 0)⁻¹) ∧
        Tendsto (fun s : ℝ ↦ a * (1 + max s 0)⁻¹) atTop (𝓝 0) ∧
        auxSupNorm (fun s : ℝ ↦ a * (1 + max s 0)⁻¹) ≤ a := fun a ha ↦ by
    refine ⟨IsBoundedAuxFun.of_bound (Continuous.mul continuous_const
        (Continuous.inv₀ (by fun_prop) fun s ↦ by linarith [le_max_right s 0])).aestronglyMeasurable
        (M := a) fun s _ ↦ ?_,
      by simpa only [mul_zero] using hbase_tend.const_mul a,
      auxSupNorm_le_of_bound ha fun s _ ↦ ?_⟩
    · rw [abs_mul, abs_of_nonneg ha, abs_of_pos (inv_pos.mpr (by linarith [le_max_right s 0]))]
      exact mul_le_of_le_one_right ha (inv_le_one_of_one_le₀ (by linarith [le_max_right s 0]))
    · rw [abs_mul, abs_of_nonneg ha, abs_of_pos (inv_pos.mpr (by linarith [le_max_right s 0]))]
      exact mul_le_of_le_one_right ha (inv_le_one_of_one_le₀ (by linarith [le_max_right s 0]))
  obtain ⟨v_b, hv_b⟩ :=
    exists_cfc_holderIndex_gramOp_eq_greenBenchX (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hsrc_b : HasSourceCondition greenOp 0 greenBenchX (holderIndex (1 / 2)) ‖v_b‖ :=
    (hasSourceCondition_def _ _ _ _ _).mpr ⟨-v_b, norm_neg v_b ▸ le_rfl, by rw [zero_sub, hv_b,
      map_neg]⟩
  obtain ⟨C₁, hC₁_pos, C_t₁, hCt₁_pos, hmse₁⟩ := mse_stoppingTimeMSE_le_holder
    isSingularBasis_greenOp greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval
    greenOp_greenBenchX hβ (p := 1 / 2) (C_f := 1) (by norm_num) hsrc_b
    (by norm_num : (1 : ℝ) < 2) hcf_pos.le hcf_lt
  have hs0 : 0 < (greenSingularVal 0) ^ 2 := sq_pos_of_pos (greenSingularVal_pos 0)
  have hlog0_pos : 0 < concaveLogIndex 1 ((greenSingularVal 0) ^ 2) :=
    (isIndexFunction_concaveLogIndex zero_lt_one).pos hs0
  have hsrc_0 : HasSourceCondition greenOp (greenSineLp 0) 0 (concaveLogIndex 1)
      (concaveLogIndex 1 ((greenSingularVal 0) ^ 2))⁻¹ := by
    refine (hasSourceCondition_def _ _ _ _ _).mpr
      ⟨(concaveLogIndex 1 ((greenSingularVal 0) ^ 2))⁻¹ • greenSineLp 0, ?_, ?_⟩
    · rw [norm_smul, orthonormal_greenSineLp.1 0, mul_one,
        Real.norm_of_nonneg (inv_nonneg.mpr hlog0_pos.le)]
    · have h0 := cfc_gramOp_apply_u isSingularBasis_greenOp
        (continuous_indexZeroExt (isIndexFunction_concaveLogIndex zero_lt_one)) 0
      rw [coe_greenKerPerpBasis_apply, indexZeroExt_of_pos _ hs0] at h0
      rw [sub_zero, map_smul, h0, smul_smul, inv_mul_cancel₀ hlog0_pos.ne', one_smul]
  have hne_0 : greenOp (greenSineLp 0) ≠ (0 : MeasureTheory.Lp ℝ 2 unitIccMeasure) := by
    intro heq
    have h1 := greenOp_mode0_norm 1
    rw [one_smul, heq, sub_self, norm_zero, abs_one] at h1
    exact absurd h1.symm (div_ne_zero one_ne_zero (pow_ne_zero 2 Real.pi_ne_zero))
  obtain ⟨C₂, hC₂_pos, C_t₂, hCt₂_pos, δ₀, hδ₀_pos, hmse₂⟩ := mse_stoppingTimeMSE_le_concaveLog
    isSingularBasis_greenOp greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval
    (map_zero greenOp) hβ (μ := 1) (C_f := 1) zero_lt_one hsrc_0
    (by norm_num : (1 : ℝ) < 2) hne_0 hcf_pos.le hcf_lt
  refine ⟨Ω, mΩ, P, hP, β, hβ, c_f, hcf_pos, hcf_lt, ?_, ?_⟩
  · refine ⟨C₁, hC₁_pos, C_t₁, hCt₁_pos, fun {yδ δ} hδ hyδ hinit ↦ ?_⟩
    set a : ℝ := min (c_f * δ) (δ ^ (1 / 2 : ℝ))
    have ha_nn : 0 ≤ a := le_min (mul_nonneg hcf_pos.le hδ.le) (Real.rpow_nonneg hδ.le _)
    obtain ⟨hf_bd, hf_tend, hsup⟩ := hscaled_props a ha_nn
    have h1 := hmse₁ hδ hyδ hinit hf_bd hf_tend
      (hsup.trans (min_le_left _ _))
      (hsup.trans ((min_le_right _ _).trans_eq (by ring_nf)))
    simpa only [show (-2 : ℝ) / (2 * (1 / 2 : ℝ) + 1) = -1 by norm_num,
      show 4 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1) = 1 by norm_num, Real.rpow_one] using h1
  · refine ⟨C₂, hC₂_pos, C_t₂, hCt₂_pos, min δ₀ 1, lt_min hδ₀_pos zero_lt_one,
      fun {yδ δ} hδ hδ_lt hyδ ↦ ?_⟩
    have hlog_pos : 0 < Real.log δ⁻¹ :=
      Real.log_pos ((one_lt_inv₀ hδ).mpr (hδ_lt.trans_le (min_le_right _ _)))
    set a : ℝ := min (c_f * δ) ((Real.log δ⁻¹) ^ (-1 : ℝ))
    have ha_nn : 0 ≤ a := le_min (mul_nonneg hcf_pos.le hδ.le) (Real.rpow_nonneg hlog_pos.le _)
    obtain ⟨hf_bd, hf_tend, hsup⟩ := hscaled_props a ha_nn
    have h1 := hmse₂ hδ (hδ_lt.trans_le (min_le_left _ _)) hyδ hf_bd hf_tend
      (hsup.trans (min_le_left _ _))
      (hsup.trans ((min_le_right _ _).trans_eq (one_mul _).symm))
    simpa only [show -2 * (1 : ℝ) = -2 by norm_num] using h1

end RepairedPosterioriRates

end Papers.arxiv_2201_09411
