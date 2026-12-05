/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Marten van Dijk, "Gradient
   Descent-Type Methods: Background and Simple Unified Convergence Analysis", arXiv:2212.09413,
   https://arxiv.org/abs/2212.09413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09413.Defs
public import Papers.arxiv_2212_09413.MinibatchCondExp
public import Papers.arxiv_2212_09413.StochasticEstimators
public import Papers.arxiv_2212_09413.StochasticConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Hybrid Variance-Reduced SGD Convergence and Stochastic Joint Witness (Section 3.3(d))

Formalization of single-loop hybrid variance-reduced SGD (`O((T + 1)^(-2/3))`), Erratum 7, and a
concrete non-vacuity joint witness for smooth nonconvex SGD from Section 3.3(d) of Tran-Dinh and
van Dijk, *Gradient Descent-Type Methods -- Background and Simple Unified Convergence Analysis*
(`arXiv:2212.09413`).

## Main declarations

- **Hybrid variance-reduced SGD & Erratum 7 (Section 3.3(d))**: `inner_polarization_two_mul`,
  `hybrid_cond_descent_step`, `hybridParamC`, `hybridParamC_def`, `hybridBetaChoice`,
  `hybridBetaChoice_def`, `hybridBetaChoice_mem_Icc`, `hybrid_param_conditions_satisfied`,
  `hybrid_beta_choice_valid`, `hybrid_lyapunov_isStochRecursiveEst`,
  `hybridEst_singleLoop_cond_var_rec`, `hybrid_sgd_avg_grad_sq_le`,
  `hybrid_eta_poly_gt_one_counterexample`, `hybrid_sgd_avg_grad_sq_le_repaired_half`,
  `hybrid_sgd_rate_two_thirds`.
- **Joint-hypothesis non-vacuity witness**: `stochastic_sgd_joint_witness`.

## Source correspondence

Corresponds to Section 3.3(d) (`\eqref{eq:para_conds}`, lines 912–983) of
`main.tex` (`arXiv:2212.09413`).

## Formalization Notes

- **Erratum 7 (Section 3.3(d), lines 961, 971–972)**: Line 971 derives
  `((1 - L * η + 2 * L^2 * η^2) * β^2 / (L^2 * η^2)) * σHat^2`, and line 972 drops the factor
  `1 - L * η + 2 * L^2 * η^2` under only `η ∈ (0, 1 / L)` (`main.tex:961`) while switching `v^{-1}`
  to `v^0`. Whenever `1 / (2 * L) < η < 1 / L` (for example `L = 1`, `η = 3 / 4`), we have
  `1 - L * η + 2 * L^2 * η^2 > 1` (`hybrid_eta_poly_gt_one_counterexample`). Under the sharp
  repair `0 < η ≤ 1 / (2 * L)` and `v^{-1} = v^0`, line 972 holds verbatim
  (`hybrid_sgd_avg_grad_sq_le_repaired_half`), and line 971 itself yields the `O((T + 1)^(-2/3))`
  rate for all `T : ℕ` (`hybrid_sgd_rate_two_thirds`).
-/

public section

noncomputable section

open BigOperators Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2212_09413

/-! ### 1. Hybrid variance-reduced SGD and Erratum 7 (Section 3.3(d), lines 912–983) -/

section HybridSGD

/-- Polarization identity `-2 * ⟪a, b⟫_ℝ = ‖a - b‖^2 - ‖a‖^2 - ‖b‖^2` (line 919). -/
theorem inner_polarization_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    -2 * ⟪a, b⟫_ℝ = ‖a - b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real]
  ring

/-- Conditional descent inequality for an arbitrary stochastic direction `v` (`wNext = w - η • v`,
lines 923–934): does not require `v` to be unbiased. -/
theorem hybrid_cond_descent_step {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hm : m ≤ mΩ) {L FStar η : ℝ} {F : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L F g) {w v : Ω → E}
    (hw_sm : StronglyMeasurable[m] w) (hv_L2 : MemLp v 2 μ)
    (hg_L2 : MemLp (fun a ↦ g (w a)) 2 μ)
    (hF_int : Integrable (fun a ↦ F (w a) - FStar) μ)
    (hF_next_int : Integrable (fun a ↦ F (w a - η • v a) - FStar) μ) :
    μ[fun a ↦ F (w a - η • v a) - FStar + η * (1 - L * η) / 2 * ‖v a‖ ^ 2 | m] ≤ᵐ[μ]
      fun a ↦ (F (w a) - FStar) - η / 2 * ‖g (w a)‖ ^ 2 +
        η / 2 * μ[fun a ↦ ‖v a - g (w a)‖ ^ 2 | m] a := by
  have hcont := continuous_of_hasLipschitzGrad hL
  have hF_sm : StronglyMeasurable[m] (fun a ↦ F (w a) - FStar) :=
    StronglyMeasurable.sub (hcont.1.comp_stronglyMeasurable hw_sm) stronglyMeasurable_const
  have hF_ce : μ[fun a ↦ F (w a) - FStar | m] = fun a ↦ F (w a) - FStar :=
    condExp_of_stronglyMeasurable hm hF_sm hF_int
  have hg_sm : StronglyMeasurable[m] (fun a ↦ g (w a)) := hcont.2.comp_stronglyMeasurable hw_sm
  have hg_sq_int : Integrable (fun a ↦ ‖g (w a)‖ ^ 2) μ := integrable_norm_sq_of_memLp hg_L2
  have hg_sq_sm : StronglyMeasurable[m] (fun a ↦ ‖g (w a)‖ ^ 2) :=
    ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable hg_sm
  have hg_sq_ce : μ[fun a ↦ ‖g (w a)‖ ^ 2 | m] = fun a ↦ ‖g (w a)‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm hg_sq_sm hg_sq_int
  have hdiff_sq_int : Integrable (fun a ↦ ‖v a - g (w a)‖ ^ 2) μ :=
    integrable_norm_sq_of_memLp (hv_L2.sub hg_L2)
  have hv_sq_int : Integrable (fun a ↦ ‖v a‖ ^ 2) μ := integrable_norm_sq_of_memLp hv_L2
  have hpt : ∀ a : Ω, F (w a - η • v a) - FStar + η * (1 - L * η) / 2 * ‖v a‖ ^ 2 ≤
      ((fun a ↦ F (w a) - FStar) - (η / 2) • (fun a ↦ ‖g (w a)‖ ^ 2) +
        (η / 2) • (fun a ↦ ‖v a - g (w a)‖ ^ 2)) a := fun a ↦ by
    have hq := hL.apply_le_add_inner_add_div_norm_sq (w a) (w a - η • v a)
    have hsub : (w a - η • v a) - w a = -(η • v a) := by abel
    rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hq
    have hpol := inner_polarization_two_mul (g (w a)) (v a)
    have hnorm_symm : ‖g (w a) - v a‖ ^ 2 = ‖v a - g (w a)‖ ^ 2 := by
      rw [norm_sub_rev]
    rw [hnorm_symm] at hpol
    have hpol' := congr_arg (fun r ↦ η / 2 * r) hpol
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hq, hpol']
  have hlhs_int : Integrable
      (fun a ↦ F (w a - η • v a) - FStar + η * (1 - L * η) / 2 * ‖v a‖ ^ 2) μ :=
    hF_next_int.add (hv_sq_int.const_mul _)
  have hrhs_int : Integrable ((fun a ↦ F (w a) - FStar) -
      (η / 2) • (fun a ↦ ‖g (w a)‖ ^ 2) + (η / 2) • (fun a ↦ ‖v a - g (w a)‖ ^ 2)) μ :=
    (hF_int.sub (hg_sq_int.smul _)).add (hdiff_sq_int.smul _)
  have hmono := condExp_mono hlhs_int hrhs_int (ae_of_all μ hpt) (m := m)
  have h1 := condExp_add (hF_int.sub (hg_sq_int.smul (η / 2)))
    (hdiff_sq_int.smul (η / 2)) m
  have h2 := condExp_sub hF_int (hg_sq_int.smul (η / 2)) m
  have h3 := condExp_smul (μ := μ) (η / 2) (fun a ↦ ‖g (w a)‖ ^ 2) m
  have h4 := condExp_smul (μ := μ) (η / 2) (fun a ↦ ‖v a - g (w a)‖ ^ 2) m
  filter_upwards [hmono, h1, h2, h3, h4] with a hma h1a h2a h3a h4a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1a h2a h3a h4a
  rw [h1a, h2a, h3a, h4a, hF_ce, hg_sq_ce] at hma
  exact hma

/-- Constant Lyapunov weight `c = (1 - L * η + 2 * L^2 * η^2) / (2 * L^2 * η)` from line 961. -/
def hybridParamC (L η : ℝ) : ℝ :=
  (1 - L * η + 2 * L ^ 2 * η ^ 2) / (2 * L ^ 2 * η)

/-- Definitional unfolding of `hybridParamC`. -/
theorem hybridParamC_def (L η : ℝ) :
    hybridParamC L η = (1 - L * η + 2 * L ^ 2 * η ^ 2) / (2 * L ^ 2 * η) := by
  rfl

/-- Canonical hybrid weight `β = 2 * L^2 * η^2 / (1 - L * η + 2 * L^2 * η^2)` from line 978. -/
def hybridBetaChoice (L η : ℝ) : ℝ :=
  2 * L ^ 2 * η ^ 2 / (1 - L * η + 2 * L ^ 2 * η ^ 2)

/-- Definitional unfolding of `hybridBetaChoice`. -/
theorem hybridBetaChoice_def (L η : ℝ) :
    hybridBetaChoice L η = 2 * L ^ 2 * η ^ 2 / (1 - L * η + 2 * L ^ 2 * η ^ 2) := by
  rfl

private lemma hybrid_quad_poly_ge (u : ℝ) : 7 / 8 ≤ 1 - u + 2 * u ^ 2 := by
  nlinarith [sq_nonneg (u - 1 / 4)]

/-- Whenever `0 < L`, `0 < η`, and `η ≤ 1 / L`, `hybridBetaChoice L η` lies in `Set.Icc 0 1`
(and strictly `0 < hybridBetaChoice L η`). -/
theorem hybridBetaChoice_mem_Icc {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η ≤ 1 / L) :
    hybridBetaChoice L η ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < hybridBetaChoice L η := by
  have hden : 0 < 1 - L * η + 2 * L ^ 2 * η ^ 2 := by linarith [hybrid_quad_poly_ge (L * η)]
  have hLη_le : L * η ≤ 1 := (le_div_iff₀' hL).mp hη1
  have hnum_pos : 0 < 2 * L ^ 2 * η ^ 2 := by positivity
  rw [hybridBetaChoice_def]
  refine ⟨⟨div_nonneg hnum_pos.le hden.le, (div_le_one hden).mpr ?_⟩,
    div_pos hnum_pos hden⟩
  linarith

/-- Verification of both parameter inequalities `\eqref{eq:para_conds}` (lines 952, 961–963)
whenever `0 < L`, `0 < η ≤ 1 / L`, `c = hybridParamC L η`, and
`(1 - β)^2 ≤ 1 - 2 * L^2 * η^2 / (1 - L * η + 2 * L^2 * η^2)`. -/
theorem hybrid_param_conditions_satisfied {L η β : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / L)
    (hβ : (1 - β) ^ 2 ≤ 1 - 2 * L ^ 2 * η ^ 2 / (1 - L * η + 2 * L ^ 2 * η ^ 2)) :
    let c := hybridParamC L η
    η ≤ c ∧ 0 < c ∧ 2 * L ^ 2 * η ^ 2 * c * (1 - β) ^ 2 ≤ η * (1 - L * η) ∧
      c * (1 - β) ^ 2 ≤ c - η := by
  intro c
  have hden_pos : 0 < 1 - L * η + 2 * L ^ 2 * η ^ 2 := by
    linarith [hybrid_quad_poly_ge (L * η)]
  have hLη_le : L * η ≤ 1 := (le_div_iff₀' hL).mp hη1
  have hc_sub : c - η = (1 - L * η) / (2 * L ^ 2 * η) := by
    dsimp [c]; rw [hybridParamC_def]; field_simp [hL.ne', hη0.ne']; ring
  have hc_pos : 0 < c := by dsimp [c]; rw [hybridParamC_def]; positivity
  have hη_le_c : η ≤ c := by
    have hnn : 0 ≤ c - η := by rw [hc_sub]; positivity
    linarith
  have hrhs_eq : 1 - 2 * L ^ 2 * η ^ 2 / (1 - L * η + 2 * L ^ 2 * η ^ 2) = (c - η) / c := by
    dsimp [c]
    rw [hc_sub, hybridParamC_def]
    field_simp [hL.ne', hη0.ne', hden_pos.ne']
    ring
  rw [hrhs_eq] at hβ
  have hc2 : c * (1 - β) ^ 2 ≤ c - η := by
    have hm := mul_le_mul_of_nonneg_left hβ hc_pos.le
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at hm
  have hc1_eq : 2 * L ^ 2 * η ^ 2 * (c - η) = η * (1 - L * η) := by
    rw [hc_sub]; field_simp [hL.ne', hη0.ne']
  have hc1 : 2 * L ^ 2 * η ^ 2 * c * (1 - β) ^ 2 ≤ η * (1 - L * η) := by
    have hm := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ 2 * L ^ 2 * η ^ 2)
    linarith [hc1_eq, hm]
  exact ⟨hη_le_c, hc_pos, hc1, hc2⟩

/-- The canonical choice `β = hybridBetaChoice L η` belongs to `[0, 1]` and satisfies the
spectral condition of line 962, hence satisfies both conditions `\eqref{eq:para_conds}`. -/
theorem hybrid_beta_choice_valid {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η ≤ 1 / L) :
    let β := hybridBetaChoice L η
    let c := hybridParamC L η
    β ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - β) ^ 2 ≤ 1 - 2 * L ^ 2 * η ^ 2 / (1 - L * η + 2 * L ^ 2 * η ^ 2) ∧
      2 * L ^ 2 * η ^ 2 * c * (1 - β) ^ 2 ≤ η * (1 - L * η) ∧
      c * (1 - β) ^ 2 ≤ c - η := by
  intro β c
  have hmem := hybridBetaChoice_mem_Icc hL hη0 hη1
  have hsq : (1 - β) ^ 2 ≤ 1 - β := by
    have h0 : 0 ≤ 1 - β := sub_nonneg.mpr hmem.1.2
    have h1 : 1 - β ≤ 1 := sub_le_self 1 hmem.1.1
    nlinarith
  rw [show β = 2 * L ^ 2 * η ^ 2 / (1 - L * η + 2 * L ^ 2 * η ^ 2) from
    hybridBetaChoice_def L η] at hsq
  have hconds := hybrid_param_conditions_satisfied hL hη0 hη1 hsq
  exact ⟨hmem.1, hsq, hconds.2.2.1, hconds.2.2.2⟩

/-- Conditional-expectation Lyapunov recursion `IsStochRecursiveEst` (`ω_t = 1`, line 956) for
single-loop hybrid variance-reduced SGD (`w^{t+1} = w^t - η • v^t`). -/
theorem hybrid_lyapunov_isStochRecursiveEst {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℱ : Filtration ℕ mΩ}
    {L η β c σHat FStar : ℝ} {F : E → ℝ} {g : E → E}
    {v : ℕ → Ω → E} {w0 vNeg1 : Ω → E} {eNeg1 : Ω → ℝ}
    (hc_pos : 0 ≤ c)
    (hcond1 : 2 * L ^ 2 * η ^ 2 * c * (1 - β) ^ 2 ≤ η * (1 - L * η))
    (hcond2 : c * (1 - β) ^ 2 ≤ c - η)
    (hL : TauCeti.HasLipschitzGrad L F g)
    (hw0_sm : StronglyMeasurable[ℱ 0] w0) (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (hv_L2 : ∀ t, MemLp (v t) 2 μ)
    (hg_L2 : ∀ t, MemLp (fun a ↦ g (sgdIter (fun k ↦ v k a) (fun _ ↦ η) (w0 a) t)) 2 μ)
    (hF_int : ∀ t, Integrable (fun a ↦ F (sgdIter (fun k ↦ v k a)
      (fun _ ↦ η) (w0 a) t) - FStar) μ)
    (heNeg1_nn : 0 ≤ᵐ[μ] eNeg1)
    (hvar_rec : ∀ t : ℕ,
      let w := fun k a ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k
      let vPrev : ℕ → Ω → E := fun k ↦ Nat.casesOn k vNeg1 v
      let ePrev : ℕ → Ω → ℝ := fun k ↦ Nat.casesOn k eNeg1 (fun j a ↦ ‖v j a - g (w j a)‖ ^ 2)
      μ[fun a ↦ ‖v t a - g (w t a)‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun a ↦
        (1 - β) ^ 2 * ePrev t a +
          2 * (1 - β) ^ 2 * L ^ 2 * η ^ 2 * ‖vPrev t a‖ ^ 2 + 2 * β ^ 2 * σHat ^ 2) :
    let w := fun k a ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k
    let vPrev : ℕ → Ω → E := fun k ↦ Nat.casesOn k vNeg1 v
    let ePrev : ℕ → Ω → ℝ := fun k ↦ Nat.casesOn k eNeg1 (fun j a ↦ ‖v j a - g (w j a)‖ ^ 2)
    IsStochRecursiveEst μ ℱ
      (fun t a ↦ F (w t a) - FStar + η * (1 - L * η) / 2 * ‖vPrev t a‖ ^ 2 +
        (c - η) / 2 * ePrev t a)
      (fun t a ↦ η / 2 * ‖g (w t a)‖ ^ 2)
      (fun _ ↦ 1)
      (fun _ _ ↦ c * β ^ 2 * σHat ^ 2) := by
  intro w vPrev ePrev
  rw [isStochRecursiveEst_iff]
  intro t
  have hw_sm : StronglyMeasurable[ℱ t] (w t) := sgdIter_stronglyMeasurable hw0_sm hv_sm t
  have hF_next_int : Integrable (fun a ↦ F (w t a - η • v t a) - FStar) μ := by
    have heq : (fun a ↦ F (w t a - η • v t a) - FStar) =
        fun a ↦ F (w (t + 1) a) - FStar := by
      ext a; rw [show w (t + 1) a = w t a - η • v t a from sgdIter_succ _ _ _ t]
    rw [heq]; exact hF_int (t + 1)
  have hdesc := hybrid_cond_descent_step (ℱ.le t) hL hw_sm (hv_L2 t) (hg_L2 t)
    (hF_int t) hF_next_int
  have hdiff_sq_int : Integrable (fun a ↦ ‖v t a - g (w t a)‖ ^ 2) μ :=
    integrable_norm_sq_of_memLp ((hv_L2 t).sub (hg_L2 t))
  have hv_sq_int : Integrable (fun a ↦ ‖v t a‖ ^ 2) μ := integrable_norm_sq_of_memLp (hv_L2 t)
  have hDnext_int : Integrable
      (fun a ↦ F (w t a - η • v t a) - FStar + η * (1 - L * η) / 2 * ‖v t a‖ ^ 2) μ :=
    hF_next_int.add (hv_sq_int.const_mul _)
  have hadd := condExp_add hDnext_int (hdiff_sq_int.smul ((c - η) / 2)) (ℱ t)
  have hsmul := condExp_smul (μ := μ) ((c - η) / 2) (fun a ↦ ‖v t a - g (w t a)‖ ^ 2) (ℱ t)
  have he_nn : 0 ≤ᵐ[μ] ePrev t := by
    cases t with
    | zero => exact heNeg1_nn
    | succ k => exact ae_of_all μ fun a ↦ sq_nonneg _
  have hD_rew : (fun a ↦ F (w (t + 1) a) - FStar + η * (1 - L * η) / 2 * ‖vPrev (t + 1) a‖ ^ 2 +
      (c - η) / 2 * ePrev (t + 1) a) =
      (fun a ↦ F (w t a - η • v t a) - FStar + η * (1 - L * η) / 2 * ‖v t a‖ ^ 2) +
        ((c - η) / 2) • (fun a ↦ ‖v t a - g (w t a)‖ ^ 2) := by
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vPrev, ePrev]
    rw [show w (t + 1) a = w t a - η • v t a from sgdIter_succ _ _ _ t]
  rw [hD_rew]
  filter_upwards [hdesc, hadd, hsmul, hvar_rec t, he_nn] with a hda haa hsa hva hena
  change μ[(fun a' ↦ F (w t a' - η • v t a') - FStar +
      η * (1 - L * η) / 2 * ‖v t a'‖ ^ 2) +
      ((c - η) / 2) • (fun a' ↦ ‖v t a' - g (w t a')‖ ^ 2) | ℱ t] a +
      η / 2 * ‖g (w t a)‖ ^ 2 ≤
    1 * (F (w t a) - FStar + η * (1 - L * η) / 2 * ‖vPrev t a‖ ^ 2 +
      (c - η) / 2 * ePrev t a) + c * β ^ 2 * σHat ^ 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at haa hsa
  have hcmul := mul_le_mul_of_nonneg_left hva (by positivity : 0 ≤ c / 2)
  have he1 : c / 2 * (1 - β) ^ 2 * ePrev t a ≤ (c - η) / 2 * ePrev t a := by
    have hm := mul_le_mul_of_nonneg_right hcond2 (div_nonneg hena zero_le_two)
    linarith
  have he2 : c / 2 * (2 * (1 - β) ^ 2 * L ^ 2 * η ^ 2) * ‖vPrev t a‖ ^ 2 ≤
      η * (1 - L * η) / 2 * ‖vPrev t a‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hcond1 (by positivity : 0 ≤ ‖vPrev t a‖ ^ 2 / 2)
    linarith
  rw [haa, hsa]
  linarith [hda, hcmul, he1, he2,
    show (c - η) / 2 * μ[fun a' ↦ ‖v t a' - g (w t a')‖ ^ 2 | ℱ t] a +
      η / 2 * μ[fun a' ↦ ‖v t a' - g (w t a')‖ ^ 2 | ℱ t] a =
      c / 2 * μ[fun a' ↦ ‖v t a' - g (w t a')‖ ^ 2 | ℱ t] a by ring]

/-- Bridge theorem connecting `hybridEst_cond_variance_le` (`StochasticEstimators.lean`) with the
`b = 1` single-loop update `w^{t+1} = w^t - η • v^t` to obtain the exact conditional variance
recursion used by `hybrid_lyapunov_isStochRecursiveEst`. -/
theorem hybridEst_singleLoop_cond_var_rec {Ω Ξ E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace Ξ] [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ}
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (G : E → Ξ → E) (gradF : E → E)
    {L η β σHat : ℝ} (hL : IsAvgSmoothStoch ν G L)
    {w0 vNeg1 : Ω → E} {u v : ℕ → Ω → E} {S : ℕ → Ω → Fin 1 → Ξ}
    (hv_eq : ∀ t a, v t a = hybridEst G (S t a) β (u t a)
      (Nat.casesOn t vNeg1 v a)
      (sgdIter (fun k ↦ v k a) (fun _ ↦ η) (w0 a) t)
      (Nat.casesOn t (w0 a + η • vNeg1 a)
        (fun k ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k)))
    (hvNeg1_sm : StronglyMeasurable[ℱ 0] vNeg1)
    (hwPrev0_meas : Measurable[ℱ 0] (fun a ↦ w0 a + η • vNeg1 a))
    (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (hw_meas : ∀ t, Measurable[ℱ t]
      (fun a ↦ sgdIter (fun k ↦ v k a) (fun _ ↦ η) (w0 a) t))
    (hS_meas : ∀ t, Measurable (S t))
    (hS_ind : ∀ t, Indep (MeasurableSpace.comap (S t) inferInstance) (ℱ t) μ)
    (hS_law : ∀ t, Measure.map (S t) μ = Measure.pi (fun _ : Fin 1 ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hgrad_sm : StronglyMeasurable gradF) (hG_L2 : ∀ x : E, MemLp (fun ξ ↦ G x ξ) 2 ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x)
    (hv_L2 : ∀ t, MemLp (v t) 2 μ) (hvNeg1_L2 : MemLp vNeg1 2 μ)
    (hu_L2 : ∀ t, MemLp (u t) 2 μ)
    (hgrad_w_L2 : ∀ t, MemLp (fun a ↦
      gradF (sgdIter (fun k ↦ v k a) (fun _ ↦ η) (w0 a) t)) 2 μ)
    (hgrad_w0_L2 : MemLp (fun a ↦ gradF (w0 a + η • vNeg1 a)) 2 μ)
    (hmb_L2 : ∀ t, MemLp (fun a ↦
      minibatchGrad G (S t a) (sgdIter (fun k ↦ v k a) (fun _ ↦ η) (w0 a) t) -
      minibatchGrad G (S t a) (Nat.casesOn t (w0 a + η • vNeg1 a)
        (fun k ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k))) 2 μ)
    (hu_unbiased : ∀ t, μ[u t | ℱ t] =ᵐ[μ] fun a ↦
      gradF (sgdIter (fun k ↦ v k a) (fun _ ↦ η) (w0 a) t))
    (hu_var : ∀ t, μ[fun a ↦
      ‖u t a - gradF (sgdIter (fun k ↦ v k a) (fun _ ↦ η) (w0 a) t)‖ ^ 2 | ℱ t]
      ≤ᵐ[μ] fun _ ↦ σHat ^ 2) (t : ℕ) :
    let w := fun k a ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k
    let wPrev : ℕ → Ω → E := fun k ↦ Nat.casesOn k (fun a ↦ w0 a + η • vNeg1 a) w
    let vPrev : ℕ → Ω → E := fun k ↦ Nat.casesOn k vNeg1 v
    μ[fun a ↦ ‖v t a - gradF (w t a)‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun a ↦
      (1 - β) ^ 2 * ‖vPrev t a - gradF (wPrev t a)‖ ^ 2 +
        2 * (1 - β) ^ 2 * L ^ 2 * η ^ 2 * ‖vPrev t a‖ ^ 2 + 2 * β ^ 2 * σHat ^ 2 := by
  intro w wPrev vPrev
  have hvPrev_sm : StronglyMeasurable[ℱ t] (vPrev t) := by
    cases t with
    | zero => exact hvNeg1_sm
    | succ k => exact hv_sm k
  have hwPrev_meas : Measurable[ℱ t] (wPrev t) := by
    cases t with
    | zero => exact hwPrev0_meas
    | succ k => exact (hw_meas k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
  have hvPrev_L2 : MemLp (vPrev t) 2 μ := by
    cases t with
    | zero => exact hvNeg1_L2
    | succ k => exact hv_L2 k
  have hgrad_wp_L2 : MemLp (fun a ↦ gradF (wPrev t a)) 2 μ := by
    cases t with
    | zero => exact hgrad_w0_L2
    | succ k => exact hgrad_w_L2 k
  have hvar := hybridEst_cond_variance_le (ℱ.le t) Nat.one_pos G gradF β hL
    hvPrev_sm (hw_meas t) hwPrev_meas (hS_meas t) (hS_ind t) (hS_law t) hG_sm hgrad_sm
    hG_L2 hgrad_eq hvPrev_L2 (hu_L2 t) (hgrad_w_L2 t) hgrad_wp_L2
    (by cases t <;> exact hmb_L2 _)
    (hu_unbiased t) (hu_var t)
  have hdiff_norm : ∀ a : Ω, ‖w t a - wPrev t a‖ ^ 2 = η ^ 2 * ‖vPrev t a‖ ^ 2 := fun a ↦ by
    cases t with
    | zero =>
      change ‖sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) 0 - (w0 a + η • vNeg1 a)‖ ^ 2 =
        η ^ 2 * ‖vNeg1 a‖ ^ 2
      rw [sgdIter_zero, show w0 a - (w0 a + η • vNeg1 a) = -(η • vNeg1 a) by abel, norm_neg,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    | succ k =>
      change ‖sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) (k + 1) -
          sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k‖ ^ 2 =
        η ^ 2 * ‖v k a‖ ^ 2
      have hsuc : sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) (k + 1) =
          sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k - η • v k a := sgdIter_succ _ _ _ k
      rw [hsuc, show sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k - η • v k a -
          sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k = -(η • v k a) by abel, norm_neg,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  filter_upwards [hvar] with a ha
  have hveq : (fun a' ↦ ‖hybridEst G (S t a') β (u t a') (vPrev t a') (w t a') (wPrev t a') -
      gradF (w t a')‖ ^ 2) = fun a' ↦ ‖v t a' - gradF (w t a')‖ ^ 2 := by
    ext a'
    dsimp only [w, wPrev, vPrev]
    rw [hv_eq t a']
    cases t <;> rfl
  rw [← hveq]
  have halg : 2 * (1 - β) ^ 2 * L ^ 2 / (1 : ℕ) * ‖w t a - wPrev t a‖ ^ 2 =
      2 * (1 - β) ^ 2 * L ^ 2 * η ^ 2 * ‖vPrev t a‖ ^ 2 := by
    rw [hdiff_norm a]; norm_num; ring
  linarith [ha, halg]

/-- Convergence bound for single-loop hybrid variance-reduced SGD (line 971) valid for all
`0 < η ≤ 1 / L` when `c = hybridParamC L η` and
`(1 - β)^2 ≤ 1 - 2 * L^2 * η^2 / (1 - L * η + 2 * L^2 * η^2)`. -/
theorem hybrid_sgd_avg_grad_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℱ : Filtration ℕ mΩ}
    {L η β σHat FStar : ℝ} {F : E → ℝ} {g : E → E}
    {v : ℕ → Ω → E} {w0 vNeg1 : Ω → E} {eNeg1 : Ω → ℝ} (T : ℕ)
    (hLpos : 0 < L) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hβ : (1 - β) ^ 2 ≤ 1 - 2 * L ^ 2 * η ^ 2 / (1 - L * η + 2 * L ^ 2 * η ^ 2))
    (hFStar : ∀ x : E, FStar ≤ F x) (hL : TauCeti.HasLipschitzGrad L F g)
    (hw0_sm : StronglyMeasurable[ℱ 0] w0) (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (hv_L2 : ∀ t, MemLp (v t) 2 μ) (hvNeg1_L2 : MemLp vNeg1 2 μ)
    (hg_L2 : ∀ t, MemLp (fun a ↦ g (sgdIter (fun k ↦ v k a) (fun _ ↦ η) (w0 a) t)) 2 μ)
    (hF_int : ∀ t, Integrable (fun a ↦ F (sgdIter (fun k ↦ v k a)
      (fun _ ↦ η) (w0 a) t) - FStar) μ)
    (heNeg1_int : Integrable eNeg1 μ) (heNeg1_nn : 0 ≤ᵐ[μ] eNeg1)
    (hvar_rec : ∀ t : ℕ,
      let w := fun k a ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k
      let vPrev : ℕ → Ω → E := fun k ↦ Nat.casesOn k vNeg1 v
      let ePrev : ℕ → Ω → ℝ := fun k ↦ Nat.casesOn k eNeg1 (fun j a ↦ ‖v j a - g (w j a)‖ ^ 2)
      μ[fun a ↦ ‖v t a - g (w t a)‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun a ↦
        (1 - β) ^ 2 * ePrev t a +
          2 * (1 - β) ^ 2 * L ^ 2 * η ^ 2 * ‖vPrev t a‖ ^ 2 + 2 * β ^ 2 * σHat ^ 2) :
    let w := fun k a ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k
    let c := hybridParamC L η
    let D0 := fun a ↦ F (w0 a) - FStar + η * (1 - L * η) / 2 * ‖vNeg1 a‖ ^ 2 +
      (c - η) / 2 * eNeg1 a
    ((T : ℝ) + 1)⁻¹ * ∑ t ∈ range (T + 1), ∫ a, ‖g (w t a)‖ ^ 2 ∂μ ≤
      2 / (η * ((T : ℝ) + 1)) * ∫ a, D0 a ∂μ +
        (1 - L * η + 2 * L ^ 2 * η ^ 2) * β ^ 2 / (L ^ 2 * η ^ 2) * σHat ^ 2 := by
  intro w c D0
  obtain ⟨hc_ge, hc_pos, hcond1, hcond2⟩ := hybrid_param_conditions_satisfied hLpos hη_pos hη_le hβ
  have hrec := hybrid_lyapunov_isStochRecursiveEst hc_pos.le hcond1 hcond2 hL
    hw0_sm hv_sm hv_L2 hg_L2 hF_int heNeg1_nn hvar_rec
  let vPrev : ℕ → Ω → E := fun k ↦ Nat.casesOn k vNeg1 v
  let ePrev : ℕ → Ω → ℝ := fun k ↦ Nat.casesOn k eNeg1 (fun j a ↦ ‖v j a - g (w j a)‖ ^ 2)
  have hD_int : ∀ t, Integrable (fun a ↦ F (w t a) - FStar +
      η * (1 - L * η) / 2 * ‖vPrev t a‖ ^ 2 + (c - η) / 2 * ePrev t a) μ := fun t ↦ by
    have hv_sq : Integrable (fun a ↦ ‖vPrev t a‖ ^ 2) μ := by
      cases t with
      | zero => exact integrable_norm_sq_of_memLp hvNeg1_L2
      | succ k => exact integrable_norm_sq_of_memLp (hv_L2 k)
    have he_int : Integrable (ePrev t) μ := by
      cases t with
      | zero => exact heNeg1_int
      | succ k => exact integrable_norm_sq_of_memLp ((hv_L2 k).sub (hg_L2 k))
    exact ((hF_int t).add (hv_sq.const_mul _)).add (he_int.const_mul _)
  have hΔ_int : ∀ t, Integrable (fun a ↦ η / 2 * ‖g (w t a)‖ ^ 2) μ := fun t ↦
    (integrable_norm_sq_of_memLp (hg_L2 t)).const_mul (η / 2)
  have hE_int : ∀ t : ℕ, Integrable (fun _ : Ω ↦ c * β ^ 2 * σHat ^ 2) μ := fun _ ↦
    integrable_const _
  have hE_bd : ∀ t : ℕ, ∫ _ : Ω, (c * β ^ 2 * σHat ^ 2) ∂μ ≤
      (Real.sqrt (c * β ^ 2 * σHat ^ 2)) ^ 2 * 1 ^ 2 := fun _ ↦ by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, one_pow, mul_one,
      Real.sq_sqrt (by positivity)]
  have hLη_le : L * η ≤ 1 := (le_div_iff₀' hLpos).mp hη_le
  have hD_end : 0 ≤ ∫ a, (F (w (T + 1) a) - FStar +
      η * (1 - L * η) / 2 * ‖vPrev (T + 1) a‖ ^ 2 + (c - η) / 2 * ePrev (T + 1) a) ∂μ := by
    refine integral_nonneg fun a ↦ ?_
    have h1 : 0 ≤ F (w (T + 1) a) - FStar := sub_nonneg.mpr (hFStar _)
    have h2 : 0 ≤ η * (1 - L * η) / 2 * ‖vPrev (T + 1) a‖ ^ 2 := by
      exact mul_nonneg (div_nonneg (mul_nonneg hη_pos.le (sub_nonneg.mpr hLη_le)) zero_le_two)
        (sq_nonneg _)
    have h3 : 0 ≤ (c - η) / 2 * ePrev (T + 1) a := by
      dsimp [ePrev]; exact mul_nonneg (div_nonneg (sub_nonneg.mpr hc_ge) zero_le_two) (sq_nonneg _)
    exact add_nonneg (add_nonneg h1 h2) h3
  have hS : 0 < ∑ _t ∈ range (T + 1), (1 : ℝ) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]; positivity
  have havg := stochRecursiveEst_avg_rate hrec hD_int hΔ_int hE_int (ξ := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) hE_bd hD_end hS
  have hS_eq : ∑ _t ∈ range (T + 1), (1 : ℝ) = (T : ℝ) + 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; ring
  have hLHS_eq : ∑ t ∈ range (T + 1), (1 : ℝ) * ∫ a, (η / 2 * ‖g (w t a)‖ ^ 2) ∂μ =
      (η / 2) * ∑ t ∈ range (T + 1), ∫ a, ‖g (w t a)‖ ^ 2 ∂μ := by
    rw [mul_sum]; refine sum_congr rfl fun t _ ↦ by rw [one_mul, integral_const_mul]
  have hRHS_eq : ∑ _t ∈ range (T + 1), (1 : ℝ) * (Real.sqrt (c * β ^ 2 * σHat ^ 2)) ^ 2 =
      ((T : ℝ) + 1) * (c * β ^ 2 * σHat ^ 2) := by
    rw [sum_const, card_range, nsmul_eq_mul, one_mul, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hD0_eq : (fun a ↦ F (w 0 a) - FStar + η * (1 - L * η) / 2 * ‖vPrev 0 a‖ ^ 2 +
      (c - η) / 2 * ePrev 0 a) = D0 := by
    ext a
    dsimp only [w, vPrev, ePrev, D0]
    rw [sgdIter_zero]
    rfl
  rw [hS_eq, hLHS_eq, hRHS_eq, hD0_eq, one_mul, one_pow] at havg
  have hmul := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ 2 / η)
  have hl : 2 / η * (((T : ℝ) + 1)⁻¹ * (η / 2 * ∑ t ∈ range (T + 1), ∫ a, ‖g (w t a)‖ ^ 2 ∂μ)) =
      ((T : ℝ) + 1)⁻¹ * ∑ t ∈ range (T + 1), ∫ a, ‖g (w t a)‖ ^ 2 ∂μ := by
    field_simp [hη_pos.ne']
  have hr : 2 / η * ((∫ a, D0 a ∂μ) / ((T : ℝ) + 1) +
      1 / ((T : ℝ) + 1) * (((T : ℝ) + 1) * (c * β ^ 2 * σHat ^ 2))) =
      2 / (η * ((T : ℝ) + 1)) * ∫ a, D0 a ∂μ +
        (1 - L * η + 2 * L ^ 2 * η ^ 2) * β ^ 2 / (L ^ 2 * η ^ 2) * σHat ^ 2 := by
    have hT1 : (T : ℝ) + 1 ≠ 0 := by positivity
    dsimp [c]; rw [hybridParamC_def]
    field_simp [hLpos.ne', hη_pos.ne', hT1]
  linarith

/-- Erratum 7 counterexample (Section 3.3(d), lines 961, 971–972): for `L = 1` and
`η = 3 / 4 ∈ (0, 1 / L)`, we have `1 - L * η + 2 * L^2 * η^2 = 11 / 8 > 1`, so dropping that
polynomial factor from line 971 strictly underestimates the true bound whenever `β ≠ 0` and
`σHat ≠ 0`. -/
theorem hybrid_eta_poly_gt_one_counterexample :
    let L : ℝ := 1
    let η : ℝ := 3 / 4
    let β : ℝ := hybridBetaChoice L η
    let σHat : ℝ := 1
    let D0 : ℝ := 0
    0 < η ∧ η < 1 / L ∧ 1 < 1 - L * η + 2 * L ^ 2 * η ^ 2 ∧ β ≠ 0 ∧
      2 / (η * ((0 : ℝ) + 1)) * D0 + β ^ 2 * σHat ^ 2 / (L ^ 2 * η ^ 2) <
        2 / (η * ((0 : ℝ) + 1)) * D0 +
          (1 - L * η + 2 * L ^ 2 * η ^ 2) * β ^ 2 / (L ^ 2 * η ^ 2) * σHat ^ 2 := by
  intro L η β σHat D0
  have hβ : β = 9 / 11 := by
    dsimp [β, L, η]; rw [hybridBetaChoice_def]; norm_num
  rw [hβ]
  norm_num [L, η, σHat, D0]

/-- Repaired line 972 bound (Erratum 7, Section 3.3(d), lines 961, 971–972): under
`0 < η ≤ 1 / (2 * L)` (so `1 - L * η + 2 * L^2 * η^2 ≤ 1`) and `vNeg1 = v 0` with
`∫ eNeg1 ∂μ ≤ σNeg1^2`, line 972 holds literally. -/
theorem hybrid_sgd_avg_grad_sq_le_repaired_half {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℱ : Filtration ℕ mΩ}
    {L η β σHat σNeg1 FStar : ℝ} {F : E → ℝ} {g : E → E}
    {v : ℕ → Ω → E} {w0 : Ω → E} {eNeg1 : Ω → ℝ} (T : ℕ)
    (hLpos : 0 < L) (hη_pos : 0 < η) (hη_half : η ≤ 1 / (2 * L))
    (hβ : (1 - β) ^ 2 ≤ 1 - 2 * L ^ 2 * η ^ 2 / (1 - L * η + 2 * L ^ 2 * η ^ 2))
    (hFStar : ∀ x : E, FStar ≤ F x) (hL : TauCeti.HasLipschitzGrad L F g)
    (hw0_sm : StronglyMeasurable[ℱ 0] w0) (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (hv_L2 : ∀ t, MemLp (v t) 2 μ)
    (hg_L2 : ∀ t, MemLp (fun a ↦ g (sgdIter (fun k ↦ v k a) (fun _ ↦ η) (w0 a) t)) 2 μ)
    (hF_int : ∀ t, Integrable (fun a ↦ F (sgdIter (fun k ↦ v k a)
      (fun _ ↦ η) (w0 a) t) - FStar) μ)
    (heNeg1_int : Integrable eNeg1 μ) (heNeg1_nn : 0 ≤ᵐ[μ] eNeg1)
    (heNeg1_bd : ∫ a, eNeg1 a ∂μ ≤ σNeg1 ^ 2)
    (hvar_rec : ∀ t : ℕ,
      let w := fun k a ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k
      let vPrev : ℕ → Ω → E := fun k ↦ Nat.casesOn k (v 0) v
      let ePrev : ℕ → Ω → ℝ := fun k ↦ Nat.casesOn k eNeg1 (fun j a ↦ ‖v j a - g (w j a)‖ ^ 2)
      μ[fun a ↦ ‖v t a - g (w t a)‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun a ↦
        (1 - β) ^ 2 * ePrev t a +
          2 * (1 - β) ^ 2 * L ^ 2 * η ^ 2 * ‖vPrev t a‖ ^ 2 + 2 * β ^ 2 * σHat ^ 2) :
    let w := fun k a ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k
    ((T : ℝ) + 1)⁻¹ * ∑ t ∈ range (T + 1), ∫ a, ‖g (w t a)‖ ^ 2 ∂μ ≤
      2 * (∫ a, (F (w0 a) - FStar) ∂μ) / (η * ((T : ℝ) + 1)) +
        (∫ a, ‖v 0 a‖ ^ 2 ∂μ) / ((T : ℝ) + 1) +
        σNeg1 ^ 2 / (2 * L ^ 2 * η ^ 2 * ((T : ℝ) + 1)) +
        β ^ 2 * σHat ^ 2 / (L ^ 2 * η ^ 2) := by
  intro w
  have hη_le : η ≤ 1 / L := hη_half.trans (one_div_le_one_div_of_le hLpos (by linarith))
  have hbd := hybrid_sgd_avg_grad_sq_le T hLpos hη_pos hη_le hβ hFStar hL hw0_sm hv_sm
    hv_L2 (hv_L2 0) hg_L2 hF_int heNeg1_int heNeg1_nn hvar_rec
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hv0_sq : Integrable (fun a ↦ ‖v 0 a‖ ^ 2) μ := integrable_norm_sq_of_memLp (hv_L2 0)
  have hF0 : Integrable (fun a ↦ F (w0 a) - FStar) μ := by
    simpa only [sgdIter_zero] using hF_int 0
  let c := hybridParamC L η
  have hmulv_int : Integrable (fun a ↦ η * (1 - L * η) / 2 * ‖v 0 a‖ ^ 2) μ :=
    hv0_sq.const_mul _
  have hsum1_int : Integrable
      (fun a ↦ F (w0 a) - FStar + η * (1 - L * η) / 2 * ‖v 0 a‖ ^ 2) μ :=
    hF0.add hmulv_int
  have hmule_int : Integrable (fun a ↦ (c - η) / 2 * eNeg1 a) μ := heNeg1_int.const_mul _
  have hD0_int : ∫ a, (F (w0 a) - FStar + η * (1 - L * η) / 2 * ‖v 0 a‖ ^ 2 +
      (c - η) / 2 * eNeg1 a) ∂μ =
      ∫ a, (F (w0 a) - FStar) ∂μ + η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ +
        (c - η) / 2 * ∫ a, eNeg1 a ∂μ := by
    rw [integral_add hsum1_int hmule_int, integral_add hF0 hmulv_int,
      integral_const_mul, integral_const_mul]
  have hc_sub : c - η = (1 - L * η) / (2 * L ^ 2 * η) := by
    dsimp [c]; rw [hybridParamC_def]; field_simp [hLpos.ne', hη_pos.ne']; ring
  have hLη_half : 2 * L * η ≤ 1 := by
    have := (le_div_iff₀' (by positivity : 0 < 2 * L)).mp hη_half; linarith
  have hpoly_le : 1 - L * η + 2 * L ^ 2 * η ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg hLpos.le hη_pos.le) (sub_nonneg.mpr hLη_half)]
  have h1Lη_nn : 0 ≤ 1 - L * η := by linarith
  have h1Lη_le : 1 - L * η ≤ 1 := by linarith [mul_pos hLpos hη_pos]
  have hv0_nn : 0 ≤ ∫ a, ‖v 0 a‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hterm_v : 2 / (η * ((T : ℝ) + 1)) * (η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ) ≤
      (∫ a, ‖v 0 a‖ ^ 2 ∂μ) / ((T : ℝ) + 1) := by
    have heq : 2 / (η * ((T : ℝ) + 1)) * (η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ) =
        (1 - L * η) * ((∫ a, ‖v 0 a‖ ^ 2 ∂μ) / ((T : ℝ) + 1)) := by
      field_simp [hη_pos.ne', hT1_pos.ne']
    rw [heq]
    nlinarith [div_nonneg hv0_nn hT1_pos.le]
  have hterm_e : 2 / (η * ((T : ℝ) + 1)) * ((c - η) / 2 * ∫ a, eNeg1 a ∂μ) ≤
      σNeg1 ^ 2 / (2 * L ^ 2 * η ^ 2 * ((T : ℝ) + 1)) := by
    have hc_nn : 0 ≤ (c - η) / 2 := by rw [hc_sub]; positivity
    have hstep1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heNeg1_bd hc_nn)
      (by positivity : 0 ≤ 2 / (η * ((T : ℝ) + 1)))
    have heq : 2 / (η * ((T : ℝ) + 1)) * ((c - η) / 2 * σNeg1 ^ 2) =
        (1 - L * η) * (σNeg1 ^ 2 / (2 * L ^ 2 * η ^ 2 * ((T : ℝ) + 1))) := by
      rw [hc_sub]; field_simp [hLpos.ne', hη_pos.ne', hT1_pos.ne']
    have hstep2 : (1 - L * η) * (σNeg1 ^ 2 / (2 * L ^ 2 * η ^ 2 * ((T : ℝ) + 1))) ≤
        σNeg1 ^ 2 / (2 * L ^ 2 * η ^ 2 * ((T : ℝ) + 1)) := by
      nlinarith [div_nonneg (sq_nonneg σNeg1)
        (by positivity : 0 ≤ 2 * L ^ 2 * η ^ 2 * ((T : ℝ) + 1))]
    exact hstep1.trans (by linarith)
  have hterm_s : (1 - L * η + 2 * L ^ 2 * η ^ 2) * β ^ 2 / (L ^ 2 * η ^ 2) * σHat ^ 2 ≤
      β ^ 2 * σHat ^ 2 / (L ^ 2 * η ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hpoly_le
      (div_nonneg (mul_nonneg (sq_nonneg β) (sq_nonneg σHat)) (by positivity : 0 ≤ L ^ 2 * η ^ 2))
    linarith [show (1 - L * η + 2 * L ^ 2 * η ^ 2) * (β ^ 2 * σHat ^ 2 / (L ^ 2 * η ^ 2)) =
      (1 - L * η + 2 * L ^ 2 * η ^ 2) * β ^ 2 / (L ^ 2 * η ^ 2) * σHat ^ 2 by ring,
      show 1 * (β ^ 2 * σHat ^ 2 / (L ^ 2 * η ^ 2)) = β ^ 2 * σHat ^ 2 / (L ^ 2 * η ^ 2) by ring]
  dsimp only at hbd
  rw [hD0_int] at hbd
  have hexp : 2 / (η * ((T : ℝ) + 1)) * (∫ a, (F (w0 a) - FStar) ∂μ +
      η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ + (c - η) / 2 * ∫ a, eNeg1 a ∂μ) =
      2 * (∫ a, (F (w0 a) - FStar) ∂μ) / (η * ((T : ℝ) + 1)) +
        2 / (η * ((T : ℝ) + 1)) * (η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ) +
        2 / (η * ((T : ℝ) + 1)) * ((c - η) / 2 * ∫ a, eNeg1 a ∂μ) := by
    ring
  rw [hexp] at hbd
  linarith

/-- Explicit `O((T + 1)^(-2/3))` convergence rate of single-loop hybrid variance-reduced SGD
(lines 976–981) valid for EVERY `T : ℕ` with `η = 1 / (L * (T + 1)^(1/3))` and
`β = hybridBetaChoice L η`. -/
theorem hybrid_sgd_rate_two_thirds {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℱ : Filtration ℕ mΩ}
    {L σHat FStar : ℝ} {F : E → ℝ} {g : E → E}
    {v : ℕ → Ω → E} {w0 : Ω → E} {eNeg1 : Ω → ℝ} (T : ℕ)
    (hLpos : 0 < L) (hFStar : ∀ x : E, FStar ≤ F x)
    (hL : TauCeti.HasLipschitzGrad L F g)
    (hw0_sm : StronglyMeasurable[ℱ 0] w0) (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (hv_L2 : ∀ t, MemLp (v t) 2 μ)
    (hg_L2 : ∀ t, MemLp (fun a ↦ g (sgdIter (fun k ↦ v k a)
      (fun _ ↦ 1 / (L * ((T : ℝ) + 1) ^ (1 / 3 : ℝ))) (w0 a) t)) 2 μ)
    (hF_int : ∀ t, Integrable (fun a ↦ F (sgdIter (fun k ↦ v k a)
      (fun _ ↦ 1 / (L * ((T : ℝ) + 1) ^ (1 / 3 : ℝ))) (w0 a) t) - FStar) μ)
    (heNeg1_int : Integrable eNeg1 μ) (heNeg1_nn : 0 ≤ᵐ[μ] eNeg1)
    (heNeg1_bd : ∫ a, eNeg1 a ∂μ ≤ (((T : ℝ) + 1) ^ (1 / 3 : ℝ))⁻¹ ^ 2)
    (hvar_rec : ∀ t : ℕ,
      let η : ℝ := 1 / (L * ((T : ℝ) + 1) ^ (1 / 3 : ℝ))
      let β : ℝ := hybridBetaChoice L η
      let w := fun k a ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k
      let vPrev : ℕ → Ω → E := fun k ↦ Nat.casesOn k (v 0) v
      let ePrev : ℕ → Ω → ℝ := fun k ↦ Nat.casesOn k eNeg1 (fun j a ↦ ‖v j a - g (w j a)‖ ^ 2)
      μ[fun a ↦ ‖v t a - g (w t a)‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun a ↦
        (1 - β) ^ 2 * ePrev t a +
          2 * (1 - β) ^ 2 * L ^ 2 * η ^ 2 * ‖vPrev t a‖ ^ 2 + 2 * β ^ 2 * σHat ^ 2) :
    let η : ℝ := 1 / (L * ((T : ℝ) + 1) ^ (1 / 3 : ℝ))
    let w := fun k a ↦ sgdIter (fun j ↦ v j a) (fun _ ↦ η) (w0 a) k
    ((T : ℝ) + 1)⁻¹ * ∑ t ∈ range (T + 1), ∫ a, ‖g (w t a)‖ ^ 2 ∂μ ≤
      (2 * L * ∫ a, (F (w0 a) - FStar) ∂μ + ∫ a, ‖v 0 a‖ ^ 2 ∂μ +
        1 / 2 + 32 / 7 * σHat ^ 2) / ((T : ℝ) + 1) ^ (2 / 3 : ℝ) := by
  intro η w
  set x : ℝ := ((T : ℝ) + 1) ^ (1 / 3 : ℝ)
  have hT1_ge : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by linarith
  have hx_ge : 1 ≤ x := Real.one_le_rpow hT1_ge (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx_sq : x ^ 2 = ((T : ℝ) + 1) ^ (2 / 3 : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT1_pos.le]
    norm_num
  have hx_cu : x ^ 3 = (T : ℝ) + 1 := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT1_pos.le]
    norm_num
  have hx2_pos : 0 < x ^ 2 := by positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / L := by
    dsimp [η]
    exact one_div_le_one_div_of_le hLpos (by nlinarith)
  have hval := hybrid_beta_choice_valid hLpos hη_pos hη_le
  let β := hybridBetaChoice L η
  let c := hybridParamC L η
  have hbd := hybrid_sgd_avg_grad_sq_le T hLpos hη_pos hη_le hval.2.1 hFStar hL hw0_sm hv_sm
    hv_L2 (hv_L2 0) hg_L2 hF_int heNeg1_int heNeg1_nn hvar_rec
  have hv0_sq : Integrable (fun a ↦ ‖v 0 a‖ ^ 2) μ := integrable_norm_sq_of_memLp (hv_L2 0)
  have hF0 : Integrable (fun a ↦ F (w0 a) - FStar) μ := by
    simpa only [sgdIter_zero] using hF_int 0
  have hmulv_int : Integrable (fun a ↦ η * (1 - L * η) / 2 * ‖v 0 a‖ ^ 2) μ :=
    hv0_sq.const_mul _
  have hsum1_int : Integrable
      (fun a ↦ F (w0 a) - FStar + η * (1 - L * η) / 2 * ‖v 0 a‖ ^ 2) μ :=
    hF0.add hmulv_int
  have hmule_int : Integrable (fun a ↦ (c - η) / 2 * eNeg1 a) μ := heNeg1_int.const_mul _
  have hD0_int : ∫ a, (F (w0 a) - FStar + η * (1 - L * η) / 2 * ‖v 0 a‖ ^ 2 +
      (c - η) / 2 * eNeg1 a) ∂μ =
      ∫ a, (F (w0 a) - FStar) ∂μ + η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ +
        (c - η) / 2 * ∫ a, eNeg1 a ∂μ := by
    rw [integral_add hsum1_int hmule_int, integral_add hF0 hmulv_int,
      integral_const_mul, integral_const_mul]
  have hη_x : η = 1 / (L * x) := rfl
  have hLη_eq : L * η = x⁻¹ := by rw [hη_x]; field_simp [hLpos.ne', hx_pos.ne']
  have hc_sub : c - η = (1 - L * η) / (2 * L ^ 2 * η) := by
    dsimp [c]; rw [hybridParamC_def]; field_simp [hLpos.ne', hη_pos.ne']; ring
  have h1Lη_nn : 0 ≤ 1 - L * η := sub_nonneg.mpr ((le_div_iff₀' hLpos).mp hη_le)
  have h1Lη_le : 1 - L * η ≤ 1 := by linarith [mul_pos hLpos hη_pos]
  have ht1 : 2 / (η * ((T : ℝ) + 1)) * ∫ a, (F (w0 a) - FStar) ∂μ =
      (2 * L * ∫ a, (F (w0 a) - FStar) ∂μ) / x ^ 2 := by
    rw [← hx_cu, hη_x]; field_simp [hLpos.ne', hx_pos.ne']
  have hv0_nn : 0 ≤ ∫ a, ‖v 0 a‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have ht2 : 2 / (η * ((T : ℝ) + 1)) * (η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ) ≤
      (∫ a, ‖v 0 a‖ ^ 2 ∂μ) / x ^ 2 := by
    have heq : 2 / (η * ((T : ℝ) + 1)) * (η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ) =
        (1 - L * η) * ((∫ a, ‖v 0 a‖ ^ 2 ∂μ) / x ^ 3) := by
      rw [← hx_cu]; field_simp [hη_pos.ne', hx_pos.ne']
    rw [heq]
    have hdiv_le : (∫ a, ‖v 0 a‖ ^ 2 ∂μ) / x ^ 3 ≤ (∫ a, ‖v 0 a‖ ^ 2 ∂μ) / x ^ 2 :=
      div_le_div_of_nonneg_left hv0_nn hx2_pos (by nlinarith [hx_ge])
    calc (1 - L * η) * ((∫ a, ‖v 0 a‖ ^ 2 ∂μ) / x ^ 3)
        ≤ 1 * ((∫ a, ‖v 0 a‖ ^ 2 ∂μ) / x ^ 3) :=
          mul_le_mul_of_nonneg_right h1Lη_le (div_nonneg hv0_nn (by positivity))
      _ ≤ (∫ a, ‖v 0 a‖ ^ 2 ∂μ) / x ^ 2 := by linarith
  have ht3 : 2 / (η * ((T : ℝ) + 1)) * ((c - η) / 2 * ∫ a, eNeg1 a ∂μ) ≤ (1 / 2) / x ^ 2 := by
    have hc_nn : 0 ≤ (c - η) / 2 := by rw [hc_sub]; positivity
    have hstep1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heNeg1_bd hc_nn)
      (by positivity : 0 ≤ 2 / (η * ((T : ℝ) + 1)))
    have heq : 2 / (η * ((T : ℝ) + 1)) * ((c - η) / 2 * x⁻¹ ^ 2) =
        (1 - L * η) / (2 * x ^ 3) := by
      rw [hc_sub, ← hx_cu, hLη_eq, hη_x]; field_simp [hLpos.ne', hx_pos.ne']
    have hstep2 : (1 - L * η) / (2 * x ^ 3) ≤ (1 / 2) / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hx2_pos]
      nlinarith [hx_ge, h1Lη_le]
    exact hstep1.trans (by linarith)
  have ht4 : (1 - L * η + 2 * L ^ 2 * η ^ 2) * β ^ 2 / (L ^ 2 * η ^ 2) * σHat ^ 2 ≤
      (32 / 7 * σHat ^ 2) / x ^ 2 := by
    have hpoly : 7 / 8 ≤ 1 - L * η + 2 * L ^ 2 * η ^ 2 := by
      linarith [hybrid_quad_poly_ge (L * η), show (L * η) ^ 2 = L ^ 2 * η ^ 2 by ring]
    have hpoly_pos : 0 < 1 - L * η + 2 * L ^ 2 * η ^ 2 := by linarith
    have heq : (1 - L * η + 2 * L ^ 2 * η ^ 2) * β ^ 2 / (L ^ 2 * η ^ 2) * σHat ^ 2 =
        4 * (L * η) ^ 2 / (1 - L * η + 2 * L ^ 2 * η ^ 2) * σHat ^ 2 := by
      dsimp [β]; rw [hybridBetaChoice_def]
      field_simp [hLpos.ne', hη_pos.ne', hpoly_pos.ne']
      ring
    have hnum : 4 * (L * η) ^ 2 = 4 / x ^ 2 := by
      rw [hLη_eq, div_eq_mul_inv, inv_pow]
    rw [heq, hnum]
    have hinv_le : (1 - L * η + 2 * L ^ 2 * η ^ 2)⁻¹ ≤ (7 / 8 : ℝ)⁻¹ :=
      (inv_le_inv₀ hpoly_pos (by norm_num)).mpr hpoly
    have hfrac_le : (4 / x ^ 2) / (1 - L * η + 2 * L ^ 2 * η ^ 2) ≤ (32 / 7) / x ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 4 / x ^ 2)
      linarith [show (4 / x ^ 2) * (1 - L * η + 2 * L ^ 2 * η ^ 2)⁻¹ =
          (4 / x ^ 2) / (1 - L * η + 2 * L ^ 2 * η ^ 2) by ring,
        show (4 / x ^ 2) * (7 / 8 : ℝ)⁻¹ = (32 / 7) / x ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg σHat)
    linarith [show (32 / 7) / x ^ 2 * σHat ^ 2 = (32 / 7 * σHat ^ 2) / x ^ 2 by ring]
  dsimp only at hbd
  rw [hD0_int] at hbd
  have hexp : 2 / (η * ((T : ℝ) + 1)) * (∫ a, (F (w0 a) - FStar) ∂μ +
      η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ + (c - η) / 2 * ∫ a, eNeg1 a ∂μ) =
      2 / (η * ((T : ℝ) + 1)) * ∫ a, (F (w0 a) - FStar) ∂μ +
        2 / (η * ((T : ℝ) + 1)) * (η * (1 - L * η) / 2 * ∫ a, ‖v 0 a‖ ^ 2 ∂μ) +
        2 / (η * ((T : ℝ) + 1)) * ((c - η) / 2 * ∫ a, eNeg1 a ∂μ) := by ring
  rw [hexp] at hbd
  rw [← hx_sq]
  have hsum_rhs : (2 * L * ∫ a, (F (w0 a) - FStar) ∂μ) / x ^ 2 +
      (∫ a, ‖v 0 a‖ ^ 2 ∂μ) / x ^ 2 + (1 / 2) / x ^ 2 + (32 / 7 * σHat ^ 2) / x ^ 2 =
      (2 * L * ∫ a, (F (w0 a) - FStar) ∂μ + ∫ a, ‖v 0 a‖ ^ 2 ∂μ +
        1 / 2 + 32 / 7 * σHat ^ 2) / x ^ 2 := by ring
  linarith

end HybridSGD

/-! ### 2. Nontrivial joint-hypothesis stochastic convergence witness -/

section JointWitness

/-- Concrete nontrivial stochastic witness on the fair Bernoulli space `Fin 2`:
`F(w) = 1/2 * w^2`, `g(w) = w`, `L = 1`, `w0 = 1 ≠ 0`, `η_t = 1`, filtration `ℱ 0 = ⊥`,
`ℱ (t + 1) = ⊤`, and nonzero Rademacher noise at step `0` (`σ^2 = 1`), jointly satisfying all
hypotheses and the conclusion of `sgd_smooth_nonconvex_avg_rate`. -/
theorem stochastic_sgd_joint_witness (T : ℕ) :
    let μ : Measure (Fin 2) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
    let F : ℝ → ℝ := fun w ↦ w ^ 2 / 2
    let g : ℝ → ℝ := id
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
      { seq := fun t ↦ match t with | 0 => ⊥ | _ + 1 => ⊤
        mono' := fun {i j} hij ↦ by
          cases i with
          | zero => cases j <;> simp
          | succ i =>
            obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
            exact le_rfl
        le' := fun t ↦ by
          cases t
          · exact bot_le
          · exact le_of_eq (le_antisymm (fun s _ ↦ .of_discrete) le_top) }
    let w0 : Fin 2 → ℝ := fun _ ↦ 1
    let rademacher : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 else -1
    let v : ℕ → Fin 2 → ℝ := fun t a ↦
      match t with
      | 0 => 1 + rademacher a
      | 1 => -rademacher a
      | _ + 2 => 0
    let η : ℕ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure μ ∧ TauCeti.HasLipschitzGrad 1 F g ∧
      (∀ x : ℝ, (0 : ℝ) ≤ F x) ∧
      (∀ t, μ[v t | ℱ t] =ᵐ[μ] fun a ↦ g (sgdIter (fun k ↦ v k a) η (w0 a) t)) ∧
      (∀ t, μ[fun a ↦ ‖v t a - g (sgdIter (fun k ↦ v k a) η (w0 a) t)‖ ^ 2 | ℱ t] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ 2) ∧
      (∫ a, ‖v 0 a - g (w0 a)‖ ^ 2 ∂μ = 1) ∧
      ((∑ t ∈ range (T + 1), η t * (1 - 1 * η t / 2))⁻¹ *
          ∑ t ∈ range (T + 1), (η t * (1 - 1 * η t / 2)) *
            ∫ a, ‖g (sgdIter (fun k ↦ v k a) η (w0 a) t)‖ ^ 2 ∂μ ≤
        (∫ a, (F (w0 a) - 0) ∂μ) / (∑ t ∈ range (T + 1), η t * (1 - 1 * η t / 2)) +
          (1 * (1 : ℝ) ^ 2 / 2) / (∑ t ∈ range (T + 1), η t * (1 - 1 * η t / 2)) *
            ∑ t ∈ range (T + 1), (η t) ^ 2) := by
  intro μ F g ℱ w0 rademacher v η
  have htop : (⊤ : MeasurableSpace (Fin 2)) = (inferInstance : MeasurableSpace (Fin 2)) :=
    le_antisymm (fun s _ ↦ .of_discrete) le_top
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hint_two : ∀ φ : Fin 2 → ℝ, ∫ a, φ a ∂μ = (2⁻¹ : ℝ) * (φ 0 + φ 1) := fun φ ↦ by
    rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
    simp
  have hLip : TauCeti.HasLipschitzGrad 1 F g := by
    simpa only [Real.norm_eq_abs, sq_abs] using TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  have hF0 : ∀ x : ℝ, (0 : ℝ) ≤ F x := fun x ↦ by dsimp [F]; positivity
  have hv_iter1 : ∀ a : Fin 2, sgdIter (fun k ↦ v k a) η (w0 a) 1 = -rademacher a := fun a ↦ by
    rw [sgdIter_succ, sgdIter_zero]; dsimp [v, η, w0]; ring
  have hv_iter2 : ∀ k a, sgdIter (fun k ↦ v k a) η (w0 a) (k + 2) = 0 := by
    intro k a
    induction k with
    | zero =>
      rw [sgdIter_succ, hv_iter1 a]; dsimp [v, η]; ring
    | succ m ih =>
      rw [sgdIter_succ, ih]; dsimp [v, η]; ring
  have hv_match : ∀ k a, v (k + 1) a = g (sgdIter (fun j ↦ v j a) η (w0 a) (k + 1)) := by
    intro k a
    cases k with
    | zero => rw [hv_iter1 a]; rfl
    | succ m => rw [hv_iter2 m a]; rfl
  have hunbiased : ∀ t, μ[v t | ℱ t] =ᵐ[μ] fun a ↦ g (sgdIter (fun k ↦ v k a) η (w0 a) t) := by
    intro t
    cases t with
    | zero =>
      have : IsProbabilityMeasure μ := hprob
      have hbot : μ[v 0 | ⊥] = fun _ ↦ ∫ a, v 0 a ∂μ := condExp_bot (v 0)
      change μ[v 0 | ⊥] =ᵐ[μ] fun a ↦ g (sgdIter (fun k ↦ v k a) η (w0 a) 0)
      rw [hbot]
      refine ae_of_all μ fun a ↦ ?_
      dsimp only
      rw [hint_two, sgdIter_zero]
      dsimp [v, g, w0, rademacher]
      norm_num
    | succ k =>
      have hv_sm : StronglyMeasurable[ℱ (k + 1)] (v (k + 1)) := by
        change StronglyMeasurable[⊤] (v (k + 1))
        rw [htop]
        exact StronglyMeasurable.of_discrete
      rw [condExp_of_stronglyMeasurable (ℱ.le (k + 1)) hv_sm Integrable.of_finite]
      exact ae_of_all μ fun a ↦ hv_match k a
  have hvar : ∀ t, μ[fun a ↦ ‖v t a - g (sgdIter (fun k ↦ v k a) η (w0 a) t)‖ ^ 2 | ℱ t]
      ≤ᵐ[μ] fun _ ↦ (1 : ℝ) ^ 2 := by
    intro t
    have hconst : (fun a ↦ ‖v t a - g (sgdIter (fun k ↦ v k a) η (w0 a) t)‖ ^ 2) =
        fun a ↦ if t = 0 then (1 : ℝ) else 0 := by
      ext a
      cases t with
      | zero =>
        rw [sgdIter_zero]
        dsimp [v, g, w0, rademacher]
        split_ifs <;> norm_num
      | succ k =>
        rw [hv_match k a, sub_self, norm_zero, zero_pow two_ne_zero]
        rfl
    rw [hconst]
    cases t with
    | zero =>
      simp only [↓reduceIte]
      have hce : μ[fun _ : Fin 2 ↦ (1 : ℝ) | ℱ 0] = fun _ ↦ 1 :=
        condExp_const (ℱ.le 0) (1 : ℝ)
      rw [hce]
      exact ae_of_all μ fun _ ↦ by norm_num
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hce : μ[fun _ : Fin 2 ↦ (0 : ℝ) | ℱ (k + 1)] = fun _ ↦ 0 :=
        condExp_const (ℱ.le (k + 1)) (0 : ℝ)
      rw [hce]
      exact ae_of_all μ fun _ ↦ by norm_num
  have hv0_var : ∫ a, ‖v 0 a - g (w0 a)‖ ^ 2 ∂μ = 1 := by
    rw [hint_two]
    dsimp [v, g, w0, rademacher]
    norm_num
  have hv_sm_all : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t) := fun t ↦ by
    change StronglyMeasurable[⊤] (v t)
    rw [htop]
    exact StronglyMeasurable.of_discrete
  have hrate := sgd_smooth_nonconvex_avg_rate (ℱ := ℱ) (σ := 1) (FStar := 0) (T := T) hLip
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ by norm_num) hF0 stronglyMeasurable_const
    hv_sm_all (fun _ ↦ MemLp.of_discrete) (fun _ ↦ Integrable.of_finite) hunbiased hvar
  exact ⟨hprob, hLip, hF0, hunbiased, hvar, hv0_var, hrate⟩

end JointWitness

end Papers.arxiv_2212_09413

end
