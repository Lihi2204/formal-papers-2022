module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Pinelis's Maximal Inequality in Real Hilbert Spaces

Self-contained proof of Pinelis's infinite- and finite-horizon maximal exponential inequalities
for martingales taking values in a complete real inner product space, building on Ville's maximal
inequality from `PaperLib.Statistics.Sequential.Ville`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.martingale_measureReal_exists_norm_ge_le`: infinite-horizon Pinelis
  maximal martingale tail bound in a complete real inner product space.
* `Papers.arxiv_2204_09787.martingale_measureReal_exists_le_norm_ge_le`: finite-horizon Pinelis
  maximal martingale tail bound in a complete real inner product space.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2204_09787

section AnalyticHelpers

private lemma cosh_le_exp_sq_half (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq t

private lemma exp_le_two_mul_cosh (t : ℝ) : Real.exp t ≤ 2 * Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

private lemma cosh_norm_add_le_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {b : ℝ} (hb_pos : 0 < b) (hy : ‖y‖ ≤ b) {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * Real.cosh (lam * b) +
        (@ite ℝ (x = 0) (Classical.propDecidable _) 0
          (Real.sinh (lam * ‖x‖) * Real.sinh (lam * b) / (b * ‖x‖))) *
          ⟪x, y⟫_ℝ := by
  classical
  let α : ℝ := if x = 0 then 0 else ⟪x, y⟫_ℝ / ‖x‖
  have hα_abs : |α| ≤ b := by
    by_cases hx : x = 0
    · simp only [α, hx, ↓reduceIte, abs_zero]
      exact hb_pos.le
    · simp only [α, hx, ↓reduceIte, abs_div, abs_of_pos (norm_pos_iff.mpr hx)]
      have hxy : |⟪x, y⟫_ℝ| ≤ ‖x‖ * b :=
        (abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x))
      rw [div_le_iff₀ (norm_pos_iff.mpr hx)]
      exact hxy.trans_eq (mul_comm _ _)
  have hα_bounds : -b ≤ α ∧ α ≤ b := abs_le.mp hα_abs
  let p₁ : ℝ := (b + α) / (2 * b)
  let p₂ : ℝ := (b - α) / (2 * b)
  have hp₁ : 0 ≤ p₁ := div_nonneg (by linarith [hα_bounds.1]) (by linarith)
  have hp₂ : 0 ≤ p₂ := div_nonneg (by linarith [hα_bounds.2]) (by linarith)
  have hp_sum : p₁ + p₂ = 1 := by
    dsimp only [p₁, p₂]
    field_simp
    ring
  have hα_norm : α * ‖x‖ = ⟪x, y⟫_ℝ := by
    by_cases hx : x = 0
    · simp [α, hx]
    · simp only [α, hx, ↓reduceIte]
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)
  have hquad_eq : p₁ * (‖x‖ + b) ^ 2 + p₂ * (‖x‖ - b) ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + b ^ 2 := by
    rw [← hα_norm]
    dsimp only [p₁, p₂]
    field_simp
    ring
  have hquad_le : ‖x + y‖ ^ 2 ≤ p₁ * (‖x‖ + b) ^ 2 + p₂ * (‖x‖ - b) ^ 2 := by
    rw [hquad_eq, norm_add_sq_real]
    have hysq : ‖y‖ ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
    linarith
  have hterm : ∀ m : ℕ,
      (lam * ‖x + y‖) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤
        p₁ * ((lam * (‖x‖ + b)) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) +
          p₂ * ((lam * (‖x‖ - b)) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := fun m ↦ by
    have hpow1 : (‖x + y‖ ^ 2) ^ m ≤ (p₁ * (‖x‖ + b) ^ 2 + p₂ * (‖x‖ - b) ^ 2) ^ m :=
      pow_le_pow_left₀ (sq_nonneg _) hquad_le m
    have hpow2 : (p₁ * (‖x‖ + b) ^ 2 + p₂ * (‖x‖ - b) ^ 2) ^ m ≤
        p₁ * ((‖x‖ + b) ^ 2) ^ m + p₂ * ((‖x‖ - b) ^ 2) ^ m := by
      simpa only [smul_eq_mul] using
        (convexOn_pow m).2 (Set.mem_Ici.mpr (sq_nonneg (‖x‖ + b)))
          (Set.mem_Ici.mpr (sq_nonneg (‖x‖ - b))) hp₁ hp₂ hp_sum
    have hpow : ‖x + y‖ ^ (2 * m) ≤
        p₁ * (‖x‖ + b) ^ (2 * m) + p₂ * (‖x‖ - b) ^ (2 * m) := by
      simpa only [← pow_mul, mul_comm 2 m] using hpow1.trans hpow2
    have hfac : 0 ≤ lam ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hfac
    have hrew1 : lam ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) * ‖x + y‖ ^ (2 * m) =
        (lam * ‖x + y‖) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
      rw [mul_pow]
      ring
    have hrew2 : lam ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) *
        (p₁ * (‖x‖ + b) ^ (2 * m) + p₂ * (‖x‖ - b) ^ (2 * m)) =
        p₁ * ((lam * (‖x‖ + b)) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) +
          p₂ * ((lam * (‖x‖ - b)) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
      rw [mul_pow, mul_pow]
      ring
    rwa [hrew1, hrew2] at hmul
  have hsum := hasSum_le hterm (Real.hasSum_cosh (lam * ‖x + y‖))
    (((Real.hasSum_cosh (lam * (‖x‖ + b))).mul_left p₁).add
      ((Real.hasSum_cosh (lam * (‖x‖ - b))).mul_left p₂))
  have hcosh_id : p₁ * Real.cosh (lam * (‖x‖ + b)) + p₂ * Real.cosh (lam * (‖x‖ - b)) =
      Real.cosh (lam * ‖x‖) * Real.cosh (lam * b) +
        (if x = 0 then 0 else Real.sinh (lam * ‖x‖) * Real.sinh (lam * b) / (b * ‖x‖)) *
          ⟪x, y⟫_ℝ := by
    have hadd : lam * (‖x‖ + b) = lam * ‖x‖ + lam * b := by ring
    have hsub : lam * (‖x‖ - b) = lam * ‖x‖ - lam * b := by ring
    rw [hadd, hsub, Real.cosh_add, Real.cosh_sub]
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte, α, p₁, p₂, inner_zero_left, mul_zero, add_zero]
      field_simp
      ring
    · simp only [hx, ↓reduceIte, α, p₁, p₂]
      field_simp
      ring
  exact hsum.trans_eq hcosh_id

private lemma cosh_norm_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {b : ℝ} (hy : ‖y‖ ≤ b) {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.cosh (lam * ‖x + y‖) ≤
      Real.cosh (lam * ‖x‖) * Real.cosh (lam * b) +
        (@ite ℝ (x = 0) (Classical.propDecidable _) 0
          (Real.sinh (lam * ‖x‖) * Real.sinh (lam * b) / (b * ‖x‖))) *
          ⟪x, y⟫_ℝ := by
  classical
  have hb : 0 ≤ b := (norm_nonneg y).trans hy
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hy0 : y = 0 := norm_le_zero_iff.mp hy
    subst hy0
    simp
  · exact cosh_norm_add_le_of_pos x y hb_pos hy hlam

end AnalyticHelpers

section ExponentialSupermartingale

private def hilbertExpProcess {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (b : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.cosh (lam * ‖M n ω‖) * Real.exp (-(lam ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2)

private lemma hilbertExpProcess_nonneg {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (b : ℕ → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ hilbertExpProcess M b lam n ω :=
  mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le

private lemma hilbertExpProcess_zero_of_eq_zero {Ω E : Type*} [NormedAddCommGroup E]
    {M : ℕ → Ω → E} (b : ℕ → ℝ) (lam : ℝ) {ω : Ω} (hM0 : M 0 ω = 0) :
    hilbertExpProcess M b lam 0 ω = 1 := by
  simp [hilbertExpProcess, hM0]

private lemma integral_hilbertExpProcess_zero {Ω E : Type*} [NormedAddCommGroup E]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ → Ω → E} (hM0 : M 0 =ᵐ[μ] 0) (b : ℕ → ℝ) (lam : ℝ) :
    ∫ ω, hilbertExpProcess M b lam 0 ω ∂μ = 1 := by
  have h0 : hilbertExpProcess M b lam 0 =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hM0] with ω hω
    exact hilbertExpProcess_zero_of_eq_zero b lam hω
  rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma ae_norm_le_sum_range {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] {M : ℕ → Ω → E} (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖M n ω‖ ≤ ∑ k ∈ Finset.range n, b k := by
  induction n with
  | zero =>
    filter_upwards [hM0] with ω hω
    simp [hω]
  | succ k ih =>
    filter_upwards [ih, hb k] with ω h1 h2
    have htri : ‖M (k + 1) ω‖ ≤ ‖M k ω‖ + ‖M (k + 1) ω - M k ω‖ := by
      simpa only [add_sub_cancel] using norm_add_le (M k ω) (M (k + 1) ω - M k ω)
    rw [Finset.sum_range_succ]
    linarith

private lemma opNorm_innerSL_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ by
    change ‖⟪x, v⟫_ℝ‖ ≤ ‖x‖ * ‖v‖
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm x v

private lemma continuous_cosh_slope_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (lam b' : ℝ) (hlam : 0 ≤ lam) (hb' : 0 ≤ b') :
    Continuous (fun x : E ↦
      @ite (E →L[ℝ] ℝ) (x = 0) (Classical.propDecidable _) 0
        ((Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) • innerSL ℝ x)) := by
  classical
  let Φ : E → (E →L[ℝ] ℝ) := fun x ↦
    @ite (E →L[ℝ] ℝ) (x = 0) (Classical.propDecidable _) 0
      ((Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) • innerSL ℝ x)
  change Continuous Φ
  rcases eq_or_lt_of_le hb' with rfl | hb'_pos
  · have hzero : Φ = fun _ ↦ (0 : E →L[ℝ] ℝ) := by
      ext x v
      simp [Φ]
    rw [hzero]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hcont0 : ContinuousAt
          (fun x : E ↦ Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / b') 0 :=
        Continuous.continuousAt (by fun_prop)
      have h0_val : Real.sinh (lam * ‖(0 : E)‖) * Real.sinh (lam * b') / b' = 0 := by simp
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.eventually_nhds_iff_ball.mp (Metric.tendsto_nhds.mp hcont0 ε hε)
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨δ, hδ, fun x hx_dist ↦ ?_⟩
      have hbound : ‖Φ x - Φ 0‖ ≤ Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / b' := by
        have hΦ0 : Φ 0 = 0 := by simp [Φ]
        rw [hΦ0, sub_zero]
        by_cases hx : x = 0
        · simp [Φ, hx]
        · simp only [Φ, hx, ↓reduceIte, norm_smul, Real.norm_eq_abs]
          have hsinh1 : 0 ≤ Real.sinh (lam * ‖x‖) :=
            Real.sinh_nonneg_iff.mpr (mul_nonneg hlam (norm_nonneg x))
          have hsinh2 : 0 ≤ Real.sinh (lam * b') :=
            Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hb'_pos.le)
          have hden : 0 < b' * ‖x‖ := mul_pos hb'_pos (norm_pos_iff.mpr hx)
          rw [abs_of_nonneg (div_nonneg (mul_nonneg hsinh1 hsinh2) hden.le)]
          calc (Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) * ‖innerSL ℝ x‖
              ≤ (Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) * ‖x‖ :=
                mul_le_mul_of_nonneg_left (opNorm_innerSL_le x)
                  (div_nonneg (mul_nonneg hsinh1 hsinh2) hden.le)
            _ = Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / b' := by
                have hxne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
                field_simp
      have hdist_val : Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / b' < ε := by
        have hb := hball x hx_dist
        dsimp only at hb
        rw [h0_val, Real.dist_eq, sub_zero] at hb
        exact (le_abs_self _).trans_lt hb
      rw [dist_eq_norm]
      exact hbound.trans_lt hdist_val
    · have hcont_on : ContinuousAt
          (fun x : E ↦ (Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) •
            innerSL ℝ x) x₀ := by
        have hinner : ContinuousAt (fun x : E ↦ innerSL ℝ x) x₀ :=
          (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.continuousAt
        have hden : b' * ‖x₀‖ ≠ 0 := mul_ne_zero hb'_pos.ne' (norm_ne_zero_iff.mpr hx₀)
        have hnum : ContinuousAt (fun x : E ↦ Real.sinh (lam * ‖x‖) * Real.sinh (lam * b')) x₀ :=
          Continuous.continuousAt (by fun_prop)
        have hdenom : ContinuousAt (fun x : E ↦ b' * ‖x‖) x₀ :=
          Continuous.continuousAt (by fun_prop)
        exact (hnum.div hdenom hden).smul hinner
      refine hcont_on.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm

private lemma supermartingale_hilbertExpProcess
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Supermartingale (hilbertExpProcess M b lam) ℱ μ := by
  classical
  let Z := hilbertExpProcess M b lam
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by
    obtain ⟨ω₀, hω₀⟩ := (hb k).exists
    exact (norm_nonneg _).trans hω₀
  have hsum_nn : ∀ k, 0 ≤ ∑ j ∈ Finset.range k, b j :=
    fun k ↦ Finset.sum_nonneg fun j _ ↦ hb_nn j
  have hadp : StronglyAdapted ℱ Z := fun n ↦ by
    have hcont : Continuous (fun x : E ↦ Real.cosh (lam * ‖x‖) *
        Real.exp (-(lam ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2)) := by fun_prop
    change StronglyMeasurable[ℱ n] (fun ω ↦ Real.cosh (lam * ‖M n ω‖) *
      Real.exp (-(lam ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2))
    exact hcont.comp_stronglyMeasurable (hM.stronglyMeasurable n)
  have hintZ : ∀ n, Integrable (Z n) μ := fun n ↦ by
    let B_n : ℝ := Real.cosh (lam * ∑ k ∈ Finset.range n, b k)
    refine Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable B_n ?_
    filter_upwards [ae_norm_le_sum_range hM0 hb n] with ω hω
    rw [Real.norm_of_nonneg (hilbertExpProcess_nonneg M b lam n ω), hilbertExpProcess]
    have hcosh : Real.cosh (lam * ‖M n ω‖) ≤ B_n := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam (norm_nonneg _)),
        abs_of_nonneg (mul_nonneg hlam (hsum_nn n))]
      exact mul_le_mul_of_nonneg_left hω hlam
    have hexp : Real.exp (-(lam ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsq_nn : 0 ≤ ∑ k ∈ Finset.range n, b k ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ sq_nonneg (b k)
      have hprod : 0 ≤ (lam ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2 := by positivity
      linarith
    exact (mul_le_of_le_one_right (Real.cosh_pos _).le hexp).trans hcosh
  refine supermartingale_nat hadp hintZ fun k ↦ ?_
  let b' : ℝ := b k
  have hb' : 0 ≤ b' := hb_nn k
  have hsum_k_nn : 0 ≤ ∑ j ∈ Finset.range k, b j := hsum_nn k
  let E_k : ℝ := Real.exp (-(lam ^ 2 / 2) * ∑ j ∈ Finset.range k, b j ^ 2)
  let E_k1 : ℝ := Real.exp (-(lam ^ 2 / 2) * ∑ j ∈ Finset.range (k + 1), b j ^ 2)
  have hE_eq : E_k1 = E_k * Real.exp (-(lam * b') ^ 2 / 2) := by
    dsimp only [E_k1, E_k, b']
    rw [Finset.sum_range_succ, ← Real.exp_add]
    congr 1
    ring
  have hcosh_exp : Real.cosh (lam * b') * Real.exp (-(lam * b') ^ 2 / 2) ≤ 1 := by
    calc Real.cosh (lam * b') * Real.exp (-(lam * b') ^ 2 / 2)
        ≤ Real.exp ((lam * b') ^ 2 / 2) * Real.exp (-(lam * b') ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (cosh_le_exp_sq_half (lam * b')) (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add]
          ring_nf
          exact Real.exp_zero
  let Φ : E → (E →L[ℝ] ℝ) := fun x ↦
    @ite (E →L[ℝ] ℝ) (x = 0) (Classical.propDecidable _) 0
      ((Real.sinh (lam * ‖x‖) * Real.sinh (lam * b') / (b' * ‖x‖)) • innerSL ℝ x)
  let U : Ω → (E →L[ℝ] ℝ) := fun ω ↦ E_k1 • Φ (M k ω)
  let Δ : Ω → E := fun ω ↦ M (k + 1) ω - M k ω
  let B_eval : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  have hΦ_cont : Continuous Φ := continuous_cosh_slope_clm lam b' hlam hb'
  have hU_meas : StronglyMeasurable[ℱ k] U := by
    change StronglyMeasurable[ℱ k] (fun ω ↦ E_k1 • Φ (M k ω))
    exact (hΦ_cont.comp_stronglyMeasurable (hM.stronglyMeasurable k)).const_smul E_k1
  have hΔ_meas : StronglyMeasurable Δ :=
    ((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
      ((hM.stronglyMeasurable k).mono (ℱ.le k))
  have hUΔ_meas : StronglyMeasurable (fun ω ↦ (U ω) (Δ ω)) :=
    B_eval.continuous₂.comp_stronglyMeasurable ((hU_meas.mono (ℱ.le k)).prodMk hΔ_meas)
  have hU_bdd : ∀ᵐ ω ∂μ, ‖U ω‖ ≤
      E_k1 * (Real.sinh (lam * ∑ j ∈ Finset.range k, b j) * Real.sinh (lam * b') / b') := by
    filter_upwards [ae_norm_le_sum_range hM0 hb k] with ω hω
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases eq_or_lt_of_le hb' with hb'0 | hb'_pos
    · have h0 : Φ (M k ω) = 0 := by
        ext v
        simp [Φ, ← hb'0]
      rw [h0, norm_zero]
      positivity
    · by_cases hMk0 : M k ω = 0
      · simp only [Φ, hMk0, ↓reduceIte, norm_zero]
        positivity
      · simp only [Φ, hMk0, ↓reduceIte, norm_smul, Real.norm_eq_abs]
        have hsinh1 : 0 ≤ Real.sinh (lam * ‖M k ω‖) :=
          Real.sinh_nonneg_iff.mpr (mul_nonneg hlam (norm_nonneg _))
        have hsinh2 : 0 ≤ Real.sinh (lam * b') :=
          Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hb'_pos.le)
        have hden : 0 < b' * ‖M k ω‖ := mul_pos hb'_pos (norm_pos_iff.mpr hMk0)
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hsinh1 hsinh2) hden.le)]
        have h1 : (Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / (b' * ‖M k ω‖)) *
            ‖innerSL ℝ (M k ω)‖ ≤
            Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / b' := by
          calc (Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / (b' * ‖M k ω‖)) *
                ‖innerSL ℝ (M k ω)‖
              ≤ (Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / (b' * ‖M k ω‖)) * ‖M k ω‖ :=
                mul_le_mul_of_nonneg_left (opNorm_innerSL_le (M k ω))
                  (div_nonneg (mul_nonneg hsinh1 hsinh2) hden.le)
            _ = Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / b' := by
                have hxne : ‖M k ω‖ ≠ 0 := norm_ne_zero_iff.mpr hMk0
                field_simp
        have h2 : Real.sinh (lam * ‖M k ω‖) ≤ Real.sinh (lam * ∑ j ∈ Finset.range k, b j) :=
          Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left hω hlam)
        exact h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 hsinh2) hb'_pos.le)
  have hUΔ_int : Integrable (fun ω ↦ (U ω) (Δ ω)) μ := by
    let C_U : ℝ := E_k1 * (Real.sinh (lam * ∑ j ∈ Finset.range k, b j) * Real.sinh (lam * b') / b')
    refine Integrable.of_bound hUΔ_meas.aestronglyMeasurable (C_U * b k) ?_
    filter_upwards [hU_bdd, hb k] with ω hUω hΔω
    calc ‖(U ω) (Δ ω)‖ ≤ ‖U ω‖ * ‖Δ ω‖ := (U ω).le_opNorm (Δ ω)
      _ ≤ C_U * b k := mul_le_mul hUω hΔω (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg
            (Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hsum_k_nn))
            (Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hb'))) hb'))
  have hpt : Z (k + 1) ≤ᵐ[μ] Z k + fun ω ↦ (U ω) (Δ ω) := by
    filter_upwards [hb k] with ω hω
    have hcosh := cosh_norm_add_le (M k ω) (Δ ω) hω hlam
    have hadd_eq : M k ω + Δ ω = M (k + 1) ω := add_sub_cancel (M k ω) (M (k + 1) ω)
    rw [hadd_eq] at hcosh
    simp only [Z, Pi.add_apply, hilbertExpProcess]
    change Real.cosh (lam * ‖M (k + 1) ω‖) * E_k1 ≤
      Real.cosh (lam * ‖M k ω‖) * E_k + (U ω) (Δ ω)
    rw [mul_comm _ E_k1, mul_comm _ E_k]
    have hE1_nn : 0 ≤ E_k1 := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hcosh hE1_nn
    have h2 : E_k1 * (Real.cosh (lam * ‖M k ω‖) * Real.cosh (lam * b')) ≤
        E_k * Real.cosh (lam * ‖M k ω‖) := by
      rw [hE_eq]
      calc (E_k * Real.exp (-(lam * b') ^ 2 / 2)) *
            (Real.cosh (lam * ‖M k ω‖) * Real.cosh (lam * b'))
          = (Real.cosh (lam * b') * Real.exp (-(lam * b') ^ 2 / 2)) *
              (E_k * Real.cosh (lam * ‖M k ω‖)) := by ring
        _ ≤ 1 * (E_k * Real.cosh (lam * ‖M k ω‖)) :=
            mul_le_mul_of_nonneg_right hcosh_exp
              (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
        _ = E_k * Real.cosh (lam * ‖M k ω‖) := one_mul _
    have h3 : E_k1 * ((@ite ℝ (M k ω = 0) (Classical.propDecidable _) 0
        (Real.sinh (lam * ‖M k ω‖) * Real.sinh (lam * b') / (b' * ‖M k ω‖))) *
        ⟪M k ω, Δ ω⟫_ℝ) = (U ω) (Δ ω) := by
      by_cases hMk0 : M k ω = 0
      · simp [U, Φ, hMk0]
      · simp only [U, Φ, hMk0, ↓reduceIte, smul_apply, smul_eq_mul]
        rfl
    linarith
  have hce_mono : μ[Z (k + 1) | ℱ k] ≤ᵐ[μ] μ[Z k + fun ω ↦ (U ω) (Δ ω) | ℱ k] :=
    condExp_mono (hintZ (k + 1)) ((hintZ k).add hUΔ_int) hpt
  have hce_add : μ[Z k + fun ω ↦ (U ω) (Δ ω) | ℱ k] =ᵐ[μ]
      μ[Z k | ℱ k] + μ[fun ω ↦ (U ω) (Δ ω) | ℱ k] :=
    condExp_add (hintZ k) hUΔ_int (ℱ k)
  have hce_Zk : μ[Z k | ℱ k] = Z k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hintZ k)
  have hΔ_int : Integrable Δ μ := (hM.integrable (k + 1)).sub (hM.integrable k)
  have hpull : μ[fun ω ↦ B_eval (U ω) (Δ ω) | ℱ k] =ᵐ[μ]
      fun ω ↦ B_eval (U ω) (μ[Δ | ℱ k] ω) :=
    condExp_bilin_of_stronglyMeasurable_left B_eval hU_meas hUΔ_int hΔ_int
  have hce_Δ : μ[Δ | ℱ k] =ᵐ[μ] 0 := by
    refine (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)).trans ?_
    filter_upwards [hM.condExp_ae_eq (Nat.le_succ k),
      (condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k)
        (hM.integrable k)).eventuallyEq] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]
  filter_upwards [hce_mono, hce_add, hpull, hce_Δ] with ω h1 h2 h3 h4
  have h3' : μ[fun ω' ↦ (U ω') (Δ ω') | ℱ k] ω = (U ω) (μ[Δ | ℱ k] ω) := h3
  have h4' : μ[Δ | ℱ k] ω = 0 := h4
  have h2' : μ[Z k + fun ω' ↦ (U ω') (Δ ω') | ℱ k] ω =
      Z k ω + μ[fun ω' ↦ (U ω') (Δ ω') | ℱ k] ω := by
    rw [h2, Pi.add_apply, hce_Zk]
  rw [h2', h3', h4', map_zero, add_zero] at h1
  exact h1

end ExponentialSupermartingale

section PinelisInequality

private lemma ae_norm_eq_zero_of_sum_range_sq_le_zero
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] {M : ℕ → Ω → E} (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ (0 : ℝ) ^ 2) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ‖M n ω‖ = 0 := by
  have hb0 : ∀ k, b k = 0 := fun k ↦ by
    have h := hsum (k + 1)
    have hle : b k ^ 2 ≤ ∑ j ∈ Finset.range (k + 1), b j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ b j ^ 2) (fun j _ ↦ sq_nonneg (b j))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hsq0 : b k ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  rw [ae_all_iff]
  intro n
  filter_upwards [ae_norm_le_sum_range hM0 hb n] with ω hω
  have hsum0 : ∑ k ∈ Finset.range n, b k = 0 := Finset.sum_eq_zero fun k _ ↦ hb0 k
  rw [hsum0] at hω
  exact le_antisymm hω (norm_nonneg _)

/-- **Infinite-horizon Pinelis maximal martingale inequality in a real inner product space**: for
uniformly square-summable deterministic increment bounds `∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤
b_star ^ 2` and `r ≥ 0`,
`μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2))`. -/
theorem martingale_measureReal_exists_norm_ge_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b : ℕ → ℝ} (hb : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {b_star : ℝ} (hb_star : 0 ≤ b_star)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ b_star ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2)) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  by_cases hb0 : b_star = 0
  · have hsum0 : ∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ (0 : ℝ) ^ 2 := by
      simpa only [hb0] using hsum
    have hsub_null : {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ⊆ {ω | ¬ ∀ n : ℕ, ‖M n ω‖ = 0} := by
      rintro ω ⟨n, hn⟩ hall
      rw [hall n] at hn
      exact not_lt_of_ge hn hr_pos
    have hnull : μ {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} = 0 :=
      measure_mono_null hsub_null (ae_iff.mp (ae_norm_eq_zero_of_sum_range_sq_le_zero hM0 hb hsum0))
    rw [Measure.real, hnull, ENNReal.toReal_zero, hb0]
    norm_num
  have hb_pos : 0 < b_star := lt_of_le_of_ne hb_star (Ne.symm hb0)
  let V : ℝ := b_star ^ 2
  have hV : 0 < V := sq_pos_of_pos hb_pos
  let lam : ℝ := r / V
  have hlam : 0 ≤ lam := div_nonneg hr_pos.le hV.le
  have hZ := supermartingale_hilbertExpProcess hM hM0 hb hlam
  have hZ0 : ∫ ω, hilbertExpProcess M b lam 0 ω ∂μ ≤ 1 :=
    (integral_hilbertExpProcess_zero hM0 b lam).le
  let l : ℝ := (1 / 2 : ℝ) * Real.exp (r ^ 2 / (2 * V))
  have hl : 0 < l := by positivity
  have hsub : {ω | ∃ n : ℕ, r ≤ ‖M n ω‖} ⊆
      {ω | ∃ n : ℕ, l ≤ hilbertExpProcess M b lam n ω} := by
    rintro ω ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hilbertExpProcess]
    have hcosh : (1 / 2 : ℝ) * Real.exp (lam * r) ≤ Real.cosh (lam * ‖M n ω‖) := by
      have h1 : (1 / 2 : ℝ) * Real.exp (lam * r) ≤ Real.cosh (lam * r) := by
        linarith [exp_le_two_mul_cosh (lam * r)]
      have h2 : Real.cosh (lam * r) ≤ Real.cosh (lam * ‖M n ω‖) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam hr_pos.le),
          abs_of_nonneg (mul_nonneg hlam (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left hn hlam
      exact h1.trans h2
    have hexp : Real.exp (-(lam ^ 2 / 2) * b_star ^ 2) ≤
        Real.exp (-(lam ^ 2 / 2) * ∑ k ∈ Finset.range n, b k ^ 2) := by
      rw [Real.exp_le_exp]
      have hneg : -(lam ^ 2 / 2) ≤ 0 := neg_nonpos.mpr (by positivity)
      exact mul_le_mul_of_nonpos_left (hsum n) hneg
    have hprod := mul_le_mul hcosh hexp (Real.exp_pos _).le (Real.cosh_pos _).le
    have hexp_eq :
        (1 / 2 : ℝ) * Real.exp (lam * r) * Real.exp (-(lam ^ 2 / 2) * b_star ^ 2) = l := by
      dsimp only [l]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [lam, V]
      field_simp
      ring
    exact hprod.trans_eq' hexp_eq
  calc μ.real {ω | ∃ n : ℕ, r ≤ ‖M n ω‖}
      ≤ μ.real {ω | ∃ n : ℕ, l ≤ hilbertExpProcess M b lam n ω} := measureReal_mono hsub
    _ ≤ (∫ ω, hilbertExpProcess M b lam 0 ω ∂μ) / l :=
        hZ.measureReal_exists_ge_le_div
          (fun n ↦ ae_of_all _ (hilbertExpProcess_nonneg M b lam n)) hl
    _ ≤ 1 / l := div_le_div_of_nonneg_right hZ0 hl.le
    _ = 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2)) := by
        dsimp only [l, V]
        rw [one_div, mul_inv, ← Real.exp_neg, neg_div']
        ring

/-- **Finite-horizon Pinelis maximal martingale inequality in a real inner product space**: for
horizon `N : ℕ`, `∑ k ∈ Finset.range N, b k ^ 2 ≤ b_star ^ 2`, and `r ≥ 0`,
`μ.real {ω | ∃ k ≤ N, r ≤ ‖M k ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2))`. -/
theorem martingale_measureReal_exists_le_norm_ge_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    (N : ℕ) {b : ℕ → ℝ} (hb : ∀ k < N, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ b k)
    {b_star : ℝ} (hb_star : 0 ≤ b_star)
    (hsum : ∑ k ∈ Finset.range N, b k ^ 2 ≤ b_star ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | ∃ k ≤ N, r ≤ ‖M k ω‖} ≤ 2 * Real.exp (-r ^ 2 / (2 * b_star ^ 2)) := by
  let M_stop : ℕ → Ω → E := fun n ω ↦ M (min n N) ω
  have hM_stop : Martingale M_stop ℱ μ := by
    have hadp : StronglyAdapted ℱ M_stop :=
      fun n ↦ (hM.stronglyMeasurable (min n N)).mono (ℱ.mono (min_le_left n N))
    have hint : ∀ n, Integrable (M_stop n) μ := fun n ↦ hM.integrable (min n N)
    refine ⟨hadp, fun i j hij ↦ ?_⟩
    by_cases hiN : i ≤ N
    · simpa only [M_stop, Nat.min_eq_left hiN] using hM.condExp_ae_eq (le_min hij hiN)
    · have hNi : N ≤ i := (not_le.mp hiN).le
      have hNj : N ≤ j := hNi.trans hij
      have hmin_eq : M_stop j = M_stop i := by
        ext ω
        simp only [M_stop, Nat.min_eq_right hNj, Nat.min_eq_right hNi]
      rw [hmin_eq]
      exact (condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i)).eventuallyEq
  have hM0_stop : M_stop 0 =ᵐ[μ] 0 := by
    simpa only [M_stop, Nat.zero_min] using hM0
  let b' : ℕ → ℝ := fun k ↦ if k < N then b k else 0
  have hb_stop : ∀ k, ∀ᵐ ω ∂μ, ‖M_stop (k + 1) ω - M_stop k ω‖ ≤ b' k := fun k ↦ by
    by_cases hk : k < N
    · filter_upwards [hb k hk] with ω hω
      simp only [M_stop, Nat.min_eq_left hk, Nat.min_eq_left hk.le, b', hk, ↓reduceIte]
      exact hω
    · refine ae_of_all _ fun ω ↦ ?_
      have hle : N ≤ k := not_lt.mp hk
      simp only [M_stop, Nat.min_eq_right (hle.trans (Nat.le_succ k)), Nat.min_eq_right hle,
        sub_self, norm_zero, b', hk, ↓reduceIte, le_rfl]
  have hsum_stop : ∀ n, ∑ k ∈ Finset.range n, b' k ^ 2 ≤ b_star ^ 2 := fun n ↦ by
    have hsub_sum : ∑ k ∈ Finset.range n, b' k ^ 2 ≤ ∑ k ∈ Finset.range N, b k ^ 2 := by
      have hrew : ∑ k ∈ Finset.range n, b' k ^ 2 =
          ∑ k ∈ (Finset.range n).filter (· < N), b k ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k < N <;> simp [b', hk]
      rw [hrew]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ sq_nonneg (b k))
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    exact hsub_sum.trans hsum
  have hsub : {ω | ∃ k ≤ N, r ≤ ‖M k ω‖} ⊆ {ω | ∃ n : ℕ, r ≤ ‖M_stop n ω‖} := by
    rintro ω ⟨k, hkN, hkr⟩
    refine ⟨k, ?_⟩
    simpa only [M_stop, Nat.min_eq_left hkN] using hkr
  exact (measureReal_mono hsub).trans
    (martingale_measureReal_exists_norm_ge_le hM_stop hM0_stop hb_stop hb_star hsum_stop hr)

end PinelisInequality

end Papers.arxiv_2204_09787
