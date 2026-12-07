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
public import Papers.arxiv_2201_09411.GaussianWienerSeries
public import Papers.arxiv_2201_09411.GreenBenchmark
public import Papers.arxiv_2201_09411.GreenOperator
public import Papers.arxiv_2201_09411.HilbertSarFlow
public import Papers.arxiv_2201_09411.IndexFunctions
public import Papers.arxiv_2201_09411.ModalSarFlow
public import Papers.arxiv_2201_09411.SingularShowalter
public import Papers.arxiv_2201_09411.StochasticFlow

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2201_09411.RegularizationRates
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Critical `p = 1 / 2` Boundary Analysis for Theorem 2

Completes the Hölder convergence-rate trichotomy (`0 < p < 1 / 2`, `p = 1 / 2`, `1 / 2 < p`) in
Theorem 2 (Eq. (29), lines 388–407) of Ye Zhang and Chuchu Chen,
*Stochastic asymptotical regularization for linear inverse problems* (`arXiv:2201.09411v1`,
`ChenZhang.tex`), under standard Lean axioms:

1. **Failure of naive `SummableInvGramTrace` alone at `p = 1 / 2`**: specializing `4 * p` at
   `p = 1 / 2` yields `Summable (fun j ↦ q j / (lam j) ^ 2)` (`SummableInvGramTrace lam q`).
   Because `∫_{T_f}^{t/2} s⁻¹ ds = log(t / (2 T_f))`, the lacunary covariance
   `halfCounterCovOp` on `greenOp` satisfies
   `SummableInvGramTrace greenSingularVal halfCounterCovEigenval` and
   `HasSourceCondition greenOp 0 greenBenchX (holderIndex (1 / 2)) ρ` (`1 / 2 < 5 / 8`), yet
   produces a `k · δ` logarithmic resonance (`not_literal_regularizationThmRate_holderIndex_half`).
2. **Repaired critical `p = 1 / 2` modal variance and `O(δ)` convergence rate**: under the
   log-weighted inverse-Gram trace condition
   `Summable (fun j ↦ (q j / (lam j) ^ 2) * max 1 (Real.log (lam j)⁻¹))` (implied in particular
   by `Summable (fun j ↦ q j / (lam j) ^ (2 + ε))` for any `ε > 0`, and satisfied by `greenCovOp`),
   modal variance decays as `O(((q_j / λ_j²) * max 1 (log λ_j⁻¹)) * t⁻¹)`
   (`modalSarVariance_le_holder_eq_half`) and the stochastic SAR MSE attains `O(δ)`
   (`tendsto_rate_sarMildSolutionL2_holder_eq_half`,
   `tendsto_rate_sarMildSolutionL2_of_holder_eq_half_rpow`,
   `tendsto_rate_sarMildSolutionL2_greenBenchX_holder_eq_half`).
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

section BoundaryHalfCounterexample

private lemma pow_two_cube_injective : Function.Injective (fun k : ℕ ↦ 2 ^ (k ^ 3)) :=
  (StrictMono.injective fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h).comp
    (Nat.pow_left_injective (by norm_num))

private noncomputable def halfCounterWeight (j : ℕ) : ℝ :=
  @dite ℝ (∃ k : ℕ, j = 2 ^ (k ^ 3)) (Classical.propDecidable _)
    (fun h ↦ (1 : ℝ) / (((Classical.choose h : ℕ) : ℝ) + 1) ^ 2) (fun _ ↦ 0)

private lemma halfCounterWeight_pow_two_cube (k : ℕ) :
    halfCounterWeight (2 ^ (k ^ 3)) = 1 / ((k : ℝ) + 1) ^ 2 := by
  dsimp only [halfCounterWeight]
  split_ifs with h
  · rw [pow_two_cube_injective (Classical.choose_spec h).symm]
  · exact absurd ⟨k, rfl⟩ h

private lemma halfCounterWeight_nonneg (j : ℕ) : 0 ≤ halfCounterWeight j := by
  dsimp only [halfCounterWeight]
  split_ifs <;> positivity

private lemma halfCounterWeight_le_one (j : ℕ) : halfCounterWeight j ≤ 1 := by
  dsimp only [halfCounterWeight]
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ (((Classical.choose h : ℕ) : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ ((Classical.choose h : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (Classical.choose h)]
      nlinarith
    exact div_le_one_of_le₀ h1 (by positivity)
  · exact zero_le_one

private lemma summable_halfCounterWeight : Summable halfCounterWeight := by
  have hp0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
    simpa only [one_div, ← Real.rpow_natCast, Nat.cast_ofNat] using
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hp0).congr
      fun n ↦ by simp only [Nat.cast_add, Nat.cast_one]
  rw [← (Function.Injective.summable_iff pow_two_cube_injective fun j hj ↦ ?_)]
  · exact hp.congr fun k ↦ (halfCounterWeight_pow_two_cube k).symm
  · dsimp only [halfCounterWeight]
    split_ifs with h
    · exact absurd ⟨h.choose, h.choose_spec.symm⟩ hj
    · rfl

/-- Lacunary covariance eigenvalues on `greenOp` satisfying `SummableInvGramTrace` while
violating the critical log-weighted trace at `p = 1 / 2`. -/
noncomputable def halfCounterCovEigenval (j : ℕ) : ℝ :=
  (greenSingularVal j) ^ 2 * halfCounterWeight j

theorem halfCounterCovEigenval_nonneg (j : ℕ) : 0 ≤ halfCounterCovEigenval j :=
  mul_nonneg (sq_nonneg _) (halfCounterWeight_nonneg j)

/-- Inverse-Gram trace summability `∑_j halfCounterCovEigenval j / λ_j² = ∑_k (k + 1)⁻² < ∞`. -/
theorem summableInvGramTrace_halfCounterCovEigenval :
    SummableInvGramTrace greenSingularVal halfCounterCovEigenval := by
  rw [summableInvGramTrace_iff]
  refine summable_halfCounterWeight.congr fun j ↦ ?_
  have hne : (greenSingularVal j) ^ 2 ≠ 0 := pow_ne_zero 2 (greenSingularVal_ne_zero j)
  dsimp only [halfCounterCovEigenval]
  field_simp [hne]

/-- Concrete commuting diagonal covariance operator for the `p = 1 / 2` boundary counterexample. -/
noncomputable def halfCounterCovOp :
    MeasureTheory.Lp ℝ 2 unitIccMeasure →L[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure :=
  mkDiagonalCovOp greenOp greenKerPerpBasis halfCounterCovEigenval

theorem isDiagonalizedOn_halfCounterCovOp :
    IsDiagonalizedOn halfCounterCovOp greenOp greenKerPerpBasis halfCounterCovEigenval := by
  refine isDiagonalizedOn_mkDiagonalCovOp greenOp greenKerPerpBasis ⟨(greenSingularVal 0) ^ 2, ?_⟩
  intro j
  refine ⟨halfCounterCovEigenval_nonneg j, ?_⟩
  have h1 : halfCounterCovEigenval j ≤ (greenSingularVal j) ^ 2 :=
    (mul_le_of_le_one_right (sq_nonneg _) (halfCounterWeight_le_one j))
  have h2 : (greenSingularVal j) ^ 2 ≤ (greenSingularVal 0) ^ 2 :=
    pow_le_pow_left₀ (greenSingularVal_pos j).le (antitone_greenSingularVal (Nat.zero_le j)) 2
  exact h1.trans h2

/-- **Boundary refutation of Theorem 2 at `p = 1 / 2` under
`SummableInvGramTrace` alone**: on `(greenOp, halfCounterCovOp)` with non-zero exact solution
`x† = greenBenchX` (`HasSourceCondition` for `holderIndex (1 / 2)`), `f(s) = 1 / √(1 + s)`
(`|f(s)| ≤ holderIndex (1 / 2) s⁻¹`), and `t*(δ) = δ⁻¹`, `SummableInvGramTrace` holds yet the MSE
exceeds `c · k · δ_k` along `δ_k = (greenSingularVal (2 ^ (k ^ 3))) ^ 2`. -/
theorem not_literal_regularizationThmRate_holderIndex_half :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let β : ℕ → ℝ≥0 → (ℕ → ℕ → C(unitInterval, ℝ)) → ℝ := fun j t ω ↦ gluedWienerProcess t (ω j)
    let f : ℝ → ℝ := fun s ↦ 1 / Real.sqrt (1 + s)
    let φ : ℝ → ℝ := holderIndex (1 / 2)
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-1 : ℝ)).toNNReal
    IsIndepBrownianFamily β P ∧
      IsDiagonalizedOn halfCounterCovOp greenOp greenKerPerpBasis halfCounterCovEigenval ∧
      SummableInvGramTrace greenSingularVal halfCounterCovEigenval ∧
      greenBenchX ≠ 0 ∧
      (∃ ρ > 0, HasSourceCondition greenOp 0 greenBenchX φ ρ) ∧
      InSourceClass φ (‖greenOp‖ ^ 2) 1 ∧ IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ s > 0, |f s| ≤ φ s⁻¹) ∧
      (∀ δ > 0, (tStar δ : ℝ) ^ (-1 / 2 : ℝ) * φ (tStar δ : ℝ)⁻¹ = δ) ∧
      ¬ ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
        ∫ ω, ‖(sarMildSolutionL2 greenOp 0 greenBenchY
          isIndepBrownianFamily_infinitePi_gluedWienerProcess greenKerPerpBasis
          greenSingularVal halfCounterCovEigenval f (tStar δ)) ω - greenBenchX‖ ^ 2 ∂P ≤
          C * δ ^ (1 : ℝ) := by
  intro P β f φ tStar
  have hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id).sqrt
      fun s hs ↦ (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hs])).ne'
  have hf_bd : IsBoundedAuxFun f :=
    IsBoundedAuxFun.of_bound (aestronglyMeasurable_Ici_of_continuousOn_Ioi hf_cont) (M := 1)
      fun s hs ↦ by
        have h1s : (1 : ℝ) ≤ Real.sqrt (1 + s) := Real.one_le_sqrt.mpr (by linarith)
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ h1s (by positivity)
  have hf_tend : Tendsto f atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id))
  have hf_holder : ∀ s > 0, |f s| ≤ φ s⁻¹ := fun s hs ↦ by
    dsimp only [f, φ]
    rw [abs_of_nonneg (by positivity), holderIndex_of_pos (1 / 2) (inv_pos.mpr hs),
      ← Real.sqrt_eq_rpow, Real.sqrt_inv, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hs) (Real.sqrt_le_sqrt (by linarith))
  have ht_eq : ∀ δ > 0, (tStar δ : ℝ) = δ⁻¹ := fun δ hδ ↦ by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hδ.le _), Real.rpow_neg_one]
  have hθ : ∀ δ > 0, (tStar δ : ℝ) ^ (-1 / 2 : ℝ) * φ (tStar δ : ℝ)⁻¹ = δ := fun δ hδ ↦ by
    have ht_pos : 0 < (tStar δ : ℝ) := by rw [ht_eq δ hδ]; exact inv_pos.mpr hδ
    dsimp only [φ]
    rw [holderIndex_of_pos (1 / 2) (inv_pos.mpr ht_pos), Real.inv_rpow ht_pos.le,
      ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
    norm_num
    rw [ht_eq δ hδ, Real.rpow_neg_one, inv_inv]
  obtain ⟨v, hv⟩ := exists_cfc_holderIndex_gramOp_eq_greenBenchX (p := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hsrc : ∃ ρ > 0, HasSourceCondition greenOp 0 greenBenchX φ ρ :=
    ⟨‖v‖ + 1, by positivity, (hasSourceCondition_def _ _ _ _ _).mpr
      ⟨-v, by rw [norm_neg]; linarith, by rw [zero_sub, hv, map_neg]⟩⟩
  refine ⟨hβ, isDiagonalizedOn_halfCounterCovOp, summableInvGramTrace_halfCounterCovEigenval,
    greenBenchX_ne_zero, hsrc, inSourceClass_holderIndex (by norm_num) zero_lt_one _,
    hf_bd, hf_tend, hf_holder, hθ, ?_⟩
  rintro ⟨C, hC_pos, δ₀, hδ₀_pos, hrate⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max 2 (max (16 * C / Real.exp (-2)) (1 / δ₀)))
  have hk2 : 2 ≤ k := by
    have hlt : (2 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk_gt
    exact_mod_cast hlt.le
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_C : (16 * C) / Real.exp (-2) < (k : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hk_gt
  have hk_δ : 1 / δ₀ < (k : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hk_gt
  let j : ℕ := 2 ^ (k ^ 3)
  let δ : ℝ := (greenSingularVal j) ^ 2
  have hlam_pos : 0 < greenSingularVal j := greenSingularVal_pos j
  have hδ_pos : 0 < δ := sq_pos_of_pos hlam_pos
  have hj_ge_k : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by
    have h1 : k ≤ 2 ^ (k ^ 3) :=
      (Nat.le_self_pow (by norm_num) k).trans Nat.lt_two_pow_self.le
    exact_mod_cast Nat.succ_le_succ h1
  have hδ_lt : δ < δ₀ := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden_gt : 1 / δ₀ < ((j : ℝ) + 1) ^ 4 * Real.pi ^ 4 := by
      have h1 : (k : ℝ) < ((j : ℝ) + 1) ^ 4 := by
        have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
        calc (k : ℝ) < (j : ℝ) + 1 := by linarith
          _ ≤ ((j : ℝ) + 1) ^ 4 := le_self_pow₀ this (by norm_num)
      have hpi1 : (1 : ℝ) < Real.pi ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
      nlinarith [hk_δ]
    have hδ_eq : δ = 1 / (((j : ℝ) + 1) ^ 4 * Real.pi ^ 4) := by
      dsimp only [δ]
      rw [greenSingularVal_apply, div_pow, one_pow, ← pow_mul, mul_pow]
    rw [hδ_eq, one_div_lt (by positivity) hδ₀_pos]
    exact hden_gt
  have ht_val : (tStar δ : ℝ) = ((j : ℝ) + 1) ^ 4 * Real.pi ^ 4 := by
    rw [ht_eq δ hδ_pos]
    dsimp only [δ]
    rw [greenSingularVal_apply, div_pow, one_pow, ← pow_mul, one_div, inv_inv, mul_pow]
  have ht_half_ge : (2 : ℝ) ^ (k ^ 3) ≤ (tStar δ : ℝ) / 2 := by
    have hpi : (81 : ℝ) ≤ Real.pi ^ 4 :=
      (show (81 : ℝ) = 3 ^ 4 by norm_num) ▸
        pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 4
    have hj_ge : (2 : ℝ) ^ (k ^ 3) ≤ ((j : ℝ) + 1) ^ 4 := by
      have h2j : (2 : ℝ) ^ (k ^ 3) ≤ (j : ℝ) + 1 := by push_cast [j]; linarith
      have h1j : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
      exact h2j.trans (le_self_pow₀ h1j (by norm_num))
    rw [ht_val]
    calc (2 : ℝ) ^ (k ^ 3) ≤ ((j : ℝ) + 1) ^ 4 := hj_ge
      _ ≤ ((j : ℝ) + 1) ^ 4 * (81 / 2) := le_mul_of_one_le_right (by positivity) (by norm_num)
      _ ≤ ((j : ℝ) + 1) ^ 4 * (Real.pi ^ 4 / 2) := by gcongr
      _ = ((j : ℝ) + 1) ^ 4 * Real.pi ^ 4 / 2 := by ring
  have h1_le_half : (1 : ℝ) ≤ (tStar δ : ℝ) / 2 :=
    (one_le_pow₀ one_le_two).trans ht_half_ge
  have hmse_lb : modalSarVariance (greenSingularVal j) (halfCounterCovEigenval j) f (tStar δ) ≤
      ∫ ω, ‖(sarMildSolutionL2 greenOp 0 greenBenchY hβ greenKerPerpBasis
        greenSingularVal halfCounterCovEigenval f (tStar δ)) ω - greenBenchX‖ ^ 2 ∂P := by
    have hbv := bias_variance_decomposition_sarMildSolutionL2 greenOp 0 greenBenchX greenBenchY
      hβ greenKerPerpBasis greenSingularVal_pos halfCounterCovEigenval_nonneg
      summableInvGramTrace_halfCounterCovEigenval hf_bd (tStar δ)
    have hnoise_le : ∫ ω, ‖(sarNoiseL2 hβ greenKerPerpBasis greenSingularVal
        halfCounterCovEigenval f (tStar δ)) ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖(sarMildSolutionL2 greenOp 0 greenBenchY hβ greenKerPerpBasis
          greenSingularVal halfCounterCovEigenval f (tStar δ)) ω - greenBenchX‖ ^ 2 ∂P := by
      linarith [sq_nonneg ‖showalterMean greenOp 0 greenBenchY (tStar δ) - greenBenchX‖]
    rw [integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos
      halfCounterCovEigenval_nonneg summableInvGramTrace_halfCounterCovEigenval hf_bd] at hnoise_le
    exact ((summable_modalSarVariance greenSingularVal_pos halfCounterCovEigenval_nonneg
      summableInvGramTrace_halfCounterCovEigenval hf_bd (tStar δ)).le_tsum j
      fun m _ ↦ modalSarVariance_nonneg (halfCounterCovEigenval_nonneg m) _ _ _).trans hnoise_le
  let gInt : ℝ → ℝ := fun s ↦ halfCounterCovEigenval j *
    Real.exp (-2 * (greenSingularVal j) ^ 2 * ((tStar δ : ℝ) - s)) * (f s) ^ 2
  have hg_sub : (∫ s in (1 : ℝ)..((tStar δ : ℝ) / 2), gInt s) ≤
      modalSarVariance (greenSingularVal j) (halfCounterCovEigenval j) f (tStar δ) := by
    rw [modalSarVariance_def, intervalIntegral.integral_of_le h1_le_half,
      intervalIntegral.integral_of_le (tStar δ).coe_nonneg]
    exact setIntegral_mono_set
      (integrableOn_modalSarIntegrand_sq (halfCounterCovEigenval_nonneg j) hf_bd (tStar δ))
      (Eventually.of_forall fun _ ↦
        mul_nonneg (mul_nonneg (halfCounterCovEigenval_nonneg j) (Real.exp_pos _).le) (sq_nonneg _))
      (Eventually.of_forall (Set.Ioc_subset_Ioc zero_le_one (by linarith)))
  have hg_int : IntervalIntegrable gInt volume 1 ((tStar δ : ℝ) / 2) := by
    have hf_sub : ContinuousOn f (Set.Icc 1 ((tStar δ : ℝ) / 2)) :=
      hf_cont.mono fun x hx ↦ by change 0 < x; linarith [hx.1]
    exact ((Continuous.continuousOn (by fun_prop)).mul
      (hf_sub.pow 2)).intervalIntegrable_of_Icc h1_le_half
  have hinv_int : IntervalIntegrable
      (fun s : ℝ ↦ (halfCounterCovEigenval j * Real.exp (-2) / 2) * s⁻¹)
      volume 1 ((tStar δ : ℝ) / 2) := by
    have hinv_sub : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Set.Icc 1 ((tStar δ : ℝ) / 2)) :=
      continuousOn_inv₀.mono fun x hx ↦ by change x ≠ 0; linarith [hx.1]
    exact (hinv_sub.const_mul _).intervalIntegrable_of_Icc h1_le_half
  have hg_mono : (∫ s in (1 : ℝ)..((tStar δ : ℝ) / 2),
      (halfCounterCovEigenval j * Real.exp (-2) / 2) * s⁻¹) ≤
      ∫ s in (1 : ℝ)..((tStar δ : ℝ) / 2), gInt s := by
    refine intervalIntegral.integral_mono_on h1_le_half hinv_int hg_int fun s hs ↦ ?_
    have hexp : Real.exp (-2) ≤
        Real.exp (-2 * (greenSingularVal j) ^ 2 * ((tStar δ : ℝ) - s)) := by
      refine Real.exp_le_exp.mpr ?_
      have hts_le : (tStar δ : ℝ) - s ≤ (tStar δ : ℝ) := by linarith [hs.1]
      have hlam_t : (greenSingularVal j) ^ 2 * (tStar δ : ℝ) = 1 := by
        rw [ht_eq δ hδ_pos]; exact mul_inv_cancel₀ hδ_pos.ne'
      nlinarith [sq_nonneg (greenSingularVal j)]
    have hfs_sq : (1 / 2 : ℝ) * s⁻¹ ≤ (f s) ^ 2 := by
      have hs1 : (1 : ℝ) ≤ s := hs.1
      dsimp only [f]
      rw [one_div_pow, Real.sq_sqrt (by linarith), one_div, one_div (1 + s), ← mul_inv]
      exact inv_anti₀ (by linarith : (0 : ℝ) < 1 + s) (by linarith : 1 + s ≤ 2 * s)
    have hq_nn : 0 ≤ halfCounterCovEigenval j := halfCounterCovEigenval_nonneg j
    have hexp_pos : 0 < Real.exp (-2 * (greenSingularVal j) ^ 2 * ((tStar δ : ℝ) - s)) :=
      Real.exp_pos _
    calc (halfCounterCovEigenval j * Real.exp (-2) / 2) * s⁻¹
        = halfCounterCovEigenval j * Real.exp (-2) * ((1 / 2 : ℝ) * s⁻¹) := by ring
      _ ≤ halfCounterCovEigenval j *
            Real.exp (-2 * (greenSingularVal j) ^ 2 * ((tStar δ : ℝ) - s)) * (f s) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hq_nn) hfs_sq
            (by positivity [hs.1]) (mul_nonneg hq_nn hexp_pos.le)
  have hlog_lb : (k : ℝ) ^ 3 / 2 ≤ Real.log ((tStar δ : ℝ) / 2) := by
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (k ^ 3) := by positivity
    have hlog_mono := Real.log_le_log h2_pos ht_half_ge
    rw [Real.log_pow] at hlog_mono
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp_neg : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hexp_neg
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    have hk3_nn : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
    calc (k : ℝ) ^ 3 / 2 = (k : ℝ) ^ 3 * (1 / 2) := by ring
      _ ≤ (k : ℝ) ^ 3 * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 hk3_nn
      _ = ((k ^ 3 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ Real.log ((tStar δ : ℝ) / 2) := hlog_mono
  have hint_eval : (∫ s in (1 : ℝ)..((tStar δ : ℝ) / 2),
      (halfCounterCovEigenval j * Real.exp (-2) / 2) * s⁻¹) =
      (halfCounterCovEigenval j * Real.exp (-2) / 2) * Real.log ((tStar δ : ℝ) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith), div_one]
  have hq_val : halfCounterCovEigenval j = δ / ((k : ℝ) + 1) ^ 2 := by
    dsimp only [halfCounterCovEigenval, δ, j]
    rw [halfCounterWeight_pow_two_cube]; ring
  have hk_ratio : (k : ℝ) / 4 ≤ (k : ℝ) ^ 3 / ((k : ℝ) + 1) ^ 2 := by
    have hk_pos : 0 < (k : ℝ) := by linarith
    have hk1_sq : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  have hfinal_lb : (Real.exp (-2) / 16) * (k : ℝ) * δ ≤
      ∫ ω, ‖(sarMildSolutionL2 greenOp 0 greenBenchY hβ greenKerPerpBasis
        greenSingularVal halfCounterCovEigenval f (tStar δ)) ω - greenBenchX‖ ^ 2 ∂P := by
    calc (Real.exp (-2) / 16) * (k : ℝ) * δ
        = (Real.exp (-2) / 4) * ((k : ℝ) / 4) * δ := by ring
      _ ≤ (Real.exp (-2) / 4) * ((k : ℝ) ^ 3 / ((k : ℝ) + 1) ^ 2) * δ := by
          gcongr
      _ = ((δ / ((k : ℝ) + 1) ^ 2) * Real.exp (-2) / 2) * ((k : ℝ) ^ 3 / 2) := by ring
      _ = (halfCounterCovEigenval j * Real.exp (-2) / 2) * ((k : ℝ) ^ 3 / 2) := by rw [hq_val]
      _ ≤ (halfCounterCovEigenval j * Real.exp (-2) / 2) * Real.log ((tStar δ : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hlog_lb
            (mul_nonneg (mul_nonneg (halfCounterCovEigenval_nonneg j) (Real.exp_pos _).le)
              (by norm_num))
      _ = ∫ s in (1 : ℝ)..((tStar δ : ℝ) / 2),
            (halfCounterCovEigenval j * Real.exp (-2) / 2) * s⁻¹ := hint_eval.symm
      _ ≤ ∫ s in (1 : ℝ)..((tStar δ : ℝ) / 2), gInt s := hg_mono
      _ ≤ modalSarVariance (greenSingularVal j) (halfCounterCovEigenval j) f (tStar δ) := hg_sub
      _ ≤ _ := hmse_lb
  have hrate_δ := hrate δ ⟨hδ_pos, hδ_lt⟩
  rw [Real.rpow_one] at hrate_δ
  have hC_lt : C < (Real.exp (-2) / 16) * (k : ℝ) := by
    have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
    rw [div_lt_iff₀ hexp_pos] at hk_C
    linarith
  have hstrict : C * δ < (Real.exp (-2) / 16) * (k : ℝ) * δ :=
    mul_lt_mul_of_pos_right hC_lt hδ_pos
  linarith

end BoundaryHalfCounterexample

section BoundaryHalfRates

private lemma mid_log_exp_bound {u W A : ℝ} (hu : 0 < u) (hW : 1 ≤ W) (hA : 0 ≤ A) :
    (Real.log u + 2 * W + A) * Real.exp (-u) ≤ (6 + A) * W * u⁻¹ := by
  have hlog_u : Real.log u * Real.exp (-u) ≤ u * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hu]) (Real.exp_pos _).le
  have hexp2 : Real.exp (-u) ≤ 4 * u⁻¹ ^ 2 := by
    have hhalf : (u / 2) ^ 2 ≤ Real.exp u := by
      have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
      calc (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp u := by rw [sq, ← Real.exp_add, add_halves]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by positivity) hhalf).trans_eq (by ring)
  have hu_exp : u * Real.exp (-u) ≤ 4 * W * u⁻¹ := by
    calc u * Real.exp (-u) ≤ u * (4 * u⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hexp2 hu.le
      _ = 4 * u⁻¹ := by field_simp [hu.ne']
      _ = 4 * 1 * u⁻¹ := by ring
      _ ≤ 4 * W * u⁻¹ := by gcongr
  have hexp1 : Real.exp (-u) ≤ u⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u])
  have hWA : (2 * W + A) * Real.exp (-u) ≤ (2 + A) * W * u⁻¹ := by
    have h2WA : 2 * W + A ≤ (2 + A) * W := by nlinarith
    calc (2 * W + A) * Real.exp (-u)
        ≤ ((2 + A) * W) * Real.exp (-u) := mul_le_mul_of_nonneg_right h2WA (Real.exp_pos _).le
      _ ≤ ((2 + A) * W) * u⁻¹ :=
          mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (by linarith) (by linarith))
  calc (Real.log u + 2 * W + A) * Real.exp (-u)
      = Real.log u * Real.exp (-u) + (2 * W + A) * Real.exp (-u) := by ring
    _ ≤ u * Real.exp (-u) + (2 * W + A) * Real.exp (-u) := add_le_add hlog_u le_rfl
    _ ≤ 4 * W * u⁻¹ + (2 + A) * W * u⁻¹ := add_le_add hu_exp hWA
    _ = (6 + A) * W * u⁻¹ := by ring

private lemma integral_mid_modalSar_holder_eq_half_le {lam_j q_j T_f C_f : ℝ}
    (hlam : 0 < lam_j) (hq : 0 ≤ q_j) (hTf : 0 < T_f) (_hCf : 0 ≤ C_f)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex (1 / 2) s⁻¹)
    (t : ℝ≥0) (ht : 2 * T_f ≤ (t : ℝ)) :
    (∫ s in T_f..((t : ℝ) / 2), q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      (C_f ^ 2 * (6 + |Real.log (2 * T_f)|)) *
        ((q_j / lam_j ^ 2) * max 1 (Real.log lam_j⁻¹)) * (t : ℝ) ^ (-1 : ℝ) := by
  have ht_pos : 0 < (t : ℝ) := by linarith
  have hTf_half : T_f ≤ (t : ℝ) / 2 := by linarith
  set W : ℝ := max 1 (Real.log lam_j⁻¹)
  have hW_ge1 : 1 ≤ W := le_max_left _ _
  let K : ℝ := q_j * Real.exp (-lam_j ^ 2 * (t : ℝ)) * C_f ^ 2
  have h1 := intervalIntegrable_modalSar_sub (lam_j := lam_j) (t := t) hq hf hTf.le
    hTf_half (by linarith)
  have hinv_cont : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Set.Icc T_f ((t : ℝ) / 2)) :=
    continuousOn_inv₀.mono fun _ hs ↦ (hTf.trans_le hs.1).ne'
  have h2 : IntervalIntegrable (fun s : ℝ ↦ K * s⁻¹) volume T_f ((t : ℝ) / 2) :=
    (hinv_cont.const_mul K).intervalIntegrable_of_Icc (μ := volume) hTf_half
  have hmono : (∫ s in T_f..((t : ℝ) / 2),
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      ∫ s in T_f..((t : ℝ) / 2), K * s⁻¹ := by
    refine intervalIntegral.integral_mono_on hTf_half h1 h2 fun s hs ↦ ?_
    have hs_pos : 0 < s := hTf.trans_le hs.1
    have hexp : Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) ≤ Real.exp (-lam_j ^ 2 * (t : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2, sq_nonneg lam_j])
    have hfs : (f s) ^ 2 ≤ C_f ^ 2 * s⁻¹ := by
      have hbd := hf_bd s hs.1
      rw [holderIndex_of_pos (1 / 2) (inv_pos.mpr hs_pos), Real.inv_rpow hs_pos.le,
        ← Real.rpow_neg hs_pos.le] at hbd
      calc (f s) ^ 2 = |f s| ^ 2 := (sq_abs _).symm
        _ ≤ (C_f * s ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
        _ = C_f ^ 2 * s⁻¹ := by
          rw [mul_pow, ← Real.rpow_natCast (s ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hs_pos.le]
          norm_num [Real.rpow_neg_one]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp hq) hfs (sq_nonneg _)
      (by positivity)).trans_eq (by dsimp only [K]; ring)
  have hint_inv : (∫ s in T_f..((t : ℝ) / 2), s⁻¹) = Real.log (((t : ℝ) / 2) / T_f) :=
    integral_inv_of_pos hTf (by linarith)
  have hlog_le : Real.log (((t : ℝ) / 2) / T_f) ≤
      Real.log (lam_j ^ 2 * (t : ℝ)) + 2 * W + |Real.log (2 * T_f)| := by
    have hu_pos : 0 < lam_j ^ 2 * (t : ℝ) := by positivity
    have ht_fac : (t : ℝ) = (lam_j ^ 2 * (t : ℝ)) * (lam_j⁻¹) ^ 2 := by
      field_simp [hlam.ne']
    have hlog_t : Real.log (t : ℝ) = Real.log (lam_j ^ 2 * (t : ℝ)) + 2 * Real.log lam_j⁻¹ := by
      conv_lhs => rw [ht_fac]
      rw [Real.log_mul hu_pos.ne' (pow_ne_zero 2 (inv_ne_zero hlam.ne')), Real.log_pow]
      ring
    have hlog_div : Real.log (((t : ℝ) / 2) / T_f) = Real.log (t : ℝ) - Real.log (2 * T_f) := by
      rw [show ((t : ℝ) / 2) / T_f = (t : ℝ) / (2 * T_f) by ring,
        Real.log_div ht_pos.ne' (by positivity)]
    have hW_log : Real.log lam_j⁻¹ ≤ W := le_max_right _ _
    have habs : -Real.log (2 * T_f) ≤ |Real.log (2 * T_f)| := neg_le_abs _
    linarith
  have hu_pos : 0 < lam_j ^ 2 * (t : ℝ) := by positivity
  have hexp_log := mid_log_exp_bound hu_pos hW_ge1 (abs_nonneg (Real.log (2 * T_f)))
  have hint_nonneg : 0 ≤ ∫ s in T_f..((t : ℝ) / 2), s⁻¹ := by
    rw [hint_inv]
    exact Real.log_nonneg ((one_le_div hTf).mpr hTf_half)
  calc (∫ s in T_f..((t : ℝ) / 2), q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
      ≤ ∫ s in T_f..((t : ℝ) / 2), K * s⁻¹ := hmono
    _ = K * ∫ s in T_f..((t : ℝ) / 2), s⁻¹ := intervalIntegral.integral_const_mul K _
    _ ≤ K * (Real.log (lam_j ^ 2 * (t : ℝ)) + 2 * W + |Real.log (2 * T_f)|) :=
        mul_le_mul_of_nonneg_left (hint_inv ▸ hlog_le) (by positivity)
    _ = q_j * C_f ^ 2 * ((Real.log (lam_j ^ 2 * (t : ℝ)) + 2 * W + |Real.log (2 * T_f)|) *
          Real.exp (-(lam_j ^ 2 * (t : ℝ)))) := by
        dsimp only [K]; ring_nf
    _ ≤ q_j * C_f ^ 2 * ((6 + |Real.log (2 * T_f)|) * W * (lam_j ^ 2 * (t : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hexp_log (by positivity)
    _ = (C_f ^ 2 * (6 + |Real.log (2 * T_f)|)) * ((q_j / lam_j ^ 2) * W) * (t : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, mul_inv]; ring

/-- Critical `p = 1 / 2` pointwise modal variance decay bound:
`modalSarVariance lam_j q_j f t ≤ C * ((q_j / lam_j ^ 2) * max 1 (Real.log lam_j⁻¹)) * t ^ (-1)`. -/
theorem modalSarVariance_le_holder_eq_half {T_f C_f : ℝ} (hTf : 0 < T_f) (hCf : 0 ≤ C_f)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex (1 / 2) s⁻¹) :
    ∃ C > 0, ∀ {lam_j q_j : ℝ}, 0 < lam_j → 0 ≤ q_j →
      ∀ t : ℝ≥0, max 1 (2 * T_f) ≤ (t : ℝ) →
        modalSarVariance lam_j q_j f t ≤
          C * ((q_j / lam_j ^ 2) * max 1 (Real.log lam_j⁻¹)) * (t : ℝ) ^ (-1 : ℝ) := by
  let C : ℝ := T_f * (auxSupNorm f) ^ 2 + C_f ^ 2 * (6 + |Real.log (2 * T_f)|) + C_f ^ 2 + 1
  refine ⟨C, by positivity, fun {lam_j q_j} hlam hq t ht ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have ht2Tf : 2 * T_f ≤ (t : ℝ) := (le_max_right _ _).trans ht
  set W : ℝ := max 1 (Real.log lam_j⁻¹)
  have hW_ge1 : 1 ≤ W := le_max_left _ _
  have hsplit := modalSarVariance_split_two (lam_j := lam_j) hq hf t hTf.le
    (show T_f ≤ (t : ℝ) / 2 by linarith) (by linarith)
  have hhead : (∫ s in (0 : ℝ)..T_f, q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      (T_f * (auxSupNorm f) ^ 2) * ((q_j / lam_j ^ 2) * W) * (t : ℝ) ^ (-1 : ℝ) := by
    have hh := integral_head_modalSar_le (r := 1) hlam hq one_pos hf t ht_pos hTf.le (by linarith)
    rw [Real.rpow_one, Real.rpow_one, mul_one] at hh
    have hq_le : q_j / lam_j ^ 2 ≤ (q_j / lam_j ^ 2) * W :=
      le_mul_of_one_le_right (div_nonneg hq (sq_nonneg lam_j)) hW_ge1
    calc (∫ s in (0 : ℝ)..T_f, q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
        ≤ (T_f * (auxSupNorm f) ^ 2) * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-1 : ℝ) := hh
      _ ≤ (T_f * (auxSupNorm f) ^ 2) * ((q_j / lam_j ^ 2) * W) * (t : ℝ) ^ (-1 : ℝ) := by
          gcongr
  have hmid := integral_mid_modalSar_holder_eq_half_le hlam hq hTf hCf hf hf_bd t ht2Tf
  have htail : (∫ s in ((t : ℝ) / 2)..(t : ℝ),
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
      C_f ^ 2 * ((q_j / lam_j ^ 2) * W) * (t : ℝ) ^ (-1 : ℝ) := by
    have htl := integral_tail_modalSar_holder_le hlam hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hTf hCf hf hf_bd t ht2Tf
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      show C_f ^ 2 * 2 / 2 = C_f ^ 2 by ring,
      show (-2 * (1 / 2 : ℝ) : ℝ) = -1 by norm_num] at htl
    have hq_le : q_j / lam_j ^ 2 ≤ (q_j / lam_j ^ 2) * W :=
      le_mul_of_one_le_right (div_nonneg hq (sq_nonneg lam_j)) hW_ge1
    calc (∫ s in ((t : ℝ) / 2)..(t : ℝ),
            q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
        ≤ C_f ^ 2 * (q_j / lam_j ^ 2) * (t : ℝ) ^ (-1 : ℝ) := htl
      _ ≤ C_f ^ 2 * ((q_j / lam_j ^ 2) * W) * (t : ℝ) ^ (-1 : ℝ) := by gcongr
  have hsum : modalSarVariance lam_j q_j f t ≤
      (T_f * (auxSupNorm f) ^ 2 + C_f ^ 2 * (6 + |Real.log (2 * T_f)|) + C_f ^ 2) *
        (((q_j / lam_j ^ 2) * W) * (t : ℝ) ^ (-1 : ℝ)) := by
    linarith
  have hC_ge : T_f * (auxSupNorm f) ^ 2 + C_f ^ 2 * (6 + |Real.log (2 * T_f)|) + C_f ^ 2 ≤ C := by
    dsimp only [C]; linarith
  exact hsum.trans ((mul_le_mul_of_nonneg_right hC_ge (by positivity)).trans_eq (by ring))

/-- The critical log-weighted inverse-Gram trace condition automatically implies
`SummableInvGramTrace`. -/
lemma summableInvGramTrace_of_summable_log_trace {lam q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j)
    (htr_log : Summable (fun j ↦ (q j / (lam j) ^ 2) * max 1 (Real.log (lam j)⁻¹))) :
    SummableInvGramTrace lam q := by
  rw [summableInvGramTrace_iff]
  exact htr_log.of_nonneg_of_le (fun j ↦ div_nonneg (hq j) (sq_nonneg (lam j)))
    fun j ↦ le_mul_of_one_le_right (div_nonneg (hq j) (sq_nonneg (lam j))) (le_max_left _ _)

/-- Any polynomial strengthening `Summable (fun j ↦ q j / (lam j) ^ (2 + ε))` (`ε > 0`) implies
the critical log-weighted inverse-Gram trace condition at `p = 1 / 2`. -/
lemma summable_log_trace_of_rpow {lam q : ℕ → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hlam_anti : Antitone lam) (hq : ∀ j, 0 ≤ q j) {ε : ℝ} (hε : 0 < ε)
    (htr_eps : Summable (fun j ↦ q j / (lam j) ^ (2 + ε))) :
    Summable (fun j ↦ (q j / (lam j) ^ 2) * max 1 (Real.log (lam j)⁻¹)) := by
  set M : ℝ := max ((lam 0) ^ ε) (1 / ε)
  have hM_pos : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos (hlam_pos 0) ε)
  refine (htr_eps.mul_left M).of_nonneg_of_le
    (fun j ↦ mul_nonneg (div_nonneg (hq j) (sq_nonneg (lam j))) (by positivity)) fun j ↦ ?_
  have hj_pos : 0 < lam j := hlam_pos j
  have hj_le : lam j ≤ lam 0 := hlam_anti (Nat.zero_le j)
  have hlog_le : Real.log (lam j)⁻¹ ≤ (1 / ε) * (lam j) ^ (-ε) := by
    have hpow : Real.log ((lam j)⁻¹ ^ ε) = ε * Real.log (lam j)⁻¹ :=
      Real.log_rpow (inv_pos.mpr hj_pos) ε
    have h1 : Real.log ((lam j)⁻¹ ^ ε) ≤ (lam j)⁻¹ ^ ε := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hj_pos) ε)]
    rw [hpow, Real.inv_rpow hj_pos.le, ← Real.rpow_neg hj_pos.le] at h1
    exact ((le_div_iff₀' hε).mpr h1).trans_eq (by ring)
  have hone_le : (1 : ℝ) ≤ (lam 0) ^ ε * (lam j) ^ (-ε) := by
    have hpow_le : (lam j) ^ ε ≤ (lam 0) ^ ε := Real.rpow_le_rpow hj_pos.le hj_le hε.le
    calc (1 : ℝ) = (lam j) ^ ε * (lam j) ^ (-ε) := by
          rw [← Real.rpow_add hj_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ (lam 0) ^ ε * (lam j) ^ (-ε) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hj_pos.le _)
  have hmax_le : max 1 (Real.log (lam j)⁻¹) ≤ M * (lam j) ^ (-ε) :=
    max_le (hone_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hj_pos.le _)))
      (hlog_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hj_pos.le _)))
  have hrpow_eq : (q j / (lam j) ^ 2) * (lam j) ^ (-ε) = q j / (lam j) ^ (2 + ε) := by
    rw [Real.rpow_add hj_pos, show (lam j) ^ (2 : ℝ) = (lam j) ^ 2 by norm_cast,
      Real.rpow_neg hj_pos.le]
    ring
  calc (q j / (lam j) ^ 2) * max 1 (Real.log (lam j)⁻¹)
      ≤ (q j / (lam j) ^ 2) * (M * (lam j) ^ (-ε)) :=
        mul_le_mul_of_nonneg_left hmax_le (div_nonneg (hq j) (sq_nonneg (lam j)))
    _ = M * ((q j / (lam j) ^ 2) * (lam j) ^ (-ε)) := by ring
    _ = M * (q j / (lam j) ^ (2 + ε)) := by rw [hrpow_eq]

/-- The benchmark Green's covariance eigenvalues satisfy the critical log-weighted trace
condition at `p = 1 / 2`. -/
theorem summable_log_trace_greenCovEigenval :
    Summable (fun j ↦ (greenCovEigenval j / (greenSingularVal j) ^ 2) *
      max 1 (Real.log (greenSingularVal j)⁻¹)) := by
  have hp0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    simpa only [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hp32 : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) 1).mpr hp0).congr
      fun n ↦ by push_cast; rfl
  set K : ℝ := 5 + 2 * Real.log 4
  have hK_pos : 0 < K := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  refine (hp32.mul_left K).of_nonneg_of_le
    (fun j ↦ mul_nonneg (div_nonneg (greenCovEigenval_nonneg j) (sq_nonneg _)) (by positivity))
    fun j ↦ ?_
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj_sqrt : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow hj1 (by norm_num)
  have hlog_j1 : Real.log ((j : ℝ) + 1) ≤ 2 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < (j : ℝ) + 1)
      (1 / 2))
    rw [Real.log_rpow (by positivity)] at h1
    linarith
  have hinv_eq : (greenSingularVal j)⁻¹ = ((j : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
    rw [greenSingularVal_apply, one_div, inv_inv, mul_pow]
  have hlog_lam : Real.log (greenSingularVal j)⁻¹ ≤ 4 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) +
      2 * Real.log 4 := by
    rw [hinv_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlog_pi : Real.log Real.pi ≤ Real.log 4 :=
      Real.log_le_log Real.pi_pos Real.pi_lt_four.le
    push_cast
    linarith
  have hmax_le : max 1 (Real.log (greenSingularVal j)⁻¹) ≤
      K * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h1K : (1 : ℝ) ≤ K := by
      dsimp only [K]
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    refine max_le (one_le_mul_of_one_le_of_one_le h1K hj_sqrt) ?_
    have hlog4_le : Real.log 4 ≤ Real.log 4 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hj_sqrt
    have h45 : 4 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 5 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      gcongr; norm_num
    calc Real.log (greenSingularVal j)⁻¹
        ≤ 4 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) + 2 * Real.log 4 := hlog_lam
      _ ≤ 5 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) +
            2 * (Real.log 4 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ)) := by linarith
      _ = K * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) := by dsimp only [K]; ring
  have hq_ratio : greenCovEigenval j / (greenSingularVal j) ^ 2 = 1 / ((j : ℝ) + 1) ^ 2 := by
    rw [greenCovEigenval_apply]
    have hne : (greenSingularVal j) ^ 2 ≠ 0 := pow_ne_zero 2 (greenSingularVal_ne_zero j)
    field_simp [hne]
  have hrpow_div : (1 / ((j : ℝ) + 1) ^ 2) * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) =
      1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    rw [one_div_mul_eq_div, ← Real.rpow_natCast ((j : ℝ) + 1) 2,
      ← Real.rpow_sub (by positivity : 0 < (j : ℝ) + 1),
      show (1 / 2 : ℝ) - (2 : ℕ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), one_div]
  calc (greenCovEigenval j / (greenSingularVal j) ^ 2) * max 1 (Real.log (greenSingularVal j)⁻¹)
      = (1 / ((j : ℝ) + 1) ^ 2) * max 1 (Real.log (greenSingularVal j)⁻¹) := by rw [hq_ratio]
    _ ≤ (1 / ((j : ℝ) + 1) ^ 2) * (K * ((j : ℝ) + 1) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmax_le (by positivity)
    _ = K * ((1 / ((j : ℝ) + 1) ^ 2) * ((j : ℝ) + 1) ^ (1 / 2 : ℝ)) := by ring
    _ = K * (1 / ((j : ℝ) + 1) ^ (3 / 2 : ℝ)) := by rw [hrpow_div]

/-- **Repaired critical `p = 1 / 2` stochastic Theorem 2**:
under `Summable (fun j ↦ (q j / (lam j) ^ 2) * max 1 (Real.log (lam j)⁻¹))` and
`|f s| ≤ C_f * holderIndex (1 / 2) s⁻¹` (`s ≥ T_f`), the SAR MSE at `t*(δ) = δ⁻¹` attains
the optimal `O(δ)` (`O(δ ^ (4p / (2p + 1)))` at `p = 1 / 2`) convergence rate. -/
theorem tendsto_rate_sarMildSolutionL2_holder_eq_half
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr_log : Summable (fun j ↦ (q j / (lam j) ^ 2) * max 1 (Real.log (lam j)⁻¹)))
    {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {ρ T_f C_f : ℝ}
    (hsrc : HasSourceCondition A x₀ x_dag (holderIndex (1 / 2)) ρ)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hTf : 0 < T_f) (hCf : 0 ≤ C_f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex (1 / 2) s⁻¹)
    {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) :
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-1 : ℝ)).toNNReal
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P ≤
        C * δ ^ (1 : ℝ) := by
  have htr : SummableInvGramTrace lam q :=
    summableInvGramTrace_of_summable_log_trace hq htr_log
  obtain ⟨C_v, hCv_pos, hvar_pt⟩ := modalSarVariance_le_holder_eq_half hTf hCf hf hf_bd
  let S_log : ℝ := ∑' j, (q j / (lam j) ^ 2) * max 1 (Real.log (lam j)⁻¹)
  have hS_nn : 0 ≤ S_log :=
    tsum_nonneg fun j ↦ mul_nonneg (div_nonneg (hq j) (sq_nonneg (lam j))) (by positivity)
  have hcore := tendsto_rate_sarMildSolutionL2_holder_core hA hq htr hy hβ
    (by norm_num : (0 : ℝ) < 1 / 2) hTf hsrc hf hyδ
    ⟨C_v * S_log + 1, by positivity, fun t ht ↦ ?_⟩
  · simpa only [show (-2 / (2 * (1 / 2 : ℝ) + 1) : ℝ) = -1 by norm_num,
      show (4 * (1 / 2 : ℝ) / (2 * (1 / 2 : ℝ) + 1) : ℝ) = 1 by norm_num] using hcore
  · have ht_pos : 0 < (t : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have htsum : (∑' j, modalSarVariance (lam j) (q j) f t) ≤
        (C_v * (t : ℝ) ^ (-1 : ℝ)) * S_log := by
      dsimp only [S_log]
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum
        (fun j ↦ (hvar_pt (hA.lam_pos j) (hq j) t ht).trans_eq (by ring))
        (summable_modalSarVariance hA.lam_pos hq htr hf t) (htr_log.mul_left _)
    have hC_ge : C_v * S_log ≤ C_v * S_log + 1 := by linarith
    calc (∑' j, modalSarVariance (lam j) (q j) f t)
        ≤ (C_v * (t : ℝ) ^ (-1 : ℝ)) * S_log := htsum
      _ = (C_v * S_log) * (t : ℝ) ^ (-1 : ℝ) := by ring
      _ ≤ (C_v * S_log + 1) * (t : ℝ) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg ht_pos.le _)
      _ = (C_v * S_log + 1) * (t : ℝ) ^ (-2 * (1 / 2 : ℝ)) := by norm_num

/-- Power-trace corollary at `p = 1 / 2`: `Summable (fun j ↦ q j / (lam j) ^ (2 + ε))` (`ε > 0`)
yields the optimal `O(δ)` convergence rate. -/
theorem tendsto_rate_sarMildSolutionL2_of_holder_eq_half_rpow
    {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    {ε : ℝ} (hε : 0 < ε) (htr_eps : Summable (fun j ↦ q j / (lam j) ^ (2 + ε)))
    {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {ρ T_f C_f : ℝ}
    (hsrc : HasSourceCondition A x₀ x_dag (holderIndex (1 / 2)) ρ)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hTf : 0 < T_f) (hCf : 0 ≤ C_f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex (1 / 2) s⁻¹)
    {yδ : ℝ → Y} (hyδ : ∀ δ > 0, ‖yδ δ - y‖ ≤ δ) :
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-1 : ℝ)).toNNReal
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ (yδ δ) hβ u lam q f (tStar δ)) ω - x_dag‖ ^ 2 ∂P ≤
        C * δ ^ (1 : ℝ) :=
  tendsto_rate_sarMildSolutionL2_holder_eq_half hA hq
    (summable_log_trace_of_rpow hA.lam_pos hA.lam_antitone hq hε htr_eps)
    hy hβ hsrc hf hTf hCf hf_bd hyδ

/-- Concrete critical `p = 1 / 2` stochastic Theorem 2 rate `O(δ)` on `(greenOp, greenCovOp)` for
`greenBenchX` (`1 / 2 ∈ Ioo 0 (5 / 8)`). -/
theorem tendsto_rate_sarMildSolutionL2_greenBenchX_holder_eq_half
    {T_f C_f : ℝ} {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (hTf : 0 < T_f) (hCf : 0 ≤ C_f)
    (hf_bd : ∀ s ≥ T_f, |f s| ≤ C_f * holderIndex (1 / 2) s⁻¹)
    {yδ : ℝ → MeasureTheory.Lp ℝ 2 unitIccMeasure}
    (hyδ : ∀ δ > 0, ‖yδ δ - greenBenchY‖ ≤ δ) :
    let P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let tStar : ℝ → ℝ≥0 := fun δ ↦ (δ ^ (-1 : ℝ)).toNNReal
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∫ ω, ‖(sarMildSolutionL2 greenOp 0 (yδ δ) hβ greenKerPerpBasis greenSingularVal
        greenCovEigenval f (tStar δ)) ω - greenBenchX‖ ^ 2 ∂P ≤
        C * δ ^ (1 : ℝ) := by
  obtain ⟨v, hv⟩ := exists_cfc_holderIndex_gramOp_eq_greenBenchX (p := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hsrc : HasSourceCondition greenOp 0 greenBenchX (holderIndex (1 / 2)) ‖v‖ :=
    (hasSourceCondition_def _ _ _ _ _).mpr ⟨-v, norm_neg v ▸ le_rfl, by rw [zero_sub, hv, map_neg]⟩
  exact tendsto_rate_sarMildSolutionL2_holder_eq_half isSingularBasis_greenOp
    greenCovEigenval_nonneg summable_log_trace_greenCovEigenval greenOp_greenBenchX
    isIndepBrownianFamily_infinitePi_gluedWienerProcess hsrc hf hTf hCf hf_bd hyδ

end BoundaryHalfRates
end Papers.arxiv_2201_09411
