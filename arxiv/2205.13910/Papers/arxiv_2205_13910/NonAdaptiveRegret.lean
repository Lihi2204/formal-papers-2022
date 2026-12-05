module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2205_13910.Defs
public import Papers.arxiv_2205_13910.DualAveraging
public import Papers.arxiv_2205_13910.L1Geometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Papers.arxiv_2205_13910.CausalRegret

/-!
# Non-Adaptive Regret Bounds for $\ell_1$-Randomized Online Dual Averaging

Formalization of the non-adaptive meta-regret inequality (`eq:meta_main`), Theorem 1
(`no-noise-reg`), Theorem 2 (`noisy-reg`) together with its step-size discrepancy witness, and
Corollaries 1 and 2 (`cor1`, `cor2`, including the open-ball counterexample and closed-ball repair)
of `arXiv:2205.13910`.

## Main declarations

- `da_constStep_expected_regret_le_canceling`, `da_constStep_expected_regret_le_noisy`:
  common non-adaptive meta-regret inequality (`eq:meta_main`).
- `thm_no_noise_reg`: Theorem 1 (`no-noise-reg`).
- `noisyRegH`, `noisyRegEtaProof`, `noisyRegEtaStated`, `thm_noisy_reg_of_etaProof`,
  `thm_noisy_reg_of_etaStated_le_23`, `thm_noisy_reg_of_etaStated`,
  `noisy_reg_eta_discrepancy_witness`: Theorem 2 (`noisy-reg`) and parameter discrepancy analysis.
- `cor1_open_ball_counterexample`, `cor1_closed_ball_repair`, `cor2`,
  `thm_no_noise_reg_simplex_l2`: Corollaries 1 and 2 (`cor1`, `cor2`) and the $p=1, q=2$
  simplex remark.

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Section 4 (Theorems `\ref{no-noise-reg}`, `\ref{noisy-reg}`, Corollaries `\ref{cor1}`,
  `\ref{cor2}`), Appendix  (`\eqref{eq:meta_main}`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology Pointwise

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### Common Non-Adaptive Meta-Regret Inequality (`eq:meta_main`) -/

private theorem da_constStep_expected_regret_core {p pStar q : ℝ≥0∞}
    (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_cp : IsCompact Θ) (hV_lsc : LowerSemicontinuousOn V Θ)
    (hV : IsOneStronglyConvexOn p Θ V) {R L : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ} (hη : 0 < η) (h : ℕ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ' ξ'' : ℕ → Ω → ℝ}
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ)
    (hinner_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      ⟪daGrad Θ V f (constStepRule η) h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
        daIter Θ V f (constStepRule η) h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t -
          x⟫) P)
    (hsmooth : ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      ∫ ω, (∑ t ∈ Finset.range T,
          ⟪daGrad Θ V f (constStepRule η) h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t,
            daIter Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
              (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t - x⟫) ∂P +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t)
    (hnorm_int : ∀ t, Integrable (fun ω ↦ Convex.lpNorm pStar
      (daGrad Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
        (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2) P) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      R ^ 2 / η + (η / 2) * ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
          (daGrad Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  have hsum_int : Integrable (fun ω ↦ R ^ 2 / η + (η / 2) * ∑ t ∈ Finset.range T,
      Convex.lpNorm pStar (daGrad Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
        (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2) P :=
    (integrable_const _).add ((integrable_finsetSum _ fun t _ ↦ hnorm_int t).const_mul _)
  have hmono := integral_mono hinner_int hsum_int fun ω ↦ da_constStep_regret_le hpq hΘ_ne hΘ_cp
    hV_lsc hV hR hη f h (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) T hx
  rw [integral_add (integrable_const _)
      ((integrable_finsetSum _ fun t _ ↦ hnorm_int t).const_mul _),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
    integral_finsetSum _ fun t _ ↦ hnorm_int t] at hmono
  linarith

/-- Common non-adaptive meta-regret inequality (`eq:meta_main`) under canceling noise. -/
theorem da_constStep_expected_regret_le_canceling (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    {η : ℝ} (hη : 0 < η) (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t)
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      R ^ 2 / η + (η / 2) * ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
          (daGrad Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  have hs := da_expected_regret_smoothing_le_canceling hd hΘ_cp hΘ_conv hV_lsc hV hL hf_conv hf_lip
    (constStepRule η) (measurable_constStepRule η) h hh hζ_meas hζ_law hζ_indep hξ_eq T hx
  exact da_constStep_expected_regret_core hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hR hη h T hx hs.2.1 hs.2.2
    fun t ↦ (expected_daGrad_lpNorm_sq_le_canceling hd hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hL hf_lip
      (constStepRule η) (measurable_constStepRule η) h hh hζ_meas hζ_law hζ_indep hξ_eq t).1

/-- Common non-adaptive meta-regret inequality (`eq:meta_main`) under adversarial noise. -/
theorem da_constStep_expected_regret_le_noisy (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2)
    {L : ℝ} (hL : 0 ≤ L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    {η : ℝ} (hη : 0 < η) (h : ℕ → ℝ) (hh : ∀ t, 0 < h t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    (T : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      R ^ 2 / η + (η / 2) * ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
          (daGrad Θ V f (constStepRule η) h (fun k ↦ ζ k ω)
            (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P +
        L * bSeq q d * ∑ t ∈ Finset.range T, h t := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hs := da_expected_regret_smoothing_le_noisy hd hΘ_cp hΘ_conv hV_lsc hV hL hf_conv hf_lip
    (constStepRule η) (measurable_constStepRule η) h hh hζ_meas hζ_law hζ_indep hξ'_meas hξ''_meas
    hξ'_mem hξ''_mem hnoise_indep T hx
  exact da_constStep_expected_regret_core hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hR hη h T hx hs.2.1 hs.2.2
    fun t ↦ integrable_daGrad_lpNorm_sq_noisy hd_pos hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hL hf_lip
      (constStepRule η) (measurable_constStepRule η) h hh hζ_meas hζ_law hξ'_meas hξ''_meas
      hξ'_mem hξ''_mem t

/-! ### Theorem 1: Canceling-Noise Non-Adaptive Regret (`no-noise-reg`) -/

private theorem twelve_mul_one_add_sqrt2_sq :
    12 * (1 + Real.sqrt 2) ^ 2 = 2 * (Real.sqrt 6 + Real.sqrt 12) ^ 2 := by
  have h612 : Real.sqrt 6 * Real.sqrt 12 = 6 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (6 * 12 : ℝ) = 6 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem six_mul_one_add_sqrt2_sq :
    6 * (1 + Real.sqrt 2) ^ 2 = (Real.sqrt 6 + Real.sqrt 12) ^ 2 := by
  linarith [twelve_mul_one_add_sqrt2_sq]

private theorem two_mul_sqrt6_add_sqrt12_le : 2 * (Real.sqrt 6 + Real.sqrt 12) ≤ 11.8274 := by
  have h6 : Real.sqrt 6 ≤ 24495 / 10000 :=
    (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have h12 : Real.sqrt 12 ≤ 34642 / 10000 :=
    (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  linarith

/-- Theorem 1 (`no-noise-reg`): non-adaptive regret bound under canceling noise. -/
theorem thm_no_noise_reg (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 < L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    (T : ℕ) (hT : 0 < T) {h₀ : ℝ} (hh₀_pos : 0 < h₀)
    (hh₀_le : h₀ ≤ (7 * R / (100 * bSeq q d * Real.sqrt T)) *
      (d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f
            (constStepRule ((constA1 * R / L) *
              Real.sqrt ((d : ℝ) ^ (-1 - 2 * (min q 2)⁻¹.toReal + 2 * p⁻¹.toReal) / T)))
            (fun _ ↦ h₀) (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) -
          f t x)) ∂P ≤
      11.9 * R * L * Real.sqrt ((T : ℝ) *
        (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) := by
  have hd_rpos : (0 : ℝ) < d := by positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hb_pos : 0 < bSeq q d := bSeq_pos hd
  let E : ℝ := 1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal
  let S : ℝ := Real.sqrt ((T : ℝ) * (d : ℝ) ^ E)
  have hdE_pos : 0 < (d : ℝ) ^ E := Real.rpow_pos_of_pos hd_rpos E
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hT_pos hdE_pos)
  have hsqrt_inv : Real.sqrt ((d : ℝ) ^ (-1 - 2 * (min q 2)⁻¹.toReal + 2 * p⁻¹.toReal) / T) =
      S⁻¹ := by
    rw [show (-1 - 2 * (min q 2)⁻¹.toReal + 2 * p⁻¹.toReal : ℝ) = -E by dsimp [E]; ring,
      Real.rpow_neg hd_rpos.le, div_eq_inv_mul, ← mul_inv, Real.sqrt_inv]
  have hA1_pos : 0 < constA1 := constA1_def ▸ inv_pos.mpr (by positivity)
  let η : ℝ := (constA1 * R / L) *
    Real.sqrt ((d : ℝ) ^ (-1 - 2 * (min q 2)⁻¹.toReal + 2 * p⁻¹.toReal) / T)
  have hη_pos : 0 < η :=
    mul_pos (div_pos (mul_pos hA1_pos hR0) hL) (Real.sqrt_pos.mpr (by positivity))
  have hmeta := da_constStep_expected_regret_le_canceling hd hpq hΘ_cp hΘ_conv hV_lsc hV hR hL.le
    hf_conv hf_lip hη_pos (fun _ ↦ h₀) (fun _ ↦ hh₀_pos) hζ_meas hζ_law hζ_indep hξ_eq T hx
  have hsum_var : ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar (daGrad Θ V f (constStepRule η)
      (fun _ ↦ h₀) (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P ≤
      12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 * S ^ 2 := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      (expected_daGrad_lpNorm_sq_le_canceling hd hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hL.le hf_lip
        (constStepRule η) (measurable_constStepRule η) (fun _ ↦ h₀) (fun _ ↦ hh₀_pos)
        hζ_meas hζ_law hζ_indep hξ_eq t).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    dsimp [S]; rw [Real.sq_sqrt (mul_pos hT_pos hdE_pos).le]; linarith
  have hη_eq : η = (constA1 * R / L) * S⁻¹ := by dsimp [η]; rw [hsqrt_inv]
  have hterm1 : R ^ 2 / η = (Real.sqrt 6 + Real.sqrt 12) * R * L * S := by
    rw [hη_eq, constA1_def]; field_simp [hR0.ne', hL.ne', hS_pos.ne']
  have hterm2 : (η / 2) * ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
      (daGrad Θ V f (constStepRule η) (fun _ ↦ h₀) (fun k ↦ ζ k ω)
        (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P ≤
      (Real.sqrt 6 + Real.sqrt 12) * R * L * S := by
    refine (mul_le_mul_of_nonneg_left hsum_var (by positivity)).trans_eq ?_
    rw [hη_eq, constA1_def, twelve_mul_one_add_sqrt2_sq]
    have hs612 : Real.sqrt 6 + Real.sqrt 12 ≠ 0 := by positivity
    field_simp [hL.ne', hS_pos.ne', hs612]
  have hterm3 : L * bSeq q d * ∑ _t ∈ Finset.range T, h₀ ≤ (7 / 100 : ℝ) * R * L * S := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpow : (d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal) = Real.sqrt ((d : ℝ) ^ E) := by
      rw [show (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal : ℝ) = E * (1 / 2) by dsimp [E]; ring,
        Real.rpow_mul hd_rpos.le, ← Real.sqrt_eq_rpow]
    calc L * bSeq q d * ((T : ℝ) * h₀)
        ≤ L * bSeq q d * ((T : ℝ) * ((7 * R / (100 * bSeq q d * Real.sqrt T)) *
          (d : ℝ) ^ (1 / 2 + (min q 2)⁻¹.toReal - p⁻¹.toReal))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh₀_le hT_pos.le)
            (mul_nonneg hL.le hb_pos.le)
      _ = (7 / 100 : ℝ) * R * L * (Real.sqrt T * Real.sqrt ((d : ℝ) ^ E)) := by
          rw [hpow]
          have hsqT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
          have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
          field_simp [hb_pos.ne', hsqrtT_ne]; nlinarith [hsqT]
      _ = (7 / 100 : ℝ) * R * L * S := by rw [← Real.sqrt_mul hT_pos.le]
  have hconst : 2 * (Real.sqrt 6 + Real.sqrt 12) + (7 / 100 : ℝ) ≤ 11.9 := by
    linarith [two_mul_sqrt6_add_sqrt12_le]
  calc ∫ ω, (∑ t ∈ Finset.range T, (f t (daIter Θ V f (constStepRule η) (fun _ ↦ h₀)
          (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P
      ≤ R ^ 2 / η + (η / 2) * ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar (daGrad Θ V f
          (constStepRule η) (fun _ ↦ h₀) (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2
          ∂P + L * bSeq q d * ∑ _t ∈ Finset.range T, h₀ := hmeta
    _ ≤ (2 * (Real.sqrt 6 + Real.sqrt 12) + 7 / 100) * (R * L * S) := by linarith
    _ ≤ 11.9 * R * L * S := by
        have := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ R * L * S); linarith

/-! ### Theorem 2: Adversarial-Noise Non-Adaptive Regret (`noisy-reg`) and Discrepancy -/

/-- Optimal smoothing parameter $h$ in Theorem 2 (`noisy-reg`, line 345). -/
noncomputable def noisyRegH (p q : ℝ≥0∞) (d : ℕ) (R L σ : ℝ) (T : ℕ) : ℝ :=
  (Real.sqrt 2 * R * σ / (L * bSeq q d)) ^ (1 / 2 : ℝ) *
    (T : ℝ) ^ (-(1 / 4 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)

/-- Definitional expansion of `noisyRegH`. -/
theorem noisyRegH_def (p q : ℝ≥0∞) (d : ℕ) (R L σ : ℝ) (T : ℕ) :
    noisyRegH p q d R L σ T =
      (Real.sqrt 2 * R * σ / (L * bSeq q d)) ^ (1 / 2 : ℝ) *
        (T : ℝ) ^ (-(1 / 4 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2) := by rfl

/-- Step size $\eta$ minimizing the upper bound in the proof of Theorem 2 (`line 1041`). -/
noncomputable def noisyRegEtaProof (p q : ℝ≥0∞) (d : ℕ) (R L σ : ℝ) (T : ℕ) : ℝ :=
  (R / Real.sqrt ((T : ℝ) * L)) *
    ((σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
        Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)) +
      constA2 * L * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) ^ (-(1 / 2 : ℝ))

/-- Definitional expansion of `noisyRegEtaProof`. -/
theorem noisyRegEtaProof_def (p q : ℝ≥0∞) (d : ℕ) (R L σ : ℝ) (T : ℕ) :
    noisyRegEtaProof p q d R L σ T =
      (R / Real.sqrt ((T : ℝ) * L)) *
        ((σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
            Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)) +
          constA2 * L *
            (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Step size $\eta$ literally stated in Theorem 2 (`line 343`, missing a factor of $2$). -/
noncomputable def noisyRegEtaStated (p q : ℝ≥0∞) (d : ℕ) (R L σ : ℝ) (T : ℕ) : ℝ :=
  (R / Real.sqrt ((T : ℝ) * L)) *
    ((σ * bSeq q d / (Real.sqrt 2 * R)) *
        Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)) +
      constA2 * L * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) ^ (-(1 / 2 : ℝ))

/-- Definitional expansion of `noisyRegEtaStated`. -/
theorem noisyRegEtaStated_def (p q : ℝ≥0∞) (d : ℕ) (R L σ : ℝ) (T : ℕ) :
    noisyRegEtaStated p q d R L σ T =
      (R / Real.sqrt ((T : ℝ) * L)) *
        ((σ * bSeq q d / (Real.sqrt 2 * R)) *
            Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)) +
          constA2 * L *
            (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) ^ (-(1 / 2 : ℝ)) := by rfl

private theorem noisyRegH_pos (hd : 3 ≤ d) {p q : ℝ≥0∞} [Fact (1 ≤ q)] {R L σ : ℝ} {T : ℕ}
    (hR0 : 0 < R) (hL : 0 < L) (hσ0 : 0 < σ) (hT : 0 < T) :
    0 < noisyRegH p q d R L σ T := by
  have hb := bSeq_pos (q := q) hd
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [noisyRegH_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos hs2 hR0) hσ0)
    (mul_pos hL hb)) _) (Real.rpow_pos_of_pos hT_pos _)) (Real.rpow_pos_of_pos hd_pos _)

private theorem noisyRegEta_eq_inv_sqrt (hd : 3 ≤ d) {p q : ℝ≥0∞} [Fact (1 ≤ q)] {R L σ c : ℝ}
    {T : ℕ} (hR0 : 0 < R) (hL : 0 < L) (hσ0 : 0 < σ) (hT : 0 < T) (hc : 0 < c) :
    (R / Real.sqrt ((T : ℝ) * L)) *
        ((c * σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
            Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)) +
          constA2 * L * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) ^ (-(1 / 2 : ℝ)) =
      R / Real.sqrt ((T : ℝ) *
        (constA2 * L ^ 2 * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
          c * (L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
            Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))))) := by
  have hb := bSeq_pos (q := q) hd
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hd_pos : (0 : ℝ) < d := by positivity
  have hA2_pos : 0 < constA2 := by rw [constA2_def]; positivity
  let X : ℝ := (c * σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
      Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)) +
    constA2 * L * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)
  have hX_pos : 0 < X := by
    have h1 : 0 < (c * σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
        Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)) :=
      mul_pos (div_pos (mul_pos (mul_pos hc hσ0) hb) (by positivity))
        (Real.sqrt_pos.mpr (mul_pos hT_pos (Real.rpow_pos_of_pos hd_pos _)))
    have h2 : 0 < constA2 * L * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) :=
      mul_pos (mul_pos hA2_pos hL) (Real.rpow_pos_of_pos hd_pos _)
    linarith
  have hpow : X ^ (-(1 / 2 : ℝ)) = (Real.sqrt X)⁻¹ := by
    rw [Real.rpow_neg hX_pos.le, ← Real.sqrt_eq_rpow]
  have hLX : L * X = constA2 * L ^ 2 * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
      c * (L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
        Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))) := by
    dsimp [X]; ring
  have hdiv : (R / Real.sqrt ((T : ℝ) * L)) * X ^ (-(1 / 2 : ℝ)) =
      R / (Real.sqrt ((T : ℝ) * L) * Real.sqrt X) := by
    rw [hpow, ← one_div, div_mul_div_comm, mul_one]
  rw [hdiv, ← Real.sqrt_mul (mul_pos hT_pos hL).le, mul_assoc, hLX]

private theorem noisyReg_params_rel (hd : 3 ≤ d) (p : ℝ≥0∞) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {R L σ : ℝ} {T : ℕ} (hR0 : 0 < R) (hL : 0 < L) (hσ0 : 0 < σ) (hT : 0 < T) :
    let B := L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
      Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))
    let U := Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
      Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)
    (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / (2 * noisyRegH p q d R L σ T ^ 2) = B ∧
      L * bSeq q d * (T : ℝ) * noisyRegH p q d R L σ T = (2 : ℝ) ^ (1 / 4 : ℝ) * U ∧
      R * Real.sqrt ((T : ℝ) * B) = (2 : ℝ) ^ (-(3 / 4 : ℝ)) * U := by
  intro B U
  have hd_pos : (0 : ℝ) < d := by positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hb := bSeq_pos (q := q) hd
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let q₁ : ℝ := Real.sqrt 2 * R * σ / (L * bSeq q d)
  have hq₁_pos : 0 < q₁ := div_pos (mul_pos (mul_pos hs2 hR0) hσ0) (mul_pos hL hb)
  have hq1_sq : (q₁ ^ (1 / 2 : ℝ)) ^ 2 = q₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq₁_pos.le]; norm_num
  have hT2_sq : ((T : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
  have hd_sq : ((d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ^ 2 = (d : ℝ) ^ (2 - p⁻¹.toReal) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; push_cast; ring
  have hH_sq : noisyRegH p q d R L σ T ^ 2 =
      q₁ * (T : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (2 - p⁻¹.toReal) := by
    rw [noisyRegH_def]
    change (q₁ ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-(1 / 4 : ℝ)) *
      (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ^ 2 = _
    rw [mul_pow, mul_pow, hq1_sq, hT2_sq, hd_sq]
  have hsqrt_Td : Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)) =
      (T : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (2 - p⁻¹.toReal) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hT_pos.le (Real.rpow_nonneg hd_pos.le _),
      ← Real.rpow_mul hd_pos.le]; congr 2; ring
  have hd4 : (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) =
      (d : ℝ) ^ (2 - p⁻¹.toReal) * (d : ℝ) ^ (2 - p⁻¹.toReal) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hTinv : ((T : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ = (T : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hT_pos.le, inv_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hH_sq, hd4]
    dsimp [B]; rw [hsqrt_Td, ← hTinv]
    have hq1_ne : q₁ ≠ 0 := hq₁_pos.ne'
    have hd2_ne : (d : ℝ) ^ (2 - p⁻¹.toReal) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
    have hT12_ne : (T : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    dsimp [q₁]
    field_simp [hq1_ne, hd2_ne, hT12_ne, hs2.ne', hR0.ne', hL.ne', hb.ne', hσ0.ne']
  · rw [noisyRegH_def]
    have hX_eq : L * bSeq q d * q₁ ^ (1 / 2 : ℝ) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (R * L * σ) * Real.sqrt (bSeq q d) := by
      have h2 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have hsq : (L * bSeq q d * q₁ ^ (1 / 2 : ℝ)) ^ 2 =
          ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (R * L * σ) * Real.sqrt (bSeq q d)) ^ 2 := by
        simp_rw [mul_pow]
        rw [h2, hq1_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hb.le]
        dsimp [q₁]; field_simp [hL.ne', hb.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    have hT34 : (T : ℝ) * (T : ℝ) ^ (-(1 / 4 : ℝ)) = (T : ℝ) ^ (3 / 4 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos]; norm_num
    change L * bSeq q d * (T : ℝ) *
        (q₁ ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-(1 / 4 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) = _
    calc L * bSeq q d * (T : ℝ) *
          (q₁ ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-(1 / 4 : ℝ)) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2))
        = (L * bSeq q d * q₁ ^ (1 / 2 : ℝ)) * ((T : ℝ) * (T : ℝ) ^ (-(1 / 4 : ℝ))) *
            (d : ℝ) ^ (1 - p⁻¹.toReal / 2) := by ring
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * U := by rw [hX_eq, hT34]; dsimp [U]; ring
  · have h2 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 = (2 * Real.sqrt 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (-(3 / 4 : ℝ)) * (2 : ℕ) = -(3 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hT_sq : ((T : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (T : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num, Real.rpow_add hT_pos, Real.rpow_one]
    have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hL.le (by positivity)) (Real.sqrt_nonneg _)
    have hU_sq : U ^ 2 = (R * L * σ) * ((T : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * bSeq q d *
        ((d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ^ 2 := by
      dsimp [U]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hb.le]
    have hsq : (R * Real.sqrt ((T : ℝ) * B)) ^ 2 = ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * U) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hT_pos.le hB_nn), mul_pow, hU_sq, h2, hT_sq, hd_sq]
      dsimp [B]; rw [hsqrt_Td]; field_simp [hs2.ne', hR0.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

private theorem noisy_meta_rhs_exact (hd : 3 ≤ d) (p : ℝ≥0∞) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {R L σ c : ℝ} {T : ℕ} (hR0 : 0 < R) (hL : 0 < L) (hσ0 : 0 < σ) (hT : 0 < T) (hc : 0 < c) :
    R ^ 2 / (R / Real.sqrt ((T : ℝ) *
        (constA2 * L ^ 2 * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
          c * (L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
            Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)))))) +
      ((R / Real.sqrt ((T : ℝ) *
          (constA2 * L ^ 2 * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
            c * (L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
              Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)))))) / 2) *
        (T : ℝ) * (12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
          (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / noisyRegH p q d R L σ T ^ 2) +
      L * bSeq q d * (T : ℝ) * noisyRegH p q d R L σ T =
    R * Real.sqrt T *
      ((2 * (constA2 * L ^ 2 * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) +
          (c + 1) * (L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
            Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal)))) /
        Real.sqrt (constA2 * L ^ 2 * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
          c * (L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
            Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))))) +
      (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
        Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) := by
  let E := 1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal
  let A := constA2 * L ^ 2 * (d : ℝ) ^ E
  let B := L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
    Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))
  let U := Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
    Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)
  let h₀ := noisyRegH p q d R L σ T
  change R ^ 2 / (R / Real.sqrt ((T : ℝ) * (A + c * B))) +
      ((R / Real.sqrt ((T : ℝ) * (A + c * B))) / 2) * (T : ℝ) *
        (12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 * (d : ℝ) ^ E +
          (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h₀ ^ 2) +
      L * bSeq q d * (T : ℝ) * h₀ =
    R * Real.sqrt T * ((2 * A + (c + 1) * B) / Real.sqrt (A + c * B)) + (2 : ℝ) ^ (1 / 4 : ℝ) * U
  have hd_pos : (0 : ℝ) < d := by positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hb := bSeq_pos (q := q) hd
  have hA2_pos : 0 < constA2 := by rw [constA2_def]; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hD_pos : 0 < A + c * B := by positivity
  have hsD_ne : Real.sqrt (A + c * B) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hrel := noisyReg_params_rel hd p (q := q) hR0 hL hσ0 hT
  have h2A : 12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 * (d : ℝ) ^ E = 2 * A := by
    dsimp [A]; rw [constA2_def]; ring
  have h2B : (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h₀ ^ 2 = 2 * B := by
    have h1 : (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / (2 * h₀ ^ 2) = B := hrel.1
    rw [← h1]; ring
  have hbias : L * bSeq q d * (T : ℝ) * h₀ = (2 : ℝ) ^ (1 / 4 : ℝ) * U := hrel.2.1
  have hη_mul : Real.sqrt ((T : ℝ) * (A + c * B)) = Real.sqrt T * Real.sqrt (A + c * B) :=
    Real.sqrt_mul hT_pos.le _
  rw [h2A, h2B, hbias, hη_mul]
  field_simp [hsD_ne, (Real.sqrt_pos.mpr hT_pos).ne']
  ring_nf
  simp only [Real.sq_sqrt hD_pos.le, Real.sq_sqrt hT_pos.le]
  ring

private theorem sqrt_bSeq_mul_rpow_sq_eq (hd : 3 ≤ d) (p q : ℝ≥0∞) :
    (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ^ 2 =
      ((d : ℝ) / ((d : ℝ) + 1)) * regretRateFactor p q d ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hb_nn : 0 ≤ bSeq q d := by
    rw [bSeq_def]; refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hd_pos.le _)
    · exact mul_nonneg (Real.exp_pos 1).le (le_trans zero_le_one (one_le_log_of_three_le hd))
  have hd_sq : ((d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ^ 2 = (d : ℝ) ^ (2 - p⁻¹.toReal) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; push_cast; ring
  rw [mul_pow, Real.sq_sqrt hb_nn, hd_sq, bSeq_def, regretRateFactor_def]
  split_ifs with hlt
  · have hnn : 0 ≤ q.toReal * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal) :=
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hd_pos.le _)
    rw [Real.sq_sqrt hnn]
    have hpow : (d : ℝ) ^ q⁻¹.toReal * (d : ℝ) ^ (2 - p⁻¹.toReal) =
        (d : ℝ) * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal) := by
      conv_rhs => lhs; rw [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]; congr 1; ring
    calc ((d : ℝ) + 1)⁻¹ * (q.toReal * (d : ℝ) ^ q⁻¹.toReal) * (d : ℝ) ^ (2 - p⁻¹.toReal)
        = ((d : ℝ) + 1)⁻¹ * (q.toReal * ((d : ℝ) ^ q⁻¹.toReal * (d : ℝ) ^ (2 - p⁻¹.toReal))) :=
        by ring
      _ = ((d : ℝ) / ((d : ℝ) + 1)) * (q.toReal * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal)) := by
        rw [hpow]; ring
  · have hnn : 0 ≤ Real.exp 1 * Real.log d * (d : ℝ) ^ (1 - p⁻¹.toReal) :=
      mul_nonneg (mul_nonneg (Real.exp_pos 1).le (le_trans zero_le_one (one_le_log_of_three_le hd)))
        (Real.rpow_nonneg hd_pos.le _)
    rw [Real.sq_sqrt hnn]
    have hpow : (d : ℝ) ^ (2 - p⁻¹.toReal) = (d : ℝ) * (d : ℝ) ^ (1 - p⁻¹.toReal) := by
      conv_lhs => rw [show (2 - p⁻¹.toReal : ℝ) = 1 + (1 - p⁻¹.toReal) by ring]
      rw [Real.rpow_add hd_pos, Real.rpow_one]
    rw [hpow]; ring

private theorem noisy_reg_core (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 < L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ' : ∀ t, ∫ ω, ξ' t ω ^ 2 ∂P ≤ σ ^ 2)
    (hσ'' : ∀ t, ∫ ω, ξ'' t ω ^ 2 ∂P ≤ σ ^ 2)
    (T : ℕ) (hT : 0 < T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ)
    {η c kB : ℝ} (hc : 0 < c)
    (hη_eq : η = R / Real.sqrt ((T : ℝ) *
      (constA2 * L ^ 2 * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
        c * (L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
          Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))))))
    (hfrac : let E := 1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal
      let A := constA2 * L ^ 2 * (d : ℝ) ^ E
      let B := L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
        Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))
      (2 * A + (c + 1) * B) / Real.sqrt (A + c * B) ≤ 2 * Real.sqrt A + kB * Real.sqrt B) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (constStepRule η) (fun _ ↦ noisyRegH p q d R L σ T)
            (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      11.9 * R * L * Real.sqrt ((T : ℝ) *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) +
        (kB * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ)) *
          (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
            Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hb := bSeq_pos (q := q) hd
  let E : ℝ := 1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal
  let A : ℝ := constA2 * L ^ 2 * (d : ℝ) ^ E
  let B : ℝ := L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
    Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))
  let U : ℝ := Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
    Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)
  let h₀ : ℝ := noisyRegH p q d R L σ T
  have hh₀ : 0 < h₀ := noisyRegH_pos hd hR0 hL hσ0 hT
  have hA2_pos : 0 < constA2 := by rw [constA2_def]; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hη_pos : 0 < η := by rw [hη_eq]; exact div_pos hR0 (Real.sqrt_pos.mpr (by positivity))
  have hmeta := da_constStep_expected_regret_le_noisy hd hpq hΘ_cp hΘ_conv hV_lsc hV hR hL.le
    hf_conv hf_lip hη_pos (fun _ ↦ h₀) (fun _ ↦ hh₀) hζ_meas hζ_law hζ_indep hξ'_meas hξ''_meas
    hξ'_mem hξ''_mem hnoise_indep T hx
  have hvar : ∀ t, ∫ ω, Convex.lpNorm pStar (daGrad Θ V f (constStepRule η) (fun _ ↦ h₀)
      (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P ≤
      12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 * (d : ℝ) ^ E +
        (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h₀ ^ 2 := fun t ↦
    (expected_daGrad_lpNorm_sq_le_noisy hd hpq ⟨x, hx⟩ hΘ_cp hV_lsc hV hL.le hf_lip
      (constStepRule η) (measurable_constStepRule η) (fun _ ↦ h₀) (fun _ ↦ hh₀) hζ_meas hζ_law
      hζ_indep hξ'_meas hξ''_meas hξ'_mem hξ''_mem hnoise_indep hσ' hσ'' t).2
  have hsum_var : ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar (daGrad Θ V f (constStepRule η)
      (fun _ ↦ h₀) (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P ≤
      (T : ℝ) * (12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 * (d : ℝ) ^ E +
        (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / h₀ ^ 2) := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hvar t
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have hstep1 : R ^ 2 / η + (η / 2) * ∑ t ∈ Finset.range T, ∫ ω, Convex.lpNorm pStar
      (daGrad Θ V f (constStepRule η) (fun _ ↦ h₀) (fun k ↦ ζ k ω)
        (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) ^ 2 ∂P + L * bSeq q d * ∑ _t ∈ Finset.range T, h₀ ≤
      R * Real.sqrt T * ((2 * A + (c + 1) * B) / Real.sqrt (A + c * B)) +
        (2 : ℝ) ^ (1 / 4 : ℝ) * U := by
    have hm1 := mul_le_mul_of_nonneg_left hsum_var (by positivity : 0 ≤ η / 2)
    have hexact := noisy_meta_rhs_exact hd p (q := q) hR0 hL hσ0 hT hc
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hη_eq] at hexact
    change _ + _ + L * bSeq q d * ((T : ℝ) * h₀) ≤
      R * Real.sqrt T * ((2 * A + (c + 1) * B) / Real.sqrt (A + c * B)) +
        (2 : ℝ) ^ (1 / 4 : ℝ) * U
    change R ^ 2 / η + (η / 2) * (T : ℝ) * _ + L * bSeq q d * (T : ℝ) * h₀ =
      R * Real.sqrt T * ((2 * A + (c + 1) * B) / Real.sqrt (A + c * B)) +
        (2 : ℝ) ^ (1 / 4 : ℝ) * U at hexact
    linarith
  have hrel := noisyReg_params_rel hd p (q := q) hR0 hL hσ0 hT
  have hR_sqrtB : R * Real.sqrt T * Real.sqrt B = (2 : ℝ) ^ (-(3 / 4 : ℝ)) * U := by
    rw [mul_assoc, ← Real.sqrt_mul hT_pos.le]; exact hrel.2.2
  have h2R_sqrtA : 2 * (R * Real.sqrt T * Real.sqrt A) ≤
      11.9 * R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E) := by
    have hA_eq : Real.sqrt A = (Real.sqrt 6 + Real.sqrt 12) * L * Real.sqrt ((d : ℝ) ^ E) := by
      have hsq : A = ((Real.sqrt 6 + Real.sqrt 12) * L * Real.sqrt ((d : ℝ) ^ E)) ^ 2 := by
        dsimp [A]
        rw [constA2_def, six_mul_one_add_sqrt2_sq, mul_pow, mul_pow,
          Real.sq_sqrt (Real.rpow_pos_of_pos hd_pos E).le]
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hmul : 2 * (R * Real.sqrt T * Real.sqrt A) =
        2 * (Real.sqrt 6 + Real.sqrt 12) * (R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E)) := by
      rw [hA_eq, Real.sqrt_mul hT_pos.le]; ring
    rw [hmul]
    have hconst : 2 * (Real.sqrt 6 + Real.sqrt 12) ≤ 11.9 := by
      linarith [two_mul_sqrt6_add_sqrt12_le]
    calc 2 * (Real.sqrt 6 + Real.sqrt 12) * (R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E))
        ≤ 11.9 * (R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = 11.9 * R * L * Real.sqrt ((T : ℝ) * (d : ℝ) ^ E) := by ring
  have hfrac' := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hR0.le (Real.sqrt_nonneg T))
  have hcomb : R * Real.sqrt T * (2 * Real.sqrt A + kB * Real.sqrt B) =
      2 * (R * Real.sqrt T * Real.sqrt A) + kB * (R * Real.sqrt T * Real.sqrt B) := by ring
  rw [hcomb, hR_sqrtB] at hfrac'
  linarith

/-- Theorem 2 (`noisy-reg`) using the optimal step size `noisyRegEtaProof` (`line 1041`). -/
theorem thm_noisy_reg_of_etaProof (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 < L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ' : ∀ t, ∫ ω, ξ' t ω ^ 2 ∂P ≤ σ ^ 2)
    (hσ'' : ∀ t, ∫ ω, ξ'' t ω ^ 2 ∂P ≤ σ ^ 2)
    (T : ℕ) (hT : 0 < T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (constStepRule (noisyRegEtaProof p q d R L σ T))
            (fun _ ↦ noisyRegH p q d R L σ T)
            (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      11.9 * R * L * Real.sqrt ((T : ℝ) *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) +
        2.4 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
  have hη_eq : noisyRegEtaProof p q d R L σ T = R / Real.sqrt ((T : ℝ) *
      (constA2 * L ^ 2 * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
        1 * (L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
          Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))))) := by
    rw [noisyRegEtaProof_def]
    simpa [one_mul] using noisyRegEta_eq_inv_sqrt hd hR0 hL hσ0 hT one_pos (p := p) (q := q)
  have hcore := noisy_reg_core (kB := 2) hd hpq hΘ_cp hΘ_conv hV_lsc hV hR hR0 hL hf_conv hf_lip
    hζ_meas hζ_law hζ_indep hξ'_meas hξ''_meas hξ'_mem hξ''_mem hnoise_indep hσ0 hσ' hσ'' T hT hx
    one_pos hη_eq ?_
  · have h2pow : 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2.4 := by
      have hneg : (2 : ℝ) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) / 2 := by
        rw [show (-(3 / 4 : ℝ)) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub (by norm_num),
          Real.rpow_one]
      have h14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 / 5 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ ((6 / 5 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 6 / 5 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hfac := sqrt_bSeq_mul_rpow_le_regretRateFactor (p := p) (q := q) hd
    have hrf_nn : 0 ≤ regretRateFactor p q d := by
      rw [regretRateFactor_def]; split_ifs <;> exact Real.sqrt_nonneg _
    have hU : (2 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ)) *
          (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
            Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ≤
        2.4 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
      calc (2 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ)) *
            (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
              Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2))
          = (2 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ)) *
              (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
                (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2))) := by ring
        _ ≤ 2.4 * (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d) := by
            have hT34_nn : 0 ≤ (T : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg T) _
            have hd_nn : 0 ≤ (d : ℝ) ^ (1 - p⁻¹.toReal / 2) :=
              Real.rpow_nonneg (Nat.cast_nonneg d) _
            have hsub : Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
                (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ≤
                Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
              gcongr
            exact mul_le_mul h2pow hsub (by positivity) (by norm_num)
        _ = 2.4 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by ring
    linarith
  · intro E A B
    have hA_nn : 0 ≤ A := by dsimp [A]; rw [constA2_def]; positivity
    have hB_nn : 0 ≤ B := by
      dsimp [B]; have := bSeq_pos (q := q) hd; positivity
    have hsqrt : Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt A + Real.sqrt B)]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
      linarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
    have hAB_pos : 0 < A + B := by
      dsimp [A, B]; have := bSeq_pos (q := q) hd; rw [constA2_def]
      have hd_pos : (0 : ℝ) < d := by positivity
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      positivity
    have heq : (2 * A + (1 + 1) * B) / Real.sqrt (A + 1 * B) = 2 * Real.sqrt (A + B) := by
      rw [one_mul, show (2 * A + (1 + 1) * B : ℝ) = 2 * (A + B) by ring,
        div_eq_iff (Real.sqrt_pos.mpr hAB_pos).ne']
      nlinarith [Real.mul_self_sqrt hAB_pos.le]
    rw [heq]; linarith

private theorem noisyReg_stated_coeff_sq :
    ((3 / Real.sqrt 2) * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤
      33968 / 5656 := by
  let r : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr2 : r ^ 2 = Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hr4 : r ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hr_neg : (2 : ℝ) ^ (-(3 / 4 : ℝ)) = r / 2 := by
    rw [show (-(3 / 4 : ℝ)) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub (by norm_num),
      Real.rpow_one]
  have hsq : ((3 / Real.sqrt 2) * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
      17 / (4 * Real.sqrt 2) + 3 := by
    rw [hr_neg, ← hr2]
    change ((3 / r ^ 2) * (r / 2) + r) ^ 2 = 17 / (4 * r ^ 2) + 3
    field_simp [hr_pos.ne']; nlinarith [hr4]
  have hs2_lo : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [hsq]
  have hdiv : (17 : ℝ) / (4 * Real.sqrt 2) ≤ 17 / (4 * (1414 / 1000)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

private theorem thm_noisy_reg_of_etaStated_raw (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 < L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ' : ∀ t, ∫ ω, ξ' t ω ^ 2 ∂P ≤ σ ^ 2)
    (hσ'' : ∀ t, ∫ ω, ξ'' t ω ^ 2 ∂P ≤ σ ^ 2)
    (T : ℕ) (hT : 0 < T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (constStepRule (noisyRegEtaStated p q d R L σ T))
            (fun _ ↦ noisyRegH p q d R L σ T)
            (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      11.9 * R * L * Real.sqrt ((T : ℝ) *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) +
        ((3 / Real.sqrt 2) * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ)) *
          (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
            Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) := by
  have hη_eq : noisyRegEtaStated p q d R L σ T = R / Real.sqrt ((T : ℝ) *
      (constA2 * L ^ 2 * (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
        2 * (L * (σ * bSeq q d / (2 * Real.sqrt 2 * R)) *
          Real.sqrt ((T : ℝ) * (d : ℝ) ^ (4 - 2 * p⁻¹.toReal))))) := by
    rw [noisyRegEtaStated_def]
    have hs := noisyRegEta_eq_inv_sqrt hd hR0 hL hσ0 hT
      (by norm_num : (0 : ℝ) < 2) (p := p) (q := q)
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have h2s : (2 : ℝ) * σ * bSeq q d / (2 * Real.sqrt 2 * R) =
        σ * bSeq q d / (Real.sqrt 2 * R) := by field_simp [hs2_ne, hR0.ne']
    simpa [h2s] using hs
  refine noisy_reg_core hd hpq hΘ_cp hΘ_conv hV_lsc hV hR hR0 hL hf_conv hf_lip hζ_meas
    hζ_law hζ_indep hξ'_meas hξ''_meas hξ'_mem hξ''_mem hnoise_indep hσ0 hσ' hσ'' T hT hx
    (by norm_num) hη_eq ?_
  intro E A B
  have hA_nn : 0 ≤ A := by dsimp [A]; rw [constA2_def]; positivity
  have hB_nn : 0 ≤ B := by
    dsimp [B]; have := bSeq_pos (q := q) hd; positivity
  have hAB : 0 < A + 2 * B := by
    dsimp [A, B]; have := bSeq_pos (q := q) hd; rw [constA2_def]
    have hd_pos : (0 : ℝ) < d := by positivity
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    positivity
  have hsq1 : (2 * A + (2 + 1) * B) ^ 2 ≤ (4 * A + 9 / 2 * B) * (A + 2 * B) := by
    nlinarith [mul_nonneg hA_nn hB_nn]
  have h1 : (2 * A + (2 + 1) * B) / Real.sqrt (A + 2 * B) ≤ Real.sqrt (4 * A + 9 / 2 * B) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hAB),
      ← Real.sqrt_mul (by positivity : 0 ≤ 4 * A + 9 / 2 * B),
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * A + (2 + 1) * B)]
    exact Real.sqrt_le_sqrt hsq1
  have h2 : Real.sqrt (4 * A + 9 / 2 * B) ≤ Real.sqrt (4 * A) + Real.sqrt (9 / 2 * B) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (4 * A) + Real.sqrt (9 / 2 * B))]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith [mul_nonneg (Real.sqrt_nonneg (4 * A)) (Real.sqrt_nonneg (9 / 2 * B))]
  have h4A : Real.sqrt (4 * A) = 2 * Real.sqrt A := by
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h92B : Real.sqrt (9 / 2 * B) = (3 / Real.sqrt 2) * Real.sqrt B := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  linarith

/-- Theorem 2 (`noisy-reg`) with literally stated `noisyRegEtaStated` when `3 ≤ d ≤ 23`
(the exact `2.4` constant still holds). -/
theorem thm_noisy_reg_of_etaStated_le_23 (hd : 3 ≤ d) (hd23 : d ≤ 23) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 < L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ' : ∀ t, ∫ ω, ξ' t ω ^ 2 ∂P ≤ σ ^ 2)
    (hσ'' : ∀ t, ∫ ω, ξ'' t ω ^ 2 ∂P ≤ σ ^ 2)
    (T : ℕ) (hT : 0 < T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (constStepRule (noisyRegEtaStated p q d R L σ T))
            (fun _ ↦ noisyRegH p q d R L σ T)
            (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      11.9 * R * L * Real.sqrt ((T : ℝ) *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) +
        2.4 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
  have hraw := thm_noisy_reg_of_etaStated_raw hd hpq hΘ_cp hΘ_conv hV_lsc hV hR hR0 hL hf_conv
    hf_lip hζ_meas hζ_law hζ_indep hξ'_meas hξ''_meas hξ'_mem hξ''_mem hnoise_indep hσ0 hσ' hσ''
    T hT hx
  let c : ℝ := (3 / Real.sqrt 2) * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hfrac : (d : ℝ) / ((d : ℝ) + 1) ≤ 23 / 24 := by
    have hd_le : (d : ℝ) ≤ 23 := by exact_mod_cast hd23
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hrf_nn : 0 ≤ regretRateFactor p q d := by
    rw [regretRateFactor_def]; split_ifs <;> exact Real.sqrt_nonneg _
  have hsq : (c * (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2))) ^ 2 ≤
      (2.4 * regretRateFactor p q d) ^ 2 := by
    rw [mul_pow, sqrt_bSeq_mul_rpow_sq_eq hd p q, mul_pow]
    have hc2 : c ^ 2 * ((d : ℝ) / ((d : ℝ) + 1)) ≤ 2.4 ^ 2 := by
      calc c ^ 2 * ((d : ℝ) / ((d : ℝ) + 1)) ≤ (33968 / 5656) * (23 / 24) :=
          mul_le_mul noisyReg_stated_coeff_sq hfrac (by positivity) (by positivity)
        _ ≤ 2.4 ^ 2 := by norm_num
    nlinarith [sq_nonneg (regretRateFactor p q d)]
  have hmain : c * (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ≤
      2.4 * regretRateFactor p q d := by
    have hc_nn : 0 ≤ c := by dsimp [c]; positivity
    have hterm_nn : 0 ≤ c * (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) :=
      mul_nonneg hc_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hd_pos.le _))
    rw [← Real.sqrt_sq hterm_nn, ← Real.sqrt_sq (mul_nonneg (by norm_num) hrf_nn)]
    exact Real.sqrt_le_sqrt hsq
  have hU : c * (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
        Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ≤
      2.4 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
    have hmul := mul_le_mul_of_nonneg_left hmain
      (mul_nonneg (Real.sqrt_nonneg (R * L * σ)) (Real.rpow_nonneg (Nat.cast_nonneg T) (3 / 4 : ℝ)))
    linarith [show Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
        (c * (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2))) =
        c * (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
          Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) by ring,
      show Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * (2.4 * regretRateFactor p q d) =
        2.4 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d by ring]
  linarith

/-- Theorem 2 (`noisy-reg`) with literally stated `noisyRegEtaStated` for all `d ≥ 3`
(requiring constant `2.46` instead of `2.4`). -/
theorem thm_noisy_reg_of_etaStated (hd : 3 ≤ d) {p pStar q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate pStar)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ_cp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hV_lsc : LowerSemicontinuousOn V Θ) (hV : IsOneStronglyConvexOn p Θ V)
    {R : ℝ} (hR : ∀ u ∈ Θ, ∀ v ∈ Θ, V u - V v ≤ R ^ 2) (hR0 : 0 < R)
    {L : ℝ} (hL : 0 < L) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t)) (hf_lip : ∀ t, IsLpLipschitz q L (f t))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ''_meas : ∀ t, Measurable (ξ'' t))
    (hξ'_mem : ∀ t, MemLp (ξ' t) 2 P) (hξ''_mem : ∀ t, MemLp (ξ'' t) 2 P)
    (hnoise_indep : IndepFun (fun ω (t : ℕ) ↦ ζ t ω)
      (fun ω (t : ℕ) ↦ (ξ' t ω, ξ'' t ω)) P)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ' : ∀ t, ∫ ω, ξ' t ω ^ 2 ∂P ≤ σ ^ 2)
    (hσ'' : ∀ t, ∫ ω, ξ'' t ω ^ 2 ∂P ≤ σ ^ 2)
    (T : ℕ) (hT : 0 < T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter Θ V f (constStepRule (noisyRegEtaStated p q d R L σ T))
            (fun _ ↦ noisyRegH p q d R L σ T)
            (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) - f t x)) ∂P ≤
      11.9 * R * L * Real.sqrt ((T : ℝ) *
          (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) +
        2.46 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
  have hraw := thm_noisy_reg_of_etaStated_raw hd hpq hΘ_cp hΘ_conv hV_lsc hV hR hR0 hL hf_conv
    hf_lip hζ_meas hζ_law hζ_indep hξ'_meas hξ''_meas hξ'_mem hξ''_mem hnoise_indep hσ0 hσ' hσ''
    T hT hx
  let c : ℝ := (3 / Real.sqrt 2) * (2 : ℝ) ^ (-(3 / 4 : ℝ)) + (2 : ℝ) ^ (1 / 4 : ℝ)
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hc_le : c ≤ 2.46 := by
    rw [← Real.sqrt_sq hc_nn, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.46)]
    exact Real.sqrt_le_sqrt (le_trans noisyReg_stated_coeff_sq (by norm_num))
  have hfac := sqrt_bSeq_mul_rpow_le_regretRateFactor (p := p) (q := q) hd
  have hrf_nn : 0 ≤ regretRateFactor p q d := by
    rw [regretRateFactor_def]; split_ifs <;> exact Real.sqrt_nonneg _
  have hT34_nn : 0 ≤ (T : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg T) _
  have hd_nn : 0 ≤ (d : ℝ) ^ (1 - p⁻¹.toReal / 2) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hU : c * (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
        Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ≤
      2.46 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
    calc c * (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
          Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2))
        = c * (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
            (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2))) := by ring
      _ ≤ 2.46 * (Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d) := by
          have hsub : Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) *
              (Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ≤
              Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by
            gcongr
          exact mul_le_mul hc_le hsub (by positivity) (by norm_num)
      _ = 2.46 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d := by ring
  linarith

/-- Discrepancy witness between `noisyRegEtaStated` (`line 343`) and `noisyRegEtaProof`
(`line 1041`): `noisyRegEtaStated` is strictly smaller for all valid parameters, and for every
dimension `d ≥ 24` there exist valid parameters where the paper's `eq:meta_main` + Lemma 4 upper
bound evaluated at `noisyRegEtaStated` strictly exceeds the stated `2.4` bound. -/
theorem noisy_reg_eta_discrepancy_witness :
    (∀ {d : ℕ} (p q : ℝ≥0∞), 3 ≤ d → 1 ≤ p → 1 ≤ q → ∀ {R L σ : ℝ} {T : ℕ},
        0 < R → 0 < L → 0 < σ → 0 < T →
        noisyRegEtaStated p q d R L σ T < noisyRegEtaProof p q d R L σ T) ∧
      (∀ d : ℕ, 24 ≤ d → ∃ (p q : ℝ≥0∞) (R L σ : ℝ) (T : ℕ),
        1 ≤ p ∧ 1 ≤ q ∧ 0 < R ∧ 0 < L ∧ 0 < σ ∧ 0 < T ∧
        11.9 * R * L * Real.sqrt ((T : ℝ) *
            (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal)) +
          2.4 * Real.sqrt (R * L * σ) * (T : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor p q d <
        R ^ 2 / noisyRegEtaStated p q d R L σ T +
          (noisyRegEtaStated p q d R L σ T / 2) * (T : ℝ) *
            (12 * (1 + Real.sqrt 2) ^ 2 * L ^ 2 *
                (d : ℝ) ^ (1 + 2 * (min q 2)⁻¹.toReal - 2 * p⁻¹.toReal) +
              (d : ℝ) ^ (4 - 2 * p⁻¹.toReal) * σ ^ 2 / noisyRegH p q d R L σ T ^ 2) +
          L * bSeq q d * (T : ℝ) * noisyRegH p q d R L σ T) := by
  refine ⟨fun {d} p q hd _ hq {R L σ T} hR0 hL hσ0 hT ↦ ?_, fun d hd24 ↦ ?_⟩
  · let _ : Fact (1 ≤ q) := ⟨hq⟩
    have hb := bSeq_pos (q := q) hd
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hd_pos : (0 : ℝ) < d := by positivity
    have hA2_pos : 0 < constA2 := by rw [constA2_def]; positivity
    rw [noisyRegEtaStated_def, noisyRegEtaProof_def]
    refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (by positivity) ?_ (by norm_num))
      (div_pos hR0 (Real.sqrt_pos.mpr (mul_pos hT_pos hL)))
    refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right ?_
      (Real.sqrt_pos.mpr (mul_pos hT_pos (Real.rpow_pos_of_pos hd_pos _)))) le_rfl
    exact div_lt_div_of_pos_left (mul_pos hσ0 hb) (by positivity)
      (by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  · have hd : 3 ≤ d := by omega
    have hd_pos : (0 : ℝ) < d := by positivity
    let σ : ℝ := (10 ^ 12 : ℝ) * d
    have hσ0 : 0 < σ := by positivity
    refine ⟨2, 1, 1, 1, σ, 1, by norm_num, le_rfl, one_pos, one_pos, hσ0, one_pos, ?_⟩
    have hη_eq : noisyRegEtaStated 2 1 d 1 1 σ 1 = 1 / Real.sqrt (((1 : ℕ) : ℝ) *
        (constA2 * 1 ^ 2 * (d : ℝ) ^ (1 + 2 * (min (1 : ℝ≥0∞) 2)⁻¹.toReal -
            2 * (2 : ℝ≥0∞)⁻¹.toReal) +
          2 * (1 * (σ * bSeq 1 d / (2 * Real.sqrt 2 * 1)) *
            Real.sqrt (((1 : ℕ) : ℝ) * (d : ℝ) ^ (4 - 2 * (2 : ℝ≥0∞)⁻¹.toReal))))) := by
      rw [noisyRegEtaStated_def]
      have hs := noisyRegEta_eq_inv_sqrt hd one_pos one_pos hσ0 one_pos
        (by norm_num : (0 : ℝ) < 2) (p := 2) (q := 1)
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have h2s : (2 : ℝ) * σ * bSeq 1 d / (2 * Real.sqrt 2 * 1) =
          σ * bSeq 1 d / (Real.sqrt 2 * 1) := by field_simp [hs2_ne]
      rw [h2s] at hs
      exact hs
    have hexact := noisy_meta_rhs_exact hd 2 (q := 1) one_pos one_pos hσ0 one_pos
      (by norm_num : (0 : ℝ) < 2)
    rw [← hη_eq] at hexact
    let E : ℝ := 1 + 2 * (min (1 : ℝ≥0∞) 2)⁻¹.toReal - 2 * (2 : ℝ≥0∞)⁻¹.toReal
    let A : ℝ := constA2 * 1 ^ 2 * (d : ℝ) ^ E
    let B : ℝ := 1 * (σ * bSeq 1 d / (2 * Real.sqrt 2 * 1)) *
      Real.sqrt ((1 : ℝ) * (d : ℝ) ^ (4 - 2 * (2 : ℝ≥0∞)⁻¹.toReal))
    let U : ℝ := Real.sqrt (1 * 1 * σ) * (1 : ℝ) ^ (3 / 4 : ℝ) *
      Real.sqrt (bSeq 1 d) * (d : ℝ) ^ (1 - (2 : ℝ≥0∞)⁻¹.toReal / 2)
    have hE : E = 2 := by dsimp [E]; norm_num
    have hp4 : (4 - 2 * (2 : ℝ≥0∞)⁻¹.toReal : ℝ) = 3 := by norm_num
    have hp1 : (1 - (2 : ℝ≥0∞)⁻¹.toReal / 2 : ℝ) = 3 / 4 := by norm_num
    have hrel := noisyReg_params_rel hd 2 (q := 1) one_pos one_pos hσ0 one_pos
    have hsqrtB : Real.sqrt B = (2 : ℝ) ^ (-(3 / 4 : ℝ)) * U := by
      have h := hrel.2.2
      simp only [Nat.cast_one, one_mul] at h
      simpa [B, U, one_mul, Real.sqrt_one] using h
    have hA_pos : 0 < A := by dsimp [A]; rw [constA2_def]; positivity
    have hB_pos : 0 < B := by dsimp [B]; have := bSeq_pos (q := 1) hd; positivity
    have hs2_hi : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hd_ge24 : (24 : ℝ) ≤ d := by exact_mod_cast hd24
    have hb_ge : (24 / 25 : ℝ) ≤ bSeq 1 d := by
      rw [bSeq_one hd, le_div_iff₀ (by positivity)]; linarith
    have hA_le : A ≤ 38 * (d : ℝ) ^ (5 / 2 : ℝ) := by
      have hA2_le : constA2 ≤ 38 := by rw [constA2_def]; nlinarith [hs2_hi, Real.sqrt_nonneg 2]
      have hd_le : (d : ℝ) ^ (2 : ℝ) ≤ (d : ℝ) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc A = constA2 * (d : ℝ) ^ (2 : ℝ) := by dsimp [A]; rw [hE, one_pow, mul_one]
        _ ≤ 38 * (d : ℝ) ^ (5 / 2 : ℝ) := mul_le_mul hA2_le hd_le (by positivity) (by norm_num)
    have hB_ge : (10 ^ 11 : ℝ) * (d : ℝ) ^ (5 / 2 : ℝ) ≤ B := by
      have hd32 : (d : ℝ) * Real.sqrt ((1 : ℝ) * (d : ℝ) ^ (3 : ℝ)) = (d : ℝ) ^ (5 / 2 : ℝ) := by
        rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]
        conv_lhs => lhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; congr 1; norm_num
      have hcoef : (10 ^ 11 : ℝ) ≤ 10 ^ 12 * bSeq 1 d / (2 * Real.sqrt 2) := by
        rw [le_div_iff₀ (by positivity)]
        calc (10 ^ 11 : ℝ) * (2 * Real.sqrt 2) ≤ 10 ^ 11 * 3 := by nlinarith
          _ ≤ 10 ^ 12 * (24 / 25 : ℝ) := by norm_num
          _ ≤ 10 ^ 12 * bSeq 1 d := mul_le_mul_of_nonneg_left hb_ge (by positivity)
      calc (10 ^ 11 : ℝ) * (d : ℝ) ^ (5 / 2 : ℝ)
          ≤ (10 ^ 12 * bSeq 1 d / (2 * Real.sqrt 2)) * (d : ℝ) ^ (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = B := by dsimp [B, σ]; rw [hp4, ← hd32]; ring
    have hAB_ratio : A ≤ (1 / 10 ^ 6 : ℝ) * B := by linarith
    have hA2B_le : A + 2 * B ≤ (2 + 1 / 10 ^ 6 : ℝ) * B := by linarith
    have hterm_lo : (3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ)) * U ≤
        1 * Real.sqrt (1 : ℝ) * ((2 * A + (2 + 1) * B) / Real.sqrt (A + 2 * B)) := by
      rw [one_mul, Real.sqrt_one, one_mul]
      have h1 : (3 * B) / Real.sqrt ((2 + 1 / 10 ^ 6 : ℝ) * B) ≤
          (2 * A + (2 + 1) * B) / Real.sqrt (A + 2 * B) :=
        div_le_div₀ (by positivity) (by linarith) (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt hA2B_le)
      have h2 : (3 * B) / Real.sqrt ((2 + 1 / 10 ^ 6 : ℝ) * B) =
          (3 / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ)) * Real.sqrt B := by
        rw [Real.sqrt_mul (by norm_num)]
        field_simp [(Real.sqrt_pos.mpr hB_pos).ne',
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 + 1 / 10 ^ 6)).ne']
        rw [Real.sq_sqrt hB_pos.le]
      rw [h2, hsqrtB] at h1
      calc (3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ)) * U
          = (3 / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ)) * ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * U) := by ring
        _ ≤ _ := h1
    have hU_eq : U = (10 ^ 6 : ℝ) * Real.sqrt (bSeq 1 d) * (d : ℝ) ^ (5 / 4 : ℝ) := by
      dsimp [U, σ]
      have hd54 : (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ) = (d : ℝ) ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add hd_pos]; norm_num
      rw [hp1, Real.one_rpow, mul_one, mul_one, one_mul, Real.sqrt_mul (by norm_num),
        show Real.sqrt (10 ^ 12 : ℝ) = 10 ^ 6 by
          rw [show (10 ^ 12 : ℝ) = (10 ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow]
      calc 10 ^ 6 * (d : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (bSeq 1 d) * (d : ℝ) ^ (3 / 4 : ℝ)
          = 10 ^ 6 * Real.sqrt (bSeq 1 d) * ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ)) := by
            ring
        _ = 10 ^ 6 * Real.sqrt (bSeq 1 d) * (d : ℝ) ^ (5 / 4 : ℝ) := by rw [hd54]
    have hU_lo : (10 ^ 6 : ℝ) * Real.sqrt (24 / 25) * (d : ℝ) ^ (5 / 4 : ℝ) ≤ U := by
      rw [hU_eq]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb_ge) (by positivity)) (by positivity)
    have hc_lo : (2400012 / 1000000 : ℝ) <
        (3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ) +
          (2 : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt (24 / 25) := by
      have h214 : (1189 / 1000 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
        have hpow : ((1189 / 1000 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 1189 / 1000 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        calc (1189 / 1000 : ℝ) = ((1189 / 1000 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := hpow.symm
          _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
      have h2m34 : (1189 / 2000 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [show (-(3 / 4 : ℝ)) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub (by norm_num),
          Real.rpow_one]
        linarith
      have hden : Real.sqrt (2 + 1 / 10 ^ 6 : ℝ) ≤ 14143 / 10000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14143 / 10000)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have h2425 : (9797 / 10000 : ℝ) ≤ Real.sqrt (24 / 25) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9797 / 10000)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hq : (3 * (1189 / 2000 : ℝ) / (14143 / 10000)) ≤
          3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ) :=
        div_le_div₀ (by positivity) (by linarith) (Real.sqrt_pos.mpr (by norm_num)) hden
      have hm := mul_le_mul (add_le_add hq h214) h2425 (by positivity) (by positivity)
      linarith
    have hlog1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.log d) := by
      have he : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
      have h1lt : (1 : ℝ) < Real.log d := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he (by exact_mod_cast hd))
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one h1lt)).mpr h1lt
    have hrf : regretRateFactor 2 1 d = Real.sqrt ((d : ℝ) ^ (3 / 2 : ℝ)) := by
      simp [regretRateFactor_def, hlog1]; congr 2; norm_num
    have hlhs : 11.9 * 1 * 1 * Real.sqrt ((1 : ℝ) * (d : ℝ) ^ E) +
          2.4 * Real.sqrt (1 * 1 * σ) * (1 : ℝ) ^ (3 / 4 : ℝ) * regretRateFactor 2 1 d ≤
        2400011.9 * (d : ℝ) ^ (5 / 4 : ℝ) := by
      rw [hE, Real.rpow_two, hrf]
      simp only [one_mul, mul_one, Real.one_rpow, Real.sqrt_sq hd_pos.le]
      have hterm2 : Real.sqrt σ * Real.sqrt ((d : ℝ) ^ (3 / 2 : ℝ)) =
          10 ^ 6 * (d : ℝ) ^ (5 / 4 : ℝ) := by
        dsimp [σ]
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt (10 ^ 12 : ℝ) = 10 ^ 6 by
            rw [show (10 ^ 12 : ℝ) = (10 ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le,
          mul_assoc, ← Real.rpow_add hd_pos]
        congr 2; norm_num
      have hd_le : (d : ℝ) ≤ (d : ℝ) ^ (5 / 4 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (d : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [mul_assoc (2.4 : ℝ), hterm2]; linarith
    have hrhs_lo : (2400012 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ) <
        1 * Real.sqrt (1 : ℝ) * ((2 * A + (2 + 1) * B) / Real.sqrt (A + 2 * B)) +
          (2 : ℝ) ^ (1 / 4 : ℝ) * U := by
      have hcomb := add_le_add hterm_lo (le_rfl : (2 : ℝ) ^ (1 / 4 : ℝ) * U ≤ _)
      have hfactor : (3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ)) * U +
            (2 : ℝ) ^ (1 / 4 : ℝ) * U =
          (3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ) +
            (2 : ℝ) ^ (1 / 4 : ℝ)) * U := by ring
      have hcU : (2400012 / 1000000 : ℝ) * ((10 ^ 6 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ)) <
          (3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ) +
            (2 : ℝ) ^ (1 / 4 : ℝ)) * U := by
        calc (2400012 / 1000000 : ℝ) * ((10 ^ 6 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ))
            < ((3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ) +
                (2 : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt (24 / 25)) *
                ((10 ^ 6 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ)) :=
              mul_lt_mul_of_pos_right hc_lo (by positivity)
          _ = (3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ) +
                (2 : ℝ) ^ (1 / 4 : ℝ)) *
                ((10 ^ 6 : ℝ) * Real.sqrt (24 / 25) * (d : ℝ) ^ (5 / 4 : ℝ)) := by ring
          _ ≤ (3 * (2 : ℝ) ^ (-(3 / 4 : ℝ)) / Real.sqrt (2 + 1 / 10 ^ 6 : ℝ) +
                (2 : ℝ) ^ (1 / 4 : ℝ)) * U :=
              mul_le_mul_of_nonneg_left hU_lo (by positivity)
      calc (2400012 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ)
          = (2400012 / 1000000 : ℝ) * ((10 ^ 6 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ)) := by ring
        _ < _ := hcU
        _ = _ := hfactor.symm
        _ ≤ _ := hcomb
    have hgap : (2400011.9 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ) <
        (2400012 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ) := by
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    dsimp only [A, B, U, E] at hrhs_lo
    simp only [Nat.cast_one] at hexact
    rw [← hexact] at hrhs_lo
    linarith

/-! ### Corollaries 1 and 2 (`cor1`, `cor2`) -/

/-- Counterexample for the literal open-ball statement of Corollary 1 (`cor1`): for every `d ≥ 1`,
the open $\ell_2$-ball `Metric.ball 0 1` is non-compact and `daArgmax` can fail to attain a
maximum on it (`V(u) = (1 / 2) * ‖u‖_2^2`). -/
theorem cor1_open_ball_counterexample (hd : 1 ≤ d) :
    ¬ IsCompact (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      ∃ y : EuclideanSpace ℝ (Fin d),
        ¬ ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          IsMaxOn (fun u ↦ ⟪y, u⟫ - (1 / 2 : ℝ) * Convex.lpNorm 2 u ^ 2)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) x := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  refine ⟨fun hcp ↦ ?_, e₀, fun ⟨x, hx_mem, hx_max⟩ ↦ ?_⟩
  · have huniv : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 = Set.univ :=
      IsClopen.eq_univ ⟨hcp.isClosed, Metric.isOpen_ball⟩ ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have h2 : (2 : ℝ) • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by rw [huniv]; trivial
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num), he₀] at h2
    linarith
  · have hx_lt : ‖x‖ < 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hx_mem
    let t : ℝ := (1 + ‖x‖) / 2
    have ht_pos : 0 < t := by have := norm_nonneg x; dsimp [t]; linarith
    have ht_lt : t < 1 := by dsimp [t]; linarith
    have hu_mem : t • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
      exact ht_lt
    have hle := isMaxOn_iff.mp hx_max (t • e₀) hu_mem
    have hiu : ⟪e₀, t • e₀⟫ = t := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀]; ring
    have hnu : Convex.lpNorm 2 (t • e₀) = t := by
      rw [Convex.lpNorm_two_eq, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
    have hix : ⟪e₀, x⟫ ≤ ‖x‖ := by
      simpa [he₀] using real_inner_le_norm e₀ x
    have hnx : Convex.lpNorm 2 x = ‖x‖ := Convex.lpNorm_two_eq x
    rw [hiu, hnu, hnx] at hle
    have hpos : 0 < (3 / 8 : ℝ) * (1 - ‖x‖) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hx_lt))
    have hid : t - 1 / 2 * t ^ 2 - (‖x‖ - 1 / 2 * ‖x‖ ^ 2) = (3 / 8 : ℝ) * (1 - ‖x‖) ^ 2 := by
      dsimp [t]; ring
    linarith

/-- Corollary 1 (`cor1`, closed-ball repair): on the closed unit $\ell_2$-ball
`Metric.closedBall 0 1` with $V(x) = \frac{1}{2}\|x\|_2^2$ and $p = q = 2$, canceling-noise regret
is at most $11.9 L \sqrt{d T}$. -/
theorem cor1_closed_ball_repair (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t))
    (hf_lip : ∀ t, IsLpLipschitz 2 L (f t)) (T : ℕ) (hT : 0 < T) {h₀ : ℝ}
    (hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ (7 / (100 * bSeq 2 d * Real.sqrt T)) * Real.sqrt d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
            (fun u ↦ (1 / 2 : ℝ) * Convex.lpNorm 2 u ^ 2) f
            (constStepRule ((constA1 / L) * Real.sqrt ((d : ℝ)⁻¹ / T)))
            (fun _ ↦ h₀) (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) -
          f t x)) ∂P ≤
      11.9 * L * Real.sqrt ((d : ℝ) * T) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hV_sc : IsOneStronglyConvexOn 2 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      (fun u ↦ (1 / 2 : ℝ) * Convex.lpNorm 2 u ^ 2) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦
          (1 / (2 * ((2 : ℝ≥0∞).toReal - 1))) * Convex.lpNorm 2 u ^ 2) =
        fun u ↦ (1 / 2 : ℝ) * Convex.lpNorm 2 u ^ 2 := by
      funext u; norm_num
    rw [← heq]
    exact isOneStronglyConvexOn_half_lpNorm_sq (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      (by norm_num : (1 : ℝ≥0∞) < 2) le_rfl
  have hV_lsc : LowerSemicontinuousOn (fun u ↦ (1 / 2 : ℝ) * Convex.lpNorm 2 u ^ 2)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (continuous_const.mul ((continuous_lpNorm 2).pow 2)).continuousOn.lowerSemicontinuousOn
  have hR : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ((1 / 2 : ℝ) * Convex.lpNorm 2 u ^ 2) - ((1 / 2 : ℝ) * Convex.lpNorm 2 v ^ 2) ≤
        (1 : ℝ) ^ 2 := by
    intro u hu v _
    have hu0 : 0 ≤ Convex.lpNorm 2 u := Convex.lpNorm_nonneg 2 u
    have hu1 : Convex.lpNorm 2 u ≤ 1 := by
      simpa [Convex.lpNorm_two_eq, dist_zero_right] using Metric.mem_closedBall.mp hu
    nlinarith [sq_nonneg (Convex.lpNorm 2 u), sq_nonneg (Convex.lpNorm 2 v)]
  have hh₀_le' : h₀ ≤ (7 * 1 / (100 * bSeq 2 d * Real.sqrt T)) *
      (d : ℝ) ^ (1 / 2 + (min (2 : ℝ≥0∞) 2)⁻¹.toReal - (2 : ℝ≥0∞)⁻¹.toReal) := by
    rw [show (1 / 2 + (min (2 : ℝ≥0∞) 2)⁻¹.toReal - (2 : ℝ≥0∞)⁻¹.toReal : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, mul_one]
    exact hh₀_le
  have hthm := thm_no_noise_reg hd (inferInstance : ENNReal.HolderConjugate 2 2)
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) hV_lsc hV_sc hR one_pos hL hf_conv
    hf_lip T hT hh₀_pos hh₀_le' hζ_meas hζ_law hζ_indep hξ_eq hx
  have h1 : (-1 - 2 * (min (2 : ℝ≥0∞) 2)⁻¹.toReal + 2 * (2 : ℝ≥0∞)⁻¹.toReal : ℝ) = -1 := by
    norm_num
  have h2 : (1 + 2 * (min (2 : ℝ≥0∞) 2)⁻¹.toReal - 2 * (2 : ℝ≥0∞)⁻¹.toReal : ℝ) = 1 := by
    norm_num
  simpa [h1, h2, Real.rpow_neg_one, Real.rpow_one, mul_comm (T : ℝ) (d : ℝ)] using hthm

/-- Corollary 2 (`cor2`): on the probability simplex `Convex.probSimplex (Fin d)` with
`Convex.negEntropy` and $p = q = 1$, canceling-noise regret is at most
$11.9 L \sqrt{d T \log d}$. -/
theorem cor2 (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t))
    (hf_lip : ∀ t, IsLpLipschitz 1 L (f t)) (T : ℕ) (hT : 0 < T) {h₀ : ℝ}
    (hh₀_pos : 0 < h₀)
    (hh₀_le : h₀ ≤ (7 * Real.sqrt (Real.log d) / (100 * bSeq 1 d * Real.sqrt T)) * Real.sqrt d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Convex.probSimplex (Fin d)) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter (Convex.probSimplex (Fin d)) Convex.negEntropy f
            (constStepRule ((constA1 * Real.sqrt (Real.log d) / L) * Real.sqrt ((d : ℝ)⁻¹ / T)))
            (fun _ ↦ h₀) (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) -
          f t x)) ∂P ≤
      11.9 * L * Real.sqrt ((d : ℝ) * T * Real.log d) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hlog_pos : 0 < Real.log d := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hd)
  have hR0 : 0 < Real.sqrt (Real.log d) := Real.sqrt_pos.mpr hlog_pos
  have hR : ∀ u ∈ Convex.probSimplex (Fin d), ∀ v ∈ Convex.probSimplex (Fin d),
      Convex.negEntropy u - Convex.negEntropy v ≤ Real.sqrt (Real.log d) ^ 2 :=
    fun u hu v hv ↦ by
      rw [Real.sq_sqrt hlog_pos.le]
      exact negEntropy_sub_le_log hd_pos hu hv
  have hh₀_le' : h₀ ≤ (7 * Real.sqrt (Real.log d) / (100 * bSeq 1 d * Real.sqrt T)) *
      (d : ℝ) ^ (1 / 2 + (min (1 : ℝ≥0∞) 2)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal) := by
    rw [show (1 / 2 + (min (1 : ℝ≥0∞) 2)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    exact hh₀_le
  have hthm := thm_no_noise_reg hd ENNReal.HolderConjugate.one_top
    (Convex.isCompact_probSimplex (Fin d)) (Convex.convex_probSimplex (Fin d))
    (Convex.continuous_negEntropy (Fin d)).continuousOn.lowerSemicontinuousOn
    (isOneStronglyConvexOn_negEntropy d) hR hR0 hL hf_conv hf_lip T hT hh₀_pos hh₀_le'
    hζ_meas hζ_law hζ_indep hξ_eq hx
  have h1 : (-1 - 2 * (min (1 : ℝ≥0∞) 2)⁻¹.toReal + 2 * (1 : ℝ≥0∞)⁻¹.toReal : ℝ) = -1 := by
    norm_num
  have h2 : (1 + 2 * (min (1 : ℝ≥0∞) 2)⁻¹.toReal - 2 * (1 : ℝ≥0∞)⁻¹.toReal : ℝ) = 1 := by
    norm_num
  rw [h1, h2, Real.rpow_neg_one, Real.rpow_one] at hthm
  have hrhs : 11.9 * Real.sqrt (Real.log d) * L * Real.sqrt ((T : ℝ) * d) =
      11.9 * L * Real.sqrt ((d : ℝ) * T * Real.log d) := by
    rw [show (d : ℝ) * T * Real.log d = ((T : ℝ) * d) * Real.log d by ring,
      Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg T) (Nat.cast_nonneg d))]
    ring
  linarith

/-- Section 4 remark (`neurips_submission.tex:379`): on the probability simplex
`Convex.probSimplex (Fin d)` with `Convex.negEntropy` and $p = 1$, $q = 2$, canceling-noise
regret is at most $11.9 L \sqrt{T \log d}$. -/
theorem thm_no_noise_reg_simplex_l2 (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_conv : ∀ t, ConvexOn ℝ Set.univ (f t))
    (hf_lip : ∀ t, IsLpLipschitz 2 L (f t)) (T : ℕ) (hT : 0 < T) {h₀ : ℝ}
    (hh₀_pos : 0 < h₀)
    (hh₀_le : h₀ ≤ 7 * Real.sqrt (Real.log d) / (100 * bSeq 2 d * Real.sqrt T))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : ∀ t, Measurable (ζ t))
    (hζ_law : ∀ t, HasLaw (ζ t) (uniformL1SphereMeasure d) P) (hζ_indep : iIndepFun ζ P)
    {ξ' ξ'' : ℕ → Ω → ℝ} (hξ_eq : ∀ t, ξ' t =ᵐ[P] ξ'' t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Convex.probSimplex (Fin d)) :
    ∫ ω, (∑ t ∈ Finset.range T,
        (f t (daIter (Convex.probSimplex (Fin d)) Convex.negEntropy f
            (constStepRule ((constA1 * Real.sqrt (Real.log d) / L) * Real.sqrt ((T : ℝ)⁻¹)))
            (fun _ ↦ h₀) (fun k ↦ ζ k ω) (fun k ↦ ξ' k ω) (fun k ↦ ξ'' k ω) t) -
          f t x)) ∂P ≤
      11.9 * L * Real.sqrt ((T : ℝ) * Real.log d) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hlog_pos : 0 < Real.log d := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hd)
  have hR0 : 0 < Real.sqrt (Real.log d) := Real.sqrt_pos.mpr hlog_pos
  have hR : ∀ u ∈ Convex.probSimplex (Fin d), ∀ v ∈ Convex.probSimplex (Fin d),
      Convex.negEntropy u - Convex.negEntropy v ≤ Real.sqrt (Real.log d) ^ 2 :=
    fun u hu v hv ↦ by
      rw [Real.sq_sqrt hlog_pos.le]
      exact negEntropy_sub_le_log hd_pos hu hv
  have hh₀_le' : h₀ ≤ (7 * Real.sqrt (Real.log d) / (100 * bSeq 2 d * Real.sqrt T)) *
      (d : ℝ) ^ (1 / 2 + (min (2 : ℝ≥0∞) 2)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal) := by
    rw [show (1 / 2 + (min (2 : ℝ≥0∞) 2)⁻¹.toReal - (1 : ℝ≥0∞)⁻¹.toReal : ℝ) = 0 by norm_num,
      Real.rpow_zero, mul_one]
    exact hh₀_le
  have hthm := thm_no_noise_reg hd ENNReal.HolderConjugate.one_top
    (Convex.isCompact_probSimplex (Fin d)) (Convex.convex_probSimplex (Fin d))
    (Convex.continuous_negEntropy (Fin d)).continuousOn.lowerSemicontinuousOn
    (isOneStronglyConvexOn_negEntropy d) hR hR0 hL hf_conv hf_lip T hT hh₀_pos hh₀_le'
    hζ_meas hζ_law hζ_indep hξ_eq hx
  have h1 : (-1 - 2 * (min (2 : ℝ≥0∞) 2)⁻¹.toReal + 2 * (1 : ℝ≥0∞)⁻¹.toReal : ℝ) = 0 := by
    norm_num
  have h2 : (1 + 2 * (min (2 : ℝ≥0∞) 2)⁻¹.toReal - 2 * (1 : ℝ≥0∞)⁻¹.toReal : ℝ) = 0 := by
    norm_num
  rw [h1, h2, Real.rpow_zero, one_div, mul_one] at hthm
  have hrhs : 11.9 * Real.sqrt (Real.log d) * L * Real.sqrt (T : ℝ) =
      11.9 * L * Real.sqrt ((T : ℝ) * Real.log d) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg T)]
    ring
  linarith

end

end Papers.arxiv_2205_13910
