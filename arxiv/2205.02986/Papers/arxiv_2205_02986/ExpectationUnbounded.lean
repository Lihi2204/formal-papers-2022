module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.ExpectationMoments
public import Papers.arxiv_2205_02986.ReweightedKRR
import Papers.arxiv_2205_02986.LowerBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Expectation Bounds for Truncated Importance-Reweighted KRR under Unbounded Covariate Shift

This module formalizes the unbounded-likelihood-ratio expectation theorem from Appendix E of Ma,
Pathak,
and Wainwright under standard Lean axioms, together with a counterexample refuting the missing
noise-variance factor `σ ^ 2` in the verbatim display:

1. **Repaired expectation theorem (`reweightedKRR_unbounded_exp`,
   `reweightedKRR_unbounded_exp_of_fixedPoint`)**: for `2 ≤ n`, `κ ^ 2 ≤ σ ^ 2`, `‖f_star‖ ≤ 1`,
   sup-norm bounded eigenfunctions, regular Mercer eigenvalues `RKHS.IsRegularEigenvalues μ c_reg`,
   and second-moment bounded likelihood ratios `IsMomentBoundedLR P Q ρ V_sq`, integrating the
   high-probability event from `reweightedKRR_regular` against the pointwise quadratic-noise bound
   `l2ErrorSq_reweightedKRR_le_sq_noise` and fourth-moment noise integrability
   `integrable_pow_four_coord_sampleMeasure` yields Bochner integrability and the expectation bound
   in terms of `sInf_{δ > 0} {δ ^ 2 + σ ^ 2 * V_sq * d(δ) * (log n) ^ 3 / n}`, both at the
   canonical `criticalThreshold` and at any fixed-point solution `δ_n > 0` with `3 * lam = δ_n ^ 2`.
2. **Counterexample to the verbatim display without `σ ^ 2`
   (`not_reweightedKRR_unbounded_exp_without_sigma_sq`)**: on a rank-one regular Mercer RKHS with
   `P = Q` (`V_sq = 1`), `κ = 1`, `‖f_star‖ = 1`, and non-degenerate Gaussian noise `N(0, σ ^ 2)`,
   the omitted `σ ^ 2` factor makes the verbatim inequality false for every `C > 0` and `c > 0`.

## Source correspondence

* `CovariateShift.tex`, Appendix E.2 (`sec:cor-KRR-unbounded-upper`, `thm:KRR-unbounded-exp`,
  `EqnKRRUnboundExpCor`, `ineq:final-exp-unbounded`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Tail-Integral Helper and Repaired Expectation Bounds -/

private lemma half_le_log_of_two_le_unb {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [Real.log_two_gt_d9, Real.log_le_log zero_lt_two h2n]

private lemma setIntegral_sq_coord_le_of_measureReal_le {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w]
    {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ) (hσ_pos : 0 < σ ^ 2)
    {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {S : Set ((Fin n → X) × (Fin n → ℝ))} (hS : MeasurableSet S)
    (hS_prob : (sampleMeasure P κ_w n).real S ≤ 3 / (n : ℝ) ^ 10) :
    ∫ xw in S, (xw.2 i) ^ 2 ∂(sampleMeasure P κ_w n) ≤ 12 * σ ^ 2 / (n : ℝ) ^ 5 := by
  set μs := sampleMeasure P κ_w n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hint2, _⟩ := integrable_sq_coord_sampleMeasure P hw i
  obtain ⟨hint4, h4_le⟩ := integrable_pow_four_coord_sampleMeasure P hw i
  set t : ℝ := 4 * σ ^ 2 * (n : ℝ) ^ 5
  have ht_pos : 0 < t := by positivity
  have hpt (xw : (Fin n → X) × (Fin n → ℝ)) :
      (xw.2 i) ^ 2 ≤ (2 * t)⁻¹ * (xw.2 i) ^ 4 + t / 2 := by
    have hsq : 0 ≤ ((xw.2 i) ^ 2 - t) ^ 2 := sq_nonneg _
    have h4 : ((xw.2 i) ^ 2) ^ 2 = (xw.2 i) ^ 4 := by ring
    have hmul : 2 * t * (xw.2 i) ^ 2 ≤ (xw.2 i) ^ 4 + t ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 2 * t by positivity)
    have hlhs : 2 * t * (xw.2 i) ^ 2 / (2 * t) = (xw.2 i) ^ 2 := by
      field_simp [ht_pos.ne']
    have hrhs : ((xw.2 i) ^ 4 + t ^ 2) / (2 * t) = (2 * t)⁻¹ * (xw.2 i) ^ 4 + t / 2 := by
      field_simp [ht_pos.ne']
    linarith
  have hint_rhs : IntegrableOn (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      (2 * t)⁻¹ * (xw.2 i) ^ 4 + t / 2) S μs :=
    (hint4.const_mul (2 * t)⁻¹).integrableOn.add integrableOn_const
  have hmono : ∫ xw in S, (xw.2 i) ^ 2 ∂μs ≤
      (2 * t)⁻¹ * (∫ xw in S, (xw.2 i) ^ 4 ∂μs) + μs.real S * (t / 2) := by
    have h0 := setIntegral_mono_on hint2.integrableOn hint_rhs hS fun xw _ ↦ hpt xw
    rw [integral_add (hint4.const_mul (2 * t)⁻¹).integrableOn integrableOn_const,
      integral_const_mul, setIntegral_const, smul_eq_mul] at h0
    exact h0
  have h4_set : ∫ xw in S, (xw.2 i) ^ 4 ∂μs ≤ 48 * σ ^ 4 :=
    (setIntegral_le_integral hint4 (Eventually.of_forall fun xw ↦
      Even.pow_nonneg (by decide) (xw.2 i))).trans h4_le
  have h1 : (2 * t)⁻¹ * (∫ xw in S, (xw.2 i) ^ 4 ∂μs) ≤ 6 * σ ^ 2 / (n : ℝ) ^ 5 := by
    calc (2 * t)⁻¹ * (∫ xw in S, (xw.2 i) ^ 4 ∂μs)
        ≤ (2 * t)⁻¹ * (48 * σ ^ 4) := mul_le_mul_of_nonneg_left h4_set (by positivity)
      _ = 6 * σ ^ 2 / (n : ℝ) ^ 5 := by dsimp [t]; field_simp [hσ_pos.ne', hn_pos.ne']; ring
  have h2 : μs.real S * (t / 2) ≤ 6 * σ ^ 2 / (n : ℝ) ^ 5 := by
    calc μs.real S * (t / 2)
        ≤ (3 / (n : ℝ) ^ 10) * (t / 2) := mul_le_mul_of_nonneg_right hS_prob (by positivity)
      _ = 6 * σ ^ 2 / (n : ℝ) ^ 5 := by dsimp [t]; field_simp [hn_pos.ne']; ring
  calc ∫ xw in S, (xw.2 i) ^ 2 ∂μs
      ≤ (2 * t)⁻¹ * (∫ xw in S, (xw.2 i) ^ 4 ∂μs) + μs.real S * (t / 2) := hmono
    _ ≤ 6 * σ ^ 2 / (n : ℝ) ^ 5 + 6 * σ ^ 2 / (n : ℝ) ^ 5 := add_le_add h1 h2
    _ = 12 * σ ^ 2 / (n : ℝ) ^ 5 := by ring

private lemma unbounded_tail_terms_le_delta_sq {n : ℕ} (hn : 2 ≤ n)
    {c_reg κ σ V_sq δ_n lam p_tail sum_tail : ℝ}
    (hc_reg : 0 < c_reg) (hκ_pos : 0 < κ) (hσ : κ ^ 2 ≤ σ ^ 2) (hV_ge1 : 1 ≤ V_sq)
    {d : ℕ} (hd1 : 1 ≤ d)
    (hcrit : 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 * (d : ℝ) / n ≤ δ_n ^ 2)
    (hlam : 0 < lam) (hlam_eq : 3 * lam = δ_n ^ 2)
    (hp_tail : p_tail ≤ 3 / (n : ℝ) ^ 10)
    (hsum_tail : sum_tail ≤ (n : ℝ) * (12 * σ ^ 2 / (n : ℝ) ^ 5)) :
    let τ : ℝ := Real.sqrt ((n : ℝ) * V_sq)
    4 * κ ^ 2 * p_tail + (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * sum_tail ≤ δ_n ^ 2 := by
  intro τ
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hV_ge1
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hκ_sq_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ_pos
  have hσ_sq_pos : 0 < σ ^ 2 := lt_of_lt_of_le hκ_sq_pos hσ
  have hlog_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le_unb hn
  have hlog_cube : (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.log (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_half 3
  have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hbase_le : 24 * (σ ^ 2 * V_sq / (n : ℝ)) ≤ δ_n ^ 2 := by
    have hprod : (1 / 8 : ℝ) ≤ (1 + c_reg) * (Real.log (n : ℝ)) ^ 3 * (d : ℝ) := by
      have h1 : (1 / 8 : ℝ) ≤ (1 + c_reg) * (Real.log (n : ℝ)) ^ 3 := by nlinarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) hd1_r)
    have h2 : 24 ≤ 100000 ^ 2 * ((1 + c_reg) * (Real.log (n : ℝ)) ^ 3 * (d : ℝ)) := by linarith
    calc 24 * (σ ^ 2 * V_sq / (n : ℝ))
        ≤ 100000 ^ 2 * ((1 + c_reg) * (Real.log (n : ℝ)) ^ 3 * (d : ℝ)) *
            (σ ^ 2 * V_sq / (n : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 * (d : ℝ) / (n : ℝ) := by
            ring
      _ ≤ δ_n ^ 2 := hcrit
  have hκV : κ ^ 2 ≤ σ ^ 2 * V_sq := hσ.trans (le_mul_of_one_le_right hσ_sq_pos.le hV_ge1)
  have hκ_div_lam : κ ^ 2 / lam ≤ (n : ℝ) := by
    rw [div_le_iff₀ hlam]
    have hnn : 0 ≤ σ ^ 2 * V_sq / (n : ℝ) := by positivity
    have hdiv : κ ^ 2 / (n : ℝ) ≤ lam :=
      (div_le_div_of_nonneg_right hκV hn_pos.le).trans (by linarith)
    exact (div_le_iff₀ hn_pos).mp hdiv |>.trans_eq (mul_comm lam (n : ℝ))
  have hterm1 : 4 * κ ^ 2 * p_tail ≤ (1 / 2 : ℝ) * δ_n ^ 2 := by
    have hn10 : (n : ℝ) ≤ (n : ℝ) ^ 10 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 9 := one_le_pow₀ (by linarith)
      nlinarith
    have hfrac : 12 * κ ^ 2 / (n : ℝ) ^ 10 ≤ 12 * (σ ^ 2 * V_sq / (n : ℝ)) := by
      calc 12 * κ ^ 2 / (n : ℝ) ^ 10
          ≤ 12 * (σ ^ 2 * V_sq) / (n : ℝ) ^ 10 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 12 * (σ ^ 2 * V_sq) / (n : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hn_pos hn10
        _ = 12 * (σ ^ 2 * V_sq / (n : ℝ)) := by ring
    have h1 : 4 * κ ^ 2 * p_tail ≤ 12 * κ ^ 2 / (n : ℝ) ^ 10 := by
      calc 4 * κ ^ 2 * p_tail
          ≤ 4 * κ ^ 2 * (3 / (n : ℝ) ^ 10) :=
            mul_le_mul_of_nonneg_left hp_tail (by positivity)
        _ = 12 * κ ^ 2 / (n : ℝ) ^ 10 := by ring
    linarith
  have hterm2 : (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * sum_tail ≤ (1 / 2 : ℝ) * δ_n ^ 2 := by
    have hτ_le : τ ≤ (n : ℝ) * V_sq := by
      dsimp [τ]
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : 1 ≤ (n : ℝ) * V_sq := by nlinarith
      nlinarith
    have h1 : (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * sum_tail ≤
        24 * (κ ^ 2 / lam) * σ ^ 2 * τ / (n : ℝ) ^ 5 := by
      calc (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * sum_tail
          ≤ (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * ((n : ℝ) * (12 * σ ^ 2 / (n : ℝ) ^ 5)) :=
            mul_le_mul_of_nonneg_left hsum_tail (by positivity)
        _ = 24 * (κ ^ 2 / lam) * σ ^ 2 * τ / (n : ℝ) ^ 5 := by
            field_simp [hn_pos.ne', hlam.ne']; ring
    have h2 : 24 * (κ ^ 2 / lam) * σ ^ 2 * τ / (n : ℝ) ^ 5 ≤
        24 * (n : ℝ) * σ ^ 2 * ((n : ℝ) * V_sq) / (n : ℝ) ^ 5 := by
      gcongr
    have h3 : 24 * (n : ℝ) * σ ^ 2 * ((n : ℝ) * V_sq) / (n : ℝ) ^ 5 =
        (24 / (n : ℝ) ^ 2) * (σ ^ 2 * V_sq / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    have h4 : (24 / (n : ℝ) ^ 2) * (σ ^ 2 * V_sq / (n : ℝ)) ≤ 6 * (σ ^ 2 * V_sq / (n : ℝ)) := by
      have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hdiv : 24 / (n : ℝ) ^ 2 ≤ 6 := by rw [div_le_iff₀ (by positivity)]; linarith
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    linarith
  linarith

private lemma reweightedKRR_unbounded_exp_of_threshold {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {c_reg : ℝ} (hreg : RKHS.IsRegularEigenvalues μ c_reg)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (hσ : κ ^ 2 ≤ σ ^ 2) {f_star : H} (hf_star : ‖f_star‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {δ_n lam : ℝ} (hδ_pos : 0 < δ_n)
    (hcrit : 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 *
      (RKHS.criticalDim μ δ_n : ℝ) / n ≤ δ_n ^ 2)
    (hlam : 0 < lam) (hlam_eq : 3 * lam = δ_n ^ 2) :
    let τ : ℝ := Real.sqrt ((n : ℝ) * V_sq)
    let err : (Fin n → X) × (Fin n → ℝ) → ℝ := fun xw ↦
      l2ErrorSq Q (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
        (obsResponse f_star xw.1 xw.2) hlam) f_star
    Integrable err (sampleMeasure P κ_w n) ∧
      ∫ xw, err xw ∂(sampleMeasure P κ_w n) ≤ 3 * δ_n ^ 2 := by
  intro τ err
  set μs := sampleMeasure P κ_w n
  have hmeas : Measurable err :=
    measurable_l2ErrorSq_reweightedKRR hM hLR.hasLR.measurable_lr hLR.hasLR.nonneg_lr
      (Real.sqrt_nonneg _) f_star hlam
  have hint : Integrable err μs :=
    integrable_l2ErrorSq_reweightedKRR hM hκ hw hLR.hasLR.measurable_lr hLR.hasLR.nonneg_lr
      (Real.sqrt_nonneg _) f_star hlam
  refine ⟨hint, ?_⟩
  have hσ_sq_pos : 0 < σ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hκ.kappa_pos) hσ
  set E : Set ((Fin n → X) × (Fin n → ℝ)) := {xw | err xw ≤ 2 * δ_n ^ 2}
  have hE_meas : MeasurableSet E := measurableSet_le hmeas measurable_const
  have hE_prob : 1 - 3 / (n : ℝ) ^ 10 ≤ μs.real E := by
    have hhp := reweightedKRR_regular hLR hM hφ hreg hκ hw hf_star hσ (by omega : 1 ≤ n)
      hδ_pos hcrit hlam (by linarith)
    have heq : δ_n ^ 2 + 3 * lam = 2 * δ_n ^ 2 := by linarith
    simpa only [μs, E, err, τ, heq] using hhp
  have hEc_prob : μs.real Eᶜ ≤ 3 / (n : ℝ) ^ 10 := by
    have hadd : μs.real E + μs.real Eᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hE_meas.compl, Set.union_compl_self,
        probReal_univ]
    linarith
  have hsplit : ∫ xw, err xw ∂μs = (∫ xw in E, err xw ∂μs) + ∫ xw in Eᶜ, err xw ∂μs :=
    (integral_add_compl hE_meas hint).symm
  have hint_E : ∫ xw in E, err xw ∂μs ≤ 2 * δ_n ^ 2 := by
    have hle : ∫ xw in E, err xw ∂μs ≤ ∫ _ in E, 2 * δ_n ^ 2 ∂μs :=
      setIntegral_mono_on hint.integrableOn integrableOn_const hE_meas fun xw hxw ↦ hxw
    rw [setIntegral_const, smul_eq_mul] at hle
    have hprob1 : μs.real E ≤ 1 := by
      rw [← probReal_univ (μ := μs)]; exact measureReal_mono (Set.subset_univ E)
    nlinarith [sq_nonneg δ_n]
  have hf_sq : ‖f_star‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f_star]
  have hpt_Ec (xw : (Fin n → X) × (Fin n → ℝ)) :
      err xw ≤ 4 * κ ^ 2 + (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * ∑ i : Fin n, (xw.2 i) ^ 2 := by
    have hle := l2ErrorSq_reweightedKRR_le_sq_noise hM hκ ρ hLR.hasLR.nonneg_lr
      (Real.sqrt_nonneg ((n : ℝ) * V_sq)) f_star xw.1 xw.2 hlam
    have h4 : 4 * κ ^ 2 * ‖f_star‖ ^ 2 ≤ 4 * κ ^ 2 := by nlinarith [sq_nonneg κ]
    linarith
  have hint_sum : IntegrableOn (fun xw : (Fin n → X) × (Fin n → ℝ) ↦
      ∑ i : Fin n, (xw.2 i) ^ 2) Eᶜ μs :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_sq_coord_sampleMeasure P hw i).1).integrableOn
  have hint_Ec_bound : ∫ xw in Eᶜ, err xw ∂μs ≤
      4 * κ ^ 2 * μs.real Eᶜ +
        (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * ∑ i : Fin n, ∫ xw in Eᶜ, (xw.2 i) ^ 2 ∂μs := by
    have hconst : IntegrableOn (fun _ : (Fin n → X) × (Fin n → ℝ) ↦ 4 * κ ^ 2) Eᶜ μs :=
      integrableOn_const
    have hmono : ∫ xw in Eᶜ, err xw ∂μs ≤
        ∫ xw in Eᶜ, (4 * κ ^ 2 +
          (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) * ∑ i : Fin n, (xw.2 i) ^ 2) ∂μs :=
      setIntegral_mono_on hint.integrableOn
        (hconst.add (hint_sum.const_mul _)) hE_meas.compl fun xw _ ↦ hpt_Ec xw
    rw [integral_add hconst (hint_sum.const_mul _), setIntegral_const, smul_eq_mul,
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        (integrable_sq_coord_sampleMeasure P hw i).1.integrableOn] at hmono
    calc ∫ xw in Eᶜ, err xw ∂μs
        ≤ μs.real Eᶜ * (4 * κ ^ 2) +
            (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) *
              ∑ i : Fin n, ∫ xw in Eᶜ, (xw.2 i) ^ 2 ∂μs := hmono
      _ = 4 * κ ^ 2 * μs.real Eᶜ +
            (2 * κ ^ 2 * (n : ℝ)⁻¹ * τ / lam) *
              ∑ i : Fin n, ∫ xw in Eᶜ, (xw.2 i) ^ 2 ∂μs := by ring
  have hsum_le : ∑ i : Fin n, ∫ xw in Eᶜ, (xw.2 i) ^ 2 ∂μs ≤
      (n : ℝ) * (12 * σ ^ 2 / (n : ℝ) ^ 5) := by
    calc ∑ i : Fin n, ∫ xw in Eᶜ, (xw.2 i) ^ 2 ∂μs
        ≤ ∑ _i : Fin n, (12 * σ ^ 2 / (n : ℝ) ^ 5) :=
          Finset.sum_le_sum fun i _ ↦
            setIntegral_sq_coord_le_of_measureReal_le hw hσ_sq_pos hn i hE_meas.compl hEc_prob
      _ = (n : ℝ) * (12 * σ ^ 2 / (n : ℝ) ^ 5) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hint_Ec : ∫ xw in Eᶜ, err xw ∂μs ≤ δ_n ^ 2 :=
    hint_Ec_bound.trans (unbounded_tail_terms_le_delta_sq hn hreg.const_pos hκ.kappa_pos hσ
      hLR.one_le_moment (RKHS.one_le_criticalDim hM.mercer_eigenvalues hδ_pos) hcrit hlam hlam_eq
      hEc_prob hsum_le)
  calc ∫ xw, err xw ∂μs
      = (∫ xw in E, err xw ∂μs) + ∫ xw in Eᶜ, err xw ∂μs := hsplit
    _ ≤ 2 * δ_n ^ 2 + δ_n ^ 2 := add_le_add hint_E hint_Ec
    _ = 3 * δ_n ^ 2 := by ring

/-- Repaired unbounded-likelihood-ratio expectation theorem for truncated importance-reweighted KRR
at the canonical critical threshold `δ_n = criticalThreshold μ A` with
`A = 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (log n) ^ 3 / n`, regularization
`lam = δ_n ^ 2 / 3`, and truncation level `τ = √(n * V_sq)`: for `2 ≤ n`, `κ ^ 2 ≤ σ ^ 2`,
`‖f_star‖ ≤ 1`, sup-norm bounded eigenfunctions, and regular Mercer eigenvalues, the expected
squared $L^2(Q)$ prediction error is bounded by
`3 * 100000 ^ 2 * (1 + c_reg) * sInf_{δ > 0} {δ ^ 2 + σ ^ 2 * V_sq * d(δ) * (log n) ^ 3 / n}`. -/
theorem reweightedKRR_unbounded_exp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {c_reg : ℝ} (hreg : RKHS.IsRegularEigenvalues μ c_reg)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (hσ : κ ^ 2 ≤ σ ^ 2) {f_star : H} (hf_star : ‖f_star‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    let τ : ℝ := Real.sqrt ((n : ℝ) * V_sq)
    let δ_n : ℝ := criticalThreshold μ
      (100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 / n)
    let lam : ℝ := δ_n ^ 2 / 3
    ∃ hlam : 0 < lam,
      Integrable (fun xw ↦ l2ErrorSq Q
          (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
            (obsResponse f_star xw.1 xw.2) hlam) f_star)
          (sampleMeasure P κ_w n) ∧
        ∫ xw, l2ErrorSq Q
            (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
              (obsResponse f_star xw.1 xw.2) hlam) f_star
            ∂(sampleMeasure P κ_w n) ≤
          3 * 100000 ^ 2 * (1 + c_reg) *
            sInf ((fun δ : ℝ ↦
              δ ^ 2 + σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log n) ^ 3 / n) ''
              Set.Ioi 0) := by
  intro τ δ_n lam
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [half_le_log_of_two_le_unb hn]
  have hσ_sq_pos : 0 < σ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hκ.kappa_pos) hσ
  have hc_pos : 0 < 1 + c_reg := by linarith [hreg.const_pos]
  set c₀ : ℝ := 100000 ^ 2 * (1 + c_reg)
  have hc₀_ge1 : 1 ≤ c₀ := by dsimp [c₀]; nlinarith [hreg.const_pos]
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one hc₀_ge1
  set A : ℝ := 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 / n
  have hA_pos : 0 < A := by positivity
  obtain ⟨hδ_pos, hfixed_le, hcomp⟩ :=
    exists_criticalThreshold_bounded hM.mercer_eigenvalues hA_pos
  have hcrit : 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 *
      (RKHS.criticalDim μ δ_n : ℝ) / n ≤ δ_n ^ 2 := by
    have heq : 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 *
        (RKHS.criticalDim μ δ_n : ℝ) / (n : ℝ) = A * (RKHS.criticalDim μ δ_n : ℝ) := by
      dsimp only [A]; ring
    rw [heq]
    exact hfixed_le
  have hlam : 0 < lam := by dsimp [lam]; positivity
  obtain ⟨hint, hexp⟩ := reweightedKRR_unbounded_exp_of_threshold hLR hM hφ hreg hκ hw hσ hf_star
    hn hδ_pos hcrit hlam (by dsimp [lam]; ring)
  refine ⟨hlam, hint, ?_⟩
  have hsInf_ge : δ_n ^ 2 / c₀ ≤ sInf ((fun δ : ℝ ↦
      δ ^ 2 + σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log n) ^ 3 / n) '' Set.Ioi 0) := by
    refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    have h1 := hcomp hc₀_pos hδ
    rw [max_eq_right hc₀_ge1, show A / c₀ * (RKHS.criticalDim μ δ : ℝ) =
      σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log n) ^ 3 / n by
        dsimp only [A, c₀]; field_simp [hc₀_pos.ne']] at h1
    exact (div_le_iff₀ hc₀_pos).mpr (by linarith)
  calc ∫ xw, l2ErrorSq Q
          (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
            (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n)
      ≤ 3 * δ_n ^ 2 := hexp
    _ = 3 * c₀ * (δ_n ^ 2 / c₀) := by field_simp [hc₀_pos.ne']
    _ ≤ 3 * c₀ * sInf ((fun δ : ℝ ↦
          δ ^ 2 + σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log n) ^ 3 / n) ''
          Set.Ioi 0) := mul_le_mul_of_nonneg_left hsInf_ge (by positivity)
    _ = 3 * 100000 ^ 2 * (1 + c_reg) * sInf ((fun δ : ℝ ↦
          δ ^ 2 + σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log n) ^ 3 / n) ''
          Set.Ioi 0) := by dsimp [c₀]; ring

/-- Fixed-point form of the repaired unbounded-likelihood-ratio expectation theorem: for any
`100000 ^ 2 * (1 + c_reg) ≤ c`, any positive solution `δ_n > 0` to
`δ_n ^ 2 = c * σ ^ 2 * V_sq * d(δ_n) * (log n) ^ 3 / n`, and `3 * lam = δ_n ^ 2`, the expected
squared $L^2(Q)$ prediction error of `reweightedKRR` at truncation `τ = √(n * V_sq)` is bounded by
`3 * c * sInf_{δ > 0} {δ ^ 2 + σ ^ 2 * V_sq * d(δ) * (log n) ^ 3 / n}`. -/
theorem reweightedKRR_unbounded_exp_of_fixedPoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {c_reg : ℝ} (hreg : RKHS.IsRegularEigenvalues μ c_reg)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (hσ : κ ^ 2 ≤ σ ^ 2) {f_star : H} (hf_star : ‖f_star‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {c δ_n lam : ℝ} (hc : 100000 ^ 2 * (1 + c_reg) ≤ c) (hδ_pos : 0 < δ_n)
    (hfixed : δ_n ^ 2 =
      c * σ ^ 2 * V_sq * (RKHS.criticalDim μ δ_n : ℝ) * (Real.log n) ^ 3 / n)
    (hlam : 0 < lam) (hlam_eq : 3 * lam = δ_n ^ 2) :
    let τ : ℝ := Real.sqrt ((n : ℝ) * V_sq)
    Integrable (fun xw ↦ l2ErrorSq Q
        (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
          (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (sampleMeasure P κ_w n) ∧
      ∫ xw, l2ErrorSq Q
          (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
            (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n) ≤
        3 * c *
          sInf ((fun δ : ℝ ↦
            δ ^ 2 + σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log n) ^ 3 / n) ''
            Set.Ioi 0) := by
  intro τ
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [half_le_log_of_two_le_unb hn]
  have hc_ge1 : 1 ≤ c := le_trans (by nlinarith [hreg.const_pos]) hc
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge1
  have hcrit : 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 *
      (RKHS.criticalDim μ δ_n : ℝ) / n ≤ δ_n ^ 2 := by
    rw [hfixed, show 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 *
        (RKHS.criticalDim μ δ_n : ℝ) / (n : ℝ) =
        (100000 ^ 2 * (1 + c_reg)) *
          (σ ^ 2 * V_sq * (RKHS.criticalDim μ δ_n : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) by ring,
      show c * σ ^ 2 * V_sq * (RKHS.criticalDim μ δ_n : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) =
        c * (σ ^ 2 * V_sq * (RKHS.criticalDim μ δ_n : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) by
        ring]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  obtain ⟨hint, hexp⟩ := reweightedKRR_unbounded_exp_of_threshold hLR hM hφ hreg hκ hw hσ hf_star
    hn hδ_pos hcrit hlam hlam_eq
  refine ⟨hint, ?_⟩
  have hsInf_ge : δ_n ^ 2 / c ≤ sInf ((fun δ : ℝ ↦
      δ ^ 2 + σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log n) ^ 3 / n) '' Set.Ioi 0) := by
    refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    rcases le_or_gt δ_n δ with hle | hlt
    · have h1 : δ_n ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδ_pos.le hle 2
      have h2 : δ_n ^ 2 / c ≤ δ ^ 2 := (div_le_iff₀ hc_pos).mpr (by nlinarith [sq_nonneg δ])
      linarith [show 0 ≤ σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log (n : ℝ)) ^ 3 /
        (n : ℝ) by positivity]
    · have hcd : RKHS.criticalDim μ δ_n ≤ RKHS.criticalDim μ δ :=
        RKHS.antitoneOn_criticalDim hM.mercer_eigenvalues hδ hδ_pos hlt.le
      have h1 : δ_n ^ 2 / c =
          σ ^ 2 * V_sq * (RKHS.criticalDim μ δ_n : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
        rw [hfixed]; field_simp [hc_pos.ne']
      have h2 : σ ^ 2 * V_sq * (RKHS.criticalDim μ δ_n : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ≤
          σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
        gcongr
      linarith [sq_nonneg δ]
  calc ∫ xw, l2ErrorSq Q
          (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
            (obsResponse f_star xw.1 xw.2) hlam) f_star
          ∂(sampleMeasure P κ_w n)
      ≤ 3 * δ_n ^ 2 := hexp
    _ = 3 * c * (δ_n ^ 2 / c) := by field_simp [hc_pos.ne']
    _ ≤ 3 * c * sInf ((fun δ : ℝ ↦
          δ ^ 2 + σ ^ 2 * V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log n) ^ 3 / n) ''
          Set.Ioi 0) := mul_le_mul_of_nonneg_left hsInf_ge (by positivity)

/-! ### 2. Counterexample to the Verbatim Display without `σ ^ 2` -/

private lemma reweightedKRR_const_one_eq_unweightedKRR {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ]
    {τ : ℝ} (hτ : 1 ≤ τ) {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    reweightedKRR H (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (le_trans zero_le_one hτ) x y hlam =
      unweightedKRR H x y hlam := by
  have hw_eq : (fun i : Fin n ↦ truncatedLR (fun _ ↦ (1 : ℝ)) τ (x i)) = fun _ ↦ (1 : ℝ) := by
    ext i
    rw [truncatedLR_apply_eq_min, min_eq_left hτ]
  rw [reweightedKRR_def, unweightedKRR_eq_krrEstimator]
  symm
  refine RKHS.eq_weightedKrrEstimator_of_normal_eq H _ _ x y hlam ?_
  rw [hw_eq, RKHS.weightedEmpiricalCovOp_ones_eq, RKHS.weightedEmpiricalRHS_ones_eq]
  exact RKHS.krrEstimator_normal_eq H x y hlam

private lemma isMomentBoundedLR_self {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] :
    IsMomentBoundedLR Q Q (fun _ ↦ 1) 1 := by
  have hhas : HasLikelihoodRatio Q Q (fun _ ↦ 1) :=
    ⟨measurable_const, fun _ ↦ zero_le_one, by simp⟩
  have hbd : IsBoundedLR Q Q (fun _ ↦ 1) 1 := ⟨hhas, le_rfl, fun _ ↦ le_rfl⟩
  exact hbd.isMomentBoundedLR

/-- Counterexample refuting the verbatim display without the noise-variance factor `σ ^ 2`: for
every `C > 0` and `c > 0`, on the rank-one regular Mercer RKHS with `μ 0 = 1`, `μ_{≥1} = 0`,
sup-norm bounded eigenfunctions `lowerBoundEigenfun`, `P = Q = lowerBoundTarget` (`V_sq = 1`),
`κ = 1`, `‖f_star‖ = 1`, and non-degenerate Gaussian noise `N(0, σ ^ 2)`, choosing `n ≥ 2` large
enough that `C * sInf_{δ > 0} {δ ^ 2 + V_sq * d(δ) * (log n) ^ 3 / n} ≤ 1 / 8` and `σ ≥ 1` large
enough that `lam = δ_n ^ 2 / 3 ≥ 2` forces expected squared $L^2(Q)$ error at least `4 / 9 > 1 / 8`
while obeying `δ_n ^ 2 = c * σ ^ 2 * V_sq * d(δ_n) * (log n) ^ 3 / n` (with `d(δ_n) = 1`). -/
theorem not_reweightedKRR_unbounded_exp_without_sigma_sq (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ (X : Type) (_ : MeasurableSpace X) (P Q : Measure X)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (ρ : X → ℝ) (V_sq : ℝ) (μ : ℕ → ℝ) (φ : ℕ → X → ℝ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ) (_ : MercerRKHS H Q μ φ) (κ : ℝ) (κ_w : Kernel X ℝ)
      (_ : IsMarkovKernel κ_w) (σ : ℝ) (f_star : H) (n : ℕ) (δ_n lam : ℝ) (hlam : 0 < lam)
      (hLR : IsMomentBoundedLR P Q ρ V_sq),
      let τ : ℝ := Real.sqrt ((n : ℝ) * V_sq)
      1 ≤ V_sq ∧
      2 ≤ n ∧
      IsEigenfunBounded φ ∧
      RKHS.IsRegularEigenvalues μ 1 ∧
      IsKappaBoundedKernel H κ ∧
      IsSubgaussianNoiseKernel κ_w σ ∧
      κ ^ 2 ≤ σ ^ 2 ∧
      ‖f_star‖ = 1 ∧
      0 < δ_n ∧
      δ_n ^ 2 = c * σ ^ 2 * V_sq * (RKHS.criticalDim μ δ_n : ℝ) * (Real.log n) ^ 3 / n ∧
      3 * lam = δ_n ^ 2 ∧
      Integrable (fun xw ↦ l2ErrorSq Q
          (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
            (obsResponse f_star xw.1 xw.2) hlam) f_star)
          (sampleMeasure P κ_w n) ∧
      C * sInf ((fun δ : ℝ ↦
          δ ^ 2 + V_sq * (RKHS.criticalDim μ δ : ℝ) * (Real.log n) ^ 3 / n) '' Set.Ioi 0) <
        ∫ xw, l2ErrorSq Q
            (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
              (obsResponse f_star xw.1 xw.2) hlam) f_star
            ∂(sampleMeasure P κ_w n) := by
  let μ : ℕ → ℝ := fun k ↦ if k < 1 then (1 : ℝ) else 0
  have hreg : RKHS.IsRegularEigenvalues μ 1 := RKHS.isRegularEigenvalues_finRank_one zero_lt_one
  have hμ : RKHS.IsMercerEigenvalueSeq μ := hreg.isMercer
  let S := lowerBoundMercerSystem hμ
  let H := MercerSpace S
  let hM : MercerRKHS H lowerBoundTarget μ lowerBoundEigenfun := mercerRKHS_mercerSpace S
  have hφ : IsEigenfunBounded lowerBoundEigenfun := isEigenfunBounded_lowerBoundEigenfun
  have hκ : IsKappaBoundedKernel H 1 := by
    refine ⟨zero_lt_one, fun x ↦ ?_⟩
    rw [hM.kernel_apply_one_eq_tsum x x,
      tsum_eq_single 0 (fun j hj ↦ by simp [μ, hj])]
    simp only [μ, zero_lt_one, ↓reduceIte, one_mul, one_pow]
    have hbd : |lowerBoundEigenfun 0 x| ≤ 1 :=
      (isEigenfunBounded_iff lowerBoundEigenfun).mp hφ 0 x
    rw [← sq, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hbd 2).trans_eq (one_pow 2)
  let j₀ : {j : ℕ // 0 < μ j} := ⟨0, by simp [μ]⟩
  let f_star : H := hM.basis j₀
  have hf_norm : ‖f_star‖ = 1 := hM.basis.orthonormal.1 j₀
  let m_nat : ℕ := Nat.ceil (2048 * C) + 2
  let n : ℕ := m_nat ^ 4
  have hm_ge2 : 2 ≤ m_nat := by omega
  have hm_pos : (0 : ℝ) < (m_nat : ℝ) := by exact_mod_cast (by omega : 0 < m_nat)
  have hm_real : 2048 * C ≤ (m_nat : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2048 * C) ≤ m_nat))
  have hn_ge2 : 2 ≤ n := by
    have : 16 ≤ m_nat ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ m_nat ^ 4 := Nat.pow_le_pow_left hm_ge2 4
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [half_le_log_of_two_le_unb hn_ge2]
  have hlog_le : Real.log (n : ℝ) ≤ 4 * (m_nat : ℝ) := by
    rw [show (n : ℝ) = (m_nat : ℝ) ^ 4 by exact_mod_cast rfl, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hlog_cube_div : 2 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ≤ 1 / (16 * C) := by
    have hcube : (Real.log (n : ℝ)) ^ 3 ≤ 64 * (m_nat : ℝ) ^ 3 := by
      calc (Real.log (n : ℝ)) ^ 3
          ≤ (4 * (m_nat : ℝ)) ^ 3 := pow_le_pow_left₀ hlog_pos.le hlog_le 3
        _ = 64 * (m_nat : ℝ) ^ 3 := by ring
    have hn_eq : (n : ℝ) = (m_nat : ℝ) ^ 4 := by exact_mod_cast rfl
    calc 2 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)
        ≤ 2 * (64 * (m_nat : ℝ) ^ 3) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ = 2 * (64 * (m_nat : ℝ) ^ 3) / (m_nat : ℝ) ^ 4 := by rw [hn_eq]
      _ = 128 / (m_nat : ℝ) := by field_simp [hm_pos.ne']; ring
      _ ≤ 1 / (16 * C) := by
          rw [div_le_div_iff₀ hm_pos (by positivity)]; linarith
  let σ : ℝ := max 1 (Real.sqrt (6 * (n : ℝ) / (c * (Real.log (n : ℝ)) ^ 3)))
  have hσ_ge1 : 1 ≤ σ := le_max_left _ _
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ_ge1
  have hσ_sq_ge1 : (1 : ℝ) ^ 2 ≤ σ ^ 2 := by nlinarith
  have hσ_sq_ge : 6 * (n : ℝ) / (c * (Real.log (n : ℝ)) ^ 3) ≤ σ ^ 2 := by
    have hle : Real.sqrt (6 * (n : ℝ) / (c * (Real.log (n : ℝ)) ^ 3)) ≤ σ := le_max_right _ _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let δ_n : ℝ := Real.sqrt (c * σ ^ 2 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ))
  have hδ_sq : δ_n ^ 2 = c * σ ^ 2 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hδ_sq_ge6 : 6 ≤ δ_n ^ 2 := by
    rw [hδ_sq, le_div_iff₀ hn_pos]
    have h1 := (div_le_iff₀ (show 0 < c * (Real.log (n : ℝ)) ^ 3 by positivity)).mp hσ_sq_ge
    linarith
  have hδ_pos : 0 < δ_n := Real.sqrt_pos.mpr (by positivity)
  have hcd_δn : RKHS.criticalDim μ δ_n = 1 := by
    classical
    have hμ0 : μ 0 ≤ δ_n ^ 2 := by simp only [μ, zero_lt_one, ↓reduceIte]; linarith
    have hex : ∃ k : ℕ, μ k ≤ δ_n ^ 2 := ⟨0, hμ0⟩
    rw [RKHS.criticalDim_eq_find_add_one hex]
    have hfind : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex hμ0)
    omega
  have hfixed : δ_n ^ 2 =
      c * σ ^ 2 * 1 * (RKHS.criticalDim μ δ_n : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
    rw [hδ_sq, hcd_δn]; push_cast; ring
  let lam : ℝ := δ_n ^ 2 / 3
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlam_ge2 : 2 ≤ lam := by dsimp [lam]; linarith
  have hLR : IsMomentBoundedLR lowerBoundTarget lowerBoundTarget (fun _ ↦ 1) 1 :=
    isMomentBoundedLR_self lowerBoundTarget
  let κ_w : Kernel (ℕ → ℝ) ℝ :=
    Kernel.const (ℕ → ℝ) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
  have hw : IsSubgaussianNoiseKernel κ_w σ := isSubgaussianNoiseKernel_const_gaussianReal hσ_pos.le
  have hint := integrable_l2ErrorSq_reweightedKRR (P := lowerBoundTarget) hM hκ hw
    hLR.hasLR.measurable_lr hLR.hasLR.nonneg_lr (Real.sqrt_nonneg ((n : ℝ) * 1)) f_star (n := n)
    hlam
  refine ⟨ℕ → ℝ, inferInstance, lowerBoundTarget, lowerBoundTarget, inferInstance, inferInstance,
    fun _ ↦ 1, 1, μ, lowerBoundEigenfun, H, inferInstance, inferInstance, inferInstance,
    inferInstance, hM, 1, κ_w, inferInstance, σ, f_star, n, δ_n, lam, hlam, hLR,
    le_rfl, hn_ge2, hφ, hreg, hκ, hw, hσ_sq_ge1, hf_norm, hδ_pos, hfixed,
    by dsimp [lam]; ring, hint, ?_⟩
  have hcd_le2 (δ : ℝ) : RKHS.criticalDim μ δ ≤ 2 := by
    classical
    have hex : ∃ k : ℕ, μ k ≤ δ ^ 2 := ⟨1, by simp [μ, sq_nonneg]⟩
    rw [RKHS.criticalDim_eq_find_add_one hex]
    have hfind : Nat.find hex ≤ 1 := Nat.find_min' hex (by simp [μ, sq_nonneg])
    omega
  have hlhs_le : C * sInf ((fun δ : ℝ ↦
      δ ^ 2 + 1 * (RKHS.criticalDim μ δ : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) '' Set.Ioi 0) ≤
      1 / 8 := by
    have hbdd : BddBelow ((fun δ : ℝ ↦
        δ ^ 2 + 1 * (RKHS.criticalDim μ δ : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) '' Set.Ioi 0) :=
      ⟨0, by rintro _ ⟨δ, _, rfl⟩; positivity⟩
    let δ₀ : ℝ := Real.sqrt (1 / (16 * C))
    have hδ₀_pos : 0 < δ₀ := Real.sqrt_pos.mpr (by positivity)
    have hδ₀_sq : δ₀ ^ 2 = 1 / (16 * C) := Real.sq_sqrt (by positivity)
    have hcd₀ : (RKHS.criticalDim μ δ₀ : ℝ) ≤ 2 := by exact_mod_cast hcd_le2 δ₀
    have hsInf_le : sInf ((fun δ : ℝ ↦
        δ ^ 2 + 1 * (RKHS.criticalDim μ δ : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) '' Set.Ioi 0) ≤
        1 / (8 * C) := by
      calc sInf ((fun δ : ℝ ↦
            δ ^ 2 + 1 * (RKHS.criticalDim μ δ : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) ''
            Set.Ioi 0)
          ≤ δ₀ ^ 2 + 1 * (RKHS.criticalDim μ δ₀ : ℝ) * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) :=
            csInf_le hbdd ⟨δ₀, hδ₀_pos, rfl⟩
        _ ≤ 1 / (16 * C) + 2 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
            rw [hδ₀_sq, one_mul]; gcongr
        _ ≤ 1 / (16 * C) + 1 / (16 * C) := by linarith [hlog_cube_div]
        _ = 1 / (8 * C) := by ring
    exact (mul_le_mul_of_nonneg_left hsInf_le hC.le).trans_eq (by field_simp [hC.ne'])
  have hτ_ge1 : 1 ≤ Real.sqrt ((n : ℝ) * 1) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [show (2 : ℝ) ≤ (n : ℝ) by
      exact_mod_cast hn_ge2]
  have hrew_eq (x : Fin n → (ℕ → ℝ)) (w : Fin n → ℝ) :
      reweightedKRR H (fun _ ↦ 1) hLR.hasLR.nonneg_lr (τ := Real.sqrt ((n : ℝ) * 1))
        (Real.sqrt_nonneg _) x (obsResponse f_star x w) hlam =
      unweightedKRR H x (obsResponse f_star x w) hlam :=
    reweightedKRR_const_one_eq_unweightedKRR hτ_ge1 x (obsResponse f_star x w) hlam
  have hker_eq (z : ℕ → ℝ) : RKHS.kerFun H z 1 = (f_star z) • f_star := by
    apply hM.basis.repr.injective
    ext ⟨j, hj⟩
    have hj0 : j = 0 := by
      by_contra hne; dsimp [μ] at hj; simp [hne] at hj
    subst hj0
    have hsub : (⟨0, hj⟩ : {j : ℕ // 0 < μ j}) = j₀ := rfl
    rw [hsub, hM.basis.repr_apply_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      hM.basis.repr_apply_apply, real_inner_comm (RKHS.kerFun H z 1) (hM.basis j₀),
      RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one,
      real_inner_self_eq_norm_sq, hf_norm, one_pow, mul_one]
  have htarget_f : ⟪hM.targetCovOp f_star, f_star⟫_ℝ = 1 := by
    rw [hM.targetCovOp_basis, show μ j₀.1 = 1 by simp [μ, j₀], one_smul,
      real_inner_self_eq_norm_sq, hf_norm, one_pow]
  let a_emp : (Fin n → (ℕ → ℝ)) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (f_star (x i)) ^ 2
  have ha_nn (x : Fin n → (ℕ → ℝ)) : 0 ≤ a_emp x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have ha_le1 (x : Fin n → (ℕ → ℝ)) : a_emp x ≤ 1 := by
    dsimp [a_emp]
    have hsum : ∑ i : Fin n, (f_star (x i)) ^ 2 ≤ (n : ℝ) := by
      calc ∑ i : Fin n, (f_star (x i)) ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have habs : |f_star (x i)| ≤ 1 := by
              simpa only [hf_norm, one_mul] using hκ.abs_apply_le f_star (x i)
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
        _ = (n : ℝ) := by simp
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (f_star (x i)) ^ 2
        ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have hres_f (x : Fin n → (ℕ → ℝ)) :
      (RKHS.empiricalResolvent H x hlam).symm f_star = (a_emp x + lam)⁻¹ • f_star := by
    have hpos : 0 < a_emp x + lam := by linarith [ha_nn x]
    have happly : (RKHS.empiricalResolvent H x hlam) f_star = (a_emp x + lam) • f_star := by
      rw [RKHS.empiricalResolvent_apply, RKHS.empiricalCovOp_apply]
      have hsum : ∑ i : Fin n, RKHS.kerFun H (x i) (f_star (x i)) =
          (∑ i : Fin n, (f_star (x i)) ^ 2) • f_star := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [show f_star (x i) = (f_star (x i)) • (1 : ℝ) by simp]
        rw [(RKHS.kerFun H (x i)).map_smul _ 1, hker_eq (x i), smul_smul, sq]
      rw [hsum, smul_smul, ← add_smul]
    have h1 := congrArg (RKHS.empiricalResolvent H x hlam).symm happly
    rw [(RKHS.empiricalResolvent H x hlam).symm_apply_apply, map_smul] at h1
    have h2 := congrArg (fun v : H ↦ (a_emp x + lam)⁻¹ • v) h1.symm
    rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h2
  set Pn := Measure.pi fun _ : Fin n ↦ lowerBoundTarget
  let g : (Fin n → (ℕ → ℝ)) → ℝ := fun x ↦
    ∫ w : Fin n → ℝ, l2ErrorSq lowerBoundTarget
      (reweightedKRR H (fun _ ↦ 1) hLR.hasLR.nonneg_lr (τ := Real.sqrt ((n : ℝ) * 1))
        (Real.sqrt_nonneg _) x (obsResponse f_star x w) hlam) f_star
      ∂(Measure.pi fun i : Fin n ↦ κ_w (x i))
  have hg_int : Integrable g Pn := by
    have hcomp := Measure.integrable_compProd_iff (μ := Pn) (κ := noiseSampleKernel κ_w n)
      (f := fun xw : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) ↦
        l2ErrorSq lowerBoundTarget
          (reweightedKRR H (fun _ ↦ 1) hLR.hasLR.nonneg_lr (τ := Real.sqrt ((n : ℝ) * 1))
            (Real.sqrt_nonneg _) xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
      ((measurable_l2ErrorSq_reweightedKRR hM hLR.hasLR.measurable_lr hLR.hasLR.nonneg_lr
        (Real.sqrt_nonneg _) f_star hlam).aestronglyMeasurable)
    have hint_cp : Integrable (fun xw : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) ↦
        l2ErrorSq lowerBoundTarget
          (reweightedKRR H (fun _ ↦ 1) hLR.hasLR.nonneg_lr (τ := Real.sqrt ((n : ℝ) * 1))
            (Real.sqrt_nonneg _) xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star)
        (Pn ⊗ₘ noiseSampleKernel κ_w n) := by rwa [← sampleMeasure_def]
    refine (hcomp.mp hint_cp).2.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp [g]
    rw [noiseSampleKernel_apply]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    exact abs_of_nonneg (l2ErrorSq_nonneg _ _ _)
  have hg_ge (x : Fin n → (ℕ → ℝ)) : (4 / 9 : ℝ) ≤ g x := by
    obtain ⟨b_vec, u, hb_eq, _, hl2_eq⟩ := unweightedKRR_bias_variance_decomp hM f_star x hlam
    dsimp [g]
    simp_rw [hrew_eq x, hl2_eq]
    rw [integral_pi_norm_add_sum_smul_sq_eq hw x b_vec u, hb_eq]
    have hvar_nn : 0 ≤ ∑ i : Fin n, (∫ t : ℝ, t ^ 2 ∂(κ_w (x i))) * ‖u i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    have hbias_eq : lam ^ 2 *
        ⟪hM.targetCovOp ((RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap f_star),
          (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap f_star⟫_ℝ =
        (lam / (a_emp x + lam)) ^ 2 := by
      change lam ^ 2 * ⟪hM.targetCovOp ((RKHS.empiricalResolvent H x hlam).symm f_star),
        (RKHS.empiricalResolvent H x hlam).symm f_star⟫_ℝ = _
      rw [hres_f x, map_smul, real_inner_smul_left, real_inner_smul_right, htarget_f]; ring
    have hdiv : (2 / 3 : ℝ) ≤ lam / (a_emp x + lam) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [ha_nn x])]
      linarith [ha_le1 x]
    have hbias_ge : (4 / 9 : ℝ) ≤ (lam / (a_emp x + lam)) ^ 2 :=
      (by norm_num : (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ 2).trans_le
        (pow_le_pow_left₀ (by norm_num) hdiv 2)
    rw [hbias_eq]
    linarith
  have houter : (4 / 9 : ℝ) ≤ ∫ xw, l2ErrorSq lowerBoundTarget
      (reweightedKRR H (fun _ ↦ 1) hLR.hasLR.nonneg_lr (τ := Real.sqrt ((n : ℝ) * 1))
        (Real.sqrt_nonneg _) xw.1 (obsResponse f_star xw.1 xw.2) hlam) f_star
      ∂(sampleMeasure lowerBoundTarget κ_w n) := by
    rw [integral_sampleMeasure lowerBoundTarget κ_w n hint]
    calc (4 / 9 : ℝ) = ∫ _ : Fin n → (ℕ → ℝ), (4 / 9 : ℝ) ∂Pn := by simp
      _ ≤ ∫ x, g x ∂Pn := integral_mono (integrable_const _) hg_int hg_ge
  linarith

end

end Papers.arxiv_2205_02986
