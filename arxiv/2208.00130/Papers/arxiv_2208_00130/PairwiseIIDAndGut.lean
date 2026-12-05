module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, "On weak laws of large
   numbers for maximal partial sums of pairwise independent random variables", arXiv:2208.00130,
   https://arxiv.org/abs/2208.00130, DOI: https://doi.org/10.5802/crmath.387. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00130.Defs
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Boukhari's Maximal Criterion, Pairwise i.i.d. Necessity, and Gut's WLLN

This module formalizes:
1. **Equation (1.8) (`boukhari_max_wlln_iff`, Theorem 3.2 of Boukhari 2021)**:
   For pairwise independent real random variables `{X_n, n ≥ 1}` and positive normalizing
   constants `{b_n, n ≥ 1}`, `(max_{1 ≤ i ≤ n} |X_i|) / b_n → 0` in probability if and only if
   `∑_{i=1}^n P(|X_i| > b_n ε) → 0` for all `ε > 0`.
2. **Necessity direction of Corollary 3 (`thm_main3_necessity`)**:
   For pairwise independent identically distributed random variables `{X, X_n, n ≥ 1}` and
   positive normalizing constants `b_n → ∞`, convergence in probability of the centered
   maximal partial sums `(max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])|) / b_n → 0`
   implies `n P(|X| > b_n) → 0`.
3. **Theorem 1 (`thm_gut`, Gut 2004)**:
   For `0 < p ≤ 1`, a regular slowly varying function `L` with `b_n = n^{1/p} L(n)`, and
   mutually independent identically distributed random variables `{X, X_n, n ≥ 1}`,
   `(∑_{i=1}^n X_i - n E[X 1(|X| ≤ b_n)]) / b_n → 0` in probability if and only if
   `n P(|X| > b_n) → 0` (with the sufficiency direction proved under pairwise independence
   for all `0 < p < 2` in `thm_gut_sufficiency`).
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open scoped ENNReal NNReal

/-! ## Section 1: Boukhari's criterion for the maximum of pairwise independent variables -/

private lemma measureReal_sum_le_div_one_sub_biUnion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ℕ) {A : ℕ → Set Ω}
    (hA_meas : ∀ i, MeasurableSet (A i))
    (hY_ind : Pairwise fun i j ↦
      IndepFun ((A i).indicator (fun _ ↦ (1 : ℝ))) ((A j).indicator (fun _ ↦ (1 : ℝ))) P)
    (hE_lt : P.real (⋃ i ∈ s, A i) < 1) :
    ∑ i ∈ s, P.real (A i) ≤ P.real (⋃ i ∈ s, A i) / (1 - P.real (⋃ i ∈ s, A i)) := by
  let E : Set Ω := ⋃ i ∈ s, A i
  have hE_meas : MeasurableSet E := Finset.measurableSet_biUnion s fun i _ ↦ hA_meas i
  let Y : ℕ → Ω → ℝ := fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ))
  have hY_meas (i : ℕ) : Measurable (Y i) := measurable_const.indicator (hA_meas i)
  have hY_Lp (i : ℕ) : MemLp (Y i) 2 P := by
    refine MemLp.of_bound (hY_meas i).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ A i <;> simp [Y, hω]
  have hY_int (i : ℕ) : Integrable (Y i) P := (hY_Lp i).integrable one_le_two
  have hY_mean (i : ℕ) : ∫ ω, Y i ω ∂P = P.real (A i) :=
    integral_indicator_one (hA_meas i)
  have hY_sq (i : ℕ) (ω : Ω) : (Y i ω) ^ 2 = Y i ω := by
    by_cases hω : ω ∈ A i <;> simp [Y, hω]
  have hY_var (i : ℕ) : variance (Y i) P ≤ P.real (A i) := by
    have hvar_eq := variance_eq_sub (hY_Lp i)
    change variance (Y i) P = (∫ ω, (Y i ω) ^ 2 ∂P) - (∫ ω, Y i ω ∂P) ^ 2 at hvar_eq
    have hsq_int : ∫ ω, (Y i ω) ^ 2 ∂P = P.real (A i) := by
      simp_rw [hY_sq i]
      exact hY_mean i
    rw [hvar_eq, hsq_int]
    exact sub_le_self _ (sq_nonneg _)
  let N : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Y i ω
  have hN_eq : N = ∑ i ∈ s, Y i := by ext ω; simp [N]
  have hN_Lp : MemLp N 2 P := by
    rw [hN_eq]
    exact memLp_finsetSum' s fun i _ ↦ hY_Lp i
  have hN_int : Integrable N P := hN_Lp.integrable one_le_two
  have hN_sq_int : Integrable (fun ω ↦ (N ω) ^ 2) P := hN_Lp.integrable_sq
  let μ : ℝ := ∑ i ∈ s, P.real (A i)
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ measureReal_nonneg
  have hN_mean : ∫ ω, N ω ∂P = μ := by
    dsimp [N, μ]
    rw [integral_finsetSum s fun i _ ↦ hY_int i]
    exact Finset.sum_congr rfl fun i _ ↦ hY_mean i
  have hN_var : variance N P ≤ μ := by
    have hsum : variance N P = ∑ i ∈ s, variance (Y i) P := by
      rw [hN_eq]
      exact IndepFun.variance_sum (fun i _ ↦ hY_Lp i) fun i _ j _ hij ↦ hY_ind hij
    rw [hsum]
    exact Finset.sum_le_sum fun i _ ↦ hY_var i
  have hN_sq_bound : ∫ ω, (N ω) ^ 2 ∂P ≤ μ + μ ^ 2 := by
    have hvar_eq := variance_eq_sub hN_Lp
    change variance N P = (∫ ω, (N ω) ^ 2 ∂P) - (∫ ω, N ω ∂P) ^ 2 at hvar_eq
    rw [hN_mean] at hvar_eq
    linarith
  have hN_zero_compl {ω : Ω} (hω : ω ∉ E) : N ω = 0 := by
    dsimp [N]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot : ω ∉ A i := fun hAi ↦ hω (mem_biUnion hi hAi)
    simp [Y, hnot]
  let indE : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hindE_int : Integrable indE P := (integrable_const (1 : ℝ)).indicator hE_meas
  have hindE_mean : ∫ ω, indE ω ∂P = P.real E := integral_indicator_one hE_meas
  have hquad_nonneg (ω : Ω) :
      0 ≤ (P.real E) ^ 2 * (N ω) ^ 2 - 2 * P.real E * μ * N ω + μ ^ 2 * indE ω := by
    by_cases hω : ω ∈ E
    · have hind1 : indE ω = 1 := Set.indicator_of_mem hω _
      rw [hind1]
      have hsq : (P.real E) ^ 2 * (N ω) ^ 2 - 2 * P.real E * μ * N ω + μ ^ 2 * 1 =
          (P.real E * N ω - μ) ^ 2 := by ring
      rw [hsq]
      exact sq_nonneg _
    · have hind0 : indE ω = 0 := Set.indicator_of_notMem hω _
      rw [hind0, hN_zero_compl hω]
      ring_nf
      exact le_rfl
  have hquad_int :
      0 ≤ ∫ ω, ((P.real E) ^ 2 * (N ω) ^ 2 - 2 * P.real E * μ * N ω + μ ^ 2 * indE ω) ∂P :=
    integral_nonneg hquad_nonneg
  have hquad_eval :
      (∫ ω, ((P.real E) ^ 2 * (N ω) ^ 2 - 2 * P.real E * μ * N ω + μ ^ 2 * indE ω) ∂P) =
        P.real E * (P.real E * (∫ ω, (N ω) ^ 2 ∂P) - μ ^ 2) := by
    have hadd :
        (∫ ω, ((P.real E) ^ 2 * (N ω) ^ 2 - 2 * P.real E * μ * N ω + μ ^ 2 * indE ω) ∂P) =
          (∫ ω, ((P.real E) ^ 2 * (N ω) ^ 2 - 2 * P.real E * μ * N ω) ∂P) +
            ∫ ω, μ ^ 2 * indE ω ∂P :=
      integral_add ((hN_sq_int.const_mul _).sub (hN_int.const_mul _)) (hindE_int.const_mul _)
    have hsub :
        (∫ ω, ((P.real E) ^ 2 * (N ω) ^ 2 - 2 * P.real E * μ * N ω) ∂P) =
          (∫ ω, (P.real E) ^ 2 * (N ω) ^ 2 ∂P) - ∫ ω, 2 * P.real E * μ * N ω ∂P :=
      integral_sub (hN_sq_int.const_mul _) (hN_int.const_mul _)
    rw [hadd, hsub, integral_const_mul, integral_const_mul, integral_const_mul,
      hN_mean, hindE_mean]
    ring
  rw [hquad_eval] at hquad_int
  have h1mE_pos : 0 < 1 - P.real E := sub_pos.mpr hE_lt
  change μ ≤ P.real E / (1 - P.real E)
  rw [le_div_iff₀ h1mE_pos]
  by_cases hE0 : P.real E = 0
  · have hμ0 : μ = 0 := by
      refine le_antisymm ?_ hμ_nonneg
      dsimp [μ]
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq Finset.sum_const_zero
      exact (measureReal_mono (subset_biUnion_of_mem hi) (measure_ne_top P E)).trans_eq hE0
    rw [hμ0, hE0, zero_mul]
  · have hE_pos : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hE0)
    have hμ_sq_le : μ ^ 2 ≤ P.real E * (∫ ω, (N ω) ^ 2 ∂P) := by
      nlinarith
    have hμ_sq_le2 : μ ^ 2 ≤ P.real E * (μ + μ ^ 2) :=
      hμ_sq_le.trans (mul_le_mul_of_nonneg_left hN_sq_bound hE_pos.le)
    have hμ_mul : μ * (μ * (1 - P.real E)) ≤ μ * P.real E := by
      linarith
    rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμ_pos
    · rw [← hμ0, zero_mul]
      exact hE_pos.le
    · exact le_of_mul_le_mul_left hμ_mul hμ_pos

/-- **Boukhari's criterion for the maximum of pairwise independent random variables
(Equation (1.8), Theorem 3.2 of Boukhari 2021)**:
For any pairwise independent sequence `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)` and
any sequence `b : ℕ → ℝ` with `0 < b n` for `n ≥ 1`,
`(max_{1 ≤ i ≤ n} |X_i|) / b_n → 0` in probability if and only if
`∑_{i=1}^n P(|X_i| > b_n ε) → 0` for all `ε > 0`. -/
theorem boukhari_max_wlln_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hb_pos : ∀ n ≥ 1, 0 < b n) :
    TendstoInMeasure P
        (fun n ω ↦ finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ X i ω) / b n)
        atTop (fun _ ↦ (0 : ℝ)) ↔
      ∀ ε > 0, Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, P.real {ω | b n * ε < |X i ω|})
        atTop (𝓝 0) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  have hset_eq {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
      {ω : Ω | ε < |finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ X i ω) / b n|} =
        ⋃ i ∈ Finset.Icc 1 n, {ω : Ω | b n * ε < |X i ω|} := by
    have hbn : 0 < b n := hb_pos n hn
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [abs_of_nonneg (div_nonneg (finsetMaxAbs_nonneg _ _) hbn.le),
      lt_div_iff₀ hbn, mul_comm ε (b n),
      lt_finsetMaxAbs_iff (mul_nonneg hbn.le hε.le)]
  refine ⟨fun hmax ε hε ↦ ?_, fun hsum ε hε ↦ ?_⟩
  · have hE_tendsto : Tendsto
        (fun n : ℕ ↦ P.real (⋃ i ∈ Finset.Icc 1 n, {ω : Ω | b n * ε < |X i ω|}))
        atTop (𝓝 0) := by
      refine (hmax ε hε).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hset_eq hn hε]
    have hdiv_tendsto : Tendsto
        (fun n : ℕ ↦ P.real (⋃ i ∈ Finset.Icc 1 n, {ω : Ω | b n * ε < |X i ω|}) /
          (1 - P.real (⋃ i ∈ Finset.Icc 1 n, {ω : Ω | b n * ε < |X i ω|})))
        atTop (𝓝 0) := by
      have h1 : Tendsto
          (fun n : ℕ ↦ 1 - P.real (⋃ i ∈ Finset.Icc 1 n, {ω : Ω | b n * ε < |X i ω|}))
          atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hE_tendsto
      have h2 : Tendsto
          (fun n : ℕ ↦ P.real (⋃ i ∈ Finset.Icc 1 n, {ω : Ω | b n * ε < |X i ω|}) /
            (1 - P.real (⋃ i ∈ Finset.Icc 1 n, {ω : Ω | b n * ε < |X i ω|})))
          atTop (𝓝 (0 / (1 - 0))) := hE_tendsto.div h1 (by norm_num)
      simpa only [zero_div] using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_tendsto
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) ?_
    filter_upwards [hE_tendsto.eventually (Iio_mem_nhds zero_lt_one)] with n hn_lt
    have hS_meas : MeasurableSet {x : ℝ | b n * ε < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have hφ_meas : Measurable ({x : ℝ | b n * ε < |x|}.indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator hS_meas
    refine measureReal_sum_le_div_one_sub_biUnion (Finset.Icc 1 n)
      (fun i ↦ hS_meas.preimage (hX_meas i))
      (fun i j hij ↦ ?_) hn_lt
    exact (hind hij).comp hφ_meas hφ_meas
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum ε hε)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hset_eq hn hε]
    exact measureReal_biUnion_finset_le _ _

/-! ## Section 2: Equation (1.10) and Necessity Direction of Corollary 3 -/

/-- For any sequence `x : ℕ → ℝ` and `n : ℕ`,
`max_{1 ≤ j ≤ n} |x_j| ≤ 2 * max_{1 ≤ j ≤ n} |∑_{i=1}^j x_i|`
(Section 1, Proof of Corollary 3, lines 226–227). -/
theorem finsetMaxAbs_le_two_mul_finsetMaxAbs_partialSum (x : ℕ → ℝ) (n : ℕ) :
    finsetMaxAbs (Finset.Icc 1 n) x ≤
      2 * finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ ∑ i ∈ Finset.Icc 1 j, x i) := by
  let M : ℝ := finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ ∑ i ∈ Finset.Icc 1 j, x i)
  have hM_nonneg : 0 ≤ M := finsetMaxAbs_nonneg _ _
  rw [finsetMaxAbs_le_iff (by positivity)]
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · have h1 : x 1 = ∑ i ∈ Finset.Icc 1 1, x i := by simp
    have hle : |∑ i ∈ Finset.Icc 1 1, x i| ≤ M :=
      abs_le_finsetMaxAbs (f := fun k ↦ ∑ i ∈ Finset.Icc 1 k, x i) hj
    rw [h1]
    linarith
  · have hj_mem : j - 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hIcc : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : j ∉ Finset.Icc 1 (j - 1) := by simp only [Finset.mem_Icc]; omega
    have hdiff : x j = (∑ i ∈ Finset.Icc 1 j, x i) - ∑ i ∈ Finset.Icc 1 (j - 1), x i := by
      rw [hIcc, Finset.sum_insert hnotmem, add_sub_cancel_right]
    have hle1 : |∑ i ∈ Finset.Icc 1 j, x i| ≤ M :=
      abs_le_finsetMaxAbs (f := fun k ↦ ∑ i ∈ Finset.Icc 1 k, x i) hj
    have hle2 : |∑ i ∈ Finset.Icc 1 (j - 1), x i| ≤ M :=
      abs_le_finsetMaxAbs (f := fun k ↦ ∑ i ∈ Finset.Icc 1 k, x i) hj_mem
    rw [hdiff]
    exact (abs_sub _ _).trans (by linarith)

/-- **Equation (1.10) (`\label{eq.main06}`, Section 1, Proof of Corollary 3, lines 221–231)**:
For identically distributed random variables `{X_n, n ≥ 1}` with common law `Y` and positive
normalizing constants `b_n → ∞`, convergence in probability of the centered maximal partial sums
`max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])| / b_n → 0` implies
`max_{1 ≤ j ≤ n} |X_j| / b_n → 0` in probability. -/
theorem tendstoInMeasure_max_abs_div_of_maximalCenteredTruncPartialSum
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY)
    (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_top : Tendsto b atTop atTop)
    (hmax : TendstoInMeasure P
      (fun n ω ↦ maximalCenteredTruncPartialSum X P b n ω / b n)
      atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P
      (fun n ω ↦ finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ X j ω) / b n)
      atTop (fun _ ↦ (0 : ℝ)) := by
  let c : ℕ → ℝ := fun n ↦ ∫ ω', truncInd X b 1 n ω' ∂P
  have hc_eq {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
      ∫ ω', truncInd X b i n ω' ∂P = c n := by
    have hid : IdentDistrib (truncInd X b i n) (truncInd X b 1 n) P P := by
      rw [truncInd_eq_truncClosedBall, truncInd_eq_truncClosedBall]
      exact ((hident i hi).trans (hident 1 le_rfl).symm).comp (measurable_truncClosedBall (b n))
    exact hid.integral_eq
  have hX1_prob : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |X 1 ω / b n|}) atTop (𝓝 0) := by
    intro ε hε
    let A : ℕ → Set Ω := fun k ↦ {ω | (k : ℝ) < |X 1 ω|}
    have hA_meas (k : ℕ) : NullMeasurableSet (A k) P :=
      (hident 1 le_rfl).aemeasurable_fst.nullMeasurable
        (isOpen_lt continuous_const continuous_abs).measurableSet
    have hA_anti : Antitone A := fun k₁ k₂ hk ω hω ↦ by
      simp only [A, mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt (Nat.cast_le.mpr hk) hω
    have hA_empty : (⋂ k : ℕ, A k) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, A, mem_ofPred_eq, not_lt]
      exact exists_nat_ge |X 1 ω|
    have ht := tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩
    rw [hA_empty, measure_empty] at ht
    have ht_real : Tendsto (fun k : ℕ ↦ P.real (A k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    rw [Metric.tendsto_atTop] at ht_real ⊢
    intro δ hδ
    obtain ⟨K, hK⟩ := ht_real δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hb_top.eventually_ge_atTop ((K : ℝ) / ε))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hbn_pos : 0 < b n := hb_pos n hn1
    have hbn_ge : (K : ℝ) ≤ b n * ε :=
      (div_le_iff₀ hε).mp (hN n ((le_max_left N 1).trans hn))
    have hsub : {ω | ε < |X 1 ω / b n|} ⊆ A K := by
      intro ω hω
      simp only [mem_ofPred_eq, abs_div, abs_of_pos hbn_pos] at hω
      rw [lt_div_iff₀ hbn_pos, mul_comm ε (b n)] at hω
      change (K : ℝ) < |X 1 ω|
      linarith
    have hle : P.real {ω | ε < |X 1 ω / b n|} ≤ P.real (A K) :=
      measureReal_mono hsub (measure_ne_top P _)
    have hKA : dist (P.real (A K)) 0 < δ := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hKA ⊢
    exact lt_of_le_of_lt hle hKA
  have hmax_prob := (tendstoInMeasure_zero_iff_measureReal_lt _).mp hmax
  have hc_tendsto : Tendsto (fun n : ℕ ↦ |c n / b n|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    have hsum_lim : Tendsto
        (fun n : ℕ ↦ P.real {ω | ε / 3 < |X 1 ω / b n|} +
          P.real {ω | ε / 3 < |maximalCenteredTruncPartialSum X P b n ω / b n|})
        atTop (𝓝 0) := by
      simpa using (hX1_prob (ε / 3) hε3).add (hmax_prob (ε / 3) hε3)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hsum_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hbn_pos : 0 < b n := hb_pos n hn1
    rw [Real.dist_eq, sub_zero, abs_abs]
    by_contra! hge
    have huniv : (univ : Set Ω) ⊆
        {ω | ε / 3 < |X 1 ω / b n|} ∪
          {ω | ε / 3 < |maximalCenteredTruncPartialSum X P b n ω / b n|} := by
      intro ω _
      simp only [mem_union, mem_ofPred_eq]
      have hmax_nn : 0 ≤ maximalCenteredTruncPartialSum X P b n ω := by
        rw [maximalCenteredTruncPartialSum_apply]
        exact finsetMaxAbs_nonneg _ _
      have h1_le : |X 1 ω - c n| ≤ maximalCenteredTruncPartialSum X P b n ω := by
        have hmem1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
        have h1_eq : centeredTruncPartialSum X P b n 1 ω = X 1 ω - c n := by
          rw [centeredTruncPartialSum_apply]
          simp [c]
        rw [← h1_eq, maximalCenteredTruncPartialSum_apply]
        exact abs_le_finsetMaxAbs (f := fun j ↦ centeredTruncPartialSum X P b n j ω) hmem1
      have htri : |c n / b n| ≤
          |X 1 ω / b n| + |maximalCenteredTruncPartialSum X P b n ω / b n| := by
        calc |c n / b n|
            = |(X 1 ω - (X 1 ω - c n)) / b n| := by ring_nf
          _ = |X 1 ω / b n - (X 1 ω - c n) / b n| := by rw [sub_div]
          _ ≤ |X 1 ω / b n| + |(X 1 ω - c n) / b n| := abs_sub _ _
          _ ≤ |X 1 ω / b n| + |maximalCenteredTruncPartialSum X P b n ω / b n| := by
              rw [abs_div (X 1 ω - c n) (b n),
                abs_div (maximalCenteredTruncPartialSum X P b n ω) (b n),
                abs_of_pos hbn_pos, abs_of_nonneg hmax_nn]
              exact add_le_add_right (div_le_div_of_nonneg_right h1_le hbn_pos.le) _
      by_contra! hboth
      linarith
    have h1 : (1 : ℝ) ≤ P.real {ω | ε / 3 < |X 1 ω / b n|} +
        P.real {ω | ε / 3 < |maximalCenteredTruncPartialSum X P b n ω / b n|} := by
      calc (1 : ℝ) = P.real univ := probReal_univ.symm
        _ ≤ P.real ({ω | ε / 3 < |X 1 ω / b n|} ∪
              {ω | ε / 3 < |maximalCenteredTruncPartialSum X P b n ω / b n|}) :=
            measureReal_mono huniv (measure_ne_top P _)
        _ ≤ P.real {ω | ε / 3 < |X 1 ω / b n|} +
              P.real {ω | ε / 3 < |maximalCenteredTruncPartialSum X P b n ω / b n|} :=
            measureReal_union_le _ _
    have hlt1 := hN n ((le_max_left N 1).trans hn)
    linarith
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmax_prob (ε / 4) hε4)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,
    hc_tendsto.eventually (Iio_mem_nhds (half_pos hε))] with n hn1 hcn
  have hbn_pos : 0 < b n := hb_pos n hn1
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  simp only [mem_ofPred_eq] at hω hcn ⊢
  have hmax_nn : 0 ≤ maximalCenteredTruncPartialSum X P b n ω := by
    rw [maximalCenteredTruncPartialSum_apply]
    exact finsetMaxAbs_nonneg _ _
  have hbound : finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ X j ω) ≤
      2 * maximalCenteredTruncPartialSum X P b n ω + |c n| := by
    rw [finsetMaxAbs_le_iff (by positivity)]
    intro j hj
    have hj_sub : |X j ω - c n| ≤ 2 * maximalCenteredTruncPartialSum X P b n ω := by
      have h1 := (abs_le_finsetMaxAbs (f := fun k ↦ X k ω - c n) hj).trans
        (finsetMaxAbs_le_two_mul_finsetMaxAbs_partialSum (fun k ↦ X k ω - c n) n)
      have heq : finsetMaxAbs (Finset.Icc 1 n)
            (fun k ↦ ∑ i ∈ Finset.Icc 1 k, (X i ω - c n)) =
          maximalCenteredTruncPartialSum X P b n ω := by
        rw [maximalCenteredTruncPartialSum_apply]
        congr 1
        ext k
        rw [centeredTruncPartialSum_apply]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hc_eq (Finset.mem_Icc.mp hi).1 n]
      rwa [heq] at h1
    calc |X j ω| = |(X j ω - c n) + c n| := by ring_nf
      _ ≤ |X j ω - c n| + |c n| := abs_add_le _ _
      _ ≤ 2 * maximalCenteredTruncPartialSum X P b n ω + |c n| := add_le_add_left hj_sub _
  have hdiv_le : |finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ X j ω) / b n| ≤
      2 * |maximalCenteredTruncPartialSum X P b n ω / b n| + |c n / b n| := by
    rw [abs_div, abs_div, abs_div, abs_of_nonneg (finsetMaxAbs_nonneg _ _),
      abs_of_nonneg hmax_nn, abs_of_pos hbn_pos]
    calc finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ X j ω) / b n
        ≤ (2 * maximalCenteredTruncPartialSum X P b n ω + |c n|) / b n :=
          div_le_div_of_nonneg_right hbound hbn_pos.le
      _ = 2 * (maximalCenteredTruncPartialSum X P b n ω / b n) + |c n| / b n := by ring
  linarith

/-- **Necessity direction of Corollary 3 (`thm_main3_necessity`,
Section 1, lines 215–233)**:
For pairwise independent identically distributed random variables `{X_n, n ≥ 1}` with common law
`Y` and positive normalizing constants `b_n → ∞`, if
`max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])| / b_n → 0` in probability,
then `n * PY(|Y| > b_n) → 0` as `n → ∞`. -/
theorem thm_main3_necessity {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hident : ∀ i ≥ 1, IdentDistrib (X i) Y P PY)
    (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_top : Tendsto b atTop atTop)
    (hmax : TendstoInMeasure P
      (fun n ω ↦ maximalCenteredTruncPartialSum X P b n ω / b n)
      atTop (fun _ ↦ (0 : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | b n < |Y ω'|}) atTop (𝓝 0) := by
  have h06 := tendstoInMeasure_max_abs_div_of_maximalCenteredTruncPartialSum
    hident hb_pos hb_top hmax
  have hboukhari := (boukhari_max_wlln_iff hind hX_meas hb_pos).mp h06 1 zero_lt_one
  refine hboukhari.congr fun n ↦ ?_
  have hmeas : MeasurableSet {x : ℝ | b n < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  calc ∑ i ∈ Finset.Icc 1 n, P.real {ω | b n * 1 < |X i ω|}
      = ∑ _i ∈ Finset.Icc 1 n, PY.real {ω' | b n < |Y ω'|} := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [mul_one, measureReal_def]
        exact congrArg ENNReal.toReal ((hident i (Finset.mem_Icc.mp hi).1).measure_mem_eq hmeas)
    _ = (n : ℝ) * PY.real {ω' | b n < |Y ω'|} := by
        simp [Finset.sum_const, Nat.card_Icc]

/-! ## Section 3: Dyadic Shell Moment Bounds, Boukhari's Sublinear WLLN, and Theorem 1 -/

private lemma isSlowlyVarying_pow {L : ℝ → ℝ} (hL : IsSlowlyVarying L) :
    ∀ q : ℕ, IsSlowlyVarying (fun x ↦ (L x) ^ q)
  | 0 => by simp
  | q + 1 => by
    have ih := isSlowlyVarying_pow hL q
    simpa [pow_succ] using ih.mul hL

private lemma pow_le_dyadic_shell_sum {b : ℕ → ℝ} (q : ℕ)
    (hb_nonneg : ∀ k, 0 ≤ b (2 ^ k)) :
    ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → x ≤ b (2 ^ m) →
      x ^ q ≤ (b 1) ^ q +
        ∑ k ∈ Finset.Icc 1 m, (if b (2 ^ (k - 1)) < x then (b (2 ^ k)) ^ q else 0)
  | 0, x, hx0, hxb => by
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero]
    exact pow_le_pow_left₀ hx0 hxb q
  | m + 1, x, hx0, hxb => by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem]
    by_cases hxm : b (2 ^ m) < x
    · simp only [Nat.add_sub_cancel, hxm, ↓reduceIte]
      have h1 : x ^ q ≤ (b (2 ^ (m + 1))) ^ q := pow_le_pow_left₀ hx0 hxb q
      have h2 : 0 ≤ (b 1) ^ q := pow_nonneg (by simpa using hb_nonneg 0) q
      have h3 : 0 ≤ ∑ k ∈ Finset.Icc 1 m,
          (if b (2 ^ (k - 1)) < x then (b (2 ^ k)) ^ q else 0) := by
        refine Finset.sum_nonneg fun k _ ↦ ?_
        split_ifs
        · exact pow_nonneg (hb_nonneg k) q
        · exact le_rfl
      linarith
    · have ih := pow_le_dyadic_shell_sum q hb_nonneg m hx0 (not_lt.mp hxm)
      simp only [Nat.add_sub_cancel, hxm, ↓reduceIte, zero_add]
      exact ih

private lemma abs_truncInd_pow_le_dyadic_shell {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (q : ℕ)
    (hb_nonneg : ∀ k, 0 ≤ b (2 ^ k)) {i n m : ℕ} (hbn : b n ≤ b (2 ^ m))
    (hbn_nonneg : 0 ≤ b n) (ω : Ω) :
    |truncInd X b i n ω| ^ q ≤ (b 1) ^ q +
      ∑ k ∈ Finset.Icc 1 m,
        {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ q) ω := by
  have hx0 : 0 ≤ |truncInd X b i n ω| := abs_nonneg _
  have hxb : |truncInd X b i n ω| ≤ b (2 ^ m) :=
    (abs_truncInd_le X b hbn_nonneg ω).trans hbn
  refine (pow_le_dyadic_shell_sum q hb_nonneg m hx0 hxb).trans (add_le_add_right ?_ _)
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with hk
  · have hlt : b (2 ^ (k - 1)) < |X i ω| := by
      refine lt_of_lt_of_le hk ?_
      rw [truncInd_apply]
      split_ifs <;> simp
    rw [indicator_of_mem hlt]
  · by_cases hmem : ω ∈ {ω' | b (2 ^ (k - 1)) < |X i ω'|}
    · rw [indicator_of_mem hmem]
      exact pow_nonneg (hb_nonneg k) q
    · rw [indicator_of_notMem hmem]

private lemma integral_abs_truncInd_pow_le_dyadic_shell
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ} (q : ℕ)
    (hb_nonneg : ∀ k, 0 ≤ b (2 ^ k)) {i n m : ℕ}
    (hXi : AEMeasurable (X i) P) (hbn : b n ≤ b (2 ^ m)) (hbn_nonneg : 0 ≤ b n)
    (hdom : IsStochasticallyDominated X P Y PY) :
    ∫ ω, |truncInd X b i n ω| ^ q ∂P ≤ (b 1) ^ q +
      ∑ k ∈ Finset.Icc 1 m, (b (2 ^ k)) ^ q * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|} := by
  have hint_lhs : Integrable (fun ω ↦ |truncInd X b i n ω| ^ q) P := by
    refine Integrable.of_bound ((integrable_truncInd b hXi n).aestronglyMeasurable.norm.pow q)
      ((b n) ^ q) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncInd_le X b hbn_nonneg ω) q
  have hmeas_k (k : ℕ) : NullMeasurableSet {ω' | b (2 ^ (k - 1)) < |X i ω'|} P :=
    hXi.nullMeasurable (isOpen_lt continuous_const continuous_abs).measurableSet
  have hint_k (k : ℕ) :
      Integrable ({ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ q)) P :=
    (integrable_const ((b (2 ^ k)) ^ q)).indicator₀ (hmeas_k k)
  have hint_sum : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 m,
      {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ q) ω) P :=
    integrable_finsetSum _ fun k _ ↦ hint_k k
  calc ∫ ω, |truncInd X b i n ω| ^ q ∂P
      ≤ ∫ ω, ((b 1) ^ q + ∑ k ∈ Finset.Icc 1 m,
          {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ q) ω) ∂P :=
        integral_mono hint_lhs ((integrable_const _).add hint_sum)
          (abs_truncInd_pow_le_dyadic_shell X b q hb_nonneg hbn hbn_nonneg)
    _ = (∫ _ω, (b 1) ^ q ∂P) + ∫ ω, (∑ k ∈ Finset.Icc 1 m,
          {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ q) ω) ∂P :=
        integral_add (integrable_const _) hint_sum
    _ = (b 1) ^ q + ∑ k ∈ Finset.Icc 1 m,
          ∫ ω, {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ q) ω ∂P := by
        rw [integral_const, probReal_univ, one_smul,
          integral_finsetSum _ fun k _ ↦ hint_k k]
    _ ≤ (b 1) ^ q + ∑ k ∈ Finset.Icc 1 m,
          (b (2 ^ k)) ^ q * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|} := by
        refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
        rw [integral_indicator₀ (hmeas_k k), setIntegral_const, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (isStochasticallyDominated_iff.mp hdom i (b (2 ^ (k - 1))) (hb_nonneg (k - 1)))
          (pow_nonneg (hb_nonneg k) q)

private lemma tendsto_sum_integral_abs_truncInd_pow_div
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ} {q : ℕ}
    (hp_pos : 0 < p) (hp_lt : p < (q : ℝ))
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hX : ∀ i, AEMeasurable (X i) P)
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X (normalizer p L) i n ω| ^ q ∂P) /
        (normalizer p L n) ^ q)
      atTop (𝓝 0) := by
  let b : ℕ → ℝ := normalizer p L
  have hb_pos : ∀ n ≥ 1, 0 < b n := fun n hn ↦ hL.normalizer_pos hn
  have hb_nonneg (k : ℕ) : 0 ≤ b (2 ^ k) := (hb_pos (2 ^ k) Nat.one_le_two_pow).le
  have hb_nn (n : ℕ) : 0 ≤ b n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show b 0 = normalizer p L 0 from rfl, normalizer_apply, Nat.cast_zero,
        Real.zero_rpow (by positivity), zero_mul]
    · exact (hb_pos n hn).le
  have hb_mono : Monotone b := hL.normalizer_mono
  obtain ⟨Cr, hCr_pos, hCr⟩ := hL.exists_dyadic_ratio_bound
  let α : ℝ := (2 : ℝ) ^ ((q : ℝ) / p - 1)
  have hα_gt : 1 < α := by
    dsimp [α]
    have hqp : 0 < (q : ℝ) / p - 1 := sub_pos.mpr ((one_lt_div hp_pos).mpr hp_lt)
    exact Real.one_lt_rpow one_lt_two hqp
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  let Lq : ℝ → ℝ := fun x ↦ (L x) ^ q
  have hLq_sv : IsSlowlyVarying Lq := isSlowlyVarying_pow hL.isSlowlyVarying q
  have hLq_pos : ∀ x > 0, 0 < Lq x := fun x hx ↦ pow_pos (hL.pos hx) q
  obtain ⟨Ck, hCk_pos, hCk⟩ := exists_geom_sum_bound_of_isSlowlyVarying
    hLq_sv hLq_pos hα_gt one_le_two
  let w : ℕ → ℝ := fun k ↦ α ^ k * Lq ((2 : ℝ) ^ k)
  have hw_pos : ∀ k ≥ 1, 0 < w k := fun k _ ↦
    mul_pos (pow_pos hα_pos k) (hLq_pos ((2 : ℝ) ^ k) (pow_pos zero_lt_two k))
  have hw_top : Tendsto w atTop atTop :=
    tendsto_geom_mul_atTop_of_isSlowlyVarying hLq_sv hLq_pos hα_gt one_le_two
  have hbk_pow (k : ℕ) : (b (2 ^ k)) ^ q = ((2 ^ k : ℕ) : ℝ) * w k := by
    dsimp [b, w, Lq, α]
    rw [normalizer_apply, mul_pow]
    have h1 : (((2 ^ k : ℕ) : ℝ) ^ (1 / p)) ^ q =
        ((2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ ((q : ℝ) / p - 1)) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_natCast (((2 : ℝ) ^ (k : ℝ)) ^ (1 / p)) q,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((q : ℝ) / p - 1)) k,
        ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two]
      congr 1
      ring
    rw [h1, Nat.cast_pow, Nat.cast_ofNat]
    ring
  let c : ℕ → ℝ := fun k ↦
    2 * (((2 ^ (k - 1) : ℕ) : ℝ) * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|})
  have hc_zero : Tendsto c atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ 2 ^ (k - 1)) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.sub_le_sub_right hab 1)
          fun m ↦ ⟨m + 1, le_rfl⟩
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp h1
    simpa only [c, b, Function.comp_def, mul_zero] using (htail.comp hpow).const_mul 2
  have htoep : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Icc 1 m, w k * c k) / w m) atTop (𝓝 0) :=
    tendsto_weighted_sum_div_of_tendsto_zero hCk_pos hw_pos hCk hw_top hc_zero
  have hb1_div : Tendsto (fun m : ℕ ↦ (b 1) ^ q / w m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hw_top
  have hm_top : Tendsto (fun n : ℕ ↦ Nat.log 2 n + 1) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨2 ^ B, fun n hn ↦ ?_⟩
    have := Nat.le_log_of_pow_le one_lt_two hn
    omega
  have hupper_lim : Tendsto
      (fun n : ℕ ↦ Cr ^ q * ((b 1) ^ q / w (Nat.log 2 n + 1) +
        (∑ k ∈ Finset.Icc 1 (Nat.log 2 n + 1), w k * c k) / w (Nat.log 2 n + 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ Cr ^ q * ((b 1) ^ q / w m +
        (∑ k ∈ Finset.Icc 1 m, w k * c k) / w m)) atTop (𝓝 0) := by
      simpa using (hb1_div.add htoep).const_mul (Cr ^ q)
    exact h1.comp hm_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun n ↦ div_nonneg
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) q)
      (pow_nonneg (hb_nn n) q))
    ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let m : ℕ := Nat.log 2 n + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hnm_lo : 2 ^ (m - 1) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnm_hi : n < 2 ^ m := Nat.lt_pow_succ_log_self one_lt_two n
  have hbn_pos : 0 < b n := hb_pos n hn
  have hbm1_pos : 0 < b (2 ^ (m - 1)) := hb_pos (2 ^ (m - 1)) Nat.one_le_two_pow
  have hbm_pos : 0 < b (2 ^ m) := hb_pos (2 ^ m) Nat.one_le_two_pow
  have hbn_ge : b (2 ^ (m - 1)) ≤ b n := hb_mono hnm_lo
  have hbn_le : b n ≤ b (2 ^ m) := hb_mono hnm_hi.le
  have hterm_eq (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      (b (2 ^ k)) ^ q * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|} = w k * c k := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h2k : ((2 ^ k : ℕ) : ℝ) = 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      exact_mod_cast this
    dsimp [c]
    rw [hbk_pow k, h2k]
    ring
  have hsum_le : ∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X b i n ω| ^ q ∂P ≤
      ((2 ^ m : ℕ) : ℝ) * ((b 1) ^ q + ∑ k ∈ Finset.Icc 1 m, w k * c k) := by
    calc ∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X b i n ω| ^ q ∂P
        ≤ ∑ _i ∈ Finset.Icc 1 n, ((b 1) ^ q +
            ∑ k ∈ Finset.Icc 1 m, (b (2 ^ k)) ^ q * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|}) :=
          Finset.sum_le_sum fun i _ ↦
            integral_abs_truncInd_pow_le_dyadic_shell q hb_nonneg (hX i) hbn_le hbn_pos.le hdom
      _ = (n : ℝ) * ((b 1) ^ q + ∑ k ∈ Finset.Icc 1 m, w k * c k) := by
          rw [Finset.sum_congr rfl fun k hk ↦ hterm_eq k hk]
          simp [Finset.sum_const, Nat.card_Icc]
          ring
      _ ≤ ((2 ^ m : ℕ) : ℝ) * ((b 1) ^ q + ∑ k ∈ Finset.Icc 1 m, w k * c k) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hnm_hi.le) ?_
          exact add_nonneg (pow_nonneg (hb_pos 1 le_rfl).le q)
            (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw_pos k (Finset.mem_Icc.mp hk).1).le
              (by dsimp [c]; positivity))
  have hratio_pow : (b (2 ^ m)) ^ q / (b (2 ^ (m - 1))) ^ q ≤ Cr ^ q := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg hbm_pos.le hbm1_pos.le) (hCr m hm1) q
  have h2m_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  have hwm_ne : (w m) ≠ 0 := (hw_pos m hm1).ne'
  calc (∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X b i n ω| ^ q ∂P) / (b n) ^ q
      ≤ (∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X b i n ω| ^ q ∂P) / (b (2 ^ (m - 1))) ^ q :=
        div_le_div_of_nonneg_left
          (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) q)
          (pow_pos hbm1_pos q) (pow_le_pow_left₀ hbm1_pos.le hbn_ge q)
    _ ≤ (((2 ^ m : ℕ) : ℝ) * ((b 1) ^ q + ∑ k ∈ Finset.Icc 1 m, w k * c k)) /
          (b (2 ^ (m - 1))) ^ q :=
        div_le_div_of_nonneg_right hsum_le (pow_nonneg hbm1_pos.le q)
    _ = ((b (2 ^ m)) ^ q / (b (2 ^ (m - 1))) ^ q) *
          ((((2 ^ m : ℕ) : ℝ) * ((b 1) ^ q + ∑ k ∈ Finset.Icc 1 m, w k * c k)) /
            (b (2 ^ m)) ^ q) := by
        field_simp [hbm_pos.ne', hbm1_pos.ne']
    _ ≤ Cr ^ q * ((((2 ^ m : ℕ) : ℝ) * ((b 1) ^ q + ∑ k ∈ Finset.Icc 1 m, w k * c k)) /
          (b (2 ^ m)) ^ q) := by
        refine mul_le_mul_of_nonneg_right hratio_pow ?_
        exact div_nonneg (mul_nonneg (by positivity)
          (add_nonneg (pow_nonneg (hb_pos 1 le_rfl).le q)
            (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw_pos k (Finset.mem_Icc.mp hk).1).le
              (by dsimp [c]; positivity))))
          (pow_nonneg hbm_pos.le q)
    _ = Cr ^ q * ((b 1) ^ q / w m + (∑ k ∈ Finset.Icc 1 m, w k * c k) / w m) := by
        rw [hbk_pow m]
        field_simp [h2m_ne, hwm_ne]

/-- **Truncated second-moment dyadic bound (`tendsto_nat_mul_integral_truncInd_sq_div_sq`)**:
For `0 < p < 2`, a regular slowly varying function `L` with `b_n = n^{1/p} L(n)`, and a sequence
`{X_n}` stochastically dominated by `Y`, if `n * PY(|Y| > b_n) → 0`, then
`(∑_{i=1}^n E[X_i^2 1(|X_i| ≤ b_n)]) / b_n^2 → 0` as `n → ∞`. -/
theorem tendsto_nat_mul_integral_truncInd_sq_div_sq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp_pos : 0 < p) (hp_lt : p < 2)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hX : ∀ i, AEMeasurable (X i) P)
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.Icc 1 n, ∫ ω, (truncInd X (normalizer p L) i n ω) ^ 2 ∂P) /
        (normalizer p L n) ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_sum_integral_abs_truncInd_pow_div (q := 2)
    hp_pos (by exact_mod_cast hp_lt) hL hX hdom htail
  simpa only [sq_abs] using h

/-- **Boukhari's sublinear maximal weak law of large numbers
(Equation (1.3), Theorem 1.2 of Boukhari 2021, Section 1, lines 136–143)**:
For `0 < p < 1`, a regular slowly varying function `L` with `b_n = n^{1/p} L(n)`, and any sequence
of random variables `{X_n, n ≥ 1}` stochastically dominated by `Y` (with no independence
assumption), `n * PY(|Y| > b_n) → 0` implies
`(max_{1 ≤ j ≤ n} |∑_{i=1}^j X_i|) / b_n → 0` in probability. -/
theorem boukhari_sublinear_max_wlln
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp_pos : 0 < p) (hp_lt : p < 1)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hX : ∀ i, AEMeasurable (X i) P)
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|})
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ ∑ i ∈ Finset.Icc 1 j, X i ω) /
        normalizer p L n)
      atTop (fun _ ↦ (0 : ℝ)) := by
  let b : ℕ → ℝ := normalizer p L
  have hL1 : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X b i n ω| ∂P) / b n)
      atTop (𝓝 0) := by
    have h := tendsto_sum_integral_abs_truncInd_pow_div (q := 1)
      hp_pos (by exact_mod_cast hp_lt) hL hX hdom htail
    simpa only [pow_one] using h
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  intro ε hε
  have hbound : Tendsto
      (fun n : ℕ ↦ ((∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X b i n ω| ∂P) / b n) / ε +
        (n : ℝ) * PY.real {ω' | b n < |Y ω'|})
      atTop (𝓝 0) := by
    simpa only [b, zero_div, add_zero] using (hL1.div_const ε).add htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hbn_pos : 0 < b n := hL.normalizer_pos hn
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Icc 1 n, |truncInd X b i n ω|
  have hS_nonneg : 0 ≤ᶠ[ae P] S :=
    Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS_int : Integrable S P :=
    integrable_finsetSum _ fun i _ ↦ (integrable_truncInd b (hX i) n).abs
  have hS_mean : ∫ ω, S ω ∂P = ∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X b i n ω| ∂P :=
    integral_finsetSum _ fun i _ ↦ (integrable_truncInd b (hX i) n).abs
  have hmarkov : P.real {ω | b n * ε ≤ S ω} ≤
      ((∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X b i n ω| ∂P) / b n) / ε := by
    have hm := mul_meas_ge_le_integral_of_nonneg hS_nonneg hS_int (b n * ε)
    have hbnε : 0 < b n * ε := mul_pos hbn_pos hε
    rw [div_div, le_div_iff₀' hbnε, ← hS_mean]
    exact hm
  have hsub : {ω | ε < |finsetMaxAbs (Finset.Icc 1 n)
        (fun j ↦ ∑ i ∈ Finset.Icc 1 j, X i ω) / b n|} ⊆
      {ω | b n * ε ≤ S ω} ∪ ⋃ i ∈ Finset.Icc 1 n, {ω | b n < |X i ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, exists_prop] at hω ⊢
    by_cases hall : ∀ i ∈ Finset.Icc 1 n, |X i ω| ≤ b n
    · left
      rw [abs_div, abs_of_nonneg (finsetMaxAbs_nonneg _ _), abs_of_pos hbn_pos,
        lt_div_iff₀ hbn_pos, mul_comm ε (b n)] at hω
      refine hω.le.trans ?_
      rw [finsetMaxAbs_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      intro j hj
      have hj_sub : Finset.Icc 1 j ⊆ Finset.Icc 1 n :=
        Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hj).2
      calc |∑ i ∈ Finset.Icc 1 j, X i ω|
          ≤ ∑ i ∈ Finset.Icc 1 j, |X i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Icc 1 n, |X i ω| :=
            Finset.sum_le_sum_of_subset_of_nonneg hj_sub fun _ _ _ ↦ abs_nonneg _
        _ = S ω := by
            dsimp [S]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [truncInd_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hall i hi) h]
    · right
      push Not at hall
      exact hall
  calc P.real {ω | ε < |finsetMaxAbs (Finset.Icc 1 n)
          (fun j ↦ ∑ i ∈ Finset.Icc 1 j, X i ω) / b n|}
      ≤ P.real ({ω | b n * ε ≤ S ω} ∪ ⋃ i ∈ Finset.Icc 1 n, {ω | b n < |X i ω|}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | b n * ε ≤ S ω} + P.real (⋃ i ∈ Finset.Icc 1 n, {ω | b n < |X i ω|}) :=
        measureReal_union_le _ _
    _ ≤ P.real {ω | b n * ε ≤ S ω} + ∑ i ∈ Finset.Icc 1 n, P.real {ω | b n < |X i ω|} :=
        add_le_add_right (measureReal_biUnion_finset_le _ _) _
    _ ≤ P.real {ω | b n * ε ≤ S ω} + ∑ _i ∈ Finset.Icc 1 n, PY.real {ω' | b n < |Y ω'|} :=
        add_le_add_right (Finset.sum_le_sum fun i _ ↦
          isStochasticallyDominated_iff.mp hdom i (b n) hbn_pos.le) _
    _ ≤ ((∑ i ∈ Finset.Icc 1 n, ∫ ω, |truncInd X b i n ω| ∂P) / b n) / ε +
          (n : ℝ) * PY.real {ω' | b n < |Y ω'|} := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact add_le_add_left hmarkov _

/-- **Sufficiency direction of Theorem 1 (`thm_gut_sufficiency`, Gut 2004,
Section 1, lines 115–129 & 146–152)**:
For `0 < p < 2`, a regular slowly varying function `L` with `b_n = n^{1/p} L(n)`, and pairwise
independent random variables `{X_n, n ≥ 1}` stochastically dominated by `Y`, if
`n * PY(|Y| > b_n) → 0`, then
`(∑_{i=1}^n (X_i - E[X_i 1(|X_i| ≤ b_n)])) / b_n → 0` in probability. -/
theorem thm_gut_sufficiency
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p : ℝ} {L : ℝ → ℝ}
    (hp_pos : 0 < p) (hp_lt : p < 2)
    (hL : IsRegularSlowlyVarying L (1 / p))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX : ∀ i, AEMeasurable (X i) P)
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|})
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ centeredTruncPartialSum X P (normalizer p L) n n ω / normalizer p L n)
      atTop (fun _ ↦ (0 : ℝ)) := by
  let b : ℕ → ℝ := normalizer p L
  have hsq_lim := tendsto_nat_mul_integral_truncInd_sq_div_sq hp_pos hp_lt hL hX hdom htail
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  intro ε hε
  have hbound : Tendsto
      (fun n : ℕ ↦ ((∑ i ∈ Finset.Icc 1 n, ∫ ω, (truncInd X b i n ω) ^ 2 ∂P) / (b n) ^ 2) /
          ε ^ 2 + (n : ℝ) * PY.real {ω' | b n < |Y ω'|})
      atTop (𝓝 0) := by
    simpa only [b, zero_div, add_zero] using (hsq_lim.div_const (ε ^ 2)).add htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hbn_pos : 0 < b n := hL.normalizer_pos hn
  let Z : Ω → ℝ := fun ω ↦ (∑ i ∈ Finset.Icc 1 n, truncInd X b i n ω) / b n
  have hY_Lp (i : ℕ) : MemLp (truncInd X b i n) 2 P := memLp_truncInd b (hX i) n 2
  have hZ_Lp : MemLp Z 2 P := by
    rw [show Z = (b n)⁻¹ • ∑ i ∈ Finset.Icc 1 n, truncInd X b i n by
      ext ω; simp [Z, div_eq_inv_mul]]
    exact (memLp_finsetSum' (Finset.Icc 1 n) fun i _ ↦ hY_Lp i).const_smul (b n)⁻¹
  have hZ_mean : ∫ ω, Z ω ∂P = (∑ i ∈ Finset.Icc 1 n, ∫ ω', truncInd X b i n ω' ∂P) / b n := by
    simp only [Z, integral_div]
    rw [integral_finsetSum _ fun i _ ↦ integrable_truncInd b (hX i) n]
  have hZ_var : variance Z P ≤
      (∑ i ∈ Finset.Icc 1 n, ∫ ω, (truncInd X b i n ω) ^ 2 ∂P) / (b n) ^ 2 := by
    have hsum_var : variance (∑ i ∈ Finset.Icc 1 n, truncInd X b i n) P =
        ∑ i ∈ Finset.Icc 1 n, variance (truncInd X b i n) P :=
      IndepFun.variance_sum (fun i _ ↦ hY_Lp i) fun i _ j _ hij ↦ by
        dsimp only
        rw [truncInd_eq_truncClosedBall, truncInd_eq_truncClosedBall]
        exact (hind hij).comp (measurable_truncClosedBall (b n)) (measurable_truncClosedBall (b n))
    have hvar_each (i : ℕ) : variance (truncInd X b i n) P ≤ ∫ ω, (truncInd X b i n ω) ^ 2 ∂P := by
      have hveq := variance_eq_sub (hY_Lp i)
      change variance (truncInd X b i n) P =
        (∫ ω, (truncInd X b i n ω) ^ 2 ∂P) - (∫ ω, truncInd X b i n ω ∂P) ^ 2 at hveq
      rw [hveq]
      exact sub_le_self _ (sq_nonneg _)
    calc variance Z P
        = ((b n)⁻¹) ^ 2 * ∑ i ∈ Finset.Icc 1 n, variance (truncInd X b i n) P := by
          rw [show Z = (b n)⁻¹ • ∑ i ∈ Finset.Icc 1 n, truncInd X b i n by
            ext ω; simp [Z, div_eq_inv_mul], variance_smul, hsum_var]
      _ ≤ ((b n)⁻¹) ^ 2 * ∑ i ∈ Finset.Icc 1 n, ∫ ω, (truncInd X b i n ω) ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hvar_each i) (sq_nonneg _)
      _ = (∑ i ∈ Finset.Icc 1 n, ∫ ω, (truncInd X b i n ω) ^ 2 ∂P) / (b n) ^ 2 := by
          rw [div_eq_inv_mul, inv_pow]
  have hcheb := meas_ge_le_variance_div_sq hZ_Lp hε
  have hcheb_real : P.real {ω | ε ≤ |Z ω - ∫ ω', Z ω' ∂P|} ≤ variance Z P / ε ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg Z P) (sq_nonneg ε)) hcheb
  have hsub : {ω | ε < |centeredTruncPartialSum X P b n n ω / b n|} ⊆
      {ω | ε ≤ |Z ω - ∫ ω', Z ω' ∂P|} ∪ ⋃ i ∈ Finset.Icc 1 n, {ω | b n < |X i ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, exists_prop] at hω ⊢
    by_cases hall : ∀ i ∈ Finset.Icc 1 n, |X i ω| ≤ b n
    · left
      have heq : centeredTruncPartialSum X P b n n ω / b n = Z ω - ∫ ω', Z ω' ∂P := by
        rw [centeredTruncPartialSum_apply, Finset.sum_sub_distrib, sub_div, hZ_mean]
        congr 2
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [truncInd_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hall i hi) h]
      rw [← heq]
      exact hω.le
    · right
      push Not at hall
      exact hall
  calc P.real {ω | ε < |centeredTruncPartialSum X P b n n ω / b n|}
      ≤ P.real ({ω | ε ≤ |Z ω - ∫ ω', Z ω' ∂P|} ∪
          ⋃ i ∈ Finset.Icc 1 n, {ω | b n < |X i ω|}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | ε ≤ |Z ω - ∫ ω', Z ω' ∂P|} +
          P.real (⋃ i ∈ Finset.Icc 1 n, {ω | b n < |X i ω|}) :=
        measureReal_union_le _ _
    _ ≤ P.real {ω | ε ≤ |Z ω - ∫ ω', Z ω' ∂P|} +
          ∑ i ∈ Finset.Icc 1 n, P.real {ω | b n < |X i ω|} :=
        add_le_add_right (measureReal_biUnion_finset_le _ _) _
    _ ≤ P.real {ω | ε ≤ |Z ω - ∫ ω', Z ω' ∂P|} +
          ∑ _i ∈ Finset.Icc 1 n, PY.real {ω' | b n < |Y ω'|} :=
        add_le_add_right (Finset.sum_le_sum fun i _ ↦
          isStochasticallyDominated_iff.mp hdom i (b n) hbn_pos.le) _
    _ ≤ ((∑ i ∈ Finset.Icc 1 n, ∫ ω, (truncInd X b i n ω) ^ 2 ∂P) / (b n) ^ 2) / ε ^ 2 +
          (n : ℝ) * PY.real {ω' | b n < |Y ω'|} := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact add_le_add_left (hcheb_real.trans
          (div_le_div_of_nonneg_right hZ_var (sq_nonneg ε))) _

end Papers.arxiv_2208_00130
