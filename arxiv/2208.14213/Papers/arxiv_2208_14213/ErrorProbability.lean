module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, Leandros Tassiulas, "Fundamentals of Clustered Molecular Nanonetworks",
   arXiv:2208.14213 (v2), https://arxiv.org/abs/2208.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_14213.InterferenceLaplace

/-!
# Exact Error Probability Analysis and 3D TCP Laplace Expansions

Formalizes Section V (exact symbol and average error probabilities, Eqs. (19)–(20), ,
) of Azimi-Abarghouyi, Dhillon, and Tassiulas (`arXiv:2208.14213v2`), building on
Lemma 2 and the higher-order derivative expansions in
`Papers.arxiv_2208_14213.InterferenceLaplace` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Closed-form Alzer upper bounds (Theorem 2) live in
`Theorem2Bounds.lean`, and ON/OFF keying (Lemma 3) lives in `OnOffKeying.lean`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2208_14213

/-! ### 1. Exact error probability and probability-space Laplace identities (Eqs. (19)–(20)) -/

/-- Exact conditional symbol error probability `ℙ(ℰ | X_{y₀} = x_j)` (, Eq. (20))
via derivatives at `s = 1` of `s ↦ exp(-s(p_{LL} x_j + λ₀ T)) * ℒ_{ℐ_L}(s)`. -/
def conditionalErrorProbFromLaplace {M : ℕ} (const : ModulationConstellation M)
    (pLL lam0 T : ℝ) (th : Fin (M - 1) → ℕ) (laplaceI : ℝ → ℝ) (j : Fin M) : ℝ :=
  let c := pLL * const.levels j + lam0 * T
  let f : ℝ → ℝ := fun s ↦ Real.exp (-s * c) * laplaceI s
  let lo := if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := j.2; omega⟩ else 0
  if hj : j.1 + 1 < M then
    1 - ∑ k ∈ Finset.Ico lo (th ⟨j.1, by omega⟩),
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * iteratedDeriv k f 1
  else ∑ k ∈ Finset.range lo, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * iteratedDeriv k f 1

/-- Unfolding lemma for `conditionalErrorProbFromLaplace`. -/
theorem conditionalErrorProbFromLaplace_def {M : ℕ} (const : ModulationConstellation M)
    (pLL lam0 T : ℝ) (th : Fin (M - 1) → ℕ) (laplaceI : ℝ → ℝ) (j : Fin M) :
    conditionalErrorProbFromLaplace const pLL lam0 T th laplaceI j =
      let c := pLL * const.levels j + lam0 * T
      let f : ℝ → ℝ := fun s ↦ Real.exp (-s * c) * laplaceI s
      let lo := if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := j.2; omega⟩ else 0
      if hj : j.1 + 1 < M then
        1 - ∑ k ∈ Finset.Ico lo (th ⟨j.1, by omega⟩),
          ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * iteratedDeriv k f 1
      else ∑ k ∈ Finset.range lo, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * iteratedDeriv k f 1 := by
  rfl

/-- Average symbol error probability `ℙ(ℰ) = (1 / M) ∑_{j=1}^M ℙ(ℰ | X_{y₀} = x_j)`
(, Eq. (19)). -/
def averageErrorProb {M : ℕ} (const : ModulationConstellation M)
    (pLL lam0 T : ℝ) (th : Fin (M - 1) → ℕ) (laplaceI : ℝ → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M, conditionalErrorProbFromLaplace const pLL lam0 T th laplaceI j

/-- Unfolding lemma for `averageErrorProb`. -/
theorem averageErrorProb_def {M : ℕ} (const : ModulationConstellation M)
    (pLL lam0 T : ℝ) (th : Fin (M - 1) → ℕ) (laplaceI : ℝ → ℝ) :
    averageErrorProb const pLL lam0 T th laplaceI = (1 / (M : ℝ)) *
      ∑ j : Fin M, conditionalErrorProbFromLaplace const pLL lam0 T th laplaceI j := by rfl

private lemma pow_add_one_mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k * Real.exp (-a * x) ≤ (max 1 ((k : ℝ) / a)) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha.le) hx)
  set C : ℝ := max 1 ((k : ℝ) / a); have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hexp1 : 1 + (a / (k : ℝ)) * x ≤ Real.exp ((a / (k : ℝ)) * x) := by
    linarith [Real.add_one_le_exp ((a / (k : ℝ)) * x)]
  have hlin : 1 + x ≤ C * (1 + (a / (k : ℝ)) * x) := by
    have hx_eq : x = ((k : ℝ) / a) * ((a / (k : ℝ)) * x) := by field_simp [ha.ne', hk_pos.ne']
    have h1 : (1 : ℝ) ≤ C := le_max_left _ _; have h2 : (k : ℝ) / a ≤ C := le_max_right _ _
    have h3 : 0 ≤ (a / (k : ℝ)) * x := by positivity
    calc 1 + x = 1 * 1 + ((k : ℝ) / a) * ((a / (k : ℝ)) * x) := by rw [one_mul, ← hx_eq]
      _ ≤ C * 1 + C * ((a / (k : ℝ)) * x) := by gcongr
      _ = C * (1 + (a / (k : ℝ)) * x) := by ring
  have hpow : (1 + x) ^ k ≤ C ^ k * Real.exp (a * x) := by
    have hC_nn : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
    calc (1 + x) ^ k ≤ (C * (1 + (a / (k : ℝ)) * x)) ^ k := pow_le_pow_left₀ (by linarith) hlin k
      _ = C ^ k * (1 + (a / (k : ℝ)) * x) ^ k := mul_pow _ _ _
      _ ≤ C ^ k * (Real.exp ((a / (k : ℝ)) * x)) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hexp1 k) (pow_nonneg hC_nn k)
      _ = C ^ k * Real.exp (a * x) := by
          rw [← Real.exp_nat_mul]; congr 2; field_simp [hk_pos.ne']
  calc (1 + x) ^ k * Real.exp (-a * x) ≤ (C ^ k * Real.exp (a * x)) * Real.exp (-a * x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = C ^ k := by rw [mul_assoc, ← Real.exp_add, show a * x + -a * x = 0 by ring,
        Real.exp_zero, mul_one]

/-- Laplace derivative identity for any non-negative RV `I` on `[IsProbabilityMeasure P]`. -/
theorem iteratedDeriv_exp_mul_laplaceRV_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → ℝ} (hI_meas : AEStronglyMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I)
    {c : ℝ} (hc : 0 ≤ c) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    iteratedDeriv k (fun u ↦ Real.exp (-u * c) * ∫ ω, Real.exp (-u * I ω) ∂P) s =
      (-1 : ℝ) ^ k * ∫ ω, (c + I ω) ^ k * Real.exp (-s * (c + I ω)) ∂P := by
  let a : ℝ := min (s / 2) (1 / 2)
  have ha_pos : 0 < a := lt_min (half_pos hs) (by norm_num)
  let rate : Ω → ℝ := fun ω ↦ c + I ω
  have hrate_meas : AEStronglyMeasurable rate P := aestronglyMeasurable_const.add hI_meas
  have hrate_nn : ∀ᵐ ω ∂P, 0 ≤ rate ω := hI_nn.mono fun ω hω ↦ add_nonneg hc hω
  have hint : Integrable (fun ω ↦ ‖(1 : ℝ)‖ * (1 + |rate ω|) ^ k * Real.exp (-a * rate ω)) P := by
    refine Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ ↦
      ‖(1 : ℝ)‖ * (1 + |x|) ^ k * Real.exp (-a * x)).comp_aestronglyMeasurable hrate_meas)
      ((max 1 ((k : ℝ) / a)) ^ k) ?_
    filter_upwards [hrate_nn] with ω hω
    rw [Real.norm_of_nonneg (by positivity)]
    simpa [norm_one, one_mul, abs_of_nonneg hω] using pow_add_one_mul_exp_neg_le ha_pos hω k
  rw [show (fun u ↦ Real.exp (-u * c) * ∫ ω, Real.exp (-u * I ω) ∂P) =
      fun u ↦ ∫ ω, Real.exp (-u * rate ω) * (1 : ℝ) ∂P from funext fun u ↦ by
    rw [← integral_const_mul]; congr 1; ext ω; rw [mul_one, ← Real.exp_add]; congr 1
    dsimp [rate]; ring]
  simpa [rate, mul_one] using MeasureTheory.iteratedDeriv_integral_exp_neg_mul_weight
    rate (fun _ ↦ 1) hrate_meas aestronglyMeasurable_const hrate_nn hint le_rfl
    ⟨(min_le_left _ _).trans_lt (half_lt_self hs), lt_add_one s⟩

/-- Specialization of `iteratedDeriv_exp_mul_laplaceRV_eq` at `s = 1`. -/
theorem poissonProb_integral_eq_iteratedDeriv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → ℝ} (hI_meas : AEStronglyMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I)
    {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k (fun u ↦ Real.exp (-u * c) * ∫ ω, Real.exp (-u * I ω) ∂P) 1 =
      ∫ ω, Real.exp (-(c + I ω)) * (c + I ω) ^ k / (k.factorial : ℝ) ∂P := by
  rw [iteratedDeriv_exp_mul_laplaceRV_eq hI_meas hI_nn hc one_pos k, ← mul_assoc,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (-1 : ℝ) ^ k) *
          ((c + I ω) ^ k * Real.exp (-1 * (c + I ω)))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          (Real.exp (-(c + I ω)) * (c + I ω) ^ k / (k.factorial : ℝ)) := by ring_nf
    _ = Real.exp (-(c + I ω)) * (c + I ω) ^ k / (k.factorial : ℝ) := by rw [hsq, one_mul]

private lemma integrable_poissonTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Ω → ℝ} (hI_meas : AEStronglyMeasurable I P)
    (hI_nn : 0 ≤ᵐ[P] I) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (-(c + I ω)) * (c + I ω) ^ k / (k.factorial : ℝ)) P := by
  refine Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ ↦
    Real.exp (-x) * x ^ k / (k.factorial : ℝ)).comp_aestronglyMeasurable
    (aestronglyMeasurable_const.add hI_meas)) 1 ?_
  filter_upwards [hI_nn] with ω hω; dsimp at hω
  have hr : 0 ≤ c + I ω := add_nonneg hc hω
  rw [Real.norm_of_nonneg (by positivity)]
  have hsum : (c + I ω) ^ k / (k.factorial : ℝ) ≤ Real.exp (c + I ω) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg hr (k + 1))
  calc Real.exp (-(c + I ω)) * (c + I ω) ^ k / (k.factorial : ℝ)
      = Real.exp (-(c + I ω)) * ((c + I ω) ^ k / (k.factorial : ℝ)) := by ring
    _ ≤ Real.exp (-(c + I ω)) * Real.exp (c + I ω) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **Eq. (20)**: integrating the multi-threshold Poisson detector error probability
over any non-negative RV `I` equals `conditionalErrorProbFromLaplace` at `𝔼[exp(-s I)]`. -/
theorem integral_detectorErrorProb_eq_conditionalErrorProbFromLaplace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → ℝ} {M : ℕ} (const : ModulationConstellation M) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) {pLL lam0 T : ℝ} (hpLL : 0 ≤ pLL) (hlam0T : 0 ≤ lam0 * T)
    (hI_meas : AEStronglyMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I) (j : Fin M) :
    ∫ ω, (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
        {y : ℕ | thresholdDetector const th y ≠ const.levels j} ∂P =
      conditionalErrorProbFromLaplace const pLL lam0 T th
        (fun s ↦ ∫ ω, Real.exp (-s * I ω) ∂P) j := by
  let c : ℝ := pLL * const.levels j + lam0 * T
  have hc : 0 ≤ c := add_nonneg (mul_nonneg hpLL (const.nonneg j)) hlam0T
  let lo : ℕ := if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := j.2; omega⟩ else 0
  have hterm_int (k : ℕ) := integrable_poissonTerm hI_meas hI_nn hc k
  have hdet_ae :
      (fun ω ↦ (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels j}) =ᵐ[P]
        fun ω ↦ if hj : j.1 + 1 < M then 1 - ∑ k ∈ Finset.Ico lo (th ⟨j.1, by omega⟩),
            Real.exp (-(c + I ω)) * (c + I ω) ^ k / (k.factorial : ℝ)
          else ∑ k ∈ Finset.range lo,
            Real.exp (-(c + I ω)) * (c + I ω) ^ k / (k.factorial : ℝ) := by
    filter_upwards [hI_nn] with ω hω; dsimp at hω
    have hr : 0 ≤ pLL * const.levels j + I ω + lam0 * T := by
      have : 0 ≤ pLL * const.levels j := mul_nonneg hpLL (const.nonneg j); linarith
    rw [receivedMoleculeLaw_detectorErrorProb_eq const hth hr j]
    simp only [show pLL * const.levels j + I ω + lam0 * T = c + I ω by dsimp [c]; ring, lo]
  rw [integral_congr_ae hdet_ae, conditionalErrorProbFromLaplace_def]; dsimp only
  by_cases hj : j.1 + 1 < M
  · simp only [hj, ↓reduceDIte]
    rw [integral_sub (integrable_const 1) (integrable_finsetSum _ fun k _ ↦ hterm_int k),
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_finsetSum _ fun k _ ↦ hterm_int k]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦
      (poissonProb_integral_eq_iteratedDeriv hI_meas hI_nn hc k).symm
  · simp only [hj, ↓reduceDIte, integral_finsetSum _ fun k _ ↦ hterm_int k]
    exact Finset.sum_congr rfl fun k _ ↦
      (poissonProb_integral_eq_iteratedDeriv hI_meas hI_nn hc k).symm

/-- **Eq. (19)**: averaging conditional detector error probabilities over
`j : Fin M` equals `averageErrorProb`. -/
theorem average_detectorErrorProb_eq_averageErrorProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → ℝ} {M : ℕ} (const : ModulationConstellation M) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) {pLL lam0 T : ℝ} (hpLL : 0 ≤ pLL) (hlam0T : 0 ≤ lam0 * T)
    (hI_meas : AEStronglyMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I) :
    (1 / (M : ℝ)) * ∑ j : Fin M,
        ∫ ω, (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels j} ∂P =
      averageErrorProb const pLL lam0 T th (fun s ↦ ∫ ω, Real.exp (-s * I ω) ∂P) := by
  rw [averageErrorProb_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    integral_detectorErrorProb_eq_conditionalErrorProbFromLaplace
      const hth hpLL hlam0T hI_meas hI_nn j

private lemma totalInterferenceRV_meas_and_nn_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ : ℝ} (lamP : ℝ) {r₀ D : ℝ} (μ : ℝ) {T : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ) :
    AEStronglyMeasurable (totalInterferenceRV const r₀ D μ T L)
        (totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L) ∧
      0 ≤ᵐ[totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L]
        totalInterferenceRV const r₀ D μ T L := by
  have := isFiniteMeasure_conditionalDistanceMeasure_of_pos
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)
  exact ⟨(integrable_totalInterferenceRV_tcp const hσ hr₀ hD hT lamP L).aestronglyMeasurable,
    ae_nonneg_totalInterferenceRV const (tcpOriginDistancePdf σ)
      (tcpConditionalDistancePdf σ) lamP hr₀ hD hT L⟩

/-- **Unconditional 3D TCP Eq. (20)**: exact conditional error probability in the
3D TCP model equals `conditionalErrorProbFromLaplace` at `totalInterferenceLaplace`. -/
theorem conditionalErrorProb_eq_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T pLL lam0 : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (hpLL : 0 ≤ pLL) (hlam0T : 0 ≤ lam0 * T) (L : ℕ) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) (j : Fin M) :
    ∫ ω, (receivedMoleculeLaw (Real.toNNReal
          (pLL * const.levels j + totalInterferenceRV const r₀ D μ T L ω + lam0 * T))).real
        {y : ℕ | thresholdDetector const th y ≠ const.levels j}
        ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L =
      conditionalErrorProbFromLaplace const pLL lam0 T th
        (totalInterferenceLaplace const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ D μ T L) j := by
  have := isProbabilityMeasure_totalInterferenceMeasure_tcp const hσ hr₀ lamP L
  obtain ⟨hmeas, hnn⟩ := totalInterferenceRV_meas_and_nn_tcp const lamP μ hσ hr₀ hD hT L
  rw [integral_detectorErrorProb_eq_conditionalErrorProbFromLaplace
    const hth hpLL hlam0T hmeas hnn j]
  let c : ℝ := pLL * const.levels j + lam0 * T
  have hev : (fun s ↦ Real.exp (-s * c) * ∫ ω,
    Real.exp (-s * totalInterferenceRV const r₀ D μ T L ω)
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
            (tcpConditionalDistancePdf σ) lamP r₀ L) =ᶠ[𝓝 (1 : ℝ)]
      fun s ↦ Real.exp (-s * c) * totalInterferenceLaplace const (tcpOriginDistancePdf σ)
        (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with s hs
    rw [laplace_totalInterferenceRV_tcp const hσ hlamP hr₀ hD hT L hs.le]
  rw [conditionalErrorProbFromLaplace_def, conditionalErrorProbFromLaplace_def]; dsimp only
  by_cases hj : j.1 + 1 < M
  · simp only [hj, ↓reduceDIte]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hev.iteratedDeriv_eq k]
  · simp only [hj, ↓reduceDIte]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hev.iteratedDeriv_eq k]

/-- **Unconditional 3D TCP Eq. (19)**: average symbol error probability in the
3D TCP model equals `averageErrorProb` at `totalInterferenceLaplace`. -/
theorem averageErrorProb_eq_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T pLL lam0 : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (hpLL : 0 ≤ pLL) (hlam0T : 0 ≤ lam0 * T) (L : ℕ) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) :
    (1 / (M : ℝ)) * ∑ j : Fin M,
        ∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * const.levels j + totalInterferenceRV const r₀ D μ T L ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels j}
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
            (tcpConditionalDistancePdf σ) lamP r₀ L =
      averageErrorProb const pLL lam0 T th
        (totalInterferenceLaplace const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ D μ T L) := by
  rw [averageErrorProb_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    conditionalErrorProb_eq_tcp const hσ hlamP hr₀ hD hT hpLL hlam0T L hth j

/-- **3D TCP Eq. (24) expansion**: expands `iteratedDeriv k` via
`iteratedDeriv_exp_mul_totalInterferenceLaplace_tcp` (wiring to Eqs. (25)–(27)). -/
theorem conditionalErrorProbFromLaplace_tcp_expansion {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (lamP pLL lam0 : ℝ) (L : ℕ) (th : Fin (M - 1) → ℕ) (j : Fin M) :
    conditionalErrorProbFromLaplace const pLL lam0 T th
        (totalInterferenceLaplace const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ D μ T L) j =
      let c := pLL * const.levels j + lam0 * T
      let lo := if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := j.2; omega⟩ else 0
      let term : ℕ → ℝ := fun k ↦ ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (Real.exp (-c) * ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal p.2,
          ((k.factorial : ℝ) / ((p.1.factorial : ℝ) * (q.1.factorial : ℝ) *
            (q.2.factorial : ℝ))) * (-c) ^ p.1 *
            iteratedDeriv q.1 (fun s : ℝ ↦
              intraClusterInterferenceLaplace const (tcpOriginDistancePdf σ) r₀ D μ T L s) 1 *
            iteratedDeriv q.2 (fun s : ℝ ↦ interClusterInterferenceLaplace const
              (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s) 1)
      if hj : j.1 + 1 < M then 1 - ∑ k ∈ Finset.Ico lo (th ⟨j.1, by omega⟩), term k
      else ∑ k ∈ Finset.range lo, term k := by
  rw [conditionalErrorProbFromLaplace_def]; dsimp only
  simp_rw [iteratedDeriv_exp_mul_totalInterferenceLaplace_tcp const hσ hr₀ hD hT lamP L]

end Papers.arxiv_2208_14213
