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

public import PaperLib.Analysis.SpecialFunctions.AlzerGammaInequality
public import Papers.arxiv_2208_14213.ErrorProbability

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 2: Closed-Form Alzer Error Probability Upper Bounds and Eq. (28) Repair

Formalizes Section V (Theorem 2, Eqs. (28)–(29)) and Appendix D of Azimi-Abarghouyi, Dhillon,
and Tassiulas (`arXiv:2208.14213v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization notes

See `Papers/arxiv_2208_14213/README.md` (`## Formalization Notes`): in Theorem 2 (,
Eq. (28), line 425; Appendix D, line 638), the subtracted term `1 - Q(th_j, Λ_j)` requires Alzer's
lower bound (exponent `1` rather than `η_j`); literal Eq. (28) fails on full 3D TCP parameters
(`theorem2_eq28_counterexample`, `theorem2_eq28_counterexample_interior`), while
`theorem2_upper_bound_repaired*` prove the sharp repaired inequality.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2208_14213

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

/-! ### 2. Theorem 2: Alzer-type closed-form upper bounds and Eq. (28) repair -/

/-- Alternating binomial Laplace sum `∑_{k=1}^n (-1)^{k+1} C(n, k) exp(-η c k) ℒ(η k)`
appearing in Theorem 2 (, , Eqs. (28)–(29)). -/
def alzerBinomialExpansion (n : ℕ) (η c : ℝ) (laplaceI : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) *
    Real.exp (-η * c * (k : ℝ)) * laplaceI (η * (k : ℝ))

/-- Unfolding lemma for `alzerBinomialExpansion`. -/
theorem alzerBinomialExpansion_def (n : ℕ) (η c : ℝ) (laplaceI : ℝ → ℝ) :
    alzerBinomialExpansion n η c laplaceI = ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) * Real.exp (-η * c * (k : ℝ)) *
        laplaceI (η * (k : ℝ)) := by rfl

/-- Pointwise binomial identity:
`1 - (1 - exp(-η * u))^n = ∑_{k=1}^n (-1)^{k+1} C(n, k) exp(-η * k * u)`. -/
theorem one_sub_one_sub_exp_pow_eq_binomial (n : ℕ) (η u : ℝ) :
    1 - (1 - Real.exp (-η * u)) ^ n =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k +
        1) * (n.choose k : ℝ) * Real.exp (-η * (k : ℝ) * u) := by
  have hbin := add_pow (-Real.exp (-η * u)) (1 : ℝ) n
  rw [neg_add_eq_sub] at hbin; simp only [one_pow, mul_one] at hbin
  rw [Finset.sum_range_succ'] at hbin
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hbin
  have hshift :
      (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) * Real.exp (-η * (k : ℝ) * u)) =
        -(∑ k ∈ Finset.range n, (-Real.exp (-η * u)) ^ (k + 1) * (n.choose (k + 1) : ℝ)) := by
    have hrange : Finset.Icc 1 n = (Finset.range n).image (fun k ↦ k + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hm1, hmn⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩
    rw [hrange, Finset.sum_image (fun a _ b _ h ↦ by omega), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp (-η * ((k + 1 : ℕ) : ℝ) * u) = (Real.exp (-η * u)) ^ (k + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hneg : (-Real.exp (-η * u)) ^ (k + 1) =
        (-1 : ℝ) ^ (k + 1) * (Real.exp (-η * u)) ^ (k + 1) := by rw [← mul_pow, neg_one_mul]
    rw [hexp, hneg, show (-1 : ℝ) ^ (k + 1 + 1) = -((-1 : ℝ) ^ (k + 1)) by ring]; ring
  linarith

/-- Literal Eq. (28) upper bound expression `ℙ_u(ℰ | X_{y₀} = x_j)` (`1 ≤ j ≤ M - 1`). -/
def conditionalErrorUpperBoundLiteral (thLo thHi : ℕ) (c : ℝ) (laplaceI : ℝ → ℝ) : ℝ :=
  1 - alzerBinomialExpansion thHi (Real.alzerScale thHi) c laplaceI +
    alzerBinomialExpansion thLo (Real.alzerScale thLo) c laplaceI

/-- Unfolding lemma for `conditionalErrorUpperBoundLiteral`. -/
theorem conditionalErrorUpperBoundLiteral_def (thLo thHi : ℕ) (c : ℝ) (laplaceI : ℝ → ℝ) :
    conditionalErrorUpperBoundLiteral thLo thHi c laplaceI =
      1 - alzerBinomialExpansion thHi (Real.alzerScale thHi) c laplaceI +
        alzerBinomialExpansion thLo (Real.alzerScale thLo) c laplaceI := by rfl

/-- Sharp repaired Eq. (28) upper bound expression using exponent `1` in the first sum and
`η_{j-1} = Real.alzerScale thLo` in the second sum. -/
def conditionalErrorUpperBoundRepaired (thLo thHi : ℕ) (c : ℝ) (laplaceI : ℝ → ℝ) : ℝ :=
  1 - alzerBinomialExpansion thHi 1 c laplaceI +
    alzerBinomialExpansion thLo (Real.alzerScale thLo) c laplaceI

/-- Unfolding lemma for `conditionalErrorUpperBoundRepaired`. -/
theorem conditionalErrorUpperBoundRepaired_def (thLo thHi : ℕ) (c : ℝ) (laplaceI : ℝ → ℝ) :
    conditionalErrorUpperBoundRepaired thLo thHi c laplaceI =
      1 - alzerBinomialExpansion thHi 1 c laplaceI +
        alzerBinomialExpansion thLo (Real.alzerScale thLo) c laplaceI := by rfl

/-- Eq. (29) upper bound expression `ℙ_u(ℰ | X_{y₀} = x_M)`. -/
def conditionalErrorUpperBoundTop (thLast : ℕ) (c : ℝ) (laplaceI : ℝ → ℝ) : ℝ :=
  alzerBinomialExpansion thLast (Real.alzerScale thLast) c laplaceI

/-- Unfolding lemma for `conditionalErrorUpperBoundTop`. -/
theorem conditionalErrorUpperBoundTop_def (thLast : ℕ) (c : ℝ) (laplaceI : ℝ → ℝ) :
    conditionalErrorUpperBoundTop thLast c laplaceI =
      alzerBinomialExpansion thLast (Real.alzerScale thLast) c laplaceI := by rfl

private lemma alzerBinomialExpansion_exp_eq (n : ℕ) (η c I : ℝ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) * Real.exp (-η * (k : ℝ) * (c +
      I))) =
      alzerBinomialExpansion n η c (fun s ↦ Real.exp (-s * I)) := by
  rw [alzerBinomialExpansion_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Real.exp (-η * (k : ℝ) * (c + I)) =
    Real.exp (-η * c * (k : ℝ)) * Real.exp (-(η * (k : ℝ)) * I) by
      rw [← Real.exp_add]; congr 1; ring]; ring

/-- **Theorem 2, Eq. (29)**: deterministic realization bound. -/
theorem theorem2_upper_bound_top (thLast : ℕ) {c I : ℝ} (hc : 0 ≤ c) (hI : 0 ≤ I) :
    (∑ k ∈ Finset.range thLast, Real.exp (-(c + I)) * (c + I) ^ k / (k.factorial : ℝ)) ≤
      conditionalErrorUpperBoundTop thLast c (fun s ↦ Real.exp (-s * I)) := by
  have h1 := Real.exp_mul_sum_div_factorial_le_one_sub_one_sub_exp_pow thLast (by linarith : 0 ≤
    c + I)
  rw [one_sub_one_sub_exp_pow_eq_binomial, alzerBinomialExpansion_exp_eq] at h1
  refine le_trans ?_ (h1.trans_eq (conditionalErrorUpperBoundTop_def ..).symm)
  rw [Finset.mul_sum]; exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- **Theorem 2, Repaired Eq. (28)**: deterministic realization bound with exponent `1` in the
first sum and `η_{j-1} = Real.alzerScale thLo` in the second sum. -/
theorem theorem2_upper_bound_repaired (thLo thHi : ℕ) {c I : ℝ} (hc : 0 ≤ c) (hI : 0 ≤ I) :
    1 - (∑ k ∈ Finset.range thHi, Real.exp (-(c + I)) * (c + I) ^ k / (k.factorial : ℝ)) +
        (∑ k ∈ Finset.range thLo, Real.exp (-(c + I)) * (c + I) ^ k / (k.factorial : ℝ)) ≤
      conditionalErrorUpperBoundRepaired thLo thHi c (fun s ↦ Real.exp (-s * I)) := by
  have hlo := Real.one_sub_one_sub_exp_pow_le_exp_mul_sum_div_factorial thHi (by linarith : 0 ≤
    c + I)
  have hhi := Real.exp_mul_sum_div_factorial_le_one_sub_one_sub_exp_pow thLo (by linarith : 0 ≤
    c + I)
  rw [show -(c + I) = -1 * (c + I) by ring, one_sub_one_sub_exp_pow_eq_binomial,
    alzerBinomialExpansion_exp_eq, neg_one_mul] at hlo
  rw [one_sub_one_sub_exp_pow_eq_binomial, alzerBinomialExpansion_exp_eq] at hhi
  have hfactor (N : ℕ) : (∑ k ∈ Finset.range N, Real.exp (-(c + I)) * (c +
    I) ^ k / (k.factorial : ℝ)) =
      Real.exp (-(c + I)) * ∑ k ∈ Finset.range N, (c + I) ^ k / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfactor thHi, hfactor thLo, conditionalErrorUpperBoundRepaired_def]; linarith

private lemma integrable_alzerTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Ω → ℝ} (hI_meas : AEStronglyMeasurable I P)
    (hI_nn : 0 ≤ᵐ[P] I) (n : ℕ) {η : ℝ} (hη : 0 ≤ η) (c : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ (-1 : ℝ) ^ (k + 1) * (n.choose k : ℝ) * Real.exp (-η * c * (k : ℝ)) *
      Real.exp (-(η * (k : ℝ)) * I ω)) P := by
  refine (Integrable.of_bound
    (Real.continuous_exp.comp_aestronglyMeasurable (hI_meas.const_mul _)) 1 ?_).const_mul _
  filter_upwards [hI_nn] with ω hω; dsimp at hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg hη (Nat.cast_nonneg k))) hω

/-- Expectation linearity of `alzerBinomialExpansion` for `I ≥ 0` and `η ≥ 0`. -/
theorem alzerBinomialExpansion_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → ℝ} (hI_meas : AEStronglyMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I)
    (n : ℕ) {η : ℝ} (hη : 0 ≤ η) (c : ℝ) :
    alzerBinomialExpansion n η c (fun s ↦ ∫ ω, Real.exp (-s * I ω) ∂P) =
      ∫ ω, alzerBinomialExpansion n η c (fun s ↦ Real.exp (-s * I ω)) ∂P := by
  simp only [alzerBinomialExpansion_def]
  rw [integral_finsetSum _ fun k _ ↦ integrable_alzerTerm hI_meas hI_nn n hη c k]
  exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm

private lemma integrable_alzerBinomialExpansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Ω → ℝ} (hI_meas : AEStronglyMeasurable I P)
    (hI_nn : 0 ≤ᵐ[P] I) (n : ℕ) {η : ℝ} (hη : 0 ≤ η) (c : ℝ) :
    Integrable (fun ω ↦ alzerBinomialExpansion n η c (fun s ↦ Real.exp (-s * I ω))) P := by
  simp only [alzerBinomialExpansion_def]
  exact integrable_finsetSum _ fun k _ ↦ integrable_alzerTerm hI_meas hI_nn n hη c k

/-- **Theorem 2, Eq. (29) integrated over `I ≥ 0`**. -/
theorem theorem2_upper_bound_top_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → ℝ} {M : ℕ} (const : ModulationConstellation M) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) {pLL lam0 T : ℝ} (hpLL : 0 ≤ pLL) (hlam0T : 0 ≤ lam0 * T)
    (hI_meas : AEStronglyMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I) {j : Fin M} (hj : ¬ j.1 + 1 < M) :
    ∫ ω, (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
        {y : ℕ | thresholdDetector const th y ≠ const.levels j} ∂P ≤
      conditionalErrorUpperBoundTop (th ⟨M - 2, by have := const.two_le; omega⟩)
        (pLL * const.levels j + lam0 * T) (fun s ↦ ∫ ω, Real.exp (-s * I ω) ∂P) := by
  let c : ℝ := pLL * const.levels j + lam0 * T
  have hc : 0 ≤ c := add_nonneg (mul_nonneg hpLL (const.nonneg j)) hlam0T
  let thLast : ℕ := th ⟨M - 2, by have := const.two_le; omega⟩
  have h0j : 0 < j.1 := by have := j.2; have := const.two_le; omega
  have hth_eq : th ⟨j.1 - 1, by have := const.two_le; omega⟩ = thLast := by
    congr 1; ext; dsimp; have := j.2; omega
  have hdet_ae :
      (fun ω ↦ (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels j}) =ᵐ[P]
        fun ω ↦ ∑ k ∈ Finset.range thLast, Real.exp (-(c + I ω)) * (c +
          I ω) ^ k / (k.factorial : ℝ) := by
    filter_upwards [hI_nn] with ω hω; dsimp at hω
    have hr : 0 ≤ pLL * const.levels j + I ω + lam0 * T := by
      have : 0 ≤ pLL * const.levels j := mul_nonneg hpLL (const.nonneg j); linarith
    rw [receivedMoleculeLaw_detectorErrorProb_eq const hth hr j]
    simp only [hj, ↓reduceDIte, h0j, hth_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show pLL * const.levels j + I ω + lam0 * T = c + I ω by dsimp [c]; ring]
  have hle_ae :
      (fun ω ↦ (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels j}) ≤ᵐ[P]
        fun ω ↦ conditionalErrorUpperBoundTop thLast c (fun s ↦ Real.exp (-s * I ω)) :=
    (hI_nn.and hdet_ae).mono fun ω ⟨hω, heq⟩ ↦ heq ▸ theorem2_upper_bound_top thLast hc hω
  refine (integral_mono_ae
    ((integrable_finsetSum _ fun k _ ↦ integrable_poissonTerm hI_meas hI_nn hc k).congr
      hdet_ae.symm)
    (by simp only [conditionalErrorUpperBoundTop_def]
        exact integrable_alzerBinomialExpansion hI_meas hI_nn thLast
          (Real.alzerScale_pos thLast).le c)
    hle_ae).trans_eq ?_
  simp only [conditionalErrorUpperBoundTop_def]
  exact (alzerBinomialExpansion_integral hI_meas hI_nn thLast
    (Real.alzerScale_pos thLast).le c).symm

/-- **Theorem 2, Repaired Eq. (28) integrated over `I ≥ 0`**: bounds the error probability for
`j.1 + 1 < M` by `conditionalErrorUpperBoundRepaired`. -/
theorem theorem2_upper_bound_repaired_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Ω → ℝ} {M : ℕ} (const : ModulationConstellation M) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) {pLL lam0 T : ℝ} (hpLL : 0 ≤ pLL) (hlam0T : 0 ≤ lam0 * T)
    (hI_meas : AEStronglyMeasurable I P) (hI_nn : 0 ≤ᵐ[P] I) {j : Fin M} (hj : j.1 + 1 < M) :
    ∫ ω, (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
        {y : ℕ | thresholdDetector const th y ≠ const.levels j} ∂P ≤
      conditionalErrorUpperBoundRepaired
        (if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := j.2; omega⟩ else 0)
        (th ⟨j.1, by omega⟩) (pLL * const.levels j + lam0 * T)
        (fun s ↦ ∫ ω, Real.exp (-s * I ω) ∂P) := by
  let c : ℝ := pLL * const.levels j + lam0 * T
  have hc : 0 ≤ c := add_nonneg (mul_nonneg hpLL (const.nonneg j)) hlam0T
  let thLo : ℕ := if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := j.2; omega⟩ else 0
  let thHi : ℕ := th ⟨j.1, by omega⟩
  have hlo_le : thLo ≤ thHi := by
    dsimp [thLo, thHi]; split_ifs with h0
    · exact hth (Fin.mk_le_mk.2 (Nat.sub_le _ _))
    · exact Nat.zero_le _
  have hdet_ae :
      (fun ω ↦ (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels j}) =ᵐ[P]
        fun ω ↦ 1 - (∑ k ∈ Finset.range thHi, Real.exp (-(c + I ω)) * (c +
          I ω) ^ k / (k.factorial : ℝ)) +
          (∑ k ∈ Finset.range thLo, Real.exp (-(c + I ω)) * (c + I ω) ^ k / (k.factorial : ℝ)) := by
    filter_upwards [hI_nn] with ω hω; dsimp at hω
    have hr : 0 ≤ pLL * const.levels j + I ω + lam0 * T := by
      have : 0 ≤ pLL * const.levels j := mul_nonneg hpLL (const.nonneg j); linarith
    rw [receivedMoleculeLaw_detectorErrorProb_eq const hth hr j]
    simp only [hj, ↓reduceDIte, show pLL * const.levels j + I ω + lam0 * T =
      c + I ω by dsimp [c]; ring]
    have hs := Finset.sum_range_add_sum_Ico
      (fun k ↦ Real.exp (-(c + I ω)) * (c + I ω) ^ k / (k.factorial : ℝ)) hlo_le
    change 1 - ∑ k ∈ Finset.Ico thLo thHi, _ = _; linarith
  have hle_ae :
      (fun ω ↦ (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels j}) ≤ᵐ[P]
        fun ω ↦ conditionalErrorUpperBoundRepaired thLo thHi c (fun s ↦ Real.exp (-s * I ω)) :=
    (hI_nn.and hdet_ae).mono fun ω ⟨hω, heq⟩ ↦ by
      dsimp only at heq ⊢
      rw [heq]
      exact theorem2_upper_bound_repaired thLo thHi hc hω
  have hint_lhs : Integrable (fun ω ↦ (receivedMoleculeLaw
      (Real.toNNReal (pLL * const.levels j + I ω + lam0 * T))).real
        {y : ℕ | thresholdDetector const th y ≠ const.levels j}) P :=
    (((integrable_const 1).sub (integrable_finsetSum _ fun k _ ↦
      integrable_poissonTerm hI_meas hI_nn hc k)).add
      (integrable_finsetSum _ fun k _ ↦ integrable_poissonTerm hI_meas hI_nn hc k)).congr
      hdet_ae.symm
  have hint_hi := integrable_alzerBinomialExpansion hI_meas hI_nn thHi zero_le_one c
  have hint_lo :=
    integrable_alzerBinomialExpansion hI_meas hI_nn thLo (Real.alzerScale_pos thLo).le c
  refine (integral_mono_ae hint_lhs (by
    simp only [conditionalErrorUpperBoundRepaired_def]
    exact ((integrable_const 1).sub hint_hi).add hint_lo) hle_ae).trans_eq ?_
  simp only [conditionalErrorUpperBoundRepaired_def]
  have hadd : (∫ ω, (1 - alzerBinomialExpansion thHi 1 c (fun s ↦ Real.exp (-s * I ω))) +
      alzerBinomialExpansion thLo (Real.alzerScale thLo) c (fun s ↦ Real.exp (-s * I ω)) ∂P) =
      (∫ ω, 1 - alzerBinomialExpansion thHi 1 c (fun s ↦ Real.exp (-s * I ω)) ∂P) +
      ∫ ω, alzerBinomialExpansion thLo (Real.alzerScale thLo) c
        (fun s ↦ Real.exp (-s * I ω)) ∂P := by
    simpa using integral_add ((integrable_const (1 : ℝ)).sub hint_hi) hint_lo
  have hsub : (∫ ω, (1 : ℝ) - alzerBinomialExpansion thHi 1 c (fun s ↦ Real.exp (-s * I ω)) ∂P) =
      1 - ∫ ω, alzerBinomialExpansion thHi 1 c (fun s ↦ Real.exp (-s * I ω)) ∂P := by
    simpa [integral_const, probReal_univ] using integral_sub (integrable_const (1 : ℝ)) hint_hi
  rw [hadd, hsub, ← alzerBinomialExpansion_integral hI_meas hI_nn thHi zero_le_one c,
    ← alzerBinomialExpansion_integral hI_meas hI_nn thLo (Real.alzerScale_pos thLo).le c]

private lemma alzerBinomialExpansion_tcp_eq {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (L n : ℕ) {η : ℝ} (hη : 0 ≤ η) (c : ℝ) :
    alzerBinomialExpansion n η c (fun s ↦ ∫ ω,
      Real.exp (-s * totalInterferenceRV const r₀ D μ T L ω)
        ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L) =
      alzerBinomialExpansion n η c (totalInterferenceLaplace const (tcpOriginDistancePdf σ)
        (tcpConditionalDistancePdf σ) lamP r₀ D μ T L) := by
  simp only [alzerBinomialExpansion_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [laplace_totalInterferenceRV_tcp const hσ hlamP hr₀ hD hT L
      (mul_nonneg hη (Nat.cast_nonneg k))]

/-- **Unconditional 3D TCP Theorem 2, Eq. (29)**: bounds the top-symbol
error probability in the 3D TCP model by `conditionalErrorUpperBoundTop`. -/
theorem theorem2_upper_bound_top_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T pLL lam0 : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (hpLL : 0 ≤ pLL) (hlam0T : 0 ≤ lam0 * T) (L : ℕ) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) {j : Fin M} (hj : ¬ j.1 + 1 < M) :
    ∫ ω, (receivedMoleculeLaw (Real.toNNReal
          (pLL * const.levels j + totalInterferenceRV const r₀ D μ T L ω + lam0 * T))).real
        {y : ℕ | thresholdDetector const th y ≠ const.levels j}
        ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L ≤
      conditionalErrorUpperBoundTop (th ⟨M - 2, by have := const.two_le; omega⟩)
        (pLL * const.levels j + lam0 * T)
        (totalInterferenceLaplace const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ D μ T L) := by
  have := isProbabilityMeasure_totalInterferenceMeasure_tcp const hσ hr₀ lamP L
  obtain ⟨hmeas, hnn⟩ := totalInterferenceRV_meas_and_nn_tcp const lamP μ hσ hr₀ hD hT L
  refine (theorem2_upper_bound_top_integral const hth hpLL hlam0T hmeas hnn hj).trans_eq ?_
  simp only [conditionalErrorUpperBoundTop_def]
  exact alzerBinomialExpansion_tcp_eq const hσ hlamP hr₀ hD hT L _ (Real.alzerScale_pos _).le _

/-- **Unconditional 3D TCP Theorem 2, Repaired Eq. (28)**: bounds the non-maximal symbol error
probability in the 3D TCP model by `conditionalErrorUpperBoundRepaired`. -/
theorem theorem2_upper_bound_repaired_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T pLL lam0 : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (hpLL : 0 ≤ pLL) (hlam0T : 0 ≤ lam0 * T) (L : ℕ) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) {j : Fin M} (hj : j.1 + 1 < M) :
    ∫ ω, (receivedMoleculeLaw (Real.toNNReal
          (pLL * const.levels j + totalInterferenceRV const r₀ D μ T L ω + lam0 * T))).real
        {y : ℕ | thresholdDetector const th y ≠ const.levels j}
        ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L ≤
      conditionalErrorUpperBoundRepaired
        (if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := j.2; omega⟩ else 0)
        (th ⟨j.1, by omega⟩) (pLL * const.levels j + lam0 * T)
        (totalInterferenceLaplace const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ D μ T L) := by
  have := isProbabilityMeasure_totalInterferenceMeasure_tcp const hσ hr₀ lamP L
  obtain ⟨hmeas, hnn⟩ := totalInterferenceRV_meas_and_nn_tcp const lamP μ hσ hr₀ hD hT L
  refine (theorem2_upper_bound_repaired_integral const hth hpLL hlam0T hmeas hnn hj).trans_eq ?_
  simp only [conditionalErrorUpperBoundRepaired_def]
  rw [alzerBinomialExpansion_tcp_eq const hσ hlamP hr₀ hD hT L _ zero_le_one _,
    alzerBinomialExpansion_tcp_eq const hσ hlamP hr₀ hD hT L _ (Real.alzerScale_pos _).le _]

private lemma literal_alzer_two_lt_exact :
    (1 - Real.exp (-((2 : ℝ) ^ (-(1 / 2 : ℝ))))) ^ 2 < 1 - 2 * Real.exp (-1) := by
  have hsqrt_pos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsqrt_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 71 / 100 := by nlinarith
  have hexp_ge : Real.exp (-(71 / 100 : ℝ)) ≤ Real.exp (-((2 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
    Real.exp_le_exp.2 (by linarith)
  have hb71 := Real.exp_bound (x := -(71 / 100 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  rw [abs_le, show (∑ m ∈ Finset.range 5, (-(71 / 100 : ℝ)) ^ m / (m.factorial : ℝ)) =
      1 - 71 / 100 + (71 / 100) ^ 2 / 2 - (71 / 100) ^ 3 / 6 + (71 / 100) ^ 4 / 24 by
    simp [Finset.sum_range_succ, Nat.factorial]; ring] at hb71
  have hb1 := Real.exp_bound (x := (-1 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  rw [abs_le, show (∑ m ∈ Finset.range 6, (-1 : ℝ) ^ m / (m.factorial : ℝ)) =
      1 - 1 + 1 / 2 - 1 / 6 + 1 / 24 - 1 / 120 by
    simp [Finset.sum_range_succ, Nat.factorial]; ring] at hb1
  norm_num at hb71 hb1
  have h1 : 0 ≤ 1 - Real.exp (-((2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
    linarith [Real.exp_le_one_iff.2 (by linarith : -((2 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 0)]
  have h2 : 1 - Real.exp (-((2 : ℝ) ^ (-(1 / 2 : ℝ)))) < 51 / 100 := by linarith [hb71.1]
  nlinarith [hb1.2]

private lemma singleCluster_E_I_and_laplace {M : ℕ} (const : ModulationConstellation M)
    (σ r₀ D μ T : ℝ) :
    expectedTotalInterference const (tcpOriginDistancePdf σ) (tcpConditionalDistancePdf σ)
      0 r₀ D μ T 1 = 0 ∧
      ∀ s : ℝ, totalInterferenceLaplace const (tcpOriginDistancePdf σ)
        (tcpConditionalDistancePdf σ) 0 r₀ D μ T 1 s = 1 :=
  ⟨by simp [expectedTotalInterference_def, expectedIntraClusterInterference_def,
      expectedInterClusterInterference_zero_intensity],
   fun _ ↦ by simp [totalInterferenceLaplace_def, intraClusterInterferenceLaplace_def,
      interClusterInterferenceLaplace_zero_intensity]⟩

private lemma pLL_div_two_lt_log_one_add {pLL : ℝ} (hpLL_pos : 0 < pLL) (hpLL_lt : pLL < 1) :
    pLL / 2 < Real.log (1 + pLL) := by
  set u : ℝ := pLL / 2
  have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos u) (by dsimp [u]; linarith), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-u)]
  have hinv_lt : (1 - u)⁻¹ < 1 + 2 * u := by
    rw [inv_lt_iff_one_lt_mul₀ (by dsimp [u]; linarith)]
    have hsq : (1 - u) * (1 + 2 * u) = 1 + u * (1 - 2 * u) := by ring
    nlinarith [show 0 < u from half_pos hpLL_pos, show u < 1 / 2 by dsimp [u]; linarith]
  rw [← Real.log_exp u]
  exact Real.log_lt_log (Real.exp_pos u) ((hexp_le.trans_lt hinv_lt).trans_eq (by dsimp [u]; ring))

private lemma alzerBinomialExpansion_two_one :
    alzerBinomialExpansion 2 (Real.alzerScale 2) 1 (fun _ ↦ 1) =
      1 - (1 - Real.exp (-((2 : ℝ) ^ (-(1 / 2 : ℝ))))) ^ 2 := by
  have hη₂ : Real.alzerScale 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.alzerScale_def]; norm_num
  rw [alzerBinomialExpansion_def, show Finset.Icc 1 2 =
    {1, 2} by decide, Finset.sum_pair (by decide),
    hη₂]
  norm_num [Nat.choose]
  rw [show Real.exp (-((2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2)) =
    (Real.exp (-((2 : ℝ) ^ (-(1 / 2 : ℝ))))) ^ 2 by
    rw [← Real.exp_nat_mul]; congr 1; ring]; ring

/-- **Full system-model counterexample to literal Eq. (28)**: on 3D TCP
parameters `r₀ = 5`, `D = 40`, `μ = 0.1`, `T = 0.5`, `σ = 20`, `L = 1`, `λ_p = 0`, `λ₀ = 2`,
`y₀ = (10, 0, 0)`, and ON/OFF constellation `{0, 1}`, literal Eq. (28) strictly underestimates the
true integrated error probability at `j = 0`. -/
theorem theorem2_eq28_counterexample :
    let y₀ := point3OfCoords 10 0 0
    let const := onOffConstellation (by norm_num : (0 : ℝ) < 1)
    let pLL := slotObservationProb 5 40 0.1 0.5 1 1 ‖y₀‖
    let E_I := expectedTotalInterference const (tcpOriginDistancePdf 20)
      (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1
    let th := detectorThresholds const pLL E_I 2 0.5
    th 0 = 2 ∧ E_I = 0 ∧
      (∀ s : ℝ, totalInterferenceLaplace const (tcpOriginDistancePdf 20)
        (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1 s = 1) ∧
      conditionalErrorUpperBoundLiteral 0 (th 0) (pLL * const.levels 0 + 2 * 0.5)
          (totalInterferenceLaplace const (tcpOriginDistancePdf 20)
            (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1) <
        ∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * const.levels 0 + totalInterferenceRV const 5 40 0.1 0.5 1 ω + 2 * 0.5))).real
            {y : ℕ | thresholdDetector const th y ≠ const.levels 0}
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf 20)
            (tcpConditionalDistancePdf 20) 0 5 1 := by
  intro y₀ const pLL E_I th
  have hy₀ : ‖y₀‖ = 10 := norm_point3OfCoords_fst (by norm_num)
  have hpLL_pos : 0 < pLL := by
    dsimp [pLL]; rw [hy₀]; exact slotObservationProb_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hpLL_lt : pLL < 1 := by
    dsimp [pLL]; rw [hy₀]
    exact slotObservationProb_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨hEI, hLap⟩ := singleCluster_E_I_and_laplace const 20 5 40 0.1 0.5
  have hEI' : E_I = 0 := hEI
  have hth0 : th 0 = 2 := by
    have hlog_pos : 0 < Real.log (1 + pLL) := Real.log_pos (by linarith)
    have hgt1 : 1 < pLL / Real.log (1 + pLL) := by
      simpa using (lt_div_log_lt (α₁ := (1 : ℝ)) (α₂ := 1 + pLL) one_pos (by linarith)).1
    have hlt2 : pLL / Real.log (1 + pLL) < 2 := by
      rw [div_lt_iff₀ hlog_pos]; linarith [pLL_div_two_lt_log_one_add hpLL_pos hpLL_lt]
    rw [show th 0 = Nat.ceil (pLL / Real.log (1 + pLL)) by
      dsimp [th]; rw [detectorThresholds_def, approxMlThreshold_def, hEI']
      simp [const]; congr 2; ring]
    exact (Nat.ceil_eq_iff (by norm_num : 2 ≠ 0)).2 ⟨by simpa using hgt1, by simpa using hlt2.le⟩
  have hc1 : pLL * const.levels 0 + 2 * 0.5 = 1 := by simp [const]; norm_num
  have hLit : conditionalErrorUpperBoundLiteral 0 (th 0) (pLL * const.levels 0 + 2 * 0.5)
      (totalInterferenceLaplace const (tcpOriginDistancePdf 20)
        (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1) =
      (1 - Real.exp (-((2 : ℝ) ^ (-(1 / 2 : ℝ))))) ^ 2 := by
    rw [conditionalErrorUpperBoundLiteral_def, hth0, hc1,
      show alzerBinomialExpansion 2 (Real.alzerScale 2) 1 (totalInterferenceLaplace const
          (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1) =
        alzerBinomialExpansion 2 (Real.alzerScale 2) 1 (fun _ ↦ 1) by
        simp only [alzerBinomialExpansion_def, hLap],
      alzerBinomialExpansion_two_one, alzerBinomialExpansion_def]
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero]; ring
  have hExact :
      ∫ ω, (receivedMoleculeLaw (Real.toNNReal
          (pLL * const.levels 0 + totalInterferenceRV const 5 40 0.1 0.5 1 ω + 2 * 0.5))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels 0}
        ∂totalInterferenceMeasure const (tcpOriginDistancePdf 20)
          (tcpConditionalDistancePdf 20) 0 5 1 = 1 - 2 * Real.exp (-1) := by
    have hth_mono : Monotone th := fun a b _ ↦ by fin_cases a; fin_cases b; rfl
    have hth0' : th ⟨0, by omega⟩ = 2 := hth0
    rw [conditionalErrorProb_eq_tcp const (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) hpLL_pos.le (by norm_num) 1 hth_mono 0, conditionalErrorProbFromLaplace_def]
    dsimp only
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Nat.zero_add, Nat.one_lt_ofNat, hc1]
    have hlap_eq : (fun s ↦ Real.exp (-s * 1) * totalInterferenceLaplace const
        (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1 s) =
        fun s ↦ Real.exp (-s * 1) := by ext s; rw [hLap s, mul_one]
    rw [hth0', hlap_eq, show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp_rw [poissonProb_eq_iteratedDeriv]; simp [Nat.factorial]; ring
  refine ⟨hth0, hEI, hLap, ?_⟩; rw [hLit, hExact]; exact literal_alzer_two_lt_exact

/-- **Full system-model counterexample to literal Eq. (28) at an interior symbol (`M = 3`,
`j = 1`)**: on 3D TCP parameters `r₀ = 5`, `D = 40`, `μ = 0.1`, `T = 0.5`, `σ = 20`, `L = 1`,
`λ_p = 0`, `λ₀ = 1`, `y₀ = (10, 0, 0)` and `{0, 1 / (2 pLL), 1 / pLL}`, BOTH thresholds are
positive (`th 0 = 1`, `th 1 = 2`), yet literal Eq. (28) still strictly underestimates the true
error. -/
theorem theorem2_eq28_counterexample_interior :
    let y₀ := point3OfCoords 10 0 0
    let pLL := slotObservationProb 5 40 0.1 0.5 1 1 ‖y₀‖
    have hpLL : 0 < pLL := by
      dsimp [pLL]; rw [norm_point3OfCoords_fst (by norm_num)]
      exact slotObservationProb_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let const : ModulationConstellation 3 :=
      { levels := ![0, 1 / (2 * pLL), 1 / pLL]
        two_le := by omega
        nonneg := fun i ↦ by
          fin_cases i
          · exact le_rfl
          · change (0 : ℝ) ≤ 1 / (2 * pLL); positivity
          · change (0 : ℝ) ≤ 1 / pLL; positivity
        strictMono := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first
            | exact absurd hij (by decide)
            | (change (0 : ℝ) < 1 / (2 * pLL); positivity)
            | (change (0 : ℝ) < 1 / pLL; positivity)
            | (change 1 / (2 * pLL) < 1 / pLL
               rw [div_lt_div_iff₀ (by positivity) hpLL]; nlinarith) }
    let E_I := expectedTotalInterference const (tcpOriginDistancePdf 20)
      (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1
    let th := detectorThresholds const pLL E_I 1 0.5
    0 < th 0 ∧ th 0 = 1 ∧ th 1 = 2 ∧ E_I = 0 ∧
      (∀ s : ℝ, totalInterferenceLaplace const (tcpOriginDistancePdf 20)
        (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1 s = 1) ∧
      conditionalErrorUpperBoundLiteral (th 0) (th 1) (pLL * const.levels 1 + 1 * 0.5)
          (totalInterferenceLaplace const (tcpOriginDistancePdf 20)
            (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1) <
        ∫ ω, (receivedMoleculeLaw (Real.toNNReal
            (pLL * const.levels 1 + totalInterferenceRV const 5 40 0.1 0.5 1 ω + 1 * 0.5))).real
            {y : ℕ | thresholdDetector const th y ≠ const.levels 1}
          ∂totalInterferenceMeasure const (tcpOriginDistancePdf 20)
            (tcpConditionalDistancePdf 20) 0 5 1 := by
  intro y₀ pLL hpLL const E_I th
  obtain ⟨hEI, hLap⟩ := singleCluster_E_I_and_laplace const 20 5 40 0.1 0.5
  have hEI' : E_I = 0 := hEI
  have hsq2 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hth0 : th 0 = 1 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp_lt : Real.exp (1 / 2) < 2 := by
      nlinarith [hsq2, Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    have hle1 : (1 / 2 : ℝ) / Real.log 2 ≤ 1 := (div_le_one hlog2_pos).2
      (by rw [← Real.log_exp (1 / 2)]; exact (Real.log_lt_log (Real.exp_pos _) hexp_lt).le)
    rw [show th 0 = Nat.ceil ((1 / 2 : ℝ) / Real.log 2) by
      dsimp [th]; rw [detectorThresholds_def, approxMlThreshold_def, hEI']
      simp only [Fin.val_zero, zero_add]
      have h0 : pLL * const.levels ⟨0, by omega⟩ + 0 + 1 * 0.5 = 1 / 2 := by simp [const]; norm_num
      have h1 : pLL * const.levels ⟨1, by omega⟩ + 0 + 1 * 0.5 = 1 := by
        simp [const]; field_simp [hpLL.ne']; norm_num
      rw [h0, h1]; norm_num]
    exact (Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)).2
      ⟨by simpa using div_pos (by norm_num : (0 : ℝ) < 1 / 2) hlog2_pos, by simpa using hle1⟩
  have hth1 : th 1 = 2 := by
    have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hexp_gt : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
      nlinarith [hsq2, Real.exp_one_gt_d9, Real.exp_pos (1 / 2)]
    have hlog32_lt : Real.log (3 / 2 : ℝ) < 1 / 2 := by
      calc Real.log (3 / 2 : ℝ) < Real.log (Real.exp (1 / 2)) :=
        Real.log_lt_log (by norm_num) hexp_gt
        _ = 1 / 2 := Real.log_exp _
    have hexp_q : Real.exp (1 / 4 : ℝ) < 3 / 2 := by
      have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra hge; push Not at hge
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hge 4, Real.exp_one_lt_d9]
    have hq_lt : (1 / 4 : ℝ) < Real.log (3 / 2 : ℝ) := by
      calc (1 / 4 : ℝ) = Real.log (Real.exp (1 / 4)) := (Real.log_exp _).symm
        _ < Real.log (3 / 2 : ℝ) := Real.log_lt_log (Real.exp_pos _) hexp_q
    have h1_lt : 1 < (1 / 2 : ℝ) / Real.log (3 / 2 : ℝ) := (one_lt_div hlog32_pos).2 hlog32_lt
    have h_lt2 : (1 / 2 : ℝ) / Real.log (3 / 2 : ℝ) < 2 := by rw [div_lt_iff₀ hlog32_pos]; linarith
    rw [show th 1 = Nat.ceil ((1 / 2 : ℝ) / Real.log (3 / 2 : ℝ)) by
      dsimp [th]; rw [detectorThresholds_def, approxMlThreshold_def, hEI']; simp only [Fin.val_one]
      have h1 : pLL * const.levels ⟨1, by omega⟩ + 0 + 1 * 0.5 = 1 := by
        simp [const]; field_simp [hpLL.ne']; norm_num
      have h2 : pLL * const.levels ⟨1 + 1, by omega⟩ + 0 + 1 * 0.5 = 3 / 2 := by
        simp [const]; field_simp [hpLL.ne']; norm_num
      rw [h1, h2]; norm_num]
    exact (Nat.ceil_eq_iff (by norm_num : 2 ≠ 0)).2 ⟨by simpa using h1_lt, by simpa using h_lt2.le⟩
  have hc1 : pLL * const.levels 1 + 1 * 0.5 = 1 := by
    simp [const]; field_simp [hpLL.ne']; norm_num
  have hLit : conditionalErrorUpperBoundLiteral (th 0) (th 1) (pLL * const.levels 1 + 1 * 0.5)
      (totalInterferenceLaplace const (tcpOriginDistancePdf 20)
        (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1) =
      (1 - Real.exp (-((2 : ℝ) ^ (-(1 / 2 : ℝ))))) ^ 2 + Real.exp (-1) := by
    rw [conditionalErrorUpperBoundLiteral_def, hth0, hth1, hc1,
      show alzerBinomialExpansion 2 (Real.alzerScale 2) 1 (totalInterferenceLaplace const
          (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1) =
        alzerBinomialExpansion 2 (Real.alzerScale 2) 1 (fun _ ↦ 1) by
        simp only [alzerBinomialExpansion_def, hLap],
      show alzerBinomialExpansion 1 (Real.alzerScale 1) 1 (totalInterferenceLaplace const
          (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1) =
            Real.exp (-1) by
        rw [alzerBinomialExpansion_def, Real.alzerScale_one, Finset.Icc_self,
          Finset.sum_singleton, hLap]; norm_num,
      alzerBinomialExpansion_two_one]; ring
  have hExact :
      ∫ ω, (receivedMoleculeLaw (Real.toNNReal
          (pLL * const.levels 1 + totalInterferenceRV const 5 40 0.1 0.5 1 ω + 1 * 0.5))).real
          {y : ℕ | thresholdDetector const th y ≠ const.levels 1}
        ∂totalInterferenceMeasure const (tcpOriginDistancePdf 20)
          (tcpConditionalDistancePdf 20) 0 5 1 = 1 - Real.exp (-1) := by
    have hth_mono : Monotone th := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · change th 0 ≤ th 1; rw [hth0, hth1]; decide
      · exact absurd hab (by decide)
      · exact le_rfl
    have hth0' : th ⟨0, by omega⟩ = 1 := hth0
    have hth1' : th ⟨1, by omega⟩ = 2 := hth1
    rw [conditionalErrorProb_eq_tcp const (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) hpLL.le (by norm_num) 1 hth_mono 1, conditionalErrorProbFromLaplace_def]
    dsimp only; simp only [Fin.val_one, Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self, hc1]
    rw [dite_eq_left (by omega : (1 : ℕ) + 1 < 3)]
    have hlap_eq : (fun s ↦ Real.exp (-s * 1) * totalInterferenceLaplace const
        (tcpOriginDistancePdf 20) (tcpConditionalDistancePdf 20) 0 5 40 0.1 0.5 1 s) =
        fun s ↦ Real.exp (-s * 1) := by ext s; rw [hLap s, mul_one]
    rw [hth0', hth1', hlap_eq, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
      poissonProb_eq_iteratedDeriv]
    simp [Nat.factorial]
  refine ⟨by rw [hth0]; exact Nat.one_pos, hth0, hth1, hEI, hLap, ?_⟩
  rw [hLit, hExact]; linarith [literal_alzer_two_lt_exact]


end Papers.arxiv_2208_14213
