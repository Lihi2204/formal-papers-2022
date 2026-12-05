module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Zaid Abdullah,
   Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, "Coverage Probability of STAR-RIS
   assisted Massive MIMO systems with Correlation and Phase Errors", arXiv:2205.15710 (v1),
   https://arxiv.org/abs/2205.15710v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15710.ChannelAndSNR
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf

import PaperLib.Analysis.SpecialFunctions.AlzerGammaInequality

/-!
# Alzer's Inequality, Coverage Probability (Proposition 2), and Protocol Dominance

This module formalizes the coverage probability analysis from Section III.B and Appendix B of
Anastasios Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis, Steven Kisseleff, and Ioannis
Krikidis, *"Coverage Probability of STAR-RIS assisted Massive MIMO systems with Correlation and
Phase Errors"* (`arXiv:2205.15710v1`):

1. **Alzer's two-sided incomplete Gamma inequality**: `Papers.arxiv_2205_15710.alzerEta` (`η = L
   (L!)^{-1/L}`),
   `Papers.arxiv_2205_15710.alzer_lower_bound`, `Papers.arxiv_2205_15710.alzer_upper_bound`, and
   `Papers.arxiv_2205_15710.alzer_gamma_tail_bounds`, establishing via
   `PaperLib.Analysis.SpecialFunctions.AlzerGammaInequality` that for every integer `L ≥ 1` and
   `x ≥ 0`,
   `(1 - e^{-(η/L) x})^L ≤ P(L, x) ≤ (1 - e^{-x})^L`.
2. **Unit-mean Gamma approximation and Proposition 2**:
   `Papers.arxiv_2205_15710.unitMeanGamma_mean`,
   `Papers.arxiv_2205_15710.unitMeanGamma_variance`,
   `Papers.arxiv_2205_15710.tendsto_unitMeanGamma_tail_of_gt`,
   `Papers.arxiv_2205_15710.tendsto_unitMeanGamma_tail_of_lt`,
   `Papers.arxiv_2205_15710.gamma_tail_eq_erlang_sum`,
   `Papers.arxiv_2205_15710.coverageApprox`,
   `Papers.arxiv_2205_15710.coverageApprox_eq_one_sub_pow`, and
   `Papers.arxiv_2205_15710.gamma_tail_le_coverageApprox`, proving the closed-form binomial
   expansion
   `P_c^k = ∑_{n=1}^L binom(L, n) (-1)^{n+1} exp(-n η T / γ_k) = 1 - (1 - exp(-η T / γ_k))^L`
   and its exact upper-bound relationship to `ℙ(g̃ > T / γ_k)` for `g̃ ~ Gamma(L, L)`.
3. **Monotonicity, phase invariance, and protocol hierarchy**:
   `Papers.arxiv_2205_15710.coverageApprox_strictMono_snr`,
   `Papers.arxiv_2205_15710.starRISCoverage`,
   `Papers.arxiv_2205_15710.starRISCoverage_eq_of_effectiveCorrelation_one`, and
   `Papers.arxiv_2205_15710.protocol_coverage_hierarchy` (`Conventional RIS ≤ MS ≤ ES`).

## Main declarations

* `Papers.arxiv_2205_15710.alzerEta`, `Papers.arxiv_2205_15710.alzer_lower_bound`,
  `Papers.arxiv_2205_15710.alzer_upper_bound`,
  `Papers.arxiv_2205_15710.alzer_gamma_tail_bounds`
* `Papers.arxiv_2205_15710.unitMeanGamma_mean`,
  `Papers.arxiv_2205_15710.unitMeanGamma_variance`,
  `Papers.arxiv_2205_15710.tendsto_unitMeanGamma_tail_of_gt`,
  `Papers.arxiv_2205_15710.tendsto_unitMeanGamma_tail_of_lt`
* `Papers.arxiv_2205_15710.coverageApprox`,
  `Papers.arxiv_2205_15710.coverageApprox_eq_one_sub_pow`,
  `Papers.arxiv_2205_15710.gamma_tail_le_coverageApprox`,
  `Papers.arxiv_2205_15710.gamma_tail_eq_erlang_sum`
* `Papers.arxiv_2205_15710.coverageApprox_strictMono_snr`,
  `Papers.arxiv_2205_15710.coverageApprox_nonneg`,
  `Papers.arxiv_2205_15710.coverageApprox_le_one`
* `Papers.arxiv_2205_15710.starRISCoverage`, `Papers.arxiv_2205_15710.totalStarRISCoverage`,
  `Papers.arxiv_2205_15710.starRISCoverage_eq_of_effectiveCorrelation_one`

## Source correspondence

* Section III.B (Eq. (9), Conventional RIS baseline): `coverageApprox`,
  `coverageApprox_eq_one_sub_pow`, `starRISCoverage`.
* Appendix B (Eqs. (21)–(23), unit-mean `Gamma(L, L)` dummy variable and Alzer's inequality):
  `unitMeanGamma_mean`, `unitMeanGamma_variance`, `tendsto_unitMeanGamma_tail_of_gt`,
  `tendsto_unitMeanGamma_tail_of_lt`, `alzer_lower_bound`, `alzer_upper_bound`,
  `alzer_gamma_tail_bounds`, `gamma_tail_le_coverageApprox`.
* Section IV (monotonicity in SNR, phase invariance at `m = 0` or `R = I_N`, ES vs. MS vs.
  Conventional RIS): `coverageApprox_strictMono_snr`,
  `starRISCoverage_eq_of_effectiveCorrelation_one`.

## Formalization Notes

* Eqs. (9) and (23) print `exp(-η T / γ_k)` without the summation index `n` in the exponent;
  `coverageApprox` uses the repaired exponent `-n η T / γ_k`, which matches Eq. (22)
  `1 - (1 - exp(-η T / γ_k))^L` as proved in `coverageApprox_eq_one_sub_pow`.
* Line 344 prints the `Gamma(L, 1/L)` PDF normalizing constant as `L^{-L} / Γ(L)` in place of
  `L^L / Γ(L)`; `unitMeanGamma_mean` and `gamma_tail_eq_erlang_sum` use
  `ProbabilityTheory.gammaMeasure L L` (shape `L`, rate `L`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology NNReal Matrix

namespace Papers.arxiv_2205_15710

/-! ### Section 1: Alzer's Constant `η = L (L!)^{-1/L}` and Two-Sided Bounds -/

/-- Alzer's scaling parameter `η = L (L!)^{-1/L}` from Proposition 2 (Eq. (9)) and Appendix B. -/
def alzerEta (L : ℕ) : ℝ :=
  (L : ℝ) * ((L.factorial : ℝ) ^ ((1 : ℝ) / L))⁻¹

lemma alzerEta_def (L : ℕ) :
    alzerEta L = (L : ℝ) * ((L.factorial : ℝ) ^ ((1 : ℝ) / L))⁻¹ := rfl

@[simp]
lemma alzerEta_one : alzerEta 1 = 1 := by
  simp [alzerEta]

lemma alzerEta_pos {L : ℕ} (hL : 1 ≤ L) : 0 < alzerEta L := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < L.factorial := Nat.cast_pos.mpr (Nat.factorial_pos L)
  exact mul_pos hL_pos (inv_pos.mpr (Real.rpow_pos_of_pos hfac_pos _))

lemma alzerEta_div_pos {L : ℕ} (hL : 1 ≤ L) : 0 < alzerEta L / L := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  exact div_pos (alzerEta_pos hL) hL_pos

lemma alzerEta_div_pow {L : ℕ} (hL : 1 ≤ L) :
    (alzerEta L / L) ^ L = (L.factorial : ℝ)⁻¹ := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : alzerEta L / L = ((L.factorial : ℝ) ^ ((1 : ℝ) / L))⁻¹ := by
    rw [alzerEta, mul_div_cancel_left₀ _ hL_ne]
  rw [hdiv, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel hL_ne, Real.rpow_one]

private lemma alzerEta_div_eq_alzerScale {L : ℕ} (hL : 1 ≤ L) :
    alzerEta L / L = Real.alzerScale L := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alzerEta_def, mul_div_cancel_left₀ _ hL_ne, Real.alzerScale_def,
    Real.rpow_neg (Nat.cast_nonneg _), one_div]

/-- **Alzer's upper bound**: `P(L, x) ≤ (1 - e^{-x})^L` for all `L ≥ 1` and `x ≥ 0`. -/
theorem alzer_upper_bound {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.regularizedGamma (L : ℝ) x ≤ (1 - Real.exp (-x)) ^ L := by
  rw [TauCeti.regularizedGamma_natCast (by omega) hx]
  linarith [Real.one_sub_one_sub_exp_pow_le_exp_mul_sum_div_factorial L hx]

/-- **Alzer's lower bound**: `(1 - e^{-(η/L) x})^L ≤ P(L, x)` for all `L ≥ 1` and `x ≥ 0`,
where `η = L (L!)^{-1/L}`. -/
theorem alzer_lower_bound {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    (1 - Real.exp (-(alzerEta L / L) * x)) ^ L ≤ TauCeti.regularizedGamma (L : ℝ) x := by
  rw [alzerEta_div_eq_alzerScale hL, TauCeti.regularizedGamma_natCast (by omega) hx]
  linarith [Real.exp_mul_sum_div_factorial_le_one_sub_one_sub_exp_pow L hx]

/-! ### Section 2: Unit-Mean `Gamma(L, L)` Tail and Proposition 2 -/

/-- Unit-mean property `𝔼[g̃] = 1` of the dummy random variable `g̃ ~ Gamma(L, L)` (Appendix B,
line 344). -/
theorem unitMeanGamma_mean {L : ℕ} (hL : 1 ≤ L) :
    (∫ x : ℝ, x ∂ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)) = 1 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  rw [TauCeti.Probability.integral_id_gammaMeasure hL_pos hL_pos, div_self hL_pos.ne']

/-- Variance `Var(g̃) = 1 / L` of `g̃ ~ Gamma(L, L)`, vanishing as `L → ∞`
(Appendix B, line 344). -/
theorem unitMeanGamma_variance {L : ℕ} (hL : 1 ≤ L) :
    ProbabilityTheory.variance id (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)) =
      1 / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  rw [TauCeti.Probability.variance_id_gammaMeasure hL_pos hL_pos]
  field_simp [hL_pos.ne']

private lemma unitMeanGamma_chebyshev {L : ℕ} (hL : 1 ≤ L) {c : ℝ} (hc : 0 < c) :
    (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real {x : ℝ | c ≤ |x - 1|} ≤
      (1 / (L : ℝ)) / c ^ 2 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hL_pos hL_pos
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (TauCeti.Probability.memLp_id_gammaMeasure hL_pos hL_pos) hc
  have hmean : (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ))[id] = 1 :=
    unitMeanGamma_mean hL
  rw [hmean, unitMeanGamma_variance hL] at hcheb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rwa [ENNReal.toReal_ofReal (div_nonneg (by positivity) (sq_nonneg c))] at hreal

/-- **Unit-mean `Gamma(L, L)` concentration above threshold (`T < γ`)** (Appendix B, Eq. (21),
line 344): as `L → ∞`, `ℙ(g̃ > T / γ) → 1` because `g̃ ~ Gamma(L, L)` concentrates at mean `1`
with variance `1 / L`. -/
theorem tendsto_unitMeanGamma_tail_of_gt {γ T : ℝ} (hT : 0 ≤ T) (h : T < γ) :
    Tendsto (fun L : ℕ ↦ (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real (Set.Ioi (T / γ)))
      atTop (𝓝 1) := by
  have hγ : 0 < γ := lt_of_le_of_lt hT h
  have hc : 0 < 1 - T / γ := sub_pos.mpr ((div_lt_one hγ).mpr h)
  have h0 : Tendsto (fun L : ℕ ↦ (1 / (L : ℝ)) / (1 - T / γ) ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_atTop_nhds_zero_nat.div_const ((1 - T / γ) ^ 2)
    rwa [zero_div] at h1
  have h_lim_lo : Tendsto (fun L : ℕ ↦ 1 - (1 / (L : ℝ)) / (1 - T / γ) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure hL_pos hL_pos
    have hsub : Set.Iic (T / γ) ⊆ {x : ℝ | 1 - T / γ ≤ |x - 1|} := by
      intro x hx
      simp only [Set.mem_Iic] at hx
      simp only [Set.mem_ofPred_eq]
      exact le_trans (by linarith) (neg_le_abs (x - 1))
    have hle : (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real (Set.Iic (T / γ)) ≤
        (1 / (L : ℝ)) / (1 - T / γ) ^ 2 :=
      (measureReal_mono hsub).trans (unitMeanGamma_chebyshev hL hc)
    have hcompl : (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real (Set.Ioi (T / γ)) =
        1 - (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real (Set.Iic (T / γ)) := by
      rw [← Set.compl_Iic, MeasureTheory.probReal_compl_eq_one_sub measurableSet_Iic]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure hL_pos hL_pos
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- **Unit-mean `Gamma(L, L)` concentration below threshold (`γ < T`)** (Appendix B, Eq. (21),
line 344): as `L → ∞`, `ℙ(g̃ > T / γ) → 0` because `g̃ ~ Gamma(L, L)` concentrates at mean `1`
with variance `1 / L`. -/
theorem tendsto_unitMeanGamma_tail_of_lt {γ T : ℝ} (hγ : 0 < γ) (h : γ < T) :
    Tendsto (fun L : ℕ ↦ (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real (Set.Ioi (T / γ)))
      atTop (𝓝 0) := by
  have hc : 0 < T / γ - 1 := sub_pos.mpr ((one_lt_div hγ).mpr h)
  have h_lim_hi : Tendsto (fun L : ℕ ↦ (1 / (L : ℝ)) / (T / γ - 1) ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_atTop_nhds_zero_nat.div_const ((T / γ - 1) ^ 2)
    rwa [zero_div] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim_hi ?_ ?_
  · filter_upwards with L
    exact measureReal_nonneg
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure hL_pos hL_pos
    have hsub : Set.Ioi (T / γ) ⊆ {x : ℝ | T / γ - 1 ≤ |x - 1|} := by
      intro x hx
      simp only [Set.mem_Ioi] at hx
      simp only [Set.mem_ofPred_eq]
      exact le_trans (by linarith) (le_abs_self (x - 1))
    exact (measureReal_mono hsub).trans (unitMeanGamma_chebyshev hL hc)

/-- Exact Erlang tail formula `ℙ(g̃ > T / γ) = e^{-L T / γ} ∑_{j=0}^{L-1} (L T / γ)^j / j!`
for `g̃ ~ Gamma(L, L)`, `L ≥ 1`, `γ > 0`, `T ≥ 0`. -/
theorem gamma_tail_eq_erlang_sum {L : ℕ} (hL : 1 ≤ L) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) :
    (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real (Set.Ioi (T / γ)) =
      Real.exp (-(L : ℝ) * (T / γ)) *
        ∑ j ∈ Finset.range L, ((L : ℝ) * (T / γ)) ^ j / (j.factorial : ℝ) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL_ne : L ≠ 0 := by omega
  have harg_nonneg : 0 ≤ (L : ℝ) * (T / γ) := mul_nonneg hL_pos.le (div_nonneg hT hγ.le)
  rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure hL_pos hL_pos,
    TauCeti.regularizedGamma_natCast hL_ne harg_nonneg, sub_sub_cancel, neg_mul]

/-- Alzer's two-sided sandwich on the unit-mean `Gamma(L, L)` tail `ℙ(g̃ > T / γ)` (Appendix B,
Eq. (22)):
`1 - (1 - e^{-L T / γ})^L ≤ ℙ(g̃ > T / γ) ≤ 1 - (1 - e^{-η T / γ})^L`. -/
theorem alzer_gamma_tail_bounds {L : ℕ} (hL : 1 ≤ L) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) :
    1 - (1 - Real.exp (-(L : ℝ) * T / γ)) ^ L ≤
        (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real (Set.Ioi (T / γ)) ∧
      (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real (Set.Ioi (T / γ)) ≤
        1 - (1 - Real.exp (-alzerEta L * T / γ)) ^ L := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have harg_nonneg : 0 ≤ (L : ℝ) * (T / γ) := mul_nonneg hL_pos.le (div_nonneg hT hγ.le)
  rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure hL_pos hL_pos]
  have hlo := alzer_lower_bound hL harg_nonneg
  have hhi := alzer_upper_bound hL harg_nonneg
  have harg1 : -(alzerEta L / L) * ((L : ℝ) * (T / γ)) = -alzerEta L * T / γ := by
    field_simp [hL_pos.ne']
  have harg2 : -((L : ℝ) * (T / γ)) = -(L : ℝ) * T / γ := by ring
  rw [harg1] at hlo
  rw [harg2] at hhi
  exact ⟨by linarith, by linarith⟩

/-- Closed-form coverage probability approximation from Proposition 2 (Eq. (9), repaired
exponent `-n η T / γ`):
`P_c^k(γ, T, L) = ∑_{n=1}^L binom(L, n) (-1)^{n+1} exp(-n η T / γ)`. -/
def coverageApprox (L : ℕ) (γ T : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 L,
    (Nat.choose L n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.exp (-(n : ℝ) * alzerEta L * T / γ)

lemma coverageApprox_def (L : ℕ) (γ T : ℝ) :
    coverageApprox L γ T =
      ∑ n ∈ Finset.Icc 1 L,
        (Nat.choose L n : ℝ) * (-1 : ℝ) ^ (n + 1) * Real.exp (-(n : ℝ) * alzerEta L * T / γ) := rfl

/-- **Proposition 2 (Eq. (9) / Eq. (23) binomial identity)**:
`∑_{n=1}^L binom(L, n) (-1)^{n+1} exp(-n η T / γ) = 1 - (1 - exp(-η T / γ))^L`. -/
theorem coverageApprox_eq_one_sub_pow (L : ℕ) (γ T : ℝ) :
    coverageApprox L γ T = 1 - (1 - Real.exp (-alzerEta L * T / γ)) ^ L := by
  let a : ℝ := Real.exp (-alzerEta L * T / γ)
  have hbinom := add_pow (-a) (1 : ℝ) L
  have hrange : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at hbinom
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbinom
  have hsum :
      (∑ x ∈ Finset.Icc 1 L, (-a) ^ x * (Nat.choose L x : ℝ)) =
        -(∑ n ∈ Finset.Icc 1 L,
          (Nat.choose L n : ℝ) * (-1 : ℝ) ^ (n + 1) *
            Real.exp (-(n : ℝ) * alzerEta L * T / γ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : a ^ n = Real.exp (-(n : ℝ) * alzerEta L * T / γ) := by
      dsimp [a]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [neg_pow, hexp, pow_succ]
    ring
  rw [hsum] at hbinom
  rw [coverageApprox]
  have hsub : -a + (1 : ℝ) = 1 - a := neg_add_eq_sub a 1
  rw [hsub] at hbinom
  linarith

/-- Proposition 2 upper-bounds the unit-mean `Gamma(L, L)` coverage integral:
`ℙ(g̃ > T / γ) ≤ coverageApprox L γ T` for `L ≥ 1`, `γ > 0`, `T ≥ 0`. -/
theorem gamma_tail_le_coverageApprox {L : ℕ} (hL : 1 ≤ L) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) :
    (ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)).real (Set.Ioi (T / γ)) ≤
      coverageApprox L γ T := by
  rw [coverageApprox_eq_one_sub_pow]
  exact (alzer_gamma_tail_bounds hL hγ hT).2

/-! ### Section 3: Monotonicity, Phase Invariance, and Protocol Dominance -/

/-- `coverageApprox L γ T` lies in `[0, 1]` whenever `γ > 0` and `T ≥ 0`. -/
theorem coverageApprox_nonneg (L : ℕ) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) :
    0 ≤ coverageApprox L γ T := by
  rw [coverageApprox_eq_one_sub_pow]
  have hexp_pos : 0 < Real.exp (-alzerEta L * T / γ) := Real.exp_pos _
  have hexp_le : Real.exp (-alzerEta L * T / γ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    rcases eq_or_lt_of_le (Nat.zero_le L) with rfl | hL
    · simp [alzerEta]
    · have hη : 0 ≤ alzerEta L := (alzerEta_pos (Nat.succ_le_of_lt hL)).le
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) hT)
        hγ.le
  have hpow : (1 - Real.exp (-alzerEta L * T / γ)) ^ L ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  linarith

theorem coverageApprox_le_one (L : ℕ) {γ T : ℝ} (hγ : 0 < γ) (hT : 0 ≤ T) :
    coverageApprox L γ T ≤ 1 := by
  rw [coverageApprox_eq_one_sub_pow]
  have hexp_pos : 0 < Real.exp (-alzerEta L * T / γ) := Real.exp_pos _
  have hexp_le : Real.exp (-alzerEta L * T / γ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    rcases eq_or_lt_of_le (Nat.zero_le L) with rfl | hL
    · simp [alzerEta]
    · have hη : 0 ≤ alzerEta L := (alzerEta_pos (Nat.succ_le_of_lt hL)).le
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) hT)
        hγ.le
  have hpow : 0 ≤ (1 - Real.exp (-alzerEta L * T / γ)) ^ L := pow_nonneg (by linarith) L
  linarith

/-- For fixed `L ≥ 1` and target threshold `T > 0`, `coverageApprox L γ T` is strictly increasing
in the downlink SNR `γ > 0` (Section IV). -/
theorem coverageApprox_strictMono_snr {L : ℕ} (hL : 1 ≤ L) {T : ℝ} (hT : 0 < T)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) :
    coverageApprox L γ₁ T < coverageApprox L γ₂ T := by
  rw [coverageApprox_eq_one_sub_pow, coverageApprox_eq_one_sub_pow]
  have hη : 0 < alzerEta L := alzerEta_pos hL
  have hγ₂ : 0 < γ₂ := lt_trans hγ₁ hγ
  have harg : -alzerEta L * T / γ₁ < -alzerEta L * T / γ₂ := by
    rw [div_lt_div_iff₀ hγ₁ hγ₂]
    nlinarith [mul_pos hη hT]
  have hexp_lt : Real.exp (-alzerEta L * T / γ₁) < Real.exp (-alzerEta L * T / γ₂) :=
    Real.exp_lt_exp.mpr harg
  have hexp₂_le : Real.exp (-alzerEta L * T / γ₂) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) hT.le) hγ₂.le
  have hbase_lt :
      1 - Real.exp (-alzerEta L * T / γ₂) < 1 - Real.exp (-alzerEta L * T / γ₁) := by
    linarith
  have hpow :
      (1 - Real.exp (-alzerEta L * T / γ₂)) ^ L < (1 - Real.exp (-alzerEta L * T / γ₁)) ^ L :=
    pow_lt_pow_left₀ hbase_lt (by linarith) (by omega)
  linarith

/-- Coverage probability `P_c^k` of UE `k` as a function of the system parameters and PBM `Φ_k`. -/
def starRISCoverage {M N : ℕ} (L : ℕ) (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ_k : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) : ℝ :=
  coverageApprox L (closedFormSNR (cascadedCovariance β_k G Φ_k R m) σ₀) T

lemma starRISCoverage_def {M N : ℕ} (L : ℕ) (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ_k : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) :
    starRISCoverage L β_k G Φ_k R m σ₀ T =
      coverageApprox L (closedFormSNR (cascadedCovariance β_k G Φ_k R m) σ₀) T := rfl

/-- Total STAR-RIS sum coverage probability `P_c^t + P_c^r` (Section III.C, line 219). -/
def totalStarRISCoverage {M N : ℕ} (L : ℕ) (β_t β_r : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (cfg : StarRISConfig N) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) : ℝ :=
  starRISCoverage L β_t G (cfg.pbm .transmit) R m σ₀ T +
    starRISCoverage L β_r G (cfg.pbm .reflect) R m σ₀ T

lemma totalStarRISCoverage_def {M N : ℕ} (L : ℕ) (β_t β_r : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (cfg : StarRISConfig N) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) :
    totalStarRISCoverage L β_t β_r G cfg R m σ₀ T =
      starRISCoverage L β_t G (cfg.pbm .transmit) R m σ₀ T +
        starRISCoverage L β_r G (cfg.pbm .reflect) R m σ₀ T := rfl

/-- Under uniform phase noise (`m = 0`) or independent Rayleigh fading (`R = I_N`), the coverage
probability `P_c^k` is completely independent of the RIS phase shifts `φ` (Section II.B & IV). -/
theorem starRISCoverage_eq_of_effectiveCorrelation_one {M N : ℕ} (L : ℕ) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n) (φ : Fin N → ℝ)
    {R : Matrix (Fin N) (Fin N) ℂ} {m : ℝ} (heff : effectiveCorrelation R m = 1) (σ₀ T : ℝ) :
    starRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T =
      coverageApprox L
        (closedFormSNR ((β_k : ℂ) • (G * Matrix.diagonal (fun n ↦ (β n : ℂ)) * Gᴴ)) σ₀) T := by
  rw [starRISCoverage, closedFormSNR_eq_of_effectiveCorrelation_one β_k G hβ φ heff σ₀]

/-- **Protocol Coverage Hierarchy (`Conventional RIS ≤ MS ≤ ES`)**: Because every Conventional RIS
configuration is a Mode Switching configuration and every Mode Switching configuration is an Energy
Splitting configuration, the achievable coverage of any Conventional RIS configuration is matched
by MS, and the achievable coverage of any MS configuration is matched by ES (Section II.A, III.B,
IV). -/
theorem protocol_coverage_hierarchy {M N : ℕ} (L : ℕ) (β_t β_r : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) :
    (∀ (S : Finset (Fin N)) (cfg : StarRISConfig N), cfg.IsConventionalRIS S →
      ∃ cfg_ms : StarRISConfig N, cfg_ms.IsFeasibleFor .modeSwitching ∧
        totalStarRISCoverage L β_t β_r G cfg_ms R m σ₀ T =
          totalStarRISCoverage L β_t β_r G cfg R m σ₀ T) ∧
    (∀ cfg_ms : StarRISConfig N, cfg_ms.IsFeasibleFor .modeSwitching →
      ∃ cfg_es : StarRISConfig N, cfg_es.IsFeasibleFor .energySplitting ∧
        totalStarRISCoverage L β_t β_r G cfg_es R m σ₀ T =
          totalStarRISCoverage L β_t β_r G cfg_ms R m σ₀ T) := by
  exact ⟨fun S cfg hconv ↦ ⟨cfg, hconv.isModeSwitching, rfl⟩,
    fun cfg_ms _ ↦ ⟨cfg_ms, trivial, rfl⟩⟩

end Papers.arxiv_2205_15710
