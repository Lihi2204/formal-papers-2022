module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Bounds for Optical WDM Channels with Peak Power
   Constraints", arXiv:2205.12193 (v1), https://arxiv.org/abs/2205.12193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12193.AchievabilityBound
public import Papers.arxiv_2205_12193.ConverseBound

/-!
# Two-Sided Capacity Bounds for Optical WDM Channels and TIN Comparison

This module combines the operational achievability proof from `AchievabilityBound` and the
genie-aided converse proof from `ConverseBound` to establish the main two-sided single-user
capacity theorem for multi-user peak-power-constrained
wavelength-division multiplexing (WDM) optical fiber interference channels, together with its
physical fiber specialization, `log₂ e` tightness bound, Section 3 asymptotic comparison against
treating interference as noise (TIN), and a non-degenerate `3`-user, memory-`5` physical fiber
witness, under standard Lean axioms.

## Main declarations

- **Operational lower bound and two-sided Theorem 1**:
  `wdmCapacityLowerBound_le_singleUserCapacity_of_pos_sigma`,
  `wdmCapacityLowerBound_le_singleUserCapacity`, `singleUserCapacity_bounds`,
  `forall_singleUserCapacity_bounds`, `singleUserCapacity_xpmCouplingFromFiber_bounds`,
  `forall_singleUserCapacity_xpmCouplingFromFiber_bounds`.
- **Tightness (`log₂ e` gap) and zero-XPM AWGN limit**:
  `wdmCapacityUpperBound_sub_lowerBound_le`, `singleUserCapacity_sub_lowerBound_le`,
  `wdmCapacityUpperBound_sub_singleUserCapacity_le`,
  `wdmCapacityLowerBound_eq_awgn_of_maxXPMPhaseSum_zero`,
  `wdmCapacityUpperBound_eq_awgn_of_maxXPMPhaseSum_zero`.
- **Section 3 comparison with treating interference as noise (TIN)**:
  `wdmTINRate`, `wdmTINRate_nonneg`, `wdmTINRate_equalPower_tendsto_zero`,
  `wdmCapacityLowerBound_equalPower_tendsto_atTop`,
  `eventually_wdmTINRate_lt_wdmCapacityLowerBound`,
  `eventually_wdmTINRate_lt_singleUserCapacity`,
  `wdmTINRate_equalPower_tendsto_zero_right`,
  `wdmCapacityLowerBound_equalPower_tendsto_zero_right`.
- **Physical `3`-user, memory-`5` dispersed-pulse witness**:
  `exists_threeUser_ssmf_twoSided_witness`.

## Source correspondence

In `SPPCom_2pages.tex`:
-  and  (Section 2, Theorem 1):
  `wdmCapacityLowerBound_le_singleUserCapacity`, `singleUserCapacity_bounds`,
  `forall_singleUserCapacity_bounds`, `singleUserCapacity_xpmCouplingFromFiber_bounds`,
  `wdmCapacityUpperBound_sub_lowerBound_le`.
- , , , and
  (Section 3): `wdmTINRate`, `wdmTINRate_equalPower_tendsto_zero`,
  `wdmCapacityLowerBound_equalPower_tendsto_atTop`,
  `eventually_wdmTINRate_lt_wdmCapacityLowerBound`,
  `eventually_wdmTINRate_lt_singleUserCapacity`,
  `wdmTINRate_equalPower_tendsto_zero_right`,
  `wdmCapacityLowerBound_equalPower_tendsto_zero_right`,
  `exists_threeUser_ssmf_twoSided_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_12193

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Main Two-Sided Single-User Capacity Theorem (`Theorem 1`) -/

section MainTheorem

/-- **Operational lower bound on single-user WDM capacity**: whenever `0 ≤ P w` for all users `w`
and `0 < σ k`, user `k`'s single-user capacity is bounded below by
`wdmCapacityLowerBound P σ M c k`. -/
theorem wdmCapacityLowerBound_le_singleUserCapacity_of_pos_sigma {K : ℕ}
    {P σ : Fin K → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    wdmCapacityLowerBound P σ M c k ≤ singleUserCapacity P σ M c k := by
  have hmem : Pi.single k (wdmCapacityLowerBound P σ M c k) ∈ capacityRegion P σ M c :=
    pi_single_wdmCapacityLowerBound_mem_capacityRegion hP hσk M c
  rw [singleUserCapacity_def]
  refine le_csSup (bddAbove_image_capacityRegion_of_pos_sigma hP hσk) ?_
  exact ⟨Pi.single k (wdmCapacityLowerBound P σ M c k), hmem, Pi.single_eq_same k _⟩

/-- Operational lower bound on `singleUserCapacity P σ M c k` when `0 ≤ P w` and `0 < σ v` for
all users. -/
theorem wdmCapacityLowerBound_le_singleUserCapacity {K : ℕ}
    {P σ : Fin K → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) (hσ : ∀ v : Fin K, 0 < σ v)
    (k : Fin K) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    wdmCapacityLowerBound P σ M c k ≤ singleUserCapacity P σ M c k :=
  wdmCapacityLowerBound_le_singleUserCapacity_of_pos_sigma hP (hσ k) M c

/-- **Theorem 1**: for a `K`-user finite-memory-`M`
WDM interference channel with peak power constraints `0 ≤ P w`, positive noise `0 < σ k`, and
uniformly signed XPM couplings `c k w m` on `[-M, M]`, user `k`'s single-user capacity satisfies
`wdmCapacityLowerBound P σ M c k ≤ singleUserCapacity P σ M c k ≤ wdmCapacityUpperBound P σ M c k`.
-/
theorem singleUserCapacity_bounds {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w)
    {k : Fin K} (hσk : 0 < σ k)
    (hc : (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), 0 ≤ c k w m) ∨
      (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≤ 0)) :
    wdmCapacityLowerBound P σ M c k ≤ singleUserCapacity P σ M c k ∧
      singleUserCapacity P σ M c k ≤ wdmCapacityUpperBound P σ M c k :=
  ⟨wdmCapacityLowerBound_le_singleUserCapacity_of_pos_sigma hP hσk M c,
    singleUserCapacity_le_wdmCapacityUpperBound hP hσk hc⟩

/-- Universal `∀ k : Fin K` version of **Theorem 1**: when XPM couplings have
uniform sign for every user `k : Fin K`, the two-sided capacity bounds hold simultaneously for
every user `k`. -/
theorem forall_singleUserCapacity_bounds {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w)
    (hσ : ∀ v : Fin K, 0 < σ v)
    (hc : ∀ k : Fin K, (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), 0 ≤ c k w m) ∨
      (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≤ 0)) :
    ∀ k : Fin K,
      wdmCapacityLowerBound P σ M c k ≤ singleUserCapacity P σ M c k ∧
        singleUserCapacity P σ M c k ≤ wdmCapacityUpperBound P σ M c k :=
  fun k ↦ singleUserCapacity_bounds hP (hσ k) (hc k)

/-- **Physical fiber specialization of Theorem 1**: for XPM coupling coefficients
`xpmCouplingFromFiber γ L α T g` derived from first-order regular perturbation along an optical
fiber span of length `L`, attenuation `α`, symbol period `T`, nonlinearity `γ`, and dispersed pulse
waveforms `g`, user `k`'s single-user capacity is sandwiched between `wdmCapacityLowerBound` and
`wdmCapacityUpperBound` for any `γ ∈ ℝ`. -/
theorem singleUserCapacity_xpmCouplingFromFiber_bounds {K : ℕ}
    {P σ : Fin K → ℝ} (M : ℕ) (γ L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ)
    (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k) :
    wdmCapacityLowerBound P σ M (xpmCouplingFromFiber γ L α T g) k ≤
        singleUserCapacity P σ M (xpmCouplingFromFiber γ L α T g) k ∧
      singleUserCapacity P σ M (xpmCouplingFromFiber γ L α T g) k ≤
        wdmCapacityUpperBound P σ M (xpmCouplingFromFiber γ L α T g) k :=
  ⟨wdmCapacityLowerBound_le_singleUserCapacity_of_pos_sigma hP hσk M _,
    singleUserCapacity_xpmCouplingFromFiber_le_wdmCapacityUpperBound M γ L α T g hP hσk⟩

/-- Universal `∀ k : Fin K` physical fiber specialization of **Theorem 1**. -/
theorem forall_singleUserCapacity_xpmCouplingFromFiber_bounds {K : ℕ}
    {P σ : Fin K → ℝ} (M : ℕ) (γ L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ)
    (hP : ∀ w : Fin K, 0 ≤ P w) (hσ : ∀ v : Fin K, 0 < σ v) :
    ∀ k : Fin K,
      wdmCapacityLowerBound P σ M (xpmCouplingFromFiber γ L α T g) k ≤
          singleUserCapacity P σ M (xpmCouplingFromFiber γ L α T g) k ∧
        singleUserCapacity P σ M (xpmCouplingFromFiber γ L α T g) k ≤
          wdmCapacityUpperBound P σ M (xpmCouplingFromFiber γ L α T g) k :=
  fun k ↦ singleUserCapacity_xpmCouplingFromFiber_bounds M γ L α T g hP (hσ k)

end MainTheorem

/-! ### Tightness (`log₂ e` Gap) and Zero-XPM Single-User AWGN Limit -/

section TightnessAndLimits

/-- **Constant-gap tightness of Theorem 1**: for `0 ≤ P k` and `0 < σ k`, the additive gap between
`wdmCapacityUpperBound` and `wdmCapacityLowerBound` is at most `log₂ e = (ln 2)⁻¹` bits/symbol. -/
theorem wdmCapacityUpperBound_sub_lowerBound_le {K : ℕ} {P σ : Fin K → ℝ}
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hPk : 0 ≤ P k) (hσk : 0 < σ k) :
    wdmCapacityUpperBound P σ M c k - wdmCapacityLowerBound P σ M c k ≤
      Real.logb 2 (Real.exp 1) := by
  rw [wdmCapacityUpperBound_def, wdmCapacityLowerBound_def]
  set S : ℝ := P k / (2 * (σ k) ^ 2) * (1 + (maxXPMPhaseSum P M c k) ^ 2)
  have hS_nn : 0 ≤ S := mul_nonneg (div_nonneg hPk (by positivity)) (by positivity)
  have hlow_eq : P k / (2 * (σ k) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P M c k) ^ 2) =
      S / Real.exp 1 := by dsimp only [S]; ring
  rw [hlow_eq]
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1 : 0 < 1 + S / Real.exp 1 := by positivity
  have h2 : 1 + S ≤ Real.exp 1 * (1 + S / Real.exp 1) := by
    have hmul : Real.exp 1 * (1 + S / Real.exp 1) = Real.exp 1 + S := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ he_pos.ne']
    linarith [Real.one_le_exp zero_le_one]
  calc Real.logb 2 (1 + S) - Real.logb 2 (1 + S / Real.exp 1)
    _ ≤ Real.logb 2 (Real.exp 1 * (1 + S / Real.exp 1)) - Real.logb 2 (1 + S / Real.exp 1) :=
        sub_le_sub_right (Real.logb_le_logb_of_le one_lt_two (by positivity) h2) _
    _ = Real.logb 2 (Real.exp 1) := by
        rw [Real.logb_mul he_pos.ne' h1.ne', add_sub_cancel_right]

/-- The single-user capacity exceeds `wdmCapacityLowerBound` by at most `log₂ e` bits/symbol. -/
theorem singleUserCapacity_sub_lowerBound_le {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w)
    {k : Fin K} (hσk : 0 < σ k)
    (hc : (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), 0 ≤ c k w m) ∨
      (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≤ 0)) :
    singleUserCapacity P σ M c k - wdmCapacityLowerBound P σ M c k ≤
      Real.logb 2 (Real.exp 1) := by
  linarith [singleUserCapacity_le_wdmCapacityUpperBound hP hσk hc,
    wdmCapacityUpperBound_sub_lowerBound_le M c (hP k) hσk]

/-- `wdmCapacityUpperBound` exceeds `singleUserCapacity` by at most `log₂ e` bits/symbol. -/
theorem wdmCapacityUpperBound_sub_singleUserCapacity_le {K : ℕ} {P σ : Fin K → ℝ}
    (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    wdmCapacityUpperBound P σ M c k - singleUserCapacity P σ M c k ≤
      Real.logb 2 (Real.exp 1) := by
  linarith [wdmCapacityLowerBound_le_singleUserCapacity_of_pos_sigma hP hσk M c,
    wdmCapacityUpperBound_sub_lowerBound_le M c (hP k) hσk]

/-- When `maxXPMPhaseSum P M c k = 0` (no inter-channel XPM coupling), `wdmCapacityLowerBound`
reduces to the peak-power complex AWGN lower bound `log₂(1 + P k / (2 σ k ^ 2 e))`. -/
theorem wdmCapacityLowerBound_eq_awgn_of_maxXPMPhaseSum_zero {K : ℕ} {P σ : Fin K → ℝ}
    {M : ℕ} {c : Fin K → Fin K → ℤ → ℝ} {k : Fin K} (h0 : maxXPMPhaseSum P M c k = 0) :
    wdmCapacityLowerBound P σ M c k = Real.logb 2 (1 + P k / (2 * (σ k) ^ 2 * Real.exp 1)) := by
  rw [wdmCapacityLowerBound_def, h0]; ring_nf

/-- When `maxXPMPhaseSum P M c k = 0`, `wdmCapacityUpperBound` reduces to the Shannon–AWGN upper
bound `log₂(1 + P k / (2 σ k ^ 2))`. -/
theorem wdmCapacityUpperBound_eq_awgn_of_maxXPMPhaseSum_zero {K : ℕ} {P σ : Fin K → ℝ}
    {M : ℕ} {c : Fin K → Fin K → ℤ → ℝ} {k : Fin K} (h0 : maxXPMPhaseSum P M c k = 0) :
    wdmCapacityUpperBound P σ M c k = Real.logb 2 (1 + P k / (2 * (σ k) ^ 2)) := by
  rw [wdmCapacityUpperBound_def, h0]; ring_nf

end TightnessAndLimits

/-! ### Section 3: Comparison with Treating Interference as Noise (TIN) -/

section TINComparison

/-- Analytical lower bound achieved by treating the inter-channel XPM distortion term
`j X_k[i] ∑_m ∑_{w ≠ k} c_{k,w}^m |X_w[i-m]|^2` as uncorrelated additive Gaussian noise of
variance proportional to `η k * P k * ∑_{w ≠ k} P_w ^ 2` (Section 3, Fig. 2 and Fig. 3). -/
def wdmTINRate {K : ℕ} (P σ η : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + P k / (2 * (σ k) ^ 2 + η k * P k * ∑ w ∈ Finset.univ.erase k, (P w) ^ 2))
theorem wdmTINRate_def {K : ℕ} (P σ η : Fin K → ℝ) (k : Fin K) :
    wdmTINRate P σ η k =
      Real.logb 2 (1 + P k / (2 * (σ k) ^ 2 + η k * P k * ∑ w ∈ Finset.univ.erase k, (P w) ^ 2)) :=
  by rfl

/-- For nonnegative peak powers `0 ≤ P w` and nonnegative NLI variance factor `0 ≤ η k`, the TIN
rate expression is nonnegative. -/
theorem wdmTINRate_nonneg {K : ℕ} {P σ η : Fin K → ℝ}
    (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hηk : 0 ≤ η k) :
    0 ≤ wdmTINRate P σ η k := by
  rw [wdmTINRate_def]
  refine Real.logb_nonneg one_lt_two ?_
  have hsum : 0 ≤ ∑ w ∈ Finset.univ.erase k, (P w) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden : 0 ≤ 2 * (σ k) ^ 2 + η k * P k * ∑ w ∈ Finset.univ.erase k, (P w) ^ 2 := by
    have : 0 ≤ η k * P k * ∑ w ∈ Finset.univ.erase k, (P w) ^ 2 :=
      mul_nonneg (mul_nonneg hηk (hP k)) hsum
    positivity
  have hfrac : 0 ≤ P k / (2 * (σ k) ^ 2 + η k * P k * ∑ w ∈ Finset.univ.erase k, (P w) ^ 2) :=
    div_nonneg (hP k) hden
  linarith

/-- **High-power roll-off of TIN (`P → +∞`)**: in the equal-power regime `P_w = P` with `2 ≤ K`
and strictly positive NLI variance coefficient `0 < η k`, `wdmTINRate (fun _ ↦ P) σ η k` tends to
`0` as `P → +∞` because the cubic XPM variance `η k * (K - 1) * P ^ 3` dominates the signal power
`P`. -/
theorem wdmTINRate_equalPower_tendsto_zero {K : ℕ} (hK : 2 ≤ K) (σ η : Fin K → ℝ)
    {k : Fin K} (hηk : 0 < η k) :
    Filter.Tendsto (fun P : ℝ ↦ wdmTINRate (fun _ : Fin K ↦ P) σ η k)
      Filter.atTop (nhds 0) := by
  let κ : ℝ := η k * ((K - 1 : ℕ) : ℝ)
  have hκ_pos : 0 < κ := by
    have : 0 < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos hηk this
  have hsnr_tendsto : Filter.Tendsto
      (fun P : ℝ ↦ P / (2 * (σ k) ^ 2 + η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2))
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun P : ℝ ↦ (1 / κ) * (P⁻¹) ^ 2) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 1 / κ)).mul
        (tendsto_inv_atTop_zero.pow 2)
    refine squeeze_zero' ?_ ?_ hbase
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
      have hsum : 0 ≤ ∑ _w ∈ Finset.univ.erase k, P ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg P
      have hden : 0 ≤ 2 * (σ k) ^ 2 + η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2 := by
        have : 0 ≤ η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2 :=
          mul_nonneg (mul_nonneg hηk.le hP.le) hsum
        positivity
      exact div_nonneg hP.le hden
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
      have hcard : (Finset.univ.erase k).card = K - 1 := by simp
      have hsum_eq : ∑ _w ∈ Finset.univ.erase k, P ^ 2 = ((K - 1 : ℕ) : ℝ) * P ^ 2 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      have hden_ge : κ * P ^ 3 ≤
          2 * (σ k) ^ 2 + η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2 := by
        rw [hsum_eq]
        have heq : κ * P ^ 3 = η k * P * (((K - 1 : ℕ) : ℝ) * P ^ 2) := by
          dsimp only [κ]; ring
        linarith [sq_nonneg (σ k)]
      have hκP3 : 0 < κ * P ^ 3 := by positivity
      calc P / (2 * (σ k) ^ 2 + η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2)
        _ ≤ P / (κ * P ^ 3) := div_le_div_of_nonneg_left hP.le hκP3 hden_ge
        _ = (1 / κ) * (P⁻¹) ^ 2 := by
            have hP_ne : P ≠ 0 := hP.ne'
            have hκ_ne : κ ≠ 0 := hκ_pos.ne'
            field_simp [hP_ne, hκ_ne]
  have hlog : Filter.Tendsto
      (fun P : ℝ ↦ Real.logb 2
        (1 + P / (2 * (σ k) ^ 2 + η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2)))
      Filter.atTop (nhds (Real.logb 2 (1 + 0))) :=
    ((continuous_const.add continuous_id).continuousAt.tendsto.comp hsnr_tendsto).logb
      (by norm_num)
  simpa only [wdmTINRate_def, add_zero, Real.logb_one] using hlog

/-- **High-power unbounded growth of Theorem 1 lower bound (`P → +∞`)**: for `0 < σ k` and any
real XPM coupling array `c`, `wdmCapacityLowerBound (fun _ ↦ P) σ M c k` diverges to `+∞` as
`P → +∞`. -/
theorem wdmCapacityLowerBound_equalPower_tendsto_atTop {K : ℕ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hσk : 0 < σ k) :
    Filter.Tendsto (fun P : ℝ ↦ wdmCapacityLowerBound (fun _ : Fin K ↦ P) σ M c k)
      Filter.atTop Filter.atTop := by
  have harg_atTop : Filter.Tendsto
      (fun P : ℝ ↦ 1 + P / (2 * (σ k) ^ 2 * Real.exp 1) *
        (1 + (maxXPMPhaseSum (fun _ : Fin K ↦ P) M c k) ^ 2))
      Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun P : ℝ ↦ (1 / (2 * (σ k) ^ 2 * Real.exp 1)) * P)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
    refine tendsto_atTop_mono' Filter.atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with P hP
    have hsq_nn : 0 ≤ (maxXPMPhaseSum (fun _ : Fin K ↦ P) M c k) ^ 2 := sq_nonneg _
    have hmul_ge : P / (2 * (σ k) ^ 2 * Real.exp 1) * 1 ≤
        P / (2 * (σ k) ^ 2 * Real.exp 1) *
          (1 + (maxXPMPhaseSum (fun _ : Fin K ↦ P) M c k) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hP (by positivity))
    have hlin_eq : (1 / (2 * (σ k) ^ 2 * Real.exp 1)) * P =
        P / (2 * (σ k) ^ 2 * Real.exp 1) * 1 := by ring
    linarith
  have hlog_atTop : Filter.Tendsto
      (fun x : ℝ ↦ Real.logb 2 x) Filter.atTop Filter.atTop := by
    simp_rw [Real.logb]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos one_lt_two) Real.tendsto_log_atTop
  simpa only [wdmCapacityLowerBound_def, Function.comp_def] using hlog_atTop.comp harg_atTop

/-- **Section 3 main qualitative comparison (Fig. 2 and Fig. 3)**: for `2 ≤ K`, `0 < σ k`, and
`0 < η k`, the Theorem 1 lower bound strictly exceeds the TIN rate for all sufficiently large
equal peak powers `P`. -/
theorem eventually_wdmTINRate_lt_wdmCapacityLowerBound {K : ℕ} (hK : 2 ≤ K)
    (σ η : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K}
    (hσk : 0 < σ k) (hηk : 0 < η k) :
    ∀ᶠ P : ℝ in Filter.atTop,
      wdmTINRate (fun _ : Fin K ↦ P) σ η k <
        wdmCapacityLowerBound (fun _ : Fin K ↦ P) σ M c k := by
  have htin :=
    (wdmTINRate_equalPower_tendsto_zero hK σ η hηk).eventually (eventually_lt_nhds zero_lt_one)
  have hlow := (wdmCapacityLowerBound_equalPower_tendsto_atTop σ M c hσk).eventually
    (eventually_gt_atTop (1 : ℝ))
  filter_upwards [htin, hlow] with P h1 h2
  linarith

/-- Consequently, `singleUserCapacity` strictly exceeds `wdmTINRate` for all sufficiently large
equal peak power `P`. -/
theorem eventually_wdmTINRate_lt_singleUserCapacity {K : ℕ} (hK : 2 ≤ K)
    (σ η : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K}
    (hσk : 0 < σ k) (hηk : 0 < η k) :
    ∀ᶠ P : ℝ in Filter.atTop,
      wdmTINRate (fun _ : Fin K ↦ P) σ η k <
        singleUserCapacity (fun _ : Fin K ↦ P) σ M c k := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_wdmTINRate_lt_wdmCapacityLowerBound hK σ η M c hσk hηk] with P hP hlt
  exact hlt.trans_le
    (wdmCapacityLowerBound_le_singleUserCapacity_of_pos_sigma (fun _ ↦ hP.le) hσk M c)

/-- **Low-power vanishing of TIN (`P → 0⁺`)**: as `P → 0⁺`, `wdmTINRate (fun _ ↦ P) σ η k → 0`.
-/
theorem wdmTINRate_equalPower_tendsto_zero_right {K : ℕ} (σ η : Fin K → ℝ)
    {k : Fin K} (hσk : 0 < σ k) :
    Filter.Tendsto (fun P : ℝ ↦ wdmTINRate (fun _ : Fin K ↦ P) σ η k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hden_lim : Filter.Tendsto
      (fun P : ℝ ↦ 2 * (σ k) ^ 2 + η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (σ k) ^ 2)) := by
    have hcont : Continuous
        (fun P : ℝ ↦ 2 * (σ k) ^ 2 + η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2) := by
      fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hfrac_lim : Filter.Tendsto
      (fun P : ℝ ↦ P / (2 * (σ k) ^ 2 + η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / (2 * (σ k) ^ 2))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div hden_lim (by positivity)
  have hlog : Filter.Tendsto
      (fun P : ℝ ↦ Real.logb 2
        (1 + P / (2 * (σ k) ^ 2 + η k * P * ∑ _w ∈ Finset.univ.erase k, P ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.logb 2 (1 + 0 / (2 * (σ k) ^ 2)))) :=
    ((continuous_const.add continuous_id).continuousAt.tendsto.comp hfrac_lim).logb
      (by norm_num)
  simpa only [wdmTINRate_def, zero_div, add_zero, Real.logb_one] using hlog

/-- **Low-power vanishing of Theorem 1 lower bound (`P → 0⁺`)**: as `P → 0⁺`,
`wdmCapacityLowerBound (fun _ ↦ P) σ M c k → 0`, matching the low-power convergence with TIN
observed in Section 3 (`P_1 < -6` dBm in Fig. 2). -/
theorem wdmCapacityLowerBound_equalPower_tendsto_zero_right {K : ℕ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    Filter.Tendsto (fun P : ℝ ↦ wdmCapacityLowerBound (fun _ : Fin K ↦ P) σ M c k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : Continuous
      (fun P : ℝ ↦ 1 + P / (2 * (σ k) ^ 2 * Real.exp 1) *
        (1 + (maxXPMPhaseSum (fun _ : Fin K ↦ P) M c k) ^ 2)) := by
    simp_rw [maxXPMPhaseSum_def]
    fun_prop
  have harg_lim : Filter.Tendsto
      (fun P : ℝ ↦ 1 + P / (2 * (σ k) ^ 2 * Real.exp 1) *
        (1 + (maxXPMPhaseSum (fun _ : Fin K ↦ P) M c k) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlog : Filter.Tendsto
      (fun P : ℝ ↦ Real.logb 2
        (1 + P / (2 * (σ k) ^ 2 * Real.exp 1) *
          (1 + (maxXPMPhaseSum (fun _ : Fin K ↦ P) M c k) ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.logb 2 1)) :=
    harg_lim.logb (by norm_num)
  simpa only [wdmCapacityLowerBound_def, Real.logb_one] using hlog

end TINComparison

/-! ### Non-Degenerate Physical 3-User, Memory-5 Fiber Witness -/

section PhysicalWitness

/-- **Non-degenerate physical `3`-user, memory-`5` SSMF witness**: constructs an explicit `3`-user,
memory-`5` optical fiber link with `L = 250` km, `γ = 6 / 5` `W⁻¹ km⁻¹`, `α = 1 / 20` `km⁻¹`,
symbol period `T = 1`, and frequency-separation-dependent rectangular pulse envelopes `g w z τ`,
verifying jointly that:
1. the physical XPM coupling `xpmCouplingFromFiber γ L α T g 0 1 0` is strictly positive;
2. `wdmCapacityLowerBound` is strictly positive;
3. the two-sided Theorem 1 inequalities `wdmCapacityLowerBound ≤ singleUserCapacity ≤
   wdmCapacityUpperBound` hold; and
4. `capacityRegion` is compact and `singleUserCapacity` attains its maximum on `capacityRegion`.
-/
theorem exists_threeUser_ssmf_twoSided_witness :
    ∃ (P σ : Fin 3 → ℝ) (γ L α T : ℝ) (g : Fin 3 → ℝ → ℝ → ℂ),
      (∀ w : Fin 3, 0 < P w) ∧ (∀ v : Fin 3, 0 < σ v) ∧
      0 < γ ∧ 0 < L ∧ 0 < α ∧ 0 < T ∧
      0 < xpmCouplingFromFiber γ L α T g 0 1 0 ∧
      0 < wdmCapacityLowerBound P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ∧
      wdmCapacityLowerBound P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ≤
        singleUserCapacity P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ∧
      singleUserCapacity P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ≤
        wdmCapacityUpperBound P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ∧
      IsCompact (capacityRegion P σ 5 (xpmCouplingFromFiber γ L α T g)) ∧
      IsGreatest
        ((fun R : Fin 3 → ℝ ↦ R 0) '' capacityRegion P σ 5 (xpmCouplingFromFiber γ L α T g))
        (singleUserCapacity P σ 5 (xpmCouplingFromFiber γ L α T g) 0) := by
  let P : Fin 3 → ℝ := fun _ ↦ 2
  let σ : Fin 3 → ℝ := fun _ ↦ 1
  let γ : ℝ := 6 / 5
  let L : ℝ := 250
  let α : ℝ := 1 / 20
  let T : ℝ := 1
  let g : Fin 3 → ℝ → ℝ → ℂ := fun w _ τ ↦
    if τ ∈ Set.Icc (0 : ℝ) 1 then ((1 / (1 + (w.1 : ℝ)) : ℝ) : ℂ) else 0
  let c := xpmCouplingFromFiber γ L α T g
  have hP_pos : ∀ w : Fin 3, 0 < P w := fun _ ↦ by norm_num [P]
  have hP_nn : ∀ w : Fin 3, 0 ≤ P w := fun w ↦ (hP_pos w).le
  have hσ_pos : ∀ v : Fin 3, 0 < σ v := fun _ ↦ by norm_num [σ]
  have hc010 : 0 < c 0 1 0 := by
    dsimp only [c]
    rw [xpmCouplingFromFiber_def, perturbativeCoeff_diag_eq_ofReal, Complex.ofReal_re]
    have hτ : ∀ z : ℝ, (∫ τ : ℝ, ‖g 0 z τ‖ ^ 2 * ‖g 1 z (τ + ((0 : ℤ) : ℝ) * T)‖ ^ 2) = 1 / 4 := by
      intro z
      have hfn : (fun τ : ℝ ↦ ‖g 0 z τ‖ ^ 2 * ‖g 1 z (τ + ((0 : ℤ) : ℝ) * T)‖ ^ 2) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 4 : ℝ)) := by
        ext τ
        simp only [Int.cast_zero, zero_mul, add_zero, g, Set.indicator_apply]
        split_ifs with hτ_mem
        · simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, div_one,
            Fin.val_one, Nat.cast_one]
          norm_num [Complex.norm_real]
        · simp
      rw [hfn, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
        Real.volume_Icc]
      norm_num
    simp_rw [hτ]
    have hz : 0 < ∫ z in Set.Icc (0 : ℝ) L, Real.exp (-α * z) * (1 / 4 : ℝ) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsupp : Function.support (fun z : ℝ ↦ Real.exp (-α * z) * (1 / 4 : ℝ)) ∩
            Set.Icc (0 : ℝ) L = Set.Icc (0 : ℝ) L := by
          ext z; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by positivity, h⟩⟩
        rw [hsupp, Real.volume_Icc]; norm_num [L]
      · exact ae_of_all _ fun z ↦ by positivity
      · exact (Continuous.integrableOn_Icc (by fun_prop))
    have hγ_pos : 0 < γ := by norm_num [γ]
    positivity
  have hlow_pos : 0 < wdmCapacityLowerBound P σ 5 c 0 := by
    rw [wdmCapacityLowerBound_def]
    refine Real.logb_pos one_lt_two ?_
    have : 0 < P 0 / (2 * (σ 0) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P 5 c 0) ^ 2) :=
      mul_pos (by positivity) (by positivity)
    linarith
  obtain ⟨hlow_le, hle_up⟩ :=
    singleUserCapacity_xpmCouplingFromFiber_bounds 5 γ L α T g hP_nn (hσ_pos 0)
  exact ⟨P, σ, γ, L, α, T, g, hP_pos, hσ_pos, by norm_num [γ], by norm_num [L],
    by norm_num [α], by norm_num [T], hc010, hlow_pos, hlow_le, hle_up,
    isCompact_capacityRegion hP_nn hσ_pos, isGreatest_singleUserCapacity hP_nn hσ_pos 0⟩

end PhysicalWitness

end Papers.arxiv_2205_12193

end
