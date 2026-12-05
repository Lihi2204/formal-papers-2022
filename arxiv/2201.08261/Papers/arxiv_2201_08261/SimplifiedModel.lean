module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santini, Giulia Rafaiani, Massimo
   Battaglioni, Franco Chiaraluce, Marco Baldi, "Optimization of a Reed-Solomon code-based
   protocol against blockchain data availability attacks", arXiv:2201.08261 (v1),
   https://arxiv.org/abs/2201.08261. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08261.Defs
public import Papers.arxiv_2201_08261.ProtocolAnalysis

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simplified Theoretical Model, Asymptotics, and Blockchain Instantiations (`arXiv:2201.08261v1`)

Formalization of the simplified theoretical model, asymptotic analysis, and Ethereum blockchain
parameter instantiations from Santini et al. (`arXiv:2201.08261v1`), under standard Lean axioms.

## Main declarations

* `simplified_expected_samples_eq`, `simplified_expected_union_card_eq`,
  `tendsto_expectedDistinctSamples_atTop`: group-coupon expectation `x*`, bounds, monotonicity, and
  limit `x* → n` as `m → ∞`.
* `simplifiedSuccessProb_lt`, `prop_probability_case_ge`, `prop_probability_real`,
  `prop_probability_twoDRS`, `simplifiedSuccessProb_nonneg`, `simplifiedSuccessProb_le_one`:
  Proposition 1 case split, 2D-RS product-code connection, bridge from `groupCouponMeasure`, and
  `[0, 1]` bounds.
* `product_ms_strict_bound`, `expected_gt_of_product_ms_ge`, `product_ms_strict_bound_twoDRS`,
  `expected_gt_of_product_ms_ge_twoDRS`, `product_ms_strict_bound_asymp`,
  `expected_gt_of_product_ms_ge_asymp`, `abs_mul_log_one_sub_div_add_le`: exact `ms` feasibility
  bounds (including direct 2D-RS and asymptotic specializations) and log approximation error.
* `simplified_limit_inversion`, `choose_div_choose_ge_pow`, `choose_div_choose_le_pow_pred`,
  `asympSampleApprox_mul_sub`, `abs_mediumSampleApprox_sub_asympSampleApprox_le`: limiting
  `x* = n` inversion, falling-ratio bounds, logarithmic `m`-scaling, and `O(1 / m + ε)` error.
* `capacity_packing_le`, `downloadedDataBits_eq_decomposition`, `ethereum_componentDim_q256`,
  `ethereum_downloadedDataBits_q2048`, `zmod5_twoDRS_benchmark`, `prop_probability_twoDRS_witness`:
  Ethereum packing/download identities and `ZMod 5` 2D-RS verification checks.

## Source correspondence

* `implementation.tex`: ,
  , , ,
  , .
* `results.tex`: `componentDim`, `blockHeaderBits`,
  `downloadedDataBits`, and Table 1 Ethereum settings.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_08261

open CodingTheory ProbabilityTheory Real

/-! ### 1. Expected Distinct Samples and Proposition 1 -/

section PropositionOne

/-- For `β = 1` (`W = V` of size `n > 0`) and `s ≤ n`, the expected distinct symbol count under
`groupCouponMeasure V m s` equals `expectedDistinctSamples n m s`. -/
theorem simplified_expected_samples_eq {α : Type*} [DecidableEq α] {V : Finset α}
    {n m s : ℕ} (hV : V.card = n) (hn : 0 < n) (hs : s ≤ n) :
    ∫ ω, (groupCouponCount V m ω : ℝ) ∂groupCouponMeasure V m s =
      expectedDistinctSamples n m s := by
  subst hV
  rw [integral_groupCouponCount Finset.Subset.rfl hn hs, expectedDistinctSamples_def]

/-- Over a countable universe `α`, the expected union size `(groupCouponUnion m ω).card` under
`groupCouponMeasure V m s` equals `expectedDistinctSamples n m s`. -/
theorem simplified_expected_union_card_eq {α : Type*} [Countable α] [DecidableEq α]
    {V : Finset α} {n m s : ℕ} (hV : V.card = n) (hn : 0 < n) (hs : s ≤ n) :
    ∫ ω, ((groupCouponUnion m ω).card : ℝ) ∂groupCouponMeasure V m s =
      expectedDistinctSamples n m s := by
  have hae : (fun ω : Fin m → Finset α ↦ ((groupCouponUnion m ω).card : ℝ)) =ᵐ[
      groupCouponMeasure V m s] fun ω ↦ (groupCouponCount V m ω : ℝ) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    have hsub : {ω : Fin m → Finset α |
        ((groupCouponUnion m ω).card : ℝ) ≠ (groupCouponCount V m ω : ℝ)} ⊆
        {ω : Fin m → Finset α | ω ∉ groupCouponDraws V m s} := fun ω hne hmem ↦
      hne (by rw [groupCouponCount_self_of_mem_draws hmem])
    have hzero : groupCouponMeasure V m s
        {ω : Fin m → Finset α | ω ∉ groupCouponDraws V m s} = 0 := by
      rw [groupCouponMeasure_eq_uniformOfFinset, MeasureTheory.Measure.uniformOfFinset_apply]
      simp
    exact MeasureTheory.measure_mono_null hsub hzero
  rw [MeasureTheory.integral_congr_ae hae, simplified_expected_samples_eq hV hn hs]

/-- When `s ≤ n`, `expectedDistinctSamples n m s` is nonnegative. -/
theorem expectedDistinctSamples_nonneg {n m s : ℕ} (hs : s ≤ n) :
    0 ≤ expectedDistinctSamples n m s := by
  rw [expectedDistinctSamples_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hdiv : (s : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hs)
    have hpow : (1 - (s : ℝ) / (n : ℝ)) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hdiv)
      (sub_le_self 1 (div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg n)))
    exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hpow)

/-- When `s ≤ n`, `expectedDistinctSamples n m s` never exceeds `n`. -/
theorem expectedDistinctSamples_le {n m s : ℕ} (hs : s ≤ n) :
    expectedDistinctSamples n m s ≤ (n : ℝ) := by
  rw [expectedDistinctSamples_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hdiv : (s : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hs)
    have hsub : 1 - (1 - (s : ℝ) / (n : ℝ)) ^ m ≤ 1 :=
      sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hdiv) m)
    exact (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg n)).trans_eq (mul_one _)

/-- For `0 < s ≤ n` and `0 < m`, `expectedDistinctSamples n m s` is strictly positive. -/
theorem expectedDistinctSamples_pos {n m s : ℕ} (hs0 : 0 < s) (hs : s ≤ n) (hm : 0 < m) :
    0 < expectedDistinctSamples n m s := by
  have hn : 0 < n := lt_of_lt_of_le hs0 hs
  rw [expectedDistinctSamples_def]
  have hdiv_pos : 0 < (s : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr hs0) (Nat.cast_pos.mpr hn)
  have hdiv_le : (s : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hs)
  exact mul_pos (Nat.cast_pos.mpr hn)
    (sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hdiv_le) (sub_lt_self 1 hdiv_pos) hm.ne'))

/-- For `0 < n` and `s < n`, `expectedDistinctSamples n m s < n`. -/
theorem expectedDistinctSamples_lt {n m s : ℕ} (hs : s < n) :
    expectedDistinctSamples n m s < (n : ℝ) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le s) hs
  rw [expectedDistinctSamples_def]
  have hdiv : (s : ℝ) / (n : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hs)
  have hsub : 1 - (1 - (s : ℝ) / (n : ℝ)) ^ m < 1 := sub_lt_self 1 (pow_pos (sub_pos.mpr hdiv) m)
  exact (mul_lt_mul_of_pos_left hsub (Nat.cast_pos.mpr hn)).trans_eq (mul_one _)

/-- `expectedDistinctSamples n m s` is monotone nondecreasing in `m` whenever `s ≤ n`. -/
theorem expectedDistinctSamples_mono_m {n s : ℕ} (hs : s ≤ n) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    expectedDistinctSamples n m₁ s ≤ expectedDistinctSamples n m₂ s := by
  rw [expectedDistinctSamples_def, expectedDistinctSamples_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h0 : 0 ≤ 1 - (s : ℝ) / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hs))
    have h1 : 1 - (s : ℝ) / (n : ℝ) ≤ 1 :=
      sub_le_self 1 (div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg n))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_of_le_one h0 h1 hm) 1)
      (Nat.cast_nonneg n)

/-- `expectedDistinctSamples n m s` is monotone nondecreasing in `s` for `s₁ ≤ s₂ ≤ n`. -/
theorem expectedDistinctSamples_mono_s {n m s₁ s₂ : ℕ} (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ n) :
    expectedDistinctSamples n m s₁ ≤ expectedDistinctSamples n m s₂ := by
  rw [expectedDistinctSamples_def, expectedDistinctSamples_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h0 : 0 ≤ 1 - (s₂ : ℝ) / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hs₂))
    have hle : 1 - (s₂ : ℝ) / (n : ℝ) ≤ 1 - (s₁ : ℝ) / (n : ℝ) :=
      sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hs₁₂) hn_pos.le) 1
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ h0 hle m) 1) hn_pos.le

/-- As the light-node count `m → ∞` (for `0 < s ≤ n`), `expectedDistinctSamples n m s → n`. -/
theorem tendsto_expectedDistinctSamples_atTop {n s : ℕ} (hs0 : 0 < s) (hs : s ≤ n) :
    Filter.Tendsto (fun m ↦ expectedDistinctSamples n m s) Filter.atTop (nhds (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hs0 hs)
  have h0 : 0 ≤ 1 - (s : ℝ) / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hs))
  have h1 : 1 - (s : ℝ) / (n : ℝ) < 1 := sub_lt_self 1 (div_pos (Nat.cast_pos.mpr hs0) hn_pos)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (n : ℝ) * (1 - (1 - (s : ℝ) / (n : ℝ)) ^ m))
      Filter.atTop (nhds ((n : ℝ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1))
  simp only [sub_zero, mul_one] at hlim
  exact hlim.congr fun m ↦ (expectedDistinctSamples_def n m s).symm

/-- When `Pr[NoDec] = 1`, `adversarialSuccessProb 1 pDeny = 1`. -/
@[simp]
theorem adversarialSuccessProb_one_left (pDeny : ℝ) : adversarialSuccessProb 1 pDeny = 1 := by
  rw [adversarialSuccessProb_def]; ring

/-- When `Pr[NoDec] = 0`, `adversarialSuccessProb 0 pDeny = pDeny`. -/
@[simp]
theorem adversarialSuccessProb_zero_left (pDeny : ℝ) :
    adversarialSuccessProb 0 pDeny = pDeny := by
  rw [adversarialSuccessProb_def]; ring

/-- Undecodable expected-sample regime: when
`expectedDistinctSamples n m s < gN`, `simplifiedSuccessProb n m s gN = 1`. -/
theorem simplifiedSuccessProb_lt {n m s gN : ℕ}
    (hlt : expectedDistinctSamples n m s < (gN : ℝ)) :
    simplifiedSuccessProb n m s gN = 1 := by
  rw [simplifiedSuccessProb_def, ite_eq_left_iff]; exact fun h ↦ (h hlt).elim

/-- Real-threshold undecodable expected-sample regime: when
`expectedDistinctSamples n m s < gN`, `simplifiedSuccessProbReal n m s gN = 1`. -/
theorem simplifiedSuccessProbReal_lt {n m s : ℕ} {gN : ℝ}
    (hlt : expectedDistinctSamples n m s < gN) :
    simplifiedSuccessProbReal n m s gN = 1 := by
  rw [simplifiedSuccessProbReal_def, ite_eq_left_iff]; exact fun h ↦ (h hlt).elim

/-- Exact simplification of `prDenyOfCount x (x - gN + 1) s m` when `1 ≤ gN ≤ x`. -/
theorem prDenyOfCount_eq_simplified {x gN s m : ℕ} (hgN : 1 ≤ gN) (hgNx : gN ≤ x) :
    prDenyOfCount x (x - gN + 1) s m =
      1 - (1 - ((gN - 1).choose s : ℝ) / (x.choose s : ℝ)) ^ m := by
  rw [prDenyOfCount_def, show x - (x - gN + 1) = gN - 1 by omega]

/-- Exact group-coupon derivation of conditional evasion: when `J.card = x`, `D ⊆ J`,
`D.card = d`, and `s ≤ x`, the evasion event `{∃ i, Disjoint (ω i) D}` has probability
`prDenyOfCount x d s m`. -/
theorem groupCouponMeasure_real_exists_disjoint_eq_prDeny {α : Type*} {J D : Finset α}
    {x d s m : ℕ} (hJ : J.card = x) (hDJ : D ⊆ J) (hD : D.card = d) (hs : s ≤ x) :
    (groupCouponMeasure J m s).real {ω | ∃ i : Fin m, Disjoint (ω i) D} =
      prDenyOfCount x d s m := by
  rw [groupCouponMeasure_real_exists_disjoint hDJ (hJ ▸ hs), hJ, hD, prDenyOfCount_def]

/-- Specialized evasion-probability derivation for `d = x - gN + 1` with `1 ≤ gN ≤ x`. -/
theorem groupCouponMeasure_real_exists_disjoint_eq_simplified {α : Type*} {J D : Finset α}
    {x gN s m : ℕ} (hJ : J.card = x) (hDJ : D ⊆ J) (hD : D.card = x - gN + 1)
    (hgN : 1 ≤ gN) (hgNx : gN ≤ x) (hs : s ≤ x) :
    (groupCouponMeasure J m s).real {ω | ∃ i : Fin m, Disjoint (ω i) D} =
      1 - (1 - ((gN - 1).choose s : ℝ) / (x.choose s : ℝ)) ^ m := by
  rw [groupCouponMeasure_real_exists_disjoint_eq_prDeny hJ hDJ hD hs,
    prDenyOfCount_eq_simplified hgN hgNx]

/-- Decodable expected-sample regime: when
`gN ≤ expectedDistinctSamples n m s`, `simplifiedSuccessProb n m s gN` takes the closed binomial
evasion form. -/
theorem prop_probability_case_ge {n m s gN : ℕ}
    (hge : (gN : ℝ) ≤ expectedDistinctSamples n m s) :
    simplifiedSuccessProb n m s gN =
      1 - (1 - (((gN - 1).choose s : ℝ) / realChoose (expectedDistinctSamples n m s) s)) ^ m := by
  rw [simplifiedSuccessProb_def, ite_eq_right_iff]; exact fun hlt ↦ (not_lt_of_ge hge hlt).elim

/-- Integer-expectation simplified-model bridge: if `1 ≤ gN` and
`expectedDistinctSamples n m s = x`, then `simplifiedSuccessProb n m s gN` equals `1` if `x < gN`
and `adversarialSuccessProb 0 (prDenyOfCount x (x - gN + 1) s m)` otherwise. -/
theorem prop_probability_real {n m s gN x : ℕ} (hgN : 1 ≤ gN)
    (hx : expectedDistinctSamples n m s = (x : ℝ)) :
    simplifiedSuccessProb n m s gN =
      if x < gN then 1 else adversarialSuccessProb 0 (prDenyOfCount x (x - gN + 1) s m) := by
  split_ifs with hlt
  · exact simplifiedSuccessProb_lt (hx ▸ (by exact_mod_cast hlt))
  · have hle : gN ≤ x := Nat.le_of_not_lt hlt
    rw [prop_probability_case_ge (hx ▸ (by exact_mod_cast hle)), hx, realChoose_natCast,
      adversarialSuccessProb_zero_left, prDenyOfCount_eq_simplified hgN hle]

/-- Equivalence between `simplifiedSuccessProb` and `simplifiedSuccessProbReal` for `1 ≤ gN`. -/
theorem simplifiedSuccessProb_eq_simplifiedSuccessProbReal {n m s gN : ℕ} (hgN : 1 ≤ gN) :
    simplifiedSuccessProb n m s gN = simplifiedSuccessProbReal n m s (gN : ℝ) := by
  rw [simplifiedSuccessProb_def, simplifiedSuccessProbReal_def]
  have hcast : ((gN - 1 : ℕ) : ℝ) = (gN : ℝ) - 1 := by rw [Nat.cast_sub hgN]; simp
  rw [← realChoose_natCast (gN - 1) s, hcast]

/-- Positivity of `realChoose x s` whenever `(s : ℝ) - 1 < x` (or `s = 0`). -/
theorem realChoose_pos_of_lt {x : ℝ} {s : ℕ} (hx : s = 0 ∨ (s : ℝ) - 1 < x) :
    0 < realChoose x s := by
  rcases hx with rfl | hx
  · simp
  · rw [realChoose_def]
    refine div_pos (Finset.prod_pos fun j hj ↦ ?_) (Nat.cast_pos.mpr (Nat.factorial_pos s))
    have : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    linarith

/-- Monotonicity of `realChoose · s` on `[(s : ℝ) - 1, ∞)`. -/
theorem realChoose_mono {x y : ℝ} {s : ℕ} (hx : s = 0 ∨ (s : ℝ) - 1 ≤ x) (hxy : x ≤ y) :
    realChoose x s ≤ realChoose y s := by
  rcases hx with rfl | hx
  · simp
  · rw [realChoose_def, realChoose_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ sub_le_sub_right hxy (j : ℝ))
    have : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    linarith

private lemma real_ratio_mem_Icc {a x : ℝ} {s : ℕ} (ha : s = 0 ∨ (s : ℝ) - 1 ≤ a) (hax : a < x) :
    0 ≤ realChoose a s / realChoose x s ∧ realChoose a s / realChoose x s ≤ 1 := by
  have hxpos : 0 < realChoose x s :=
    realChoose_pos_of_lt (ha.imp id fun h ↦ lt_of_le_of_lt h hax)
  have hanonneg : 0 ≤ realChoose a s := by
    rcases ha with rfl | ha
    · simp
    · rw [realChoose_def]
      refine div_nonneg (Finset.prod_nonneg fun j hj ↦ ?_) (Nat.cast_nonneg _)
      have : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
      linarith
  exact ⟨div_nonneg hanonneg hxpos.le, (div_le_one hxpos).mpr (realChoose_mono ha hax.le)⟩

private lemma simplifiedSuccessProb_mem_Icc (n m s gN : ℕ) :
    0 ≤ simplifiedSuccessProb n m s gN ∧ simplifiedSuccessProb n m s gN ≤ 1 := by
  rw [simplifiedSuccessProb_def]
  split_ifs with hlt
  · exact ⟨zero_le_one, le_rfl⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp only [Nat.choose_zero_right, Nat.cast_one, realChoose_zero, div_one, sub_self]
      cases m <;> simp
    · by_cases hs : s ≤ gN - 1
      · have hgN : 1 ≤ gN := by omega
        have hge : (gN : ℝ) ≤ expectedDistinctSamples n m s := not_lt.mp hlt
        have ha : s = 0 ∨ (s : ℝ) - 1 ≤ ((gN - 1 : ℕ) : ℝ) :=
          Or.inr (by linarith [show (s : ℝ) ≤ ((gN - 1 : ℕ) : ℝ) by exact_mod_cast hs])
        have hax : ((gN - 1 : ℕ) : ℝ) < expectedDistinctSamples n m s :=
          lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hgN Nat.zero_lt_one) hge
        rcases real_ratio_mem_Icc ha hax with ⟨hr0, hr1⟩
        rw [realChoose_natCast] at hr0 hr1
        exact ⟨by linarith [pow_le_one₀ (n := m) (sub_nonneg.mpr hr1) (sub_le_self 1 hr0)],
          by linarith [pow_nonneg (sub_nonneg.mpr hr1) m]⟩
      · simp [Nat.choose_eq_zero_of_lt (not_le.mp hs)]

/-- Unconditional lower bound `0 ≤ simplifiedSuccessProb n m s gN`. -/
theorem simplifiedSuccessProb_nonneg (n m s gN : ℕ) : 0 ≤ simplifiedSuccessProb n m s gN :=
  (simplifiedSuccessProb_mem_Icc n m s gN).1

/-- Unconditional upper bound `simplifiedSuccessProb n m s gN ≤ 1`. -/
theorem simplifiedSuccessProb_le_one (n m s gN : ℕ) : simplifiedSuccessProb n m s gN ≤ 1 :=
  (simplifiedSuccessProb_mem_Icc n m s gN).2

/-- Real-threshold bounds `0 ≤ simplifiedSuccessProbReal n m s gN ≤ 1` when `(s : ℝ) ≤ gN` (or
`s = 0`). -/
theorem simplifiedSuccessProbReal_mem_Icc {n m s : ℕ} {gN : ℝ} (hs : s = 0 ∨ (s : ℝ) ≤ gN) :
    0 ≤ simplifiedSuccessProbReal n m s gN ∧ simplifiedSuccessProbReal n m s gN ≤ 1 := by
  rw [simplifiedSuccessProbReal_def]
  split_ifs with hlt
  · exact ⟨zero_le_one, le_rfl⟩
  · have hge : gN ≤ expectedDistinctSamples n m s := not_lt.mp hlt
    rcases real_ratio_mem_Icc (hs.imp id fun h ↦ sub_le_sub_right h 1) (by linarith) with
      ⟨hr0, hr1⟩
    exact ⟨by linarith [pow_le_one₀ (n := m) (sub_nonneg.mpr hr1) (sub_le_self 1 hr0)],
      by linarith [pow_nonneg (sub_nonneg.mpr hr1) m]⟩

/-- Two-dimensional Reed–Solomon bridge for the simplified model:
for any injective evaluation grid on `Fin n'` with `1 ≤ k' ≤ n'` and `s ≤ n' ^ 2`, the code
`reedSolomonProductCode α α k' k'` has minimum Hamming distance `(n' - k' + 1) ^ 2`, threshold
count `gN = n' ^ 2 - (n' - k' + 1) ^ 2 + 1 = twoDRSMinRecoveryFrac n' k' * n' ^ 2`, expected
distinct queried symbols equal to `expectedDistinctSamples (n' ^ 2) m s`, injective erasure
recovery on every `J` with `gN ≤ J.card`, equivalence between `simplifiedSuccessProbReal` and
`simplifiedSuccessProb`, closed-form case formulas, and exact `groupCouponMeasure J m s` evasion
identification whenever `expectedDistinctSamples (n' ^ 2) m s = x` with `gN ≤ x` and `s ≤ x`. -/
theorem prop_probability_twoDRS {F : Type*} [Field F] [DecidableEq F] {n' k' m s : ℕ}
    {α : Fin n' → F} (hα : Function.Injective α) (hk1 : 1 ≤ k') (hk : k' ≤ n')
    (hs_n : s ≤ n' ^ 2) :
    let gN : ℕ := n' ^ 2 - (n' - k' + 1) ^ 2 + 1
    Set.hammingMinDist
        (reedSolomonProductCode α α k' k' : Set (Fin n' × Fin n' → F)) =
          (n' - k' + 1) ^ 2 ∧
      twoDRSMinRecoveryFrac n' k' * ((n' ^ 2 : ℕ) : ℝ) = (gN : ℝ) ∧
      (∫ ω, (groupCouponCount (Finset.univ : Finset (Fin n' × Fin n')) m ω : ℝ)
        ∂groupCouponMeasure (Finset.univ : Finset (Fin n' × Fin n')) m s =
          expectedDistinctSamples (n' ^ 2) m s) ∧
      (∀ J : Finset (Fin n' × Fin n'), gN ≤ J.card →
        Function.Injective
          (fun c : reedSolomonProductCode α α k' k' ↦
            fun p : (J : Set (Fin n' × Fin n')) ↦ c.1 p.1)) ∧
      simplifiedSuccessProbReal (n' ^ 2) m s (twoDRSMinRecoveryFrac n' k' * ((n' ^ 2 : ℕ) : ℝ)) =
        simplifiedSuccessProb (n' ^ 2) m s gN ∧
      (expectedDistinctSamples (n' ^ 2) m s < twoDRSMinRecoveryFrac n' k' * ((n' ^ 2 : ℕ) : ℝ) →
        simplifiedSuccessProb (n' ^ 2) m s gN = 1) ∧
      (twoDRSMinRecoveryFrac n' k' * ((n' ^ 2 : ℕ) : ℝ) ≤ expectedDistinctSamples (n' ^ 2) m s →
        simplifiedSuccessProb (n' ^ 2) m s gN =
          1 - (1 - (((gN - 1).choose s : ℝ) /
            realChoose (expectedDistinctSamples (n' ^ 2) m s) s)) ^ m) ∧
      (∀ {x : ℕ} {J D : Finset (Fin n' × Fin n')},
        expectedDistinctSamples (n' ^ 2) m s = (x : ℝ) → gN ≤ x →
          J.card = x → D ⊆ J → D.card = x - gN + 1 → s ≤ x →
            simplifiedSuccessProb (n' ^ 2) m s gN =
              (groupCouponMeasure J m s).real {ω | ∃ i : Fin m, Disjoint (ω i) D}) := by
  dsimp only
  have hsq : (n' - k' + 1) ^ 2 ≤ n' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hgN1 : 1 ≤ n' ^ 2 - (n' - k' + 1) ^ 2 + 1 := by omega
  have hparams := twoDRS_code_params hα hk1 hk
  have hγ : twoDRSMinRecoveryFrac n' k' * ((n' ^ 2 : ℕ) : ℝ) =
      ((n' ^ 2 - (n' - k' + 1) ^ 2 + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_pow] using (twoDRSMinRecoveryFrac_identities hk1 hk).1
  have hV : (Finset.univ : Finset (Fin n' × Fin n')).card = n' ^ 2 := by simp [sq]
  have hn_pos : 0 < n' ^ 2 := Nat.pow_pos (by omega)
  refine ⟨hparams.2.1, hγ, simplified_expected_samples_eq hV hn_pos hs_n, ?_, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    refine hparams.2.2 (J : Set (Fin n' × Fin n')) ?_
    rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl, Fintype.card_prod,
      Fintype.card_fin, ← sq]
    omega
  · rw [hγ, simplifiedSuccessProb_eq_simplifiedSuccessProbReal hgN1]
  · intro hlt
    exact simplifiedSuccessProb_lt (hγ ▸ hlt)
  · intro hle
    exact prop_probability_case_ge (hγ ▸ hle)
  · intro x J D hx hgx hJ hDJ hD hsx
    rw [prop_probability_real hgN1 hx, ite_eq_right (not_lt.mpr hgx),
      adversarialSuccessProb_zero_left,
      groupCouponMeasure_real_exists_disjoint_eq_prDeny hJ hDJ hD hsx]

end PropositionOne

/-! ### 2. Model Introspection and Asymptotic Analysis -/

section AsymptoticAnalysis

/-- Exact logarithmic decoding feasibility condition: whenever `s < n` and
`γ ≤ 1 - (1 - s / n)^m`, we have `ln(1 / (1 - γ)) ≤ m * (-ln(1 - s / n))`. -/
theorem log_inv_le_mul_neg_log_of_feasible {n m s : ℕ} {gamma : ℝ} (hs : s < n)
    (hfeas : gamma ≤ 1 - (1 - (s : ℝ) / (n : ℝ)) ^ m) :
    Real.log (1 / (1 - gamma)) ≤ (m : ℝ) * (-Real.log (1 - (s : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le s) hs)
  have hbase_pos : 0 < 1 - (s : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hs))
  have hlog_le := Real.log_le_log (pow_pos hbase_pos m)
    (by linarith : (1 - (s : ℝ) / n) ^ m ≤ 1 - gamma)
  rw [Real.log_pow] at hlog_le
  rw [one_div, Real.log_inv]
  linarith

/-- Exact strict necessary bound (`eq:s_lower_bound` with `n - s`): whenever `0 < s < n`,
`0 < γ < 1`, and `γ ≤ 1 - (1 - s / n)^m`, we have `m * s > (n - s) * ln(1 / (1 - γ))`. -/
theorem product_ms_strict_bound {n m s : ℕ} {gamma : ℝ} (hs0 : 0 < s) (hs : s < n)
    (hγ0 : 0 < gamma) (hfeas : gamma ≤ 1 - (1 - (s : ℝ) / (n : ℝ)) ^ m) :
    ((n : ℝ) - (s : ℝ)) * Real.log (1 / (1 - gamma)) < (m : ℝ) * (s : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hs0 hs)
  have hns_pos : 0 < (n : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs)
  have hm_ne : m ≠ 0 := by rintro rfl; norm_num at hfeas; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
  have hbase_pos : 0 < 1 - (s : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hs))
  have hbase_lt : 1 - (s : ℝ) / (n : ℝ) < 1 :=
    sub_lt_self 1 (div_pos (Nat.cast_pos.mpr hs0) hn_pos)
  have hinv_lt : -Real.log (1 - (s : ℝ) / (n : ℝ)) < (s : ℝ) / ((n : ℝ) - (s : ℝ)) := by
    have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hbase_pos)
      (one_lt_inv_iff₀.mpr ⟨hbase_pos, hbase_lt⟩).ne'
    rw [Real.log_inv] at hlt
    have hid : (1 - (s : ℝ) / (n : ℝ))⁻¹ - 1 = (s : ℝ) / ((n : ℝ) - (s : ℝ)) := by
      field_simp [hn_pos.ne', hns_pos.ne', hbase_pos.ne']; ring
    linarith
  have h2 : Real.log (1 / (1 - gamma)) < (m : ℝ) * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) :=
    lt_of_le_of_lt (log_inv_le_mul_neg_log_of_feasible hs hfeas)
      (mul_lt_mul_of_pos_left hinv_lt hm_pos)
  calc
    ((n : ℝ) - (s : ℝ)) * Real.log (1 / (1 - gamma))
        < ((n : ℝ) - (s : ℝ)) * ((m : ℝ) * ((s : ℝ) / ((n : ℝ) - (s : ℝ)))) :=
      mul_lt_mul_of_pos_left h2 hns_pos
    _ = (m : ℝ) * (s : ℝ) := by field_simp [hns_pos.ne']

/-- Exact sufficient bound for `eq:s_lower_bound`: whenever `0 < s < n`, `0 < γ < 1`, and
`m * s ≥ n * ln(1 / (1 - γ))`, decoding feasibility holds strictly (`x* > γ * n`). -/
theorem expected_gt_of_product_ms_ge {n m s : ℕ} {gamma : ℝ} (hs0 : 0 < s) (hs : s < n)
    (hγ0 : 0 < gamma) (hγ1 : gamma < 1)
    (hms : (n : ℝ) * Real.log (1 / (1 - gamma)) ≤ (m : ℝ) * (s : ℝ)) :
    gamma * (n : ℝ) < expectedDistinctSamples n m s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hs0 hs)
  have hL_pos : 0 < Real.log (1 / (1 - gamma)) := by
    rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg (sub_pos.mpr hγ1) (sub_lt_self 1 hγ0)
  have hm_ne : m ≠ 0 := by
    rintro rfl; simp only [Nat.cast_zero, zero_mul] at hms; linarith [mul_pos hn_pos hL_pos]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
  have hbase_pos : 0 < 1 - (s : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hs))
  have hlog_lt : Real.log (1 - (s : ℝ) / (n : ℝ)) < -((s : ℝ) / (n : ℝ)) := by
    linarith [Real.log_lt_sub_one_of_pos hbase_pos
      (sub_lt_self 1 (div_pos (Nat.cast_pos.mpr hs0) hn_pos)).ne]
  have hmul : (m : ℝ) * Real.log (1 - (s : ℝ) / (n : ℝ)) < Real.log (1 - gamma) := by
    have hdiv : -Real.log (1 - gamma) ≤ (m : ℝ) * (s : ℝ) / (n : ℝ) := by
      rw [← Real.log_inv, ← one_div]; exact (le_div_iff₀ hn_pos).mpr (by linarith)
    linarith [mul_lt_mul_of_pos_left hlog_lt hm_pos,
      show (m : ℝ) * -((s : ℝ) / (n : ℝ)) = -((m : ℝ) * (s : ℝ) / (n : ℝ)) by ring]
  rw [← Real.log_pow] at hmul
  have hexp : (1 - (s : ℝ) / (n : ℝ)) ^ m < 1 - gamma := by
    have h := Real.exp_lt_exp.mpr hmul
    rwa [Real.exp_log (pow_pos hbase_pos m), Real.exp_log (sub_pos.mpr hγ1)] at h
  rw [expectedDistinctSamples_def]; nlinarith

/-- Specialization of `product_ms_strict_bound` (`eq:s_lower_bound`) to
`gamma = twoDRSMinRecoveryFrac n' k'` for a nontrivial `n' × n'` 2D-RS code (`1 ≤ k' < n'`). -/
theorem product_ms_strict_bound_twoDRS {n' k' m s : ℕ} (hk1 : 1 ≤ k') (hk : k' < n')
    (hs0 : 0 < s) (hs : s < n' ^ 2)
    (hfeas : twoDRSMinRecoveryFrac n' k' ≤ 1 - (1 - (s : ℝ) / ((n' ^ 2 : ℕ) : ℝ)) ^ m) :
    (((n' ^ 2 : ℕ) : ℝ) - (s : ℝ)) * Real.log (1 / (1 - twoDRSMinRecoveryFrac n' k')) <
      (m : ℝ) * (s : ℝ) :=
  product_ms_strict_bound hs0 hs (twoDRSMinRecoveryFrac_bounds hk1 hk.le).1 hfeas

/-- Specialization of `expected_gt_of_product_ms_ge` (`eq:s_lower_bound`) to
`gamma = twoDRSMinRecoveryFrac n' k'` for a nontrivial `n' × n'` 2D-RS code (`1 ≤ k' < n'`). -/
theorem expected_gt_of_product_ms_ge_twoDRS {n' k' m s : ℕ} (hk1 : 1 ≤ k') (hk : k' < n')
    (hs0 : 0 < s) (hs : s < n' ^ 2)
    (hms : ((n' ^ 2 : ℕ) : ℝ) * Real.log (1 / (1 - twoDRSMinRecoveryFrac n' k')) ≤
      (m : ℝ) * (s : ℝ)) :
    twoDRSMinRecoveryFrac n' k' * ((n' ^ 2 : ℕ) : ℝ) < expectedDistinctSamples (n' ^ 2) m s := by
  have hγ0 : 0 < twoDRSMinRecoveryFrac n' k' := (twoDRSMinRecoveryFrac_bounds hk1 hk.le).1
  have hγ1 : twoDRSMinRecoveryFrac n' k' < 1 := by
    have hlt1 : 1 < (n' - k' + 1) ^ 2 := one_lt_pow₀ (by omega) (by omega)
    have hsub : 0 < (((n' - k' + 1) ^ 2 - 1 : ℕ) : ℝ) / (n' : ℝ) ^ 2 :=
      div_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
    linarith [(twoDRSMinRecoveryFrac_identities hk1 hk.le).2.2]
  exact expected_gt_of_product_ms_ge hs0 hs hγ0 hγ1 hms

/-- Specialization of `product_ms_strict_bound` (`eq:s_lower_bound`) to the asymptotic 2D-RS
recovery fraction `twoDRSAsympRecoveryFrac R'` for `0 < R' < 1`. -/
theorem product_ms_strict_bound_asymp {n m s : ℕ} {R' : ℝ} (hR0 : 0 < R') (hR1 : R' < 1)
    (hs0 : 0 < s) (hs : s < n)
    (hfeas : twoDRSAsympRecoveryFrac R' ≤ 1 - (1 - (s : ℝ) / (n : ℝ)) ^ m) :
    ((n : ℝ) - (s : ℝ)) * Real.log (1 / (1 - twoDRSAsympRecoveryFrac R')) <
      (m : ℝ) * (s : ℝ) := by
  have hγ0 : 0 < twoDRSAsympRecoveryFrac R' := by
    rw [twoDRSAsympRecoveryFrac_def]; exact mul_pos hR0 (by linarith)
  exact product_ms_strict_bound hs0 hs hγ0 hfeas

/-- Specialization of `expected_gt_of_product_ms_ge` (`eq:s_lower_bound`) to the asymptotic 2D-RS
recovery fraction `twoDRSAsympRecoveryFrac R'` for `0 < R' < 1`. -/
theorem expected_gt_of_product_ms_ge_asymp {n m s : ℕ} {R' : ℝ} (hR0 : 0 < R') (hR1 : R' < 1)
    (hs0 : 0 < s) (hs : s < n)
    (hms : (n : ℝ) * Real.log (1 / (1 - twoDRSAsympRecoveryFrac R')) ≤ (m : ℝ) * (s : ℝ)) :
    twoDRSAsympRecoveryFrac R' * (n : ℝ) < expectedDistinctSamples n m s := by
  have hγ0 : 0 < twoDRSAsympRecoveryFrac R' := by
    rw [twoDRSAsympRecoveryFrac_def]; exact mul_pos hR0 (by linarith)
  have hγ1 : twoDRSAsympRecoveryFrac R' < 1 := by
    have hsq : 0 < (1 - R') ^ 2 := sq_pos_of_pos (sub_pos.mpr hR1)
    rw [twoDRSAsympRecoveryFrac_def]; linarith
  exact expected_gt_of_product_ms_ge hs0 hs hγ0 hγ1 hms

/-- First-order logarithm error bound justifying `m ln(1 - s / n) ≈ -m s / n` for `s < n`. -/
theorem abs_mul_log_one_sub_div_add_le {n m s : ℕ} (hs : s < n) :
    |(m : ℝ) * Real.log (1 - (s : ℝ) / (n : ℝ)) + (m : ℝ) * (s : ℝ) / (n : ℝ)| ≤
      (m : ℝ) * (s : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - (s : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le s) hs)
  have hns_pos : 0 < (n : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs)
  have hbase_pos : 0 < 1 - (s : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hs))
  have hinv_le : -Real.log (1 - (s : ℝ) / (n : ℝ)) ≤ (1 - (s : ℝ) / (n : ℝ))⁻¹ - 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase_pos); rwa [Real.log_inv] at h
  have hid : (1 - (s : ℝ) / (n : ℝ))⁻¹ - 1 - (s : ℝ) / (n : ℝ) =
      (s : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - (s : ℝ))) := by
    field_simp [hn_pos.ne', hns_pos.ne', hbase_pos.ne']; ring
  have habs : |Real.log (1 - (s : ℝ) / (n : ℝ)) + (s : ℝ) / (n : ℝ)| ≤
      (s : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) - (s : ℝ))) := by
    rw [abs_of_nonpos (by linarith [Real.log_le_sub_one_of_pos hbase_pos])]; linarith
  rw [show (m : ℝ) * Real.log (1 - (s : ℝ) / (n : ℝ)) + (m : ℝ) * (s : ℝ) / (n : ℝ) =
      (m : ℝ) * (Real.log (1 - (s : ℝ) / (n : ℝ)) + (s : ℝ) / (n : ℝ)) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg m)).trans_eq (by ring)

/-- Exact identity `γ = 1 - (1 - R' + 1 / n')^2 + 1 / n'^2` (`eq:gamma`) for `1 ≤ k' ≤ n'`. -/
theorem twoDRSMinRecoveryFrac_eq_one_sub {n' k' : ℕ} (hk'0 : 1 ≤ k') (hk' : k' ≤ n') :
    twoDRSMinRecoveryFrac n' k' =
      1 - (1 - (k' : ℝ) / (n' : ℝ) + 1 / (n' : ℝ)) ^ 2 + 1 / ((n' : ℝ) ^ 2) := by
  rw [twoDRSMinRecoveryFrac_def]
  have hn_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk'0 hk')
  have hle1 : (n' - k' + 1) ^ 2 ≤ n' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsub1 : ((n' ^ 2 - (n' - k' + 1) ^ 2 + 1 : ℕ) : ℝ) =
      (n' : ℝ) ^ 2 - ((n' : ℝ) - (k' : ℝ) + 1) ^ 2 + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hle1, Nat.cast_pow, Nat.cast_pow, Nat.cast_add,
      Nat.cast_sub hk']
    norm_num
  rw [hsub1]; field_simp [hn_pos.ne']

/-- Complementary asymptotic recovery fraction `1 - R'(2 - R') = (1 - R')^2`. -/
theorem one_sub_twoDRSAsympRecoveryFrac (R' : ℝ) :
    1 - twoDRSAsympRecoveryFrac R' = (1 - R') ^ 2 := by
  rw [twoDRSAsympRecoveryFrac_def]; ring

/-- Identity `ln(1 / (1 - R'(2 - R'))) = 2 ln(1 / (1 - R'))`. -/
theorem log_inv_one_sub_twoDRSAsympRecoveryFrac (R' : ℝ) :
    Real.log (1 / (1 - twoDRSAsympRecoveryFrac R')) = 2 * Real.log (1 / (1 - R')) := by
  rw [one_sub_twoDRSAsympRecoveryFrac, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]
  norm_num

/-- Positivity of `mediumSampleApprox eps gamma m` for `0 < gamma < 1`, `0 < eps < 1`, `0 < m`. -/
theorem mediumSampleApprox_pos {eps gamma : ℝ} {m : ℕ} (hγ0 : 0 < gamma) (hγ1 : gamma < 1)
    (hε0 : 0 < eps) (hε1 : eps < 1) (hm : 0 < m) :
    0 < mediumSampleApprox eps gamma m := by
  rw [mediumSampleApprox_def]
  have hm_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  have hrpow_pos : 0 < (1 - eps) ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos (sub_pos.mpr hε1) _
  have hrpow_lt : (1 - eps) ^ ((1 : ℝ) / (m : ℝ)) < 1 :=
    Real.rpow_lt_one (sub_pos.mpr hε1).le (sub_lt_self 1 hε0) hm_pos
  exact div_pos_of_neg_of_neg
    (Real.log_neg (sub_pos.mpr hrpow_lt) (sub_lt_self 1 hrpow_pos)) (Real.log_neg hγ0 hγ1)

/-- Exact algebraic inversion for `x* = n`: for `0 < γ < 1`, `0 < ε < 1`, `0 < m`, and
`0 ≤ sReal`, `1 - (1 - γ ^ sReal) ^ m = ε ↔ sReal = mediumSampleApprox ε γ m`. -/
theorem simplified_limit_inversion {eps gamma sReal : ℝ} {m : ℕ}
    (hγ0 : 0 < gamma) (hγ1 : gamma < 1) (hε0 : 0 < eps) (hε1 : eps < 1) (hm : 0 < m)
    (hs : 0 ≤ sReal) :
    1 - (1 - gamma ^ sReal) ^ m = eps ↔ sReal = mediumSampleApprox eps gamma m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsub_nn : 0 ≤ 1 - gamma ^ sReal := sub_nonneg.mpr (Real.rpow_le_one hγ0.le hγ1.le hs)
  have hε_pos : 0 < 1 - eps := sub_pos.mpr hε1
  have hpow_eq : (1 - gamma ^ sReal) ^ m = 1 - eps ↔
      1 - gamma ^ sReal = (1 - eps) ^ ((1 : ℝ) / (m : ℝ)) := by
    constructor
    · intro h
      have h1 := congrArg (· ^ ((1 : ℝ) / (m : ℝ))) h
      rwa [← Real.rpow_natCast (1 - gamma ^ sReal) m, ← Real.rpow_mul hsub_nn,
        mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h1
    · intro h
      have h1 := congrArg (· ^ (m : ℝ)) h
      rwa [← Real.rpow_mul hε_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at h1
  have hrhs_pos : 0 < 1 - (1 - eps) ^ ((1 : ℝ) / (m : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one hε_pos.le (sub_lt_self 1 hε0) (one_div_pos.mpr hm_pos))
  have hlog_iff : gamma ^ sReal = 1 - (1 - eps) ^ ((1 : ℝ) / (m : ℝ)) ↔
      Real.log (gamma ^ sReal) = Real.log (1 - (1 - eps) ^ ((1 : ℝ) / (m : ℝ))) :=
    ⟨congrArg Real.log, fun h ↦ Real.log_injOn_pos (Real.rpow_pos_of_pos hγ0 sReal) hrhs_pos h⟩
  calc
    1 - (1 - gamma ^ sReal) ^ m = eps ↔ (1 - gamma ^ sReal) ^ m = 1 - eps := by
      constructor <;> intro h <;> linarith
    _ ↔ 1 - gamma ^ sReal = (1 - eps) ^ ((1 : ℝ) / (m : ℝ)) := hpow_eq
    _ ↔ gamma ^ sReal = 1 - (1 - eps) ^ ((1 : ℝ) / (m : ℝ)) := by
      constructor <;> intro h <;> linarith
    _ ↔ Real.log (gamma ^ sReal) = Real.log (1 - (1 - eps) ^ ((1 : ℝ) / (m : ℝ))) := hlog_iff
    _ ↔ sReal * Real.log gamma = Real.log (1 - (1 - eps) ^ ((1 : ℝ) / (m : ℝ))) := by
      rw [Real.log_rpow hγ0 sReal]
    _ ↔ sReal = mediumSampleApprox eps gamma m := by
      rw [mediumSampleApprox_def, eq_div_iff (Real.log_neg hγ0 hγ1).ne]

/-- Direct evaluation confirming `mediumSampleApprox eps gamma m` solves the limiting equation. -/
theorem simplified_limit_eq_of_mediumSampleApprox {eps gamma : ℝ} {m : ℕ}
    (hγ0 : 0 < gamma) (hγ1 : gamma < 1) (hε0 : 0 < eps) (hε1 : eps < 1) (hm : 0 < m) :
    1 - (1 - gamma ^ mediumSampleApprox eps gamma m) ^ m = eps :=
  (simplified_limit_inversion hγ0 hγ1 hε0 hε1 hm
    (mediumSampleApprox_pos hγ0 hγ1 hε0 hε1 hm).le).mpr rfl

private lemma choose_div_choose_prod_eq {gN n s : ℕ} :
    ((gN - 1).choose s : ℝ) / (n.choose s : ℝ) =
      ∏ j ∈ Finset.range s, ((((gN - 1 : ℕ) : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ))) := by
  rw [← realChoose_natCast (gN - 1) s, ← realChoose_natCast n s, realChoose_def, realChoose_def,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

/-- Lower falling-ratio sandwich bound justifying `binom(γn - 1, s) / binom(n, s) ≥ ((γn - s)/n)^s`
for `s ≤ gN ≤ n`. -/
theorem choose_div_choose_ge_pow {gN n s : ℕ} (hs : s ≤ gN) (hgN : gN ≤ n) :
    (((gN : ℝ) - (s : ℝ)) / (n : ℝ)) ^ s ≤ ((gN - 1).choose s : ℝ) / (n.choose s : ℝ) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  · have hsn : s ≤ n := le_trans hs hgN
    have hgN1 : 1 ≤ gN := le_trans hs0 hs
    have hpow : (((gN : ℝ) - (s : ℝ)) / (n : ℝ)) ^ s =
        ∏ _j ∈ Finset.range s, (((gN : ℝ) - (s : ℝ)) / (n : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [choose_div_choose_prod_eq, hpow]
    refine Finset.prod_le_prod₀
      (fun _ _ ↦ div_nonneg (sub_nonneg.mpr (by exact_mod_cast hs)) (Nat.cast_nonneg n))
      fun j hj ↦ ?_
    have hj_lt : j + 1 ≤ s := Finset.mem_range.mp hj
    have hnum : (gN : ℝ) - (s : ℝ) ≤ ((gN - 1 : ℕ) : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub hgN1, Nat.cast_one]
      linarith [show (j : ℝ) + 1 ≤ (s : ℝ) by exact_mod_cast hj_lt]
    have hden_pos : 0 < (n : ℝ) - (j : ℝ) := by
      linarith [show (j : ℝ) < (n : ℝ) by exact_mod_cast lt_of_lt_of_le hj_lt hsn]
    calc
      ((gN : ℝ) - (s : ℝ)) / (n : ℝ) ≤ (((gN - 1 : ℕ) : ℝ) - (j : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hnum (Nat.cast_nonneg n)
      _ ≤ (((gN - 1 : ℕ) : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith [show (s : ℝ) ≤ gN by exact_mod_cast hs])
          hden_pos (sub_le_self _ (Nat.cast_nonneg j))

/-- Upper falling-ratio bound `binom(γn - 1, s) / binom(n, s) ≤ ((γn - 1) / n)^s` for
`s ≤ gN ≤ n`. -/
theorem choose_div_choose_le_pow {gN n s : ℕ} (hs : s ≤ gN) (hgN : gN ≤ n) :
    ((gN - 1).choose s : ℝ) / (n.choose s : ℝ) ≤ (((gN : ℝ) - 1) / (n : ℝ)) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  · have hsn : s ≤ n := le_trans hs hgN
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hs0 hsn)
    have hgN1 : 1 ≤ gN := le_trans hs0 hs
    have hpow : (((gN : ℝ) - 1) / (n : ℝ)) ^ s =
        ∏ _j ∈ Finset.range s, (((gN : ℝ) - 1) / (n : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [choose_div_choose_prod_eq, hpow]
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have hj_lt : j + 1 ≤ s := Finset.mem_range.mp hj
      refine div_nonneg ?_ ?_
      · rw [Nat.cast_sub hgN1, Nat.cast_one]
        linarith [show (j : ℝ) + 1 ≤ (gN : ℝ) by exact_mod_cast le_trans hj_lt hs]
      · linarith [show (j : ℝ) ≤ (n : ℝ) by exact_mod_cast le_of_lt (lt_of_lt_of_le hj_lt hsn)]
    · have hj_lt : j + 1 ≤ s := Finset.mem_range.mp hj
      have hden_pos : 0 < (n : ℝ) - (j : ℝ) := by
        linarith [show (j : ℝ) < (n : ℝ) by exact_mod_cast lt_of_lt_of_le hj_lt hsn]
      rw [Nat.cast_sub hgN1, Nat.cast_one, div_le_div_iff₀ hden_pos hn_pos]
      have hgN_le : (gN : ℝ) - 1 ≤ (n : ℝ) := by exact_mod_cast le_trans (Nat.sub_le gN 1) hgN
      nlinarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]

/-- Upper falling-ratio bound `binom(γn - 1, s) / binom(n, s) ≤ ((γn - 1) / (n - s + 1))^s` for
`s ≤ gN ≤ n`. -/
theorem choose_div_choose_le_pow_pred {gN n s : ℕ} (hs : s ≤ gN) (hgN : gN ≤ n) :
    ((gN - 1).choose s : ℝ) / (n.choose s : ℝ) ≤
      (((gN : ℝ) - 1) / ((n : ℝ) - (s : ℝ) + 1)) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  · have h1gN : (1 : ℝ) ≤ (gN : ℝ) := by exact_mod_cast le_trans hs0 hs
    have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hs hgN
    have hden_pos : 0 < (n : ℝ) - (s : ℝ) + 1 := by linarith
    have hden_le : (n : ℝ) - (s : ℝ) + 1 ≤ (n : ℝ) := by
      linarith [show (1 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs0]
    have hstep := div_le_div_of_nonneg_left (sub_nonneg.mpr h1gN) hden_pos hden_le
    exact le_trans (choose_div_choose_le_pow hs hgN)
      (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr h1gN) (Nat.cast_nonneg n)) hstep s)

private lemma twoDRSAsympRecoveryFrac_pos {R' : ℝ} (hR0 : 0 < R') (hR1 : R' < 1) :
    0 < twoDRSAsympRecoveryFrac R' := by
  rw [twoDRSAsympRecoveryFrac_def]; exact mul_pos hR0 (by linarith)

private lemma twoDRSAsympRecoveryFrac_lt_one {R' : ℝ} (hR1 : R' ≠ 1) :
    twoDRSAsympRecoveryFrac R' < 1 := by
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hR1.symm), one_sub_twoDRSAsympRecoveryFrac R']

/-- Rewriting `asympSampleApprox m eps R'` (`eq:s_approx`) as `ln(m / eps) / (-ln(R'(2 - R')))`. -/
theorem asympSampleApprox_eq_neg_log {m : ℕ} {eps R' : ℝ} (hm : 1 ≤ m) (hε0 : 0 < eps) :
    asympSampleApprox m eps R' = Real.log ((m : ℝ) / eps) / (-Real.log (R' * (2 - R'))) := by
  rw [asympSampleApprox_def, twoDRSAsympRecoveryFrac_def, one_div, one_div, Real.log_inv,
    Real.log_inv, Real.log_div (Nat.cast_pos.mpr hm).ne' hε0.ne']; ring

/-- Positivity of `asympSampleApprox m eps R'` for `1 ≤ m`, `0 < eps < 1`, `0 < R' < 1`. -/
theorem asympSampleApprox_pos {m : ℕ} {eps R' : ℝ} (hm : 1 ≤ m) (hε0 : 0 < eps) (hε1 : eps < 1)
    (hR0 : 0 < R') (hR1 : R' < 1) :
    0 < asympSampleApprox m eps R' := by
  rw [asympSampleApprox_eq_neg_log hm hε0]
  refine div_pos
    (Real.log_pos ((one_lt_div hε0).mpr (lt_of_lt_of_le hε1 (by exact_mod_cast hm))))
    (neg_pos.mpr (Real.log_neg (mul_pos hR0 (by linarith))
      (by simpa [twoDRSAsympRecoveryFrac_def] using twoDRSAsympRecoveryFrac_lt_one hR1.ne)))

/-- Logarithmic network scaling: multiplying `m` by `a` shifts `asympSampleApprox` by
`ln a / ln(1 / (R'(2 - R')))`, independently of `n` and `q`. -/
theorem asympSampleApprox_mul_sub {a m : ℕ} {eps R' : ℝ} (ha : 0 < a) (hm : 0 < m) :
    asympSampleApprox (a * m) eps R' - asympSampleApprox m eps R' =
      Real.log (a : ℝ) / Real.log (1 / twoDRSAsympRecoveryFrac R') := by
  rw [asympSampleApprox_def, asympSampleApprox_def, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hm.ne')]; ring

private lemma abs_log_one_sub_exp_neg_sub_log_le {h : ℝ} (hh : 0 < h) :
    |Real.log (1 - Real.exp (-h)) - Real.log h| ≤ h := by
  have hinv : Real.exp (-h) ≤ (h + 1)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (Real.add_one_le_exp h)
  have hid : 1 - h / (h + 1) = (h + 1)⁻¹ := by field_simp; ring
  have hlow : h / (h + 1) ≤ 1 - Real.exp (-h) := by linarith
  have hup : 1 - Real.exp (-h) ≤ h := by linarith [Real.add_one_le_exp (-h)]
  have hpos : 0 < 1 - Real.exp (-h) := lt_of_lt_of_le (div_pos hh (by linarith)) hlow
  have hdiv_low : (h + 1)⁻¹ ≤ (1 - Real.exp (-h)) / h := by
    rw [le_div_iff₀ hh]; linarith [show (h + 1)⁻¹ * h = h / (h + 1) by ring]
  have hlog_up : Real.log (1 - Real.exp (-h)) - Real.log h ≤ 0 := by
    rw [← Real.log_div hpos.ne' hh.ne']
    exact Real.log_nonpos (div_pos hpos hh).le ((div_le_one hh).mpr hup)
  have hlog_low : -h ≤ Real.log (1 - Real.exp (-h)) - Real.log h := by
    rw [← Real.log_div hpos.ne' hh.ne']
    have h1 : -Real.log (h + 1) ≤ Real.log ((1 - Real.exp (-h)) / h) := by
      rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr (by linarith)) hdiv_low
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < h + 1)]
  rw [abs_of_nonpos hlog_up]; linarith

private lemma neg_log_one_sub_le_div {eps : ℝ} (hε1 : eps < 1) :
    -Real.log (1 - eps) ≤ eps / (1 - eps) := by
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hε1))
  rw [Real.log_inv] at hinv
  have hid : (1 - eps)⁻¹ - 1 = eps / (1 - eps) := by field_simp; ring
  linarith

/-- Explicit `O(1 / m)` bound for `mediumSampleApprox eps gamma m` around
`(ln m + ln(1 / (-ln(1 - eps)))) / ln(1 / gamma)` for fixed `0 < eps < 1` and `0 < gamma < 1`. -/
theorem abs_mediumSampleApprox_sub_log_le {eps gamma : ℝ} {m : ℕ}
    (hγ0 : 0 < gamma) (hγ1 : gamma < 1) (hε0 : 0 < eps) (hε1 : eps < 1) (hm : 1 ≤ m) :
    |mediumSampleApprox eps gamma m -
        (Real.log (m : ℝ) + Real.log (1 / (-Real.log (1 - eps)))) / Real.log (1 / gamma)| ≤
      (-Real.log (1 - eps)) / ((m : ℝ) * Real.log (1 / gamma)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1ε_pos : 0 < 1 - eps := sub_pos.mpr hε1
  have hu_pos : 0 < -Real.log (1 - eps) := neg_pos.mpr (Real.log_neg h1ε_pos (sub_lt_self 1 hε0))
  have hL_pos : 0 < Real.log (1 / gamma) := by
    rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hγ0 hγ1
  let u := -Real.log (1 - eps)
  have hrpow : (1 - eps) ^ ((1 : ℝ) / (m : ℝ)) = Real.exp (-(u / (m : ℝ))) := by
    rw [Real.rpow_def_of_pos h1ε_pos]; congr 1; dsimp [u]; ring
  have hdiff : mediumSampleApprox eps gamma m -
      (Real.log (m : ℝ) + Real.log (1 / (-Real.log (1 - eps)))) / Real.log (1 / gamma) =
      -(Real.log (1 - Real.exp (-(u / (m : ℝ)))) - Real.log (u / (m : ℝ))) /
        Real.log (1 / gamma) := by
    rw [mediumSampleApprox_def, hrpow, one_div, Real.log_inv (x := u),
      one_div, Real.log_inv (x := gamma), Real.log_div hu_pos.ne' hm_pos.ne']; ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos hL_pos]
  exact (div_le_div_of_nonneg_right
    (abs_log_one_sub_exp_neg_sub_log_le (div_pos hu_pos hm_pos)) hL_pos.le).trans_eq (by ring)

/-- Fixed-`ε` large-network convergence (`m → ∞`) for `mediumSampleApprox eps gamma m`. -/
theorem tendsto_mediumSampleApprox_sub_log_atTop {eps gamma : ℝ}
    (hγ0 : 0 < gamma) (hγ1 : gamma < 1) (hε0 : 0 < eps) (hε1 : eps < 1) :
    Filter.Tendsto (fun m : ℕ ↦ mediumSampleApprox eps gamma m -
        (Real.log (m : ℝ) + Real.log (1 / (-Real.log (1 - eps)))) / Real.log (1 / gamma))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds
    (x := (-Real.log (1 - eps)) / Real.log (1 / gamma))).div_atTop tendsto_natCast_atTop_atTop)
  rw [Filter.eventually_atTop]
  exact ⟨1, fun m hm ↦ by
    rw [Real.norm_eq_abs]; exact (abs_mediumSampleApprox_sub_log_le hγ0 hγ1 hε0 hε1 hm).trans_eq
      (by ring)⟩

/-- Explicit `O(1 / m + ε)` error bound between
`mediumSampleApprox eps (twoDRSAsympRecoveryFrac R') m` and `asympSampleApprox m eps R'`. -/
theorem abs_mediumSampleApprox_sub_asympSampleApprox_le {m : ℕ} {eps R' : ℝ}
    (hm : 1 ≤ m) (hε0 : 0 < eps) (hε1 : eps < 1) (hR0 : 0 < R') (hR1 : R' < 1) :
    |mediumSampleApprox eps (twoDRSAsympRecoveryFrac R') m - asympSampleApprox m eps R'| ≤
      ((-Real.log (1 - eps)) / (m : ℝ) + eps / (1 - eps)) /
        Real.log (1 / twoDRSAsympRecoveryFrac R') := by
  set γ := twoDRSAsympRecoveryFrac R'
  have hγ0 : 0 < γ := twoDRSAsympRecoveryFrac_pos hR0 hR1
  have hγ1 : γ < 1 := twoDRSAsympRecoveryFrac_lt_one hR1.ne
  have hL_pos : 0 < Real.log (1 / γ) := by
    rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hγ0 hγ1
  have h1ε_pos : 0 < 1 - eps := sub_pos.mpr hε1
  have hu_pos : 0 < -Real.log (1 - eps) := neg_pos.mpr (Real.log_neg h1ε_pos (sub_lt_self 1 hε0))
  have hlog_ratio : |Real.log (1 / (-Real.log (1 - eps))) - Real.log (1 / eps)| ≤
      eps / (1 - eps) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, sub_neg_eq_add, neg_add_eq_sub,
      abs_sub_comm, ← Real.log_div hu_pos.ne' hε0.ne', abs_of_nonneg (Real.log_nonneg
        ((one_le_div hε0).mpr (by linarith [Real.log_le_sub_one_of_pos h1ε_pos])))]
    have hle := Real.log_le_sub_one_of_pos (div_pos hu_pos hε0)
    have hle2 := div_le_div_of_nonneg_right (neg_log_one_sub_le_div hε1) hε0.le
    have hsimp : (eps / (1 - eps)) / eps - 1 = eps / (1 - eps) := by
      field_simp [hε0.ne', h1ε_pos.ne']; ring
    linarith
  have hsplit : mediumSampleApprox eps γ m - asympSampleApprox m eps R' =
      (mediumSampleApprox eps γ m -
        (Real.log (m : ℝ) + Real.log (1 / (-Real.log (1 - eps)))) / Real.log (1 / γ)) +
      (Real.log (1 / (-Real.log (1 - eps))) - Real.log (1 / eps)) / Real.log (1 / γ) := by
    rw [asympSampleApprox_def]; ring
  rw [hsplit]
  have h2 : |(Real.log (1 / (-Real.log (1 - eps))) - Real.log (1 / eps)) / Real.log (1 / γ)| ≤
      (eps / (1 - eps)) / Real.log (1 / γ) := by
    rw [abs_div, abs_of_pos hL_pos]; exact div_le_div_of_nonneg_right hlog_ratio hL_pos.le
  exact (abs_add_le _ _).trans
    ((add_le_add (abs_mediumSampleApprox_sub_log_le hγ0 hγ1 hε0 hε1 hm) h2).trans_eq (by ring))

/-- Small-`ε` convergence (`ε → 0⁺`): for fixed `1 ≤ m` and `0 < R' < 1`,
`mediumSampleApprox eps (twoDRSAsympRecoveryFrac R') m - asympSampleApprox m eps R' → 0`. -/
theorem tendsto_mediumSampleApprox_sub_asympSampleApprox_nhdsGT_zero {m : ℕ} {R' : ℝ}
    (hm : 1 ≤ m) (hR0 : 0 < R') (hR1 : R' < 1) :
    Filter.Tendsto (fun eps : ℝ ↦
        mediumSampleApprox eps (twoDRSAsympRecoveryFrac R') m - asympSampleApprox m eps R')
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hL_pos : 0 < Real.log (1 / twoDRSAsympRecoveryFrac R') := by
    rw [one_div, Real.log_inv, neg_pos]
    exact Real.log_neg (twoDRSAsympRecoveryFrac_pos hR0 hR1) (twoDRSAsympRecoveryFrac_lt_one hR1.ne)
  have hlim : Filter.Tendsto (fun eps : ℝ ↦ 4 * eps / Real.log (1 / twoDRSAsympRecoveryFrac R'))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht : Filter.Tendsto (fun eps : ℝ ↦ 4 * eps / Real.log (1 / twoDRSAsympRecoveryFrac R'))
        (nhds 0) (nhds (4 * 0 / Real.log (1 / twoDRSAsympRecoveryFrac R'))) :=
      ((continuous_id.const_mul (4 : ℝ)).div_const _).tendsto 0
    simpa using ht.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with eps ⟨hε0, hε_half⟩
  have h1ε_pos : 0 < 1 - eps := by linarith
  have hdiv_le : eps / (1 - eps) ≤ 2 * eps := by rw [div_le_iff₀ h1ε_pos]; nlinarith
  have hu_div_le : (-Real.log (1 - eps)) / (m : ℝ) ≤ 2 * eps := le_trans
    (div_le_self (by linarith [Real.log_neg h1ε_pos (sub_lt_self 1 hε0)]) (by exact_mod_cast hm))
    (le_trans (neg_log_one_sub_le_div (by linarith)) hdiv_le)
  rw [Real.norm_eq_abs]
  exact (abs_mediumSampleApprox_sub_asympSampleApprox_le hm hε0 (by linarith) hR0 hR1).trans
    ((div_le_div_of_nonneg_right (add_le_add hu_div_le hdiv_le) hL_pos.le).trans_eq (by ring))

end AsymptoticAnalysis

/-! ### 3. Blockchain Parameter Identities and `ZMod 5` 2D-RS Verification (`results.tex`) -/

section BlockchainParameters

/-- Capacity packing theorem (`results.tex`): for `2 ≤ q` and `k' = componentDim ellB q`, a square
`k' × k'` matrix over `𝔽_q` holds at least `ellB` bits, i.e., `ellB ≤ k'^2 * log_2(q)`. -/
theorem capacity_packing_le {ellB q : ℕ} (hq : 2 ≤ q) :
    (ellB : ℝ) ≤ ((componentDim ellB q : ℝ) ^ 2) * Real.logb 2 (q : ℝ) := by
  have hlog_pos : 0 < Real.logb 2 (q : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hq))
  have hceil : Real.sqrt ((ellB : ℝ) / Real.logb 2 (q : ℝ)) ≤ (componentDim ellB q : ℝ) := by
    rw [componentDim_def]; exact Nat.le_ceil _
  have hsq : (ellB : ℝ) / Real.logb 2 (q : ℝ) ≤ (componentDim ellB q : ℝ) ^ 2 :=
    (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg ellB) hlog_pos.le)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hceil 2)
  exact (div_le_iff₀ hlog_pos).mp hsq

private lemma logb_two_pow (b : ℕ) : Real.logb 2 ((2 ^ b : ℕ) : ℝ) = (b : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 b]
  exact Real.logb_rpow (by norm_num) (by norm_num)

/-- Integer capacity packing theorem for binary extension fields `q = 2^b` (`0 < b`). -/
theorem capacity_packing_two_pow {ellB b : ℕ} (hb : 0 < b) :
    ellB ≤ (componentDim ellB (2 ^ b)) ^ 2 * b := by
  have hq : 2 ≤ 2 ^ b := (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) hb)
  have hreal := capacity_packing_le (ellB := ellB) hq
  rw [logb_two_pow] at hreal
  exact_mod_cast hreal

/-- Exact download cost decomposition (`results.tex`): for `0 < k'`, `0 < n'`, and
`R' = k' / n'`, `downloadedDataBits` splits into `blockHeaderBits` plus `s` per-query symbol and
Merkle-proof payloads. -/
theorem downloadedDataBits_eq_decomposition {ellH k' n' s q : ℕ} {R' : ℝ}
    (hk' : 0 < k') (hn' : 0 < n') (hR' : R' = (k' : ℝ) / (n' : ℝ)) :
    downloadedDataBits ellH k' s q R' =
      blockHeaderBits ellH n' +
        (s : ℝ) * ((Nat.ceil (Real.logb 2 (q : ℝ)) : ℝ) +
          (ellH : ℝ) * (Nat.ceil (Real.logb 2 (n' : ℝ)) : ℝ)) := by
  have hdiv : (k' : ℝ) / R' = (n' : ℝ) := by
    rw [hR']; field_simp [Nat.cast_ne_zero.mpr hk'.ne', Nat.cast_ne_zero.mpr hn'.ne']
  rw [downloadedDataBits_def, blockHeaderBits_def, hdiv]

private lemma componentDim_two_pow_eq {ellB b k' : ℕ} (hb : 0 < b) (hk' : 1 ≤ k')
    (hlo : (k' - 1) ^ 2 * b < ellB) (hhi : ellB ≤ k' ^ 2 * b) :
    componentDim ellB (2 ^ b) = k' := by
  rw [componentDim_def, logb_two_pow, Nat.ceil_eq_iff (by omega : k' ≠ 0)]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · rw [Real.lt_sqrt (Nat.cast_nonneg (k' - 1)), lt_div_iff₀ hb_pos, ← Nat.cast_pow, ← Nat.cast_mul]
    exact_mod_cast hlo
  · rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg k', (div_le_iff₀ hb_pos).mpr (by exact_mod_cast hhi)⟩

private lemma ceil_logb_two_eq_of_lt_le {n' k : ℕ} (hk : 1 ≤ k)
    (hlo : 2 ^ (k - 1) < n') (hhi : n' ≤ 2 ^ k) :
    Nat.ceil (Real.logb 2 (n' : ℝ)) = k := by
  rw [Nat.ceil_eq_iff (by omega : k ≠ 0)]
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hlo)
  constructor
  · rw [Real.lt_logb_iff_rpow_lt (by norm_num) hn'_pos, Real.rpow_natCast]
    exact_mod_cast hlo
  · rw [Real.logb_le_iff_le_rpow (by norm_num) hn'_pos, Real.rpow_natCast]
    exact_mod_cast hhi

/-- Ethereum `600,000`-bit block benchmark (`q = 2^256`): `componentDim 600000 (2^256) = 49`. -/
theorem ethereum_componentDim_q256 : componentDim 600000 (2 ^ 256) = 49 :=
  componentDim_two_pow_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Ethereum `600,000`-bit block benchmark (`q = 2^2048`): `componentDim 600000 (2^2048) = 18`. -/
theorem ethereum_componentDim_q2048 : componentDim 600000 (2 ^ 2048) = 18 :=
  componentDim_two_pow_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete Ethereum download-cost benchmark (`q = 2^2048, k' = 18, n' = 61, s = 16, ℓ_H = 256`,
`results.tex`): header size is `31232` bits and total light-node download is `88576` bits
(`11.072` kB at `8000` bits/kB). -/
theorem ethereum_downloadedDataBits_q2048 :
    blockHeaderBits 256 61 = 31232 ∧
      downloadedDataBits 256 18 16 (2 ^ 2048) ((18 : ℝ) / 61) = 88576 := by
  refine ⟨by rw [blockHeaderBits_def]; norm_num, ?_⟩
  rw [downloadedDataBits_eq_decomposition (k' := 18) (n' := 61) (by norm_num) (by norm_num)
      (by norm_num),
    blockHeaderBits_def, logb_two_pow,
    ceil_logb_two_eq_of_lt_le (n' := 61) (k := 6) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

section ConcreteBenchmark

local instance instFactPrimeFiveSimplified : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma injective_cast_fin_four_zmod_five :
    Function.Injective (fun i : Fin 4 ↦ (i.val : ZMod 5)) := by
  intro i j hij
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact Fin.ext hval

/-- Non-degenerate `[16, 4, 9]_5` two-dimensional Reed–Solomon concrete benchmark over `ZMod 5`
(`n' = 4, k' = 2, n = 16, d_min = 9`), checking the recovery fraction `1 / 2`, `[0, 1]` bounds on
`simplifiedSuccessProb 16 m 2 9`, the undecodable expected-sample regime at `m = 1`, and the
decodable expected-sample regime at `m = 16`. -/
theorem zmod5_twoDRS_benchmark (m : ℕ) :
    Module.finrank (ZMod 5)
        (reedSolomonProductCode (fun i : Fin 4 ↦ (i.val : ZMod 5))
          (fun j : Fin 4 ↦ (j.val : ZMod 5)) 2 2) = 4 ∧
      Set.hammingMinDist
        (reedSolomonProductCode (fun i : Fin 4 ↦ (i.val : ZMod 5))
          (fun j : Fin 4 ↦ (j.val : ZMod 5)) 2 2 : Set (Fin 4 × Fin 4 → ZMod 5)) = 9 ∧
      twoDRSMinRecoveryFrac 4 2 = 1 / 2 ∧
      (0 ≤ simplifiedSuccessProb 16 m 2 9 ∧ simplifiedSuccessProb 16 m 2 9 ≤ 1) ∧
      simplifiedSuccessProb 16 1 2 9 = 1 ∧
      (9 : ℝ) ≤ expectedDistinctSamples 16 16 2 := by
  refine ⟨finrank_reedSolomonProductCode_fin_four_zmod_five,
    hammingMinDist_reedSolomonProductCode_fin_four_zmod_five,
    by rw [twoDRSMinRecoveryFrac_def]; norm_num,
    ⟨simplifiedSuccessProb_nonneg 16 m 2 9, simplifiedSuccessProb_le_one 16 m 2 9⟩,
    simplifiedSuccessProb_lt (by rw [expectedDistinctSamples_def]; norm_num), ?_⟩
  rw [expectedDistinctSamples_def]; norm_num

/-- Jointly satisfiable non-degenerate `[16, 9, 4]_5` witness (`n' = 4, k' = 3, m = 2, s = 12`)
for `prop_probability_twoDRS`: verifies `d_min = 4`, `gN = 13`, `x* = 15 ≥ gN`, and exact
agreement with `groupCouponMeasure J 2 12` evasion probability `909 / 207025 ∈ (0, 1)`. -/
theorem prop_probability_twoDRS_witness :
    let α : Fin 4 → ZMod 5 := fun i ↦ (i.val : ZMod 5)
    let J : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p ≠ (3, 3)
    let D : Finset (Fin 4 × Fin 4) := {(0, 0), (0, 1), (0, 2)}
    Set.hammingMinDist (reedSolomonProductCode α α 3 3 : Set (Fin 4 × Fin 4 → ZMod 5)) = 4 ∧
      twoDRSMinRecoveryFrac 4 3 = 13 / 16 ∧
      expectedDistinctSamples 16 2 12 = 15 ∧
      J.card = 15 ∧ D ⊆ J ∧ D.card = 15 - 13 + 1 ∧
      simplifiedSuccessProb 16 2 12 13 =
        (groupCouponMeasure J 2 12).real {ω | ∃ i : Fin 2, Disjoint (ω i) D} ∧
      simplifiedSuccessProb 16 2 12 13 = 909 / 207025 ∧
      0 < simplifiedSuccessProb 16 2 12 13 ∧ simplifiedSuccessProb 16 2 12 13 < 1 := by
  dsimp only
  have hbr := prop_probability_twoDRS injective_cast_fin_four_zmod_five (k' := 3) (m := 2) (s := 12)
    (by omega) (by omega) (by norm_num)
  have hx : expectedDistinctSamples (4 ^ 2) 2 12 = ((15 : ℕ) : ℝ) := by
    rw [expectedDistinctSamples_def]; norm_num
  have hJ : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p ≠ (3, 3)).card = 15 := by decide
  have hDJ : ({(0, 0), (0, 1), (0, 2)} : Finset (Fin 4 × Fin 4)) ⊆
      Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p ≠ (3, 3) := by decide
  have hD : ({(0, 0), (0, 1), (0, 2)} : Finset (Fin 4 × Fin 4)).card = 15 - 13 + 1 := by decide
  have hgx : (4 ^ 2 - (4 - 3 + 1) ^ 2 + 1) ≤ 15 := by decide
  have heq := hbr.2.2.2.2.2.2.2 hx hgx hJ hDJ hD (by decide)
  have hval : simplifiedSuccessProb 16 2 12 13 = 909 / 207025 := by
    have hc12 : Nat.choose 12 12 = 1 := by decide
    have hrc15 : realChoose 15 12 = 455 := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, realChoose_natCast]
      exact_mod_cast (by decide : Nat.choose 15 12 = 455)
    have hx16 : expectedDistinctSamples 16 2 12 = 15 := by simpa using hx
    rw [prop_probability_case_ge (by rw [expectedDistinctSamples_def]; norm_num), hx16, hrc15, hc12]
    norm_num
  have hfrac : twoDRSMinRecoveryFrac 4 3 = 13 / 16 := by
    rw [twoDRSMinRecoveryFrac_def]; norm_num
  refine ⟨by simpa using hbr.1, hfrac, by simpa using hx, hJ, hDJ, hD, by simpa using heq, hval,
    ?_, ?_⟩ <;> · rw [hval]; norm_num

end ConcreteBenchmark

end BlockchainParameters

end Papers.arxiv_2201_08261

end
