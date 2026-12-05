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

/-!
# Exact ASBK Protocol Analysis, 2D-RS Recovery Thresholds, and Statement Discrepancies

This module formalizes the mathematical background and exact protocol analysis from Sections II
and III (`background.tex`, `buterin.tex`) of Paolo Santini, Giulia Rafaiani, Massimo Battaglioni,
Franco Chiaraluce, and Marco Baldi, *Optimization of a Reed-Solomon code-based protocol against
blockchain data availability attacks* (`arXiv:2201.08261v1`), inside
`namespace Papers.arxiv_2201_08261` under standard Lean axioms.

## Main declarations

* **Group-drawing coupon collector (`background.tex`, )**:
  `groupCoupon_expect_intersect`, `groupCoupon_expect_univ`, `erratum_mean_t_eq_iff`,
  `erratum_mean_t_counterexample`, `groupCoupon_strictCDF_eq`, `groupCoupon_strictCDF_eq_sum`,
  `groupCoupon_strictCDF_eq_one_of_gt`.
* **1D/2D Reed–Solomon product code recovery (`background.tex`, `buterin.tex`,
  )**:
  `oneDRS_erasure_recovery`, `twoDRS_code_params`, `twoDRS_sharp_erasure_limit`,
  `twoDRSMinRecoveryFrac_bounds`, `twoDRSMinRecoveryFrac_identities`,
  `twoDRSMinRecoveryFrac_sub_asymp`, `twoDRS_asymp_bound`, `twoDRS_halfRate_erasure_limit`.
* **Exact ASBK undecodability, evasion, and threshold repair (`buterin.tex`, )**:
  `revealedFraction_lt_iff_lt_noDecThreshold`, `noDecThreshold_eq_natCast`,
  `noDecThreshold_eq_sub`, `noDecThreshold_eq_zero_of_le`, `revealedFraction_lt_gamma_iff`,
  `prNoDec_eq_zero_of_le`, `prNoDec_eq_measure_undecodable`,
  `prNoDec_eq_measure_undecodable_twoDRS`,
  `erratum_noDec_threshold_counterexample`, `min_withheld_undecodable`,
  `min_withheld_undecodable_le_count`, `prDenyOfCount_eq_measure_exists_disjoint`,
  `adversarialSuccessProb_partition`, `adversarialSuccessProb_one_sub`,
  `adversarialSuccessProb_mem_Icc`, `le_adversarialSuccessProb_left`,
  `le_adversarialSuccessProb_right`, `adversarialSuccessProb_mono`,
  `asbk_zmod5_protocol_witness`.

## Source correspondence

* `background.tex`: , ,
  , .
* `buterin.tex`: ,
  , .

## Formalization notes

1. `background.tex:24-27`: states `<t> = v(1 - (1 - z/v)^y)` using the full
   population size `v = |V|` instead of the target subset size `w = |W|`; this holds iff
   `W = V ∨ m = 0 ∨ s = 0` (`erratum_mean_t_eq_iff`) and fails already for `V = Finset.univ` on
   `Fin 4`, `W = {0, 1}`, `m = 1`, `s = 2` (`erratum_mean_t_counterexample`: true mean `1 ≠ 2`).
2. `buterin.tex:87`: instructs plugging `x = (γ + β - 1)n - 1` into strict CDF
    `Pr[t < x]`, which drops the boundary value `t = (γ + β - 1)n - 1`
   where `φ < γ` still holds. The sharp threshold is `noDecThreshold γ β n = ⌈(γ + β - 1)n⌉`
   (`prNoDec_eq_measure_undecodable`), and `erratum_noDec_threshold_counterexample` demonstrates
   strict discrepancy (`1 / 36 ≠ 89 / 324`) on a `3 × 3` 2D-RS code over `ZMod 5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_08261

open CodingTheory ProbabilityTheory TauCeti MeasureTheory

/-! ### 1. Group-Drawing Coupon Collector Moments and Strict CDF (`background.tex`) -/

section GroupCoupon

/-- Exact expected intersection size `E[|W ∩ ⋃ᵢ Jᵢ|] = |W|(1 - (1 - s/|V|)^m)` for `m`
independent uniform `s`-subset draws from `V` (`background.tex`, ). -/
theorem groupCoupon_expect_intersect {α : Type*} [DecidableEq α] {V W : Finset α} {m s : ℕ}
    (hWV : W ⊆ V) (hV : 0 < V.card) (hs : s ≤ V.card) :
    ∫ ω, (groupCouponCount W m ω : ℝ) ∂groupCouponMeasure V m s =
      (W.card : ℝ) * (1 - (1 - (s : ℝ) / (V.card : ℝ)) ^ m) :=
  integral_groupCouponCount hWV hV hs

/-- When `W = V`, the expected collected count matches `|V|(1 - (1 - s/|V|)^m)`
(`background.tex`, ). -/
theorem groupCoupon_expect_univ {α : Type*} [DecidableEq α] {V : Finset α} {m s : ℕ}
    (hV : 0 < V.card) (hs : s ≤ V.card) :
    ∫ ω, (groupCouponCount V m ω : ℝ) ∂groupCouponMeasure V m s =
      (V.card : ℝ) * (1 - (1 - (s : ℝ) / (V.card : ℝ)) ^ m) :=
  groupCoupon_expect_intersect Finset.Subset.rfl hV hs

/-- Characterization of when the full-population formula in `eq:mean_t` equals the true expected
intersection count `E[|W ∩ ⋃ᵢ Jᵢ|]`: equality holds if and only if `W = V`, `m = 0`, or `s = 0`.
-/
theorem erratum_mean_t_eq_iff {α : Type*} [DecidableEq α] {V W : Finset α} {m s : ℕ}
    (hWV : W ⊆ V) (hV : 0 < V.card) (hs : s ≤ V.card) :
    (V.card : ℝ) * (1 - (1 - (s : ℝ) / (V.card : ℝ)) ^ m) =
        ∫ ω, (groupCouponCount W m ω : ℝ) ∂groupCouponMeasure V m s ↔
      W = V ∨ m = 0 ∨ s = 0 := by
  rw [groupCoupon_expect_intersect hWV hV hs]
  constructor
  · intro heq
    by_cases hm : m = 0
    · exact Or.inr (Or.inl hm)
    · by_cases hs0 : s = 0
      · exact Or.inr (Or.inr hs0)
      · left
        have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
        have hs_le : (s : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hs
        have hbase_lt : 1 - (s : ℝ) / (V.card : ℝ) < 1 := by
          have : 0 < (s : ℝ) / (V.card : ℝ) := div_pos hs_pos hVpos
          linarith
        have hbase_nn : 0 ≤ 1 - (s : ℝ) / (V.card : ℝ) := by
          have : (s : ℝ) / (V.card : ℝ) ≤ 1 := (div_le_one hVpos).mpr hs_le
          linarith
        have hpow_lt : (1 - (s : ℝ) / (V.card : ℝ)) ^ m < 1 := pow_lt_one₀ hbase_nn hbase_lt hm
        have hfac_ne : 1 - (1 - (s : ℝ) / (V.card : ℝ)) ^ m ≠ 0 := sub_ne_zero.mpr hpow_lt.ne'
        have hcard_real : (V.card : ℝ) = (W.card : ℝ) := mul_right_cancel₀ hfac_ne heq
        have hcard : W.card = V.card := by exact_mod_cast hcard_real.symm
        exact Finset.eq_of_subset_of_card_le hWV hcard.ge
  · rintro (rfl | rfl | rfl)
    · rfl
    · simp
    · simp

/-- Genuine real-carrier counterexample to `eq:mean_t` (`background.tex:24-27`) under all standing
assumptions: on `V = Finset.univ : Finset (Fin 4)` with `W = {0, 1}`, `y = 1`, `z = 2` (so
`0 < w < v`, `0 < y`, and `0 < z ≤ v`), the true mean is `1` while `eq:mean_t` yields `2`. -/
theorem erratum_mean_t_counterexample :
    let V : Finset (Fin 4) := Finset.univ
    let W : Finset (Fin 4) := {0, 1}
    W ⊆ V ∧ 0 < W.card ∧ W.card < V.card ∧ 0 < (1 : ℕ) ∧ 0 < (2 : ℕ) ∧ 2 ≤ V.card ∧
      ∫ ω, (groupCouponCount W 1 ω : ℝ) ∂groupCouponMeasure V 1 2 = 1 ∧
      (V.card : ℝ) * (1 - (1 - (2 : ℝ) / (V.card : ℝ)) ^ 1) = 2 ∧
      ∫ ω, (groupCouponCount W 1 ω : ℝ) ∂groupCouponMeasure V 1 2 ≠
        (V.card : ℝ) * (1 - (1 - (2 : ℝ) / (V.card : ℝ)) ^ 1) := by
  dsimp only
  have hWV : ({0, 1} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
  have hVcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  have hWcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hmean :
      ∫ ω, (groupCouponCount ({0, 1} : Finset (Fin 4)) 1 ω : ℝ)
        ∂groupCouponMeasure (Finset.univ : Finset (Fin 4)) 1 2 = 1 := by
    rw [groupCoupon_expect_intersect hWV (by omega) (by omega), hVcard, hWcard]
    norm_num
  have hpaper :
      ((Finset.univ : Finset (Fin 4)).card : ℝ) *
        (1 - (1 - (2 : ℝ) / ((Finset.univ : Finset (Fin 4)).card : ℝ)) ^ 1) = 2 := by
    rw [hVcard]
    norm_num
  refine ⟨hWV, by omega, by omega, by omega, by omega, by omega, hmean, hpaper, ?_⟩
  rw [hmean, hpaper]
  norm_num

/-- Exact strict cumulative distribution `Pr[groupCouponCount W m ω < x]` equals
`if x = 0 then 0 else stadjeGroupProb (x - 1) W.card V.card m s` (`background.tex`,
). -/
theorem groupCoupon_strictCDF_eq {α : Type*} [DecidableEq α] {V W : Finset α} {m s x : ℕ}
    (hWV : W ⊆ V) (hs : s ≤ V.card) (hx : x ≤ W.card) :
    (groupCouponMeasure V m s).real {ω | groupCouponCount W m ω < x} =
      if x = 0 then 0 else stadjeGroupProb (x - 1) W.card V.card m s :=
  groupCouponMeasure_real_count_lt hWV hs hx

/-- Exact single-sum alternating binomial form (`background.tex`, ) for
`Pr[groupCouponCount W m ω < x]` when `x ≤ W.card`. -/
theorem groupCoupon_strictCDF_eq_sum {α : Type*} [DecidableEq α] {V W : Finset α} {m s x : ℕ}
    (hWV : W ⊆ V) (hs : s ≤ V.card) (hx : x ≤ W.card) :
    (groupCouponMeasure V m s).real {ω | groupCouponCount W m ω < x} =
      ∑ i ∈ Finset.range x,
        (-1 : ℝ) ^ (x - i + 1) * (W.card.choose i : ℝ) *
          ((W.card - i - 1).choose (W.card - x) : ℝ) *
          (((V.card - W.card + i).choose s : ℝ) / (V.card.choose s : ℝ)) ^ m :=
  groupCouponMeasure_real_count_lt_eq_sum hWV hs hx

/-- Whenever the threshold `x` exceeds `W.card`, `Pr[groupCouponCount W m ω < x] = 1`. -/
theorem groupCoupon_strictCDF_eq_one_of_gt {α : Type*} [DecidableEq α] {V W : Finset α}
    {m s x : ℕ} (hs : s ≤ V.card) (hx : W.card < x) :
    (groupCouponMeasure V m s).real {ω | groupCouponCount W m ω < x} = 1 :=
  groupCouponMeasure_real_count_lt_of_gt hs hx

end GroupCoupon

/-! ### 2. 1D and 2D Reed–Solomon Product Code Recovery Thresholds
(`background.tex`, `buterin.tex`) -/

section ReedSolomonRecovery

/-- One-dimensional Reed–Solomon evaluation code parameters and erasure recovery up to `n - k`
erasures (`background.tex`, ). -/
theorem oneDRS_erasure_recovery {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    Module.finrank F (reedSolomonCode α k) = k ∧
      Set.hammingMinDist (reedSolomonCode α k : Set (Fin n → F)) = n - k + 1 ∧
      ∀ S : Set (Fin n), Sᶜ.ncard ≤ n - k →
        Function.Injective (fun x : reedSolomonCode α k ↦ fun p : S ↦ x.1 p.1) := by
  have hk' : k ≤ Fintype.card (Fin n) := by simpa using hk
  refine ⟨finrank_reedSolomonCode hα hk', ?_, ?_⟩
  · simpa using hammingMinDist_reedSolomonCode hα hk1 hk'
  · intro S hS
    refine Set.injective_restrict_of_ncard_compl_lt_hammingMinDist
      (C := (reedSolomonCode α k : Set (Fin n → F))) ?_
    rw [show (reedSolomonCode α k : Set (Fin n → F)).hammingMinDist = n - k + 1 by
      simpa using hammingMinDist_reedSolomonCode hα hk1 hk']
    omega

/-- Exact dimension `k' ^ 2`, minimum distance `(n' - k' + 1) ^ 2`, and unique erasure recovery
from up to `(n' - k' + 1) ^ 2 - 1` erasures for symmetric 2D Reed–Solomon product codes
(`buterin.tex:31-35`). -/
theorem twoDRS_code_params {F : Type*} [Field F] [DecidableEq F] {n' k' : ℕ}
    {α : Fin n' → F} (hα : Function.Injective α) (hk1 : 1 ≤ k') (hk : k' ≤ n') :
    Module.finrank F (reedSolomonProductCode α α k' k') = k' ^ 2 ∧
      Set.hammingMinDist
        (reedSolomonProductCode α α k' k' : Set (Fin n' × Fin n' → F)) =
          (n' - k' + 1) ^ 2 ∧
      ∀ S : Set (Fin n' × Fin n'), Sᶜ.ncard ≤ (n' - k' + 1) ^ 2 - 1 →
        Function.Injective
          (fun x : reedSolomonProductCode α α k' k' ↦ fun p : S ↦ x.1 p.1) := by
  have hk' : k' ≤ Fintype.card (Fin n') := by simpa using hk
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_reedSolomonProductCode hα hα hk' hk', sq]
  · rw [hammingMinDist_reedSolomonProductCode hα hα hk1 hk' hk1 hk', Fintype.card_fin, sq]
  · intro S hS
    have hpos : 1 ≤ (n' - k' + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    refine injective_restrict_reedSolomonProductCode hα hα hk1 hk' hk1 hk' ?_
    rw [Fintype.card_fin, ← sq]
    omega

/-- Sharpness of the 2D-RS erasure bound: there exists an erasure finset `E` of cardinality
`(n' - k' + 1) ^ 2` preventing unique codeword recovery (`buterin.tex:34`). -/
theorem twoDRS_sharp_erasure_limit {F : Type*} [Field F] {n' k' : ℕ}
    {α : Fin n' → F} (hα : Function.Injective α) (hk1 : 1 ≤ k') (hk : k' ≤ n') :
    ∃ E : Finset (Fin n' × Fin n'),
      E.card = (n' - k' + 1) ^ 2 ∧
      ¬ Function.Injective
        (fun x : reedSolomonProductCode α α k' k' ↦
          fun p : ↥((E : Set (Fin n' × Fin n'))ᶜ) ↦ x.1 p.1) := by
  have hk' : k' ≤ Fintype.card (Fin n') := by simpa using hk
  obtain ⟨E, hcard, hnot⟩ :=
    exists_erasure_finset_not_injective_reedSolomonProductCode hα hα hk1 hk' hk1 hk'
  refine ⟨E, ?_, hnot⟩
  simpa [sq] using hcard

/-- Basic range bounds `0 < twoDRSMinRecoveryFrac n' k' ≤ 1` for `1 ≤ k' ≤ n'`. -/
theorem twoDRSMinRecoveryFrac_bounds {n' k' : ℕ} (hk1 : 1 ≤ k') (hk : k' ≤ n') :
    0 < twoDRSMinRecoveryFrac n' k' ∧ twoDRSMinRecoveryFrac n' k' ≤ 1 := by
  have hsub : n' - k' + 1 ≤ n' := by omega
  have hsq : (n' - k' + 1) ^ 2 ≤ n' ^ 2 := Nat.pow_le_pow_left hsub 2
  have hn_pos : (0 : ℝ) < (n' : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  rw [twoDRSMinRecoveryFrac_def]
  constructor
  · refine div_pos (Nat.cast_pos.mpr ?_) hn_pos
    omega
  · rw [div_le_one hn_pos]
    exact_mod_cast (show n' ^ 2 - (n' - k' + 1) ^ 2 + 1 ≤ n' ^ 2 by
      have : 1 ≤ (n' - k' + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega)

/-- Exact finite-length identities for the 2D-RS recovery threshold `twoDRSMinRecoveryFrac`
(`buterin.tex`, ): numerator count, normalized rate expression, and exact
erasure-capacity fraction `1 - γ`. -/
theorem twoDRSMinRecoveryFrac_identities {n' k' : ℕ} (hk1 : 1 ≤ k') (hk : k' ≤ n') :
    twoDRSMinRecoveryFrac n' k' * ((n' : ℝ) ^ 2) =
        ((n' ^ 2 - (n' - k' + 1) ^ 2 + 1 : ℕ) : ℝ) ∧
      twoDRSMinRecoveryFrac n' k' =
        1 - (1 - (k' : ℝ) / (n' : ℝ) + 1 / (n' : ℝ)) ^ 2 + 1 / (n' : ℝ) ^ 2 ∧
      1 - twoDRSMinRecoveryFrac n' k' =
        (((n' - k' + 1) ^ 2 - 1 : ℕ) : ℝ) / (n' : ℝ) ^ 2 := by
  have hsub : n' - k' + 1 ≤ n' := by omega
  have hsq : (n' - k' + 1) ^ 2 ≤ n' ^ 2 := Nat.pow_le_pow_left hsub 2
  have hsq1 : 1 ≤ (n' - k' + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hn0 : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum1 : ((n' ^ 2 - (n' - k' + 1) ^ 2 + 1 : ℕ) : ℝ) =
      (n' : ℝ) ^ 2 - ((n' : ℝ) - (k' : ℝ) + 1) ^ 2 + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_pow, Nat.cast_add,
      Nat.cast_sub hk]
    push_cast
    rfl
  have hnum2 : (((n' - k' + 1) ^ 2 - 1 : ℕ) : ℝ) =
      ((n' : ℝ) - (k' : ℝ) + 1) ^ 2 - 1 := by
    rw [Nat.cast_sub hsq1, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hk]
    push_cast
    rfl
  rw [twoDRSMinRecoveryFrac_def]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hn0]
  · rw [hnum1]
    field_simp [hn0]
  · rw [hnum1, hnum2]
    field_simp [hn0]
    ring

/-- Exact difference between the finite-length threshold `twoDRSMinRecoveryFrac n' k'` and its
asymptotic limit `twoDRSAsympRecoveryFrac (k' / n')` (`buterin.tex`, ): the
`1 / n' ^ 2` terms cancel identically, leaving `-2 * (1 - R') / n'`. -/
theorem twoDRSMinRecoveryFrac_sub_asymp {n' k' : ℕ} (hk1 : 1 ≤ k') (hk : k' ≤ n') :
    twoDRSMinRecoveryFrac n' k' - twoDRSAsympRecoveryFrac ((k' : ℝ) / (n' : ℝ)) =
      -2 * (1 - (k' : ℝ) / (n' : ℝ)) / (n' : ℝ) := by
  have hid := (twoDRSMinRecoveryFrac_identities hk1 hk).2.1
  have hn0 : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hid, twoDRSAsympRecoveryFrac_def]
  field_simp [hn0]
  ring

/-- Uniform `O(1 / n')` convergence bound between the finite-length threshold
`twoDRSMinRecoveryFrac n' k'` and `twoDRSAsympRecoveryFrac (k' / n')` (`buterin.tex`,
). -/
theorem twoDRS_asymp_bound {n' k' : ℕ} (hk1 : 1 ≤ k') (hk : k' ≤ n') :
    |twoDRSMinRecoveryFrac n' k' - twoDRSAsympRecoveryFrac ((k' : ℝ) / (n' : ℝ))| ≤
      2 / (n' : ℝ) := by
  rw [twoDRSMinRecoveryFrac_sub_asymp hk1 hk]
  have hn_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k' : ℝ) ≤ (n' : ℝ) := Nat.cast_le.mpr hk
  have hR_le : (k' : ℝ) / (n' : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hk_le
  have hneg :
      -2 * (1 - (k' : ℝ) / (n' : ℝ)) / (n' : ℝ) =
        -(2 * (1 - (k' : ℝ) / (n' : ℝ)) / (n' : ℝ)) := by
    ring
  have hpos_term : 0 ≤ 2 * (1 - (k' : ℝ) / (n' : ℝ)) / (n' : ℝ) := by
    have h1 : 0 ≤ 1 - (k' : ℝ) / (n' : ℝ) := sub_nonneg.mpr hR_le
    positivity
  rw [hneg, abs_neg, abs_of_nonneg hpos_term]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  have h0 : 0 ≤ (k' : ℝ) / (n' : ℝ) := by positivity
  linarith

/-- Specialization to rate `R' = 1 / 2` (`n' = 2 * k'`, `buterin.tex:34` footnote): unique
recovery holds up to `(k' + 1) ^ 2 - 1` erasures, sharpness fails at `(k' + 1) ^ 2` erasures, and
the erasable fraction equals `((k' + 1) ^ 2 - 1) / (2 * k') ^ 2`. -/
theorem twoDRS_halfRate_erasure_limit {F : Type*} [Field F] {k' : ℕ}
    {α : Fin (2 * k') → F} (hα : Function.Injective α) (hk1 : 1 ≤ k') :
    1 - twoDRSMinRecoveryFrac (2 * k') k' =
        (((k' + 1) ^ 2 - 1 : ℕ) : ℝ) / ((2 * k' : ℕ) : ℝ) ^ 2 ∧
      (∀ S : Set (Fin (2 * k') × Fin (2 * k')), Sᶜ.ncard ≤ (k' + 1) ^ 2 - 1 →
        Function.Injective
          (fun x : reedSolomonProductCode α α k' k' ↦ fun p : S ↦ x.1 p.1)) ∧
      (∃ E : Finset (Fin (2 * k') × Fin (2 * k')),
        E.card = (k' + 1) ^ 2 ∧
        ¬ Function.Injective
          (fun x : reedSolomonProductCode α α k' k' ↦
            fun p : ↥((E : Set (Fin (2 * k') × Fin (2 * k')))ᶜ) ↦ x.1 p.1)) := by
  have hk : k' ≤ 2 * k' := by omega
  have hsub : 2 * k' - k' + 1 = k' + 1 := by omega
  have hsharp := twoDRS_sharp_erasure_limit hα hk1 hk
  have hid := (twoDRSMinRecoveryFrac_identities hk1 hk).2.2
  rw [hsub] at hsharp hid
  refine ⟨hid, fun S hS ↦ ?_, hsharp⟩
  have hpos : 1 ≤ (k' + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  refine injective_restrict_reedSolomonProductCode hα hα hk1 (by simp [hk]) hk1 (by simp [hk]) ?_
  rw [Fintype.card_fin, hsub, ← sq]
  omega

end ReedSolomonRecovery

/-! ### 3. Exact ASBK Protocol Analysis and Threshold Discrepancy Repair (`buterin.tex`) -/

section ASBKAnalysis

/-- For any positive length `n`, `revealedFraction n beta c < gamma` is unconditionally
equivalent to the strict integer inequality `c < noDecThreshold gamma beta n`. -/
theorem revealedFraction_lt_iff_lt_noDecThreshold {n c : ℕ} {gamma beta : ℝ} (hn : 0 < n) :
    revealedFraction n beta c < gamma ↔ c < noDecThreshold gamma beta n := by
  rw [revealedFraction_def, noDecThreshold_def, Nat.lt_ceil]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro h
    have hmul : (1 - beta + (c : ℝ) / (n : ℝ)) * (n : ℝ) < gamma * (n : ℝ) :=
      mul_lt_mul_of_pos_right h hn_pos
    rw [add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  · intro h
    have hdiv : (c : ℝ) / (n : ℝ) < gamma + beta - 1 := (div_lt_iff₀ hn_pos).mpr h
    linarith

/-- Whenever `(gamma + beta - 1) * n` equals a natural number `M`, `noDecThreshold gamma beta n`
equals `M`. -/
theorem noDecThreshold_eq_natCast {n M : ℕ} {gamma beta : ℝ}
    (hM : (gamma + beta - 1) * (n : ℝ) = (M : ℝ)) :
    noDecThreshold gamma beta n = M := by
  rw [noDecThreshold_def, hM, Nat.ceil_natCast]

/-- Whenever `gamma = gN / n` and `beta = w / n` with `0 < n` and `n ≤ gN + w`, the strict
threshold `noDecThreshold gamma beta n` equals the natural integer `gN + w - n`. -/
theorem noDecThreshold_eq_sub {n w gN : ℕ} {gamma beta : ℝ} (hn : 0 < n)
    (hgamma : gamma = (gN : ℝ) / (n : ℝ)) (hbeta : beta = (w : ℝ) / (n : ℝ))
    (hle : n ≤ gN + w) :
    noDecThreshold gamma beta n = gN + w - n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [noDecThreshold_def, hgamma, hbeta]
  have heq : ((gN : ℝ) / (n : ℝ) + (w : ℝ) / (n : ℝ) - 1) * (n : ℝ) =
      ((gN + w - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_add]
    field_simp [hn0]
  rw [heq, Nat.ceil_natCast]

/-- Whenever `gamma = gN / n` and `beta = w / n` with `0 < n` and `gN + w ≤ n`, the strict
threshold `noDecThreshold gamma beta n` vanishes (`0`). -/
theorem noDecThreshold_eq_zero_of_le {n w gN : ℕ} {gamma beta : ℝ} (hn : 0 < n)
    (hgamma : gamma = (gN : ℝ) / (n : ℝ)) (hbeta : beta = (w : ℝ) / (n : ℝ))
    (hle : gN + w ≤ n) :
    noDecThreshold gamma beta n = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [noDecThreshold_def, hgamma, hbeta, Nat.ceil_eq_zero]
  have hval : ((gN : ℝ) / (n : ℝ) + (w : ℝ) / (n : ℝ) - 1) * (n : ℝ) =
      (gN : ℝ) + (w : ℝ) - (n : ℝ) := by
    field_simp [hn0]
  rw [hval]
  have hcast : (gN : ℝ) + (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  linarith

/-- Equivalence between ASBK Condition A (`φ < γ`), available symbol count falling below the 2D-RS
minimum recovery count `n'^2 - (n' - k' + 1)^2 + 1`, and `groupCouponCount E m ω < noDecThreshold`
(`buterin.tex`, ). -/
theorem revealedFraction_lt_gamma_iff {α : Type*} [DecidableEq α] {V E : Finset α}
    {n' k' m : ℕ} (hk1 : 1 ≤ k') (hk : k' ≤ n') (hV : V.card = n' ^ 2) (hEV : E ⊆ V)
    (ω : Fin m → Finset α) :
    let n := n' ^ 2
    let w := E.card
    let gamma := twoDRSMinRecoveryFrac n' k'
    let beta := (w : ℝ) / (n : ℝ)
    let t := groupCouponCount E m ω
    (revealedFraction n beta t < gamma ↔
        n - w + t < n' ^ 2 - (n' - k' + 1) ^ 2 + 1) ∧
      (revealedFraction n beta t < gamma ↔ t < noDecThreshold gamma beta n) := by
  dsimp only
  have hn_pos : 0 < n' ^ 2 := Nat.pow_pos (by omega)
  have hw_le : E.card ≤ n' ^ 2 := hV ▸ Finset.card_le_card hEV
  refine ⟨?_, revealedFraction_lt_iff_lt_noDecThreshold hn_pos⟩
  rw [revealedFraction_def, twoDRSMinRecoveryFrac_def]
  have hn_real : (0 : ℝ) < ((n' ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsub :
      1 - (E.card : ℝ) / ((n' ^ 2 : ℕ) : ℝ) + (groupCouponCount E m ω : ℝ) / ((n' ^ 2 : ℕ) : ℝ) =
        ((n' ^ 2 - E.card + groupCouponCount E m ω : ℕ) : ℝ) / ((n' ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hw_le]
    field_simp [hn_real.ne']
  rw [hsub, show ((n' : ℝ) ^ 2) = ((n' ^ 2 : ℕ) : ℝ) by push_cast; rfl,
    div_lt_div_iff_of_pos_right hn_real]
  exact_mod_cast Iff.rfl

/-- Whenever `gN + w ≤ n` (so `1 - β ≥ γ` and full nodes can decode even before sampling),
`prNoDec n m s w gamma beta = 0`. -/
theorem prNoDec_eq_zero_of_le {n m s w gN : ℕ} {gamma beta : ℝ} (hn : 0 < n)
    (hgamma : gamma = (gN : ℝ) / (n : ℝ)) (hbeta : beta = (w : ℝ) / (n : ℝ))
    (hle : gN + w ≤ n) :
    prNoDec n m s w gamma beta = 0 := by
  rw [prNoDec_def, noDecThreshold_eq_zero_of_le hn hgamma hbeta hle, ite_eq_left rfl]

/-- Sharp repair of `buterin.tex:87`: the exact probability of Condition A (`φ < γ`) under
`groupCouponMeasure V m s` equals `prNoDec n m s w gamma beta` (evaluating Stadje's strict CDF
at `noDecThreshold gamma beta n = ⌈(γ + β - 1)n⌉`), holding unconditionally for all `gN ≤ n`
and `E ⊆ V` (including `gN + w ≤ n` where both sides vanish). -/
theorem prNoDec_eq_measure_undecodable {α : Type*} [DecidableEq α] {V E : Finset α}
    {n m s w gN : ℕ} {gamma beta : ℝ} (hV : V.card = n) (hn : 0 < n) (hEV : E ⊆ V)
    (hE : E.card = w) (hs : s ≤ n) (hgamma : gamma = (gN : ℝ) / (n : ℝ))
    (hbeta : beta = (w : ℝ) / (n : ℝ)) (hgN : gN ≤ n) :
    (groupCouponMeasure V m s).real
        {ω | revealedFraction n beta (groupCouponCount E m ω) < gamma} =
      prNoDec n m s w gamma beta := by
  have hevent :
      {ω : Fin m → Finset α | revealedFraction n beta (groupCouponCount E m ω) < gamma} =
        {ω : Fin m → Finset α | groupCouponCount E m ω < noDecThreshold gamma beta n} := by
    ext ω
    exact revealedFraction_lt_iff_lt_noDecThreshold hn
  rcases le_or_gt n (gN + w) with hle | hlt
  · have hthresh : noDecThreshold gamma beta n ≤ E.card := by
      rw [noDecThreshold_eq_sub hn hgamma hbeta hle, hE]
      omega
    rw [hevent, prNoDec_def, ← hV, ← hE]
    exact groupCoupon_strictCDF_eq hEV (hV.symm ▸ hs) (hV.symm ▸ hthresh)
  · have hzero : noDecThreshold gamma beta n = 0 :=
      noDecThreshold_eq_zero_of_le hn hgamma hbeta hlt.le
    have hempty :
        {ω : Fin m → Finset α | groupCouponCount E m ω < noDecThreshold gamma beta n} = ∅ := by
      ext ω
      simp [hzero]
    rw [hevent, hempty, measureReal_empty, prNoDec_eq_zero_of_le hn hgamma hbeta hlt.le]

/-- Specialization of `prNoDec_eq_measure_undecodable` to a symmetric `n' × n'` 2D-RS code with
component dimension `1 ≤ k' ≤ n'` and arbitrary hidden set `E ⊆ V`. -/
theorem prNoDec_eq_measure_undecodable_twoDRS {α : Type*} [DecidableEq α] {V E : Finset α}
    {n' k' m s : ℕ} (hk1 : 1 ≤ k') (hk : k' ≤ n') (hV : V.card = n' ^ 2) (hEV : E ⊆ V)
    (hs : s ≤ n' ^ 2) :
    let n := n' ^ 2
    let w := E.card
    let gamma := twoDRSMinRecoveryFrac n' k'
    let beta := (w : ℝ) / (n : ℝ)
    (groupCouponMeasure V m s).real
        {ω | revealedFraction n beta (groupCouponCount E m ω) < gamma} =
      prNoDec n m s w gamma beta := by
  dsimp only
  have hn_pos : 0 < n' ^ 2 := Nat.pow_pos (by omega)
  have hgN : n' ^ 2 - (n' - k' + 1) ^ 2 + 1 ≤ n' ^ 2 := by
    have : 1 ≤ (n' - k' + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  refine prNoDec_eq_measure_undecodable hV hn_pos hEV rfl hs ?_ rfl hgN
  rw [twoDRSMinRecoveryFrac_def]
  push_cast
  rfl

/-- Local primality fact for `5`, synthesizing `Field (ZMod 5)` in the concrete `3 × 3` 2D-RS
counterexamples and protocol witness below without exporting a global instance. -/
local instance instFactPrimeFiveProtocolAnalysis : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma injective_cast_fin_three_zmod_five :
    Function.Injective (fun i : Fin 3 ↦ (i.val : ZMod 5)) := by
  intro i j hij
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact Fin.ext hval

/-- Genuine real-carrier counterexample to `buterin.tex:87` on a `[9, 4, 4]_5` 2D-RS code: with
`n' = 3`, `k' = 2`, `E.card = 5` (`β = 5/9`), `m = 2`, and `s = 2`, the true Condition A
undecodability probability is `89 / 324` (`t < 2`), whereas `prNoDecPaper` (evaluating Stadje's
strict CDF at `(γ + β - 1)n - 1 = 1`) yields `1 / 36`, omitting `t = 1`. -/
theorem erratum_noDec_threshold_counterexample :
    let α : Fin 3 → ZMod 5 := fun i ↦ (i.val : ZMod 5)
    let V : Finset (Fin 3 × Fin 3) := Finset.univ
    let E : Finset (Fin 3 × Fin 3) :=
      Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5
    let gamma := twoDRSMinRecoveryFrac 3 2
    let beta := (E.card : ℝ) / (9 : ℝ)
    Module.finrank (ZMod 5) (reedSolomonProductCode α α 2 2) = 4 ∧
      Set.hammingMinDist
        (reedSolomonProductCode α α 2 2 : Set (Fin 3 × Fin 3 → ZMod 5)) = 4 ∧
      E ⊆ V ∧ V.card = 9 ∧ E.card = 5 ∧ 2 ≤ V.card ∧
      noDecThreshold gamma beta 9 = 2 ∧
      noDecThresholdPaper gamma beta 9 = 1 ∧
      (groupCouponMeasure V 2 2).real
        {ω | revealedFraction 9 beta (groupCouponCount E 2 ω) < gamma} = 89 / 324 ∧
      prNoDec 9 2 2 5 gamma beta = 89 / 324 ∧
      prNoDecPaper 9 2 2 5 gamma beta = 1 / 36 ∧
      prNoDecPaper 9 2 2 5 gamma beta < prNoDec 9 2 2 5 gamma beta ∧
      prNoDecPaper 9 2 2 5 gamma beta ≠
        (groupCouponMeasure V 2 2).real
          {ω | revealedFraction 9 beta (groupCouponCount E 2 ω) < gamma} := by
  dsimp only
  have hα := injective_cast_fin_three_zmod_five
  have hparams := twoDRS_code_params (k' := 2) hα (by omega) (by omega)
  have hVcard : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
  have hEcard :
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5).card = 5 := by
    decide
  have hEV :
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5) ⊆
        (Finset.univ : Finset (Fin 3 × Fin 3)) :=
    Finset.subset_univ _
  have hgamma : twoDRSMinRecoveryFrac 3 2 = ((6 : ℕ) : ℝ) / ((9 : ℕ) : ℝ) := by
    rw [twoDRSMinRecoveryFrac_def]
    norm_num
  have hbeta :
      ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5).card : ℝ) /
        (9 : ℝ) = ((5 : ℕ) : ℝ) / ((9 : ℕ) : ℝ) := by
    rw [hEcard]
    norm_num
  have hthresh :
      noDecThreshold (twoDRSMinRecoveryFrac 3 2)
        ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5).card / 9)
        9 = 2 := by
    rw [noDecThreshold_eq_sub (n := 9) (w := 5) (gN := 6) (by omega) hgamma hbeta (by omega)]
  have hthresh_paper :
      noDecThresholdPaper (twoDRSMinRecoveryFrac 3 2)
        ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5).card / 9)
        9 = 1 := by
    rw [noDecThresholdPaper_def, hthresh]
  have hc92 : Nat.choose 9 2 = 36 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc50 : Nat.choose 5 0 = 1 := by decide
  have hc51 : Nat.choose 5 1 = 5 := by decide
  have hc43 : Nat.choose 4 3 = 4 := by decide
  have hc44 : Nat.choose 4 4 = 1 := by decide
  have hc33 : Nat.choose 3 3 = 1 := by decide
  have hprNoDec :
      prNoDec 9 2 2 5 (twoDRSMinRecoveryFrac 3 2)
        ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5).card / 9) =
        89 / 324 := by
    rw [prNoDec_def, hthresh, ite_eq_right (by omega), stadjeGroupProb_pred_eq_sum (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hc50, hc43, hc42, hc92, hc51, hc33, hc52]
    norm_num
  have hprNoDec_paper :
      prNoDecPaper 9 2 2 5 (twoDRSMinRecoveryFrac 3 2)
        ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5).card / 9) =
        1 / 36 := by
    rw [prNoDecPaper_def, hthresh_paper, ite_eq_right (by omega),
      stadjeGroupProb_pred_eq_sum (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hc50, hc44, hc42, hc92]
    norm_num
  have hmeas :
      (groupCouponMeasure (Finset.univ : Finset (Fin 3 × Fin 3)) 2 2).real
        {ω | revealedFraction 9
          ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5).card / 9)
          (groupCouponCount
            (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5) 2 ω) <
          twoDRSMinRecoveryFrac 3 2} = 89 / 324 := by
    have h := prNoDec_eq_measure_undecodable (m := 2) (s := 2) hVcard (by omega) hEV hEcard
      (by omega) hgamma hbeta (by omega)
    simpa only [hEcard] using h.trans hprNoDec
  refine ⟨hparams.1, hparams.2.1, hEV, hVcard, hEcard, by omega, hthresh, hthresh_paper,
    hmeas, hprNoDec, hprNoDec_paper, ?_, ?_⟩
  · rw [hprNoDec_paper, hprNoDec]
    norm_num
  · rw [hprNoDec_paper, hmeas]
    norm_num

/-- Minimum number `d = u - gN + 1 = (φ - γ)n + 1` of withheld symbols required to prevent full
nodes from decoding when `u` symbols are available (`1 ≤ gN ≤ u`) (`buterin.tex:81-83`). -/
theorem min_withheld_undecodable {n u gN : ℕ} {phi gamma : ℝ} (hn : 0 < n) (hgN1 : 1 ≤ gN)
    (hgNu : gN ≤ u) (hphi : phi = (u : ℝ) / (n : ℝ)) (hgamma : gamma = (gN : ℝ) / (n : ℝ)) :
    let d := u - gN + 1
    (d : ℝ) = (phi - gamma) * (n : ℝ) + 1 ∧
      u - d < gN ∧
      (∀ d' : ℕ, u - d' < gN ↔ d ≤ d') ∧
      (∀ d' : ℕ, ((u : ℝ) - (d' : ℝ)) / (n : ℝ) < gamma ↔ d ≤ d') := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨?_, by omega, fun d' ↦ by omega, fun d' ↦ ?_⟩
  · rw [Nat.cast_add, Nat.cast_sub hgNu, hphi, hgamma]
    field_simp [hn_pos.ne']
    push_cast
    ring
  · rw [hgamma, div_lt_div_iff_of_pos_right hn_pos]
    constructor
    · intro h
      have hlt : (u : ℝ) < (gN : ℝ) + (d' : ℝ) := by linarith
      have hnat : u < gN + d' := by exact_mod_cast hlt
      omega
    · intro h
      have hnat : u < gN + d' := by omega
      have hlt : (u : ℝ) < (gN : ℝ) + (d' : ℝ) := by exact_mod_cast hnat
      linarith

/-- Whenever full nodes initially hold strictly fewer than `gN` symbols (`n - w < gN`) and total
available symbols suffice to decode (`gN ≤ n - w + t`), the minimum withheld count
`d = (n - w + t) - gN + 1` satisfies `d ≤ t`, so `d` symbols can indeed be selected inside
`J ∩ E` (`buterin.tex:82`). -/
theorem min_withheld_undecodable_le_count {n w t gN : ℕ} (hlt : n - w < gN)
    (hle : gN ≤ n - w + t) :
    (n - w + t) - gN + 1 ≤ t := by
  omega

/-- For a fixed set `J` of size `u` and hidden subset `D ⊆ J` of size `d`, the probability under
`groupCouponMeasure J m s` that at least one of `m` light nodes avoids `D` equals
`prDenyOfCount u d s m` (`buterin.tex:92-97`). -/
theorem prDenyOfCount_eq_measure_exists_disjoint {α : Type*} {J D : Finset α} {u d s m : ℕ}
    (hJ : J.card = u) (hD : D.card = d) (hDJ : D ⊆ J) (hs : s ≤ u) :
    (groupCouponMeasure J m s).real {ω | ∃ i : Fin m, Disjoint (ω i) D} =
      prDenyOfCount u d s m := by
  rw [prDenyOfCount_def, groupCouponMeasure_real_exists_disjoint hDJ (hJ.symm ▸ hs), hJ, hD]

/-- Exact event decomposition (`buterin.tex`, ): whenever `NoDec ⊆ Succeed` on a
probability space `(Ω, μ)` with conditional probability `pDeny` on `NoDecᶜ`,
`μ.real Succeed = adversarialSuccessProb (μ.real NoDec) pDeny`. -/
theorem adversarialSuccessProb_partition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {NoDec Succeed : Set Ω} (hNoDec : MeasurableSet NoDec)
    (hSucceed : MeasurableSet Succeed) (hSub : NoDec ⊆ Succeed) {pDeny : ℝ}
    (hCond : μ.real (Succeed ∩ NoDecᶜ) = μ.real NoDecᶜ * pDeny) :
    μ.real Succeed = adversarialSuccessProb (μ.real NoDec) pDeny := by
  have hunion : Succeed = NoDec ∪ (Succeed ∩ NoDecᶜ) := by
    ext x
    constructor
    · intro hx
      by_cases hxN : x ∈ NoDec
      · exact Or.inl hxN
      · exact Or.inr ⟨hx, hxN⟩
    · rintro (hx | ⟨hx, _⟩)
      · exact hSub hx
      · exact hx
  have hdisj : Disjoint NoDec (Succeed ∩ NoDecᶜ) :=
    Set.disjoint_left.mpr fun _ hx ⟨_, hnx⟩ ↦ hnx hx
  have hsplit : μ.real Succeed = μ.real NoDec + μ.real (Succeed ∩ NoDecᶜ) := by
    conv_lhs => rw [hunion]
    exact measureReal_union hdisj (hSucceed.inter hNoDec.compl)
  rw [adversarialSuccessProb_def, hsplit, hCond, probReal_compl_eq_one_sub hNoDec]

/-- Complement factorization `1 - adversarialSuccessProb p q = (1 - p) * (1 - q)`. -/
theorem adversarialSuccessProb_one_sub (p q : ℝ) :
    1 - adversarialSuccessProb p q = (1 - p) * (1 - q) := by
  rw [adversarialSuccessProb_def]
  ring

/-- Unit-interval invariance: if `p, q ∈ [0, 1]`, then `adversarialSuccessProb p q ∈ [0, 1]`. -/
theorem adversarialSuccessProb_mem_Icc {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    0 ≤ adversarialSuccessProb p q ∧ adversarialSuccessProb p q ≤ 1 := by
  rw [adversarialSuccessProb_def]
  constructor <;> nlinarith

/-- Lower bound `p ≤ adversarialSuccessProb p q` when `p ≤ 1` and `0 ≤ q`. -/
theorem le_adversarialSuccessProb_left {p q : ℝ} (hp1 : p ≤ 1) (hq0 : 0 ≤ q) :
    p ≤ adversarialSuccessProb p q := by
  rw [adversarialSuccessProb_def]
  nlinarith

/-- Lower bound `q ≤ adversarialSuccessProb p q` when `0 ≤ p` and `q ≤ 1`. -/
theorem le_adversarialSuccessProb_right {p q : ℝ} (hp0 : 0 ≤ p) (hq1 : q ≤ 1) :
    q ≤ adversarialSuccessProb p q := by
  rw [adversarialSuccessProb_def]
  nlinarith

/-- Monotonicity of `adversarialSuccessProb` in both arguments on `[0, 1]`. -/
theorem adversarialSuccessProb_mono {p₁ p₂ q₁ q₂ : ℝ} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂)
    (hp2 : p₂ ≤ 1) (hq1 : q₁ ≤ 1) :
    adversarialSuccessProb p₁ q₁ ≤ adversarialSuccessProb p₂ q₂ := by
  rw [adversarialSuccessProb_def, adversarialSuccessProb_def]
  have h1 : 0 ≤ (p₂ - p₁) * (1 - q₁) := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq1)
  have h2 : 0 ≤ (1 - p₂) * (q₂ - q₁) := mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr hq)
  linarith

/-- Jointly satisfiable non-degenerate ASBK protocol witness on the `[9, 4, 4]_5` 2D Reed–Solomon
product code over `ZMod 5`: instantiates the code parameters, initial erasure set `E` (`|E| = 5`),
exact undecodability probability `89 / 324`, Condition B evasion set `J` (`|J| = 6`, `t = 2`,
`d = 1`) with conditional denial probability `8 / 9`, and combined adversarial success probability
`2681 / 2916 ∈ (0, 1)`. -/
theorem asbk_zmod5_protocol_witness :
    let α : Fin 3 → ZMod 5 := fun i ↦ (i.val : ZMod 5)
    let V : Finset (Fin 3 × Fin 3) := Finset.univ
    let E : Finset (Fin 3 × Fin 3) :=
      Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5
    let J : Finset (Fin 3 × Fin 3) :=
      Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 ≤ 3 * p.1.val + p.2.val
    let D : Finset (Fin 3 × Fin 3) := {(1, 0)}
    let gamma := twoDRSMinRecoveryFrac 3 2
    let beta := (E.card : ℝ) / (9 : ℝ)
    Module.finrank (ZMod 5) (reedSolomonProductCode α α 2 2) = 4 ∧
      Set.hammingMinDist
        (reedSolomonProductCode α α 2 2 : Set (Fin 3 × Fin 3 → ZMod 5)) = 4 ∧
      E ⊆ V ∧ J ⊆ V ∧ D ⊆ J ∩ E ∧
      (V.card - E.card + (J ∩ E).card) - 6 + 1 = D.card ∧
      (groupCouponMeasure V 2 2).real
        {ω | revealedFraction 9 beta (groupCouponCount E 2 ω) < gamma} = 89 / 324 ∧
      (groupCouponMeasure J 2 2).real {ω | ∃ i : Fin 2, Disjoint (ω i) D} = 8 / 9 ∧
      adversarialSuccessProb
        (prNoDec 9 2 2 5 gamma beta) (prDenyOfCount J.card D.card 2 2) = 2681 / 2916 ∧
      0 < adversarialSuccessProb
        (prNoDec 9 2 2 5 gamma beta) (prDenyOfCount J.card D.card 2 2) ∧
      adversarialSuccessProb
        (prNoDec 9 2 2 5 gamma beta) (prDenyOfCount J.card D.card 2 2) < 1 := by
  dsimp only
  have hce := erratum_noDec_threshold_counterexample
  have hJV :
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 ≤ 3 * p.1.val + p.2.val) ⊆
        (Finset.univ : Finset (Fin 3 × Fin 3)) :=
    Finset.subset_univ _
  have hDJE :
      ({(1, 0)} : Finset (Fin 3 × Fin 3)) ⊆
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 ≤ 3 * p.1.val + p.2.val) ∩
          (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5) := by
    decide
  have hDJ :
      ({(1, 0)} : Finset (Fin 3 × Fin 3)) ⊆
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 ≤ 3 * p.1.val + p.2.val) :=
    hDJE.trans Finset.inter_subset_left
  have hJcard :
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 ≤ 3 * p.1.val + p.2.val).card = 6 := by
    decide
  have hDcard : ({(1, 0)} : Finset (Fin 3 × Fin 3)).card = 1 := by decide
  have hJEcard :
      ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 ≤ 3 * p.1.val + p.2.val) ∩
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5)).card = 2 := by
    decide
  have hd_eq :
      ((Finset.univ : Finset (Fin 3 × Fin 3)).card -
          (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5).card +
          ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 ≤ 3 * p.1.val + p.2.val) ∩
            (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
              3 * p.1.val + p.2.val < 5)).card) - 6 + 1 =
        ({(1, 0)} : Finset (Fin 3 × Fin 3)).card := by
    rw [hce.2.2.2.1, hce.2.2.2.2.1, hJEcard, hDcard]
  have hc62 : Nat.choose 6 2 = 15 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hdeny_val : prDenyOfCount 6 1 2 2 = 8 / 9 := by
    rw [prDenyOfCount_def, hc62, hc52]
    norm_num
  have hdeny_meas :
      (groupCouponMeasure
        (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 ≤ 3 * p.1.val + p.2.val) 2 2).real
        {ω | ∃ i : Fin 2, Disjoint (ω i) ({(1, 0)} : Finset (Fin 3 × Fin 3))} = 8 / 9 := by
    rw [prDenyOfCount_eq_measure_exists_disjoint hJcard hDcard hDJ (by omega), hdeny_val]
  have heps_val :
      adversarialSuccessProb
        (prNoDec 9 2 2 5 (twoDRSMinRecoveryFrac 3 2)
          ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 * p.1.val + p.2.val < 5).card / 9))
        (prDenyOfCount
          (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ 3 ≤ 3 * p.1.val + p.2.val).card
          ({(1, 0)} : Finset (Fin 3 × Fin 3)).card 2 2) = 2681 / 2916 := by
    rw [hce.2.2.2.2.2.2.2.2.2.1, hJcard, hDcard, hdeny_val, adversarialSuccessProb_def]
    norm_num
  refine ⟨hce.1, hce.2.1, hce.2.2.1, hJV, hDJE, hd_eq, hce.2.2.2.2.2.2.2.2.1, hdeny_meas,
    heps_val, ?_, ?_⟩
  · rw [heps_val]; norm_num
  · rw [heps_val]; norm_num

end ASBKAnalysis

end Papers.arxiv_2201_08261

end
