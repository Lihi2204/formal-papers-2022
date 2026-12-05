module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15418.ConvergenceInProb
public import Papers.arxiv_2205_15418.BostonMechanisms
public import Papers.arxiv_2205_15418.UrnDistributions
public import Papers.arxiv_2205_15418.LimitFunctions
public import Mathlib.Data.PNat.Basic
import Papers.arxiv_2205_15418.AdaptivePreHistory
public import Papers.arxiv_2205_15418.AdaptiveSimpleModel

/-!
# Asymptotic Analysis of the Adaptive Boston Mechanism

Section 4 of Pritchard and Wilson (`arXiv:2205.15418v1`) for Adaptive Boston under Impartial
Culture: early-round exact formulas, remaining agent/item counts (`tendstoInProb_abAgentCount`,
`tendstoInProb_abTotalCount`), the strict-antitone urn convergence theorem
(`tendsto_urnProb_geomConvProb_of_strictAnti`), empirical urn-parameter convergence
(`tendstoInProb_urnProb_abUrnParams`), round-by-round bidding and matching counts
(`tendstoInProb_abBiddingCount`, `tendstoInProb_abUnmatchedBiddingCount`,
`tendstoInProb_abMatchedBiddingCount`), obtained-rank counts (`abObtainedCount_eq_sum`,
`tendstoInProb_abObtainedCount`), and individual survival, bid-rank, joint exit-bid, and
preference-rank probabilities (`tendsto_prob_abIndiv*`, `tendsto_pnat_prob_abIndiv*`).

## Source correspondence

- `arxiv.tex`, Section 4:
  - Table 2: `adaptiveY_two_left`, `adaptiveG_one_left`,
    `adaptiveYPrime_two_left`, `adaptiveG_two_left`, `adaptiveU_two_left`.
  - : `tendstoInProb_abAgentCount`,
    `tendstoInProb_abTotalCount`.
  - Lemma 4.6 and : `tendsto_urnProb_geomConvProb_of_strictAnti`,
    `tendstoInProb_urnProb_abUrnParams`.
  -  and :
    `tendstoInProb_abBiddingCount`, `tendstoInProb_abUnmatchedBiddingCount`,
    `abMatchedBiddingCount_eq_sub`, `tendstoInProb_abMatchedBiddingCount`,
    `abObtainedCount_eq_sum`, `tendstoInProb_abObtainedCount`.
  - : `tendsto_prob_abIndivExitRound_ge`,
    `tendsto_pnat_prob_abIndivExitRound_ge`, `tendsto_prob_abIndivBidRank_eq`,
    `tendsto_pnat_prob_abIndivBidRank_eq`,
    `tendsto_prob_abIndivExitRound_eq_and_abIndivBidRank_eq`,
    `tendsto_pnat_prob_abIndivExitRound_eq_and_abIndivBidRank_eq`,
    `tendsto_prob_abIndivPrefRank_eq`, `tendsto_pnat_prob_abIndivPrefRank_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

/-! ### Early-round exact values of limiting functions -/

private lemma adaptiveYPrime_mul_adaptiveG_eq {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    adaptiveYPrime r θ * adaptiveG r θ =
      adaptiveYPrime r θ * (1 - Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ)) := by
  have hfun : adaptiveY (r + 1) = fun φ ↦
      adaptiveY r φ - Real.exp (1 - (r : ℝ)) *
        (1 - Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r φ)) := by
    ext φ; exact adaptiveY_succ hr φ
  have h1 := hasDerivAt_adaptiveY hr θ
  have h2 := (h1.const_mul (-Real.exp ((r : ℝ) - 1))).exp
  have h3 := ((hasDerivAt_const θ (1 : ℝ)).sub h2).const_mul (Real.exp (1 - (r : ℝ)))
  have hF : HasDerivAt (adaptiveY (r + 1))
      (adaptiveYPrime r θ * (1 - Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ))) θ := by
    rw [hfun]
    convert h1.sub h3 using 1
    have hexp : Real.exp (1 - (r : ℝ)) * Real.exp ((r : ℝ) - 1) = 1 := by
      rw [← Real.exp_add, show (1 - (r : ℝ)) + ((r : ℝ) - 1) = 0 by ring, Real.exp_zero]
    calc
      adaptiveYPrime r θ * (1 - Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ))
          = adaptiveYPrime r θ -
            (Real.exp (1 - (r : ℝ)) * Real.exp ((r : ℝ) - 1)) *
              Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ) * adaptiveYPrime r θ := by
            rw [hexp]; ring
      _ = adaptiveYPrime r θ -
            Real.exp (1 - (r : ℝ)) *
              (0 - Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ) *
                (-Real.exp ((r : ℝ) - 1) * adaptiveYPrime r θ)) := by ring
  have hY := hasDerivAt_adaptiveY (by omega : 1 ≤ r + 1) θ
  rw [adaptiveYPrime_succ hr] at hY
  exact hY.unique hF

private lemma adaptiveG_eq {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    adaptiveG r θ = 1 - Real.exp (-Real.exp ((r : ℝ) - 1) * adaptiveY r θ) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [adaptiveG_zero_right, adaptiveY_zero_right]
  · have hne : ∀ k, 1 ≤ k → adaptiveY k θ ≠ 0 ∧ adaptiveYPrime k θ ≠ 0 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp [adaptiveY_one_left, adaptiveYPrime_one_left, hθ]
      | succ m hm ih =>
        have hg := mul_left_cancel₀ ih.2 (adaptiveYPrime_mul_adaptiveG_eq hm θ)
        set u : ℝ := Real.exp ((m : ℝ) - 1) * adaptiveY m θ
        have hu : u ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' ih.1
        have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr hu)
        have hsub_pos : 0 < u - (1 - Real.exp (-u)) := by linarith
        have hexp : Real.exp (1 - (m : ℝ)) * u = adaptiveY m θ := by
          dsimp only [u]
          rw [← mul_assoc, ← Real.exp_add, show (1 - (m : ℝ)) + ((m : ℝ) - 1) = 0 by ring,
            Real.exp_zero, one_mul]
        have hY_pos : 0 < adaptiveY (m + 1) θ := by
          rw [adaptiveY_succ hm,
            show -Real.exp ((m : ℝ) - 1) * adaptiveY m θ = -u by dsimp only [u]; ring]
          have hmul : adaptiveY m θ - Real.exp (1 - (m : ℝ)) * (1 - Real.exp (-u)) =
              Real.exp (1 - (m : ℝ)) * (u - (1 - Real.exp (-u))) := by
            rw [← hexp]; ring
          rw [hmul]; exact mul_pos (Real.exp_pos _) hsub_pos
        have hg_ne : adaptiveG m θ ≠ 0 := by
          rw [hg, show -Real.exp ((m : ℝ) - 1) * adaptiveY m θ = -u by dsimp only [u]; ring]
          intro h
          have hexp1 : Real.exp (-u) = 1 := by linarith
          have h1 : -u + 1 < Real.exp (-u) := Real.add_one_lt_exp (neg_ne_zero.mpr hu)
          have h2 : u + 1 < Real.exp u := Real.add_one_lt_exp hu
          have hexp2 : Real.exp u = 1 := by
            calc Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
              _ = 1 := by rw [hexp1, inv_one]
          linarith
        refine ⟨hY_pos.ne', ?_⟩
        rw [adaptiveYPrime_succ hm]; exact mul_ne_zero ih.2 hg_ne
    exact mul_left_cancel₀ (hne r hr).2 (adaptiveYPrime_mul_adaptiveG_eq hr θ)

/-- Exact value $y_2(\theta) = \theta + e^{-\theta} - 1$ for Adaptive Boston at round $2$. -/
theorem adaptiveY_two_left (θ : ℝ) : adaptiveY 2 θ = θ + Real.exp (-θ) - 1 := by
  rw [adaptiveY_succ le_rfl, adaptiveY_one_left]
  norm_num; ring

/-- Exact value $g_1(\theta) = 1 - e^{-\theta}$ for Adaptive Boston at round $1$. -/
theorem adaptiveG_one_left (θ : ℝ) : adaptiveG 1 θ = 1 - Real.exp (-θ) := by
  rw [adaptiveG_eq le_rfl, adaptiveY_one_left]; norm_num

/-- Exact value $y'_2(\theta) = 1 - e^{-\theta}$ for Adaptive Boston at round $2$. -/
theorem adaptiveYPrime_two_left (θ : ℝ) : adaptiveYPrime 2 θ = 1 - Real.exp (-θ) := by
  rw [adaptiveYPrime_succ le_rfl, adaptiveYPrime_one_left, one_mul, adaptiveG_one_left]

/-- Exact value $g_2(\theta) = 1 - \exp(-e (\theta + e^{-\theta} - 1))$ at round $2$. -/
theorem adaptiveG_two_left (θ : ℝ) :
    adaptiveG 2 θ = 1 - Real.exp (-Real.exp 1 * (θ + Real.exp (-θ) - 1)) := by
  rw [adaptiveG_eq (by omega : 1 ≤ 2), adaptiveY_two_left]; norm_num

/-- Exact round-$2$ bidding-rank limit $u_{2, s} = e^{-1} (1 - e^{-1})^{s - 2} 1_{s \ge 2}$. -/
theorem adaptiveU_two_left (s : ℕ) :
    adaptiveU 2 s = if 2 ≤ s then Real.exp (-1) * (1 - Real.exp (-1)) ^ (s - 2) else 0 := by
  split_ifs with hs
  · induction s, hs using Nat.le_induction with
    | base =>
      rw [adaptiveU_recurrence le_rfl le_rfl, adaptiveU_one_one,
        adaptiveU_of_lt (by omega : 1 < 2)]
      norm_num
    | succ k hk ih =>
      rw [adaptiveU_recurrence le_rfl (by omega : 2 ≤ k + 1), Nat.add_sub_cancel,
        adaptiveU_one_of_gt (by omega : 1 < k), ih]
      norm_num
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
      ring
  · exact adaptiveU_of_lt (by omega)

/-! ### Group survival asymptotics -/

private lemma exp_neg_div_sub_one_le_pow {m : ℝ} (hm : 2 ≤ m) (K : ℕ) :
    Real.exp (-(K : ℝ) / (m - 1)) ≤ (1 - 1 / m) ^ K ∧
      (1 - 1 / m) ^ K ≤ Real.exp (-(K : ℝ) / m) := by
  have hm_pos : 0 < m := by linarith
  have hb_pos : 0 < 1 - 1 / m := by rw [sub_pos, div_lt_one hm_pos]; linarith
  have h_low_base : Real.exp (-(1 : ℝ) / (m - 1)) ≤ 1 - 1 / m := by
    have hexp : 1 + 1 / (m - 1) ≤ Real.exp (1 / (m - 1)) := by
      linarith [Real.add_one_le_exp (1 / (m - 1))]
    have hm1 : 0 < m - 1 := by linarith
    have hinv : (Real.exp (1 / (m - 1)))⁻¹ ≤ (1 + 1 / (m - 1))⁻¹ :=
      inv_anti₀ (by positivity) hexp
    have hid : (1 + 1 / (m - 1))⁻¹ = 1 - 1 / m := by
      have hsum : 1 + 1 / (m - 1) = m / (m - 1) := by field_simp; ring
      rw [hsum, inv_div]; field_simp
    rw [show -(1 : ℝ) / (m - 1) = -(1 / (m - 1)) by ring, Real.exp_neg, ← hid]
    exact hinv
  have h_upp_base : 1 - 1 / m ≤ Real.exp (-(1 : ℝ) / m) := by
    have h1 := Real.add_one_le_exp (-(1 / m))
    rw [show -(1 : ℝ) / m = -(1 / m) by ring]
    linarith
  refine ⟨?_, ?_⟩
  · have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h_low_base K
    rwa [← Real.exp_nat_mul,
      show (K : ℝ) * (-(1 : ℝ) / (m - 1)) = -(K : ℝ) / (m - 1) by ring] at hpow
  · have hpow := pow_le_pow_left₀ hb_pos.le h_upp_base K
    rwa [← Real.exp_nat_mul, show (K : ℝ) * (-(1 : ℝ) / m) = -(K : ℝ) / m by ring] at hpow

private lemma abAgentCount_one_right (n r : ℕ) (π : Profile n) :
    abAgentCount n r 1 π = abTotalCount n r π := by
  have h_univ : initialAgents n 1 = Finset.univ := by
    ext a; simp only [mem_initialAgents_iff, Finset.mem_univ, iff_true]
    change ((a : ℕ) + 1 : ℝ) / (n : ℝ) ≤ 1
    rw [div_le_one (Nat.cast_pos.mpr (by have := a.isLt; omega))]; exact_mod_cast a.isLt
  rw [abAgentCount_def, abTotalCount_def, h_univ, Finset.inter_univ]

private lemma abAgentCount_succ_eq (n k : ℕ) (θ : ℝ) (π : Profile n) :
    abAgentCount n (k + 1) θ π =
      abAgentCount n k θ π - (((abMatchedAt n π k ∩ initialAgents n θ).card : ℕ) : ℝ) := by
  have h := card_abMatchedAt_inter_initialAgents_eq_sub n k θ π
  linarith

private lemma tendstoInProb_one_sub_inv_abTotalCount {k : ℕ} {c_N c_K : ℝ} (hcN : 0 < c_N)
    {K : ∀ n, Profile n → ℕ}
    (hN : TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * abTotalCount n k π) c_N)
    (hK : TendstoInProb (fun n ↦ icMeasure n) (fun n π ↦ (1 / (n : ℝ)) * (K n π : ℝ)) c_K) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 - 1 / abTotalCount n k π) ^ (K n π)) (Real.exp (-(c_K / c_N))) := by
  let L : ∀ n, Profile n → ℝ := fun n π ↦
    Real.exp (-(((1 / (n : ℝ)) * (K n π : ℝ)) /
      ((1 / (n : ℝ)) * abTotalCount n k π - 1 / (n : ℝ))))
  let U : ∀ n, Profile n → ℝ := fun n π ↦
    Real.exp (-(((1 / (n : ℝ)) * (K n π : ℝ)) / ((1 / (n : ℝ)) * abTotalCount n k π)))
  have hL : TendstoInProb (fun n ↦ icMeasure n) L (Real.exp (-(c_K / c_N))) := by
    have hN_sub : TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * abTotalCount n k π - 1 / (n : ℝ)) c_N := by
      simpa using hN.sub (tendstoInProb_of_tendsto (fun n ↦ icMeasure n)
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    exact ((hK.div hN_sub hcN.ne').neg).comp_continuousAt Real.continuous_exp.continuousAt
  have hU : TendstoInProb (fun n ↦ icMeasure n) U (Real.exp (-(c_K / c_N))) :=
    ((hK.div hN hcN.ne').neg).comp_continuousAt Real.continuous_exp.continuousAt
  have h_small : Tendsto (fun n ↦ (icMeasure n).real {π | abTotalCount n k π < 2})
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hN (c_N / 2) (half_pos hcN)) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    have h_lim2 : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    have h_ev : ∀ᶠ n : ℕ in atTop, 2 / (n : ℝ) ≤ c_N / 2 :=
      (h_lim2.eventually (gt_mem_nhds (half_pos hcN))).mono fun _ hn ↦ hn.le
    filter_upwards [eventually_ge_atTop 1, h_ev] with n hn h_2n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine measureReal_mono fun π (hπ : abTotalCount n k π < 2) ↦ ?_
    change c_N / 2 < |(1 / (n : ℝ)) * abTotalCount n k π - c_N|
    have h_lt : (1 / (n : ℝ)) * abTotalCount n k π < 2 / (n : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_lt_div_of_pos_right hπ hn_pos
    have h_sub : c_N / 2 < -((1 / (n : ℝ)) * abTotalCount n k π - c_N) := by linarith
    exact h_sub.trans_le (neg_le_abs _)
  intro ε hε
  have h_sum : Tendsto (fun n ↦
      (icMeasure n).real {π | ε < |L n π - Real.exp (-(c_K / c_N))|} +
      (icMeasure n).real {π | ε < |U n π - Real.exp (-(c_K / c_N))|} +
      (icMeasure n).real {π | abTotalCount n k π < 2}) atTop (nhds 0) := by
    simpa using ((hL ε hε).add (hU ε hε)).add h_small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_sub : {π : Profile n | ε < |(1 - 1 / abTotalCount n k π) ^ (K n π) -
      Real.exp (-(c_K / c_N))|} ⊆
      ({π | ε < |L n π - Real.exp (-(c_K / c_N))|} ∪
        {π | ε < |U n π - Real.exp (-(c_K / c_N))|}) ∪
        {π | abTotalCount n k π < 2} := by
    intro π (hπ : ε < |(1 - 1 / abTotalCount n k π) ^ (K n π) - Real.exp (-(c_K / c_N))|)
    by_cases h2 : abTotalCount n k π < 2
    · exact Or.inr h2
    · left; push Not at h2
      have h_bds := exp_neg_div_sub_one_le_pow h2 (K n π)
      have hL_eq : L n π = Real.exp (-(K n π : ℝ) / (abTotalCount n k π - 1)) := by
        dsimp only [L]; congr 1
        have h_den : (1 / (n : ℝ)) * abTotalCount n k π - 1 / (n : ℝ) =
            (1 / (n : ℝ)) * (abTotalCount n k π - 1) := by ring
        rw [h_den, mul_div_mul_left _ _ (one_div_ne_zero hn_ne), neg_div]
      have hU_eq : U n π = Real.exp (-(K n π : ℝ) / abTotalCount n k π) := by
        dsimp only [U]; congr 1
        rw [mul_div_mul_left _ _ (one_div_ne_zero hn_ne), neg_div]
      rw [lt_abs] at hπ
      rcases hπ with h_gt | h_lt
      · right; change ε < |U n π - Real.exp (-(c_K / c_N))|
        rw [hU_eq]; exact lt_of_lt_of_le (by linarith [h_bds.2]) (le_abs_self _)
      · left; change ε < |L n π - Real.exp (-(c_K / c_N))|
        rw [hL_eq]; exact lt_of_lt_of_le (by linarith [h_bds.1]) (neg_le_abs _)
  refine (measureReal_mono h_sub).trans ?_
  calc (icMeasure n).real (({π | ε < |L n π - Real.exp (-(c_K / c_N))|} ∪
          {π | ε < |U n π - Real.exp (-(c_K / c_N))|}) ∪ {π | abTotalCount n k π < 2})
      ≤ (icMeasure n).real ({π | ε < |L n π - Real.exp (-(c_K / c_N))|} ∪
          {π | ε < |U n π - Real.exp (-(c_K / c_N))|}) +
        (icMeasure n).real {π | abTotalCount n k π < 2} := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

/-- For every round `r ≥ 1` and relative position `θ ∈ [0, 1]`, `(1 / n) * abAgentCount n r θ`
converges in probability under `icMeasure n` to `adaptiveY r θ`. -/
theorem tendstoInProb_abAgentCount {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * abAgentCount n r θ π) (adaptiveY r θ) := by
  induction r, hr using Nat.le_induction generalizing θ with
  | base =>
    rw [adaptiveY_one_left]
    refine (tendstoInProb_of_tendsto (fun n ↦ icMeasure n) ?_).congr_eventually
      (Eventually.of_forall fun n π ↦ by
        rw [abAgentCount_def, abUnmatched_one, Finset.univ_inter, card_initialAgents n h0 h1])
    have h_low : Tendsto (fun n : ℕ ↦ θ - 1 / (n : ℝ)) atTop (nhds θ) := by
      simpa using (tendsto_const_nhds (x := θ)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h_sq : ∀ᶠ n : ℕ in atTop,
        θ - 1 / (n : ℝ) ≤ (1 / (n : ℝ)) * (⌊(n : ℝ) * θ⌋₊ : ℝ) ∧
        (1 / (n : ℝ)) * (⌊(n : ℝ) * θ⌋₊ : ℝ) ≤ θ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h_m1 := mul_le_mul_of_nonneg_left
        (le_of_lt (Nat.sub_one_lt_floor ((n : ℝ) * θ))) (one_div_nonneg.mpr hn_pos.le)
      have h_m2 := mul_le_mul_of_nonneg_left
        (Nat.floor_le (by positivity) : (⌊(n : ℝ) * θ⌋₊ : ℝ) ≤ (n : ℝ) * θ)
        (one_div_nonneg.mpr hn_pos.le)
      have h_a1 : (1 / (n : ℝ)) * ((n : ℝ) * θ - 1) = θ - 1 / (n : ℝ) := by
        linear_combination θ * one_div_mul_cancel hn_pos.ne'
      have h_a2 : (1 / (n : ℝ)) * ((n : ℝ) * θ) = θ := by
        linear_combination θ * one_div_mul_cancel hn_pos.ne'
      exact ⟨by linarith, by linarith⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds
      (h_sq.mono fun _ ↦ And.left) (h_sq.mono fun _ ↦ And.right)
  | succ k hk ih =>
    let S_n : ∀ n, Profile n → ℝ := fun n π ↦
      (((abMatchedAt n π k ∩ initialAgents n θ).card : ℕ) : ℝ)
    have h_tot : TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * abTotalCount n k π) (Real.exp (1 - (k : ℝ))) := by
      have h1_ih := ih zero_le_one le_rfl; rw [adaptiveY_one_right hk] at h1_ih
      exact h1_ih.congr_eventually (Eventually.of_forall fun n π ↦ by rw [abAgentCount_one_right])
    have h_pow : TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 - 1 / abTotalCount n k π) ^ ((abUnmatched n π k ∩ initialAgents n θ).card))
        (Real.exp (-Real.exp ((k : ℝ) - 1) * adaptiveY k θ)) := by
      have h_raw := tendstoInProb_one_sub_inv_abTotalCount (Real.exp_pos (1 - (k : ℝ))) h_tot
        ((ih h0 h1).congr_eventually (Eventually.of_forall fun n π ↦ by rw [abAgentCount_def]))
      have h_lim : Real.exp (-(adaptiveY k θ / Real.exp (1 - (k : ℝ)))) =
          Real.exp (-Real.exp ((k : ℝ) - 1) * adaptiveY k θ) := by
        congr 1; rw [div_eq_mul_inv, ← Real.exp_neg]; ring_nf
      rwa [h_lim] at h_raw
    have h_cmean : TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * condMean (icMeasure n) (abPreHistory n k) (S_n n) π)
        (Real.exp (1 - (k : ℝ)) * (1 - Real.exp (-Real.exp ((k : ℝ) - 1) * adaptiveY k θ))) := by
      have h_prod := h_tot.mul ((tendstoInProb_const (fun n ↦ icMeasure n) 1).sub h_pow)
      refine h_prod.congr_eventually (Eventually.of_forall fun n π ↦ ?_)
      rw [condMean_abMatchedSeg_eq n hk θ π, mul_assoc]
    have h_S := lem_CC_of_fiber (fun n ↦ icMeasure n) (fun n ↦ abPreHistory n k) S_n
      (fun n π ↦ condVar_abMatchedSeg_le_condMean n hk θ π) h_cmean
    rw [adaptiveY_succ hk θ]
    refine ((ih h0 h1).sub h_S).congr_eventually (Eventually.of_forall fun n π ↦ ?_)
    rw [abAgentCount_succ_eq]; dsimp only [S_n]; ring

/-- For every round `r ≥ 1`, `(1 / n) * abTotalCount n r` converges in probability under
`icMeasure n` to `exp (1 - r)`. -/
theorem tendstoInProb_abTotalCount {r : ℕ} (hr : 1 ≤ r) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * abTotalCount n r π) (Real.exp (1 - (r : ℝ))) := by
  have h := tendstoInProb_abAgentCount hr zero_le_one le_rfl
  rw [adaptiveY_one_right hr] at h
  exact h.congr_eventually (Eventually.of_forall fun n π ↦ by rw [abAgentCount_one_right])

/-! ### Urn convergence and empirical urn-parameter convergence -/

private lemma tendsto_sum_finset {α : Type*} {s : Finset α} {f : α → ℕ → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ s, Tendsto (f a) atTop (nhds (g a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma head_eq_headD {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.head hne = l.headD d := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

private lemma getLast_eq_getLastD {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLast hne = l.getLastD d := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

private lemma ofFn_getLastD {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (d : α) :
    (List.ofFn f).getLastD d = f (Fin.last k) := by
  have hne : List.ofFn f ≠ [] := List.ne_nil_of_length_pos (by simp)
  rw [← getLast_eq_getLastD _ d hne, List.getLast_eq_getElem, List.getElem_ofFn]
  congr 1; ext; simp [Fin.last]

private lemma adaptiveU_eq {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    adaptiveU r s = geomConvProb (List.ofFn fun i : Fin r ↦ Real.exp (-(i : ℝ))) s := by
  induction r, hr using Nat.le_induction generalizing s with
  | base =>
    rcases lt_trichotomy s 1 with hs0 | rfl | hs1
    · have hs' : s = 0 := by omega
      subst hs'
      rw [adaptiveU_of_lt (by omega), geomConvProb_eq_zero_of_lt_length (by simp)]
    · rw [adaptiveU_one_one, List.ofFn_succ, List.ofFn_zero, geomConvProb_singleton le_rfl]
      simp
    · rw [adaptiveU_one_of_gt hs1, List.ofFn_succ, List.ofFn_zero,
        geomConvProb_singleton (by omega : 1 ≤ s)]
      simp [zero_pow (by omega : s - 1 ≠ 0)]
  | succ m hm ih =>
    induction s with
    | zero =>
      rw [adaptiveU_of_lt (by omega), geomConvProb_eq_zero_of_lt_length (by simp)]
    | succ k ihs =>
      rcases lt_or_ge (k + 1) (m + 1) with hlt | hle
      · rw [adaptiveU_of_lt hlt, geomConvProb_eq_zero_of_lt_length (by simp [hlt])]
      · rw [adaptiveU_recurrence (by omega : 2 ≤ m + 1) hle,
          geomConvProb_three_term_recurrence (by simp; omega) (by simp; omega),
          Nat.add_sub_cancel, Nat.add_sub_cancel]
        have h_drop : (List.ofFn (fun i : Fin (m + 1) ↦ Real.exp (-(i : ℝ)))).dropLast =
            List.ofFn (fun i : Fin m ↦ Real.exp (-(i : ℝ))) := by
          refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
          rw [List.getElem_dropLast, List.getElem_ofFn, List.getElem_ofFn]
        rw [h_drop, ofFn_getLastD, ← ih k, ← ihs]
        have h_last : Real.exp (-((Fin.last m : Fin (m + 1)) : ℝ)) =
            Real.exp (1 - ((m + 1 : ℕ) : ℝ)) := by
          congr 1; simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; ring
        rw [h_last]

private lemma geomConvProb_ofFn_all_one {r s : ℕ} (hr : 1 ≤ r) (hs : r < s)
    {ps : Fin r → ℝ} (hps : ∀ i : Fin r, ps i = 1) :
    geomConvProb (List.ofFn ps) s = 0 := by
  induction r, hr using Nat.le_induction generalizing s with
  | base =>
    rw [List.ofFn_succ, List.ofFn_zero, geomConvProb_singleton (by omega : 1 ≤ s),
      hps 0, sub_self, zero_pow (by omega), mul_zero]
  | succ m hm ih =>
    rw [geomConvProb_recurrence (by simp; omega) (by simp; omega), List.length_ofFn,
      Nat.add_sub_cancel]
    have h_drop : (List.ofFn ps).dropLast = List.ofFn (ps ∘ Fin.castSucc) := by
      refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
      rw [List.getElem_dropLast, List.getElem_ofFn, List.getElem_ofFn]; rfl
    rw [h_drop, ofFn_getLastD, hps (Fin.last m)]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    by_cases hts : t = s - 1
    · subst hts
      rw [ih (by omega : m < s - 1) (ps := ps ∘ Fin.castSucc)
        (fun i ↦ hps (Fin.castSucc i)), zero_mul, zero_mul]
    · rw [sub_self, zero_pow (by omega), mul_zero]

private lemma strictAnti_nat_add_le {r : ℕ} {f : Fin r → ℕ} (hf : StrictAnti f) (i : Fin r) :
    f i + (i : ℕ) ≤ f ⟨0, i.pos⟩ := by
  rcases r with _ | m
  · exact Fin.elim0 i
  · induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hlt : f j.succ < f j.castSucc := hf Fin.castSucc_lt_succ
      have h_prev : f j.castSucc + (j : ℕ) ≤ f ⟨0, (j.castSucc).pos⟩ := ih
      change f j.succ + ((j : ℕ) + 1) ≤ f ⟨0, (j.succ).pos⟩
      have h_cast : (⟨0, (j.succ).pos⟩ : Fin (m + 1)) = ⟨0, (j.castSucc).pos⟩ := rfl
      rw [h_cast]; omega

/-- Full strict-antitone convergence of `urnProb (List.ofFn (ns k)) s` to
`geomConvProb (List.ofFn ps) s` when `ns k` is strictly decreasing, `ns k 0 → ∞`,
`ns k i / ns k 0 → ps i`, and `ps 0 = 1`. -/
theorem tendsto_urnProb_geomConvProb_of_strictAnti {r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    (ps : Fin r → ℝ) (ns : ℕ → Fin r → ℕ)
    (hp0 : ps ⟨0, by omega⟩ = 1)
    (hanti : ∀ k, StrictAnti (ns k))
    (hn1 : Tendsto (fun k ↦ (ns k ⟨0, by omega⟩ : ℝ)) atTop atTop)
    (hratio : ∀ i : Fin r,
      Tendsto (fun k ↦ (ns k i : ℝ) / (ns k ⟨0, by omega⟩ : ℝ)) atTop (nhds (ps i))) :
    Tendsto (fun k ↦ urnProb (List.ofFn (ns k)) s) atTop
      (nhds (geomConvProb (List.ofFn ps) s)) := by
  induction r, hr using Nat.le_induction generalizing s with
  | base =>
    exact tendsto_urnProb_geomConvProb_of_lt_one le_rfl s ps ns hp0
      (fun i hi ↦ absurd (Fin.ext (by omega) : i = ⟨0, by omega⟩) hi) hn1 hratio
  | succ m hm ih =>
    rcases lt_or_ge s (m + 1) with hs | hs
    · have h1 : ∀ k, urnProb (List.ofFn (ns k)) s = 0 :=
        fun k ↦ urnProb_eq_zero_of_lt_length (by simp [hs])
      have h2 : geomConvProb (List.ofFn ps) s = 0 :=
        geomConvProb_eq_zero_of_lt_length (by simp [hs])
      simp_rw [h1, h2]; exact tendsto_const_nhds
    · have h_drop_ns : ∀ k, (List.ofFn (ns k)).dropLast =
          List.ofFn (ns k ∘ Fin.castSucc) := fun k ↦ by
        refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
        rw [List.getElem_dropLast, List.getElem_ofFn, List.getElem_ofFn]; rfl
      have h_drop_ps : (List.ofFn ps).dropLast = List.ofFn (ps ∘ Fin.castSucc) := by
        refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
        rw [List.getElem_dropLast, List.getElem_ofFn, List.getElem_ofFn]; rfl
      have h_head_ns : ∀ k, (List.ofFn (ns k)).headD 0 = ns k ⟨0, by omega⟩ := fun k ↦ by
        rw [List.ofFn_succ]; rfl
      let f : ℕ → ℝ := fun k ↦ ∑ t ∈ Finset.Ico m s,
        urnProb (List.ofFn (ns k ∘ Fin.castSucc)) t *
          urnTransition (ns k ⟨0, by omega⟩) (ns k (Fin.last m)) t s
      have hf : Tendsto f atTop (nhds (geomConvProb (List.ofFn ps) s)) := by
        rw [geomConvProb_recurrence (by simp; omega) (by simp; omega), List.length_ofFn,
          h_drop_ps, ofFn_getLastD, Nat.add_sub_cancel]
        refine tendsto_sum_finset fun t ht ↦ ?_
        have h_ih := ih t (ps ∘ Fin.castSucc) (fun k ↦ ns k ∘ Fin.castSucc) hp0
          (fun k a b hab ↦ hanti k (Fin.castSucc_lt_castSucc_iff.mpr hab)) hn1
          (fun i ↦ hratio (Fin.castSucc i))
        have h_tr := tendsto_urnTransition hn1 (hratio (Fin.last m)) (t := t) (s := s)
        simpa [mul_assoc] using h_ih.mul h_tr
      have h_ps_anti : Antitone ps := fun i j hij ↦ by
        refine le_of_tendsto_of_tendsto' (hratio j) (hratio i) fun k ↦ ?_
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr ((hanti k).antitone hij)) (Nat.cast_nonneg _)
      have h_last_le : ps (Fin.last m) ≤ 1 := by
        calc ps (Fin.last m) ≤ ps ⟨0, by omega⟩ := h_ps_anti (Fin.zero_le _)
          _ = 1 := hp0
      rcases lt_or_eq_of_le h_last_le with h_lt | h_eq
      · have h_bound : ∀ᶠ k in atTop, s + ns k (Fin.last m) ≤ ns k ⟨0, by omega⟩ + 1 := by
          have h1 : Tendsto (fun k ↦ 1 - (ns k (Fin.last m) : ℝ) / (ns k ⟨0, by omega⟩ : ℝ))
              atTop (nhds (1 - ps (Fin.last m))) :=
            tendsto_const_nhds.sub (hratio (Fin.last m))
          have hlt : (1 - ps (Fin.last m)) / 2 < 1 - ps (Fin.last m) := by linarith
          filter_upwards [h1.eventually (lt_mem_nhds hlt),
            hn1.eventually_gt_atTop ((2 * (s : ℝ)) / (1 - ps (Fin.last m)))] with k hk1 hk2
          have hn1_pos : (0 : ℝ) < (ns k ⟨0, by omega⟩ : ℝ) :=
            lt_of_le_of_lt (div_nonneg (by positivity) (by linarith)) hk2
          have hmul1 : (1 - ps (Fin.last m)) / 2 * (ns k ⟨0, by omega⟩ : ℝ) <
              (ns k ⟨0, by omega⟩ : ℝ) - (ns k (Fin.last m) : ℝ) := by
            have := mul_lt_mul_of_pos_right hk1 hn1_pos
            have hdiv : (1 - (ns k (Fin.last m) : ℝ) / (ns k ⟨0, by omega⟩ : ℝ)) *
                (ns k ⟨0, by omega⟩ : ℝ) =
                (ns k ⟨0, by omega⟩ : ℝ) - (ns k (Fin.last m) : ℝ) := by field_simp
            linarith
          have hmul2 : (s : ℝ) < (1 - ps (Fin.last m)) / 2 * (ns k ⟨0, by omega⟩ : ℝ) := by
            rw [div_lt_iff₀ (by linarith)] at hk2; linarith
          exact_mod_cast (show (s : ℝ) + (ns k (Fin.last m) : ℝ) <
            (ns k ⟨0, by omega⟩ : ℝ) + 1 by linarith).le
        refine hf.congr' ?_
        filter_upwards [h_bound] with k hk
        rw [urnProb_recurrence (by simp; omega) (by simp; omega)
          (by rw [h_head_ns, ofFn_getLastD]; omega), List.length_ofFn,
          h_drop_ns, h_head_ns, ofFn_getLastD, Nat.add_sub_cancel]
      · rcases eq_or_lt_of_le hs with rfl | h_gt
        · refine hf.congr (fun k ↦ ?_)
          have h_st := strictAnti_nat_add_le (hanti k) (Fin.last m)
          have h_last_val : (Fin.last m : ℕ) = m := rfl
          rw [h_last_val] at h_st
          rw [urnProb_recurrence (by simp; omega) (by simp)
            (by rw [h_head_ns, ofFn_getLastD]; omega), List.length_ofFn,
            h_drop_ns, h_head_ns, ofFn_getLastD, Nat.add_sub_cancel]
        · have h_all_one : ∀ i : Fin (m + 1), ps i = 1 := fun i ↦
            le_antisymm (hp0 ▸ h_ps_anti (Fin.zero_le i))
              (h_eq ▸ h_ps_anti (Fin.le_last i))
          have h_geom0 : geomConvProb (List.ofFn ps) s = 0 :=
            geomConvProb_ofFn_all_one (by omega) h_gt h_all_one
          rw [h_geom0] at hf ⊢
          refine tendsto_zero_iff_norm_tendsto_zero.mpr
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (tendsto_zero_iff_norm_tendsto_zero.mp hf) (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
          by_cases h_range : ns k ⟨0, by omega⟩ - ns k (Fin.last m) + 1 < s
          · have hne : List.ofFn (ns k) ≠ [] := List.ne_nil_of_length_pos (by simp)
            have h0 : urnProb (List.ofFn (ns k)) s = 0 := by
              refine urnProb_eq_zero_of_gt hne ?_
              rw [head_eq_headD _ 0 hne, getLast_eq_getLastD _ 0 hne, h_head_ns, ofFn_getLastD]
              exact h_range
            rw [h0, norm_zero]; exact norm_nonneg _
          · push Not at h_range
            have heq : urnProb (List.ofFn (ns k)) s = f k := by
              rw [urnProb_recurrence (by simp; omega) (by simp; omega)
                (by rw [h_head_ns, ofFn_getLastD]; exact h_range), List.length_ofFn,
                h_drop_ns, h_head_ns, ofFn_getLastD, Nat.add_sub_cancel]
            rw [heq]

private lemma exists_delta_urnProb_of_lt_one {r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    (ps : Fin r → ℝ) (hp0 : ps ⟨0, by omega⟩ = 1)
    (hplt : ∀ i : Fin r, i ≠ ⟨0, by omega⟩ → ps i < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ (n : ℕ) (ns : Fin r → ℕ), K ≤ n → ns ⟨0, by omega⟩ = n →
        (∀ i : Fin r, |(ns i : ℝ) / (n : ℝ) - ps i| < δ) →
        |urnProb (List.ofFn ns) s - geomConvProb (List.ofFn ps) s| ≤ ε := by
  by_contra h_neg; push Not at h_neg
  choose n_seq ns_seq h_seq using fun k : ℕ ↦ h_neg k (1 / ((k : ℝ) + 1)) (by positivity)
  have hn1 : Tendsto (fun k ↦ (ns_seq k ⟨0, by omega⟩ : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    rw [(h_seq k).2.1]; exact Nat.cast_le.mpr (h_seq k).1
  have hratio : ∀ i : Fin r,
      Tendsto (fun k ↦ (ns_seq k i : ℝ) / (ns_seq k ⟨0, by omega⟩ : ℝ)) atTop (nhds (ps i)) := by
    intro i
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [(h_seq k).2.1, Real.norm_eq_abs]
    exact le_of_lt ((h_seq k).2.2.1 i)
  have h_lim := tendsto_urnProb_geomConvProb_of_lt_one hr s ps ns_seq hp0 hplt hn1 hratio
  rcases Metric.tendsto_atTop.mp h_lim ε hε with ⟨K, hK⟩
  have hK_lt := hK K le_rfl
  rw [Real.dist_eq] at hK_lt
  linarith [(h_seq K).2.2.2]

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Set Ω) :
    P.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, P.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- For every round `r ≥ 1` and rank `s : ℕ`, the urn probability
`urnProb (abUrnParams n r π) s` converges in probability under `icMeasure n` to `adaptiveU r s`. -/
theorem tendstoInProb_urnProb_abUrnParams {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ urnProb (abUrnParams n r π) s) (adaptiveU r s) := by
  let ps : Fin r → ℝ := fun i ↦ Real.exp (-(i : ℝ))
  have hp0 : ps ⟨0, by omega⟩ = 1 := by simp [ps]
  have hplt : ∀ i : Fin r, i ≠ ⟨0, by omega⟩ → ps i < 1 := fun i hi ↦ by
    have h_val : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    have h_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h_val)
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h_u : adaptiveU r s = geomConvProb (List.ofFn ps) s := adaptiveU_eq hr s
  intro ε hε
  obtain ⟨K, δ, hδ, h_delta⟩ := exists_delta_urnProb_of_lt_one hr s ps hp0 hplt
    (half_pos hε)
  have h_tot : ∀ i : Fin r, Tendsto
      (fun n ↦ (icMeasure n).real {π | δ ≤ |(1 / (n : ℝ)) * abTotalCount n ((i : ℕ) + 1) π -
        ps i|}) atTop (nhds 0) := fun i ↦ by
    have h_cv := tendstoInProb_abTotalCount (by omega : 1 ≤ (i : ℕ) + 1)
    have h_exp : Real.exp (1 - (((i : ℕ) + 1 : ℕ) : ℝ)) = ps i := by
      dsimp only [ps]; congr 1; push_cast; ring
    rw [h_exp] at h_cv
    exact ((tendstoInProb_iff_ge (fun n ↦ icMeasure n) _ _).mp h_cv) δ hδ
  have h_sum_lim : Tendsto
      (fun n ↦ ∑ i : Fin r, (icMeasure n).real
        {π | δ ≤ |(1 / (n : ℝ)) * abTotalCount n ((i : ℕ) + 1) π - ps i|})
      atTop (nhds 0) := by
    simpa using tendsto_sum_finset fun i _ ↦ h_tot i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (max K 1)] with n hn
  have hKn : K ≤ n := (le_max_left K 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right K 1).trans hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le (icMeasure n) Finset.univ _)
  intro π (hπ : ε < |urnProb (abUrnParams n r π) s - adaptiveU r s|)
  rw [h_u] at hπ
  let ns : Fin r → ℕ := fun i ↦ (abAvail n π ((i : ℕ) + 1)).card
  have h_ns0 : ns ⟨0, by omega⟩ = n := by simp [ns]
  have h_urn : abUrnParams n r π = List.ofFn ns := by rw [abUrnParams_def]
  rw [h_urn] at hπ
  by_contra h_not
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq, not_exists,
    not_le] at h_not
  have h_close : ∀ i : Fin r, |(ns i : ℝ) / (n : ℝ) - ps i| < δ := fun i ↦ by
    have h_eq : (ns i : ℝ) / (n : ℝ) = (1 / (n : ℝ)) * abTotalCount n ((i : ℕ) + 1) π := by
      dsimp [ns]; rw [← card_abUnmatched_eq_card_abAvail, ← abTotalCount_def, one_div_mul_eq_div]
    rw [h_eq]; exact h_not i
  linarith [h_delta n ns hKn h_ns0 h_close]

/-! ### Round-by-round bidding counts and obtained preference-rank counts -/

/-- For `r ≥ 1`, `s : ℕ`, and `θ ∈ [0, 1]`, `(1 / n) * abBiddingCount n r s θ` converges in
probability under `icMeasure n` to `adaptiveU r s * adaptiveY r θ`. -/
theorem tendstoInProb_abBiddingCount {r : ℕ} (hr : 1 ≤ r) (s : ℕ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * abBiddingCount n r s θ π) (adaptiveU r s * adaptiveY r θ) := by
  refine lem_CC_of_fiber (fun n ↦ icMeasure n) (fun n ↦ abSimpleModel n)
    (fun n ↦ abBiddingCount n r s θ) (fun n π ↦ condVar_abBiddingCount_le_condMean n hr s θ π) ?_
  have h_prod := (tendstoInProb_abAgentCount hr h0 h1).mul (tendstoInProb_urnProb_abUrnParams hr s)
  rw [mul_comm] at h_prod
  exact h_prod.congr_eventually (Eventually.of_forall fun n π ↦ by
    rw [condMean_abBiddingCount_eq n hr s θ π]; ring)

/-- For `r ≥ 1`, `s : ℕ`, and `θ ∈ [0, 1]`, `(1 / n) * abUnmatchedBiddingCount n r s θ` converges in
probability under `icMeasure n` to `adaptiveU r s * adaptiveY (r + 1) θ`. -/
theorem tendstoInProb_abUnmatchedBiddingCount {r : ℕ} (hr : 1 ≤ r) (s : ℕ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * abUnmatchedBiddingCount n r s θ π)
      (adaptiveU r s * adaptiveY (r + 1) θ) := by
  refine lem_CC_of_fiber (fun n ↦ icMeasure n) (fun n ↦ abSimpleModel n)
    (fun n ↦ abUnmatchedBiddingCount n r s θ)
    (fun n π ↦ condVar_abUnmatchedBiddingCount_le_condMean n hr s θ π) ?_
  have h_prod := (tendstoInProb_abAgentCount (by omega : 1 ≤ r + 1) h0 h1).mul
    (tendstoInProb_urnProb_abUrnParams hr s)
  rw [mul_comm] at h_prod
  exact h_prod.congr_eventually (Eventually.of_forall fun n π ↦ by
    rw [condMean_abUnmatchedBiddingCount_eq n hr s θ π]; ring)

/-- Structural identity `abMatchedBiddingCount n r s θ π = abBiddingCount n r s θ π -
abUnmatchedBiddingCount n r s θ π`. -/
theorem abMatchedBiddingCount_eq_sub (n r s : ℕ) (θ : ℝ) (π : Profile n) :
    abMatchedBiddingCount n r s θ π =
      abBiddingCount n r s θ π - abUnmatchedBiddingCount n r s θ π := by
  rw [abMatchedBiddingCount_def, abBiddingCount_def, abUnmatchedBiddingCount_def]
  have h_sdiff :
      (abMatchedAt n π r ∩ initialAgents n θ).filter (fun a ↦ abAgentBidRank n π r a = s) =
      ((abUnmatched n π r ∩ initialAgents n θ).filter (fun a ↦ abAgentBidRank n π r a = s)) \
      ((abUnmatched n π (r + 1) ∩ initialAgents n θ).filter
        (fun a ↦ abAgentBidRank n π r a = s)) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff,
      mem_abMatchedAt_iff]
    tauto
  have h_sub : (abUnmatched n π (r + 1) ∩ initialAgents n θ).filter
        (fun a ↦ abAgentBidRank n π r a = s) ⊆
      (abUnmatched n π r ∩ initialAgents n θ).filter
        (fun a ↦ abAgentBidRank n π r a = s) :=
    Finset.filter_subset_filter _
      (Finset.inter_subset_inter_right (abUnmatched_subset_of_le n π (Nat.le_succ r)))
  rw [h_sdiff, Finset.card_sdiff_of_subset h_sub, Nat.cast_sub (Finset.card_le_card h_sub)]

/-- For `r ≥ 1`, `s : ℕ`, and `θ ∈ [0, 1]`, `(1 / n) * abMatchedBiddingCount n r s θ` converges in
probability under `icMeasure n` to `adaptiveU r s * (adaptiveY r θ - adaptiveY (r + 1) θ)`. -/
theorem tendstoInProb_abMatchedBiddingCount {r : ℕ} (hr : 1 ≤ r) (s : ℕ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * abMatchedBiddingCount n r s θ π)
      (adaptiveU r s * (adaptiveY r θ - adaptiveY (r + 1) θ)) := by
  have h_sub := (tendstoInProb_abBiddingCount hr s h0 h1).sub
    (tendstoInProb_abUnmatchedBiddingCount hr s h0 h1)
  have h_lim : adaptiveU r s * adaptiveY r θ - adaptiveU r s * adaptiveY (r + 1) θ =
      adaptiveU r s * (adaptiveY r θ - adaptiveY (r + 1) θ) := by ring
  rw [h_lim] at h_sub
  exact h_sub.congr_eventually (Eventually.of_forall fun n π ↦ by
    rw [abMatchedBiddingCount_eq_sub]; ring)

/-- Decomposition of `abObtainedCount n s θ π` as the sum over rounds `1 ≤ r ≤ s` of
`abMatchedBiddingCount n r s θ π`. -/
theorem abObtainedCount_eq_sum (n s : ℕ) (θ : ℝ) (π : Profile n) :
    abObtainedCount n s θ π = ∑ r ∈ Finset.Icc 1 s, abMatchedBiddingCount n r s θ π := by
  rw [abObtainedCount_def]; simp_rw [abMatchedBiddingCount_def]
  have h_eq : (initialAgents n θ).filter (fun a ↦ abPrefRank n π a = s) =
      (Finset.Icc 1 s).biUnion (fun r ↦
        (abMatchedAt n π r ∩ initialAgents n θ).filter
          (fun a ↦ abAgentBidRank n π r a = s)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_inter]
    constructor
    · rintro ⟨haI, hpref⟩
      refine ⟨abExitRound n π a, ⟨(abExitRound_bounds n π a).1, ?_⟩,
        ⟨(mem_abMatchedAt_iff_abExitRound_eq n π a _).mpr rfl, haI⟩, ?_⟩
      · have haU : a ∈ abUnmatched n π (abExitRound n π a) :=
          (mem_abUnmatched_iff_le_abExitRound n π a (abExitRound_bounds n π a).1).mpr le_rfl
        have hle := le_abAgentBidRank_of_mem n π (abExitRound_bounds n π a).1 haU
        rw [← abPrefRank_def, hpref] at hle; exact hle
      · rw [← abPrefRank_def]; exact hpref
    · rintro ⟨r, _, ⟨haM, haI⟩, hbid⟩
      rw [mem_abMatchedAt_iff_abExitRound_eq] at haM
      exact ⟨haI, by rw [abPrefRank_def, haM, hbid]⟩
  have h_disj : Set.PairwiseDisjoint (Finset.Icc 1 s : Set ℕ) fun r ↦
      (abMatchedAt n π r ∩ initialAgents n θ).filter (fun a ↦ abAgentBidRank n π r a = s) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun a h₁ h₂ ↦ ?_
    have ha1 := (Finset.mem_inter.mp (Finset.mem_filter.mp h₁).1).1
    have ha2 := (Finset.mem_inter.mp (Finset.mem_filter.mp h₂).1).1
    rw [mem_abMatchedAt_iff_abExitRound_eq] at ha1 ha2
    exact hne (ha1.symm.trans ha2)
  rw [h_eq, Finset.card_biUnion h_disj, Nat.cast_sum]

/-- For every `s : ℕ` and `θ ∈ [0, 1]`, `(1 / n) * abObtainedCount n s θ` converges in
probability under `icMeasure n` to `∫ φ in (0 : ℝ)..θ, adaptiveQ s φ`. -/
theorem tendstoInProb_abObtainedCount (s : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * abObtainedCount n s θ π)
      (∫ φ in (0 : ℝ)..θ, adaptiveQ s φ) := by
  rw [integral_adaptiveQ s θ]
  have h_sum := TendstoInProb.sum_finset (Finset.Icc 1 s)
    (fun r hr ↦ tendstoInProb_abMatchedBiddingCount (Finset.mem_Icc.mp hr).1 s h0 h1)
  exact h_sum.congr_eventually (Eventually.of_forall fun n π ↦ by
    rw [abObtainedCount_eq_sum, Finset.mul_sum])

/-! ### Individual agent asymptotics -/

private lemma measureReal_eq_integral_ite {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) (p : Ω → Prop) [DecidablePred p] :
    P.real {ω | p ω} = ∫ ω, (if p ω then (1 : ℝ) else 0) ∂P := by
  have h : (fun ω ↦ if p ω then (1 : ℝ) else 0) = {ω | p ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : p ω <;> simp [hω]
  rw [h, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_finset_sum_finite {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → Ω → ℝ) : ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma tendsto_integral_mul_of_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, DiscreteMeasurableSpace (Ω n)] [∀ n, Finite (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {I Y : ∀ n, Ω n → ℝ} {a c : ℝ}
    (hI : Tendsto (fun n ↦ ∫ ω, I n ω ∂(P n)) atTop (nhds a))
    (hI_bdd : ∀ n ω, |I n ω| ≤ 1) (hY_bdd : ∀ᶠ n in atTop, ∀ ω, |Y n ω| ≤ 1)
    (hY : TendstoInProb P Y c) :
    Tendsto (fun n ↦ ∫ ω, I n ω * Y n ω ∂(P n)) atTop (nhds (a * c)) := by
  have h1 : Tendsto (fun n ↦ ∫ ω, I n ω * (Y n ω - c) ∂(P n)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hY.tendsto_integral_abs_sub_of_bounded (fun _ ↦ Integrable.of_finite)
        hY_bdd) (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [Real.norm_eq_abs]; refine abs_integral_le_integral_abs.trans
      (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_)
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hI_bdd n ω)
  have h2 := h1.add (hI.mul_const c); rw [zero_add] at h2
  refine h2.congr fun n ↦ ?_
  rw [← integral_mul_const, ← integral_add Integrable.of_finite Integrable.of_finite]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

private lemma abExitRound_zero {n : ℕ} (π : Profile n) (hn : 0 < n) :
    abExitRound n π ⟨0, hn⟩ = 1 := by
  have hA : (abAvail n π 1).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [← mem_abMatchedAt_iff_abExitRound_eq, mem_abMatchedAt_iff_of_nonempty n π le_rfl hA]
  exact ⟨Finset.mem_univ _, fun b _ hb ↦ (Nat.not_lt_zero (b : ℕ) hb).elim⟩

private lemma urnProb_abUrnParams_mem_Icc_of_nonempty {m r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    {π : Profile m} (h_ne : (abUnmatched m π r).Nonempty) :
    0 ≤ urnProb (abUrnParams m r π) s ∧ urnProb (abUrnParams m r π) s ≤ 1 := by
  obtain ⟨a, ha⟩ := h_ne
  have : IsProbabilityMeasure
      (ProbabilityTheory.cond (icMeasure m) (abSimpleModel m ⁻¹' {abSimpleModel m π})) := by
    refine ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ ?_
    have h_le := measureReal_mono (μ := icMeasure m)
      (by simp : ({π} : Set (Profile m)) ⊆ abSimpleModel m ⁻¹' {abSimpleModel m π})
      (measure_ne_top _ _)
    have h_zero : (icMeasure m).real (abSimpleModel m ⁻¹' {abSimpleModel m π}) = 0 := by
      simp [Measure.real, h0]
    linarith [icMeasure_singleton_pos m π]
  rw [← condProb_abAgentBidRank_eq_urnProb hr π ha s]
  exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

private lemma tendstoInProb_trunc_urnProb {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ if (abUnmatched n π r).Nonempty then urnProb (abUrnParams n r π) s else 0)
      (adaptiveU r s) := by
  intro ε hε
  have h_emp : Tendsto (fun n ↦ (icMeasure n).real {π | ¬(abUnmatched n π r).Nonempty})
      atTop (nhds 0) := by
    have h_pos : 0 < Real.exp (1 - (r : ℝ)) / 2 := half_pos (Real.exp_pos _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendstoInProb_abTotalCount hr) (Real.exp (1 - (r : ℝ)) / 2) h_pos)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    refine measureReal_mono (fun π hπ ↦ ?_) (measure_ne_top _ _)
    rw [Set.mem_ofPred_eq, Finset.not_nonempty_iff_eq_empty] at hπ
    change Real.exp (1 - (r : ℝ)) / 2 <
      |(1 / (n : ℝ)) * abTotalCount n r π - Real.exp (1 - (r : ℝ))|
    rw [abTotalCount_def, hπ, Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    exact half_lt_self (Real.exp_pos _)
  have h_sum := ((tendstoInProb_urnProb_abUrnParams hr s) ε hε).add h_emp
  rw [add_zero] at h_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  refine (measureReal_mono (fun π hπ ↦ ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  by_cases hne : (abUnmatched n π r).Nonempty
  · left; simpa [hne] using hπ
  · right; exact hne

/-- For every round `r ≥ 1` and relative position `θ ∈ [0, 1]`, the probability under
`icMeasure (n + 1)` that `lastAgent (n + 1) θ` is still unmatched at round `r`
(`r ≤ abIndivExitRound (n + 1) θ π`) converges to `adaptiveYPrime r θ` as `n → ∞`. -/
theorem tendsto_prob_abIndivExitRound_ge {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (icMeasure (n + 1)).real {π | r ≤ abIndivExitRound (n + 1) θ π})
      atTop (nhds (adaptiveYPrime r θ)) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [adaptiveYPrime_one_left]
    have h_u : ∀ n : ℕ, {π : Profile (n + 1) | 1 ≤ abIndivExitRound (n + 1) θ π} = Set.univ :=
      fun n ↦ by ext π; simp [abIndivExitRound_def, (abExitRound_bounds (n + 1) π _).1]
    simp_rw [h_u, probReal_univ]; exact tendsto_const_nhds
  | succ k hk ih =>
    rcases eq_or_lt_of_le h0 with rfl | hθ_pos
    · rw [adaptiveYPrime_succ hk 0, adaptiveG_zero_right, mul_zero]
      have h_emp : ∀ n : ℕ, {π : Profile (n + 1) | k + 1 ≤ abIndivExitRound (n + 1) 0 π} = ∅ := by
        intro n; ext π; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [abIndivExitRound_def, lastAgent_of_lt_inv (n + 1) (by positivity),
          abExitRound_zero π (Nat.succ_pos n)]
        omega
      simp_rw [h_emp, measureReal_empty]; exact tendsto_const_nhds
    · let Y : ∀ n : ℕ, Profile (n + 1) → ℝ := fun n π ↦
        1 - (1 - 1 / abTotalCount (n + 1) k π) ^
          (((abUnmatched (n + 1) π k) ∩ initialAgents (n + 1) θ).card - 1)
      have hY_bdd : ∀ᶠ n in atTop, ∀ π : Profile (n + 1), |Y n π| ≤ 1 := by
        refine Eventually.of_forall fun n π ↦ ?_
        dsimp only [Y]
        set M : ℕ := (abUnmatched (n + 1) π k).card
        set E : ℕ := ((abUnmatched (n + 1) π k) ∩ initialAgents (n + 1) θ).card - 1
        have hM_eq : abTotalCount (n + 1) k π = (M : ℝ) := by rw [abTotalCount_def]
        rw [hM_eq]
        have h_base : 0 ≤ 1 - 1 / (M : ℝ) ∧ 1 - 1 / (M : ℝ) ≤ 1 := by
          rcases M with _ | M'
          · norm_num
          · have h1 : (1 : ℝ) ≤ ((M' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M'
            have hpos : (0 : ℝ) < ((M' + 1 : ℕ) : ℝ) := by linarith
            exact ⟨by rw [sub_nonneg, div_le_one hpos]; exact h1,
              sub_le_self 1 (by positivity)⟩
        have h_pow : 0 ≤ (1 - 1 / (M : ℝ)) ^ E ∧ (1 - 1 / (M : ℝ)) ^ E ≤ 1 :=
          ⟨pow_nonneg h_base.1 E, pow_le_one₀ h_base.1 h_base.2⟩
        rw [abs_le]; constructor <;> linarith
      have hY : TendstoInProb (fun n ↦ icMeasure (n + 1)) Y (adaptiveG k θ) := by
        have h_base := tendstoInProb_abAgentCount hk h0 h1
        have h_K_pred : TendstoInProb (fun N ↦ icMeasure N)
            (fun N π ↦ (1 / (N : ℝ)) *
              (((abUnmatched N π k ∩ initialAgents N θ).card - 1 : ℕ) : ℝ))
            (adaptiveY k θ) := by
          have h_low : TendstoInProb (fun N ↦ icMeasure N)
              (fun N π ↦ (1 / (N : ℝ)) * abAgentCount N k θ π - 1 / (N : ℝ))
              (adaptiveY k θ) := by
            simpa using h_base.sub (tendstoInProb_of_tendsto (fun N ↦ icMeasure N)
              (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
          refine TendstoInProb.of_le_le h_low h_base ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with N _ π
            rw [abAgentCount_def]; set K := (abUnmatched N π k ∩ initialAgents N θ).card
            have h_ge : (K : ℝ) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by cases K <;> simp
            have h_mul := mul_le_mul_of_nonneg_left h_ge (one_div_nonneg.mpr (Nat.cast_nonneg N))
            linarith [show (1 / (N : ℝ)) * ((K : ℝ) - 1) = (1 / (N : ℝ)) * K - 1 / (N : ℝ) by ring]
          · filter_upwards [eventually_ge_atTop 1] with N _ π
            rw [abAgentCount_def]
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ 1))
              (one_div_nonneg.mpr (Nat.cast_nonneg N))
        have h_pow_N := tendstoInProb_one_sub_inv_abTotalCount (Real.exp_pos (1 - (k : ℝ)))
          (tendstoInProb_abTotalCount hk) h_K_pred
        have h_lim : Real.exp (-(adaptiveY k θ / Real.exp (1 - (k : ℝ)))) =
            Real.exp (-Real.exp ((k : ℝ) - 1) * adaptiveY k θ) := by
          congr 1; rw [div_eq_mul_inv, ← Real.exp_neg]; ring_nf
        rw [h_lim] at h_pow_N
        have h_g_N := (tendstoInProb_const (fun N ↦ icMeasure N) 1).sub h_pow_N
        rw [← adaptiveG_eq hk θ] at h_g_N
        exact fun ε hε ↦ (h_g_N ε hε).comp (tendsto_add_atTop_nat 1)
      let ind_k : ∀ n : ℕ, Profile (n + 1) → ℝ := fun n π ↦
        if k ≤ abIndivExitRound (n + 1) θ π then 1 else 0
      rw [adaptiveYPrime_succ hk θ]
      refine (tendsto_integral_mul_of_tendstoInProb
        (by simpa [measureReal_eq_integral_ite, ind_k] using ih)
        (fun n π ↦ by split_ifs <;> norm_num) hY_bdd hY).congr' ?_
      have h_inv_ev : ∀ᶠ n : ℕ in atTop, 1 / ((n + 1 : ℕ) : ℝ) ≤ θ :=
        (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hθ_pos)).mono fun _ h ↦ h.le
      filter_upwards [h_inv_ev] with n h_inv
      rw [prob_abIndivExitRound_ge_succ (n + 1) hk h_inv h1]
      refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
      by_cases hπ : k ≤ abIndivExitRound (n + 1) θ π <;> simp [Y, hπ]

private lemma tendsto_pnat_natPred : Tendsto PNat.natPred atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b + 1, Nat.succ_pos b⟩, fun a ha ↦ by
    have : b + 1 ≤ (a : ℕ) := ha; have := PNat.natPred_add_one a; omega⟩

private lemma prob_abIndivExitRound_congr {m₁ m₂ : ℕ} [h₁ : NeZero m₁] [h₂ : NeZero m₂]
    (hm : m₁ = m₂) (P : ℕ → Prop) (θ : ℝ) :
    (icMeasure m₁).real {π | P (@abIndivExitRound m₁ h₁ θ π)} =
      (icMeasure m₂).real {π | P (@abIndivExitRound m₂ h₂ θ π)} := by
  subst hm; congr

private lemma prob_abIndivBidRank_congr {m₁ m₂ : ℕ} [h₁ : NeZero m₁] [h₂ : NeZero m₂]
    (hm : m₁ = m₂) (r s : ℕ) (θ : ℝ) :
    (icMeasure m₁).real {π | @abIndivBidRank m₁ r h₁ θ π = s} =
      (icMeasure m₂).real {π | @abIndivBidRank m₂ r h₂ θ π = s} := by
  subst hm; congr

private lemma prob_abIndivExitRound_and_BidRank_congr {m₁ m₂ : ℕ} [h₁ : NeZero m₁] [h₂ : NeZero m₂]
    (hm : m₁ = m₂) (r s : ℕ) (θ : ℝ) :
    (icMeasure m₁).real {π | @abIndivExitRound m₁ h₁ θ π = r ∧
        @abIndivBidRank m₁ r h₁ θ π = s} =
      (icMeasure m₂).real {π | @abIndivExitRound m₂ h₂ θ π = r ∧
        @abIndivBidRank m₂ r h₂ θ π = s} := by
  subst hm; congr

private lemma prob_abIndivPrefRank_congr {m₁ m₂ : ℕ} [h₁ : NeZero m₁] [h₂ : NeZero m₂]
    (hm : m₁ = m₂) (s : ℕ) (θ : ℝ) :
    (icMeasure m₁).real {π | abPrefRank m₁ π (@lastAgent m₁ h₁ θ) = s} =
      (icMeasure m₂).real {π | abPrefRank m₂ π (@lastAgent m₂ h₂ θ) = s} := by
  subst hm; congr

/-- Positive-integer (`ℕ+`) formulation of individual survival asymptotics in Adaptive Boston:
`P(R_n(θ) ≥ r) → adaptiveYPrime r θ` as `n → ∞` over `ℕ+`. -/
theorem tendsto_pnat_prob_abIndivExitRound_ge {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun n : ℕ+ ↦ (icMeasure n).real {π | r ≤ abIndivExitRound n θ π})
      atTop (nhds (adaptiveYPrime r θ)) :=
  ((tendsto_prob_abIndivExitRound_ge hr h0 h1).comp tendsto_pnat_natPred).congr fun n ↦
    prob_abIndivExitRound_congr (PNat.natPred_add_one n) (r ≤ ·) θ

/-- For every `r ≥ 1`, `s ≥ 1`, and `θ ∈ [0, 1]`, the probability under `icMeasure (n + 1)` that
`lastAgent (n + 1) θ` bids for his `s`-th preference at round `r` converges to
`adaptiveYPrime r θ * adaptiveU r s`. -/
theorem tendsto_prob_abIndivBidRank_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (icMeasure (n + 1)).real {π | abIndivBidRank (n + 1) r θ π = s})
      atTop (nhds (adaptiveYPrime r θ * adaptiveU r s)) := by
  let I : ∀ n : ℕ, Profile (n + 1) → ℝ := fun n π ↦
    if r ≤ abIndivExitRound (n + 1) θ π then 1 else 0
  have h_prod := tendsto_integral_mul_of_tendstoInProb
    (by simpa [measureReal_eq_integral_ite, I] using tendsto_prob_abIndivExitRound_ge hr h0 h1)
    (fun n π ↦ by split_ifs <;> norm_num)
    (Eventually.of_forall fun n π ↦ by
      by_cases hne : (abUnmatched (n + 1) π r).Nonempty
      · have hb := urnProb_abUrnParams_mem_Icc_of_nonempty hr s hne
        simp [hne, abs_of_nonneg hb.1, hb.2]
      · simp [hne])
    (fun ε hε ↦ (tendstoInProb_trunc_urnProb hr s ε hε).comp (tendsto_add_atTop_nat 1))
  refine h_prod.congr fun n ↦ ?_
  rw [prob_abIndivBidRank_eq (n + 1) hr hs θ]
  refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
  by_cases hπ : r ≤ abIndivExitRound (n + 1) θ π
  · have hne : (abUnmatched (n + 1) π r).Nonempty :=
      ⟨lastAgent (n + 1) θ,
        (mem_abUnmatched_iff_le_abExitRound (n + 1) π (lastAgent (n + 1) θ) hr).mpr
          (by simpa [abIndivExitRound_def] using hπ)⟩
    simp [hπ, hne]
  · simp [hπ]

/-- Positive-integer (`ℕ+`) formulation of individual round-`r` bid-rank asymptotics in Adaptive
Boston: `P(V_n(r, θ) = s) → adaptiveYPrime r θ * adaptiveU r s` as `n → ∞` over `ℕ+`. -/
theorem tendsto_pnat_prob_abIndivBidRank_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun n : ℕ+ ↦ (icMeasure n).real {π | abIndivBidRank n r θ π = s})
      atTop (nhds (adaptiveYPrime r θ * adaptiveU r s)) :=
  ((tendsto_prob_abIndivBidRank_eq hr hs h0 h1).comp tendsto_pnat_natPred).congr fun n ↦
    prob_abIndivBidRank_congr (PNat.natPred_add_one n) r s θ

/-- For every `r ≥ 1`, `s : ℕ`, and `θ ∈ [0, 1]`, the joint probability under `icMeasure (n + 1)`
that `lastAgent (n + 1) θ` exits at round `r` with preference rank `s` converges to
`adaptiveYPrime r θ * adaptiveU r s * (1 - adaptiveG r θ)`. -/
theorem tendsto_prob_abIndivExitRound_eq_and_abIndivBidRank_eq {r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (icMeasure (n + 1)).real
        {π | abIndivExitRound (n + 1) θ π = r ∧ abIndivBidRank (n + 1) r θ π = s})
      atTop (nhds (adaptiveYPrime r θ * adaptiveU r s * (1 - adaptiveG r θ))) := by
  let I : ∀ n : ℕ, Profile (n + 1) → ℝ := fun n π ↦
    if abIndivExitRound (n + 1) θ π = r then 1 else 0
  have h_exit_eq : Tendsto (fun n : ℕ ↦ ∫ π, I n π ∂(icMeasure (n + 1))) atTop
      (nhds (adaptiveYPrime r θ * (1 - adaptiveG r θ))) := by
    have h_diff := (tendsto_prob_abIndivExitRound_ge hr h0 h1).sub
      (tendsto_prob_abIndivExitRound_ge (by omega : 1 ≤ r + 1) h0 h1)
    rw [show adaptiveYPrime r θ - adaptiveYPrime (r + 1) θ =
        adaptiveYPrime r θ * (1 - adaptiveG r θ) by rw [adaptiveYPrime_succ hr]; ring] at h_diff
    refine h_diff.congr fun n ↦ ?_
    rw [measureReal_eq_integral_ite, measureReal_eq_integral_ite,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
    dsimp only [I]; split_ifs <;> first | (norm_num; done) | omega
  have h_prod := tendsto_integral_mul_of_tendstoInProb h_exit_eq
    (fun n π ↦ by dsimp only [I]; split_ifs <;> norm_num)
    (Eventually.of_forall fun n π ↦ by
      by_cases hne : (abUnmatched (n + 1) π r).Nonempty
      · have hb := urnProb_abUrnParams_mem_Icc_of_nonempty hr s hne
        simp [hne, abs_of_nonneg hb.1, hb.2]
      · simp [hne])
    (fun ε hε ↦ (tendstoInProb_trunc_urnProb hr s ε hε).comp (tendsto_add_atTop_nat 1))
  rw [show adaptiveYPrime r θ * (1 - adaptiveG r θ) * adaptiveU r s =
      adaptiveYPrime r θ * adaptiveU r s * (1 - adaptiveG r θ) by ring] at h_prod
  refine h_prod.congr fun n ↦ ?_
  rw [prob_abIndivExitRound_eq_and_abIndivBidRank_eq (n + 1) hr s θ]
  refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
  by_cases hπ : abIndivExitRound (n + 1) θ π = r
  · have hne : (abUnmatched (n + 1) π r).Nonempty :=
      ⟨lastAgent (n + 1) θ,
        (mem_abUnmatched_iff_le_abExitRound (n + 1) π (lastAgent (n + 1) θ) hr).mpr
          (by simpa [abIndivExitRound_def] using hπ.ge)⟩
    simp [I, hπ, hne]
  · simp [I, hπ]

/-- Positive-integer (`ℕ+`) formulation of individual joint exit-round and bid-rank probability
convergence in Adaptive Boston. -/
theorem tendsto_pnat_prob_abIndivExitRound_eq_and_abIndivBidRank_eq {r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun n : ℕ+ ↦ (icMeasure n).real
        {π | abIndivExitRound n θ π = r ∧ abIndivBidRank n r θ π = s})
      atTop (nhds (adaptiveYPrime r θ * adaptiveU r s * (1 - adaptiveG r θ))) :=
  ((tendsto_prob_abIndivExitRound_eq_and_abIndivBidRank_eq hr s h0 h1).comp
    tendsto_pnat_natPred).congr fun n ↦
    prob_abIndivExitRound_and_BidRank_congr (PNat.natPred_add_one n) r s θ

/-- For every `s : ℕ` and `θ ∈ [0, 1]`, the probability under `icMeasure (n + 1)` that
`lastAgent (n + 1) θ` obtains his `s`-th preference converges to `adaptiveQ s θ`. -/
theorem tendsto_prob_abIndivPrefRank_eq (s : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (icMeasure (n + 1)).real
        {π | abPrefRank (n + 1) π (lastAgent (n + 1) θ) = s})
      atTop (nhds (adaptiveQ s θ)) := by
  have h_sum := tendsto_sum_finset (s := Finset.Icc 1 s) fun r hr ↦
    tendsto_prob_abIndivExitRound_eq_and_abIndivBidRank_eq (Finset.mem_Icc.mp hr).1 s h0 h1
  have h_lim : (∑ r ∈ Finset.Icc 1 s, adaptiveYPrime r θ * adaptiveU r s * (1 - adaptiveG r θ)) =
      adaptiveQ s θ := by
    rw [adaptiveQ_eq_sum_exp]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [adaptiveG_eq (Finset.mem_Icc.mp hr).1 θ]; ring
  rw [h_lim] at h_sum
  refine h_sum.congr fun n ↦ ?_
  rw [measureReal_eq_integral_ite]
  simp_rw [measureReal_eq_integral_ite]
  rw [← integral_finset_sum_finite]
  refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
  simp_rw [abIndivExitRound_def, abIndivBidRank_def]
  let a := lastAgent (n + 1) θ
  change (∑ r ∈ Finset.Icc 1 s,
      if abExitRound (n + 1) π a = r ∧ abAgentBidRank (n + 1) π r a = s then (1 : ℝ) else 0) =
    (if abPrefRank (n + 1) π a = s then (1 : ℝ) else 0)
  have haU : a ∈ abUnmatched (n + 1) π (abExitRound (n + 1) π a) :=
    (mem_abUnmatched_iff_le_abExitRound (n + 1) π a (abExitRound_bounds (n + 1) π a).1).mpr le_rfl
  have hle_rank : abExitRound (n + 1) π a ≤ abPrefRank (n + 1) π a := by
    rw [abPrefRank_def]
    exact le_abAgentBidRank_of_mem (n + 1) π (abExitRound_bounds (n + 1) π a).1 haU
  by_cases hpref : abPrefRank (n + 1) π a = s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpref h]
    have hr_mem : abExitRound (n + 1) π a ∈ Finset.Icc 1 s :=
      Finset.mem_Icc.mpr ⟨(abExitRound_bounds (n + 1) π a).1, hpref ▸ hle_rank⟩
    rw [Finset.sum_eq_single (abExitRound (n + 1) π a)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by rw [← abPrefRank_def]; exact hpref⟩ h]
    · intro r _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hne
    · intro hnot
      exact absurd hr_mem hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpref]
    refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ?_ hpref
    have h1 : abExitRound (n + 1) π a = r := h.1
    rw [abPrefRank_def, h1]; exact h.2

/-- Positive-integer (`ℕ+`) formulation of individual obtained preference-rank asymptotics in
Adaptive Boston: `P(V_n(R_n(θ), θ) = s) → adaptiveQ s θ` as `n → ∞` over `ℕ+`. -/
theorem tendsto_pnat_prob_abIndivPrefRank_eq (s : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun n : ℕ+ ↦ (icMeasure n).real {π | abPrefRank n π (lastAgent n θ) = s})
      atTop (nhds (adaptiveQ s θ)) :=
  ((tendsto_prob_abIndivPrefRank_eq s h0 h1).comp tendsto_pnat_natPred).congr fun n ↦
    prob_abIndivPrefRank_congr (PNat.natPred_add_one n) s θ

end Papers.arxiv_2205_15418
