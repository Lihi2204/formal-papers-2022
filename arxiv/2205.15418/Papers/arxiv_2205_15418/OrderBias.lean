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

public import Papers.arxiv_2205_15418.StochasticDominance
public import Papers.arxiv_2205_15418.LimitFunctions
public import Papers.arxiv_2205_15418.SerialDictatorship
public import Papers.arxiv_2205_15418.NaiveBoston
public import Papers.arxiv_2205_15418.AdaptiveBoston
public import Mathlib.Data.PNat.Basic

/-!
# Order Bias of Serial Dictatorship, Naive Boston, and Adaptive Boston

This module formalizes Section 7 of Pritchard and Wilson (`arXiv:2205.15418v1`) under standard
Lean axioms:

- `relPos` monotonicity wrappers (`prob_*PrefRank_gt_mono_relPos`,
  `expectedAgentUtility_*_anti_relPos`) for Theorem 7.3 and Remark 7.4.
- Exact order-bias reductions for $k$-approval and normalized Borda
  (`orderBias_kApprovalScore_eq_prob_gt_last`, `orderBias_kApprovalScore_eq_one_sub_sum`,
  `orderBias_bordaScore_eq_one_sub_last`).
- Exact finite-market order bias for Serial Dictatorship (`orderBias_sd_kApprovalScore`,
  `orderBias_sd_bordaScore`) and its asymptotic limits (`tendsto_orderBias_sd_kApproval`,
  `tendsto_orderBias_sd_borda`).
- Asymptotic $k$-approval order bias for Naive Boston (`tendsto_orderBias_nb_kApproval`) and
  Adaptive Boston (`tendsto_orderBias_ab_kApproval`).
- Vanishing asymptotic normalized Borda order bias (`tendsto_orderBias_borda_zero`,
  `tendsto_orderBias_nb_borda`, `tendsto_orderBias_ab_borda`).
- Exact Table 4 limit expressions (`nb_kApproval_bias_limit_one`, `nb_kApproval_bias_limit_two`,
  `nb_kApproval_bias_limit_three`, `ab_kApproval_bias_limit_one`, `ab_kApproval_bias_limit_two`,
  `ab_kApproval_bias_limit_three`, `sd_kApproval_bias_limit_one`, `sd_kApproval_bias_limit_two`,
  `sd_kApproval_bias_limit_three`) and proof of the typographical error in the Naive Boston
  $k = 3$ cell of Table 4 (`errata_table4_nb_three_ne`).

## Source correspondence

- `arxiv.tex`, Section 7:
  -  and Remark 7.4: `prob_sdPrefRank_gt_mono_relPos`,
    `prob_nbPrefRank_gt_mono_relPos`, `prob_abPrefRank_gt_mono_relPos`,
    `expectedAgentUtility_sd_anti_relPos`, `expectedAgentUtility_nb_anti_relPos`,
    `expectedAgentUtility_ab_anti_relPos`.
  -  (repaired with $k < n$ and $2 \le n$):
    `orderBias_sd_kApprovalScore`, `orderBias_sd_bordaScore`.
  - : `tendsto_orderBias_sd_kApproval`,
    `tendsto_orderBias_sd_borda`.
  - : `tendsto_orderBias_nb_kApproval`.
  - : `tendsto_orderBias_ab_kApproval`.
  - : `tendsto_orderBias_borda_zero`,
    `tendsto_orderBias_nb_borda`, `tendsto_orderBias_ab_borda`.
  - Table 4: `nb_kApproval_bias_limit_one`, `nb_kApproval_bias_limit_two`,
    `nb_kApproval_bias_limit_three`, `errata_table4_nb_three_ne`,
    `ab_kApproval_bias_limit_one`, `ab_kApproval_bias_limit_two`,
    `ab_kApproval_bias_limit_three`, `sd_kApproval_bias_limit_one`,
    `sd_kApproval_bias_limit_two`, `sd_kApproval_bias_limit_three`.

## Formalization Notes

- Theorem  omits $k < n$ in part (i) and $2 \le n$ in part (ii)
  (counterexamples formalized in `Papers.arxiv_2205_15418.ErrataCounterexamples`); repaired here.
- Table 4 (`arxiv.tex:1555`) omits a factor $e^{-1}$ in the third exponent of the Naive Boston
  $k = 3$ limit: the true value `naiveZPrime 4 1` is strictly smaller than the printed expression
  (`errata_table4_nb_three_ne`).
-/

public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### Relative-position monotonicity wrappers and general order-bias identities -/

/-- Under Impartial Culture preferences, `P(sdPrefRank > s)` is monotone nondecreasing in
`relPos n a`. -/
theorem prob_sdPrefRank_gt_mono_relPos (n : ℕ) {a₁ a₂ : Fin n}
    (ha : relPos n a₁ ≤ relPos n a₂) (s : ℕ) :
    (icMeasure n).real {π : Profile n | s < sdPrefRank n π a₁} ≤
      (icMeasure n).real {π : Profile n | s < sdPrefRank n π a₂} :=
  prob_sdPrefRank_gt_mono n ((relPos_le_relPos_iff n a₁ a₂).mp ha) s

/-- Under Impartial Culture preferences, `P(nbPrefRank > s)` is monotone nondecreasing in
`relPos n a`. -/
theorem prob_nbPrefRank_gt_mono_relPos (n : ℕ) {a₁ a₂ : Fin n}
    (ha : relPos n a₁ ≤ relPos n a₂) (s : ℕ) :
    (icMeasure n).real {π : Profile n | s < nbPrefRank n π a₁} ≤
      (icMeasure n).real {π : Profile n | s < nbPrefRank n π a₂} :=
  prob_nbPrefRank_gt_mono n ((relPos_le_relPos_iff n a₁ a₂).mp ha) s

/-- Under Impartial Culture preferences, `P(abPrefRank > s)` is monotone nondecreasing in
`relPos n a`. -/
theorem prob_abPrefRank_gt_mono_relPos (n : ℕ) {a₁ a₂ : Fin n}
    (ha : relPos n a₁ ≤ relPos n a₂) (s : ℕ) :
    (icMeasure n).real {π : Profile n | s < abPrefRank n π a₁} ≤
      (icMeasure n).real {π : Profile n | s < abPrefRank n π a₂} :=
  prob_abPrefRank_gt_mono n ((relPos_le_relPos_iff n a₁ a₂).mp ha) s

/-- In Serial Dictatorship, expected agent utility is nonincreasing in `relPos n a` for
nonincreasing `u`. -/
theorem expectedAgentUtility_sd_anti_relPos (n : ℕ) {u : ℕ → ℝ}
    (hu : ∀ s, 1 ≤ s → s < n → u (s + 1) ≤ u s) {a₁ a₂ : Fin n}
    (ha : relPos n a₁ ≤ relPos n a₂) :
    expectedAgentUtility n (sdPrefRank n) u a₂ ≤
      expectedAgentUtility n (sdPrefRank n) u a₁ :=
  expectedAgentUtility_sd_anti n hu ((relPos_le_relPos_iff n a₁ a₂).mp ha)

/-- In Naive Boston, expected agent utility is nonincreasing in `relPos n a` for nonincreasing
`u`. -/
theorem expectedAgentUtility_nb_anti_relPos (n : ℕ) {u : ℕ → ℝ}
    (hu : ∀ s, 1 ≤ s → s < n → u (s + 1) ≤ u s) {a₁ a₂ : Fin n}
    (ha : relPos n a₁ ≤ relPos n a₂) :
    expectedAgentUtility n (nbPrefRank n) u a₂ ≤
      expectedAgentUtility n (nbPrefRank n) u a₁ :=
  expectedAgentUtility_nb_anti n hu ((relPos_le_relPos_iff n a₁ a₂).mp ha)

/-- In Adaptive Boston, expected agent utility is nonincreasing in `relPos n a` for nonincreasing
`u`. -/
theorem expectedAgentUtility_ab_anti_relPos (n : ℕ) {u : ℕ → ℝ}
    (hu : ∀ s, 1 ≤ s → s < n → u (s + 1) ≤ u s) {a₁ a₂ : Fin n}
    (ha : relPos n a₁ ≤ relPos n a₂) :
    expectedAgentUtility n (abPrefRank n) u a₂ ≤
      expectedAgentUtility n (abPrefRank n) u a₁ :=
  expectedAgentUtility_ab_anti n hu ((relPos_le_relPos_iff n a₁ a₂).mp ha)

/-- For any mechanism whose first agent always gets rank `1` and whose $k$-approval expected
utility is nonincreasing in agent order, the $k$-approval order bias for `1 ≤ k < n` equals
`1 - ∑ s ∈ Finset.Icc 1 k, expectedRankDist n prefRank (lastAgent n 1) s`. -/
theorem orderBias_kApprovalScore_eq_one_sub_sum (n k : ℕ) [NeZero n]
    (prefRank : Profile n → Fin n → ℕ)
    (h0 : ∀ π : Profile n, prefRank π ⟨0, NeZero.pos n⟩ = 1)
    (hanti : ∀ p₁ p₂ : Fin n, p₁ ≤ p₂ →
      expectedAgentUtility n prefRank (kApprovalScore k) p₂ ≤
        expectedAgentUtility n prefRank (kApprovalScore k) p₁)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    orderBias n prefRank (kApprovalScore k) =
      1 - ∑ s ∈ Finset.Icc 1 k, expectedRankDist n prefRank (lastAgent n 1) s := by
  rw [orderBias_eq_first_sub_last_div n prefRank (kApprovalScore k) hanti,
    expectedAgentUtility_zero_eq n (NeZero.pos n) prefRank (kApprovalScore k) h0,
    kApprovalScore_of_le le_rfl hk1, kApprovalScore_of_gt hkn, sub_zero, div_one]
  have hlast : (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) = lastAgent n 1 :=
    (lastAgent_one n).symm
  rw [hlast, expectedAgentUtility_kApprovalScore_eq_sum n prefRank hkn.le]

/-- For any mechanism whose first agent always gets rank `1`, whose preference ranks lie in
`[1, n]`, and whose $k$-approval expected utility is nonincreasing in agent order, the
$k$-approval order bias for `1 ≤ k < n` equals `P(prefRank π (lastAgent n 1) > k)`. -/
theorem orderBias_kApprovalScore_eq_prob_gt_last (n k : ℕ) [NeZero n]
    (prefRank : Profile n → Fin n → ℕ)
    (h0 : ∀ π : Profile n, prefRank π ⟨0, NeZero.pos n⟩ = 1)
    (hb : ∀ (π : Profile n) (a : Fin n), 1 ≤ prefRank π a ∧ prefRank π a ≤ n)
    (hanti : ∀ p₁ p₂ : Fin n, p₁ ≤ p₂ →
      expectedAgentUtility n prefRank (kApprovalScore k) p₂ ≤
        expectedAgentUtility n prefRank (kApprovalScore k) p₁)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    orderBias n prefRank (kApprovalScore k) =
      (icMeasure n).real {π : Profile n | k < prefRank π (lastAgent n 1)} := by
  rw [orderBias_kApprovalScore_eq_one_sub_sum n k prefRank h0 hanti hk1 hkn,
    ← expectedAgentUtility_kApprovalScore_eq_sum n prefRank hkn.le,
    expectedAgentUtility_kApprovalScore_eq_one_sub_prob_gt n prefRank hkn.le (lastAgent n 1)
      (fun π ↦ hb π (lastAgent n 1))]
  ring

/-- For any mechanism whose first agent always gets rank `1` and whose Borda expected utility is
nonincreasing in agent order, the normalized Borda order bias for `2 ≤ n` equals
`1 - expectedAgentUtility n prefRank (bordaScore n) (lastAgent n 1)`. -/
theorem orderBias_bordaScore_eq_one_sub_last (n : ℕ) [NeZero n]
    (prefRank : Profile n → Fin n → ℕ)
    (h0 : ∀ π : Profile n, prefRank π ⟨0, NeZero.pos n⟩ = 1)
    (hanti : ∀ p₁ p₂ : Fin n, p₁ ≤ p₂ →
      expectedAgentUtility n prefRank (bordaScore n) p₂ ≤
        expectedAgentUtility n prefRank (bordaScore n) p₁)
    (hn : 2 ≤ n) :
    orderBias n prefRank (bordaScore n) =
      1 - expectedAgentUtility n prefRank (bordaScore n) (lastAgent n 1) := by
  rw [orderBias_eq_first_sub_last_div n prefRank (bordaScore n) hanti,
    expectedAgentUtility_zero_eq n (NeZero.pos n) prefRank (bordaScore n) h0,
    bordaScore_one_of_two_le hn, bordaScore_self, sub_zero, div_one]
  have hlast : (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) = lastAgent n 1 :=
    (lastAgent_one n).symm
  rw [hlast]

/-! ### Exact and asymptotic order bias of Serial Dictatorship -/

/-- Exact $k$-approval order bias of Serial Dictatorship (Theorem 7.5(i), repaired with
`1 ≤ k < n`): $\beta_n(\mathrm{SD}; u_k) = 1 - k / n$. -/
theorem orderBias_sd_kApprovalScore (n k : ℕ) [NeZero n] (hk1 : 1 ≤ k) (hkn : k < n) :
    orderBias n (sdPrefRank n) (kApprovalScore k) = 1 - (k : ℝ) / (n : ℝ) := by
  have hanti : ∀ p₁ p₂ : Fin n, p₁ ≤ p₂ →
      expectedAgentUtility n (sdPrefRank n) (kApprovalScore k) p₂ ≤
        expectedAgentUtility n (sdPrefRank n) (kApprovalScore k) p₁ := fun _ _ ha ↦
    expectedAgentUtility_sd_anti n
      (fun _ hs hsn ↦ (isPositionalScoringRule_kApprovalScore n k).succ_le hs hsn) ha
  rw [orderBias_kApprovalScore_eq_one_sub_sum n k (sdPrefRank n)
    (fun π ↦ sdPrefRank_zero n π (NeZero.pos n)) hanti hk1 hkn]
  have h_sum : ∑ s ∈ Finset.Icc 1 k, expectedRankDist n (sdPrefRank n) (lastAgent n 1) s =
      (k : ℝ) / (n : ℝ) := by
    have h_term : ∀ s ∈ Finset.Icc 1 k,
        expectedRankDist n (sdPrefRank n) (lastAgent n 1) s = 1 / (n : ℝ) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      rw [expectedRankDist_def, lastAgent_one n]
      exact prob_sdPrefRank_last_eq (NeZero.pos n) hs.1 (hs.2.trans hkn.le)
    rw [Finset.sum_congr rfl h_term, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one_div]
  rw [h_sum]

/-- Exact normalized Borda order bias of Serial Dictatorship (Theorem 7.5(ii), repaired with
`2 ≤ n`): $\beta_n(\mathrm{SD}; \sigma_n) = 1 / 2$. -/
theorem orderBias_sd_bordaScore (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    orderBias n (sdPrefRank n) (bordaScore n) = 1 / 2 := by
  have hanti : ∀ p₁ p₂ : Fin n, p₁ ≤ p₂ →
      expectedAgentUtility n (sdPrefRank n) (bordaScore n) p₂ ≤
        expectedAgentUtility n (sdPrefRank n) (bordaScore n) p₁ := fun _ _ ha ↦
    expectedAgentUtility_sd_anti n
      (fun _ hs hsn ↦ (isPositionalScoringRule_bordaScore n).succ_le hs hsn) ha
  rw [orderBias_bordaScore_eq_one_sub_last n (sdPrefRank n)
    (fun π ↦ sdPrefRank_zero n π (NeZero.pos n)) hanti hn, expectedAgentUtility_def]
  have h_term : ∀ j ∈ Finset.Icc 1 n,
      expectedRankDist n (sdPrefRank n) (lastAgent n 1) j * bordaScore n j =
        (1 / (n : ℝ)) * (((n - j : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [expectedRankDist_def, lastAgent_one n,
      prob_sdPrefRank_last_eq (NeZero.pos n) hj.1 hj.2, bordaScore_of_le hj.1 hj.2]
  have h_nat_sum : ∑ j ∈ Finset.Icc 1 n, (n - j) = ∑ i ∈ Finset.range n, i := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have h_two_sum : 2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
    rw [mul_comm]; exact Finset.sum_range_id_mul_two n
  have h_cast_sum : (∑ j ∈ Finset.Icc 1 n, ((n - j : ℕ) : ℝ)) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
    have h_eq : ((2 * ∑ j ∈ Finset.Icc 1 n, (n - j) : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h_nat_sum ▸ h_two_sum
    push_cast at h_eq
    linarith
  rw [Finset.sum_congr rfl h_term]
  simp_rw [div_mul_div_comm, one_mul, ← Finset.sum_div, h_cast_sum]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_eval : ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) := by
    field_simp [hn_ne, hn1_ne]
  rw [h_eval]
  norm_num

private lemma tendsto_pnat_coe : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨max b 1, by omega⟩, fun a ha ↦ (le_max_left b 1).trans ha⟩

private lemma tendsto_sum_finset {α β : Type*} [Preorder β] {s : Finset α} {f : α → β → ℝ}
    {g : α → ℝ} (h : ∀ a ∈ s, Tendsto (f a) atTop (nhds (g a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Asymptotic $k$-approval order bias of Serial Dictatorship (Corollary 7.6):
$\beta_n(\mathrm{SD}; u_k) \to 1$ as $n \to \infty$ over `ℕ+`. -/
theorem tendsto_orderBias_sd_kApproval {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ+ ↦ orderBias n (sdPrefRank n) (kApprovalScore k)) atTop (nhds 1) := by
  have h_lim : Tendsto (fun n : ℕ+ ↦ 1 - (k : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h_inv : Tendsto (fun n : ℕ+ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_pnat_coe)
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul h_inv)
  refine h_lim.congr' ?_
  filter_upwards [eventually_ge_atTop ⟨k + 1, Nat.succ_pos k⟩] with n hn
  have hkn : k < (n : ℕ) := by
    have : k + 1 ≤ (n : ℕ) := hn
    omega
  exact (orderBias_sd_kApprovalScore (n : ℕ) k hk hkn).symm

/-- Asymptotic normalized Borda order bias of Serial Dictatorship (Corollary 7.6):
$\beta_n(\mathrm{SD}; \sigma_n) \to 1 / 2$ as $n \to \infty$ over `ℕ+`. -/
theorem tendsto_orderBias_sd_borda :
    Tendsto (fun n : ℕ+ ↦ orderBias n (sdPrefRank n) (bordaScore n)) atTop (nhds (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⟨2, by omega⟩] with n hn
  exact (orderBias_sd_bordaScore (n : ℕ) hn).symm

/-! ### Asymptotic $k$-approval order bias of Naive Boston and Adaptive Boston -/

/-- Asymptotic $k$-approval order bias of Naive Boston (Theorem 7.7):
$\beta_n(\mathrm{NB}; u_k) \to z'_{k+1}(1)$ as $n \to \infty$ over `ℕ+`. -/
theorem tendsto_orderBias_nb_kApproval {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ+ ↦ orderBias n (nbPrefRank n) (kApprovalScore k))
      atTop (nhds (naiveZPrime (k + 1) 1)) := by
  refine (tendsto_pnat_prob_nbIndivExitRound_ge (by omega : 1 ≤ k + 1)
    zero_le_one le_rfl).congr' ?_
  filter_upwards [eventually_ge_atTop ⟨k + 1, Nat.succ_pos k⟩] with n hn
  have hkn : k < (n : ℕ) := by
    have : k + 1 ≤ (n : ℕ) := hn
    omega
  have hanti : ∀ p₁ p₂ : Fin n, p₁ ≤ p₂ →
      expectedAgentUtility n (nbPrefRank n) (kApprovalScore k) p₂ ≤
        expectedAgentUtility n (nbPrefRank n) (kApprovalScore k) p₁ := fun _ _ ha ↦
    expectedAgentUtility_nb_anti n
      (fun _ hs hsn ↦ (isPositionalScoringRule_kApprovalScore n k).succ_le hs hsn) ha
  have hset : {π : Profile n | k + 1 ≤ nbIndivExitRound n 1 π} =
      {π : Profile n | k < nbPrefRank n π (lastAgent n 1)} := by
    ext π
    simp only [Set.mem_ofPred_eq, nbPrefRank_lastAgent]
    omega
  rw [hset]
  exact (orderBias_kApprovalScore_eq_prob_gt_last (n : ℕ) k (nbPrefRank n)
    (fun π ↦ nbPrefRank_zero (n : ℕ) π (NeZero.pos (n : ℕ)))
    (nbPrefRank_bounds n) hanti hk hkn).symm

/-- Asymptotic $k$-approval order bias of Adaptive Boston (Theorem 7.8):
$\beta_n(\mathrm{AB}; u_k) \to 1 - e^{-1} \sum_{1 \le r \le s \le k} (1 - e^{-1})^{r-1} u_{rs}$
as $n \to \infty$ over `ℕ+`. -/
theorem tendsto_orderBias_ab_kApproval {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ+ ↦ orderBias n (abPrefRank n) (kApprovalScore k)) atTop
      (nhds (1 - Real.exp (-1) * ∑ r ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc r k,
        (1 - Real.exp (-1)) ^ (r - 1) * adaptiveU r s)) := by
  have h_sum_lim : Tendsto
      (fun n : ℕ+ ↦ 1 - ∑ s ∈ Finset.Icc 1 k,
        expectedRankDist n (abPrefRank n) (lastAgent n 1) s)
      atTop (nhds (1 - ∑ s ∈ Finset.Icc 1 k, adaptiveQ s 1)) := by
    refine tendsto_const_nhds.sub ?_
    exact tendsto_sum_finset fun s _ ↦
      tendsto_pnat_prob_abIndivPrefRank_eq s zero_le_one le_rfl
  have h_swap : ∑ s ∈ Finset.Icc 1 k, adaptiveQ s 1 =
      Real.exp (-1) * ∑ r ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc r k,
        (1 - Real.exp (-1)) ^ (r - 1) * adaptiveU r s := by
    have hq_eq : ∀ s : ℕ, adaptiveQ s 1 =
        ∑ r ∈ Finset.Icc 1 s, Real.exp (-1) * ((1 - Real.exp (-1)) ^ (r - 1) * adaptiveU r s) :=
      fun s ↦ by
        rw [adaptiveQ_eq_sum_exp]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        rw [adaptiveYPrime_one_right hr.1, adaptiveY_one_right hr.1, neg_mul, ← Real.exp_add]
        have h_zero : (r : ℝ) - 1 + (1 - (r : ℝ)) = 0 := by ring
        rw [h_zero, Real.exp_zero, Real.exp_neg]
        ring
    simp_rw [hq_eq]
    have h_bij : ∑ s ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 s,
          Real.exp (-1) * ((1 - Real.exp (-1)) ^ (r - 1) * adaptiveU r s) =
        ∑ r ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc r k,
          Real.exp (-1) * ((1 - Real.exp (-1)) ^ (r - 1) * adaptiveU r s) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨s, r⟩ hp ↦ ?_)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ ?_) (fun ⟨r, s⟩ hq ↦ ⟨⟨s, r⟩, ?_, rfl⟩)
        (fun ⟨_, _⟩ _ ↦ rfl)
      · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
        dsimp only at hp ⊢; omega
      · rw [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, h2⟩
        rw [heq_eq_eq] at h2; subst h2; rfl
      · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq ⊢
        dsimp only at hq ⊢; omega
    rw [h_bij, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h_swap] at h_sum_lim
  refine h_sum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop ⟨k + 1, Nat.succ_pos k⟩] with n hn
  have hkn : k < (n : ℕ) := by
    have : k + 1 ≤ (n : ℕ) := hn
    omega
  have hanti : ∀ p₁ p₂ : Fin n, p₁ ≤ p₂ →
      expectedAgentUtility n (abPrefRank n) (kApprovalScore k) p₂ ≤
        expectedAgentUtility n (abPrefRank n) (kApprovalScore k) p₁ := fun _ _ ha ↦
    expectedAgentUtility_ab_anti n
      (fun _ hs hsn ↦ (isPositionalScoringRule_kApprovalScore n k).succ_le hs hsn) ha
  exact (orderBias_kApprovalScore_eq_one_sub_sum (n : ℕ) k (abPrefRank n)
    (fun π ↦ abPrefRank_zero (n : ℕ) π (NeZero.pos (n : ℕ))) hanti hk hkn).symm

/-! ### Vanishing asymptotic normalized Borda order bias -/

/-- General Borda order-bias theorem (Theorem 7.9 schema): for any mechanism whose first agent
gets rank `1`, whose ranks lie in `[1, n]`, whose normalized Borda expected utility is
nonincreasing in agent order, and whose last-agent rank probabilities converge to `q s` with
`HasSum (fun s ↦ q (s + 1)) 1`, the normalized Borda order bias converges to `0`. -/
theorem tendsto_orderBias_borda_zero (prefRank : ∀ n : ℕ, Profile n → Fin n → ℕ)
    (q : ℕ → ℝ)
    (h0 : ∀ (n : ℕ) (hn : 0 < n) (π : Profile n), prefRank n π ⟨0, hn⟩ = 1)
    (hb : ∀ (n : ℕ) (π : Profile n) (a : Fin n), 1 ≤ prefRank n π a ∧ prefRank n π a ≤ n)
    (hanti : ∀ (n : ℕ) (p₁ p₂ : Fin n), p₁ ≤ p₂ →
      expectedAgentUtility n (prefRank n) (bordaScore n) p₂ ≤
        expectedAgentUtility n (prefRank n) (bordaScore n) p₁)
    (hq_lim : ∀ s : ℕ, 1 ≤ s →
      Tendsto (fun n : ℕ+ ↦
        (icMeasure n).real {π : Profile n | prefRank n π (lastAgent n 1) = s})
        atTop (nhds (q s)))
    (hq_sum : HasSum (fun s : ℕ ↦ q (s + 1)) 1) :
    Tendsto (fun n : ℕ+ ↦ orderBias n (prefRank n) (bordaScore n)) atTop (nhds 0) := by
  have hq_nn : ∀ s : ℕ, 0 ≤ q (s + 1) := fun s ↦
    ge_of_tendsto (hq_lim (s + 1) (by omega)) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have h_part_lim : Tendsto (fun s₀ : ℕ ↦ ∑ s ∈ Finset.range s₀, q (s + 1)) atTop (nhds 1) :=
    (hasSum_iff_tendsto_nat_of_nonneg hq_nn 1).mp hq_sum
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := (h_part_lim.eventually (lt_mem_nhds (by linarith : 1 - ε / 2 < 1))).exists
  have h_icc_eq : ∀ m : ℕ, ∑ s ∈ Finset.Icc 1 m, q s = ∑ s ∈ Finset.range m, q (s + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]
  have h_fin_lim : Tendsto
      (fun n : ℕ+ ↦ ∑ s ∈ Finset.Icc 1 s₀,
        expectedRankDist n (prefRank n) (lastAgent n 1) s * bordaScore n s)
      atTop (nhds (∑ s ∈ Finset.Icc 1 s₀, q s * 1)) :=
    tendsto_sum_finset fun s hs ↦
      (hq_lim s (Finset.mem_Icc.mp hs).1).mul
        ((tendsto_bordaScore (Finset.mem_Icc.mp hs).1).comp tendsto_pnat_coe)
  simp only [mul_one, h_icc_eq s₀] at h_fin_lim
  obtain ⟨N₁, hN₁⟩ :=
    (h_fin_lim.eventually (lt_mem_nhds (by linarith : 1 - ε < _))).exists_forall_of_atTop
  refine ⟨max N₁ ⟨max s₀ 2, by omega⟩, fun n hn ↦ ?_⟩
  have hn_N1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_s₀ : s₀ ≤ (n : ℕ) :=
    (le_max_left s₀ 2).trans ((le_max_right N₁ ⟨max s₀ 2, by omega⟩).trans hn)
  have hn_2 : 2 ≤ (n : ℕ) :=
    (le_max_right s₀ 2).trans ((le_max_right N₁ ⟨max s₀ 2, by omega⟩).trans hn)
  rw [orderBias_bordaScore_eq_one_sub_last (n : ℕ) (prefRank n)
    (fun π ↦ h0 n (NeZero.pos (n : ℕ)) π) (fun p₁ p₂ hp ↦ hanti n p₁ p₂ hp) hn_2]
  have h_le_one : expectedAgentUtility n (prefRank n) (bordaScore n) (lastAgent n 1) ≤ 1 := by
    rw [expectedAgentUtility_def]
    calc
      (∑ j ∈ Finset.Icc 1 (n : ℕ),
          expectedRankDist (n : ℕ) (prefRank n) (lastAgent n 1) j * bordaScore n j)
          ≤ ∑ j ∈ Finset.Icc 1 (n : ℕ),
              expectedRankDist (n : ℕ) (prefRank n) (lastAgent n 1) j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            exact mul_le_of_le_one_right (expectedRankDist_nonneg _ _ _ _)
              ((isPositionalScoringRule_bordaScore n).1 j hj.1 hj.2).2
      _ = 1 := sum_expectedRankDist_eq_one (n : ℕ) (prefRank n) (lastAgent n 1)
          (fun π ↦ hb n π (lastAgent n 1))
  have h_ge_sum :
      (∑ s ∈ Finset.Icc 1 s₀,
        expectedRankDist n (prefRank n) (lastAgent n 1) s * bordaScore n s) ≤
      expectedAgentUtility n (prefRank n) (bordaScore n) (lastAgent n 1) := by
    rw [expectedAgentUtility_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hn_s₀)
      fun j hj _ ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact mul_nonneg (expectedRankDist_nonneg _ _ _ _)
      ((isPositionalScoringRule_bordaScore n).1 j hj.1 hj.2).1
  have h_gt : 1 - ε < expectedAgentUtility n (prefRank n) (bordaScore n) (lastAgent n 1) :=
    lt_of_lt_of_le (hN₁ n hn_N1) h_ge_sum
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr h_le_one)]
  linarith

/-- Asymptotic normalized Borda order bias of Naive Boston (Theorem 7.9):
$\beta_n(\mathrm{NB}; \sigma_n) \to 0$ as $n \to \infty$ over `ℕ+`. -/
theorem tendsto_orderBias_nb_borda :
    Tendsto (fun n : ℕ+ ↦ orderBias n (nbPrefRank n) (bordaScore n)) atTop (nhds 0) :=
  tendsto_orderBias_borda_zero nbPrefRank (fun s ↦ naiveQ s 1)
    (fun n hn π ↦ nbPrefRank_zero n π hn) nbPrefRank_bounds
    (fun n _ _ ha ↦ expectedAgentUtility_nb_anti n
      (fun _ hs hsn ↦ (isPositionalScoringRule_bordaScore n).succ_le hs hsn) ha)
    (fun s hs ↦ (tendsto_pnat_prob_nbIndivExitRound_eq hs zero_le_one le_rfl).congr fun n ↦ by
      simp only [nbPrefRank_lastAgent])
    (hasSum_naiveQ zero_le_one le_rfl)

/-- Asymptotic normalized Borda order bias of Adaptive Boston (Theorem 7.9):
$\beta_n(\mathrm{AB}; \sigma_n) \to 0$ as $n \to \infty$ over `ℕ+`. -/
theorem tendsto_orderBias_ab_borda :
    Tendsto (fun n : ℕ+ ↦ orderBias n (abPrefRank n) (bordaScore n)) atTop (nhds 0) :=
  tendsto_orderBias_borda_zero abPrefRank (fun s ↦ adaptiveQ s 1)
    (fun n hn π ↦ abPrefRank_zero n π hn) abPrefRank_bounds
    (fun n _ _ ha ↦ expectedAgentUtility_ab_anti n
      (fun _ hs hsn ↦ (isPositionalScoringRule_bordaScore n).succ_le hs hsn) ha)
    (fun s _ ↦ tendsto_pnat_prob_abIndivPrefRank_eq s zero_le_one le_rfl)
    (hasSum_adaptiveQ zero_le_one le_rfl)

/-! ### Table 4 closed-form limits and Naive Boston $k = 3$ erratum -/

/-- Closed-form $1$-approval order-bias limit for Naive Boston (Table 4):
$z'_2(1) = 1 - e^{-1}$. -/
theorem nb_kApproval_bias_limit_one : naiveZPrime 2 1 = 1 - Real.exp (-1) :=
  naiveZPrime_two_left 1

/-- Closed-form $2$-approval order-bias limit for Naive Boston (Table 4):
$z'_3(1) = (1 - e^{-1})(1 - e^{-1} e^{-e^{-1}})$. -/
theorem nb_kApproval_bias_limit_two :
    naiveZPrime 3 1 = (1 - Real.exp (-1)) * (1 - Real.exp (-1) * Real.exp (-Real.exp (-1))) := by
  rw [naiveZPrime_succ (by omega : 1 ≤ 2), nb_kApproval_bias_limit_one,
    naiveF_one_right (by omega : 1 ≤ 2), omegaSeq_succ (by omega : 1 ≤ 2), omegaSeq_two]

/-- Closed-form $3$-approval order-bias limit for Naive Boston (Table 4, corrected):
$z'_4(1) = (1 - e^{-1})(1 - e^{-1} e^{-e^{-1}})
(1 - e^{-1} e^{-e^{-1}} e^{-e^{-1} e^{-e^{-1}}})$. -/
theorem nb_kApproval_bias_limit_three :
    naiveZPrime 4 1 =
      (1 - Real.exp (-1)) * (1 - Real.exp (-1) * Real.exp (-Real.exp (-1))) *
        (1 - Real.exp (-1) * Real.exp (-Real.exp (-1)) *
          Real.exp (-(Real.exp (-1) * Real.exp (-Real.exp (-1))))) := by
  rw [naiveZPrime_succ (by omega : 1 ≤ 3), nb_kApproval_bias_limit_two,
    naiveF_one_right (by omega : 1 ≤ 3), omegaSeq_succ (by omega : 1 ≤ 3),
    omegaSeq_succ (by omega : 1 ≤ 2), omegaSeq_two]

/-- Erratum for Table 4 (`arxiv.tex:1555`): the printed Naive Boston $k = 3$ cell omits a factor
$e^{-1}$ in the exponent of the third factor, so the true limit `naiveZPrime 4 1` is strictly
less than the printed product. -/
theorem errata_table4_nb_three_ne :
    naiveZPrime 4 1 <
      (1 - Real.exp (-1)) * (1 - Real.exp (-1) * Real.exp (-Real.exp (-1))) *
        (1 - Real.exp (-1) * Real.exp (-Real.exp (-1)) *
          Real.exp (-Real.exp (-Real.exp (-1)))) := by
  rw [nb_kApproval_bias_limit_three]
  set a : ℝ := Real.exp (-1)
  set b : ℝ := Real.exp (-a)
  have ha_pos : 0 < a := Real.exp_pos (-1)
  have ha_lt : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hb_pos : 0 < b := Real.exp_pos (-a)
  have hb_lt : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hab_lt_b : a * b < b := mul_lt_of_lt_one_left hb_pos ha_lt
  have hexp_lt : Real.exp (-b) < Real.exp (-(a * b)) := Real.exp_lt_exp.mpr (by linarith)
  have hmul_lt : a * b * Real.exp (-b) < a * b * Real.exp (-(a * b)) :=
    mul_lt_mul_of_pos_left hexp_lt (mul_pos ha_pos hb_pos)
  have h3_lt : 1 - a * b * Real.exp (-(a * b)) < 1 - a * b * Real.exp (-b) := by linarith
  have hab_lt1 : a * b < 1 := hab_lt_b.trans hb_lt
  have hprefix_pos : 0 < (1 - a) * (1 - a * b) := mul_pos (by linarith) (by linarith)
  exact mul_lt_mul_of_pos_left h3_lt hprefix_pos

private lemma adaptiveU_three_three : adaptiveU 3 3 = Real.exp (-3) := by
  rw [adaptiveU_recurrence (by omega : 2 ≤ 3) le_rfl,
    adaptiveU_of_lt (by omega : 2 < 3), mul_zero, add_zero, adaptiveU_two_left]
  norm_num
  rw [← Real.exp_add]
  norm_num

/-- Closed-form $1$-approval order-bias limit for Adaptive Boston (Table 4): $1 - e^{-1}$. -/
theorem ab_kApproval_bias_limit_one :
    1 - Real.exp (-1) * ∑ r ∈ Finset.Icc 1 1, ∑ s ∈ Finset.Icc r 1,
      (1 - Real.exp (-1)) ^ (r - 1) * adaptiveU r s =
      1 - Real.exp (-1) := by
  simp [Finset.Icc_self]

/-- Closed-form $2$-approval order-bias limit for Adaptive Boston (Table 4):
$(1 - e^{-1})(1 - e^{-2})$. -/
theorem ab_kApproval_bias_limit_two :
    1 - Real.exp (-1) * ∑ r ∈ Finset.Icc 1 2, ∑ s ∈ Finset.Icc r 2,
      (1 - Real.exp (-1)) ^ (r - 1) * adaptiveU r s =
      (1 - Real.exp (-1)) * (1 - Real.exp (-2)) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.sub_self, pow_zero, one_mul, show 2 - 1 = 1 by rfl, pow_one,
    adaptiveU_one_one, adaptiveU_one_of_gt (by omega : 1 < 2), add_zero]
  rw [adaptiveU_two_left]
  norm_num
  have he2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  calc
    1 - Real.exp (-1) * (1 + (1 - Real.exp (-1)) * Real.exp (-1))
        = 1 - Real.exp (-1) - Real.exp (-1) * Real.exp (-1) +
            Real.exp (-1) * (Real.exp (-1) * Real.exp (-1)) := by ring
    _ = (1 - Real.exp (-1)) * (1 - Real.exp (-2)) := by rw [he2]; ring

/-- Closed-form $3$-approval order-bias limit for Adaptive Boston (Table 4):
$(1 - e^{-1})(1 - e^{-2}) - (1 - e^{-1})^2 (e^{-2} + e^{-4})$. -/
theorem ab_kApproval_bias_limit_three :
    1 - Real.exp (-1) * ∑ r ∈ Finset.Icc 1 3, ∑ s ∈ Finset.Icc r 3,
      (1 - Real.exp (-1)) ^ (r - 1) * adaptiveU r s =
      (1 - Real.exp (-1)) * (1 - Real.exp (-2)) -
        (1 - Real.exp (-1)) ^ 2 * (Real.exp (-2) + Real.exp (-4)) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_Icc_succ_top (by omega : 2 ≤ 3),
    Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.sub_self, pow_zero, one_mul, show 2 - 1 = 1 by rfl, pow_one,
    show 3 - 1 = 2 by rfl, adaptiveU_one_one, adaptiveU_one_of_gt (by omega : 1 < 2),
    adaptiveU_one_of_gt (by omega : 1 < 3), add_zero]
  rw [adaptiveU_two_left 2, adaptiveU_two_left 3, adaptiveU_three_three]
  norm_num
  have he2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  have he4 : Real.exp (-1) * Real.exp (-3) = Real.exp (-4) := by
    rw [← Real.exp_add]; norm_num
  calc
    1 - Real.exp (-1) * (1 + ((1 - Real.exp (-1)) * Real.exp (-1) +
        (1 - Real.exp (-1)) * (Real.exp (-1) * (1 - Real.exp (-1)))) +
        (1 - Real.exp (-1)) ^ 2 * Real.exp (-3))
        = (1 - Real.exp (-1) - Real.exp (-1) * Real.exp (-1) +
            Real.exp (-1) * (Real.exp (-1) * Real.exp (-1))) -
          (1 - Real.exp (-1)) ^ 2 *
            (Real.exp (-1) * Real.exp (-1) + Real.exp (-1) * Real.exp (-3)) := by ring
    _ = (1 - Real.exp (-1)) * (1 - Real.exp (-2)) -
          (1 - Real.exp (-1)) ^ 2 * (Real.exp (-2) + Real.exp (-4)) := by
      rw [he2, he4]; ring

/-- Closed-form $1$-approval order-bias limit for Serial Dictatorship (Table 4): $1$. -/
theorem sd_kApproval_bias_limit_one :
    Tendsto (fun n : ℕ+ ↦ orderBias n (sdPrefRank n) (kApprovalScore 1)) atTop (nhds 1) :=
  tendsto_orderBias_sd_kApproval (by omega)

/-- Closed-form $2$-approval order-bias limit for Serial Dictatorship (Table 4): $1$. -/
theorem sd_kApproval_bias_limit_two :
    Tendsto (fun n : ℕ+ ↦ orderBias n (sdPrefRank n) (kApprovalScore 2)) atTop (nhds 1) :=
  tendsto_orderBias_sd_kApproval (by omega)

/-- Closed-form $3$-approval order-bias limit for Serial Dictatorship (Table 4): $1$. -/
theorem sd_kApproval_bias_limit_three :
    Tendsto (fun n : ℕ+ ↦ orderBias n (sdPrefRank n) (kApprovalScore 3)) atTop (nhds 1) :=
  tendsto_orderBias_sd_kApproval (by omega)

end Papers.arxiv_2205_15418
