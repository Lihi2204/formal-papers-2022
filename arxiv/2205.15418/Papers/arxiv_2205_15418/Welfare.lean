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
public import Papers.arxiv_2205_15418.StochasticDominance
public import Papers.arxiv_2205_15418.LimitFunctions
public import Papers.arxiv_2205_15418.SerialDictatorship
public import Papers.arxiv_2205_15418.NaiveBoston
public import Papers.arxiv_2205_15418.AdaptiveBoston

/-!
# Asymptotic Utilitarian Welfare of Assignment Mechanisms

This module formalizes Section 6 of Pritchard and Wilson (`arXiv:2205.15418v1`) under standard
Lean axioms: induced utilitarian welfare under positional scoring rules, the repaired general
asymptotic welfare theorem (`tendstoInProb_welfare_asymptotics`) and its specializations to
Naive Boston, Adaptive Boston, and Serial Dictatorship, $k$-approval welfare limits (including
Naive Boston strictly dominating Serial Dictatorship for every $k \ge 1$ and all three limits
approaching $1$ as $k \to \infty$), the closed-form entries of Table 3, and Borda welfare
convergence to $\theta$ (and $1$ over all agents).

## Main declarations

- `Papers.arxiv_2205_15418.welfare`: Total induced utility $W_n(\theta)$.
- `Papers.arxiv_2205_15418.tendstoInProb_welfare_asymptotics`,
  `Papers.arxiv_2205_15418.tendstoInProb_welfare_nb`,
  `Papers.arxiv_2205_15418.tendstoInProb_welfare_ab`,
  `Papers.arxiv_2205_15418.tendstoInProb_welfare_sd`:
  Repaired Theorem 6.2 and its specializations to the three mechanisms.
- `Papers.arxiv_2205_15418.tendstoInProb_kApproval_welfare`,
  `Papers.arxiv_2205_15418.tendstoInProb_kApproval_welfare_nb`,
  `Papers.arxiv_2205_15418.tendstoInProb_kApproval_welfare_ab`,
  `Papers.arxiv_2205_15418.tendstoInProb_kApproval_welfare_sd`:
  Corollary 6.3 for $k$-approval utilities, `sd_kApproval_limit_lt_nb`, and
  `tendsto_kApproval_limit_nb`, `tendsto_kApproval_limit_ab`, `tendsto_kApproval_limit_sd`.
- `Papers.arxiv_2205_15418.nb_kApproval_limit_one`, `nb_kApproval_limit_two`,
  `nb_kApproval_limit_three`, `errata_table3_nb_three_ne`,
  `ab_kApproval_limit_one`, `ab_kApproval_limit_two`, `ab_kApproval_limit_three`,
  `sd_kApproval_limit_one`, `sd_kApproval_limit_two`, `sd_kApproval_limit_three`:
  Table 3 closed forms and the typographical discrepancy in the Naive Boston $k = 3$ entry.
- `Papers.arxiv_2205_15418.tendstoInProb_borda_welfare`,
  `Papers.arxiv_2205_15418.tendstoInProb_borda_welfare_nb`,
  `Papers.arxiv_2205_15418.tendstoInProb_borda_welfare_ab`,
  `Papers.arxiv_2205_15418.tendstoInProb_borda_welfare_sd`:
  Corollaries 6.4 and 6.5 for normalized Borda utilities.

## Source correspondence

- `arxiv.tex`, Section 6:
  , ,
  , ,
  , .

## Formalization Notes

- Theorem 6.2 (, `arxiv.tex:1248-1261`) omits the mass
  conservation condition $\sum_{s=1}^\infty \int_0^\theta q_s(\phi)\,d\phi = \theta$ and total
  count convergence $\frac{1}{n}\sum_{s=1}^n S_n(s,\theta) \to_p \theta$ needed in its proof
  (see `ErrataCounterexamples.lean`); `tendstoInProb_welfare_asymptotics` includes both.
- Table 3 (, `arxiv.tex:1341`) omits a factor $e^{-1}$ in the third exponent
  of the Naive Boston $k = 3$ cell, printing
  $1 - e^{-1} e^{-e^{-1}} e^{-e^{-e^{-1}}}$ instead of $1 - \omega_4$
  (`errata_table3_nb_three_ne`).
-/

public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### Welfare definition and total obtained-count conservation -/

/-- Utilitarian welfare $W_n(\theta) = \sum_{s=1}^n \sigma_n(s) S_n(s, \theta)$ induced by
scoring rule `σ` on rank counts `S`. -/
def welfare (n : ℕ) (σ : ℕ → ℝ) (S : ℕ → ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 n, σ s * S s

/-- Unfolding lemma for `welfare`. -/
theorem welfare_def (n : ℕ) (σ : ℕ → ℝ) (S : ℕ → ℝ) :
    welfare n σ S = ∑ s ∈ Finset.Icc 1 n, σ s * S s := by rfl

/-- Welfare for `n = 0` agents is `0`. -/
@[simp] theorem welfare_zero (σ : ℕ → ℝ) (S : ℕ → ℝ) : welfare 0 σ S = 0 := by
  rw [welfare_def]; simp

/-- Welfare is nonnegative under any positional scoring rule on nonnegative rank counts. -/
theorem welfare_nonneg {n : ℕ} {σ S : ℕ → ℝ} (hσ : IsPositionalScoringRule n σ)
    (hS : ∀ s, 1 ≤ s → s ≤ n → 0 ≤ S s) : 0 ≤ welfare n σ S := by
  rw [welfare_def]
  exact Finset.sum_nonneg fun s hs ↦ by
    rw [Finset.mem_Icc] at hs
    exact mul_nonneg (hσ.1 s hs.1 hs.2).1 (hS s hs.1 hs.2)

/-- Under $k$-approval with `k ≤ n`, welfare equals the sum of rank counts `1 ≤ s ≤ k`. -/
theorem welfare_kApprovalScore {n k : ℕ} (hk : k ≤ n) (S : ℕ → ℝ) :
    welfare n (kApprovalScore k) S = ∑ s ∈ Finset.Icc 1 k, S s := by
  rw [welfare_def, ← Finset.sum_subset (Finset.Icc_subset_Icc_right hk)]
  · exact Finset.sum_congr rfl fun s hs ↦ by
      rw [Finset.mem_Icc] at hs; rw [kApprovalScore_of_le hs.1 hs.2, one_mul]
  · intro s hs hsk
    rw [Finset.mem_Icc] at hs hsk
    rw [kApprovalScore_of_gt (by omega), zero_mul]

/-- For any assignment map whose preference ranks on `initialAgents n θ` lie in `[1, n]`, the
rank counts over `1 ≤ s ≤ n` sum to `(initialAgents n θ).card`. -/
theorem sum_obtainedCount_eq_card_initialAgents (n : ℕ) (prefRank : Profile n → Fin n → ℕ)
    (θ : ℝ) (π : Profile n)
    (hb : ∀ a ∈ initialAgents n θ, 1 ≤ prefRank π a ∧ prefRank π a ≤ n) :
    (∑ s ∈ Finset.Icc 1 n,
        (((initialAgents n θ).filter (fun a ↦ prefRank π a = s)).card : ℝ)) =
      ((initialAgents n θ).card : ℝ) := by
  rw [← Nat.cast_sum]
  have h_maps : ∀ a ∈ initialAgents n θ, prefRank π a ∈ Finset.Icc 1 n := fun a ha ↦
    Finset.mem_Icc.mpr (hb a ha)
  rw [← Finset.card_eq_sum_card_fiberwise h_maps]

private lemma tendsto_one_div_mul_floor {θ : ℝ} (h0 : 0 ≤ θ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (⌊(n : ℝ) * θ⌋₊ : ℝ))
      Filter.atTop (nhds θ) := by
  have h_low : Filter.Tendsto (fun n : ℕ ↦ θ - 1 / (n : ℝ)) Filter.atTop (nhds θ) := by
    simpa using (tendsto_const_nhds (x := θ)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h_sq : ∀ᶠ n : ℕ in Filter.atTop,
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

private lemma tendstoInProb_sum_obtainedCount (prefRank : ∀ n, Profile n → Fin n → ℕ)
    (hb : ∀ n (π : Profile n) a, 1 ≤ prefRank n π a ∧ prefRank n π a ≤ n)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n,
        (((initialAgents n θ).filter (fun a ↦ prefRank n π a = s)).card : ℝ)) θ := by
  refine (tendstoInProb_of_tendsto (fun n ↦ icMeasure n)
    (tendsto_one_div_mul_floor h0)).congr_eventually (Eventually.of_forall fun n π ↦ ?_)
  rw [← card_initialAgents n h0 h1,
    sum_obtainedCount_eq_card_initialAgents n (prefRank n) θ π fun a _ ↦ hb n π a]

/-- Normalized total obtained-rank count `(1 / n) * ∑_{s=1}^n nbObtainedCount n s θ` converges
in probability to `θ` for `θ ∈ [0, 1]`. -/
theorem tendstoInProb_sum_nbObtainedCount {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n, nbObtainedCount n s θ π) θ := by
  simpa only [nbObtainedCount_def] using
    tendstoInProb_sum_obtainedCount nbPrefRank (fun n π a ↦ nbPrefRank_bounds n π a) h0 h1

/-- Normalized total obtained-rank count `(1 / n) * ∑_{s=1}^n abObtainedCount n s θ` converges
in probability to `θ` for `θ ∈ [0, 1]`. -/
theorem tendstoInProb_sum_abObtainedCount {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n, abObtainedCount n s θ π) θ := by
  simpa only [abObtainedCount_def] using
    tendstoInProb_sum_obtainedCount abPrefRank (fun n π a ↦ abPrefRank_bounds n π a) h0 h1

/-- Normalized total obtained-rank count `(1 / n) * ∑_{s=1}^n sdObtainedCount n s θ` converges
in probability to `θ` for `θ ∈ [0, 1]`. -/
theorem tendstoInProb_sum_sdObtainedCount {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n, sdObtainedCount n s θ π) θ := by
  simpa only [sdObtainedCount_def] using
    tendstoInProb_sum_obtainedCount sdPrefRank
      (fun n π a ↦ ⟨(sdPrefRank_bounds n π a).1,
        (sdPrefRank_bounds n π a).2.trans (by have := a.isLt; omega)⟩) h0 h1

/-! ### Theorem 6.2 (`thm:welfare_asymptotics`, repaired) and specializations -/

private lemma integral_nonneg_of_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {S : ∀ n, ℕ → Ω n → ℝ}
    {c : ℝ} {s : ℕ} (hs : 1 ≤ s) (hS_nonneg : ∀ n s' ω, 1 ≤ s' → s' ≤ n → 0 ≤ S n s' ω)
    (hS_lim : TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * S n s ω) c) :
    0 ≤ c := by
  by_contra hc; push Not at hc
  let ε : ℝ := -c / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have h_ev : ∀ᶠ n in Filter.atTop,
      (1 : ℝ) ≤ (P n).real {ω | ε < |(1 / (n : ℝ)) * S n s ω - c|} := by
    filter_upwards [eventually_ge_atTop s] with n hn
    have h_univ : {ω : Ω n | ε < |(1 / (n : ℝ)) * S n s ω - c|} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ?_
      have h_nn : 0 ≤ (1 / (n : ℝ)) * S n s ω :=
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (hS_nonneg n s ω hs hn)
      have h_lt : ε < (1 / (n : ℝ)) * S n s ω - c := by dsimp [ε]; linarith
      exact h_lt.trans_le (le_abs_self _)
    rw [h_univ, probReal_univ]
  have h_le := ge_of_tendsto (hS_lim ε hε) h_ev
  linarith

private lemma lam_mem_Icc_of_tendsto {σ : ℕ → ℕ → ℝ} {lam : ℕ → ℝ}
    (hσ : ∀ n, IsPositionalScoringRule n (σ n)) {s : ℕ} (hs : 1 ≤ s)
    (hlam : Filter.Tendsto (fun n ↦ σ n s) Filter.atTop (nhds (lam s))) :
    0 ≤ lam s ∧ lam s ≤ 1 :=
  ⟨ge_of_tendsto hlam ((eventually_ge_atTop s).mono fun n hn ↦ ((hσ n).1 s hs hn).1),
   le_of_tendsto hlam ((eventually_ge_atTop s).mono fun n hn ↦ ((hσ n).1 s hs hn).2)⟩

private lemma sum_Icc_one_eq_sum_range (n : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 n, f s = ∑ s ∈ Finset.range n, f (s + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.sum_range_succ, ih]

/-- Summability of the limiting welfare series `∑' s, lam (s + 1) * ∫ φ in 0..θ, q (s + 1) φ`
when rank integrals are nonnegative and summable and `lam (s + 1) ∈ [0, 1]`. -/
theorem summable_lam_mul_integral_of_hasSum {q : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {θ : ℝ}
    (hq_nonneg : ∀ s, 1 ≤ s → 0 ≤ ∫ φ in (0 : ℝ)..θ, q s φ)
    (hlam_mem : ∀ s, 1 ≤ s → 0 ≤ lam s ∧ lam s ≤ 1)
    (hq_sum : HasSum (fun s : ℕ ↦ ∫ φ in (0 : ℝ)..θ, q (s + 1) φ) θ) :
    Summable (fun s : ℕ ↦ lam (s + 1) * ∫ φ in (0 : ℝ)..θ, q (s + 1) φ) :=
  Summable.of_nonneg_of_le
    (fun s ↦ mul_nonneg (hlam_mem (s + 1) (by omega)).1 (hq_nonneg (s + 1) (by omega)))
    (fun s ↦ mul_le_of_le_one_left (hq_nonneg (s + 1) (by omega))
      (hlam_mem (s + 1) (by omega)).2)
    hq_sum.summable

/-- Theorem 6.2 (`thm:welfare_asymptotics`, repaired): under rank-by-rank convergence in
probability of `(1 / n) * S n s` to `∫₀^θ q_s`, mass conservation `∑_s ∫₀^θ q_s = θ`, total
count convergence `(1 / n) * ∑_{s=1}^n S n s →_p θ`, and pointwise convergence `σ_n(s) → λ_s`
of positional scoring rules, the normalized welfare `(1 / n) * W_n(θ)` converges in probability to
`∑_{s=1}^∞ λ_s ∫₀^θ q_s(φ) dφ`. -/
theorem tendstoInProb_welfare_asymptotics {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : ∀ n, ℕ → Ω n → ℝ) (q : ℕ → ℝ → ℝ) (σ : ℕ → ℕ → ℝ) (lam : ℕ → ℝ) (θ : ℝ)
    (hS_nonneg : ∀ n s ω, 1 ≤ s → s ≤ n → 0 ≤ S n s ω)
    (hS_lim : ∀ s, 1 ≤ s →
      TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * S n s ω) (∫ φ in (0 : ℝ)..θ, q s φ))
    (hS_sum : TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n, S n s ω) θ)
    (hq_sum : HasSum (fun s : ℕ ↦ ∫ φ in (0 : ℝ)..θ, q (s + 1) φ) θ)
    (hσ : ∀ n, IsPositionalScoringRule n (σ n))
    (hlam : ∀ s, 1 ≤ s → Filter.Tendsto (fun n ↦ σ n s) Filter.atTop (nhds (lam s))) :
    TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * welfare n (σ n) (fun s ↦ S n s ω))
      (∑' s : ℕ, lam (s + 1) * ∫ φ in (0 : ℝ)..θ, q (s + 1) φ) := by
  have hI_nonneg : ∀ s, 1 ≤ s → 0 ≤ ∫ φ in (0 : ℝ)..θ, q s φ := fun s hs ↦
    integral_nonneg_of_tendstoInProb hs hS_nonneg (hS_lim s hs)
  have hlam_mem : ∀ s, 1 ≤ s → 0 ≤ lam s ∧ lam s ≤ 1 := fun s hs ↦
    lam_mem_Icc_of_tendsto hσ hs (hlam s hs)
  have h_summ : Summable (fun s : ℕ ↦ lam (s + 1) * ∫ φ in (0 : ℝ)..θ, q (s + 1) φ) :=
    summable_lam_mul_integral_of_hasSum hI_nonneg hlam_mem hq_sum
  let L : ℝ := ∑' s : ℕ, lam (s + 1) * ∫ φ in (0 : ℝ)..θ, q (s + 1) φ
  have hL_sum : HasSum (fun s : ℕ ↦ lam (s + 1) * ∫ φ in (0 : ℝ)..θ, q (s + 1) φ) L :=
    h_summ.hasSum
  intro ε hε
  let I : ℕ → ℝ := fun s ↦ ∫ φ in (0 : ℝ)..θ, q (s + 1) φ
  have h_tail_lim := Metric.tendsto_atTop.mp hq_sum.tendsto_sum_nat (ε / 3) (by positivity)
  obtain ⟨s', hs'⟩ := h_tail_lim
  let T_I : ℝ := θ - ∑ s ∈ Finset.range s', I s
  let T_L : ℝ := L - ∑ s ∈ Finset.range s', lam (s + 1) * I s
  have hT_I_sum : HasSum (fun s : ℕ ↦ I (s + s')) T_I := (hasSum_nat_add_iff' s').mpr hq_sum
  have hT_L_sum : HasSum (fun s : ℕ ↦ lam (s + s' + 1) * I (s + s')) T_L :=
    (hasSum_nat_add_iff' s').mpr hL_sum
  have hT_L_nn : 0 ≤ T_L := hT_L_sum.nonneg fun s ↦
    mul_nonneg (hlam_mem (s + s' + 1) (by omega)).1 (hI_nonneg (s + s' + 1) (by omega))
  have hT_L_le : T_L ≤ T_I := hasSum_le (fun s ↦ mul_le_of_le_one_left
    (hI_nonneg (s + s' + 1) (by omega)) (hlam_mem (s + s' + 1) (by omega)).2) hT_L_sum hT_I_sum
  have hT_I_lt : T_I < ε / 3 := by
    have h_dist := hs' s' le_rfl
    rw [Real.dist_eq, abs_sub_comm] at h_dist
    exact (le_abs_self T_I).trans_lt h_dist
  let δ : ℝ := ε / 3 - T_I
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let Y : ∀ n, Ω n → ℝ := fun n ω ↦
    ∑ s ∈ Finset.range s', (σ n (s + 1) * ((1 / (n : ℝ)) * S n (s + 1) ω) - lam (s + 1) * I s)
  let R : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ s ∈ Finset.Ico s' n, (1 / (n : ℝ)) * S n (s + 1) ω
  have hY : TendstoInProb P Y 0 := by
    have h_term : ∀ s ∈ Finset.range s',
        TendstoInProb P (fun n ω ↦ σ n (s + 1) * ((1 / (n : ℝ)) * S n (s + 1) ω) -
          lam (s + 1) * I s) 0 := fun s _ ↦ by
      have h_mul := (tendstoInProb_of_tendsto P (hlam (s + 1) (by omega))).mul
        (hS_lim (s + 1) (by omega))
      have h_sub := h_mul.sub (tendstoInProb_const P (lam (s + 1) * I s))
      rwa [sub_self] at h_sub
    simpa [Y] using TendstoInProb.sum_finset (P := P) (Finset.range s') h_term
  have hR : TendstoInProb P R T_I := by
    let R' : ∀ n, Ω n → ℝ := fun n ω ↦
      (1 / (n : ℝ)) * (∑ s ∈ Finset.Icc 1 n, S n s ω) -
        ∑ s ∈ Finset.range s', (1 / (n : ℝ)) * S n (s + 1) ω
    have hR' : TendstoInProb P R' T_I :=
      hS_sum.sub (TendstoInProb.sum_finset (Finset.range s') fun s _ ↦ hS_lim (s + 1) (by omega))
    refine hR'.congr_eventually ?_
    filter_upwards [eventually_ge_atTop s'] with n hn ω
    dsimp [R', R]
    rw [sum_Icc_one_eq_sum_range, Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hn]
    ring
  have h_upper : Filter.Tendsto
      (fun n ↦ (P n).real {ω | ε / 3 < |Y n ω - 0|} + (P n).real {ω | δ < |R n ω - T_I|})
      Filter.atTop (nhds 0) := by
    simpa using (hY (ε / 3) (by positivity)).add (hR δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop s'] with n hn
  have h_sub : {ω : Ω n | ε < |(1 / (n : ℝ)) * welfare n (σ n) (fun s ↦ S n s ω) - L|} ⊆
      {ω : Ω n | ε / 3 < |Y n ω - 0|} ∪ {ω : Ω n | δ < |R n ω - T_I|} := by
    intro ω (hω : ε < |(1 / (n : ℝ)) * welfare n (σ n) (fun s ↦ S n s ω) - L|)
    have h_decomp : (1 / (n : ℝ)) * welfare n (σ n) (fun s ↦ S n s ω) - L =
        Y n ω + (∑ s ∈ Finset.Ico s' n, σ n (s + 1) * ((1 / (n : ℝ)) * S n (s + 1) ω)) -
          T_L := by
      rw [welfare_def, sum_Icc_one_eq_sum_range, Finset.mul_sum,
        ← Finset.sum_range_add_sum_Ico _ hn]
      have hL_eq : L = (∑ s ∈ Finset.range s', lam (s + 1) * I s) + T_L := by dsimp [T_L]; ring
      dsimp [Y]
      rw [Finset.sum_sub_distrib, hL_eq]
      simp_rw [mul_left_comm (1 / (n : ℝ)) (σ n _) (S n _ ω)]
      ring
    have h_tail_nn :
        0 ≤ ∑ s ∈ Finset.Ico s' n, σ n (s + 1) * ((1 / (n : ℝ)) * S n (s + 1) ω) := by
      refine Finset.sum_nonneg fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      exact mul_nonneg ((hσ n).1 (s + 1) (by omega) (by omega)).1
        (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (hS_nonneg n (s + 1) ω (by omega)
          (by omega)))
    have h_tail_le :
        (∑ s ∈ Finset.Ico s' n, σ n (s + 1) * ((1 / (n : ℝ)) * S n (s + 1) ω)) ≤ R n ω := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      exact mul_le_of_le_one_left
        (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (hS_nonneg n (s + 1) ω (by omega)
          (by omega)))
        ((hσ n).1 (s + 1) (by omega) (by omega)).2
    have h_abs_le :
        |(1 / (n : ℝ)) * welfare n (σ n) (fun s ↦ S n s ω) - L| ≤ |Y n ω| + R n ω + T_I := by
      rw [h_decomp]
      have h1 := abs_sub (Y n ω +
        ∑ s ∈ Finset.Ico s' n, σ n (s + 1) * ((1 / (n : ℝ)) * S n (s + 1) ω)) T_L
      have h2 := abs_add_le (Y n ω)
        (∑ s ∈ Finset.Ico s' n, σ n (s + 1) * ((1 / (n : ℝ)) * S n (s + 1) ω))
      rw [abs_of_nonneg hT_L_nn] at h1
      rw [abs_of_nonneg h_tail_nn] at h2
      linarith
    change ε / 3 < |Y n ω - 0| ∨ δ < |R n ω - T_I|
    by_contra h_not; push Not at h_not
    have h_Y_le : |Y n ω| ≤ ε / 3 := by simpa using h_not.1
    have h_R_le : R n ω - T_I ≤ δ := (le_abs_self _).trans h_not.2
    dsimp [δ] at h_R_le
    linarith
  exact (measureReal_mono h_sub).trans (measureReal_union_le _ _)

/-- Specialization of Theorem 6.2 to Naive Boston for any `θ ∈ [0, 1]`. -/
theorem tendstoInProb_welfare_nb {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (σ : ℕ → ℕ → ℝ) (lam : ℕ → ℝ) (hσ : ∀ n, IsPositionalScoringRule n (σ n))
    (hlam : ∀ s, 1 ≤ s → Filter.Tendsto (fun n ↦ σ n s) Filter.atTop (nhds (lam s))) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (σ n) (fun s ↦ nbObtainedCount n s θ π))
      (∑' s : ℕ, lam (s + 1) * ∫ φ in (0 : ℝ)..θ, naiveQ (s + 1) φ) :=
  tendstoInProb_welfare_asymptotics (fun n ↦ icMeasure n)
    (fun n s π ↦ nbObtainedCount n s θ π) naiveQ σ lam θ
    (fun _ _ _ _ _ ↦ Nat.cast_nonneg _)
    (fun _ hs ↦ tendstoInProb_nbObtainedCount hs h0 h1)
    (tendstoInProb_sum_nbObtainedCount h0 h1)
    (hasSum_integral_naiveQ h0 h1) hσ hlam

/-- Specialization of Theorem 6.2 to Adaptive Boston for any `θ ∈ [0, 1]`. -/
theorem tendstoInProb_welfare_ab {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (σ : ℕ → ℕ → ℝ) (lam : ℕ → ℝ) (hσ : ∀ n, IsPositionalScoringRule n (σ n))
    (hlam : ∀ s, 1 ≤ s → Filter.Tendsto (fun n ↦ σ n s) Filter.atTop (nhds (lam s))) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (σ n) (fun s ↦ abObtainedCount n s θ π))
      (∑' s : ℕ, lam (s + 1) * ∫ φ in (0 : ℝ)..θ, adaptiveQ (s + 1) φ) :=
  tendstoInProb_welfare_asymptotics (fun n ↦ icMeasure n)
    (fun n s π ↦ abObtainedCount n s θ π) adaptiveQ σ lam θ
    (fun _ _ _ _ _ ↦ Nat.cast_nonneg _)
    (fun s _ ↦ tendstoInProb_abObtainedCount s h0 h1)
    (tendstoInProb_sum_abObtainedCount h0 h1)
    (hasSum_integral_adaptiveQ h0 h1) hσ hlam

/-- Specialization of Theorem 6.2 to Serial Dictatorship for any `θ ∈ [0, 1]`. -/
theorem tendstoInProb_welfare_sd {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (σ : ℕ → ℕ → ℝ) (lam : ℕ → ℝ) (hσ : ∀ n, IsPositionalScoringRule n (σ n))
    (hlam : ∀ s, 1 ≤ s → Filter.Tendsto (fun n ↦ σ n s) Filter.atTop (nhds (lam s))) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (σ n) (fun s ↦ sdObtainedCount n s θ π))
      (∑' s : ℕ, lam (s + 1) * ∫ φ in (0 : ℝ)..θ, sdQ (s + 1) φ) :=
  tendstoInProb_welfare_asymptotics (fun n ↦ icMeasure n)
    (fun n s π ↦ sdObtainedCount n s θ π) sdQ σ lam θ
    (fun _ _ _ _ _ ↦ Nat.cast_nonneg _)
    (fun _ hs ↦ tendstoInProb_sdObtainedCount hs h0 h1)
    (tendstoInProb_sum_sdObtainedCount h0 h1)
    (hasSum_integral_sdQ h0 h1) hσ hlam

/-! ### Corollary 6.3 (`cor:welfare_asymptotics_k_approval`) and NB vs SD comparison -/

/-- General $k$-approval welfare limit reduction: when `(1 / n) * S n s →_p ∫₀^θ q_s`, the
normalized $k$-approval welfare `(1 / n) * W_n(θ)` converges in probability to
`∑_{s=1}^k ∫₀^θ q_s(φ) dφ`. -/
theorem tendstoInProb_kApproval_welfare {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (S : ∀ n, ℕ → Ω n → ℝ) (q : ℕ → ℝ → ℝ) (θ : ℝ) (k : ℕ)
    (hS_lim : ∀ s, 1 ≤ s →
      TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * S n s ω) (∫ φ in (0 : ℝ)..θ, q s φ)) :
    TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * welfare n (kApprovalScore k) (fun s ↦ S n s ω))
      (∑ s ∈ Finset.Icc 1 k, ∫ φ in (0 : ℝ)..θ, q s φ) := by
  have h_sum := TendstoInProb.sum_finset (P := P) (Finset.Icc 1 k)
    (fun s hs ↦ hS_lim s (Finset.mem_Icc.mp hs).1)
  refine h_sum.congr_eventually ?_
  filter_upwards [eventually_ge_atTop k] with n hn ω
  rw [welfare_kApprovalScore hn, Finset.mul_sum]

/-- Series reduction for $k$-approval weights in Theorem 6.2:
`∑' s, kApprovalScore k (s + 1) * f (s + 1) = ∑_{s=1}^k f s`. -/
theorem tsum_kApprovalScore_mul (k : ℕ) (f : ℕ → ℝ) :
    (∑' s : ℕ, kApprovalScore k (s + 1) * f (s + 1)) = ∑ s ∈ Finset.Icc 1 k, f s := by
  rw [tsum_eq_sum (s := Finset.range k) fun s hs ↦ by
    rw [Finset.mem_range, not_lt] at hs
    rw [kApprovalScore_of_gt (by omega), zero_mul],
    sum_Icc_one_eq_sum_range]
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [Finset.mem_range] at hs
    rw [kApprovalScore_of_le (by omega) hs, one_mul]

/-- Closed-form sum of Naive Boston limiting rank integrals at `θ = 1`:
`∑_{s=1}^k ∫₀^1 q_s(φ) dφ = 1 - ω_{k+1}`. -/
theorem sum_integral_naiveQ_one (k : ℕ) :
    (∑ s ∈ Finset.Icc 1 k, ∫ φ in (0 : ℝ)..1, naiveQ s φ) = 1 - omegaSeq (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih,
      integral_naiveQ (by omega : 1 ≤ m + 1),
      naiveZ_one_right (by omega : 1 ≤ m + 1), naiveZ_one_right (by omega : 1 ≤ m + 2)]
    ring

private lemma sum_Icc_swap {k : ℕ} (f : ℕ → ℕ → ℝ) :
    (∑ s ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 s, f r s) =
      ∑ r ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc r k, f r s := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨s, r⟩ hp ↦ ?_)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ ?_) (fun ⟨r, s⟩ hq ↦ ⟨⟨s, r⟩, ?_, rfl⟩) (fun ⟨_, _⟩ _ ↦ rfl)
  · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢; dsimp only at hp ⊢; omega
  · rw [Sigma.mk.inj_iff] at h; rcases h with ⟨rfl, h2⟩; rw [heq_eq_eq] at h2; subst h2; rfl
  · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq ⊢; dsimp only at hq ⊢; omega

/-- Closed-form sum of Adaptive Boston limiting rank integrals at `θ = 1`:
`∑_{s=1}^k ∫₀^1 q_s(φ) dφ = (1 - e^{-1}) ∑_{r=1}^k ∑_{s=r}^k e^{1-r} u_{r,s}`. -/
theorem sum_integral_adaptiveQ_one (k : ℕ) :
    (∑ s ∈ Finset.Icc 1 k, ∫ φ in (0 : ℝ)..1, adaptiveQ s φ) =
      (1 - Real.exp (-1)) * ∑ r ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc r k,
        Real.exp (1 - (r : ℝ)) * adaptiveU r s := by
  have h_term : ∀ r s : ℕ, 1 ≤ r →
      adaptiveU r s * (adaptiveY r 1 - adaptiveY (r + 1) 1) =
        (1 - Real.exp (-1)) * (Real.exp (1 - (r : ℝ)) * adaptiveU r s) := by
    intro r s hr
    rw [adaptiveY_one_right hr, adaptiveY_one_right (by omega : 1 ≤ r + 1)]
    have hexp : Real.exp (1 - ((r + 1 : ℕ) : ℝ)) = Real.exp (1 - (r : ℝ)) * Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [integral_adaptiveQ]
  rw [show (∑ s ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 s,
        adaptiveU r s * (adaptiveY r 1 - adaptiveY (r + 1) 1)) =
      ∑ s ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 s,
        (1 - Real.exp (-1)) * (Real.exp (1 - (r : ℝ)) * adaptiveU r s) from
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r hr ↦
      h_term r s (Finset.mem_Icc.mp hr).1,
    sum_Icc_swap]
  simp_rw [← Finset.mul_sum]

/-- Closed-form sum of Serial Dictatorship limiting rank integrals at `θ = 1`:
`∑_{s=1}^k ∫₀^1 q_s(φ) dφ = k / (k + 1)`. -/
theorem sum_integral_sdQ_one (k : ℕ) :
    (∑ s ∈ Finset.Icc 1 k, ∫ φ in (0 : ℝ)..1, sdQ s φ) = (k : ℝ) / ((k : ℝ) + 1) := by
  rw [sum_Icc_one_eq_sum_range, sum_range_integral_sdQ, one_pow]
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Corollary 6.3 (`cor:welfare_asymptotics_k_approval`) for Naive Boston: average $k$-approval
welfare converges in probability to `1 - ω_{k+1}`. -/
theorem tendstoInProb_kApproval_welfare_nb (k : ℕ) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (kApprovalScore k) (fun s ↦ nbObtainedCount n s 1 π))
      (1 - omegaSeq (k + 1)) := by
  rw [← sum_integral_naiveQ_one k]
  exact tendstoInProb_kApproval_welfare (fun n ↦ icMeasure n)
    (fun n s π ↦ nbObtainedCount n s 1 π) naiveQ 1 k
    (fun _ hs ↦ tendstoInProb_nbObtainedCount hs zero_le_one le_rfl)

/-- Corollary 6.3 (`cor:welfare_asymptotics_k_approval`) for Adaptive Boston: average $k$-approval
welfare converges in probability to `(1 - e^{-1}) ∑_{r=1}^k ∑_{s=r}^k e^{1-r} u_{r,s}`. -/
theorem tendstoInProb_kApproval_welfare_ab (k : ℕ) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (kApprovalScore k) (fun s ↦ abObtainedCount n s 1 π))
      ((1 - Real.exp (-1)) * ∑ r ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc r k,
        Real.exp (1 - (r : ℝ)) * adaptiveU r s) := by
  rw [← sum_integral_adaptiveQ_one k]
  exact tendstoInProb_kApproval_welfare (fun n ↦ icMeasure n)
    (fun n s π ↦ abObtainedCount n s 1 π) adaptiveQ 1 k
    (fun s _ ↦ tendstoInProb_abObtainedCount s zero_le_one le_rfl)

/-- Corollary 6.3 (`cor:welfare_asymptotics_k_approval`) for Serial Dictatorship: average
$k$-approval welfare converges in probability to `k / (k + 1)`. -/
theorem tendstoInProb_kApproval_welfare_sd (k : ℕ) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (kApprovalScore k) (fun s ↦ sdObtainedCount n s 1 π))
      ((k : ℝ) / ((k : ℝ) + 1)) := by
  rw [← sum_integral_sdQ_one k]
  exact tendstoInProb_kApproval_welfare (fun n ↦ icMeasure n)
    (fun n s π ↦ sdObtainedCount n s 1 π) sdQ 1 k
    (fun _ hs ↦ tendstoInProb_sdObtainedCount hs zero_le_one le_rfl)

/-- For every fixed `k ≥ 1`, Naive Boston has strictly higher asymptotic $k$-approval average
welfare than Serial Dictatorship (`k / (k + 1) < 1 - ω_{k+1}`). -/
theorem sd_kApproval_limit_lt_nb {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / ((k : ℝ) + 1) < 1 - omegaSeq (k + 1) := by
  have hlt : omegaSeq (k + 1) < 1 / ((k : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using omegaSeq_lt_inv (by omega : 2 ≤ k + 1)
  have h_eq : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  linarith

/-- As `k → ∞`, the Naive Boston $k$-approval welfare limit `1 - ω_{k+1}` tends to `1`. -/
theorem tendsto_kApproval_limit_nb :
    Filter.Tendsto (fun k : ℕ ↦ 1 - omegaSeq (k + 1)) Filter.atTop (nhds 1) := by
  simpa using tendsto_const_nhds.sub (tendsto_omegaSeq_atTop.comp (tendsto_add_atTop_nat 1))

/-- As `k → ∞`, the Adaptive Boston $k$-approval welfare limit tends to `1`. -/
theorem tendsto_kApproval_limit_ab :
    Filter.Tendsto (fun k : ℕ ↦
      (1 - Real.exp (-1)) * ∑ r ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc r k,
        Real.exp (1 - (r : ℝ)) * adaptiveU r s) Filter.atTop (nhds 1) := by
  simp_rw [← sum_integral_adaptiveQ_one, sum_Icc_one_eq_sum_range]
  exact (hasSum_integral_adaptiveQ zero_le_one le_rfl).tendsto_sum_nat

/-- As `k → ∞`, the Serial Dictatorship $k$-approval welfare limit `k / (k + 1)` tends to `1`. -/
theorem tendsto_kApproval_limit_sd :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 1) := by
  have h_lim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h_lim
  refine h_lim.congr fun k ↦ ?_
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]; ring

/-! ### Table 3 (`t:app_limits`) closed forms and erratum -/

/-- Exact value `u_{3, 3} = e^{-3}` for Adaptive Boston. -/
theorem adaptiveU_three_three : adaptiveU 3 3 = Real.exp (-3) := by
  rw [adaptiveU_recurrence (by omega : 2 ≤ 3) le_rfl, adaptiveU_two_left, ite_eq_left le_rfl,
    adaptiveU_of_lt (by omega : 2 < 3)]
  norm_num; rw [← Real.exp_add]; norm_num

/-- Table 3, Naive Boston $k = 1$: `1 - ω₂ = 1 - e^{-1}`. -/
theorem nb_kApproval_limit_one : 1 - omegaSeq 2 = 1 - Real.exp (-1) := by
  rw [omegaSeq_two]

/-- Table 3, Naive Boston $k = 2$: `1 - ω₃ = 1 - e^{-1} e^{-e^{-1}}`. -/
theorem nb_kApproval_limit_two :
    1 - omegaSeq 3 = 1 - Real.exp (-1) * Real.exp (-Real.exp (-1)) := by
  rw [omegaSeq_succ (by omega : 1 ≤ 2), omegaSeq_two]

/-- Table 3, Naive Boston $k = 3$ (repaired):
`1 - ω₄ = 1 - e^{-1} e^{-e^{-1}} e^{-e^{-1} e^{-e^{-1}}}`. -/
theorem nb_kApproval_limit_three :
    1 - omegaSeq 4 =
      1 - Real.exp (-1) * Real.exp (-Real.exp (-1)) *
        Real.exp (-(Real.exp (-1) * Real.exp (-Real.exp (-1)))) := by
  rw [omegaSeq_succ (by omega : 1 ≤ 3), omegaSeq_succ (by omega : 1 ≤ 2), omegaSeq_two]

/-- Source erratum for Table 3 (, `arxiv.tex:1341`): the printed Naive
Boston $k = 3$ cell omits a factor `e^{-1}` in its third exponent and is strictly larger than the
true limit `1 - ω₄`. -/
theorem errata_table3_nb_three_ne :
    1 - omegaSeq 4 <
      1 - Real.exp (-1) * Real.exp (-Real.exp (-1)) * Real.exp (-Real.exp (-Real.exp (-1))) := by
  rw [nb_kApproval_limit_three]
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he_pos : 0 < Real.exp (-Real.exp (-1)) := Real.exp_pos _
  have hprod_lt : Real.exp (-1) * Real.exp (-Real.exp (-1)) < Real.exp (-Real.exp (-1)) :=
    mul_lt_of_lt_one_left he_pos he1
  have hexp_lt : Real.exp (-Real.exp (-Real.exp (-1))) <
      Real.exp (-(Real.exp (-1) * Real.exp (-Real.exp (-1)))) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hprod_lt)
  have hmul_pos : 0 < Real.exp (-1) * Real.exp (-Real.exp (-1)) := mul_pos (Real.exp_pos _) he_pos
  linarith [mul_lt_mul_of_pos_left hexp_lt hmul_pos]

private lemma adaptiveU_two_two : adaptiveU 2 2 = Real.exp (-1) := by
  rw [adaptiveU_two_left, ite_eq_left le_rfl]; norm_num

private lemma adaptiveU_two_three :
    adaptiveU 2 3 = Real.exp (-1) * (1 - Real.exp (-1)) := by
  rw [adaptiveU_two_left, ite_eq_left (by omega : 2 ≤ 3)]; norm_num

/-- Table 3, Adaptive Boston $k = 1$: `(1 - e^{-1})`. -/
theorem ab_kApproval_limit_one :
    (1 - Real.exp (-1)) * ∑ r ∈ Finset.Icc (1 : ℕ) 1, ∑ s ∈ Finset.Icc r 1,
      Real.exp (1 - (r : ℝ)) * adaptiveU r s = 1 - Real.exp (-1) := by
  simp

/-- Table 3, Adaptive Boston $k = 2$: `(1 - e^{-1})(1 + e^{-2})`. -/
theorem ab_kApproval_limit_two :
    (1 - Real.exp (-1)) * ∑ r ∈ Finset.Icc (1 : ℕ) 2, ∑ s ∈ Finset.Icc r 2,
      Real.exp (1 - (r : ℝ)) * adaptiveU r s =
      (1 - Real.exp (-1)) * (1 + Real.exp (-2)) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_self, Finset.sum_singleton, adaptiveU_one_one, adaptiveU_one_of_gt (by omega),
    adaptiveU_two_two]
  norm_num
  rw [← Real.exp_add]; norm_num

/-- Table 3, Adaptive Boston $k = 3$: `(1 - e^{-1})(1 + 2 e^{-2} - e^{-3} + e^{-5})`. -/
theorem ab_kApproval_limit_three :
    (1 - Real.exp (-1)) * ∑ r ∈ Finset.Icc (1 : ℕ) 3, ∑ s ∈ Finset.Icc r 3,
      Real.exp (1 - (r : ℝ)) * adaptiveU r s =
      (1 - Real.exp (-1)) * (1 + 2 * Real.exp (-2) - Real.exp (-3) + Real.exp (-5)) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_Icc_succ_top (by omega : 2 ≤ 3), Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_self, Finset.sum_singleton]
  rw [adaptiveU_one_one, adaptiveU_one_of_gt (by omega), adaptiveU_one_of_gt (by omega),
    adaptiveU_two_two, adaptiveU_two_three, adaptiveU_three_three]
  norm_num
  have h11 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  have h12 : Real.exp (-1) * Real.exp (-2) = Real.exp (-3) := by
    rw [← Real.exp_add]; norm_num
  have h23 : Real.exp (-2) * Real.exp (-3) = Real.exp (-5) := by
    rw [← Real.exp_add]; norm_num
  left
  calc 1 + (Real.exp (-1) * Real.exp (-1) +
          Real.exp (-1) * (Real.exp (-1) * (1 - Real.exp (-1)))) +
        Real.exp (-2) * Real.exp (-3)
      = 1 + 2 * (Real.exp (-1) * Real.exp (-1)) -
          Real.exp (-1) * (Real.exp (-1) * Real.exp (-1)) +
          Real.exp (-2) * Real.exp (-3) := by ring
    _ = 1 + 2 * Real.exp (-2) - Real.exp (-3) + Real.exp (-5) := by
        rw [h11, h12, h23]

/-- Table 3, Serial Dictatorship $k = 1$: `1 / 2`. -/
theorem sd_kApproval_limit_one : ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) = (1 / 2 : ℝ) := by
  norm_num

/-- Table 3, Serial Dictatorship $k = 2$: `2 / 3`. -/
theorem sd_kApproval_limit_two : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = (2 / 3 : ℝ) := by
  norm_num

/-- Table 3, Serial Dictatorship $k = 3$: `3 / 4`. -/
theorem sd_kApproval_limit_three : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = (3 / 4 : ℝ) := by
  norm_num

/-! ### Corollaries 6.4 and 6.5 (`cor:welfare_asymptotics_Borda`,
`cor:welfare_asymptotics_compare_borda`) -/

/-- Corollary 6.4 (`cor:welfare_asymptotics_Borda`): under the hypotheses of Theorem 6.2 with
normalized Borda scores, `(1 / n) * W_n(θ) →_p θ`. -/
theorem tendstoInProb_borda_welfare {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : ∀ n, ℕ → Ω n → ℝ) (q : ℕ → ℝ → ℝ) (θ : ℝ)
    (hS_nonneg : ∀ n s ω, 1 ≤ s → s ≤ n → 0 ≤ S n s ω)
    (hS_lim : ∀ s, 1 ≤ s →
      TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * S n s ω) (∫ φ in (0 : ℝ)..θ, q s φ))
    (hS_sum : TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n, S n s ω) θ)
    (hq_sum : HasSum (fun s : ℕ ↦ ∫ φ in (0 : ℝ)..θ, q (s + 1) φ) θ) :
    TendstoInProb P (fun n ω ↦ (1 / (n : ℝ)) * welfare n (bordaScore n) (fun s ↦ S n s ω))
      θ := by
  have h_lim := tendstoInProb_welfare_asymptotics P S q bordaScore (fun _ ↦ 1) θ
    hS_nonneg hS_lim hS_sum hq_sum isPositionalScoringRule_bordaScore
    (fun _ hs ↦ tendsto_bordaScore hs)
  simpa only [one_mul, hq_sum.tsum_eq] using h_lim

/-- Corollary 6.5 (`cor:welfare_asymptotics_compare_borda`) for Naive Boston on `θ ∈ [0, 1]`. -/
theorem tendstoInProb_borda_welfare_nb {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (bordaScore n) (fun s ↦ nbObtainedCount n s θ π))
      θ :=
  tendstoInProb_borda_welfare (fun n ↦ icMeasure n) (fun n s π ↦ nbObtainedCount n s θ π) naiveQ
    θ (fun _ _ _ _ _ ↦ Nat.cast_nonneg _) (fun _ hs ↦ tendstoInProb_nbObtainedCount hs h0 h1)
    (tendstoInProb_sum_nbObtainedCount h0 h1) (hasSum_integral_naiveQ h0 h1)

/-- Corollary 6.5 (`cor:welfare_asymptotics_compare_borda`) for Adaptive Boston on
`θ ∈ [0, 1]`. -/
theorem tendstoInProb_borda_welfare_ab {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (bordaScore n) (fun s ↦ abObtainedCount n s θ π))
      θ :=
  tendstoInProb_borda_welfare (fun n ↦ icMeasure n) (fun n s π ↦ abObtainedCount n s θ π)
    adaptiveQ θ (fun _ _ _ _ _ ↦ Nat.cast_nonneg _)
    (fun s _ ↦ tendstoInProb_abObtainedCount s h0 h1) (tendstoInProb_sum_abObtainedCount h0 h1)
    (hasSum_integral_adaptiveQ h0 h1)

/-- Corollary 6.5 (`cor:welfare_asymptotics_compare_borda`) for Serial Dictatorship on
`θ ∈ [0, 1]`. -/
theorem tendstoInProb_borda_welfare_sd {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (bordaScore n) (fun s ↦ sdObtainedCount n s θ π))
      θ :=
  tendstoInProb_borda_welfare (fun n ↦ icMeasure n) (fun n s π ↦ sdObtainedCount n s θ π) sdQ θ
    (fun _ _ _ _ _ ↦ Nat.cast_nonneg _) (fun _ hs ↦ tendstoInProb_sdObtainedCount hs h0 h1)
    (tendstoInProb_sum_sdObtainedCount h0 h1) (hasSum_integral_sdQ h0 h1)

/-- Corollary 6.5 over all agents (`θ = 1`) for Naive Boston: average normalized Borda welfare
converges in probability to `1`. -/
theorem tendstoInProb_borda_welfare_nb_one :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (bordaScore n) (fun s ↦ nbObtainedCount n s 1 π))
      1 :=
  tendstoInProb_borda_welfare_nb zero_le_one le_rfl

/-- Corollary 6.5 over all agents (`θ = 1`) for Adaptive Boston: average normalized Borda welfare
converges in probability to `1`. -/
theorem tendstoInProb_borda_welfare_ab_one :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (bordaScore n) (fun s ↦ abObtainedCount n s 1 π))
      1 :=
  tendstoInProb_borda_welfare_ab zero_le_one le_rfl

/-- Corollary 6.5 over all agents (`θ = 1`) for Serial Dictatorship: average normalized Borda
welfare converges in probability to `1`. -/
theorem tendstoInProb_borda_welfare_sd_one :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * welfare n (bordaScore n) (fun s ↦ sdObtainedCount n s 1 π))
      1 :=
  tendstoInProb_borda_welfare_sd zero_le_one le_rfl

end Papers.arxiv_2205_15418
