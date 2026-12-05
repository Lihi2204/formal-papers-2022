module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Chia Chan, Pouya Pezeshkpour, Chunhua
   Geng, Syed A. Jafar, "The Extremal GDoF Gain of Optimal versus Binary Power Control in $K$
   User Interference Networks Is $\Theta(\sqrt{K})$", arXiv:2205.02216 (v1),
   https://arxiv.org/abs/2205.02216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02216.GdofBasic
import PaperLib.InformationTheory.ChannelCapacity.BinaryPowerControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2205_02216.SmallNetworks

/-!
# Extremal Finite-SNR Sum-Rate Gain for Small Interference Networks

This module establishes the asymptotic high-SNR limit of binary power-control sum rate, proves
that the extremal finite-SNR sum-rate gain $\eta_K$ is bounded below by the extremal sum-GDoF gain
$\mu_K$ for every $K$, lifts two-user optimality of binary power control to pairwise user-rate
subadditivity in $K$-user interference networks for $P \ge 1$, and determines the exact extremal
finite-SNR sum-rate gains $\eta_1 = 1$, $\eta_2 = 1$, $\eta_3 = 3 / 2$, and $\eta_4 = 2$, under
standard Lean axioms. It also formalizes a sub-unit-SNR ($0 < P < 1$) counterexample showing why
the transmit power normalization $P^{r_i} \le 1$ requires restricting the finite-SNR supremum to
$P \ge 1$.

## Main declarations

* `Papers.arxiv_2205_02216.tendsto_bpcSumRate_div_logb_atTop`:
  high-SNR limit $R_{\Sigma, b}(\boldsymbol{\alpha}, P) / \log_2 P \to
  D_{\Sigma, b}(\boldsymbol{\alpha})$ as $P \to \infty$.
* `Papers.arxiv_2205_02216.extremalGdofGain_le_extremalSumRateGain`:
  general asymptotic-to-finite-SNR lower bound $\mu_K \le \eta_K$ for all $K$.
* `Papers.arxiv_2205_02216.userRate_pair_le_max_subset_sumRate`,
  `Papers.arxiv_2205_02216.userRate_pair_le_bpcSumRate`:
  pairwise two-user TIN sum-rate bound for any distinct users $i \ne j$ and $P \ge 1$.
* `Papers.arxiv_2205_02216.opcSumRate_eq_bpcSumRate_two`,
  `Papers.arxiv_2205_02216.two_mul_opcSumRate_le_three_mul_bpcSumRate_three`,
  `Papers.arxiv_2205_02216.opcSumRate_le_two_mul_bpcSumRate_four`:
  finite-SNR converse bounds comparing optimal and binary power-control sum rates for
  $K = 2, 3, 4$ and $P \ge 1$.
* `Papers.arxiv_2205_02216.extremalSumRateGain_zero`,
  `Papers.arxiv_2205_02216.extremalSumRateGain_one`,
  `Papers.arxiv_2205_02216.extremalSumRateGain_two`,
  `Papers.arxiv_2205_02216.extremalSumRateGain_three`,
  `Papers.arxiv_2205_02216.extremalSumRateGain_four`,
  `Papers.arxiv_2205_02216.extremalSumRateGain_small_networks`:
  exact values $\eta_0 = 0$, $\eta_1 = 1$, $\eta_2 = 1$, $\eta_3 = 3 / 2$, and $\eta_4 = 2$.
* `Papers.arxiv_2205_02216.not_bddAbove_image_sumRate_of_lt_one`,
  `Papers.arxiv_2205_02216.cor_sum_rate_gain_sub_unit_snr_counterexample`,
  `Papers.arxiv_2205_02216.exists_sub_unit_snr_sumRate_ratio_gt`:
  divergence of unconstrained sum rate over $\Omega^K$ when $0 < P < 1$ and explicit
  counterexample at $P = 1 / 2$ on the zero topology.

## Source correspondence

* `arXiv:2205.02216v1`, Section `sec:results`: `cor:2-4usr`, `eq:etaK`.
* `arXiv:2205.02216v1`, Section `sec:proof2-6usr`, Subsection `sec:proofCor`: `eq:sumRate3`,
  `eq:sumRate3-1`, `eq:sumRate4`.

## Formalization Notes

* In `arXiv:2205.02216v1`, `eq:etaK` and Subsection `sec:proofCor` write $P \ge 0$ in the supremum
  defining $\eta_K$. Under the parameterization $r_i \in [-\infty, 0]$ of Section `sec:model`, the
  unit transmit power constraint $\mathbb{E}[|X_i|^2] = P^{r_i} \le 1$ holds only for $P \ge 1$:
  for any $0 < P < 1$ (such as $P = 1 / 2$) and $K \ge 1$, negative exponents $r_1 \to -\infty$ in
  $\Omega^K$ drive $P^{r_1} \to +\infty$ and make the set
  $\{R_\Sigma(\boldsymbol{\alpha}, P, \boldsymbol{r}) : \boldsymbol{r} \in \Omega^K\}$ unbounded
  above while $R_{\Sigma, b}(\mathbf{0}, 1 / 2) \in [1, K]$, violating the claimed finite bounds
  for $K = 2, 3, 4$ (`cor_sum_rate_gain_sub_unit_snr_counterexample`). Restricting to $P \ge 1$
  (`extremalSumRateGain`) restores $P^{r_i} \in [0, 1]$ and yields the exact equality
  $\eta_K = \mu_K$ for $K = 2, 3, 4$.
-/

public section

namespace Papers.arxiv_2205_02216

/-! ### 1. High-SNR Limit of BPC Sum Rate and General Lower Bound $\mu_K \le \eta_K$ -/

private lemma finset_sup'_div_of_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    {c : ℝ} (hc : 0 < c) :
    s.sup' hs f / c = s.sup' hs (fun i ↦ f i / c) := by
  apply le_antisymm
  · rw [div_le_iff₀ hc, Finset.sup'_le_iff]
    intro i hi
    calc
      f i = (f i / c) * c := (div_mul_cancel₀ (f i) hc.ne').symm
      _ ≤ s.sup' hs (fun j ↦ f j / c) * c :=
        mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ f j / c) hi) hc.le
  · rw [Finset.sup'_le_iff]
    intro i hi
    exact div_le_div_of_nonneg_right (Finset.le_sup' f hi) hc.le

private lemma tendsto_finset_sup'_real {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun P : ℝ ↦ s.sup' hs (fun i ↦ f i P)) Filter.atTop (nhds (s.sup' hs g)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd rfl hs.ne_empty
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have hsing : (insert a (∅ : Finset ι)) = {a} := rfl
      simp only [hsing, Finset.sup'_singleton]
      exact hf a (Finset.mem_singleton_self a)
    · simp only [Finset.sup'_insert ht]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- High-SNR binary power-control sum-GDoF limit: as $P \to \infty$, `bpcSumRate α P / log₂ P`
converges to `bpcSumGdof α`. -/
theorem tendsto_bpcSumRate_div_logb_atTop {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) :
    Filter.Tendsto (fun P : ℝ ↦ bpcSumRate α P / Real.logb 2 P) Filter.atTop
      (nhds (bpcSumGdof α)) := by
  rw [bpcSumGdof_eq_sup'_univ]
  have hsup : Filter.Tendsto
      (fun P : ℝ ↦ (Finset.univ : Finset (Finset (Fin K))).sup' Finset.univ_nonempty
        (fun S ↦ sumRate α P (binaryPowerAlloc S) / Real.logb 2 P))
      Filter.atTop
      (nhds ((Finset.univ : Finset (Finset (Fin K))).sup' Finset.univ_nonempty
        (fun S ↦ sumGdof α (binaryPowerAlloc S)))) :=
    tendsto_finset_sup'_real Finset.univ_nonempty _ _
      (fun S _ ↦ tendsto_sumRate_div_logb_atTop α (binaryPowerAlloc S))
  refine hsup.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with P hP
  rw [bpcSumRate_eq_sup'_univ, finset_sup'_div_of_pos Finset.univ_nonempty _
    (Real.logb_pos (by norm_num) hP)]

/-- For every network size `K`, the asymptotic extremal sum-GDoF gain $\mu_K$ is bounded above by
the finite-SNR extremal sum-rate gain $\eta_K$. -/
theorem extremalGdofGain_le_extremalSumRateGain (K : ℕ) :
    extremalGdofGain K ≤ extremalSumRateGain K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hgdof : extremalGdofGain 0 ≤ 0 := by simpa using extremalGdofGain_le_natCast 0
    have h0_le : 0 ≤ opcSumRate (1 : Matrix (Fin 0) (Fin 0) ℝ) 1 /
        bpcSumRate (1 : Matrix (Fin 0) (Fin 0) ℝ) 1 :=
      div_nonneg (opcSumRate_nonneg _ zero_le_one) (bpcSumRate_nonneg _ zero_le_one)
    have hrate : 0 ≤ extremalSumRateGain 0 :=
      h0_le.trans (sumRateGain_le_extremalSumRateGain
        (mem_topologySet_iff.mpr (isTopology_one 0)) le_rfl)
    exact hgdof.trans hrate
  · rw [extremalGdofGain_eq_sSup_pos hK]
    have h1_mem : (1 : Matrix (Fin K) (Fin K) ℝ) ∈
        {α ∈ TopologySet K | 0 < bpcSumGdof α} :=
      ⟨mem_topologySet_iff.mpr (isTopology_one K), by rw [bpcSumGdof_one]; exact_mod_cast hK⟩
    have hne : ((fun α ↦ opcSumGdof α / bpcSumGdof α) ''
        {α ∈ TopologySet K | 0 < bpcSumGdof α}).Nonempty := ⟨_, 1, h1_mem, rfl⟩
    apply csSup_le hne
    rintro _ ⟨α, ⟨hα, hbpc_pos⟩, rfl⟩
    obtain ⟨r, hr, hr_eq⟩ := exists_mem_powerAllocSet_sumGdof_eq_opcSumGdof α
    have hnum : Filter.Tendsto (fun P : ℝ ↦ sumRate α P r / Real.logb 2 P) Filter.atTop
        (nhds (opcSumGdof α)) := hr_eq ▸ tendsto_sumRate_div_logb_atTop α r
    have hden := tendsto_bpcSumRate_div_logb_atTop α
    have hquot : Filter.Tendsto
        (fun P : ℝ ↦ (sumRate α P r / Real.logb 2 P) / (bpcSumRate α P / Real.logb 2 P))
        Filter.atTop (nhds (opcSumGdof α / bpcSumGdof α)) :=
      hnum.div hden hbpc_pos.ne'
    refine le_of_tendsto hquot ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with P hP
    have hlog_pos : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP
    have hbpc_P_nonneg : 0 ≤ bpcSumRate α P := bpcSumRate_nonneg α (by linarith)
    rw [div_div_div_cancel_right₀ hlog_pos.ne']
    exact (div_le_div_of_nonneg_right (sumRate_le_opcSumRate α hP.le hr) hbpc_P_nonneg).trans
      (sumRateGain_le_extremalSumRateGain hα hP.le)

/-- For `0 < K`, the extremal finite-SNR sum-rate gain is at least `1`. -/
theorem one_le_extremalSumRateGain {K : ℕ} (hK : 0 < K) : 1 ≤ extremalSumRateGain K :=
  (one_le_extremalGdofGain hK).trans (extremalGdofGain_le_extremalSumRateGain K)

/-- On an empty $0$-user network, the extremal finite-SNR sum-rate gain is `0`. -/
@[simp]
theorem extremalSumRateGain_zero : extremalSumRateGain 0 = 0 := by
  apply le_antisymm (by simpa using extremalSumRateGain_le_natCast 0)
  exact (div_nonneg (opcSumRate_nonneg _ zero_le_one) (bpcSumRate_nonneg _ zero_le_one)).trans
    (sumRateGain_le_extremalSumRateGain (mem_topologySet_iff.mpr (isTopology_one 0)) le_rfl)

/-- For a single-user network ($K = 1$), the extremal finite-SNR sum-rate gain equals `1`. -/
@[simp]
theorem extremalSumRateGain_one : extremalSumRateGain 1 = 1 :=
  le_antisymm (by simpa using extremalSumRateGain_le_natCast 1)
    (one_le_extremalSumRateGain zero_lt_one)

/-! ### 2. Pairwise Two-User Finite-SNR Sum-Rate Subadditivity -/

private noncomputable def txPower (P : ℝ) (rk : WithBot ℝ) : ℝ :=
  match rk with
  | ⊥ => 0
  | (x : ℝ) => P ^ x

private lemma linkPower_eq_rpow_mul_txPower {P : ℝ} (hP : 0 < P) (a : ℝ) (rk : WithBot ℝ) :
    linkPower P a rk = P ^ a * txPower P rk := by
  cases rk with
  | bot => simp [txPower]
  | coe x => simp [txPower, Real.rpow_add hP]

private lemma txPower_mem_Icc_of_le_zero {P : ℝ} (hP : 1 ≤ P) {rk : WithBot ℝ} (hrk : rk ≤ 0) :
    txPower P rk ∈ Set.Icc (0 : ℝ) 1 := by
  cases rk with
  | bot => simp [txPower]
  | coe x =>
    have hx : x ≤ 0 := WithBot.coe_le_coe.mp hrk
    refine ⟨Real.rpow_nonneg (by linarith) x, ?_⟩
    simpa [txPower] using Real.rpow_le_rpow_of_exponent_le hP hx

private lemma userRate_le_two_user_term {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ}
    (hP : 1 ≤ P) (r : Fin K → WithBot ℝ) {i j : Fin K} (hij : i ≠ j) :
    userRate α P r i ≤
      Real.logb 2 (1 + P ^ α i i * txPower P (r i) / (1 + P ^ α i j * txPower P (r j))) := by
  have hP_pos : 0 < P := by linarith
  have hP0 : 0 ≤ P := hP_pos.le
  rw [userRate_def]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hden_le : 1 + linkPower P (α i j) (r j) ≤
      1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k) := by
    linarith [Finset.single_le_sum (fun k _ ↦ linkPower_nonneg hP0 (α i k) (r k)) hj_mem]
  have hden_pos : 0 < 1 + linkPower P (α i j) (r j) := by
    linarith [linkPower_nonneg hP0 (α i j) (r j)]
  have hnum_nonneg : 0 ≤ linkPower P (α i i) (r i) := linkPower_nonneg hP0 (α i i) (r i)
  have hquot_le :
      linkPower P (α i i) (r i) /
        (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) ≤
      linkPower P (α i i) (r i) / (1 + linkPower P (α i j) (r j)) :=
    div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  have harg_pos : 0 < 1 + linkPower P (α i i) (r i) /
      (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) := by
    have hq : 0 ≤ linkPower P (α i i) (r i) /
        (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (r k)) :=
      div_nonneg hnum_nonneg (hden_pos.trans_le hden_le).le
    linarith
  rw [← linkPower_eq_rpow_mul_txPower hP_pos (α i i) (r i),
    ← linkPower_eq_rpow_mul_txPower hP_pos (α i j) (r j)]
  exact Real.logb_le_logb_of_le (by norm_num) harg_pos (by linarith)

private lemma userRate_binaryPowerAlloc_of_subset_pair {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (P : ℝ) {i j : Fin K} (hij : i ≠ j) {S : Finset (Fin K)} (hS : S ⊆ {i, j}) :
    userRate α P (binaryPowerAlloc S) i =
      Real.logb 2
        (1 + P ^ α i i * (if i ∈ S then 1 else 0) /
          (1 + P ^ α i j * (if j ∈ S then 1 else 0))) := by
  rw [userRate_def]
  have hsum : ∑ k ∈ Finset.univ.erase i, linkPower P (α i k) (binaryPowerAlloc S k) =
      P ^ α i j * (if j ∈ S then 1 else 0) := by
    rw [Finset.sum_eq_single j]
    · rw [linkPower_binaryPowerAlloc]; split_ifs <;> ring
    · intro k hk hkj
      have hk_not_pair : k ∉ ({i, j} : Finset (Fin K)) := by
        simp [(Finset.mem_erase.mp hk).1, hkj]
      have hk_not_S : k ∉ S := fun hkS ↦ hk_not_pair (hS hkS)
      simp [hk_not_S]
    · intro hj; exact absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hj
  have hnum : linkPower P (α i i) (binaryPowerAlloc S i) =
      P ^ α i i * (if i ∈ S then 1 else 0) := by
    rw [linkPower_binaryPowerAlloc]; split_ifs <;> ring
  rw [hsum, hnum]

private lemma sumRate_binaryPowerAlloc_of_subset_pair {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (P : ℝ) {i j : Fin K} (hij : i ≠ j) {S : Finset (Fin K)} (hS : S ⊆ {i, j}) :
    sumRate α P (binaryPowerAlloc S) =
      InformationTheory.twoUserTinSumRate 2 (P ^ α i i) (P ^ α i j) (P ^ α j i) (P ^ α j j)
        (if i ∈ S then 1 else 0) (if j ∈ S then 1 else 0) := by
  rw [sumRate_def, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin K)))]
  · rw [Finset.sum_pair hij, InformationTheory.twoUserTinSumRate_def,
      userRate_binaryPowerAlloc_of_subset_pair α P hij hS]
    have hS' : S ⊆ {j, i} := by rwa [Finset.pair_comm]
    rw [userRate_binaryPowerAlloc_of_subset_pair α P hij.symm hS']
  · intro k _ hk_pair
    exact userRate_bot α P (binaryPowerAlloc_of_notMem (fun hkS ↦ hk_pair (hS hkS)))

/-- For `1 ≤ P`, any valid power allocation `r ∈ PowerAllocSet K`, and any pair of distinct users
`i ≠ j`, the sum of user rates `userRate α P r i + userRate α P r j` is bounded above by the
maximum network sum rate over the four binary power allocations supported in `{i, j}`. -/
theorem userRate_pair_le_max_subset_sumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ}
    (hP : 1 ≤ P) {r : Fin K → WithBot ℝ} (hr : r ∈ PowerAllocSet K) {i j : Fin K}
    (hij : i ≠ j) :
    userRate α P r i + userRate α P r j ≤
      max (sumRate α P (binaryPowerAlloc ∅))
        (max (sumRate α P (binaryPowerAlloc {i}))
          (max (sumRate α P (binaryPowerAlloc {j}))
            (sumRate α P (binaryPowerAlloc {i, j})))) := by
  have hP0 : 0 ≤ P := by linarith
  have hr' : IsPowerAlloc r := mem_powerAllocSet_iff.mp hr
  have hpi := txPower_mem_Icc_of_le_zero hP (isPowerAlloc_iff.mp hr' i)
  have hpj := txPower_mem_Icc_of_le_zero hP (isPowerAlloc_iff.mp hr' j)
  have hpair_le :
      userRate α P r i + userRate α P r j ≤
        InformationTheory.twoUserTinSumRate 2 (P ^ α i i) (P ^ α i j) (P ^ α j i) (P ^ α j j)
          (txPower P (r i)) (txPower P (r j)) := by
    rw [InformationTheory.twoUserTinSumRate_def]
    exact add_le_add (userRate_le_two_user_term α hP r hij)
      (userRate_le_two_user_term α hP r hij.symm)
  have hcorners := InformationTheory.twoUserTinSumRate_le_four_corners
    (b := 2) (by norm_num) (Real.rpow_nonneg hP0 (α i i)) (Real.rpow_nonneg hP0 (α i j))
    (Real.rpow_nonneg hP0 (α j i)) (Real.rpow_nonneg hP0 (α j j)) hpi hpj
  have h00 : sumRate α P (binaryPowerAlloc ∅) =
      InformationTheory.twoUserTinSumRate 2 (P ^ α i i) (P ^ α i j) (P ^ α j i) (P ^ α j j)
        0 0 := by
    simpa using sumRate_binaryPowerAlloc_of_subset_pair α P hij (Finset.empty_subset {i, j})
  have h10 : sumRate α P (binaryPowerAlloc {i}) =
      InformationTheory.twoUserTinSumRate 2 (P ^ α i i) (P ^ α i j) (P ^ α j i) (P ^ α j j)
        1 0 := by
    have hsub : ({i} : Finset (Fin K)) ⊆ {i, j} := by intro k hk; simp_all
    simpa [hij.symm] using sumRate_binaryPowerAlloc_of_subset_pair α P hij hsub
  have h01 : sumRate α P (binaryPowerAlloc {j}) =
      InformationTheory.twoUserTinSumRate 2 (P ^ α i i) (P ^ α i j) (P ^ α j i) (P ^ α j j)
        0 1 := by
    have hsub : ({j} : Finset (Fin K)) ⊆ {i, j} := by intro k hk; simp_all
    simpa [hij] using sumRate_binaryPowerAlloc_of_subset_pair α P hij hsub
  have h11 : sumRate α P (binaryPowerAlloc {i, j}) =
      InformationTheory.twoUserTinSumRate 2 (P ^ α i i) (P ^ α i j) (P ^ α j i) (P ^ α j j)
        1 1 := by
    simpa using sumRate_binaryPowerAlloc_of_subset_pair α P hij Finset.Subset.rfl
  rw [h00, h10, h01, h11]
  exact hpair_le.trans hcorners

/-- Pairwise two-user TIN sum-rate bound: for `1 ≤ P`, any valid power allocation
`r ∈ PowerAllocSet K`, and any pair of distinct users `i ≠ j`, the sum of user rates of `i` and
`j` never exceeds `bpcSumRate α P`. -/
theorem userRate_pair_le_bpcSumRate {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ}
    (hP : 1 ≤ P) {r : Fin K → WithBot ℝ} (hr : r ∈ PowerAllocSet K) {i j : Fin K}
    (hij : i ≠ j) :
    userRate α P r i + userRate α P r j ≤ bpcSumRate α P :=
  (userRate_pair_le_max_subset_sumRate α hP hr hij).trans <|
    max_le (sumRate_binaryPowerAlloc_le_bpcSumRate α P ∅) <|
      max_le (sumRate_binaryPowerAlloc_le_bpcSumRate α P {i}) <|
        max_le (sumRate_binaryPowerAlloc_le_bpcSumRate α P {j})
          (sumRate_binaryPowerAlloc_le_bpcSumRate α P {i, j})

/-! ### 3. Exact Extremal Finite-SNR Sum-Rate Gains for $K = 2, 3, 4$ -/

private lemma div_le_of_mul_le_nonneg {a b p q : ℝ} (hb : 0 ≤ b) (hq : 0 < q) (hp : 0 ≤ p)
    (hmul : q * a ≤ p * b) : a / b ≤ p / q := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [div_zero]; exact div_nonneg hp hq.le
  · rw [div_le_div_iff₀ hb_pos hq]; linarith

private lemma opcSumRate_le_of_sumRate_le {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (P c : ℝ)
    (h : ∀ r ∈ PowerAllocSet K, sumRate α P r ≤ c) : opcSumRate α P ≤ c := by
  rw [opcSumRate_def]
  apply csSup_le ((powerAllocSet_nonempty K).image (sumRate α P))
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

/-- On every $2$-user network and `1 ≤ P`, every valid power allocation achieves sum rate at most
`bpcSumRate α P`. -/
theorem sumRate_le_bpcSumRate_two (α : Matrix (Fin 2) (Fin 2) ℝ) {P : ℝ} (hP : 1 ≤ P)
    {r : Fin 2 → WithBot ℝ} (hr : r ∈ PowerAllocSet 2) :
    sumRate α P r ≤ bpcSumRate α P := by
  rw [sumRate_def, Fin.sum_univ_two]
  exact userRate_pair_le_bpcSumRate α hP hr (by decide : (0 : Fin 2) ≠ 1)

/-- On every $2$-user network and `1 ≤ P`, binary power control achieves the full optimal
power-control TIN sum rate. -/
theorem opcSumRate_eq_bpcSumRate_two (α : Matrix (Fin 2) (Fin 2) ℝ) {P : ℝ} (hP : 1 ≤ P) :
    opcSumRate α P = bpcSumRate α P :=
  le_antisymm (opcSumRate_le_of_sumRate_le α P _ (fun _ hr ↦ sumRate_le_bpcSumRate_two α hP hr))
    (bpcSumRate_le_opcSumRate α hP)

/-- Converse upper bound $\eta_2 \le 1$ on the $2$-user extremal finite-SNR sum-rate gain. -/
theorem extremalSumRateGain_two_le : extremalSumRateGain 2 ≤ 1 := by
  rw [extremalSumRateGain_le_iff]
  intro α _ P hP
  have hle : 1 * opcSumRate α P ≤ 1 * bpcSumRate α P := by
    simp [opcSumRate_eq_bpcSumRate_two α hP]
  simpa using div_le_of_mul_le_nonneg (bpcSumRate_nonneg α (by linarith)) zero_lt_one zero_le_one
    hle

/-- For $2$-user interference networks, the extremal finite-SNR sum-rate gain equals `1`
($\eta_2 = 1$). -/
@[simp]
theorem extremalSumRateGain_two : extremalSumRateGain 2 = 1 :=
  le_antisymm extremalSumRateGain_two_le
    (by simpa [extremalGdofGain_two] using extremalGdofGain_le_extremalSumRateGain 2)

/-- On every $3$-user network and `1 ≤ P`, every valid power allocation `r` satisfies
`2 * sumRate α P r ≤ 3 * bpcSumRate α P`. -/
theorem two_mul_sumRate_le_three_mul_bpcSumRate_three (α : Matrix (Fin 3) (Fin 3) ℝ) {P : ℝ}
    (hP : 1 ≤ P) {r : Fin 3 → WithBot ℝ} (hr : r ∈ PowerAllocSet 3) :
    2 * sumRate α P r ≤ 3 * bpcSumRate α P := by
  have h01 := userRate_pair_le_bpcSumRate α hP hr (by decide : (0 : Fin 3) ≠ 1)
  have h12 := userRate_pair_le_bpcSumRate α hP hr (by decide : (1 : Fin 3) ≠ 2)
  have h02 := userRate_pair_le_bpcSumRate α hP hr (by decide : (0 : Fin 3) ≠ 2)
  rw [sumRate_def, Fin.sum_univ_three]
  linarith

/-- On every $3$-user network and `1 ≤ P`, optimal and binary power-control sum rates satisfy
`2 * opcSumRate α P ≤ 3 * bpcSumRate α P`. -/
theorem two_mul_opcSumRate_le_three_mul_bpcSumRate_three (α : Matrix (Fin 3) (Fin 3) ℝ) {P : ℝ}
    (hP : 1 ≤ P) : 2 * opcSumRate α P ≤ 3 * bpcSumRate α P := by
  have hle : opcSumRate α P ≤ (3 / 2 : ℝ) * bpcSumRate α P :=
    opcSumRate_le_of_sumRate_le α P _ (fun r hr ↦ by
      linarith [two_mul_sumRate_le_three_mul_bpcSumRate_three α hP hr])
  linarith

/-- Converse upper bound $\eta_3 \le 3 / 2$ on the $3$-user extremal finite-SNR sum-rate gain. -/
theorem extremalSumRateGain_three_le : extremalSumRateGain 3 ≤ 3 / 2 := by
  rw [extremalSumRateGain_le_iff]
  intro α _ P hP
  exact div_le_of_mul_le_nonneg (bpcSumRate_nonneg α (by linarith)) (by norm_num) (by norm_num)
    (two_mul_opcSumRate_le_three_mul_bpcSumRate_three α hP)

/-- For $3$-user interference networks, the extremal finite-SNR sum-rate gain equals `3 / 2`
($\eta_3 = 3 / 2$). -/
@[simp]
theorem extremalSumRateGain_three : extremalSumRateGain 3 = 3 / 2 :=
  le_antisymm extremalSumRateGain_three_le
    (by simpa [extremalGdofGain_three] using extremalGdofGain_le_extremalSumRateGain 3)

/-- On every $4$-user network and `1 ≤ P`, every valid power allocation `r` satisfies
`sumRate α P r ≤ 2 * bpcSumRate α P`. -/
theorem sumRate_le_two_mul_bpcSumRate_four (α : Matrix (Fin 4) (Fin 4) ℝ) {P : ℝ}
    (hP : 1 ≤ P) {r : Fin 4 → WithBot ℝ} (hr : r ∈ PowerAllocSet 4) :
    sumRate α P r ≤ 2 * bpcSumRate α P := by
  have h01 := userRate_pair_le_bpcSumRate α hP hr (by decide : (0 : Fin 4) ≠ 1)
  have h23 := userRate_pair_le_bpcSumRate α hP hr (by decide : (2 : Fin 4) ≠ 3)
  rw [sumRate_def, Fin.sum_univ_four]
  linarith

/-- On every $4$-user network and `1 ≤ P`, optimal and binary power-control sum rates satisfy
`opcSumRate α P ≤ 2 * bpcSumRate α P`. -/
theorem opcSumRate_le_two_mul_bpcSumRate_four (α : Matrix (Fin 4) (Fin 4) ℝ) {P : ℝ}
    (hP : 1 ≤ P) : opcSumRate α P ≤ 2 * bpcSumRate α P :=
  opcSumRate_le_of_sumRate_le α P _ (fun _ hr ↦ sumRate_le_two_mul_bpcSumRate_four α hP hr)

/-- Converse upper bound $\eta_4 \le 2$ on the $4$-user extremal finite-SNR sum-rate gain. -/
theorem extremalSumRateGain_four_le : extremalSumRateGain 4 ≤ 2 := by
  rw [extremalSumRateGain_le_iff]
  intro α _ P hP
  have hle : 1 * opcSumRate α P ≤ 2 * bpcSumRate α P := by
    linarith [opcSumRate_le_two_mul_bpcSumRate_four α hP]
  simpa using div_le_of_mul_le_nonneg (bpcSumRate_nonneg α (by linarith)) zero_lt_one
    (by norm_num) hle

/-- For $4$-user interference networks, the extremal finite-SNR sum-rate gain equals `2`
($\eta_4 = 2$). -/
@[simp]
theorem extremalSumRateGain_four : extremalSumRateGain 4 = 2 :=
  le_antisymm extremalSumRateGain_four_le
    (by simpa [extremalGdofGain_four] using extremalGdofGain_le_extremalSumRateGain 4)

/-- Exact extremal finite-SNR sum-rate gains $\eta_K = \mu_K$ for $K = 2, 3, 4$ users:
$(1, 3 / 2, 2)$. -/
theorem extremalSumRateGain_small_networks :
    extremalSumRateGain 2 = 1 ∧ extremalSumRateGain 3 = 3 / 2 ∧
      extremalSumRateGain 4 = 2 :=
  ⟨extremalSumRateGain_two, extremalSumRateGain_three, extremalSumRateGain_four⟩

/-- For every network size `K ≤ 4`, the extremal finite-SNR sum-rate gain equals the extremal
sum-GDoF gain ($\eta_K = \mu_K$). -/
theorem extremalSumRateGain_eq_extremalGdofGain_of_le_four {K : ℕ} (hK : K ≤ 4) :
    extremalSumRateGain K = extremalGdofGain K := by
  rcases (by omega : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4) with rfl | rfl | rfl | rfl | rfl
  · rw [extremalSumRateGain_zero]
    have h1 : (1 : Matrix (Fin 0) (Fin 0) ℝ) ∈ TopologySet 0 :=
      mem_topologySet_iff.mpr (isTopology_one 0)
    exact (le_antisymm (by simpa using extremalGdofGain_le_natCast 0)
      (by simpa using gdofGain_le_extremalGdofGain h1)).symm
  · simp
  · simp
  · simp
  · simp

/-! ### 4. Sub-Unit-SNR ($0 < P < 1$) Divergence and Counterexample -/

private lemma exists_mem_powerAllocSet_lt_sumRate_of_lt_one {K : ℕ} (hK : 0 < K)
    (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ} (hP0 : 0 < P) (hP1 : P < 1) (C : ℝ) :
    ∃ r ∈ PowerAllocSet K, C < sumRate α P r := by
  let i₀ : Fin K := ⟨0, hK⟩
  let L : ℝ := Real.logb 2 P
  have hL_neg : L < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg hP0 hP1) (Real.log_pos one_lt_two)
  let B : ℝ := max 0 C + 1
  let y : ℝ := min (α i₀ i₀) (B / L)
  let ri : ℝ := y - α i₀ i₀
  have hri_nonpos : ri ≤ 0 := sub_nonpos.mpr (min_le_left _ _)
  let r : Fin K → WithBot ℝ := fun k ↦ if k = i₀ then (ri : WithBot ℝ) else ⊥
  have hr_mem : r ∈ PowerAllocSet K := by
    rw [mem_powerAllocSet_iff, isPowerAlloc_iff]
    intro k; dsimp [r]; split_ifs
    · exact WithBot.coe_le_coe.mpr hri_nonpos
    · exact bot_le
  refine ⟨r, hr_mem, ?_⟩
  have hsum_eq : sumRate α P r = Real.logb 2 (1 + P ^ y) := by
    rw [sumRate_def, Finset.sum_eq_single i₀]
    · have hri_eq : r i₀ = (ri : WithBot ℝ) := by simp [r]
      rw [userRate_coe α P hri_eq]
      have hinterf : ∑ k ∈ Finset.univ.erase i₀, linkPower P (α i₀ k) (r k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp [r, (Finset.mem_erase.mp hk).1]
      have hexp : α i₀ i₀ + ri = y := add_sub_cancel (α i₀ i₀) y
      rw [hinterf, add_zero, div_one, hexp]
    · intro j _ hji; exact userRate_bot α P (by simp [r, hji])
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hyL : B ≤ y * L := by
    have hy_le : y ≤ B / L := min_le_right _ _
    calc
      B = (B / L) * L := (div_mul_cancel₀ B hL_neg.ne).symm
      _ ≤ y * L := mul_le_mul_of_nonpos_right hy_le hL_neg.le
  have hlog_py : y * L = Real.logb 2 (P ^ y) := by
    simp [L, Real.logb, Real.log_rpow hP0, mul_div_assoc]
  have hpy_pos : 0 < P ^ y := Real.rpow_pos_of_pos hP0 y
  have hlog_le : Real.logb 2 (P ^ y) ≤ Real.logb 2 (1 + P ^ y) :=
    Real.logb_le_logb_of_le (by norm_num) hpy_pos (by linarith)
  have hC_lt_B : C < B := lt_of_le_of_lt (le_max_right 0 C) (lt_add_one _)
  linarith

/-- For every `0 < K`, matrix `α`, and sub-unit positive SNR `0 < P < 1`, the set of TIN sum
rates achievable over `PowerAllocSet K` is unbounded above because negative power exponents
`r_i → -∞` send transmit powers `P ^ r_i → +∞`. -/
theorem not_bddAbove_image_sumRate_of_lt_one {K : ℕ} (hK : 0 < K)
    (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ} (hP0 : 0 < P) (hP1 : P < 1) :
    ¬ BddAbove (sumRate α P '' PowerAllocSet K) := by
  rintro ⟨C, hC⟩
  obtain ⟨r, hr, hlt⟩ := exists_mem_powerAllocSet_lt_sumRate_of_lt_one hK α hP0 hP1 C
  exact hlt.not_ge (hC ⟨r, hr, rfl⟩)

private lemma bpcSumRate_zero_bounds {K : ℕ} (hK : 0 < K) {P : ℝ} (hP : 0 ≤ P) :
    1 ≤ bpcSumRate (0 : Matrix (Fin K) (Fin K) ℝ) P ∧
      bpcSumRate (0 : Matrix (Fin K) (Fin K) ℝ) P ≤ K := by
  let α0 : Matrix (Fin K) (Fin K) ℝ := 0
  let i₀ : Fin K := ⟨0, hK⟩
  have hlo : 1 ≤ bpcSumRate α0 P := by
    have hsing := sumRate_binaryPowerAlloc_singleton α0 P i₀
    have h1 : Real.logb 2 (1 + P ^ (α0 i₀ i₀)) = 1 := by
      change Real.logb 2 (1 + P ^ (0 : ℝ)) = 1
      rw [Real.rpow_zero, show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    rw [← h1, ← hsing]
    exact sumRate_binaryPowerAlloc_le_bpcSumRate α0 P {i₀}
  have hhi : bpcSumRate α0 P ≤ K := by
    rw [bpcSumRate_le_iff]
    intro S
    rw [sumRate_def]
    calc
      ∑ i : Fin K, userRate α0 P (binaryPowerAlloc S) i
        ≤ ∑ _i : Fin K, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ ↦ ?_)
          by_cases hi : i ∈ S
          · rw [userRate_def, binaryPowerAlloc_of_mem hi, linkPower_zero]
            change Real.logb 2 (1 + P ^ (0 : ℝ) / _) ≤ 1
            rw [Real.rpow_zero]
            have hsum_nonneg : 0 ≤
                ∑ k ∈ Finset.univ.erase i, linkPower P (α0 i k) (binaryPowerAlloc S k) :=
              Finset.sum_nonneg (fun k _ ↦ linkPower_nonneg hP _ _)
            have hquot_le : (1 : ℝ) /
                (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α0 i k) (binaryPowerAlloc S k)) ≤
                1 := div_le_one_of_le₀ (by linarith) (by linarith)
            have hquot_nonneg : 0 ≤ (1 : ℝ) /
                (1 + ∑ k ∈ Finset.univ.erase i, linkPower P (α0 i k) (binaryPowerAlloc S k)) :=
              div_nonneg zero_le_one (by linarith)
            have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
            exact (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)).trans_eq
              hlog2
          · rw [userRate_bot α0 P (binaryPowerAlloc_of_notMem hi)]
            exact zero_le_one
      _ = K := by simp
  exact ⟨hlo, hhi⟩

/-- Genuine-carrier counterexample for the literal $P \ge 0$ domain in `eq:etaK`: for every
`0 < K`, on the valid all-zero topology `0 ∈ TopologySet K` at sub-unit SNR `P = 1 / 2`, the
binary power-control sum rate satisfies `1 ≤ bpcSumRate 0 (1 / 2) ≤ K`, while `sumRate 0 (1 / 2)`
is unbounded above over `PowerAllocSet K` and achieves arbitrarily large finite-SNR gain ratios
`sumRate 0 (1 / 2) r / bpcSumRate 0 (1 / 2) > M`. -/
theorem cor_sum_rate_gain_sub_unit_snr_counterexample {K : ℕ} (hK : 0 < K) :
    (0 : Matrix (Fin K) (Fin K) ℝ) ∈ TopologySet K ∧
      1 ≤ bpcSumRate (0 : Matrix (Fin K) (Fin K) ℝ) (1 / 2) ∧
      bpcSumRate (0 : Matrix (Fin K) (Fin K) ℝ) (1 / 2) ≤ K ∧
      ¬ BddAbove (sumRate (0 : Matrix (Fin K) (Fin K) ℝ) (1 / 2) '' PowerAllocSet K) ∧
      ∀ M : ℝ, ∃ r ∈ PowerAllocSet K,
        M < sumRate (0 : Matrix (Fin K) (Fin K) ℝ) (1 / 2) r /
          bpcSumRate (0 : Matrix (Fin K) (Fin K) ℝ) (1 / 2) := by
  obtain ⟨hb_lo, hb_hi⟩ := bpcSumRate_zero_bounds hK (P := 1 / 2) (by norm_num)
  have hb_pos : 0 < bpcSumRate (0 : Matrix (Fin K) (Fin K) ℝ) (1 / 2) :=
    lt_of_lt_of_le zero_lt_one hb_lo
  refine ⟨mem_topologySet_iff.mpr (isTopology_zero K), hb_lo, hb_hi,
    not_bddAbove_image_sumRate_of_lt_one hK 0 (by norm_num) (by norm_num), fun M ↦ ?_⟩
  obtain ⟨r, hr, hlt⟩ := exists_mem_powerAllocSet_lt_sumRate_of_lt_one hK 0
    (P := 1 / 2) (by norm_num) (by norm_num)
    (M * bpcSumRate (0 : Matrix (Fin K) (Fin K) ℝ) (1 / 2))
  exact ⟨r, hr, (lt_div_iff₀ hb_pos).mpr hlt⟩

/-- For every `0 < K` (in particular $K = 2, 3, 4$), if sub-unit SNR values $P \in (0, 1)$ are
permitted, there exist a topology $\boldsymbol{\alpha} \in \mathcal{A}_K$, $P \in (0, 1)$, and a
power allocation $\boldsymbol{r} \in \Omega^K$ with strictly positive BPC sum rate whose achieved
sum-rate ratio strictly exceeds $\mu_K$. -/
theorem exists_sub_unit_snr_sumRate_ratio_gt {K : ℕ} (hK : 0 < K) :
    ∃ α ∈ TopologySet K, ∃ P ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ PowerAllocSet K,
      0 < bpcSumRate α P ∧ extremalGdofGain K < sumRate α P r / bpcSumRate α P := by
  obtain ⟨h0_mem, hb_lo, _, _, hall⟩ := cor_sum_rate_gain_sub_unit_snr_counterexample hK
  obtain ⟨r, hr, hgt⟩ := hall (extremalGdofGain K)
  exact ⟨0, h0_mem, 1 / 2, ⟨by norm_num, by norm_num⟩, r, hr,
    lt_of_lt_of_le zero_lt_one hb_lo, hgt⟩

end Papers.arxiv_2205_02216

end
