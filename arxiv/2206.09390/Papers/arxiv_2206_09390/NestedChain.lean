module

public import Papers.arxiv_2206_09390.NestedMachine

/-!
# Exact Nested Risk Formula and Interior / Boundary Risk Bounds

Proves the exact nested Markov quadratic risk identity (`eq:MSEnestMark`, Section 2) and combines
the holding-time comparison (`lem:wait_time`) and sampled-chain exponential decay (`lem:trans_prob`)
to establish the quadratic risk upper bound $R_\theta \le C(\varepsilon)/(K + 2)^2$ on the interior
and boundary intervals of $(0, 1)$ (`arXiv:2206.09390v1`, Section 2 and Appendix C). Endpoint
regimes $\theta \in \{0, 1\}$ and the global bound continue in
`Papers.arxiv_2206_09390.NestedEndpoints`.

## Main declarations

* `Papers.arxiv_2206_09390.asymptoticRisk_nestedProcedure_eq`: exact nested Markov risk formula
  (`eq:MSEnestMark`) for all $\theta \in (0, 1)$.
* `Papers.arxiv_2206_09390.nestedRiskConst`,
  `Papers.arxiv_2206_09390.asymptoticRisk_nestedProcedure_le_of_interior`: interior quadratic risk
  bound $R_\theta \le C(\varepsilon)/(K + 2)^2$ for $\theta \in [\frac{1}{K+2}, \frac{K+1}{K+2}]$.
* `Papers.arxiv_2206_09390.asymptoticRisk_nestedProcedure_le_of_left_boundary`,
  `Papers.arxiv_2206_09390.asymptoticRisk_nestedProcedure_le_of_right_boundary`: Appendix C
  boundary-interval risk bounds.

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 2 (`eq:MSEnestMark`, `eq:exp_bound`–`eq:sum_identity`, lines 206 & 365–395):
  `asymptoticRisk_nestedProcedure_eq`, `asymptoticRisk_nestedProcedure_le_of_interior`.
* Appendix C (lines 656–677): `asymptoticRisk_nestedProcedure_le_of_left_boundary`,
  `asymptoticRisk_nestedProcedure_le_of_right_boundary`.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2206_09390

/-! ### 1. Exact Nested Risk Formula (`eq:MSEnestMark`) and Uniform Bounds -/

/-- Exact nested Markov quadratic risk identity (`eq:MSEnestMark`, line 206) for all
$\theta \in (0, 1)$. -/
theorem asymptoticRisk_nestedProcedure_eq {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    asymptoticRisk (nestedProcedure hK hε₀ hε₁) θ =
      ∑ k : Fin K,
        (blockExpectedHoldTime K ε k θ *
          sampledChainStat K (blockRightProb K ε θ) (blockLeftProb K ε θ) k /
          ∑ j : Fin K, blockExpectedHoldTime K ε j θ *
            sampledChainStat K (blockRightProb K ε θ) (blockLeftProb K ε θ) j) *
          (blockEst K k - θ) ^ 2 := by
  have : NeZero K := ⟨by omega⟩
  let e := Fintype.equivFin (NestedState K ε)
  let proc := nestedProcedure hK hε₀ hε₁
  have hU : (transitionMatrix proc.update θ).IsUnichain :=
    isUnichain_nestedProcedure hK hε₀ hε₁ hθ₀ hθ₁
  let sys := nestedSystem hK hε₀ hε₁ hθ₀ hθ₁
  have hstat_eq : sys.fullStationary = hU.stationary :=
    hU.eq_stationary sys.isProbDist_fullStationary sys.isStationaryMeasure_fullStationary
  rw [asymptoticRisk_eq_sum_stationary proc θ hU, ← hstat_eq]
  rw [← Finset.sum_fiberwise
    (Finset.univ : Finset (Fin (Fintype.card (NestedState K ε)))) sys.blockOf
    (fun s ↦ sys.fullStationary s * (proc.est s - θ) ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ s ∈ (Finset.univ : Finset (Fin (Fintype.card (NestedState K ε)))).filter
        (fun s ↦ sys.blockOf s = k),
      sys.fullStationary s * (proc.est s - θ) ^ 2 =
      ∑ s ∈ (Finset.univ : Finset (Fin (Fintype.card (NestedState K ε)))).filter
        (fun s ↦ sys.blockOf s = k),
        sys.fullStationary s * (blockEst K k - θ) ^ 2 := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : (e.symm s).1 = k := (Finset.mem_filter.mp hs).2
    dsimp only [proc]
    rw [nestedProcedure_est, nestedEst_def, hsk]
  rw [hcongr, ← Finset.sum_mul, sys.stationary_block_prob_eq k]
  dsimp only [sys]
  simp_rw [nestedSystem_expectedHoldTime_eq hK hε₀ hε₁ hθ₀ hθ₁,
    nestedSystem_sampledStat hK hε₀ hε₁ hθ₀ hθ₁]

/-- Finite geometric-quadratic sum upper bound (`eq:sum_identity`): for $0 \le r < 1$ and any
$M \in \mathbb{N}$,
$$\sum_{i=0}^{M-1} r^i (i + 2)^2 \le \frac{r(1 + r) + 4(1 - r)}{(1 - r)^3}.$$ -/
private lemma sum_geom_mul_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ i ∈ Finset.range M, r ^ i * ((i : ℝ) + 2) ^ 2 ≤
      (r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let F : ℕ → ℝ := fun n ↦ r ^ n *
    ((1 - r) ^ 2 * ((n : ℝ) + 2) ^ 2 + r * (1 - r) * (2 * (n : ℝ) + 5) + 2 * r ^ 2)
  have htel : (1 - r) ^ 3 * ∑ i ∈ Finset.range M, r ^ i * ((i : ℝ) + 2) ^ 2 = F 0 - F M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hdiff : (1 - r) ^ 3 * (r ^ M * ((M : ℝ) + 2) ^ 2) = F M - F (M + 1) := by
        dsimp [F]; rw [pow_succ]; push_cast; ring
      linarith
  have hFM_nn : 0 ≤ F M := by
    dsimp [F]; positivity
  have hF0 : F 0 = r * (1 + r) + 4 * (1 - r) := by
    dsimp [F]; simp; ring
  rw [le_div_iff₀ (pow_pos h1r 3), mul_comm]
  linarith

/-- Explicit constant $C(\varepsilon)$ in the per-parameter risk upper bound
$R_\theta \le C(\varepsilon)/(K + 2)^2$ (`eq:sum_identity`). -/
@[expose] noncomputable def nestedRiskConst (ε : ℝ) : ℝ :=
  (9 / 4) * (ε / (1 - 2 * ε) ^ 3 + 4 * (1 - ε) / (1 - 2 * ε) ^ 2) + 4

lemma nestedRiskConst_def (ε : ℝ) :
    nestedRiskConst ε =
      (9 / 4) * (ε / (1 - 2 * ε) ^ 3 + 4 * (1 - ε) / (1 - 2 * ε) ^ 2) + 4 := rfl

lemma nestedRiskConst_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    0 < nestedRiskConst ε := by
  dsimp [nestedRiskConst]
  have h1ε : 0 < 1 - ε := by linarith
  have h12ε : 0 < 1 - 2 * ε := by linarith
  positivity

lemma nestedRiskConst_hundredth_lt : nestedRiskConst (1 / 100) < 14 := by
  dsimp [nestedRiskConst]; norm_num

private lemma geom_sum_eq_series_const {ε : ℝ} (h1ε : 1 - ε ≠ 0) (h12ε : 1 - 2 * ε ≠ 0) :
    (1 / (1 - ε)) * ((ε / (1 - ε) * (1 + ε / (1 - ε)) + 4 * (1 - ε / (1 - ε))) /
      (1 - ε / (1 - ε)) ^ 3) =
      ε / (1 - 2 * ε) ^ 3 + 4 * (1 - ε) / (1 - 2 * ε) ^ 2 := by
  have h1 : (1 / (1 - ε)) * ((ε / (1 - ε) * (1 + ε / (1 - ε)) + 4 * (1 - ε / (1 - ε))) /
      (1 - ε / (1 - ε)) ^ 3) =
      (ε + 4 * (1 - ε) * (1 - 2 * ε)) / (1 - 2 * ε) ^ 3 := by
    field_simp [h1ε, h12ε]; ring
  rw [h1, add_div,
    show (1 - 2 * ε) ^ 3 = (1 - 2 * ε) ^ 2 * (1 - 2 * ε) by ring,
    mul_div_mul_right _ _ h12ε]

private lemma blockRightProb_pos {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (i : Fin K) :
    0 < blockRightProb K ε θ i :=
  runsExitRightProb_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
    (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁

private lemma blockLeftProb_pos {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (i : Fin K) :
    0 < blockLeftProb K ε θ i :=
  runsExitLeftProb_pos (le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ i))
    (blockInit_ge_two hK hε₀ hε₁ i) (blockInit_le_sub_one hK hε₀ hε₁ i) hθ₀ hθ₁

private lemma nested_weight_bounds {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    let T := fun j : Fin K ↦ blockExpectedHoldTime K ε j θ
    let μ := sampledChainStat K (blockRightProb K ε θ) (blockLeftProb K ε θ)
    (∀ j : Fin K, 0 < T j) ∧ (∀ j : Fin K, 0 < μ j) ∧
      0 < ∑ j : Fin K, T j * μ j ∧
      ∀ j : Fin K, T j * μ j / ∑ m : Fin K, T m * μ m ≤ 1 := by
  intro T μ
  have hT_pos : ∀ j : Fin K, 0 < T j := fun j ↦ blockExpectedHoldTime_pos hK hε₀ hε₁ j hθ₀ hθ₁
  have hμ_pos : ∀ j : Fin K, 0 < μ j := sampledChainStat_pos hK
    (blockRightProb_pos hK hε₀ hε₁ hθ₀ hθ₁) (blockLeftProb_pos hK hε₀ hε₁ hθ₀ hθ₁)
  have hZ_pos : 0 < ∑ j : Fin K, T j * μ j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hT_pos j) (hμ_pos j)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨hT_pos, hμ_pos, hZ_pos, fun j ↦ ?_⟩
  rw [div_le_one hZ_pos]
  exact Finset.single_le_sum (fun m _ ↦ (mul_pos (hT_pos m) (hμ_pos m)).le) (Finset.mem_univ j)

private lemma eps_ratio_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    0 < 1 - ε ∧ 0 < 1 - 2 * ε ∧ 0 ≤ ε / (1 - ε) ∧ ε / (1 - ε) < 1 := by
  have h1ε : 0 < 1 - ε := by linarith
  have h12ε : 0 < 1 - 2 * ε := by linarith
  exact ⟨h1ε, h12ε, div_nonneg hε₀.le h1ε.le, (div_lt_one h1ε).mpr (by linarith)⟩

/-- **Interior quadratic risk bound (`eq:exp_bound`–`eq:sum_identity`, lines 387–395)**:
for $\theta \in [\frac{1}{K + 2}, \frac{K + 1}{K + 2}]$,
$R_\theta \le \frac{C(\varepsilon)}{(K + 2)^2}$. -/
theorem asymptoticRisk_nestedProcedure_le_of_interior {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) {θ : ℝ} (hθ_lo : 1 / ((K : ℝ) + 2) ≤ θ)
    (hθ_hi : θ ≤ ((K : ℝ) + 1) / ((K : ℝ) + 2)) :
    asymptoticRisk (nestedProcedure hK hε₀ hε₁) θ ≤
      nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := by
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hθ₀ : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lo
  have hθ₁ : θ < 1 := by
    refine lt_of_le_of_lt hθ_hi ?_
    rw [div_lt_one hMpos]; linarith
  rw [asymptoticRisk_nestedProcedure_eq hK hε₀ hε₁ hθ₀ hθ₁]
  let T := fun j : Fin K ↦ blockExpectedHoldTime K ε j θ
  let μ := sampledChainStat K (blockRightProb K ε θ) (blockLeftProb K ε θ)
  let Z := ∑ j : Fin K, T j * μ j
  obtain ⟨hT_pos, hμ_pos, hZ_pos, hw_le_one⟩ := nested_weight_bounds hK hε₀ hε₁ hθ₀ hθ₁
  -- Find $k_0 \in \mathrm{Fin}\, K$ with $(k_0 + 1)/(K + 2) \le \theta \le (k_0 + 2)/(K + 2)$
  have hex_k : ∃ k : Fin K, blockLowParam K k ≤ θ ∧ θ ≤ blockHighParam K k := by
    let idx := min (K - 1) (Nat.floor (θ * ((K : ℝ) + 2)) - 1)
    have hidx_lt : idx < K := by dsimp [idx]; omega
    refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
    · rw [blockLowParam_def, div_le_iff₀ hMpos]
      have h1 : 1 ≤ θ * ((K : ℝ) + 2) := by
        have := (div_le_iff₀ hMpos).mp hθ_lo; linarith
      have hfl1 : 1 ≤ Nat.floor (θ * ((K : ℝ) + 2)) :=
        Nat.le_floor (by push_cast; exact h1)
      have hidx_le : (idx : ℝ) ≤ θ * ((K : ℝ) + 2) - 1 := by
        have hnat : idx ≤ Nat.floor (θ * ((K : ℝ) + 2)) - 1 := Nat.min_le_right _ _
        have hcast1 : (idx : ℝ) ≤ ((Nat.floor (θ * ((K : ℝ) + 2)) - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        have hcast2 : ((Nat.floor (θ * ((K : ℝ) + 2)) - 1 : ℕ) : ℝ) =
            (Nat.floor (θ * ((K : ℝ) + 2)) : ℝ) - 1 := (Nat.cast_sub hfl1).trans (by norm_num)
        have hfl_le : (Nat.floor (θ * ((K : ℝ) + 2)) : ℝ) ≤ θ * ((K : ℝ) + 2) :=
          Nat.floor_le (by positivity)
        linarith
      linarith
    · rw [blockHighParam_def, le_div_iff₀ hMpos]
      by_cases hcap : Nat.floor (θ * ((K : ℝ) + 2)) - 1 ≤ K - 1
      · have hidx_eq : idx = Nat.floor (θ * ((K : ℝ) + 2)) - 1 := Nat.min_eq_right hcap
        have h1 : 1 ≤ θ * ((K : ℝ) + 2) := by
          have := (div_le_iff₀ hMpos).mp hθ_lo; linarith
        have hfl_ge1 : 1 ≤ Nat.floor (θ * ((K : ℝ) + 2)) :=
          Nat.le_floor (by push_cast; exact h1)
        have hcast : ((idx + 2 : ℕ) : ℝ) = (Nat.floor (θ * ((K : ℝ) + 2)) : ℝ) + 1 := by
          rw [hidx_eq]; have : Nat.floor (θ * ((K : ℝ) + 2)) - 1 + 2 =
            Nat.floor (θ * ((K : ℝ) + 2)) + 1 := by omega
          rw [this]; push_cast; ring
        have hlt := Nat.lt_floor_add_one (θ * ((K : ℝ) + 2))
        have hcast' : (idx : ℝ) + 2 = ((idx + 2 : ℕ) : ℝ) := by push_cast; ring
        linarith
      · have hidx_eq : idx = K - 1 := Nat.min_eq_left (by omega)
        have hcast : (idx : ℝ) + 2 = (K : ℝ) + 1 := by
          rw [hidx_eq, Nat.cast_sub (by omega), Nat.cast_one]; ring
        rw [hcast]; exact (le_div_iff₀ hMpos).mp hθ_hi
  obtain ⟨k, hk_lo, hk_hi⟩ := hex_k
  obtain ⟨h1ε, h12ε, hr0, hr1⟩ := eps_ratio_bounds hε₀ hε₁
  set r : ℝ := ε / (1 - ε)
  have hcenter : (T k * μ k / Z) * (blockEst K k - θ) ^ 2 ≤ 1 / ((K : ℝ) + 2) ^ 2 := by
    have hdiff_nn : 0 ≤ θ - blockEst K k := by
      rw [blockEst_def]; rw [blockLowParam_def] at hk_lo; linarith
    have hdiff_le : θ - blockEst K k ≤ 1 / ((K : ℝ) + 2) := by
      rw [blockEst_def]; rw [blockHighParam_def] at hk_hi
      have h1 : θ * ((K : ℝ) + 2) ≤ (k.val : ℝ) + 2 := (le_div_iff₀ hMpos).mp hk_hi
      have h2 : (θ - ((k.val : ℝ) + 1) / ((K : ℝ) + 2)) * ((K : ℝ) + 2) =
          θ * ((K : ℝ) + 2) - ((k.val : ℝ) + 1) := by field_simp [hMpos.ne']
      rw [le_div_iff₀ hMpos, h2]; linarith
    have hsq : (blockEst K k - θ) ^ 2 ≤ (1 / ((K : ℝ) + 2)) ^ 2 := by
      rw [show (blockEst K k - θ) ^ 2 = (θ - blockEst K k) ^ 2 by ring]
      exact pow_le_pow_left₀ hdiff_nn hdiff_le 2
    calc (T k * μ k / Z) * (blockEst K k - θ) ^ 2
        ≤ 1 * (1 / ((K : ℝ) + 2)) ^ 2 :=
          mul_le_mul (hw_le_one k) hsq (sq_nonneg _) zero_le_one
      _ = 1 / ((K : ℝ) + 2) ^ 2 := by rw [one_mul, one_div_pow]
  have hleft_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val),
      (T j * μ j / Z) * (blockEst K j - θ) ^ 2) ≤
      (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
        ∑ i ∈ Finset.range k.val, r ^ i * ((i : ℝ) + 2) ^ 2 := by
    by_cases hk0 : k.val = 0
    · have hemp : Finset.univ.filter (fun j : Fin K ↦ j.val < k.val) = ∅ := by
        ext j; simp [hk0]
      rw [hemp, hk0, Finset.sum_empty, Finset.range_zero, Finset.sum_empty, mul_zero]
    · let km1 : Fin K := ⟨k.val - 1, by omega⟩
      have hkm1_hi : blockHighParam K km1 ≤ θ := by
        rw [blockHighParam_def]; dsimp only [km1]
        have hcast : (((k.val - 1 : ℕ) : ℝ) + 2) = (k.val : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        rw [hcast]; exact hk_lo
      have hdrift_l : ∀ m : Fin K, m.val < k.val →
          blockLeftProb K ε θ m ≤ ε ∧ 1 - ε ≤ blockRightProb K ε θ m := by
        intro m hm
        have hm_hi : blockHighParam K m ≤ θ := by
          refine le_trans ?_ hk_lo
          rw [blockHighParam_def, blockLowParam_def, div_le_div_iff₀ hMpos hMpos]
          have : ((m.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at this; nlinarith
        have hd := block_drift_right hK hε₀ hε₁ m hm_hi hθ₁
        exact ⟨hd.1.le, hd.2.le⟩
      have hdecay_l := sampledChainStat_decay_left hK hε₀ hε₁
        (blockRightProb_pos hK hε₀ hε₁ hθ₀ hθ₁)
        (blockLeftProb_pos hK hε₀ hε₁ hθ₀ hθ₁)
        hdrift_l
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val),
            (T j * μ j / Z) * (blockEst K j - θ) ^ 2
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val),
              (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
                (r ^ (k.val - 1 - j.val) * (((k.val - 1 - j.val : ℕ) : ℝ) + 2) ^ 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjk : j.val < k.val := (Finset.mem_filter.mp hj).2
            set i := k.val - 1 - j.val
            have hj_eq : j = ⟨k.val - (i + 1), by omega⟩ := Fin.ext (by dsimp [i]; omega)
            have hT_le : T j ≤ (1 / (1 - ε)) * T km1 := by
              rw [one_div, inv_mul_eq_div, le_div_iff₀' h1ε]
              exact blockExpectedHoldTime_ge_right hK hε₀ hε₁ (by dsimp [km1]; omega) hkm1_hi hθ₁
            have hμ_le : μ j ≤ μ km1 * r ^ i := by
              have hd := hdecay_l (i + 1) (by omega) (by omega)
              rw [← hj_eq, Nat.add_sub_cancel] at hd; exact hd
            have hdist_le : (blockEst K j - θ) ^ 2 ≤ (((i : ℝ) + 2) / ((K : ℝ) + 2)) ^ 2 := by
              have hlo : 0 ≤ θ - blockEst K j := by
                have : blockEst K j ≤ blockLowParam K k := by
                  rw [blockEst_def, blockLowParam_def, div_le_div_iff₀ hMpos hMpos]
                  have : (j.val : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hjk.le; nlinarith
                linarith
              have hhi : θ - blockEst K j ≤ ((i : ℝ) + 2) / ((K : ℝ) + 2) := by
                have h1' : θ * ((K : ℝ) + 2) ≤ (k.val : ℝ) + 2 := (le_div_iff₀ hMpos).mp hk_hi
                have hi_cast : (i : ℝ) = (k.val : ℝ) - 1 - (j.val : ℝ) := by
                  dsimp [i]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
                have h2 : (θ - ((j.val : ℝ) + 1) / ((K : ℝ) + 2)) * ((K : ℝ) + 2) =
                    θ * ((K : ℝ) + 2) - ((j.val : ℝ) + 1) := by field_simp [hMpos.ne']
                rw [blockEst_def, le_div_iff₀ hMpos, h2, hi_cast]; linarith
              rw [show (blockEst K j - θ) ^ 2 = (θ - blockEst K j) ^ 2 by ring]
              exact pow_le_pow_left₀ hlo hhi 2
            calc (T j * μ j / Z) * (blockEst K j - θ) ^ 2
                ≤ (((1 / (1 - ε)) * T km1) * (μ km1 * r ^ i) / Z) *
                    (((i : ℝ) + 2) / ((K : ℝ) + 2)) ^ 2 :=
                  mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hT_le hμ_le (hμ_pos j).le
                    (mul_nonneg (one_div_nonneg.mpr h1ε.le) (hT_pos km1).le)) hZ_pos.le)
                    hdist_le (sq_nonneg _)
                    (div_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr h1ε.le) (hT_pos km1).le)
                      (mul_nonneg (hμ_pos km1).le (pow_nonneg hr0 i))) hZ_pos.le)
              _ = (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (T km1 * μ km1 / Z) *
                    (r ^ i * ((i : ℝ) + 2) ^ 2) := by field_simp
              _ ≤ (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * 1 * (r ^ i * ((i : ℝ) + 2) ^ 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw_le_one km1)
                    (mul_nonneg (one_div_nonneg.mpr h1ε.le)
                      (one_div_nonneg.mpr (sq_nonneg _))))
                    (mul_nonneg (pow_nonneg hr0 i) (sq_nonneg _))
              _ = (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (r ^ i * ((i : ℝ) + 2) ^ 2) := by ring
        _ = ∑ i ∈ Finset.range k.val,
              (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (r ^ i * ((i : ℝ) + 2) ^ 2) := by
            refine Finset.sum_bij (fun (j : Fin K) _ ↦ k.val - 1 - j.val) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
            · intro a ha b hb hab
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              ext; omega
            · intro i hi; have hik : i < k.val := Finset.mem_range.mp hi
              exact ⟨⟨k.val - 1 - i, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
            · intro _ _; rfl
  have hright_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k.val < j.val),
      (T j * μ j / Z) * (blockEst K j - θ) ^ 2) ≤
      (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
        ∑ i ∈ Finset.range (K - 1 - k.val), r ^ i * ((i : ℝ) + 2) ^ 2 := by
    by_cases hkK : k.val + 1 = K
    · have hemp : Finset.univ.filter (fun j : Fin K ↦ k.val < j.val) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; have := j.isLt; omega
      have hr0' : K - 1 - k.val = 0 := by omega
      rw [hemp, hr0', Finset.sum_empty, Finset.range_zero, Finset.sum_empty, mul_zero]
    · let kp1 : Fin K := ⟨k.val + 1, by omega⟩
      have hkp1_lo : θ ≤ blockLowParam K kp1 := by
        rw [blockLowParam_def]; dsimp only [kp1]; rw [blockHighParam_def] at hk_hi
        have h2 : (((k.val + 1 : ℕ) : ℝ) + 1) = (k.val : ℝ) + 2 := by push_cast; ring
        rw [h2]; exact hk_hi
      have hdrift_r : ∀ m : Fin K, k.val < m.val →
          blockRightProb K ε θ m ≤ ε ∧ 1 - ε ≤ blockLeftProb K ε θ m := by
        intro m hm
        have hm_lo : θ ≤ blockLowParam K m := by
          refine hk_hi.trans ?_
          rw [blockHighParam_def, blockLowParam_def, div_le_div_iff₀ hMpos hMpos]
          have : ((k.val + 1 : ℕ) : ℝ) ≤ (m.val : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at this; nlinarith
        have hd := block_drift_left hK hε₀ hε₁ m hθ₀ hm_lo
        exact ⟨hd.1.le, hd.2.le⟩
      have hdecay_r := sampledChainStat_decay_right hK hε₀ hε₁
        (blockRightProb_pos hK hε₀ hε₁ hθ₀ hθ₁)
        (blockLeftProb_pos hK hε₀ hε₁ hθ₀ hθ₁)
        hdrift_r
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k.val < j.val),
            (T j * μ j / Z) * (blockEst K j - θ) ^ 2
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k.val < j.val),
              (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
                (r ^ (j.val - (k.val + 1)) * (((j.val - (k.val + 1) : ℕ) : ℝ) + 2) ^ 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjk : k.val < j.val := (Finset.mem_filter.mp hj).2
            set i := j.val - (k.val + 1)
            have hj_eq : j = ⟨k.val + (i + 1), by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
            have hT_le : T j ≤ (1 / (1 - ε)) * T kp1 := by
              rw [one_div, inv_mul_eq_div, le_div_iff₀' h1ε]
              exact blockExpectedHoldTime_ge_left hK hε₀ hε₁ (by dsimp [kp1]; omega) hθ₀ hkp1_lo
            have hμ_le : μ j ≤ μ kp1 * r ^ i := by
              have hd := hdecay_r (i + 1) (by omega) (by dsimp [i]; omega)
              have hsub : i + 1 - 1 = i := Nat.add_sub_cancel i 1
              rw [← hj_eq, hsub] at hd; exact hd
            have hdist_le : (blockEst K j - θ) ^ 2 ≤ (((i : ℝ) + 2) / ((K : ℝ) + 2)) ^ 2 := by
              have hlo : 0 ≤ blockEst K j - θ := by
                have : blockHighParam K k ≤ blockEst K j := by
                  rw [blockEst_def, blockHighParam_def, div_le_div_iff₀ hMpos hMpos]
                  have : ((k.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (by omega)
                  push_cast at this; nlinarith
                linarith
              have hhi : blockEst K j - θ ≤ ((i : ℝ) + 2) / ((K : ℝ) + 2) := by
                have h1' : ((k.val : ℝ) + 1) ≤ θ * ((K : ℝ) + 2) := (div_le_iff₀ hMpos).mp hk_lo
                have hi_cast : (i : ℝ) = (j.val : ℝ) - ((k.val : ℝ) + 1) := by
                  dsimp [i]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
                have h2 : (((j.val : ℝ) + 1) / ((K : ℝ) + 2) - θ) * ((K : ℝ) + 2) =
                    ((j.val : ℝ) + 1) - θ * ((K : ℝ) + 2) := by field_simp [hMpos.ne']
                rw [blockEst_def, le_div_iff₀ hMpos, h2, hi_cast]; linarith
              exact pow_le_pow_left₀ hlo hhi 2
            calc (T j * μ j / Z) * (blockEst K j - θ) ^ 2
                ≤ (((1 / (1 - ε)) * T kp1) * (μ kp1 * r ^ i) / Z) *
                    (((i : ℝ) + 2) / ((K : ℝ) + 2)) ^ 2 :=
                  mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hT_le hμ_le (hμ_pos j).le
                    (mul_nonneg (one_div_nonneg.mpr h1ε.le) (hT_pos kp1).le)) hZ_pos.le)
                    hdist_le (sq_nonneg _)
                    (div_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr h1ε.le) (hT_pos kp1).le)
                      (mul_nonneg (hμ_pos kp1).le (pow_nonneg hr0 i))) hZ_pos.le)
              _ = (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (T kp1 * μ kp1 / Z) *
                    (r ^ i * ((i : ℝ) + 2) ^ 2) := by field_simp
              _ ≤ (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * 1 * (r ^ i * ((i : ℝ) + 2) ^ 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw_le_one kp1)
                    (mul_nonneg (one_div_nonneg.mpr h1ε.le)
                      (one_div_nonneg.mpr (sq_nonneg _))))
                    (mul_nonneg (pow_nonneg hr0 i) (sq_nonneg _))
              _ = (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (r ^ i * ((i : ℝ) + 2) ^ 2) := by ring
        _ = ∑ i ∈ Finset.range (K - 1 - k.val),
              (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (r ^ i * ((i : ℝ) + 2) ^ 2) := by
            refine Finset.sum_bij (fun (j : Fin K) _ ↦ j.val - (k.val + 1)) ?_ ?_ ?_ ?_
            · intro j hj
              have hjk := (Finset.mem_filter.mp hj).2; have hjK := j.isLt
              exact Finset.mem_range.mpr (by omega)
            · intro a ha b hb hab
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              ext; omega
            · intro i hi; have hik : i < K - 1 - k.val := Finset.mem_range.mp hi
              exact ⟨⟨k.val + 1 + i, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
            · intro _ _; rfl
  have hsplit_univ : (∑ j : Fin K, (T j * μ j / Z) * (blockEst K j - θ) ^ 2) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val),
        (T j * μ j / Z) * (blockEst K j - θ) ^ 2) +
      (T k * μ k / Z) * (blockEst K k - θ) ^ 2 +
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k.val < j.val),
        (T j * μ j / Z) * (blockEst K j - θ) ^ 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have herase : Finset.univ.erase k =
        Finset.univ.filter (fun j : Fin K ↦ j.val < k.val) ∪
        Finset.univ.filter (fun j : Fin K ↦ k.val < j.val) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter]
      constructor
      · intro hjk
        rcases lt_trichotomy j.val k.val with h | h | h
        · exact Or.inl ⟨trivial, h⟩
        · exact absurd (Fin.ext h) hjk
        · exact Or.inr ⟨trivial, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) rfl <;> omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin K ↦ j.val < k.val))
        (Finset.univ.filter (fun j : Fin K ↦ k.val < j.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [herase, Finset.sum_union hdisj]; ring
  have hgeom_val : (1 / (1 - ε)) * ((r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3) =
      ε / (1 - 2 * ε) ^ 3 + 4 * (1 - ε) / (1 - 2 * ε) ^ 2 :=
    geom_sum_eq_series_const h1ε.ne' h12ε.ne'
  have hseries_l := sum_geom_mul_sq_le hr0 hr1 k.val
  have hseries_r := sum_geom_mul_sq_le hr0 hr1 (K - 1 - k.val)
  set S := ε / (1 - 2 * ε) ^ 3 + 4 * (1 - ε) / (1 - 2 * ε) ^ 2
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hleft_b : (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val),
      (T j * μ j / Z) * (blockEst K j - θ) ^ 2) ≤ S / ((K : ℝ) + 2) ^ 2 := by
    calc _ ≤ (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
              ((r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3) :=
            hleft_sum.trans (mul_le_mul_of_nonneg_left hseries_l (by positivity))
      _ = S / ((K : ℝ) + 2) ^ 2 := by
          rw [mul_right_comm, hgeom_val]; ring
  have hright_b : (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k.val < j.val),
      (T j * μ j / Z) * (blockEst K j - θ) ^ 2) ≤ S / ((K : ℝ) + 2) ^ 2 := by
    calc _ ≤ (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
              ((r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3) :=
            hright_sum.trans (mul_le_mul_of_nonneg_left hseries_r (by positivity))
      _ = S / ((K : ℝ) + 2) ^ 2 := by
          rw [mul_right_comm, hgeom_val]; ring
  have hconst_le : S / ((K : ℝ) + 2) ^ 2 + 1 / ((K : ℝ) + 2) ^ 2 + S / ((K : ℝ) + 2) ^ 2 ≤
      nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := by
    have hnn : 0 ≤ S / ((K : ℝ) + 2) ^ 2 := by positivity
    have h1 : S / ((K : ℝ) + 2) ^ 2 + 1 / ((K : ℝ) + 2) ^ 2 + S / ((K : ℝ) + 2) ^ 2 ≤
        (9 / 4) * (S / ((K : ℝ) + 2) ^ 2) + 4 / ((K : ℝ) + 2) ^ 2 := by
      have : (1 : ℝ) / ((K : ℝ) + 2) ^ 2 ≤ 4 / ((K : ℝ) + 2) ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    refine h1.trans_eq ?_
    dsimp [nestedRiskConst, S]; ring
  calc (∑ j : Fin K, (T j * μ j / Z) * (blockEst K j - θ) ^ 2)
      = _ := hsplit_univ
    _ ≤ S / ((K : ℝ) + 2) ^ 2 + 1 / ((K : ℝ) + 2) ^ 2 + S / ((K : ℝ) + 2) ^ 2 := by gcongr
    _ ≤ nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := hconst_le

/-- **Boundary interval quadratic risk bound (`Appendix C`, lines 656–677)**:
for $0 < \theta \le \frac{1}{K + 2}$, $R_\theta \le \frac{C(\varepsilon)}{(K + 2)^2}$. -/
theorem asymptoticRisk_nestedProcedure_le_of_left_boundary {K : ℕ} (hK : 3 ≤ K) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ_hi : θ ≤ 1 / ((K : ℝ) + 2)) :
    asymptoticRisk (nestedProcedure hK hε₀ hε₁) θ ≤
      nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := by
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hθ₁ : θ < 1 := hθ_hi.trans_lt (by rw [div_lt_one hMpos]; linarith)
  rw [asymptoticRisk_nestedProcedure_eq hK hε₀ hε₁ hθ₀ hθ₁]
  let T := fun j : Fin K ↦ blockExpectedHoldTime K ε j θ
  let μ := sampledChainStat K (blockRightProb K ε θ) (blockLeftProb K ε θ)
  let Z := ∑ j : Fin K, T j * μ j
  let k₀ : Fin K := ⟨0, by omega⟩
  let k₁ : Fin K := ⟨1, by omega⟩
  obtain ⟨hT_pos, hμ_pos, hZ_pos, hw_le_one⟩ := nested_weight_bounds hK hε₀ hε₁ hθ₀ hθ₁
  obtain ⟨h1ε, h12ε, hr0, hr1⟩ := eps_ratio_bounds hε₀ hε₁
  set r : ℝ := ε / (1 - ε)
  have hcenter : (T k₀ * μ k₀ / Z) * (blockEst K k₀ - θ) ^ 2 ≤ 1 / ((K : ℝ) + 2) ^ 2 := by
    have h1 : |blockEst K k₀ - θ| ≤ 1 / ((K : ℝ) + 2) := by
      rw [blockEst_def]; dsimp only [k₀]; rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) < 1 / ((K : ℝ) + 2) by positivity]
    have hsq : (blockEst K k₀ - θ) ^ 2 ≤ (1 / ((K : ℝ) + 2)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc (T k₀ * μ k₀ / Z) * (blockEst K k₀ - θ) ^ 2
        ≤ 1 * (1 / ((K : ℝ) + 2)) ^ 2 :=
          mul_le_mul (hw_le_one k₀) hsq (sq_nonneg _) zero_le_one
      _ = 1 / ((K : ℝ) + 2) ^ 2 := by field_simp [hMpos.ne']
  have hk1_lo : θ ≤ blockLowParam K k₁ := by
    refine hθ_hi.trans ?_
    rw [blockLowParam_def]; dsimp only [k₁]; rw [div_le_div_iff₀ hMpos hMpos]; push_cast; nlinarith
  have hdrift_r : ∀ m : Fin K, k₀.val < m.val →
      blockRightProb K ε θ m ≤ ε ∧ 1 - ε ≤ blockLeftProb K ε θ m := by
    intro m hm
    have hm_lo : θ ≤ blockLowParam K m := by
      refine hθ_hi.trans ?_
      rw [blockLowParam_def, div_le_div_iff₀ hMpos hMpos]
      have : (1 : ℝ) ≤ (m.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m.val]
      nlinarith
    have hd := block_drift_left hK hε₀ hε₁ m hθ₀ hm_lo
    exact ⟨hd.1.le, hd.2.le⟩
  have hdecay_r := sampledChainStat_decay_right hK hε₀ hε₁
    (blockRightProb_pos hK hε₀ hε₁ hθ₀ hθ₁)
    (blockLeftProb_pos hK hε₀ hε₁ hθ₀ hθ₁)
    hdrift_r
  have hright_sum : (∑ j ∈ Finset.univ.erase k₀,
      (T j * μ j / Z) * (blockEst K j - θ) ^ 2) ≤
      (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
        ∑ i ∈ Finset.range (K - 1), r ^ i * ((i : ℝ) + 2) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.univ.erase k₀, (T j * μ j / Z) * (blockEst K j - θ) ^ 2
        ≤ ∑ j ∈ Finset.univ.erase k₀,
            (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
              (r ^ (j.val - 1) * (((j.val - 1 : ℕ) : ℝ) + 2) ^ 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj0 : j.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
          set i := j.val - 1
          have hj_eq : j = ⟨k₀.val + (i + 1), by dsimp [k₀, i]; omega⟩ :=
            Fin.ext (by dsimp [k₀, i]; omega)
          have hT_le : T j ≤ (1 / (1 - ε)) * T k₁ := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀' h1ε]
            exact blockExpectedHoldTime_ge_left hK hε₀ hε₁ (by dsimp [k₁]; omega) hθ₀ hk1_lo
          have hμ_le : μ j ≤ μ k₁ * r ^ i := by
            have hd := hdecay_r (i + 1) (by omega) (by dsimp [k₀, i]; omega)
            have hsub : i + 1 - 1 = i := Nat.add_sub_cancel i 1
            rw [← hj_eq, hsub] at hd; exact hd
          have hdist_le : (blockEst K j - θ) ^ 2 ≤ (((i : ℝ) + 2) / ((K : ℝ) + 2)) ^ 2 := by
            have hlo : 0 ≤ blockEst K j - θ := by
              have : 1 / ((K : ℝ) + 2) ≤ blockEst K j := by
                rw [blockEst_def, div_le_div_iff₀ hMpos hMpos]
                have : (1 : ℝ) ≤ (j.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
                nlinarith
              linarith
            have hhi : blockEst K j - θ ≤ ((i : ℝ) + 2) / ((K : ℝ) + 2) := by
              have hi_cast : (i : ℝ) = (j.val : ℝ) - 1 := by
                dsimp [i]; rw [Nat.cast_sub (by omega), Nat.cast_one]
              have hnum : (j.val : ℝ) - 1 + 2 = (j.val : ℝ) + 1 := by ring
              rw [blockEst_def, hi_cast, hnum]; linarith
            exact pow_le_pow_left₀ hlo hhi 2
          calc (T j * μ j / Z) * (blockEst K j - θ) ^ 2
              ≤ (((1 / (1 - ε)) * T k₁) * (μ k₁ * r ^ i) / Z) *
                  (((i : ℝ) + 2) / ((K : ℝ) + 2)) ^ 2 :=
                mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hT_le hμ_le (hμ_pos j).le
                  (mul_nonneg (one_div_nonneg.mpr h1ε.le) (hT_pos k₁).le)) hZ_pos.le)
                  hdist_le (sq_nonneg _)
                  (div_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr h1ε.le) (hT_pos k₁).le)
                    (mul_nonneg (hμ_pos k₁).le (pow_nonneg hr0 i))) hZ_pos.le)
            _ = (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (T k₁ * μ k₁ / Z) *
                  (r ^ i * ((i : ℝ) + 2) ^ 2) := by field_simp
            _ ≤ (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * 1 * (r ^ i * ((i : ℝ) + 2) ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hw_le_one k₁) (by positivity)) (by positivity)
            _ = (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (r ^ i * ((i : ℝ) + 2) ^ 2) := by ring
      _ = ∑ i ∈ Finset.range (K - 1),
            (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (r ^ i * ((i : ℝ) + 2) ^ 2) := by
          refine Finset.sum_bij (fun (j : Fin K) _ ↦ j.val - 1) ?_ ?_ ?_ ?_
          · intro j hj; have hne : j.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
            have hjK := j.isLt; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            have ha' : a.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp ha).1
            have hb' : b.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hb).1
            ext; omega
          · intro i hi; have hiK : i < K - 1 := Finset.mem_range.mp hi
            exact ⟨⟨i + 1, by omega⟩,
              Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, k₀], Finset.mem_univ _⟩, by dsimp⟩
          · intro _ _; rfl
  have hgeom_val : (1 / (1 - ε)) * ((r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3) =
      ε / (1 - 2 * ε) ^ 3 + 4 * (1 - ε) / (1 - 2 * ε) ^ 2 :=
    geom_sum_eq_series_const h1ε.ne' h12ε.ne'
  have hseries := sum_geom_mul_sq_le hr0 hr1 (K - 1)
  set S := ε / (1 - 2 * ε) ^ 3 + 4 * (1 - ε) / (1 - 2 * ε) ^ 2
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hright_b : (∑ j ∈ Finset.univ.erase k₀, (T j * μ j / Z) * (blockEst K j - θ) ^ 2) ≤
      S / ((K : ℝ) + 2) ^ 2 := by
    calc _ ≤ (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
              ((r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3) :=
            hright_sum.trans (mul_le_mul_of_nonneg_left hseries (by positivity))
      _ = S / ((K : ℝ) + 2) ^ 2 := by
          rw [mul_right_comm, hgeom_val]; ring
  have hconst_le : 1 / ((K : ℝ) + 2) ^ 2 + S / ((K : ℝ) + 2) ^ 2 ≤
      nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := by
    have hnn : 0 ≤ S / ((K : ℝ) + 2) ^ 2 := by positivity
    have h1 : 1 / ((K : ℝ) + 2) ^ 2 + S / ((K : ℝ) + 2) ^ 2 ≤
        (9 / 4) * (S / ((K : ℝ) + 2) ^ 2) + 4 / ((K : ℝ) + 2) ^ 2 := by
      have : (1 : ℝ) / ((K : ℝ) + 2) ^ 2 ≤ 4 / ((K : ℝ) + 2) ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    refine h1.trans_eq ?_
    dsimp [nestedRiskConst, S]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  calc (T k₀ * μ k₀ / Z) * (blockEst K k₀ - θ) ^ 2 +
        ∑ j ∈ Finset.univ.erase k₀, (T j * μ j / Z) * (blockEst K j - θ) ^ 2
      ≤ 1 / ((K : ℝ) + 2) ^ 2 + S / ((K : ℝ) + 2) ^ 2 := by gcongr
    _ ≤ nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := hconst_le

/-- **Right boundary interval quadratic risk bound (`Appendix C`, line 657)**:
for $\frac{K + 1}{K + 2} \le \theta < 1$, $R_\theta \le \frac{C(\varepsilon)}{(K + 2)^2}$. -/
theorem asymptoticRisk_nestedProcedure_le_of_right_boundary {K : ℕ} (hK : 3 ≤ K) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) {θ : ℝ}
    (hθ_lo : ((K : ℝ) + 1) / ((K : ℝ) + 2) ≤ θ) (hθ₁ : θ < 1) :
    asymptoticRisk (nestedProcedure hK hε₀ hε₁) θ ≤
      nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := by
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hθ₀ : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lo
  rw [asymptoticRisk_nestedProcedure_eq hK hε₀ hε₁ hθ₀ hθ₁]
  let T := fun j : Fin K ↦ blockExpectedHoldTime K ε j θ
  let μ := sampledChainStat K (blockRightProb K ε θ) (blockLeftProb K ε θ)
  let Z := ∑ j : Fin K, T j * μ j
  let kL : Fin K := ⟨K - 1, by omega⟩
  let kL1 : Fin K := ⟨K - 2, by omega⟩
  obtain ⟨hT_pos, hμ_pos, hZ_pos, hw_le_one⟩ := nested_weight_bounds hK hε₀ hε₁ hθ₀ hθ₁
  obtain ⟨h1ε, h12ε, hr0, hr1⟩ := eps_ratio_bounds hε₀ hε₁
  set r : ℝ := ε / (1 - ε)
  have hkL_est : blockEst K kL = (K : ℝ) / ((K : ℝ) + 2) := by
    rw [blockEst_def]; dsimp only [kL]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hcenter : (T kL * μ kL / Z) * (blockEst K kL - θ) ^ 2 ≤ 4 / ((K : ℝ) + 2) ^ 2 := by
    have h1 : |blockEst K kL - θ| ≤ 2 / ((K : ℝ) + 2) := by
      rw [hkL_est, abs_le]
      have hhi1 : θ ≤ 1 := hθ₁.le
      have h3 : ((K : ℝ) + 1) / ((K : ℝ) + 2) - (K : ℝ) / ((K : ℝ) + 2) =
          1 / ((K : ℝ) + 2) := by field_simp [hMpos.ne']; ring
      have hneg2 : (K : ℝ) / ((K : ℝ) + 2) - 1 = -(2 / ((K : ℝ) + 2)) := by
        field_simp [hMpos.ne']; ring
      refine ⟨?_, by linarith [hθ_lo, h3, show (0 : ℝ) < 1 / ((K : ℝ) + 2) by positivity]⟩
      calc -(2 / ((K : ℝ) + 2)) = (K : ℝ) / ((K : ℝ) + 2) - 1 := hneg2.symm
        _ ≤ (K : ℝ) / ((K : ℝ) + 2) - θ := sub_le_sub_left hhi1 _
    have hsq : (blockEst K kL - θ) ^ 2 ≤ (2 / ((K : ℝ) + 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc (T kL * μ kL / Z) * (blockEst K kL - θ) ^ 2
        ≤ 1 * (2 / ((K : ℝ) + 2)) ^ 2 :=
          mul_le_mul (hw_le_one kL) hsq (sq_nonneg _) zero_le_one
      _ = 4 / ((K : ℝ) + 2) ^ 2 := by field_simp [hMpos.ne']; ring
  have hkL1_hi : blockHighParam K kL1 ≤ θ := by
    rw [blockHighParam_def]; dsimp only [kL1]
    have hcast : (((K - 2 : ℕ) : ℝ) + 2) = (K : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    refine le_trans ?_ hθ_lo
    rw [div_le_div_iff₀ hMpos hMpos]; nlinarith
  have hdrift_l : ∀ m : Fin K, m.val < kL.val →
      blockLeftProb K ε θ m ≤ ε ∧ 1 - ε ≤ blockRightProb K ε θ m := by
    intro m hm
    have hm_hi : blockHighParam K m ≤ θ := by
      refine le_trans ?_ hθ_lo
      rw [blockHighParam_def, div_le_div_iff₀ hMpos hMpos]
      have : ((m.val + 2 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by dsimp [kL] at hm; omega)
      push_cast at this; nlinarith
    have hd := block_drift_right hK hε₀ hε₁ m hm_hi hθ₁
    exact ⟨hd.1.le, hd.2.le⟩
  have hdecay_l := sampledChainStat_decay_left hK hε₀ hε₁
    (blockRightProb_pos hK hε₀ hε₁ hθ₀ hθ₁)
    (blockLeftProb_pos hK hε₀ hε₁ hθ₀ hθ₁)
    hdrift_l
  have hleft_sum : (∑ j ∈ Finset.univ.erase kL,
      (T j * μ j / Z) * (blockEst K j - θ) ^ 2) ≤
      (9 / 4) * (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
        ∑ i ∈ Finset.range (K - 1), r ^ i * ((i : ℝ) + 2) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.univ.erase kL, (T j * μ j / Z) * (blockEst K j - θ) ^ 2
        ≤ ∑ j ∈ Finset.univ.erase kL,
            (9 / 4) * (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
              (r ^ (K - 2 - j.val) * (((K - 2 - j.val : ℕ) : ℝ) + 2) ^ 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hne : j.val ≠ K - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hjK := j.isLt
          set i := K - 2 - j.val
          have hj_eq : j = ⟨kL.val - (i + 1), by dsimp [kL, i]; omega⟩ :=
            Fin.ext (by dsimp [kL, i]; omega)
          have hT_le : T j ≤ (1 / (1 - ε)) * T kL1 := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀' h1ε]
            exact blockExpectedHoldTime_ge_right hK hε₀ hε₁ (by dsimp [kL1]; omega) hkL1_hi hθ₁
          have hμ_le : μ j ≤ μ kL1 * r ^ i := by
            have hd := hdecay_l (i + 1) (by omega) (by dsimp [kL, i]; omega)
            have hkm : (⟨kL.val - 1, by dsimp [kL]; omega⟩ : Fin K) = kL1 :=
              Fin.ext (by dsimp [kL, kL1]; omega)
            rw [← hj_eq, Nat.add_sub_cancel, hkm] at hd; exact hd
          have hdist_le : (blockEst K j - θ) ^ 2 ≤
              (9 / 4) * (((i : ℝ) + 2) / ((K : ℝ) + 2)) ^ 2 := by
            have hlo : 0 ≤ θ - blockEst K j := by
              have : blockEst K j ≤ ((K : ℝ) + 1) / ((K : ℝ) + 2) := by
                rw [blockEst_def, div_le_div_iff₀ hMpos hMpos]
                have : (j.val : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hjK.le; nlinarith
              linarith
            have hhi : θ - blockEst K j ≤ ((i : ℝ) + 3) / ((K : ℝ) + 2) := by
              have hi_cast : (i : ℝ) = (K : ℝ) - 2 - (j.val : ℝ) := by
                dsimp [i]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]
              have h1 : θ ≤ 1 := hθ₁.le
              have hdecomp : (((K : ℝ) - 2 - (j.val : ℝ)) + 3) / ((K : ℝ) + 2) =
                  1 - ((j.val : ℝ) + 1) / ((K : ℝ) + 2) := by
                field_simp [hMpos.ne']; ring
              rw [blockEst_def, hi_cast, hdecomp]; linarith
            have hsq3 : (((i : ℝ) + 3) / ((K : ℝ) + 2)) ^ 2 ≤
                (9 / 4) * (((i : ℝ) + 2) / ((K : ℝ) + 2)) ^ 2 := by
              rw [div_pow, div_pow, ← mul_div_assoc]
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
              nlinarith
            rw [show (blockEst K j - θ) ^ 2 = (θ - blockEst K j) ^ 2 by ring]
            exact (pow_le_pow_left₀ hlo hhi 2).trans hsq3
          calc (T j * μ j / Z) * (blockEst K j - θ) ^ 2
              ≤ (((1 / (1 - ε)) * T kL1) * (μ kL1 * r ^ i) / Z) *
                  ((9 / 4) * (((i : ℝ) + 2) / ((K : ℝ) + 2)) ^ 2) :=
                mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hT_le hμ_le (hμ_pos j).le
                  (mul_nonneg (one_div_nonneg.mpr h1ε.le) (hT_pos kL1).le)) hZ_pos.le)
                  hdist_le (sq_nonneg _)
                  (div_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr h1ε.le) (hT_pos kL1).le)
                    (mul_nonneg (hμ_pos kL1).le (pow_nonneg hr0 i))) hZ_pos.le)
            _ = (9 / 4) * (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (T kL1 * μ kL1 / Z) *
                  (r ^ i * ((i : ℝ) + 2) ^ 2) := by field_simp
            _ ≤ (9 / 4) * (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * 1 *
                  (r ^ i * ((i : ℝ) + 2) ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hw_le_one kL1) (by positivity)) (by positivity)
            _ = (9 / 4) * (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
                  (r ^ i * ((i : ℝ) + 2) ^ 2) := by ring
      _ = ∑ i ∈ Finset.range (K - 1),
            (9 / 4) * (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) * (r ^ i * ((i : ℝ) + 2) ^ 2) := by
          refine Finset.sum_bij (fun (j : Fin K) _ ↦ K - 2 - j.val) ?_ ?_ ?_ ?_
          · intro j hj; have hne : j ≠ kL := (Finset.mem_erase.mp hj).1
            have hjK := j.isLt; have hval : j.val ≠ K - 1 := fun h ↦ hne (Fin.ext h)
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            have ha' : a.val ≠ K - 1 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
            have hb' : b.val ≠ K - 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
            have haK := a.isLt; have hbK := b.isLt; ext; omega
          · intro i hi; have hiK : i < K - 1 := Finset.mem_range.mp hi
            exact ⟨⟨K - 2 - i, by omega⟩,
              Finset.mem_erase.mpr
                ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [kL] at this; omega,
                 Finset.mem_univ _⟩, by dsimp; omega⟩
          · intro _ _; rfl
  have hgeom_val : (1 / (1 - ε)) * ((r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3) =
      ε / (1 - 2 * ε) ^ 3 + 4 * (1 - ε) / (1 - 2 * ε) ^ 2 :=
    geom_sum_eq_series_const h1ε.ne' h12ε.ne'
  have hseries := sum_geom_mul_sq_le hr0 hr1 (K - 1)
  set S := ε / (1 - 2 * ε) ^ 3 + 4 * (1 - ε) / (1 - 2 * ε) ^ 2
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hleft_b : (∑ j ∈ Finset.univ.erase kL, (T j * μ j / Z) * (blockEst K j - θ) ^ 2) ≤
      (9 / 4) * (S / ((K : ℝ) + 2) ^ 2) := by
    calc _ ≤ (9 / 4) * (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
              ((r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3) :=
            hleft_sum.trans (mul_le_mul_of_nonneg_left hseries (by positivity))
      _ = (9 / 4) * (S / ((K : ℝ) + 2) ^ 2) := by
          have h1 : (9 / 4) * (1 / (1 - ε)) * (1 / ((K : ℝ) + 2) ^ 2) *
              ((r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3) =
              (9 / 4) * (1 / ((K : ℝ) + 2) ^ 2) *
                ((1 / (1 - ε)) * ((r * (1 + r) + 4 * (1 - r)) / (1 - r) ^ 3)) := by ring
          rw [h1, hgeom_val]; ring
  have hconst_eq : 4 / ((K : ℝ) + 2) ^ 2 + (9 / 4) * (S / ((K : ℝ) + 2) ^ 2) =
      nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := by
    dsimp [nestedRiskConst]; rw [add_div, mul_div_assoc]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kL)]
  calc (T kL * μ kL / Z) * (blockEst K kL - θ) ^ 2 +
        ∑ j ∈ Finset.univ.erase kL, (T j * μ j / Z) * (blockEst K j - θ) ^ 2
      ≤ 4 / ((K : ℝ) + 2) ^ 2 + (9 / 4) * (S / ((K : ℝ) + 2) ^ 2) := by gcongr
    _ = nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := hconst_eq

end Papers.arxiv_2206_09390
