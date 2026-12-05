module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo A. Carrasco, Diego Fuentes, Eduardo
   Moreno, "Approximation algorithm for resource-constrained project scheduling problems with
   net present value objective", arXiv:2209.02029, https://arxiv.org/abs/2209.02029. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02029.AlgorithmSort

/-!
# Performance Guarantee, Negative-Revenue Inapproximability, Gap, and Pruning

Formalization of Theorem 1, the negative-revenue remark, discount-rate
granularity invariance, Section 5.2 optimality gap (`\eqref{eq:defGap}`), and Section 5.3
earliest-completion horizon pruning from Carrasco, Fuentes, and Moreno
(`main_arXiv.tex`, `arXiv:2209.02029`, lines 301–369, 399–401,
and 450):

1. **Repaired Approximation Guarantee (`\label{thm:main}`, lines 303–345)**:
   `iInf_gamma_eq_last`, `algSort_approx_of_completion_bound`,
   `algSort_approx_optimal_of_completion_bound`, and `algSort_approx_two_eps`.
2. **Negative-Revenue Inapproximability (Section 4 Remark, lines 347–354)**:
   `aggAllStartNPV`, `aggAllEndNPV`, `negRevTemplateInst`, `negRevTemplate_props`, and
   `no_approx_guarantee_neg_revenue`.
3. **Time-granularity invariance, `\eqref{eq:defGap}`, and horizon pruning (lines 357, 400, 450)**:
   `gammaPaper`, `discountFactor_granularity_invariant`, `gammaPaper_granularity_invariant`,
   `optimalityGap`, `origNPV_ge_inv_one_add_optimalityGap`, `earliestCompletion`, and
   `eq_bot_of_horizon_lt_earliestCompletion`.

## Main declarations

- `Papers.arxiv_2209_02029.iInf_gamma_eq_last`,
  `Papers.arxiv_2209_02029.algSort_approx_of_completion_bound`,
  `Papers.arxiv_2209_02029.algSort_approx_optimal_of_completion_bound`,
  `Papers.arxiv_2209_02029.algSort_approx_two_eps`.
- `Papers.arxiv_2209_02029.aggAllStartNPV`, `Papers.arxiv_2209_02029.aggAllEndNPV`,
  `Papers.arxiv_2209_02029.negRevTemplateInst`,
  `Papers.arxiv_2209_02029.negRevTemplateInst_isAcyclic`,
  `Papers.arxiv_2209_02029.negRevTemplate_props`,
  `Papers.arxiv_2209_02029.no_approx_guarantee_neg_revenue`.
- `Papers.arxiv_2209_02029.gammaPaper`,
  `Papers.arxiv_2209_02029.discountFactor_granularity_invariant`,
  `Papers.arxiv_2209_02029.gammaPaper_granularity_invariant`,
  `Papers.arxiv_2209_02029.optimalityGap`, `Papers.arxiv_2209_02029.optimalityGap_nonneg`,
  `Papers.arxiv_2209_02029.one_add_optimalityGap`,
  `Papers.arxiv_2209_02029.origNPV_ge_inv_one_add_optimalityGap`,
  `Papers.arxiv_2209_02029.earliestCompletion`,
  `Papers.arxiv_2209_02029.procTime_le_earliestCompletion`,
  `Papers.arxiv_2209_02029.earliestCompletion_le_of_isScheduleFeasible`,
  `Papers.arxiv_2209_02029.eq_bot_of_horizon_lt_earliestCompletion`,
  `Papers.arxiv_2209_02029.eq_zero_of_horizon_lt_earliestCompletion`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`):
  - Section 4 (`\label{sec:algo}`, lines 301–369): `\label{thm:main}`, Remark (lines 347–354),
    and discount-factor granularity invariance (line 357).
  - Section 5.2 (line 400): `\eqref{eq:defGap}`.
  - Section 5.3 (line 450): earliest-completion horizon pruning.

## Formalization Notes

- **Section 4, Theorem 1 (`\label{thm:main}`, lines 303–345)**: Horizon feasibility `C_j \le T`,
  line 320's completion bound `C_j \le \tau_s \frac{1 + 2\epsilon}{1 + \epsilon}`, the unqualified
  approximation inequality `\mathrm{ALG} \ge \gamma \cdot \mathrm{OPT}`, and line 343's
  substitution `\tau_{T_I} = T` do not hold unconditionally (compiling counterexamples are proved
  in `TheoremOneCounterexamples.lean`). Under explicit completion-time bounds
  `C_j \le \alpha \tau_s`, `algSort_approx_optimal_of_completion_bound` proves the sharp ratio
  `(1+r)^{-\tau_{T_I}(\alpha - 1/(1+\epsilon))}`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

/-! ### 1. Repaired Approximation Theorem (`\label{thm:main}`, lines 303–345) -/

section ApproximationTheorem
variable {J K : Type*} [Fintype J] [DecidableEq J]

private lemma unique_one_of_Icc_sum_le_one {T : ℕ} {f : ℕ → ℝ}
    (hbin : ∀ t : ℕ, Optimization.IsBinary (f t)) (hsum : ∑ t ∈ Finset.Icc 0 T, f t ≤ 1)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) (hf₁ : f t₁ = 1) (hf₂ : f t₂ = 1) : t₁ = t₂ := by
  by_contra hne
  have hsub : ({t₁, t₂} : Finset ℕ) ⊆ Finset.Icc 0 T := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, ht₁⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_singleton.mp hu') ▸ ht₂⟩
  have hsum2 : (2 : ℝ) ≤ ∑ t ∈ Finset.Icc 0 T, f t := by
    calc (2 : ℝ) = f t₁ + f t₂ := by rw [hf₁, hf₂]; norm_num
      _ = ∑ t ∈ ({t₁, t₂} : Finset ℕ), f t := (Finset.sum_pair hne).symm
      _ ≤ ∑ t ∈ Finset.Icc 0 T, f t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ (hbin u).nonneg
  linarith

private lemma tau_div_le_intervalStart {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    tau ε s / (1 + ε) ≤ intervalStart ε s := by
  rcases s with _ | s
  · rw [intervalStart_zero, tau_zero]; exact div_le_self zero_le_one (by linarith)
  · rw [intervalStart_succ, tau_succ, mul_div_cancel_right₀ _ (by linarith : 1 + ε ≠ 0)]

/-- Worst-case discount-ratio minimization across `s ∈ 0 .. T_I` (lines 331–342): for `0 < ε`,
`0 ≤ r`, and `1 / (1 + ε) ≤ α`, every `s ∈ 0 .. T_I` satisfies
`(1 + r) ^ (-(tau ε T_I * (α - 1 / (1 + ε)))) ≤ (1 + r) ^ (tau ε s * (1 / (1 + ε) - α))`,
with equality at `s = T_I`. -/
theorem iInf_gamma_eq_last {r ε α : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hα : 1 / (1 + ε) ≤ α)
    (T : ℕ) :
    (∀ s ∈ Finset.Icc 0 (aggHorizon ε T),
      (1 + r) ^ (-(tau ε (aggHorizon ε T) * (α - 1 / (1 + ε)))) ≤
        (1 + r) ^ (tau ε s * (1 / (1 + ε) - α))) ∧
    (1 + r) ^ (-(tau ε (aggHorizon ε T) * (α - 1 / (1 + ε)))) =
      (1 + r) ^ (tau ε (aggHorizon ε T) * (1 / (1 + ε) - α)) := by
  have heq : -(tau ε (aggHorizon ε T) * (α - 1 / (1 + ε))) =
      tau ε (aggHorizon ε T) * (1 / (1 + ε) - α) := by ring
  refine ⟨fun s hs ↦ ?_, by rw [heq]⟩
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have htau := (tau_le_tau_iff hε).mpr (Finset.mem_Icc.mp hs).2
  have hmul := mul_le_mul_of_nonneg_right htau (sub_nonneg.mpr hα); linarith

/-- **Repaired Approximation Bound for Algorithm 1 (`\label{thm:main}` — Feasibility Form)**:
under `HasNonnegDemand`, `HasNonnegAvail`, `0 ≤ r`, `0 < ε`, `∀ j, 0 ≤ f_j`, and explicit
completion-time upper bounds `C_j ≤ α * τ_s` (`1 / (1 + ε) ≤ α`) for all scheduled jobs,
`scheduleNPV inst (algSort inst ε X σ)` achieves at least
`(1 + r) ^ (-τ_{T_I} * (α - 1 / (1 + ε))) * aggNPV inst ε X`. -/
theorem algSort_approx_of_completion_bound {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε α : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) (hr : 0 ≤ inst.discountRate)
    (hf : ∀ j : J, 0 ≤ inst.revenue j) {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ) (hα : 1 / (1 + ε) ≤ α)
    (hbound : ∀ j : J, ∀ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
      X j s = 1 → ∀ t : ℕ, algSort inst ε X σ j = ↑t → (t : ℝ) ≤ α * tau ε s) :
    (1 + inst.discountRate) ^
        (-(tau ε (aggHorizon ε inst.horizon) * (α - 1 / (1 + ε)))) * aggNPV inst ε X ≤
      scheduleNPV inst (algSort inst ε X σ) := by
  have hs := algSort_spec hε hq hR hX hσ
  let T_I := aggHorizon ε inst.horizon
  let γ := (1 + inst.discountRate) ^ (-(tau ε T_I * (α - 1 / (1 + ε))))
  have hbase_pos : 0 < 1 + inst.discountRate := by linarith
  have h1r : 1 ≤ 1 + inst.discountRate := by linarith
  change γ * aggNPV inst ε X ≤ scheduleNPV inst (algSort inst ε X σ)
  rw [aggNPV_def, scheduleNPV_def, Finset.mul_sum]; set C := algSort inst ε X σ
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases eq_or_lt_of_le (hf j) with hf0 | hf_pos
  · rw [← hf0]; cases C j <;> simp
  · simp only [hf_pos, ↓reduceIte]
    by_cases hex : ∃ s ∈ Finset.Icc 0 T_I, X j s = 1
    · obtain ⟨s, hs_mem, hXjs⟩ := hex
      obtain ⟨t, hCt, -, -⟩ := hs.2.2.1 j s hs_mem hXjs
      have huniq : ∀ u ∈ Finset.Icc 0 T_I, u ≠ s → X j u = 0 := fun u hu hne ↦
        (hX.binary j u).eq_zero_of_ne_one fun hu1 ↦ hne
          (unique_one_of_Icc_sum_le_one (hX.binary j) (hX.sum_le_one j)
            (Finset.mem_Icc.mp hu).2 (Finset.mem_Icc.mp hs_mem).2 hu1 hXjs)
      have hsum_eq : ∑ u ∈ Finset.Icc 0 T_I,
          (inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε u) * X j u =
          inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε s := by
        rw [Finset.sum_eq_single s (fun u hu hne ↦ by rw [huniq u hu hne, mul_zero])
          (fun hn ↦ (hn hs_mem).elim), hXjs, mul_one]
      rw [hsum_eq, hCt]; dsimp only
      have hpow_le : (1 + inst.discountRate) ^ t ≤ (1 + inst.discountRate) ^ (α * tau ε s) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1r (hbound j s hs_mem hXjs t hCt)
      have hstep1 : inst.revenue j / (1 + inst.discountRate) ^ (α * tau ε s) ≤
          inst.revenue j / (1 + inst.discountRate) ^ t :=
        div_le_div_of_nonneg_left hf_pos.le (pow_pos hbase_pos t) hpow_le
      have hexp_le : -(tau ε T_I * (α - 1 / (1 + ε))) ≤ intervalStart ε s - α * tau ε s := by
        have h1 := tau_div_le_intervalStart hε s
        have hmul := mul_le_mul_of_nonneg_right
          ((tau_le_tau_iff hε).mpr (Finset.mem_Icc.mp hs_mem).2) (sub_nonneg.mpr hα)
        have hdiv : tau ε s * (1 / (1 + ε)) = tau ε s / (1 + ε) := by ring
        linarith
      have hratio_le : γ * (1 + inst.discountRate) ^ (-intervalStart ε s) ≤
          (1 + inst.discountRate) ^ (-(α * tau ε s)) := by
        calc γ * (1 + inst.discountRate) ^ (-intervalStart ε s)
            = (1 + inst.discountRate) ^
                (-(tau ε T_I * (α - 1 / (1 + ε))) + (-intervalStart ε s)) :=
              (Real.rpow_add hbase_pos _ _).symm
          _ ≤ (1 + inst.discountRate) ^
                ((intervalStart ε s - α * tau ε s) + (-intervalStart ε s)) :=
              Real.rpow_le_rpow_of_exponent_le h1r (by linarith)
          _ = (1 + inst.discountRate) ^ (-(α * tau ε s)) := by ring_nf
      calc γ * (inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε s)
          = inst.revenue j * (γ * (1 + inst.discountRate) ^ (-intervalStart ε s)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hbase_pos.le]; ring
        _ ≤ inst.revenue j * (1 + inst.discountRate) ^ (-(α * tau ε s)) :=
            mul_le_mul_of_nonneg_left hratio_le hf_pos.le
        _ = inst.revenue j / (1 + inst.discountRate) ^ (α * tau ε s) := by
            rw [Real.rpow_neg hbase_pos.le, div_eq_mul_inv]
        _ ≤ inst.revenue j / (1 + inst.discountRate) ^ t := hstep1
    · have hsum0 : ∑ u ∈ Finset.Icc 0 T_I,
          (inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε u) * X j u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          rw [(hX.binary j u).eq_zero_of_ne_one fun h1 ↦ hex ⟨u, hu, h1⟩, mul_zero]
      have hbot : C j = ⊥ := not_ne_iff.mp fun hne ↦ hex ((hs.1 j).mp hne)
      rw [hsum0, hbot, mul_zero]

/-- **Repaired Theorem 1 (`\label{thm:main}` — Optimal Aggregation Form)**: under
`IsAggOptimal inst hacyc ε X*` and explicit completion bounds `C_j ≤ α * τ_s` (`1 / (1 + ε) ≤ α`),
`scheduleNPV inst (algSort inst ε X* σ)` is at least
`(1 + r) ^ (-τ_{T_I} * (α - 1 / (1 + ε))) * aggOptValue inst hacyc ε` and hence at least
`(1 + r) ^ (-τ_{T_I} * (α - 1 / (1 + ε))) * origOptValue inst`. -/
theorem algSort_approx_optimal_of_completion_bound {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε α : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) (hr : 0 ≤ inst.discountRate)
    (hf : ∀ j : J, 0 ≤ inst.revenue j) {X : J → ℕ → ℝ} (hX : IsAggOptimal inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ) (hα : 1 / (1 + ε) ≤ α)
    (hbound : ∀ j : J, ∀ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
      X j s = 1 → ∀ t : ℕ, algSort inst ε X σ j = ↑t → (t : ℝ) ≤ α * tau ε s) :
    let γ := (1 + inst.discountRate) ^ (-(tau ε (aggHorizon ε inst.horizon) * (α - 1 / (1 + ε))))
    γ * aggOptValue inst hacyc ε ≤ scheduleNPV inst (algSort inst ε X σ) ∧
      γ * origOptValue inst ≤ scheduleNPV inst (algSort inst ε X σ) := by
  dsimp only
  have h1 := algSort_approx_of_completion_bound hε hq hR hr hf hX.1 hσ hα hbound
  rw [hX.aggNPV_eq_aggOptValue] at h1
  have hγ_nn : 0 ≤ (1 + inst.discountRate) ^
      (-(tau ε (aggHorizon ε inst.horizon) * (α - 1 / (1 + ε)))) :=
    Real.rpow_nonneg (by linarith) _
  exact ⟨h1, (mul_le_mul_of_nonneg_left (origOptValue_le_aggOptValue hq hR hr hε hacyc)
    hγ_nn).trans h1⟩

/-- **Repaired Theorem 1 Specialization (`α = (1 + 2ε) / (1 + ε)`)**: proves the sharp
`(1 + r) ^ (-τ_{T_I} * 2ε / (1 + ε))` bound, the horizon-only `(1 + r) ^ (-2ε T)` bound when
`1 ≤ T`, exact equality with `(1 + r) ^ (-T * 2ε / (1 + ε))` when `τ_{T_I} = T`, and full
`IsOrigFeasible` / `origNPV` recovery when all completion times satisfy `C_j ≤ T`. -/
theorem algSort_approx_two_eps {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} (hε : 0 < ε) (hq : HasNonnegDemand inst)
    (hR : HasNonnegAvail inst) (hr : 0 ≤ inst.discountRate)
    (hf : ∀ j : J, 0 ≤ inst.revenue j) {X : J → ℕ → ℝ} (hX : IsAggOptimal inst hacyc ε X)
    {σ : List J} (hσ : IsTopologicalOrder inst.prec Finset.univ σ)
    (hbound : ∀ j : J, ∀ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
      X j s = 1 → ∀ t : ℕ, algSort inst ε X σ j = ↑t →
        (t : ℝ) ≤ ((1 + 2 * ε) / (1 + ε)) * tau ε s) :
    let C := algSort inst ε X σ
    let γ_agg := (1 + inst.discountRate) ^
      (-(tau ε (aggHorizon ε inst.horizon) * (2 * ε / (1 + ε))))
    (γ_agg * origOptValue inst ≤ scheduleNPV inst C) ∧
    (1 ≤ inst.horizon →
      (1 + inst.discountRate) ^ (-(2 * ε * (inst.horizon : ℝ))) * origOptValue inst ≤
        scheduleNPV inst C) ∧
    (tau ε (aggHorizon ε inst.horizon) = (inst.horizon : ℝ) →
      (1 + inst.discountRate) ^ (-((inst.horizon : ℝ) * (2 * ε / (1 + ε)))) * origOptValue inst ≤
        scheduleNPV inst C) ∧
    ((∀ j : J, ∀ t : ℕ, C j = ↑t → t ≤ inst.horizon) →
      IsScheduleFeasible inst inst.horizon C ∧ IsOrigFeasible inst (scheduleToBin C) ∧
        γ_agg * origOptValue inst ≤ origNPV inst (scheduleToBin C)) := by
  have h1e : (0 : ℝ) < 1 + ε := by linarith
  have hα : 1 / (1 + ε) ≤ (1 + 2 * ε) / (1 + ε) :=
    div_le_div_of_nonneg_right (by linarith) h1e.le
  have hdiff : (1 + 2 * ε) / (1 + ε) - 1 / (1 + ε) = 2 * ε / (1 + ε) := by field_simp; ring
  have hmain := (algSort_approx_optimal_of_completion_bound hε hq hR hr hf hX hσ hα hbound).2
  rw [hdiff] at hmain
  refine ⟨hmain, fun hT ↦ ?_, fun htau_eq ↦ ?_, fun hleT ↦ ?_⟩
  · have hopt_nn : 0 ≤ origOptValue inst := origOptValueAt_nonneg inst inst.horizon hR
    have hexp : -(2 * ε * (inst.horizon : ℝ)) ≤
        -(tau ε (aggHorizon ε inst.horizon) * (2 * ε / (1 + ε))) := by
      have heq : 2 * ε * (inst.horizon : ℝ) =
          ((1 + ε) * (inst.horizon : ℝ)) * (2 * ε / (1 + ε)) := by field_simp
      rw [heq]; exact neg_le_neg (mul_le_mul_of_nonneg_right (tau_aggHorizon_le hε hT)
        (div_nonneg (by linarith) h1e.le))
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp)
      hopt_nn).trans hmain
  · rwa [← htau_eq]
  · have hfeas := isScheduleFeasible_algSort_of_le hε hq hR hX.1 hσ hleT
    have heq := origNPVAt_scheduleToBin_of_feasible hfeas
    refine ⟨hfeas, isOrigFeasibleAt_scheduleToBin_iff.mpr hfeas, ?_⟩
    change _ ≤ origNPVAt inst inst.horizon (scheduleToBin (algSort inst ε X σ))
    rw [heq]; exact hmain

end ApproximationTheorem

/-! ### 2. Negative-Revenue Inapproximability (Section 4 Remark, lines 347–354) -/

section NegativeRevenueRemark

/-- Alternative aggregated NPV assigning all jobs' revenues to interval start `intervalStart ε s`
(Remark, line 353). -/
noncomputable def aggAllStartNPV {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (ε : ℝ) (X : J → ℕ → ℝ) : ℝ :=
  ∑ j : J, ∑ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
    (inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε s) * X j s

lemma aggAllStartNPV_def {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (ε : ℝ) (X : J → ℕ → ℝ) : aggAllStartNPV inst ε X =
      ∑ j : J, ∑ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
        (inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε s) * X j s := rfl

/-- Alternative aggregated NPV assigning all jobs' revenues to interval end `tau ε s`
(Remark, line 353). -/
noncomputable def aggAllEndNPV {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (ε : ℝ) (X : J → ℕ → ℝ) : ℝ :=
  ∑ j : J, ∑ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
    (inst.revenue j / (1 + inst.discountRate) ^ tau ε s) * X j s

lemma aggAllEndNPV_def {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (ε : ℝ) (X : J → ℕ → ℝ) : aggAllEndNPV inst ε X =
      ∑ j : J, ∑ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
        (inst.revenue j / (1 + inst.discountRate) ^ tau ε s) * X j s := rfl

/-- Parametric two-job, one-resource negative-revenue instance (`1 → 0`, `T = p₀ + 1`,
`f = (-1, f₁)`, `p = (p₀, 1)`, zero resource demands, `avail = 1`, rate `r`). -/
def negRevTemplateInst (r f₁ : ℝ) (p₀ : ℕ) : ProjectInstance (Fin 2) (Fin 1) :=
  ⟨p₀ + 1, fun j ↦ if j = 0 then -1 else f₁, fun j ↦ if j = 0 then p₀ else 1,
    fun _ _ ↦ 0, fun _ _ ↦ 1, ⟨fun j k ↦ j = 1 ∧ k = 0⟩, r⟩

lemma negRevTemplateInst_def (r f₁ : ℝ) (p₀ : ℕ) : negRevTemplateInst r f₁ p₀ =
    ⟨p₀ + 1, fun j ↦ if j = 0 then -1 else f₁, fun j ↦ if j = 0 then p₀ else 1,
      fun _ _ ↦ 0, fun _ _ ↦ 1, ⟨fun j k ↦ j = 1 ∧ k = 0⟩, r⟩ := rfl

/-- Acyclicity of `negRevTemplateInst`'s precedence digraph `1 → 0`. -/
theorem negRevTemplateInst_isAcyclic (r f₁ : ℝ) (p₀ : ℕ) :
    (negRevTemplateInst r f₁ p₀).prec.IsAcyclic :=
  Digraph.isAcyclic_reverse_iff.mp (Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ ⟨h1, h0⟩ ↦ by subst h1 h0; decide⟩)

private lemma fin2_topOrder_eq {σ : List (Fin 2)}
    (hσ : IsTopologicalOrder ⟨fun j k : Fin 2 ↦ j = 1 ∧ k = 0⟩ Finset.univ σ) : σ = [0, 1] := by
  have hlen : σ.length = 2 := by
    simpa using (List.perm_of_nodup_nodup_toFinset_eq hσ.1 Finset.univ.nodup_toList
      (by ext x; simp [hσ.2.1])).length_eq
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hlen
  have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hσ.1).1 (List.mem_singleton.mpr h)
  have hidx := hσ.2.2 (Finset.mem_univ 1) (Finset.mem_univ 0) ⟨rfl, rfl⟩
  fin_cases a <;> fin_cases b <;>
    first | exact (hab rfl).elim | rfl | simp [List.idxOf_cons_self] at hidx

/-- Parametric properties of `negRevTemplateInst r f₁ p₀` when `1 < f₁ < 1 + r` and
`τ_{s-1} < p₀`, `p₀ + 1 ≤ τ_s` (`1 ≤ s`): `origOptValue = 0`, `0 < aggOptValue`, and every
optimal aggregated solution makes `algSort` produce a feasible schedule with negative NPV. -/
theorem negRevTemplate_props {ε r f₁ : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hf₁_gt : 1 < f₁) (hf₁_lt : f₁ < 1 + r) {s p₀ : ℕ}
    (hs1 : 1 ≤ s) (hp₀_gt : tau ε (s - 1) < (p₀ : ℝ)) (hp₀_ub : (p₀ : ℝ) + 1 ≤ tau ε s) :
    let inst := negRevTemplateInst r f₁ p₀
    let hacyc := negRevTemplateInst_isAcyclic r f₁ p₀
    HasPosProcTime inst ∧ HasNonnegDemand inst ∧ HasNonnegAvail inst ∧
    0 < inst.discountRate ∧ origOptValue inst = 0 ∧ 0 < aggOptValue inst hacyc ε ∧
    (∀ X : Fin 2 → ℕ → ℝ, IsAggOptimal inst hacyc ε X →
      0 < aggNPV inst ε X ∧ 0 < aggAllStartNPV inst ε X ∧ 0 < aggAllEndNPV inst ε X ∧
      ∀ σ : List (Fin 2), IsTopologicalOrder inst.prec Finset.univ σ →
        IsScheduleFeasible inst inst.horizon (algSort inst ε X σ) ∧
        scheduleNPV inst (algSort inst ε X σ) < 0) := by
  intro inst hacyc
  have hp₀_ge1 : 1 ≤ p₀ := Nat.cast_le.mp
    (by simpa using (one_le_tau hε.le (s - 1)).trans hp₀_gt.le : ((1 : ℕ) : ℝ) ≤ (p₀ : ℝ))
  have hhp : HasPosProcTime inst := fun j ↦ by
    fin_cases j <;> dsimp [inst, negRevTemplateInst] <;> omega
  have hhq : HasNonnegDemand inst := fun _ _ ↦ le_rfl
  have hhR : HasNonnegAvail inst := fun _ _ ↦ zero_le_one
  have hr0 : inst.revenue 0 = -1 := by simp [inst, negRevTemplateInst]
  have hr1 : inst.revenue 1 = f₁ := by simp [inst, negRevTemplateInst]
  have hdr : inst.discountRate = r := rfl
  have h1r_gt : 1 < 1 + r := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have hf1_pos : (0 : ℝ) < f₁ := by linarith
  have hneg_sched : ∀ C : Fin 2 → WithBot ℕ, IsScheduleFeasible inst inst.horizon C →
      (C 0 = ⊥ ∧ C 1 = ⊥ ∧ scheduleNPV inst C = 0) ∨ scheduleNPV inst C < 0 := by
    intro C hC; cases hC1 : C 1 with
    | bot => cases hC0 : C 0 with
      | bot => exact .inl ⟨rfl, rfl, by rw [scheduleNPV_def, Fin.sum_univ_two, hC0, hC1]; simp⟩
      | coe t0 =>
        refine .inr ?_; rw [scheduleNPV_def, Fin.sum_univ_two, hC0, hC1]
        simp only [hr0, hdr, add_zero]
        exact div_neg_of_neg_of_pos (by norm_num) (pow_pos h1r_pos t0)
    | coe t1 =>
      obtain ⟨t0, hC0, ht0_le⟩ := hC.prec_le hC1 ⟨rfl, rfl⟩
      have hle_t : t0 + 1 ≤ t1 := by simpa [inst, negRevTemplateInst] using ht0_le
      refine .inr ?_; rw [scheduleNPV_def, Fin.sum_univ_two, hC0, hC1]
      simp only [Nat.cast_id, hr0, hr1, hdr]
      have hdiv_le : f₁ / (1 + r) ^ t1 ≤ f₁ / (1 + r) ^ (t0 + 1) :=
        div_le_div_of_nonneg_left hf1_pos.le (pow_pos h1r_pos _)
          (pow_le_pow_right₀ h1r_gt.le hle_t)
      have hpos_p : (0 : ℝ) < (1 + r) ^ t0 := pow_pos h1r_pos t0
      have hsum_neg : (-1 : ℝ) / (1 + r) ^ t0 + f₁ / (1 + r) ^ (t0 + 1) < 0 := by
        rw [pow_succ, show (-1 : ℝ) / (1 + r) ^ t0 + f₁ / ((1 + r) ^ t0 * (1 + r)) =
            (f₁ - (1 + r)) / ((1 + r) ^ t0 * (1 + r)) by field_simp; ring]
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos hpos_p h1r_pos)
      linarith
  have horig_zero : origOptValue inst = 0 := by
    obtain ⟨x, hx_opt⟩ := exists_isOrigOptimalAt inst inst.horizon hhR
    change origOptValueAt inst inst.horizon = 0; rw [← hx_opt.origNPVAt_eq_origOptValueAt]
    have hle0 : origNPVAt inst inst.horizon x ≤ 0 := by
      rw [← scheduleNPV_binToSchedule hx_opt.1]
      rcases hneg_sched _ (isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt hx_opt.1) with
        ⟨_, _, heq⟩ | hlt <;> linarith
    exact le_antisymm hle0 ((origNPVAt_zero inst inst.horizon).symm.trans_le
      (hx_opt.2 _ (zero_isOrigFeasibleAt inst inst.horizon hhR)))
  have hinterval_eq : ∀ x : ℝ, tau ε (s - 1) < x → x ≤ tau ε s → intervalIdx ε x = s :=
    fun x hgt hle ↦ le_antisymm ((intervalIdx_le_iff_le_tau hε).mpr hle)
      (le_trans (Nat.le_of_eq (Nat.sub_add_cancel hs1).symm)
        (Nat.succ_le_of_lt ((lt_intervalIdx_iff_tau_lt hε).mpr hgt)))
  have hTI : aggHorizon ε inst.horizon = s :=
    hinterval_eq ((p₀ + 1 : ℕ) : ℝ) (by push_cast; linarith) (by push_cast; exact hp₀_ub)
  have hidx_p0 : intervalIdx ε (p₀ : ℝ) = s := hinterval_eq (p₀ : ℝ) hp₀_gt (by linarith)
  have hΔ : longestPathDuration inst.prec hacyc inst.procTime 1 0 = 1 := by
    obtain ⟨m, ⟨_, rfl⟩, -, heq⟩ := exists_adj_longestPathDuration_eq_add hacyc inst.procTime
      (TransGen.single ⟨rfl, rfl⟩)
    rw [longestPathDuration_self, Nat.add_zero] at heq; exact heq
  have hidx_prec : intervalIdx ε (tau ε s - 1) = s :=
    hinterval_eq (tau ε s - 1) (by linarith) (by linarith)
  let Xstar : Fin 2 → ℕ → ℝ := fun _ t ↦ if t = s then 1 else 0
  have hs_mem : s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon) :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, hTI ▸ le_rfl⟩
  have hXstar_feas : IsAggFeasible inst hacyc ε Xstar := by
    rw [isAggFeasible_iff]
    refine ⟨fun _ t ↦ Optimization.isBinary_ite (t = s),
      fun _ t ht ↦ by rw [hTI] at ht; simp [Xstar, show t ≠ s by omega],
      fun j t ht ↦ by
        fin_cases j <;> simp only at ht ⊢
        · have ht' : t < intervalIdx ε (p₀ : ℝ) := ht
          rw [hidx_p0] at ht'; simp [Xstar, show t ≠ s by omega]
        · have hp1 : intervalIdx ε ((1 : ℕ) : ℝ) = 0 :=
            (intervalIdx_eq_zero_iff hε).mpr (by norm_num)
          have ht' : t < intervalIdx ε ((1 : ℕ) : ℝ) := ht
          rw [hp1] at ht'; exact absurd ht' (Nat.not_lt_zero t),
      fun _ ↦ by
        rw [Finset.sum_eq_single s (fun u _ hne ↦ by simp [Xstar, hne]) (fun hn ↦ absurd hs_mem hn)]
        simp [Xstar],
      fun j k hjk t ht ↦ ?_, fun t _ k ↦ by
        rw [Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun u _ ↦ by
          rw [show inst.demand j k = 0 from rfl, zero_mul, zero_mul]]
        exact hhR.sum_avail_nonneg _ _⟩
    have hj1 : j = 1 ∧ k = 0 := by
      induction hjk with
      | single hadj => exact hadj
      | @tail b c _ hbc ih => exfalso; obtain ⟨rfl, rfl⟩ := ih; cases hbc.1
    obtain ⟨rfl, rfl⟩ := hj1; rw [hTI, Finset.mem_Icc] at ht
    rcases lt_or_eq_of_le ht.2 with hts | ht_eq
    · rw [Finset.sum_eq_zero fun u hu ↦ by simp [Xstar, show u ≠ s by
        have := (Finset.mem_Icc.mp hu).2; omega]]
      exact aggPrecBound_nonneg fun u _ ↦ (Optimization.isBinary_ite (u = s)).nonneg
    · rw [ht_eq, hΔ, aggPrecBound_of_one_le (by
          rw [Nat.cast_one]; linarith [one_le_tau hε.le (s - 1)]), Nat.cast_one, hidx_prec]
  have hXstar_vals : 0 < aggNPV inst ε Xstar ∧ 0 < aggAllStartNPV inst ε Xstar ∧
      0 < aggAllEndNPV inst ε Xstar := by
    have hsum_s : ∀ (j : Fin 2) (g : ℕ → ℝ),
        ∑ u ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), g u * Xstar j u = g s := fun j g ↦ by
      rw [Finset.sum_eq_single s (fun u _ hne ↦ by simp [Xstar, hne]) (fun hn ↦ absurd hs_mem hn)]
      simp [Xstar]
    have hpow_le : (1 + r) ^ intervalStart ε s ≤ (1 + r) ^ tau ε s :=
      Real.rpow_le_rpow_of_exponent_le h1r_gt.le (intervalStart_le_tau hε s)
    have hpow_i_pos : 0 < (1 + r) ^ intervalStart ε s := Real.rpow_pos_of_pos h1r_pos _
    have hpow_s_pos : 0 < (1 + r) ^ tau ε s := Real.rpow_pos_of_pos h1r_pos _
    refine ⟨?_, ?_, ?_⟩
    · rw [aggNPV_def, Fin.sum_univ_two, hr0, hr1, hdr]
      simp only [show ¬ ((0 : ℝ) < -1) by norm_num, show (-1 : ℝ) < 0 by norm_num, hf1_pos,
        ↓reduceIte, hsum_s 0, hsum_s 1]
      have hle : f₁ / (1 + r) ^ tau ε s ≤ f₁ / (1 + r) ^ intervalStart ε s :=
        div_le_div_of_nonneg_left hf1_pos.le hpow_i_pos hpow_le
      have hsub : (-1 : ℝ) / (1 + r) ^ tau ε s + f₁ / (1 + r) ^ tau ε s =
          (f₁ - 1) / (1 + r) ^ tau ε s := by ring
      linarith [div_pos (by linarith : 0 < f₁ - 1) hpow_s_pos]
    · rw [aggAllStartNPV_def, Fin.sum_univ_two, hr0, hr1, hdr, hsum_s 0, hsum_s 1,
        show (-1 : ℝ) / (1 + r) ^ intervalStart ε s + f₁ / (1 + r) ^ intervalStart ε s =
          (f₁ - 1) / (1 + r) ^ intervalStart ε s by ring]
      exact div_pos (by linarith) hpow_i_pos
    · rw [aggAllEndNPV_def, Fin.sum_univ_two, hr0, hr1, hdr, hsum_s 0, hsum_s 1,
        show (-1 : ℝ) / (1 + r) ^ tau ε s + f₁ / (1 + r) ^ tau ε s =
          (f₁ - 1) / (1 + r) ^ tau ε s by ring]
      exact div_pos (by linarith) hpow_s_pos
  refine ⟨hhp, hhq, hhR, hr, horig_zero, hXstar_vals.1.trans_le (aggNPV_le_aggOptValue hXstar_feas),
    fun X hXopt ↦ ?_⟩
  have hXpos : 0 < aggNPV inst ε X := hXstar_vals.1.trans_le (hXopt.2 Xstar hXstar_feas)
  have hX0_ne : ∀ u : ℕ, u ≠ s → X 0 u = 0 := fun u hus ↦ (lt_or_gt_of_ne hus).elim
    (fun hlt ↦ hXopt.1.eq_zero_of_lt_intervalIdx 0
      (by simpa [inst, negRevTemplateInst, hidx_p0] using hlt))
    (fun hgt ↦ hXopt.1.eq_zero_of_gt_aggHorizon 0 (hTI ▸ hgt))
  have hX1_ne : ∀ u : ℕ, u ≠ s → X 1 u = 0 := fun u hus ↦ by
    rcases lt_or_gt_of_ne hus with hlt | hgt
    · have hprec := hXopt.1.prec_le (.single ⟨rfl, rfl⟩)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hTI ▸ hlt.le⟩)
      have hΔ_lt : intervalIdx ε (tau ε u -
          (longestPathDuration inst.prec hacyc inst.procTime 1 0 : ℝ)) ≤ u :=
        (intervalIdx_mono hε (by simp)).trans_eq (intervalIdx_tau hε u)
      have hbnd0 : aggPrecBound ε u (longestPathDuration inst.prec hacyc inst.procTime 1 0)
          (X 0) = 0 := by
        rw [aggPrecBound_def]; split_ifs
        · rfl
        · exact Finset.sum_eq_zero fun v hv ↦
            hX0_ne v ((Finset.mem_Icc.mp hv).2.trans_lt (hΔ_lt.trans_lt hlt)).ne
      rw [hbnd0] at hprec
      exact le_antisymm ((Finset.single_le_sum (fun v _ ↦ hXopt.1.nonneg 1 v)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le u, le_rfl⟩)).trans hprec) (hXopt.1.nonneg 1 u)
    · exact hXopt.1.eq_zero_of_gt_aggHorizon 1 (hTI ▸ hgt)
  have hX1s : X 1 s = 1 := by
    by_contra hne
    have hX1_all : ∀ u : ℕ, X 1 u = 0 := fun u ↦ if hus : u = s then
      (hXopt.1.binary 1 u).eq_zero_of_ne_one (hus ▸ hne) else hX1_ne u hus
    have hnpv_le0 : aggNPV inst ε X ≤ 0 := by
      rw [aggNPV_def, Fin.sum_univ_two, hr0, hr1]
      simp only [show ¬ ((0 : ℝ) < -1) by norm_num, show (-1 : ℝ) < 0 by norm_num, hf1_pos,
        ↓reduceIte]
      have hsum1 : ∑ u ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
          (f₁ / (1 + inst.discountRate) ^ intervalStart ε u) * X 1 u = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by rw [hX1_all u, mul_zero]
      rw [hsum1, add_zero]
      exact Finset.sum_nonpos fun u _ ↦ mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_pos_of_pos h1r_pos _).le)
        (hXopt.1.nonneg 0 u)
    linarith
  have hX0s : X 0 s = 1 := by
    by_contra hne
    have hX0_all : ∀ u : ℕ, X 0 u = 0 := fun u ↦ if hus : u = s then
      (hXopt.1.binary 0 u).eq_zero_of_ne_one (hus ▸ hne) else hX0_ne u hus
    have hprec := hXopt.1.prec_le (.single ⟨rfl, rfl⟩) hs_mem
    have hbnd0 : aggPrecBound ε s (longestPathDuration inst.prec hacyc inst.procTime 1 0)
        (X 0) = 0 := by
      rw [aggPrecBound_def]; split_ifs <;> [rfl; exact Finset.sum_eq_zero fun v _ ↦ hX0_all v]
    rw [hbnd0] at hprec
    have hs_mem_s : s ∈ Finset.Icc 0 s := Finset.mem_Icc.mpr ⟨Nat.zero_le s, le_rfl⟩
    have hle0 := (Finset.single_le_sum (fun v _ ↦ hXopt.1.nonneg 1 v) hs_mem_s).trans hprec
    linarith [hX1s]
  have hXeq : X = Xstar := by
    ext j u; fin_cases j <;> simp only [Xstar] <;> split_ifs with hus
    · exact hus ▸ hX0s
    · exact hX0_ne u hus
    · exact hus ▸ hX1s
    · exact hX1_ne u hus
  subst hXeq
  refine ⟨hXstar_vals.1, hXstar_vals.2.1, hXstar_vals.2.2, fun σ hσ ↦ ?_⟩
  have hspec := algSort_spec hε hhq hhR hXstar_feas hσ
  have horder : algJobOrder (aggHorizon ε inst.horizon) Xstar σ = [(0, s), (1, s)] := by
    classical
    rw [algJobOrder_def, fin2_topOrder_eq hσ, hTI, List.range_succ, List.flatMap_append]
    have hnil : (List.range s).flatMap (fun s' ↦
        ([(0 : Fin 2), 1].filter fun j ↦ decide (Xstar j s' = 1)).map fun j ↦ (j, s')) = [] :=
      List.flatMap_eq_nil_iff.mpr fun s' hs' ↦ by
        simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_cons,
          List.not_mem_nil, or_false, decide_eq_true_eq]
        rintro j (rfl | rfl) <;> simp [Xstar, (List.mem_range.mp hs').ne]
    rw [hnil, List.nil_append]; simp [Xstar]
  have hfp : intervalFirstPeriod ε s ≤ p₀ := by
    rw [← Nat.sub_add_cancel hs1, intervalFirstPeriod_succ]
    exact Nat.succ_le_of_lt ((Nat.floor_lt (tau_pos hε (s - 1)).le).mpr hp₀_gt)
  have hest0 : algEarliestStartTime inst ε (fun _ ↦ ⊥) 0 s = p₀ := by
    refine le_antisymm ?_ (procTime_le_algEarliestStartTime inst ε _ 0 s)
    rw [algEarliestStartTime_def]
    refine max_le (max_le hfp le_rfl) (Finset.sup_le fun k _ ↦ ?_)
    split_ifs <;> exact Nat.zero_le _
  have hres0 : HasCumResourcesFor inst (fun _ ↦ ⊥) 0 p₀ := fun u _ k ↦ by
    simp only [cumResourceUsage_bot, schedTerm_bot, sub_zero, schedTerm_coe,
      show inst.demand 0 k = 0 from rfl, zero_mul, add_zero, cumResourceAvail_def]
    exact Finset.sum_nonneg fun v _ ↦ hhR.avail_nonneg v k
  have hstep0 := algStep_eq_update_of_earliest hest0 hres0
  have hest1 : algEarliestStartTime inst ε (Function.update (fun _ ↦ ⊥) 0 (↑p₀)) 1 s = p₀ + 1 := by
    have hupd0 : Function.update (fun _ : Fin 2 ↦ (⊥ : WithBot ℕ)) 0 (↑p₀) 0 =
        WithBot.some p₀ := by rw [Function.update_self]; rfl
    refine le_antisymm ?_ (prec_add_le_algEarliestStartTime inst ε _ ⟨rfl, rfl⟩ hupd0 s)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (hfp.trans (Nat.le_succ p₀))
      (by simp [inst, negRevTemplateInst])) (Finset.sup_le fun k _ ↦ ?_)
    fin_cases k <;> simp [inst, negRevTemplateInst]
  have hres1 : HasCumResourcesFor inst (Function.update (fun _ ↦ ⊥) 0 (↑p₀)) 1 (p₀ + 1) :=
    fun u _ k ↦ by
      simp only [cumResourceUsage_def, Fin.sum_univ_two,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self,
        schedTerm_coe, schedTerm_bot, sub_zero, show inst.demand 0 k = 0 from rfl,
        show inst.demand 1 k = 0 from rfl, zero_mul, add_zero, cumResourceAvail_def]
      exact Finset.sum_nonneg fun v _ ↦ hhR.avail_nonneg v k
  have hstep1 := algStep_eq_update_of_earliest hest1 hres1
  have hle_T : ∀ j : Fin 2, ∀ t : ℕ, algSort inst ε Xstar σ j = ↑t → t ≤ inst.horizon := by
    intro j t hCj
    have hC_step : algSort inst ε Xstar σ =
        Function.update (Function.update (fun _ ↦ ⊥) 0 (↑p₀)) 1 (↑(p₀ + 1)) := by
      rw [algSort_def, horder]; dsimp only [List.foldl]; rw [hstep0, hstep1]
    have h0 : algSort inst ε Xstar σ 0 = ↑p₀ := by
      rw [hC_step, Function.update_of_ne (by decide), Function.update_self]
    have h1 : algSort inst ε Xstar σ 1 = ↑(p₀ + 1) := by rw [hC_step, Function.update_self]
    fin_cases j
    · change algSort inst ε Xstar σ 0 = ↑t at hCj; rw [h0] at hCj
      obtain rfl : p₀ = t := WithBot.coe_inj.mp hCj; change p₀ ≤ p₀ + 1; omega
    · change algSort inst ε Xstar σ 1 = ↑t at hCj; rw [h1] at hCj
      obtain rfl : p₀ + 1 = t := WithBot.coe_inj.mp hCj; rfl
  have hfeas := isScheduleFeasible_algSort_of_le hε hhq hhR hXstar_feas hσ hle_T
  refine ⟨hfeas, ?_⟩
  rcases hneg_sched _ hfeas with ⟨h0, _, _⟩ | hlt
  · obtain ⟨t₀, hC0, -, -⟩ := hspec.2.2.1 0 s hs_mem (by simp [Xstar])
    rw [h0] at hC0; exact absurd hC0 WithBot.bot_ne_coe
  · exact hlt

/-- **Parametric Negative-Revenue Inapproximability (Section 4 Remark, lines 347–354)**: for every
aggregation parameter `ε > 0` and discount rate `r > 0`, there exists a two-job precedence instance
satisfying all standing hypotheses (`HasPosProcTime`, `HasNonnegDemand`, `HasNonnegAvail`,
`IsAcyclic`) with `origOptValue = 0`, `0 < aggOptValue` (and positive under all-start and all-end
interval discounting), for which every optimal aggregated solution makes Algorithm 1 produce a
feasible schedule with strictly negative NPV (precluding any positive multiplicative guarantee). -/
theorem no_approx_guarantee_neg_revenue {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ (inst : ProjectInstance (Fin 2) (Fin 1)) (hacyc : inst.prec.IsAcyclic),
      HasPosProcTime inst ∧ HasNonnegDemand inst ∧ HasNonnegAvail inst ∧
      inst.discountRate = r ∧ origOptValue inst = 0 ∧ 0 < aggOptValue inst hacyc ε ∧
      (∀ X : Fin 2 → ℕ → ℝ, IsAggOptimal inst hacyc ε X →
        0 < aggNPV inst ε X ∧ 0 < aggAllStartNPV inst ε X ∧ 0 < aggAllEndNPV inst ε X ∧
        ∀ σ : List (Fin 2), IsTopologicalOrder inst.prec Finset.univ σ →
          IsScheduleFeasible inst inst.horizon (algSort inst ε X σ) ∧
          scheduleNPV inst (algSort inst ε X σ) < 0) := by
  have htend : Filter.Tendsto (fun m : ℕ ↦ (1 + ε) ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) (2 / ε))
  have hm_mul : 2 ≤ ε * tau ε m := by
    have hmul := mul_le_mul_of_nonneg_left (hm m le_rfl) hε.le
    rw [mul_div_cancel₀ _ hε.ne', ← tau_def] at hmul; exact hmul
  let s := m + 1; let p₀ := Nat.floor (tau ε m) + 1
  have hp₀_gt : tau ε (s - 1) < (p₀ : ℝ) := by
    change tau ε m < ((Nat.floor (tau ε m) + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hp₀_ub : (p₀ : ℝ) + 1 ≤ tau ε s := by
    have hfl : (Nat.floor (tau ε m) : ℝ) ≤ tau ε m := Nat.floor_le (tau_pos hε m).le
    have hp_le : (p₀ : ℝ) ≤ tau ε m + 1 := by dsimp [p₀]; rw [Nat.cast_add, Nat.cast_one]; linarith
    have hs_eq : tau ε s = tau ε m + ε * tau ε m := by dsimp [s]; rw [tau_succ]; ring
    linarith
  have h := negRevTemplate_props hε hr (by linarith) (by linarith : 1 + r / 2 < 1 + r)
    (Nat.succ_pos m) hp₀_gt hp₀_ub
  exact ⟨_, negRevTemplateInst_isAcyclic _ _ _, h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end NegativeRevenueRemark

/-! ### 3. Time-Granularity Invariance, Optimality Gap, and Critical-Path Pruning -/

section GranularityGapPruning

/-- Paper approximation formula `\gamma := (1 + r)^{-T \cdot 2\epsilon/(1 + \epsilon)}`
(Theorem 1, line 304). -/
noncomputable def gammaPaper (r : ℝ) (T : ℕ) (ε : ℝ) : ℝ :=
  (1 + r) ^ (-(T : ℝ) * (2 * ε / (1 + ε)))

lemma gammaPaper_def (r : ℝ) (T : ℕ) (ε : ℝ) :
    gammaPaper r T ε = (1 + r) ^ (-(T : ℝ) * (2 * ε / (1 + ε))) := rfl

/-- Time-granularity invariance of discounting (Section 4, line 357): setting sub-period rate
`r_sub = (1 + r_ann)^(1/m) - 1` keeps `(1 + r_sub)^(m * T) = (1 + r_ann)^T`. -/
theorem discountFactor_granularity_invariant {r_ann : ℝ} (hr : -1 < r_ann) {m : ℕ} (hm : 0 < m)
    (T : ℕ) : (1 + ((1 + r_ann) ^ ((m : ℝ)⁻¹) - 1)) ^ (m * T) = (1 + r_ann) ^ T := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Nat.cast_mul,
    inv_mul_cancel_left₀ hm_ne, Real.rpow_natCast]

/-- Time-granularity invariance of `gammaPaper`: subdividing each macro period into `m ≥ 1`
sub-periods with rate `r_sub = (1 + r_ann)^(1/m) - 1` preserves `gammaPaper`. -/
theorem gammaPaper_granularity_invariant {r_ann : ℝ} (hr : -1 < r_ann) {m : ℕ} (hm : 0 < m)
    (T : ℕ) (ε : ℝ) :
    gammaPaper ((1 + r_ann) ^ ((m : ℝ)⁻¹) - 1) (m * T) ε = gammaPaper r_ann T ε := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [gammaPaper_def, gammaPaper_def, add_sub_cancel, ← Real.rpow_mul (by linarith)]
  congr 1; rw [Nat.cast_mul]; field_simp

/-- Optimality gap `\textsc{Gap}(x) = (\widehat{\mathrm{NPV}}(X^*) - \mathrm{NPV}(x)) /
\mathrm{NPV}(x)` (Section 5.2, `\eqref{eq:defGap}`, line 400). Guard `0 < origNPV inst x`. -/
noncomputable def optimalityGap {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (ε : ℝ) (X : J → ℕ → ℝ) (x : J → ℕ → ℝ) : ℝ :=
  (aggNPV inst ε X - origNPV inst x) / origNPV inst x

lemma optimalityGap_def {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (ε : ℝ) (X : J → ℕ → ℝ) (x : J → ℕ → ℝ) :
    optimalityGap inst ε X x = (aggNPV inst ε X - origNPV inst x) / origNPV inst x := rfl

theorem optimalityGap_eq_zero_of_origNPV_eq_zero {J K : Type*} [Fintype J]
    {inst : ProjectInstance J K} {ε : ℝ} {X x : J → ℕ → ℝ} (h0 : origNPV inst x = 0) :
    optimalityGap inst ε X x = 0 := by rw [optimalityGap_def, h0, div_zero]

theorem optimalityGap_nonneg {J K : Type*} [Fintype J] {inst : ProjectInstance J K}
    {ε : ℝ} {X x : J → ℕ → ℝ} (hpos : 0 < origNPV inst x)
    (hle : origNPV inst x ≤ aggNPV inst ε X) : 0 ≤ optimalityGap inst ε X x :=
  div_nonneg (sub_nonneg.mpr hle) hpos.le

theorem one_add_optimalityGap {J K : Type*} [Fintype J] {inst : ProjectInstance J K}
    {ε : ℝ} {X x : J → ℕ → ℝ} (hne : origNPV inst x ≠ 0) :
    1 + optimalityGap inst ε X x = aggNPV inst ε X / origNPV inst x := by
  rw [optimalityGap_def]; field_simp; ring

/-- Gap-based optimality guarantee: whenever `x` is `IsOrigFeasible` with `0 < origNPV inst x` and
`IsAggOptimal inst hacyc ε X`, `x` achieves at least
`origOptValue inst / (1 + optimalityGap inst ε X x)`. -/
theorem origNPV_ge_inv_one_add_optimalityGap {J K : Type*} [Fintype J]
    {inst : ProjectInstance J K} {hacyc : inst.prec.IsAcyclic} {ε : ℝ}
    (hε : 0 < ε) (hq : HasNonnegDemand inst) (hR : HasNonnegAvail inst)
    (hr : 0 ≤ inst.discountRate) {X x : J → ℕ → ℝ} (hX : IsAggOptimal inst hacyc ε X)
    (hx : IsOrigFeasible inst x) (hx_pos : 0 < origNPV inst x) :
    origOptValue inst / (1 + optimalityGap inst ε X x) ≤ origNPV inst x := by
  have hle_opt : origNPV inst x ≤ origOptValue inst := origNPVAt_le_origOptValueAt hx
  have hopt_le_agg : origOptValue inst ≤ aggNPV inst ε X := by
    have hopt := origOptValue_le_aggOptValue hq hR hr hε hacyc
    rwa [← hX.aggNPV_eq_aggOptValue] at hopt
  have hagg_pos : 0 < aggNPV inst ε X := hx_pos.trans_le (hle_opt.trans hopt_le_agg)
  have hgap_pos : 0 < 1 + optimalityGap inst ε X x := by
    rw [one_add_optimalityGap hx_pos.ne']; exact div_pos hagg_pos hx_pos
  rw [div_le_iff₀ hgap_pos, one_add_optimalityGap hx_pos.ne', mul_div_cancel₀ _ hx_pos.ne']
  exact hopt_le_agg

/-- Earliest feasible completion time lower bound for job `j` under precedence DAG `inst.prec`
(Section 5.3, line 450): `sup_{k : j →* k} (Δ_{jk} + p_k)`. -/
noncomputable def earliestCompletion {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (j : J) : ℕ :=
  let _ := Classical.propDecidable
  Finset.univ.sup fun k : J ↦
    if ReflTransGen inst.prec.Adj j k then
      longestPathDuration inst.prec hacyc inst.procTime j k + inst.procTime k
    else 0

lemma earliestCompletion_def {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (j : J) : earliestCompletion inst hacyc j =
      let _ := Classical.propDecidable; Finset.univ.sup fun k : J ↦
        if ReflTransGen inst.prec.Adj j k then
          longestPathDuration inst.prec hacyc inst.procTime j k + inst.procTime k else 0 := rfl

theorem procTime_le_earliestCompletion {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (j : J) :
    inst.procTime j ≤ earliestCompletion inst hacyc j := by
  rw [earliestCompletion_def]
  have hle := Finset.le_sup (f := fun k : J ↦
    let _ := Classical.propDecidable
    if ReflTransGen inst.prec.Adj j k then
      longestPathDuration inst.prec hacyc inst.procTime j k + inst.procTime k
    else 0) (Finset.mem_univ j)
  simpa only [ReflTransGen.refl, ↓reduceIte, longestPathDuration_self, zero_add] using hle

theorem add_longestPathDuration_le_earliestCompletion {J K : Type*} [Fintype J]
    (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic) {j k : J}
    (hjk : ReflTransGen inst.prec.Adj j k) :
    longestPathDuration inst.prec hacyc inst.procTime j k + inst.procTime k ≤
      earliestCompletion inst hacyc j := by
  rw [earliestCompletion_def]
  have hle := Finset.le_sup (f := fun k' : J ↦
    let _ := Classical.propDecidable
    if ReflTransGen inst.prec.Adj j k' then
      longestPathDuration inst.prec hacyc inst.procTime j k' + inst.procTime k'
    else 0) (Finset.mem_univ k)
  simpa only [hjk, ↓reduceIte] using hle

/-- Every feasible schedule `C` completing job `j` at time `t` satisfies
`earliestCompletion inst hacyc j ≤ t`. -/
theorem earliestCompletion_le_of_isScheduleFeasible {J K : Type*} [Fintype J]
    {inst : ProjectInstance J K} (hacyc : inst.prec.IsAcyclic) {T : ℕ} {C : J → WithBot ℕ}
    (hC : IsScheduleFeasible inst T C) {j : J} {t : ℕ} (hj : C j = ↑t) :
    earliestCompletion inst hacyc j ≤ t := by
  classical
  rw [earliestCompletion_def]; refine Finset.sup_le fun k _ ↦ ?_; split_ifs with hjk
  · obtain ⟨q, hq⟩ := exists_arrowWalk_longestPathDuration hacyc inst.procTime hjk
    have hwalk : ∀ {a b : J} (q : TauCeti.ArrowWalk inst.prec.AdjHom a b) {ua : ℕ}, C a = ↑ua →
        ∃ ub : ℕ, C b = ↑ub ∧ ub + walkDuration inst.procTime q ≤ ua := by
      intro a b q'; induction q' with
      | nil => exact fun hCa ↦ ⟨_, hCa, by rw [walkDuration_nil, Nat.add_zero]⟩
      | @cons m b' q'' e ih =>
        intro ua hCa; obtain ⟨um, hCm, hum⟩ := ih hCa
        obtain ⟨ub, hCb, hub⟩ := hC.prec_le hCm e.down
        exact ⟨ub, hCb, by rw [walkDuration_cons]; omega⟩
    obtain ⟨tk, hCk, htk⟩ := hwalk q hj; have hpk := (hC.bounds hCk).1; rw [hq] at htk; omega
  · exact Nat.zero_le _

/-- Soundness of Section 5.3 horizon pruning (line 450): if
`inst.horizon < earliestCompletion inst hacyc j`, then every feasible schedule leaves `j`
unscheduled (`C j = ⊥` and `x j t = 0`). -/
theorem eq_bot_of_horizon_lt_earliestCompletion {J K : Type*} [Fintype J]
    {inst : ProjectInstance J K} (hacyc : inst.prec.IsAcyclic) {C : J → WithBot ℕ}
    (hC : IsScheduleFeasible inst inst.horizon C) {j : J}
    (hprune : inst.horizon < earliestCompletion inst hacyc j) : C j = ⊥ := by
  cases hCj : C j with
  | bot => rfl
  | coe t =>
    exact (not_lt_of_ge ((earliestCompletion_le_of_isScheduleFeasible hacyc hC hCj).trans
      (hC.bounds hCj).2.2) hprune).elim

theorem eq_zero_of_horizon_lt_earliestCompletion {J K : Type*} [Fintype J]
    {inst : ProjectInstance J K} (hacyc : inst.prec.IsAcyclic) {x : J → ℕ → ℝ}
    (hx : IsOrigFeasible inst x) {j : J}
    (hprune : inst.horizon < earliestCompletion inst hacyc j) (t : ℕ) : x j t = 0 := by
  have hC := eq_bot_of_horizon_lt_earliestCompletion hacyc
    (isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt hx) hprune
  have heq := scheduleToBin_binToSchedule hx.binary (fun a _ ht ↦ hx.eq_zero_of_notMem a ht)
    hx.sum_le_one
  rw [← heq, scheduleToBin_def, hC]; simp

end GranularityGapPruning

end Papers.arxiv_2209_02029
