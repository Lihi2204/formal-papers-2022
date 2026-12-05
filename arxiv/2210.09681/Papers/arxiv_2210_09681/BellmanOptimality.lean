module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2210_09681.PolicyMarkovBridge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2210_09681.DiscountedMDP

/-!
# Bellman Greedy Attainment and Causal-Policy Optimality

Connects the average-cost Bellman equation to finite-horizon telescoping bounds, Cesàro
convergence of Bellman-greedy stationary policies, and global `limsup`/`liminf` optimality over all
`CausalPolicy N` in both the monotone and oscillating volatile regimes for Kriouile and Assaad,
*"Minimizing the Age of Incorrect Information for Unknown Markovian Source"* (`arXiv:2210.09681v1`).

## Main declarations

- **Telescoping potential & Cesàro helpers**:
  `integral_bounds_of_forall`, `interval_markov_potential_bound`, `bellman_greedy_interval_bound`,
  `cesaro_tendsto_of_sum_sub_le`, `act_boundary_diff_abs_le`, `stageCost_cesaro_of_shifted_bound`,
  `ciInf_avgCost_eq_of_attain`.
- **Bellman attainment & global optimality**:
  `policyOfActive_avgCost_tendsto`, `avgCost_liminf_le_limsup`,
  `avgCost_bellman_limsup_lower_bound`, `optimal_causalPolicy_of_monotone`,
  `optimal_causalPolicy_of_oscillating`, `erratum1_avgCost_counterexample`.

## Source correspondence

- `age_belief.tex`:
  - Section 3, Problem (8), Eqs. (9)–(10), Theorem 4:
    `avgCost_bellman_limsup_lower_bound`, `optimal_causalPolicy_of_monotone`,
    `optimal_causalPolicy_of_oscillating`, `erratum1_avgCost_counterexample`.

## Formalization Notes

- In the oscillating volatile regime (`1 - r < |p - r|`, `IsVolatileSource N p r`), literal
  Theorem 4 (optimality of an increasing threshold policy in `a_j` for undiscounted average cost)
  fails (`erratum1_avgCost_counterexample` at `N = 2, p = 1/10, r = 9/10, ρ = 1/2, λ = 1/5`),
  while a *decreasing* threshold policy in `a_j` is globally optimal over all `CausalPolicy N`
  (`optimal_causalPolicy_of_oscillating`; see Erratum 1 in `DiscountedMDP.lean`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2210_09681

/-! ### Section 3: Bellman Greedy Attainment and Causal-Policy Optimality -/

section BellmanAttainment

/-- Bounds the integral of a uniformly bounded integrable function over a probability measure. -/
theorem integral_bounds_of_forall {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) {a b : ℝ}
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) : a ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ b :=
  ⟨(by simp : a = ∫ _, a ∂μ).trans_le (integral_mono (integrable_const a) hf ha),
   (integral_mono hf (integrable_const b) hb).trans_eq (by simp)⟩

private lemma one_step_markov_potential_eq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (c V : ℕ → ℝ) (lam θ : ℝ) (ψ : CausalPolicy N) (t : ℕ)
    (hstep : ∀ ω,
      let b := ψ.act (t + 1)
        (obsHistory ψ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1))
      let j := ageIndex ψ t ω
      θ + V j = c j + if b then lam + ρ * V 0 + (1 - ρ) * V (j + 1) else V (j + 1)) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    ∫ ω, c (ageIndex ψ t ω) ∂μ + ∫ ω, (if ψ.act (t + 1) (obsHistory ψ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) (t + 1)) then lam else 0) ∂μ =
      θ + ∫ ω, V (ageIndex ψ t ω) ∂μ - ∫ ω, V (ageIndex ψ (t + 1) ω) ∂μ := by
  classical
  intro μ
  let H : SourceChannelSpace N → (Fin (t + 1) → Option (Fin N)) := fun ω ↦
    obsHistory ψ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1)
  let F : SourceChannelSpace N → ℝ := fun ω ↦
    (c (ageIndex ψ t ω) + (if ψ.act (t + 1) (H ω) then lam else 0)) +
      V (ageIndex ψ (t + 1) ω) - V (ageIndex ψ t ω)
  have hc_int := integrable_comp_ageIndex (μ := μ) ψ c t
  have hact_int := integrable_act_ite (μ := μ) ψ lam (t + 1)
  have hVt_int := integrable_comp_ageIndex (μ := μ) ψ V t
  have hVt1_int := integrable_comp_ageIndex (μ := μ) ψ V (t + 1)
  have hF_int : Integrable F μ := ((hc_int.add hact_int).add hVt1_int).sub hVt_int
  have hF_int_eq : ∫ ω, F ω ∂μ = (∫ ω, c (ageIndex ψ t ω) ∂μ +
      ∫ ω, (if ψ.act (t + 1) (H ω) then lam else 0) ∂μ + ∫ ω, V (ageIndex ψ (t + 1) ω) ∂μ) -
      ∫ ω, V (ageIndex ψ t ω) ∂μ :=
    (integral_sub ((hc_int.add hact_int).add hVt1_int) hVt_int).trans
      (congrArg (· - _) ((integral_add (hc_int.add hact_int) hVt1_int).trans
        (congrArg (· + _) (integral_add hc_int hact_int))))
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (Fin (t + 1) → Option (Fin N))) : Set _) (fun h ↦ {ω | H ω = h}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have huniv : (Set.univ : Set (SourceChannelSpace N)) =
      ⋃ h ∈ (Finset.univ : Finset (Fin (t + 1) → Option (Fin N))), {ω | H ω = h} := by ext ω; simp
  have hF_sum : ∫ ω, F ω ∂μ =
      ∑ h : Fin (t + 1) → Option (Fin N), ∫ ω in {ω | H ω = h}, F ω ∂μ := by
    rw [← setIntegral_univ (f := F) (μ := μ), huniv,
      integral_biUnion_finset Finset.univ (fun h _ ↦ measurableSet_obsHistory_eq ψ t h) hdisj
        fun _ _ ↦ hF_int.integrableOn]
  have hprob_sum : (∑ h : Fin (t + 1) → Option (Fin N), μ.real {ω | H ω = h}) = 1 := by
    rw [← measureReal_biUnion_finset hdisj fun h _ ↦ measurableSet_obsHistory_eq ψ t h,
      ← huniv, probReal_univ]
  have hcell : ∀ h : Fin (t + 1) → Option (Fin N),
      ∫ ω in {ω | H ω = h}, F ω ∂μ = μ.real {ω | H ω = h} * θ := fun h ↦ by
    by_cases hne : ({ω | H ω = h} : Set (SourceChannelSpace N)).Nonempty
    · obtain ⟨ω₀, hω₀ : H ω₀ = h⟩ := hne
      let j := t - (Finset.univ : Finset (Fin (t + 1))).sup
        (fun i ↦ if (h i).isSome then i.1 else 0)
      have hj_on : ∀ ω ∈ ({ω | H ω = h} : Set _), ageIndex ψ t ω = j := fun ω hω ↦ by
        dsimp only [j]; dsimp only [H] at hω
        rw [ageIndex_apply, ← sup_obsHistory_eq_lastReceptionTime, hω]
      have hstep₀ := hstep ω₀; dsimp only at hstep₀
      change θ + V (ageIndex ψ t ω₀) = c (ageIndex ψ t ω₀) +
        if ψ.act (t + 1) (H ω₀) then _ else _ at hstep₀
      rw [hj_on ω₀ hω₀, hω₀] at hstep₀
      cases hd : ψ.act (t + 1) h
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hstep₀
        have hF_const : ∀ ω ∈ ({ω | H ω = h} : Set _), F ω = θ := fun ω hω ↦ by
          have hage1 : ageIndex ψ (t + 1) ω = j + 1 := by
            have hHω : H ω = h := hω; dsimp only [H] at hHω
            rw [ageIndex_succ, hHω, hd, Bool.false_and]
            simp only [Bool.false_eq_true, ↓reduceIte, hj_on ω hω]
          dsimp only [F]; have hHω : H ω = h := hω
          rw [hj_on ω hω, hHω, hd, hage1]; simp; linarith
        rw [setIntegral_congr_fun (measurableSet_obsHistory_eq ψ t h) hF_const,
          setIntegral_const, smul_eq_mul]
      · simp only [hd, ↓reduceIte] at hstep₀
        let S : Bool → Set (SourceChannelSpace N) :=
          fun b ↦ {ω | H ω = h} ∩ {ω | channelGood N (t + 1) ω = b}
        have hS_meas : ∀ b, MeasurableSet (S b) := fun b ↦
          (measurableSet_obsHistory_eq ψ t h).inter
            ((measurable_channelGood N (t + 1)) (.singleton b))
        have hH_union : ({ω | H ω = h} : Set (SourceChannelSpace N)) = S true ∪ S false := by
          ext ω; simp only [S, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
          cases channelGood N (t + 1) ω <;> tauto
        have hH_disj : Disjoint (S true) (S false) :=
          Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
            rw [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
        have hF_S : ∀ (b : Bool) (ω : SourceChannelSpace N), ω ∈ S b →
            F ω = c j + lam + V (if b then 0 else j + 1) - V j := by
          rintro b ω ⟨hω, hcb : channelGood N (t + 1) ω = b⟩
          have hHω : H ω = h := hω; dsimp only [H] at hω
          have hage1 : ageIndex ψ (t + 1) ω = if b then 0 else j + 1 := by
            rw [ageIndex_succ, hω, hd, Bool.true_and, hcb, hj_on ω hHω]
          dsimp only [F]; rw [hj_on ω hHω, hHω, hd, hage1]; simp
        have hm_S := measureReal_obsHistory_inter_channelGood μ₀ p r hp hr hpr ρ hρ₀ hρ₁ ψ t h
        nth_rw 1 [hH_union]
        rw [setIntegral_union hH_disj (hS_meas false) hF_int.integrableOn hF_int.integrableOn,
          setIntegral_congr_fun (hS_meas true) (hF_S true),
          setIntegral_congr_fun (hS_meas false) (hF_S false),
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hm_S true, hm_S false]
        dsimp only [μ, H]; simp only [↓reduceIte, Bool.false_eq_true]
        have hθ_eq : c j + lam + ρ * V 0 + (1 - ρ) * V (j + 1) - V j = θ := by linarith
        rw [← hθ_eq]; ring
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, setIntegral_empty, measureReal_empty, zero_mul]
  have htotal : ∫ ω, F ω ∂μ = θ := by
    rw [hF_sum, Finset.sum_congr rfl fun h _ ↦ hcell h, ← Finset.sum_mul, hprob_sum, one_mul]
  linarith

/-- Telescoping potential deviation bound over any finite time interval `[t₀, T)` for a causal
policy satisfying a one-step potential identity with bounded `V`. -/
theorem interval_markov_potential_bound {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (c V : ℕ → ℝ) (Vmin Vmax lam θ : ℝ) (hV : ∀ j, Vmin ≤ V j ∧ V j ≤ Vmax)
    (ψ : CausalPolicy N) (t₀ T : ℕ)
    (hstep : ∀ t, t₀ ≤ t → t < T → ∀ ω,
      let b := ψ.act (t + 1)
        (obsHistory ψ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1))
      let j := ageIndex ψ t ω
      θ + V j = c j + if b then lam + ρ * V 0 + (1 - ρ) * V (j + 1) else V (j + 1)) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    |(∑ t ∈ Finset.Ico t₀ T, (∫ ω, c (ageIndex ψ t ω) ∂μ + ∫ ω, (if ψ.act (t + 1) (obsHistory ψ
        (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1)) then lam else 0) ∂μ)) -
      ((T - t₀ : ℕ) : ℝ) * θ| ≤ Vmax - Vmin := by
  intro μ
  rcases le_or_gt T t₀ with hle | hlt
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, Nat.sub_eq_zero_of_le hle]
    simp only [Nat.cast_zero, zero_mul, sub_zero, abs_zero]; linarith [(hV 0).1, (hV 0).2]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    clear hlt
    have htel : (∑ t ∈ Finset.Ico t₀ (t₀ + d), (∫ ω, c (ageIndex ψ t ω) ∂μ +
        ∫ ω, (if ψ.act (t + 1) (obsHistory ψ (fun s ↦ sourceState N s ω)
          (fun s ↦ channelGood N s ω) (t + 1)) then lam else 0) ∂μ)) =
        (d : ℝ) * θ + ∫ ω, V (ageIndex ψ t₀ ω) ∂μ - ∫ ω, V (ageIndex ψ (t₀ + d) ω) ∂μ := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right t₀ d),
          ih fun t ht1 ht2 ↦ hstep t ht1 (Nat.lt_succ_of_lt ht2),
          one_step_markov_potential_eq μ₀ p r hp hr hpr ρ hρ₀ hρ₁ c V lam θ ψ (t₀ + d)
            (hstep (t₀ + d) (Nat.le_add_right t₀ d) (Nat.lt_succ_self (t₀ + d))), Nat.cast_succ]
        ring
    have hb0 := integral_bounds_of_forall μ (integrable_comp_ageIndex ψ V t₀)
      (fun _ ↦ (hV _).1) (fun _ ↦ (hV _).2)
    have hbd := integral_bounds_of_forall μ (integrable_comp_ageIndex ψ V (t₀ + d))
      (fun _ ↦ (hV _).1) (fun _ ↦ (hV _).2)
    rw [htel, Nat.add_sub_cancel_left]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite-interval Bellman telescoping bound for Bellman-greedy policies on `[t₀, T)`. -/
theorem bellman_greedy_interval_bound {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (lam θ : ℝ) (V : ℕ → ℝ) (K : ℝ) (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) (ψ : CausalPolicy N) (t₀ T : ℕ)
    (hgreedy : ∀ t, t₀ ≤ t → t < T → ∀ ω,
      let b := ψ.act (t + 1)
        (obsHistory ψ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1))
      let j := ageIndex ψ t ω
      (b = true → lam + ρ * V 0 + (1 - ρ) * V (j + 1) ≤ V (j + 1)) ∧
        (b = false → V (j + 1) ≤ lam + ρ * V 0 + (1 - ρ) * V (j + 1))) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    |(∑ t ∈ Finset.Ico t₀ T, (∫ ω, maoiiSeq N p r (ageIndex ψ t ω) ∂μ +
        ∫ ω, (if ψ.act (t + 1) (obsHistory ψ (fun s ↦ sourceState N s ω)
          (fun s ↦ channelGood N s ω) (t + 1)) then lam else 0) ∂μ)) -
      ((T - t₀ : ℕ) : ℝ) * θ| ≤ K := by
  simpa only [sub_zero] using interval_markov_potential_bound μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    (maoiiSeq N p r) V 0 K lam θ hVK ψ t₀ T fun t ht1 ht2 ω ↦ by
      obtain ⟨h1, h2⟩ := hgreedy t ht1 ht2 ω
      dsimp only at h1 h2 ⊢; rw [hBell (ageIndex ψ t ω)]
      cases hact : ψ.act (t + 1)
        (obsHistory ψ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1))
      · simp only [Bool.false_eq_true, ↓reduceIte, min_eq_left (h2 hact)]
      · simp only [↓reduceIte, min_eq_right (h1 hact)]

/-- Uniform bounded cumulative deviation implies Cesàro convergence, `Filter.limsup`, and
`Filter.liminf` equal to `L`. -/
theorem cesaro_tendsto_of_sum_sub_le {g : ℕ → ℝ} {L B : ℝ}
    (hbound : ∀ T : ℕ, |(∑ t ∈ Finset.range T, g t) - (T : ℝ) * L| ≤ B) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g t) atTop (𝓝 L) ∧
    Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g t) atTop = L ∧
    Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g t) atTop = L := by
  have htend : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g t) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T₀, hT₀⟩ := exists_nat_gt (B / ε)
    refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr ((le_max_right T₀ 1).trans hT)
    have hT_gt : B / ε < T := hT₀.trans_le (Nat.cast_le.mpr ((le_max_left T₀ 1).trans hT))
    rw [Real.dist_eq, show (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, g t) - L =
      ((∑ t ∈ Finset.range T, g t) - (T : ℝ) * L) / (T : ℝ) by field_simp,
      abs_div, abs_of_pos hT_pos, div_lt_iff₀ hT_pos]
    exact (hbound T).trans_lt (((div_lt_iff₀ hε).mp hT_gt).trans_eq (mul_comm (T : ℝ) ε))
  exact ⟨htend, htend.limsup_eq, htend.liminf_eq⟩

/-- Boundary shift bound between time-`t` and time-`(t + 1)` expected transmission penalties
over `[0, T)`. -/
theorem act_boundary_diff_abs_le {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : CausalPolicy N) (lam : ℝ) (T : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    |(∑ t ∈ Finset.range T, ∫ ω, (if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) t) then lam else 0) ∂μ) -
      (∑ t ∈ Finset.range T, ∫ ω, (if φ.act (t + 1) (obsHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) (t + 1)) then lam else 0) ∂μ)| ≤ |lam| := by
  intro μ
  let q : ℕ → ℝ := fun t ↦ ∫ ω, (if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω)
    (fun s ↦ channelGood N s ω) t) then lam else 0) ∂μ
  have hsub : (∑ t ∈ Finset.range T, q t) - (∑ t ∈ Finset.range T, q (t + 1)) = q 0 - q T := by
    have h := Finset.sum_range_sub q T; rw [Finset.sum_sub_distrib] at h; linarith
  change |(∑ t ∈ Finset.range T, q t) - (∑ t ∈ Finset.range T, q (t + 1))| ≤ |lam|; rw [hsub]
  have hbound : ∀ t, |q t| ≤ |lam| := fun t ↦ by
    have hb := integral_bounds_of_forall μ (integrable_act_ite φ lam t)
      (fun ω ↦ by cases φ.act t _ <;> [exact neg_nonpos.mpr (abs_nonneg lam); exact neg_abs_le lam])
      (fun ω ↦ by cases φ.act t _ <;> [exact abs_nonneg lam; exact le_abs_self lam])
    exact abs_le.mpr hb
  have hpos : ∀ t, 0 ≤ lam → 0 ≤ q t ∧ q t ≤ lam := fun t hl ↦
    integral_bounds_of_forall μ (integrable_act_ite φ lam t)
      (fun ω ↦ by cases φ.act t _ <;> simp [hl]) (fun ω ↦ by cases φ.act t _ <;> simp [hl])
  have hneg : ∀ t, lam ≤ 0 → lam ≤ q t ∧ q t ≤ 0 := fun t hl ↦
    integral_bounds_of_forall μ (integrable_act_ite φ lam t)
      (fun ω ↦ by cases φ.act t _ <;> simp [hl]) (fun ω ↦ by cases φ.act t _ <;> simp [hl])
  rcases le_or_gt 0 lam with hl | hl
  · rw [abs_of_nonneg hl]; exact abs_le.mpr ⟨by linarith [(hpos 0 hl).1, (hpos T hl).2],
      by linarith [(hpos 0 hl).2, (hpos T hl).1]⟩
  · rw [abs_of_neg hl]; exact abs_le.mpr ⟨by linarith [(hneg 0 hl.le).1, (hneg T hl.le).2],
      by linarith [(hneg 0 hl.le).2, (hneg T hl.le).1]⟩

/-- Transfers a shifted finite-horizon bound on `maoiiSeq` plus next-slot action cost to
`policyStageCost` cumulative deviation and Cesàro convergence. -/
theorem stageCost_cesaro_of_shifted_bound {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : CausalPolicy N) (lam θ K : ℝ)
    (hshift_bd : ∀ T : ℕ, |(∑ t ∈ Finset.range T, (∫ ω, maoiiSeq N p r (ageIndex φ t ω)
        ∂jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ + ∫ ω, (if φ.act (t + 1) (obsHistory φ
        (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1)) then lam else 0)
        ∂jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)) - (T : ℝ) * θ| ≤ K) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    (∀ T : ℕ, |(∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) -
      (T : ℝ) * θ| ≤ K + |lam|) ∧
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) atTop (𝓝 θ) ∧
    Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) atTop = θ ∧
    Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) atTop = θ := by
  intro μ
  have hfin : ∀ T : ℕ, |(∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) -
      (T : ℝ) * θ| ≤ K + |lam| := fun T ↦ by
    have h1 := hshift_bd T; rw [Finset.sum_add_distrib] at h1
    have h2 := act_boundary_diff_abs_le μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ lam T
    have hstage : (∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) =
        (∑ t ∈ Finset.range T, ∫ ω, maoiiSeq N p r (ageIndex φ t ω) ∂μ) +
          ∑ t ∈ Finset.range T, ∫ ω, (if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω)
            (fun s ↦ channelGood N s ω) t) then lam else 0) ∂μ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦
        integral_policyStageCost_eq μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ lam t
    calc |(∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) - (T : ℝ) * θ|
        = |((∑ t ∈ Finset.range T, ∫ ω, maoiiSeq N p r (ageIndex φ t ω) ∂μ +
            ∑ t ∈ Finset.range T, ∫ ω, (if φ.act (t + 1) (obsHistory φ
              (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1))
              then lam else 0) ∂μ) - (T : ℝ) * θ) +
          ((∑ t ∈ Finset.range T, ∫ ω, (if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω)
              (fun s ↦ channelGood N s ω) t) then lam else 0) ∂μ) -
            (∑ t ∈ Finset.range T, ∫ ω, (if φ.act (t + 1) (obsHistory φ
              (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1))
              then lam else 0) ∂μ))| := by rw [hstage]; ring_nf
      _ ≤ K + |lam| := (abs_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨hfin, cesaro_tendsto_of_sum_sub_le hfin⟩

/-- Finite-horizon `K + |lam|` bound and Cesàro convergence for any Bellman-greedy stationary
policy `policyOfActive N active`. -/
theorem policyOfActive_avgCost_tendsto {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (active : ℕ → Bool) (lam θ : ℝ) (V : ℕ → ℝ) (K : ℝ) (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1)))
    (hgreedy : ∀ j : ℕ,
      (active j = true → lam + ρ * V 0 + (1 - ρ) * V (j + 1) ≤ V (j + 1)) ∧
        (active j = false → V (j + 1) ≤ lam + ρ * V 0 + (1 - ρ) * V (j + 1))) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    let φ := policyOfActive N active
    (∀ T : ℕ, |(∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) -
      (T : ℝ) * θ| ≤ K + |lam|) ∧
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) atTop (𝓝 θ) ∧
    Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) atTop = θ ∧
    Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) atTop = θ :=
  stageCost_cesaro_of_shifted_bound μ₀ p r hp hr hpr ρ hρ₀ hρ₁ (policyOfActive N active) lam θ K
    fun T ↦ by
      have hbell := bellman_greedy_interval_bound μ₀ p r hp hr hpr ρ hρ₀ hρ₁ lam θ V K hVK hBell
        (policyOfActive N active) 0 T fun t _ _ ω ↦ by
          dsimp only; rw [policyOfActive_act_obsHistory]; exact hgreedy _
      simpa only [Nat.Ico_zero_eq_range, Nat.sub_zero] using hbell

private lemma maoiiSeq_le_inv_r_all {N : ℕ} [NeZero N] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (j : ℕ) : maoiiSeq N p r j ≤ 1 / r := by
  by_cases hN2 : 2 ≤ N
  · exact (maoiiSeq_lt_inv_r N hN2 hp hr hr1 hpr j).le
  · obtain rfl : N = 1 := by have := NeZero.ne N; omega
    simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at hpr
    have h0 : maoiiSeq 1 p r j = 0 := by
      induction j with
      | zero => exact maoiiSeq_zero 1 p r
      | succ j ih => rw [maoiiSeq_succ, ih, hpr]; simp
    rw [h0]; positivity

/-- Boundedness and `liminf ≤ limsup` for the finite-horizon average expected cost of any causal
scheduling policy `ψ : CausalPolicy N`. -/
theorem avgCost_liminf_le_limsup {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (lam : ℝ) (ψ : CausalPolicy N) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁
    let avg : ℕ → ℝ := fun T ↦
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ
    Filter.IsBoundedUnder (· ≤ ·) atTop avg ∧
    Filter.IsBoundedUnder (· ≥ ·) atTop avg ∧
    Filter.liminf avg atTop ≤ Filter.limsup avg atTop := by
  intro μ avg
  have hslot : ∀ t : ℕ, -|lam| ≤ ∫ ω, policyStageCost ψ lam t ω ∂μ ∧
      ∫ ω, policyStageCost ψ lam t ω ∂μ ≤ 1 / r + |lam| := fun t ↦ by
    rw [integral_policyStageCost_eq μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁ ψ lam t]
    have ha := integral_bounds_of_forall μ (integrable_comp_ageIndex ψ (maoiiSeq N p r) t)
      (fun _ ↦ maoiiSeq_nonneg N hp hr.le hpr _) (fun _ ↦ maoiiSeq_le_inv_r_all hp hr hr1 hpr _)
    have hb := integral_bounds_of_forall μ (integrable_act_ite ψ lam t)
      (fun ω ↦ by cases ψ.act t _ <;> [exact neg_nonpos.mpr (abs_nonneg lam); exact neg_abs_le lam])
      (fun ω ↦ by cases ψ.act t _ <;> [exact abs_nonneg lam; exact le_abs_self lam])
    exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have havg_bounds : ∀ T : ℕ, -|lam| ≤ avg T ∧ avg T ≤ 1 / r + |lam| := fun T ↦ by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp only [avg, Finset.range_zero, Finset.sum_empty, mul_zero]
      exact ⟨neg_nonpos.mpr (abs_nonneg lam), by positivity⟩
    · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hlo : -|lam| * (T : ℝ) ≤ ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ :=
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring :
          -|lam| * (T : ℝ) = ∑ _t ∈ Finset.range T, (-|lam|)).trans_le
          (Finset.sum_le_sum fun t _ ↦ (hslot t).1)
      have hhi : (∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ) ≤
          (1 / r + |lam|) * (T : ℝ) :=
        (Finset.sum_le_sum fun t _ ↦ (hslot t).2).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
      dsimp only [avg]; rw [one_div, inv_mul_eq_div]
      exact ⟨(le_div_iff₀ hT_pos).mpr hlo, (div_le_iff₀ hT_pos).mpr hhi⟩
  have hbu_le : Filter.IsBoundedUnder (· ≤ ·) atTop avg :=
    ⟨1 / r + |lam|, Filter.eventually_map.mpr (Eventually.of_forall fun T ↦ (havg_bounds T).2)⟩
  have hbu_ge : Filter.IsBoundedUnder (· ≥ ·) atTop avg :=
    ⟨-|lam|, Filter.eventually_map.mpr (Eventually.of_forall fun T ↦ (havg_bounds T).1)⟩
  exact ⟨hbu_le, hbu_ge, Filter.liminf_le_limsup hbu_le hbu_ge⟩

/-- Average-cost Bellman lower bound for both `liminf` and `limsup` over every causal policy. -/
theorem avgCost_bellman_limsup_lower_bound {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (θ : ℝ) (V : ℕ → ℝ) (K : ℝ) (hV0 : V 0 = 0)
    (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) (ψ : CausalPolicy N) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁
    let avg : ℕ → ℝ := fun T ↦
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ
    θ ≤ Filter.liminf avg atTop ∧
    Filter.liminf avg atTop ≤ Filter.limsup avg atTop ∧
    θ ≤ Filter.limsup avg atTop := by
  intro μ avg
  have hliminf : θ ≤ Filter.liminf avg atTop := by
    simpa only [avg, policyStageCost_apply] using
      avgCost_bellman_lower_bound N μ₀ p r hp hr hr1 hpr ρ hρ₀ hρ₁ lam hlam θ V K hV0 hVK hBell ψ
  obtain ⟨_, _, hle⟩ := avgCost_liminf_le_limsup μ₀ p r hp hr hr1 hpr ρ hρ₀ hρ₁ lam ψ
  exact ⟨hliminf, hle, hliminf.trans hle⟩

/-- In the monotone regime, an increasing threshold causal policy minimizes both `limsup` and
`liminf` of the average expected cost over all `CausalPolicy N`. -/
theorem optimal_causalPolicy_of_monotone (N : ℕ) (hN : 2 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁
    ∃ (θ : ℝ) (φStar : CausalPolicy N),
      ((∃ n : ℕ, φStar = thresholdCausalPolicy N n) ∨ φStar = neverTransmitPolicy N) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φStar lam t ω ∂μ) atTop (𝓝 θ) ∧
      Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φStar lam t ω ∂μ) atTop = θ ∧
      Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φStar lam t ω ∂μ) atTop = θ ∧
      ∀ ψ : CausalPolicy N,
        θ ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
          ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ) atTop ∧
        θ ≤ Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
          ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ) atTop := by
  have : NeZero N := ⟨by omega⟩; intro _ μ
  obtain ⟨θ, V, nOpt, hV0, hVK, _, hBell, hthresh⟩ :=
    average_bellman_threshold_of_monotone N hN p r hp hr hr1 hpr habs ρ hρ₀ hρ₁ lam hlam
  have hlb : ∀ ψ : CausalPolicy N,
      θ ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ) atTop ∧
      θ ≤ Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ) atTop := fun ψ ↦ by
    obtain ⟨h1, _, h3⟩ := avgCost_bellman_limsup_lower_bound μ₀ p r hp hr hr1 hpr ρ hρ₀.le hρ₁
      lam hlam θ V ((1 / r + lam) / ρ) hV0 hVK hBell ψ
    exact ⟨h1, h3⟩
  cases nOpt with
  | top =>
    have hg := policyOfActive_avgCost_tendsto μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁
      (fun _ ↦ false) lam θ V ((1 / r + lam) / ρ) hVK hBell fun j ↦
        ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ by
          have hdiff := (hthresh j).1 (WithTop.coe_lt_top j); rw [avgActionDiff_def] at hdiff
          linarith⟩
    rw [← neverTransmitPolicy_def N] at hg
    exact ⟨θ, neverTransmitPolicy N, Or.inr rfl, hg.2.1, hg.2.2.1, hg.2.2.2, hlb⟩
  | coe n =>
    have hg := policyOfActive_avgCost_tendsto μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁
      (fun k ↦ decide (n ≤ k)) lam θ V ((1 / r + lam) / ρ) hVK hBell fun j ↦
        ⟨fun hj ↦ by
          have hdiff := (hthresh j).2 (WithTop.coe_le_coe.mpr (of_decide_eq_true hj))
          rw [avgActionDiff_def] at hdiff; linarith,
         fun hj ↦ by
          have hdiff := (hthresh j).1
            (WithTop.coe_lt_coe.mpr (Nat.lt_of_not_ge (of_decide_eq_false hj)))
          rw [avgActionDiff_def] at hdiff; linarith⟩
    rw [← thresholdCausalPolicy_def N n] at hg
    exact ⟨θ, thresholdCausalPolicy N n, Or.inl ⟨n, rfl⟩, hg.2.1, hg.2.2.1, hg.2.2.2, hlb⟩

private lemma exists_strict_maoii_cutoff_of_oscillating (N : ℕ) (hN : 2 ≤ N) {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (habs : 1 - r < |p - r|) (hvol : IsVolatileSource N p r) (j₀ : ℕ) :
    ∃ τ : ℝ, ∀ j : ℕ,
      (maoiiSeq N p r j < τ ↔ maoiiSeq N p r j < maoiiSeq N p r j₀ ∨ j = j₀) := by
  have heven := maoiiSeq_even_strictMono N hN hp hr hr1 hpr habs
  have hodd := maoiiSeq_odd_strictAnti N hN hp hr hr1 hpr habs hvol
  have heo := maoiiSeq_even_lt_odd N hN hp hr hr1 hpr habs hvol
  rcases Nat.even_or_odd j₀ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring]
    refine ⟨(maoiiSeq N p r (2 * k) + maoiiSeq N p r (2 * (k + 1))) / 2, fun j ↦ ?_⟩
    have hstep := heven (Nat.lt_succ_self k)
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by ring]
      rcases lt_trichotomy m k with hlt | rfl | hgt
      · exact ⟨fun _ ↦ Or.inl (heven hlt), fun _ ↦ by linarith [heven hlt]⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by linarith⟩
      · have hm := heven.monotone (Nat.succ_le_of_lt hgt)
        exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ h.elim (fun _ ↦ by linarith) (by omega)⟩
    · have hm := heo (k + 1) m
      exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ h.elim (fun _ ↦ by linarith) (by omega)⟩
  · cases k with
    | zero =>
      refine ⟨maoiiSeq N p r 1 + 1, fun j ↦ ?_⟩
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by ring]
        exact ⟨fun _ ↦ Or.inl (heo m 0), fun _ ↦ by linarith [heo m 0]⟩
      · cases m with
        | zero => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by norm_num⟩
        | succ m =>
          have hm := hodd (Nat.succ_pos m)
          exact ⟨fun _ ↦ Or.inl hm, fun _ ↦ by norm_num at hm; linarith⟩
    | succ k' =>
      refine ⟨(maoiiSeq N p r (2 * (k' + 1) + 1) + maoiiSeq N p r (2 * k' + 1)) / 2, fun j ↦ ?_⟩
      have hstep := hodd (Nat.lt_succ_self k')
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by ring]
        exact ⟨fun _ ↦ Or.inl (heo m (k' + 1)), fun _ ↦ by linarith [heo m (k' + 1)]⟩
      · rcases lt_trichotomy m (k' + 1) with hlt | rfl | hgt
        · have hm := hodd.antitone (Nat.lt_succ_iff.mp hlt)
          exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ h.elim (fun _ ↦ by linarith) (by omega)⟩
        · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by linarith⟩
        · exact ⟨fun _ ↦ Or.inl (hodd hgt), fun _ ↦ by linarith [hodd hgt]⟩

/-- In the oscillating volatile regime, a decreasing-threshold causal policy minimizes both
`Filter.limsup` and `Filter.liminf` of the average expected cost over all `CausalPolicy N`. -/
theorem optimal_causalPolicy_of_oscillating (N : ℕ) (hN : 2 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁
    ∃ (θ τ : ℝ),
      let φStar := policyOfActive N (fun j ↦ decide (maoiiSeq N p r j < τ))
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φStar lam t ω ∂μ) atTop (𝓝 θ) ∧
      Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φStar lam t ω ∂μ) atTop = θ ∧
      Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φStar lam t ω ∂μ) atTop = θ ∧
      ∀ ψ : CausalPolicy N,
        θ ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
          ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ) atTop ∧
        θ ≤ Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
          ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ) atTop := by
  have : NeZero N := ⟨by omega⟩; intro _ μ
  obtain ⟨θ, V, τ₀, hV0, hVK, _, hBell, hτ₀⟩ :=
    average_bellman_decreasing_threshold_of_oscillating N hN p r hp hr hr1 hpr habs hvol ρ
      hρ₀ hρ₁ lam hlam
  have hlb : ∀ ψ : CausalPolicy N,
      θ ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ) atTop ∧
      θ ≤ Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ) atTop := fun ψ ↦ by
    obtain ⟨h1, _, h3⟩ := avgCost_bellman_limsup_lower_bound μ₀ p r hp hr hr1 hpr ρ hρ₀.le hρ₁
      lam hlam θ V ((1 / r + lam) / ρ) hV0 hVK hBell ψ
    exact ⟨h1, h3⟩
  have hex_tau : ∃ τ : ℝ, ∀ j : ℕ,
      (maoiiSeq N p r j < τ → avgActionDiff V ρ lam j ≤ 0) ∧
      (τ ≤ maoiiSeq N p r j → 0 ≤ avgActionDiff V ρ lam j) := by
    by_cases heq : ∃ j₀ : ℕ, maoiiSeq N p r j₀ = τ₀ ∧ avgActionDiff V ρ lam j₀ ≤ 0
    · obtain ⟨j₀, hj₀_eq, hj₀_le⟩ := heq
      obtain ⟨τ, hτ_iff⟩ :=
        exists_strict_maoii_cutoff_of_oscillating N hN hp hr hr1 hpr habs hvol j₀
      refine ⟨τ, fun j ↦ ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩⟩
      · rcases (hτ_iff j).mp hlt with hlt₀ | rfl
        · exact (hτ₀ j).1 (hj₀_eq ▸ hlt₀)
        · exact hj₀_le
      · have hnot : ¬(maoiiSeq N p r j < τ₀ ∨ j = j₀) := by
          rw [← hj₀_eq]; exact mt (hτ_iff j).mpr (not_lt.mpr hge)
        push Not at hnot
        have hgt₀ : τ₀ < maoiiSeq N p r j := by
          rcases lt_trichotomy (maoiiSeq N p r j) τ₀ with h1 | h2 | h3
          · linarith [hnot.1]
          · have hmem : maoiiSeq N p r j < τ := by
              rw [h2, ← hj₀_eq]; exact (hτ_iff j₀).mpr (Or.inr rfl)
            rcases (hτ_iff j).mp hmem with hlt' | heq'
            · linarith [hj₀_eq]
            · exact absurd heq' hnot.2
          · exact h3
        exact ((hτ₀ j).2 hgt₀).le
    · push Not at heq
      refine ⟨τ₀, fun j ↦ ⟨(hτ₀ j).1, fun hge ↦ ?_⟩⟩
      rcases lt_or_eq_of_le hge with hgt | heq_j
      · exact ((hτ₀ j).2 hgt).le
      · exact (heq j heq_j.symm).le
  obtain ⟨τ, hτ⟩ := hex_tau
  have hg := policyOfActive_avgCost_tendsto μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁
    (fun j ↦ decide (maoiiSeq N p r j < τ)) lam θ V ((1 / r + lam) / ρ) hVK hBell fun j ↦
      ⟨fun hj ↦ by
        have hdiff := (hτ j).1 (of_decide_eq_true hj); rw [avgActionDiff_def] at hdiff; linarith,
       fun hj ↦ by
        have hdiff := (hτ j).2 (not_lt.mp (of_decide_eq_false hj))
        rw [avgActionDiff_def] at hdiff; linarith⟩
  exact ⟨θ, τ, hg.2.1, hg.2.2.1, hg.2.2.2, hlb⟩

/-- An attaining causal policy meeting a universal `liminf`/`limsup` lower bound pins both
`⨅ ψ, Filter.limsup (avg ψ) atTop` and `⨅ ψ, Filter.liminf (avg ψ) atTop` to `cStar`. -/
theorem ciInf_avgCost_eq_of_attain {N : ℕ} (avg : CausalPolicy N → ℕ → ℝ) (φ : CausalPolicy N)
    (cStar : ℝ) (hsup : Filter.limsup (avg φ) atTop = cStar)
    (hinf : Filter.liminf (avg φ) atTop = cStar)
    (hlb : ∀ ψ : CausalPolicy N, cStar ≤ Filter.liminf (avg ψ) atTop ∧
      cStar ≤ Filter.limsup (avg ψ) atTop) :
    (⨅ ψ : CausalPolicy N, Filter.limsup (avg ψ) atTop) = cStar ∧
    (⨅ ψ : CausalPolicy N, Filter.liminf (avg ψ) atTop) = cStar := by
  have : Nonempty (CausalPolicy N) := ⟨φ⟩
  have hbdd_sup : BddBelow (Set.range fun ψ : CausalPolicy N ↦ Filter.limsup (avg ψ) atTop) :=
    ⟨cStar, by rintro _ ⟨ψ, rfl⟩; exact (hlb ψ).2⟩
  have hbdd_inf : BddBelow (Set.range fun ψ : CausalPolicy N ↦ Filter.liminf (avg ψ) atTop) :=
    ⟨cStar, by rintro _ ⟨ψ, rfl⟩; exact (hlb ψ).1⟩
  exact ⟨le_antisymm ((ciInf_le hbdd_sup φ).trans_eq hsup) (le_ciInf fun ψ ↦ (hlb ψ).2),
    le_antisymm ((ciInf_le hbdd_inf φ).trans_eq hinf) (le_ciInf fun ψ ↦ (hlb ψ).1)⟩

private lemma liminf_avgCost_ge_of_potential_le {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (active : ℕ → Bool) (c' V : ℕ → ℝ) (Vmin Vmax lam θ : ℝ)
    (hV : ∀ j, Vmin ≤ V j ∧ V j ≤ Vmax)
    (hstep : ∀ j, θ + V j = c' j +
      if active j then lam + ρ * V 0 + (1 - ρ) * V (j + 1) else V (j + 1))
    (hle : ∀ j, c' j ≤ maoiiSeq N p r j) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁
    let φ := policyOfActive N active
    θ ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) atTop ∧
    θ ≤ Filter.limsup (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ) atTop := by
  intro μ φ
  let avg : ℕ → ℝ := fun T ↦
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ
  let C : ℝ := (Vmax - Vmin) + |lam|
  have havg_ge : ∀ T : ℕ, 1 ≤ T → θ - C / (T : ℝ) ≤ avg T := fun T hT ↦ by
    have hpot := interval_markov_potential_bound μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁
      c' V Vmin Vmax lam θ hV φ 0 T fun t _ _ ω ↦ by
        dsimp only; rw [policyOfActive_act_obsHistory]; exact hstep _
    dsimp only at hpot
    rw [Nat.Ico_zero_eq_range, Nat.sub_zero, Finset.sum_add_distrib] at hpot
    have hpot_lo := (abs_le.mp hpot).1
    have hc_le : ∑ t ∈ Finset.range T, ∫ ω, c' (ageIndex φ t ω) ∂μ ≤
        ∑ t ∈ Finset.range T, ∫ ω, maoiiSeq N p r (ageIndex φ t ω) ∂μ :=
      Finset.sum_le_sum fun t _ ↦ integral_mono (integrable_comp_ageIndex φ c' t)
        (integrable_comp_ageIndex φ (maoiiSeq N p r) t) fun ω ↦ hle _
    have hbd := (abs_le.mp (act_boundary_diff_abs_le μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁ φ lam T)).1
    have hstage : ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ =
        (∑ t ∈ Finset.range T, ∫ ω, maoiiSeq N p r (ageIndex φ t ω) ∂μ) +
        ∑ t ∈ Finset.range T, ∫ ω, (if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω)
          (fun s ↦ channelGood N s ω) t) then lam else 0) ∂μ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦
        integral_policyStageCost_eq μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁ φ lam t
    have hsum_ge : (T : ℝ) * θ - C ≤ ∑ t ∈ Finset.range T, ∫ ω, policyStageCost φ lam t ω ∂μ := by
      dsimp only [C]; linarith
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    dsimp only [avg]
    rw [show θ - C / (T : ℝ) = (1 / (T : ℝ)) * ((T : ℝ) * θ - C) by field_simp]
    exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have htend : Tendsto (fun T : ℕ ↦ θ - C / (T : ℝ)) atTop (𝓝 θ) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := θ)).sub
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  obtain ⟨hbu, _, hli_le⟩ := avgCost_liminf_le_limsup μ₀ p r hp hr hr1 hpr ρ hρ₀ hρ₁ lam φ
  have hli : θ ≤ Filter.liminf avg atTop := by
    rw [← htend.liminf_eq]
    exact Filter.liminf_le_liminf (eventually_atTop.mpr ⟨1, havg_ge⟩)
      htend.isBoundedUnder_ge hbu.isCoboundedUnder_ge
  exact ⟨hli, hli.trans hli_le⟩

private lemma erratum1_maoii_eq (j : ℕ) :
    maoiiSeq 2 (1 / 10) (9 / 10) j =
      (5 / 9 : ℝ) - (4 / 9) * (-4 / 5) ^ j - (1 / 9) * (1 / 10) ^ j := by
  rw [maoiiSeq_eq 2 le_rfl (by norm_num) (by norm_num) j]
  simp only [pow_succ]; ring

private lemma erratum1_maoii_lt_iff_even (j : ℕ) :
    maoiiSeq 2 (1 / 10) (9 / 10) j < 5 / 9 ↔ Even j := by
  rw [erratum1_maoii_eq]
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [h2k, pow_mul, pow_mul]
    have h1 : (0 : ℝ) < ((-4 / 5 : ℝ) ^ 2) ^ k := by positivity
    have h2 : (0 : ℝ) ≤ ((1 / 10 : ℝ) ^ 2) ^ k := by positivity
    exact ⟨fun _ ↦ even_two_mul k, fun _ ↦ by linarith⟩
  · rw [pow_succ, pow_mul, pow_succ, pow_mul]
    have hpow : ((1 / 10 : ℝ) ^ 2) ^ k ≤ ((-4 / 5 : ℝ) ^ 2) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hpos : (0 : ℝ) < ((-4 / 5 : ℝ) ^ 2) ^ k := by positivity
    exact ⟨fun h ↦ by linarith, fun he ↦ absurd he (by simp)⟩

private def erratum1EvenPot (j : ℕ) : ℝ :=
  if Even j then
    (5170 / 10149 : ℝ) - (20 / 51) * (16 / 25) ^ (j / 2) - (70 / 597) * (1 / 100) ^ (j / 2)
  else
    (83102 / 152235 : ℝ) + (16 / 153) * (16 / 25) ^ (j / 2) - (22 / 1791) * (1 / 100) ^ (j / 2)

private def erratum1AllPot (j : ℕ) : ℝ :=
  (520 / 1197 : ℝ) - (20 / 63) * (-4 / 5) ^ j - (20 / 171) * (1 / 10) ^ j

private def erratum1Passive0Pot : ℕ → ℝ
  | 0 => 0
  | 1 => 53 / 100
  | 2 => 1 / 5
  | j => (2 / 5 : ℝ) - (5 / 18) * (-4 / 5) ^ j

/-- **Erratum 1 counterexample (Theorem 4, undiscounted average cost)**: at `N = 2`, `p = 1/10`,
`r = 9/10`, `ρ = 1/2`, and `λ = 1/5` (which satisfies `IsVolatileSource 2 (1/10) (9/10)` and the
oscillating condition `1 - r < |p - r|`), the decreasing-threshold policy
`a_j < 5/9` attains exact undiscounted average cost `26341 / 50745 ≈ 0.51909`, strictly beating
every monotone-in-`a_j` stationary policy (including every increasing threshold policy `a_j ≥ τ`,
`a_j > τ`, and `neverTransmitPolicy`) as well as every age-index threshold policy
`thresholdCausalPolicy 2 n` (`liminf ≥ 527 / 1000 = 0.527 > 26341 / 50745`). -/
theorem erratum1_avgCost_counterexample (μ₀ : Measure (Fin 2)) [IsProbabilityMeasure μ₀] :
    let μ := jointMeasure 2 μ₀ (1 / 10) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) (by norm_num) (by norm_num)
    let avg : CausalPolicy 2 → ℕ → ℝ := fun ψ T ↦
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ (1 / 5) t ω ∂μ
    let φStar := policyOfActive 2 (fun j ↦ decide (maoiiSeq 2 (1 / 10) (9 / 10) j < 5 / 9))
    IsVolatileSource 2 (1 / 10) (9 / 10) ∧
    1 - (9 / 10 : ℝ) < |(1 / 10 : ℝ) - 9 / 10| ∧
    Tendsto (avg φStar) atTop (𝓝 (26341 / 50745)) ∧
    Filter.limsup (avg φStar) atTop = 26341 / 50745 ∧
    Filter.liminf (avg φStar) atTop = 26341 / 50745 ∧
    (∀ active : ℕ → Bool,
      (∀ i j : ℕ, maoiiSeq 2 (1 / 10) (9 / 10) i ≤ maoiiSeq 2 (1 / 10) (9 / 10) j →
        active i = true → active j = true) →
      (26341 / 50745 : ℝ) < Filter.liminf (avg (policyOfActive 2 active)) atTop ∧
      (26341 / 50745 : ℝ) < Filter.limsup (avg (policyOfActive 2 active)) atTop) ∧
    (∀ n : ℕ,
      (26341 / 50745 : ℝ) < Filter.liminf (avg (thresholdCausalPolicy 2 n)) atTop ∧
      (26341 / 50745 : ℝ) < Filter.limsup (avg (thresholdCausalPolicy 2 n)) atTop) := by
  intro μ avg φStar
  have hvol : IsVolatileSource 2 (1 / 10) (9 / 10) := by
    rw [isVolatileSource_iff]; norm_num
  have hosc : 1 - (9 / 10 : ℝ) < |(1 / 10 : ℝ) - 9 / 10| := by norm_num
  have hVe_bd : ∀ j : ℕ, (-1 : ℝ) ≤ erratum1EvenPot j ∧ erratum1EvenPot j ≤ 2 := fun j ↦ by
    have h1 : (0 : ℝ) ≤ (16 / 25 : ℝ) ^ (j / 2) := by positivity
    have h2 : (16 / 25 : ℝ) ^ (j / 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ (j / 2) := by positivity
    have h4 : (1 / 100 : ℝ) ^ (j / 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold erratum1EvenPot; split_ifs <;> constructor <;> linarith
  have hVe0 : erratum1EvenPot 0 = 0 := by unfold erratum1EvenPot; norm_num
  have hVe_step : ∀ j : ℕ, (26341 / 50745 : ℝ) + erratum1EvenPot j =
      maoiiSeq 2 (1 / 10) (9 / 10) j +
        if decide (maoiiSeq 2 (1 / 10) (9 / 10) j < 5 / 9) then
          (1 / 5 : ℝ) + (1 / 2) * erratum1EvenPot 0 + (1 / 2) * erratum1EvenPot (j + 1)
        else erratum1EvenPot (j + 1) := fun j ↦ by
    rw [hVe0]; simp only [decide_eq_true_eq]
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ite_eq_left ((erratum1_maoii_lt_iff_even (k + k)).mpr ⟨k, rfl⟩)]
      have h2k : k + k = 2 * k := by ring
      simp only [erratum1_maoii_eq, h2k]
      have hno : ¬ Even (2 * k + 1) := by simp
      simp only [erratum1EvenPot, even_two_mul, ↓reduceIte, hno,
        show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, pow_mul]
      norm_num; ring
    · rw [ite_eq_right (mt (erratum1_maoii_lt_iff_even (2 * k + 1)).mp (by simp))]
      simp only [erratum1_maoii_eq]
      have hno : ¬ Even (2 * k + 1) := by simp
      have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      simp only [erratum1EvenPot, hno, ↓reduceIte, hev, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ, pow_mul]
      norm_num; ring
  have hstar := stageCost_cesaro_of_shifted_bound μ₀ (1 / 10) (9 / 10) (by norm_num) (by norm_num)
    (by norm_num) (1 / 2) (by norm_num) (by norm_num) φStar (1 / 5) (26341 / 50745) 3 fun T ↦ by
      have hpot := interval_markov_potential_bound μ₀ (1 / 10) (9 / 10) (by norm_num) (by norm_num)
        (by norm_num) (1 / 2) (by norm_num) (by norm_num) (maoiiSeq 2 (1 / 10) (9 / 10))
        erratum1EvenPot (-1) 2 (1 / 5) (26341 / 50745) hVe_bd φStar 0 T fun t _ _ ω ↦ by
          dsimp only; rw [policyOfActive_act_obsHistory, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
          exact hVe_step _
      simpa only [Nat.Ico_zero_eq_range, Nat.sub_zero, sub_neg_eq_add,
        show (2 : ℝ) + 1 = 3 by norm_num] using hpot
  have hall_lim : (527 / 1000 : ℝ) ≤ Filter.liminf (avg (policyOfActive 2 (fun _ ↦ true))) atTop ∧
      (527 / 1000 : ℝ) ≤ Filter.limsup (avg (policyOfActive 2 (fun _ ↦ true))) atTop := by
    have hVa_bd : ∀ j : ℕ, (-1 : ℝ) ≤ erratum1AllPot j ∧ erratum1AllPot j ≤ 2 := fun j ↦ by
      have h1 : |(-4 / 5 : ℝ) ^ j| ≤ 1 := by
        rw [abs_pow, show |(-4 / 5 : ℝ)| = 4 / 5 by norm_num]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ j := by positivity
      have h3 : (1 / 10 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1' := abs_le.mp h1
      unfold erratum1AllPot; constructor <;> linarith
    have hVa0 : erratum1AllPot 0 = 0 := by unfold erratum1AllPot; norm_num
    have hVa_step : ∀ j : ℕ, (358 / 665 : ℝ) + erratum1AllPot j =
        maoiiSeq 2 (1 / 10) (9 / 10) j +
          ((1 / 5 : ℝ) + (1 / 2) * erratum1AllPot 0 + (1 - 1 / 2) * erratum1AllPot (j + 1)) :=
      fun j ↦ by rw [erratum1_maoii_eq, hVa0]; unfold erratum1AllPot; simp only [pow_succ]; ring
    have hall := liminf_avgCost_ge_of_potential_le μ₀ (1 / 10) (9 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ true)
      (maoiiSeq 2 (1 / 10) (9 / 10)) erratum1AllPot (-1) 2 (1 / 5) (358 / 665) hVa_bd
      (fun j ↦ by simpa using hVa_step j) (fun _ ↦ le_rfl)
    exact ⟨(by norm_num : (527 / 1000 : ℝ) ≤ 358 / 665).trans hall.1,
      (by norm_num : (527 / 1000 : ℝ) ≤ 358 / 665).trans hall.2⟩
  have hpas0_lim : ∀ active : ℕ → Bool, active 0 = false →
      (527 / 1000 : ℝ) ≤ Filter.liminf (avg (policyOfActive 2 active)) atTop ∧
      (527 / 1000 : ℝ) ≤ Filter.limsup (avg (policyOfActive 2 active)) atTop := fun active h0 ↦ by
    have hW_bd : ∀ j : ℕ, (0 : ℝ) ≤ erratum1Passive0Pot j ∧ erratum1Passive0Pot j ≤ 1 := fun j ↦ by
      match j with
      | 0 => simp [erratum1Passive0Pot]
      | 1 => norm_num [erratum1Passive0Pot]
      | 2 => norm_num [erratum1Passive0Pot]
      | k + 3 =>
        have h1 : |(-4 / 5 : ℝ) ^ (k + 3)| ≤ 1 := by
          rw [abs_pow, show |(-4 / 5 : ℝ)| = 4 / 5 by norm_num]
          exact pow_le_one₀ (by norm_num) (by norm_num)
        have h1' := abs_le.mp h1
        simp only [erratum1Passive0Pot]; constructor <;> linarith
    let c' : ℕ → ℝ := fun j ↦ (527 / 1000 : ℝ) + erratum1Passive0Pot j -
      if active j then (1 / 5 : ℝ) + (1 / 2) * erratum1Passive0Pot 0 +
        (1 - 1 / 2) * erratum1Passive0Pot (j + 1)
      else erratum1Passive0Pot (j + 1)
    refine liminf_avgCost_ge_of_potential_le μ₀ (1 / 10) (9 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num) active c' erratum1Passive0Pot
      0 1 (1 / 5) (527 / 1000) hW_bd (fun j ↦ by dsimp only [c']; ring) fun j ↦ ?_
    dsimp only [c']; rw [erratum1_maoii_eq]
    match j with
    | 0 => rw [h0]; norm_num [erratum1Passive0Pot]
    | 1 => cases active 1 <;> norm_num [erratum1Passive0Pot]
    | 2 => cases active 2 <;> norm_num [erratum1Passive0Pot]
    | k + 3 =>
      have h45 : |(-4 / 5 : ℝ) ^ (k + 3)| ≤ 64 / 125 := by
        rw [abs_pow, show |(-4 / 5 : ℝ)| = 4 / 5 by norm_num,
          show (64 / 125 : ℝ) = (4 / 5) ^ 3 by norm_num]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h10 : (1 / 10 : ℝ) ^ (k + 3) ≤ 1 / 1000 := by
        rw [show (1 / 1000 : ℝ) = (1 / 10) ^ 3 by norm_num]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h45' := abs_le.mp h45
      have hp1 : (-4 / 5 : ℝ) ^ (k + 3 + 1) = (-4 / 5 : ℝ) ^ (k + 3) * (-4 / 5) := pow_succ _ _
      cases active (k + 3) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, erratum1Passive0Pot, hp1] <;> linarith
  have hgap : (26341 / 50745 : ℝ) < 527 / 1000 := by norm_num
  refine ⟨hvol, hosc, hstar.2.1, hstar.2.2.1, hstar.2.2.2, fun active hmono ↦ ?_, fun n ↦ ?_⟩
  · cases h0 : active 0
    · exact ⟨hgap.trans_le (hpas0_lim active h0).1, hgap.trans_le (hpas0_lim active h0).2⟩
    · have hall_eq : active = fun _ ↦ true := funext fun j ↦ by
        have h0j : maoiiSeq 2 (1 / 10) (9 / 10) 0 ≤ maoiiSeq 2 (1 / 10) (9 / 10) j := by
          rw [maoiiSeq_zero]; exact maoiiSeq_nonneg 2 (by norm_num) (by norm_num) (by norm_num) j
        exact hmono 0 j h0j h0
      rw [hall_eq]; exact ⟨hgap.trans_le hall_lim.1, hgap.trans_le hall_lim.2⟩
  · cases n with
    | zero =>
      have hpol : thresholdCausalPolicy 2 0 = policyOfActive 2 (fun _ ↦ true) :=
        congrArg (policyOfActive 2) (funext fun j ↦ by simp)
      rw [hpol]; exact ⟨hgap.trans_le hall_lim.1, hgap.trans_le hall_lim.2⟩
    | succ n =>
      have hpol : thresholdCausalPolicy 2 (n + 1) =
          policyOfActive 2 (fun j ↦ decide (n + 1 ≤ j)) := rfl
      rw [hpol]
      have h0 : decide (n + 1 ≤ 0) = false := by simp
      exact ⟨hgap.trans_le (hpas0_lim _ h0).1, hgap.trans_le (hpas0_lim _ h0).2⟩

end BellmanAttainment

end Papers.arxiv_2210_09681

end
