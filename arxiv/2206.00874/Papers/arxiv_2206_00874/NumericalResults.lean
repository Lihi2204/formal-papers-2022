module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Wang, He Chen, "Age of Information in
   Reservation Multi-Access Networks with Stochastic Arrivals", arXiv:2206.00874 (v1),
   https://arxiv.org/abs/2206.00874. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00874.AverageAoI
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV Analytical Regimes, Bounds, and Benchmarks (`arXiv:2206.00874v1`)

This module formalizes the analytical specializations, asymptotic regimes, contention trade-offs,
lower bounds, and benchmark witnesses corresponding to Section IV (*Numerical results*,
, Figure 3 , Table I ) of Qian Wang and He Chen,
*Age of Information in Reservation Multi-Access Networks with Stochastic Arrivals*
(`arXiv:2206.00874v1`), proved under standard Lean axioms:

* **Basic physical bounds**: `successProbFormula_le_one`, `two_le_expectedTransSlot`,
  `lower_bound_le_averageAoI`, `averageAoI_pos`.
* **Single-user regime ($N = 1$)**: `successProbFormula_one_user`,
  `dataSlotProbFormula_one_user_two`, `dataSlotProbFormula_one_user_of_three_le`,
  `averageAoI_one_user`, `averageAoI_one_user_strictAntiOn_gamma`,
  `averageAoI_one_user_le_of_gamma_le_one`.
* **Low-reservation asymptotics**: `averageAoI_tendsto_atTop_nhdsWithin_zero`.
* **Two-user contention trade-off and $V$-monotonicity**: `successProbFormula_two_user_one_slot`,
  `dataSlotProbFormula_two_user_one_slot`, `two_user_averageAoI_interior_lt_one`,
  `successProbFormula_two_user_two_slots`, `successProbFormula_two_user_ge_three`,
  `dataSlotProbFormula_two_user_two`, `dataSlotProbFormula_two_user_three`,
  `dataSlotProbFormula_two_user_of_four_le`, `averageAoI_two_user_strictAnti_V`.
* **Universal single-mini-slot dominance ($V \ge 1$ vs. $V = 1$)**: `szpankowskiProb_succ_one_one`,
  `successProbFormula_one_miniSlot`, `dataSlotProbFormula_one_miniSlot_two`,
  `dataSlotProbFormula_one_miniSlot_of_three_le`, `sum_dataSlotProb_three_le_le_diff`,
  `successProbFormula_one_miniSlot_le`, `averageAoI_le_one_miniSlot`.
* **Non-degenerate system benchmark witnesses**: `fig3_benchmark_averageAoI_eq`,
  `two_user_benchmark_averageAoI_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00874

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-! ### Analytical Specializations, Asymptotics, Bounds, and System Witnesses -/

/-- The conditional transmission success probability `successProbFormula` is bounded above by $1$
on the physical parameter domain. -/
theorem successProbFormula_le_one (N M V : ℕ) (hN : 1 ≤ N) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    successProbFormula N M V ρ γ ≤ 1 := by
  let u : Fin N := ⟨0, by omega⟩
  rw [← lemma1_successProb N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 u, cond_measureReal_apply]
  exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left) measureReal_nonneg

/-- Conditioned on successful transmission, the expected transmission slot offset satisfies
$\mathbb{E}[\alpha] \ge 2$ because data slots begin at index $\alpha = 2$. -/
theorem two_le_expectedTransSlot (N M V : ℕ) (hN : 1 ≤ N) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) :
    2 ≤ (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) /
      successProbFormula N M V ρ γ := by
  let u : Fin N := ⟨0, by omega⟩
  let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  let s : Set (FrameOutcome N M V) := {ω | succeeds ω u = true}
  have hμs_pos : 0 < μ.real s := by
    change 0 < μ.real {ω | succeeds ω u = true}
    rw [prob_succeeds]
    have hp_pos : 0 < packetAvailProb M ρ := packetAvailProb_pos (by omega) hρ0 hρ1
    positivity
  have hμs_ne : μ s ≠ 0 := by
    intro h0
    simp [measureReal_def, h0] at hμs_pos
  have : IsProbabilityMeasure (μ[|s]) := ProbabilityTheory.cond_isProbabilityMeasure hμs_ne
  rw [← expected_transmissionOffset_cond_succeeds N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u]
  have h_ae : ∀ᵐ ω ∂(μ[|s]), (2 : ℝ) ≤ (transmissionOffset ω u : ℝ) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem MeasurableSet.of_discrete] with ω hω
    exact_mod_cast (transmissionOffset_mem_Icc hω).1
  calc
    (2 : ℝ) = ∫ _ : FrameOutcome N M V, (2 : ℝ) ∂(μ[|s]) := by
      rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, (transmissionOffset ω u : ℝ) ∂(μ[|s]) :=
      integral_mono_ae (integrable_const (2 : ℝ)) Integrable.of_finite h_ae

/-- In a single-user system ($N = 1$) with frame length $2 \le M$ and $0 < V$ reservation
mini-slots, there are no competing users, so a reservation attempt always succeeds with
probability $p_s = 1$. -/
theorem successProbFormula_one_user (M V : ℕ) (ρ γ : ℝ) (hM : 2 ≤ M) (hV : 0 < V) :
    successProbFormula 1 M V ρ γ = 1 := by
  have hminV : min V 1 = 1 := Nat.min_eq_right hV
  have hM1 : 1 ≤ M - 1 := by omega
  simp [successProbFormula_def, hminV, szpankowskiProb_one_one hV, hM1]

/-- In a single-user system ($N = 1$) with $0 < V$ reservation mini-slots, a user making a
reservation is always assigned the first data slot ($\alpha = 2$) with probability
$\varphi_2 = 1$. -/
theorem dataSlotProbFormula_one_user_two (M V : ℕ) (ρ γ : ℝ) (hV : 0 < V) :
    dataSlotProbFormula 1 M V ρ γ 2 = 1 := by
  have hminV : min V 1 = 1 := Nat.min_eq_right hV
  simp [dataSlotProbFormula_def, hminV, szpankowskiProb_one_one hV]

/-- In a single-user system ($N = 1$), no data slot $\alpha \ge 3$ is ever needed since the sole
reserving user is always assigned the first data slot ($\alpha = 2$). -/
theorem dataSlotProbFormula_one_user_of_three_le (M V : ℕ) (ρ γ : ℝ) {α : ℕ} (hα : 3 ≤ α) :
    dataSlotProbFormula 1 M V ρ γ α = 0 := by
  have hIcc : Finset.Icc (α - 1) (min V 1) = ∅ := Finset.Icc_eq_empty (by omega)
  simp [dataSlotProbFormula_def, hIcc]

/-- Closed-form Average AoI in a single-user ($N = 1$) FSA-RD system with $2 \le M$ and $0 < V$:
because $p_s = 1$ and $\mathbb{E}[\alpha] = 2$ regardless of the number of mini-slots $V \ge 1$,
$$\bar{\Delta} = \frac{M}{\gamma (1 - (1 - \rho)^M)} - \frac{M (1 - \rho)^M}{1 - (1 - \rho)^M}
+ \frac{1}{\rho} - \frac{M + 1}{2} + 2.$$ -/
theorem averageAoI_one_user (M V : ℕ) (ρ γ : ℝ) (hM : 2 ≤ M) (hV : 0 < V) :
    averageAoI 1 M V ρ γ =
      (M : ℝ) / (γ * (1 - (1 - ρ) ^ M)) -
        (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) +
        1 / ρ - ((M : ℝ) + 1) / 2 + 2 := by
  have h_split : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
    ext α
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h_notMem : (2 : ℕ) ∉ Finset.Icc 3 M := by simp
  have h_rest : ∑ x ∈ Finset.Icc 3 M, dataSlotProbFormula 1 M V ρ γ x * (x : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [dataSlotProbFormula_one_user_of_three_le M V ρ γ (Finset.mem_Icc.mp hx).1, zero_mul]
  have h_sum :
      ∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula 1 M V ρ γ α * (α : ℝ) = 2 := by
    rw [h_split, Finset.sum_insert h_notMem, dataSlotProbFormula_one_user_two M V ρ γ hV, h_rest]
    norm_num
  rw [averageAoI_def, successProbFormula_one_user M V ρ γ hM hV, h_sum, mul_one, div_one]

/-- In the collision-free single-user regime ($N = 1$), `averageAoI 1 M V ρ γ` is strictly
decreasing in the reservation probability $\gamma \in (0, \infty)$ for $2 \le M$, $0 < V$, and
$0 < \rho < 1$. -/
theorem averageAoI_one_user_strictAntiOn_gamma (M V : ℕ) (ρ : ℝ)
    (hM : 2 ≤ M) (hV : 0 < V) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    StrictAntiOn (fun γ : ℝ ↦ averageAoI 1 M V ρ γ) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  rw [Set.mem_Ioi] at hγ₁ hγ₂
  dsimp only
  rw [averageAoI_one_user M V ρ γ₁ hM hV, averageAoI_one_user M V ρ γ₂ hM hV]
  have hM0 : 0 < M := by omega
  have hp_pos : 0 < 1 - (1 - ρ) ^ M := by
    rw [← packetAvailProb_def]
    exact packetAvailProb_pos hM0 hρ0 hρ1.le
  have hM_real : 0 < (M : ℝ) := by positivity
  have h_div :
      (M : ℝ) / (γ₂ * (1 - (1 - ρ) ^ M)) < (M : ℝ) / (γ₁ * (1 - (1 - ρ) ^ M)) :=
    div_lt_div_of_pos_left hM_real (mul_pos hγ₁ hp_pos)
      (mul_lt_mul_of_pos_right hlt hp_pos)
  linarith

/-- Consequently, in the single-user regime ($N = 1$), setting $\gamma = 1$ (always reserving
whenever an update is available) uniquely minimizes `averageAoI 1 M V ρ γ` over
$\gamma \in (0, 1]$. -/
theorem averageAoI_one_user_le_of_gamma_le_one (M V : ℕ) (ρ γ : ℝ)
    (hM : 2 ≤ M) (hV : 0 < V) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    averageAoI 1 M V ρ 1 ≤ averageAoI 1 M V ρ γ :=
  (averageAoI_one_user_strictAntiOn_gamma M V ρ hM hV hρ0 hρ1).antitoneOn
    (Set.mem_Ioi.mpr hγ0) (Set.mem_Ioi.mpr zero_lt_one) hγ1

/-- Asymptotic divergence as $\gamma \to 0^+$: for any multi-access system with $0 < N$,
$2 \le M$, $0 < V$, and $0 < \rho < 1$, the Average AoI diverges to $+\infty$ as the reservation
probability $\gamma \to 0^+$. -/
theorem averageAoI_tendsto_atTop_nhdsWithin_zero (N M V : ℕ) (ρ : ℝ)
    (hN : 0 < N) (hM : 2 ≤ M) (hV : 0 < V) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun γ : ℝ ↦ averageAoI N M V ρ γ)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hM0 : 0 < M := by omega
  have hp_pos' : 0 < 1 - (1 - ρ) ^ M := by
    rw [← packetAvailProb_def]
    exact packetAvailProb_pos hM0 hρ0 hρ1.le
  set C : ℝ := max B 0 + (M : ℝ) / (1 - (1 - ρ) ^ M) + ((M : ℝ) + 1) / 2 + 1
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := min 1 ((M : ℝ) / (C * (1 - (1 - ρ) ^ M)))
  have hδ_pos : 0 < δ := by
    unfold δ
    positivity
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with γ hγ_ball hγ_pos
  rw [Set.mem_Ioi] at hγ_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ_pos] at hγ_ball
  have hγ_le_one : γ ≤ 1 := le_of_lt (lt_of_lt_of_le hγ_ball (min_le_left _ _))
  have hγ_lt_bound : γ < (M : ℝ) / (C * (1 - (1 - ρ) ^ M)) :=
    lt_of_lt_of_le hγ_ball (min_le_right _ _)
  set p_s := successProbFormula N M V ρ γ
  have hps_pos : 0 < p_s :=
    successProbFormula_pos N M V hN hM hV ρ hρ0 hρ1.le γ hγ_pos hγ_le_one
      (Or.inr (Or.inr (Or.inl hρ1)))
  have hps_le : p_s ≤ 1 :=
    successProbFormula_le_one N M V hN hM hV ρ hρ0 hρ1.le γ hγ_pos hγ_le_one
  have hα_ge :
      2 ≤ (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) / p_s :=
    two_le_expectedTransSlot N M V hN hM hV ρ hρ0 hρ1.le γ hγ_pos hγ_le_one hps_pos
  have hqp_pos : 0 < γ * p_s * (1 - (1 - ρ) ^ M) := by positivity
  have hqp_lt : γ * p_s * (1 - (1 - ρ) ^ M) < (M : ℝ) / C := by
    have h1 : γ * p_s * (1 - (1 - ρ) ^ M) ≤ γ * 1 * (1 - (1 - ρ) ^ M) := by
      have hmul : γ * p_s ≤ γ * 1 := mul_le_mul_of_nonneg_left hps_le hγ_pos.le
      exact mul_le_mul_of_nonneg_right hmul hp_pos'.le
    have h2 : γ * (1 - (1 - ρ) ^ M) < (M : ℝ) / C := by
      rw [lt_div_iff₀ hC_pos]
      have h3 : γ * (C * (1 - (1 - ρ) ^ M)) < (M : ℝ) :=
        (lt_div_iff₀ (mul_pos hC_pos hp_pos')).mp hγ_lt_bound
      linarith
    linarith
  have h_first : C < (M : ℝ) / (γ * p_s * (1 - (1 - ρ) ^ M)) := by
    rw [lt_div_iff₀ hqp_pos]
    have h4 : γ * p_s * (1 - (1 - ρ) ^ M) * C < (M : ℝ) :=
      (lt_div_iff₀ hC_pos).mp hqp_lt
    linarith
  have h_neg_term :
      (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) < (M : ℝ) / (1 - (1 - ρ) ^ M) := by
    apply div_lt_div_of_pos_right _ hp_pos'
    have hpow_lt : (1 - ρ) ^ M < 1 := pow_lt_one₀ (by linarith) (by linarith) hM0.ne'
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    nlinarith
  have h_inv_pos : 0 < 1 / ρ := by positivity
  have h_B_le : B ≤ max B 0 := le_max_left B 0
  rw [averageAoI_def]
  unfold C at h_first
  linarith

/-- In a 2-user, 1-mini-slot system ($N = 2, 2 \le M, V = 1$), both users collide whenever the
other user also reserves, so $p_s = 1 - p \gamma$. -/
theorem successProbFormula_two_user_one_slot (M : ℕ) (ρ γ : ℝ) (hM : 2 ≤ M) :
    successProbFormula 2 M 1 ρ γ = 1 - packetAvailProb M ρ * γ := by
  have hM1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
  have hIcc01 : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
  simp only [successProbFormula_def, Nat.reduceSub, hIcc01,
    Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.Icc_self, Finset.sum_singleton]
  simp [min_eq_left hM1, szpankowskiProb_one_one le_rfl, szpankowskiProb_two_one_one]
  ring

/-- In a 2-user, 1-mini-slot system ($N = 2, V = 1$), the first data slot ($\alpha = 2$) is
reserved with probability $\varphi_2 = 1 - p \gamma$ while $\varphi_\alpha = 0$ for all
$\alpha \ge 3$. -/
theorem dataSlotProbFormula_two_user_one_slot (M : ℕ) (ρ γ : ℝ) :
    dataSlotProbFormula 2 M 1 ρ γ 2 = 1 - packetAvailProb M ρ * γ ∧
      ∀ α : ℕ, 3 ≤ α → dataSlotProbFormula 2 M 1 ρ γ α = 0 := by
  refine ⟨?_, ?_⟩
  · have hIcc01 : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    simp only [dataSlotProbFormula_def, Nat.reduceSub, hIcc01,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.Icc_self, Finset.sum_singleton]
    simp [szpankowskiProb_one_one le_rfl, szpankowskiProb_two_one_one]
    ring
  · intro α hα
    have hIcc : Finset.Icc (α - 1) 1 = ∅ := Finset.Icc_eq_empty (by omega)
    simp [dataSlotProbFormula_def, hIcc]

/-- Multi-user contention trade-off: when arrival probability is large and mini-slots are scarce
($N = 2, M = 3, V = 1, \rho = 1 / 2$), always reserving ($\gamma = 1$) causes reservation
collisions and yields strictly worse Average AoI than an interior reservation probability
($\gamma = 1 / 2$). -/
theorem two_user_averageAoI_interior_lt_one :
    averageAoI 2 3 1 (1 / 2) (1 / 2) < averageAoI 2 3 1 (1 / 2) 1 := by
  have hp : packetAvailProb 3 (1 / 2 : ℝ) = 7 / 8 := by
    rw [packetAvailProb_def]
    norm_num
  have hps_half : successProbFormula 2 3 1 (1 / 2 : ℝ) (1 / 2 : ℝ) = 9 / 16 := by
    rw [successProbFormula_two_user_one_slot 3 _ _ (by decide), hp]
    norm_num
  have hps_one : successProbFormula 2 3 1 (1 / 2 : ℝ) (1 : ℝ) = 1 / 8 := by
    rw [successProbFormula_two_user_one_slot 3 _ _ (by decide), hp]
    norm_num
  have hφ_half := dataSlotProbFormula_two_user_one_slot 3 (1 / 2 : ℝ) (1 / 2 : ℝ)
  have hφ_one := dataSlotProbFormula_two_user_one_slot 3 (1 / 2 : ℝ) (1 : ℝ)
  have hIcc : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  have h23 : (2 : ℕ) ≠ 3 := by decide
  rw [averageAoI_def, averageAoI_def, hps_half, hps_one, hIcc]
  simp only [h23, Finset.mem_singleton, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, hφ_half.1, hφ_half.2 3 le_rfl, hφ_one.1, hφ_one.2 3 le_rfl, hp]
  norm_num

/-! ### Effect of the Number of Contention Mini-Slots $V$ -/

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma singletonCount_two_eq_zero_of_eq {V : ℕ} {f : Fin 2 → Fin V} (h : f 0 = f 1) :
    singletonCount f = 0 := by
  rw [singletonCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_singletonBins_iff] at hv
  by_cases h0 : f 0 = v
  · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ f i = v) = {0, 1} := by
      ext i
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [h0, ← h]
    rw [hfilt, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)] at hv
    omega
  · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ f i = v) = ∅ := by
      ext i
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [h0, ← h]
    rw [hfilt, Finset.card_empty] at hv
    omega

private lemma singletonCount_two_eq_two_of_ne {V : ℕ} {f : Fin 2 → Fin V} (h : f 0 ≠ f 1) :
    singletonCount f = 2 := by
  rw [singletonCount_def]
  have hbins : singletonBins f = {f 0, f 1} := by
    ext v
    rw [mem_singletonBins_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : v = f 0
    · subst h0
      have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ f i = f 0) = {0} := by
        ext i
        rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [h.symm]
      simp [hfilt]
    · by_cases h1 : v = f 1
      · subst h1
        have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ f i = f 1) = {1} := by
          ext i
          rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [h]
        simp [hfilt]
      · have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ f i = v) = ∅ := by
          ext i
          rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [Ne.symm h0, Ne.symm h1]
        simp [h0, h1, hfilt]
  rw [hbins, Finset.card_pair h]

private lemma szpankowskiProb_two_one (V : ℕ) (hV : 1 ≤ V) :
    szpankowskiProb 2 V 1 = 0 := by
  rw [← card_singletonCount_eq 2 V 1 hV]
  have hempty : Finset.univ.filter (fun f : Fin 2 → Fin V ↦ singletonCount f = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro f _
    by_cases h : f 0 = f 1
    · rw [singletonCount_two_eq_zero_of_eq h]
      omega
    · rw [singletonCount_two_eq_two_of_ne h]
      omega
  simp [hempty]

private lemma szpankowskiProb_two_two (V : ℕ) (hV : 1 ≤ V) :
    szpankowskiProb 2 V 2 = 1 - 1 / (V : ℝ) := by
  rw [← card_singletonCount_eq 2 V 2 hV]
  have hfilt :
      Finset.univ.filter (fun f : Fin 2 → Fin V ↦ singletonCount f = 2) =
        Finset.univ.filter (fun f : Fin 2 → Fin V ↦ f 0 ≠ f 1) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : f 0 = f 1
    · simp [singletonCount_two_eq_zero_of_eq h, h]
    · simp [singletonCount_two_eq_two_of_ne h, h]
  have hdiag : (Finset.univ.filter (fun f : Fin 2 → Fin V ↦ f 0 = f 1)).card = V := by
    trans (Finset.univ : Finset (Fin V)).card
    · refine Finset.card_bij (fun f _ ↦ f 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 : f₁ 0 = f₁ 1 := (Finset.mem_filter.mp hf₁).2
        have h2 : f₂ 0 = f₂ 1 := (Finset.mem_filter.mp hf₂).2
        funext i
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact heq
        · rw [← h1, ← h2, heq]
      · intro v _
        exact ⟨fun _ ↦ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · simp
  have hpart :
      (Finset.univ.filter (fun f : Fin 2 → Fin V ↦ f 0 = f 1)).card +
        (Finset.univ.filter (fun f : Fin 2 → Fin V ↦ f 0 ≠ f 1)).card =
        (Finset.univ : Finset (Fin 2 → Fin V)).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun f _ ↦ by by_cases h : f 0 = f 1 <;> simp [h]
  have htot : (Finset.univ : Finset (Fin 2 → Fin V)).card = V ^ 2 := by
    simp [Fintype.card_pi]
  have hne_card :
      ((Finset.univ.filter (fun f : Fin 2 → Fin V ↦ f 0 ≠ f 1)).card : ℝ) =
        (V : ℝ) ^ 2 - (V : ℝ) := by
    have hnat : (Finset.univ.filter (fun f : Fin 2 → Fin V ↦ f 0 ≠ f 1)).card + V = V ^ 2 := by
      simpa only [hdiag, htot, add_comm] using hpart
    have hcast :
        ((Finset.univ.filter (fun f : Fin 2 → Fin V ↦ f 0 ≠ f 1)).card : ℝ) + (V : ℝ) =
          (V : ℝ) ^ 2 := by
      exact_mod_cast hnat
    linarith
  have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfilt, hne_card]
  field_simp [hVne]

/-- Exact 2-user successful reservation probability when $M = 2$ (a single data slot per frame)
and $V \ge 1$ contention mini-slots:
$p_s = 1 - p \gamma (1 + 1 / V) / 2$. -/
theorem successProbFormula_two_user_two_slots (V : ℕ) (ρ γ : ℝ) (hV : 1 ≤ V) :
    successProbFormula 2 2 V ρ γ = 1 - packetAvailProb 2 ρ * γ * (1 + 1 / (V : ℝ)) / 2 := by
  rcases eq_or_lt_of_le hV with rfl | hV2
  · rw [successProbFormula_two_user_one_slot 2 ρ γ le_rfl]
    norm_num
  · have hmin1 : min V 1 = 1 := Nat.min_eq_right (by omega)
    have hmin2 : min V 2 = 2 := Nat.min_eq_right (by omega)
    have hIcc01 : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    simp only [successProbFormula_def, Nat.reduceSub, hIcc01,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.Icc_self, Finset.sum_singleton, hmin1,
      hmin2, hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [szpankowskiProb_one_one hV, szpankowskiProb_two_one V hV, szpankowskiProb_two_two V hV]
    ring

/-- Exact 2-user successful reservation probability when $M \ge 3$ (at least two data slots per
frame) and $V \ge 1$ contention mini-slots:
$p_s = 1 - p \gamma / V$. -/
theorem successProbFormula_two_user_ge_three (M V : ℕ) (ρ γ : ℝ) (hM : 3 ≤ M) (hV : 1 ≤ V) :
    successProbFormula 2 M V ρ γ = 1 - packetAvailProb M ρ * γ / (V : ℝ) := by
  rcases eq_or_lt_of_le hV with rfl | hV2
  · rw [successProbFormula_two_user_one_slot M ρ γ (by omega)]
    simp
  · have hmin1 : min V 1 = 1 := Nat.min_eq_right (by omega)
    have hmin2 : min V 2 = 2 := Nat.min_eq_right (by omega)
    have hM1 : min 1 (M - 1) = 1 := Nat.min_eq_left (by omega)
    have hM2 : min 2 (M - 1) = 2 := Nat.min_eq_left (by omega)
    have hIcc01 : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    simp only [successProbFormula_def, Nat.reduceSub, hIcc01,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.Icc_self, Finset.sum_singleton, hmin1,
      hmin2, hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hM1, hM2]
    simp [szpankowskiProb_one_one hV, szpankowskiProb_two_one V hV, szpankowskiProb_two_two V hV]
    ring

/-- Exact 2-user first data-slot ($\alpha = 2$) probability for $V \ge 1$ contention mini-slots:
$\varphi_2 = 1 - p \gamma (1 + 1 / V) / 2$. -/
theorem dataSlotProbFormula_two_user_two (M V : ℕ) (ρ γ : ℝ) (hV : 1 ≤ V) :
    dataSlotProbFormula 2 M V ρ γ 2 = 1 - packetAvailProb M ρ * γ * (1 + 1 / (V : ℝ)) / 2 := by
  rcases eq_or_lt_of_le hV with rfl | hV2
  · rw [(dataSlotProbFormula_two_user_one_slot M ρ γ).1]
    norm_num
  · have hmin1 : min V 1 = 1 := Nat.min_eq_right (by omega)
    have hmin2 : min V 2 = 2 := Nat.min_eq_right (by omega)
    have hIcc01 : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    simp only [dataSlotProbFormula_def, Nat.reduceSub, hIcc01,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.Icc_self, Finset.sum_singleton, hmin1,
      hmin2, hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [szpankowskiProb_one_one hV, szpankowskiProb_two_one V hV, szpankowskiProb_two_two V hV]
    ring

/-- Exact 2-user second data-slot ($\alpha = 3$) probability for $V \ge 1$ contention mini-slots:
$\varphi_3 = p \gamma (1 - 1 / V) / 2$. -/
theorem dataSlotProbFormula_two_user_three (M V : ℕ) (ρ γ : ℝ) (hV : 1 ≤ V) :
    dataSlotProbFormula 2 M V ρ γ 3 = packetAvailProb M ρ * γ * (1 - 1 / (V : ℝ)) / 2 := by
  rcases eq_or_lt_of_le hV with rfl | hV2
  · rw [(dataSlotProbFormula_two_user_one_slot M ρ γ).2 3 le_rfl]
    norm_num
  · have hmin1 : min V 1 = 1 := Nat.min_eq_right (by omega)
    have hmin2 : min V 2 = 2 := Nat.min_eq_right (by omega)
    have hIcc01 : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    have hIcc21 : Finset.Icc 2 1 = ∅ := by decide
    simp only [dataSlotProbFormula_def, Nat.reduceSub, hIcc01,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.Icc_self, Finset.sum_singleton, hmin1,
      hmin2, hIcc21, Finset.sum_empty]
    simp [szpankowskiProb_two_two V hV]
    ring

/-- In a 2-user system, data slots $\alpha \ge 4$ are never used because at most two users can
simultaneously reserve. -/
theorem dataSlotProbFormula_two_user_of_four_le (M V : ℕ) (ρ γ : ℝ) {α : ℕ} (hα : 4 ≤ α) :
    dataSlotProbFormula 2 M V ρ γ α = 0 := by
  rw [dataSlotProbFormula_def]
  refine Finset.sum_eq_zero fun n₁ hn₁ ↦ Finset.sum_eq_zero fun n₂ hn₂ ↦ ?_
  rw [Finset.mem_Icc] at hn₁ hn₂
  have hIcc : Finset.Icc (α - 1) (min V (n₂ + 1)) = ∅ := Finset.Icc_eq_empty (by omega)
  simp [hIcc]

/-- Strict monotonicity of the 2-user Average AoI in the number of contention mini-slots $V$:
for $2 \le M$, $1 \le V_1 < V_2$, $0 < \rho < 1$, and $0 < \gamma \le 1$, increasing the number of
mini-slots strictly reduces the Average AoI. -/
theorem averageAoI_two_user_strictAnti_V (M V₁ V₂ : ℕ) (ρ γ : ℝ)
    (hM : 2 ≤ M) (hV₁ : 1 ≤ V₁) (hV : V₁ < V₂)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    averageAoI 2 M V₂ ρ γ < averageAoI 2 M V₁ ρ γ := by
  have hV₂ : 1 ≤ V₂ := by omega
  set p : ℝ := packetAvailProb M ρ
  have hp_eq : 1 - (1 - ρ) ^ M = p := (packetAvailProb_def M ρ).symm
  have hp_pos : 0 < p := packetAvailProb_pos (by omega) hρ0 hρ1.le
  have hp_lt : p < 1 := by
    change packetAvailProb M ρ < 1
    rw [packetAvailProb_eq_frameArrivalProb]
    exact frameArrivalProb_lt_one hρ0.le hρ1
  set q : ℝ := p * γ
  have hq_pos : 0 < q := mul_pos hp_pos hγ0
  have hq_lt : q < 1 := by
    calc
      q = p * γ := rfl
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left hγ1 hp_pos.le
      _ < 1 := by linarith
  set x₁ : ℝ := 1 / (V₁ : ℝ)
  set x₂ : ℝ := 1 / (V₂ : ℝ)
  have hV₁_pos : (0 : ℝ) < (V₁ : ℝ) := by positivity
  have hV₂_pos : (0 : ℝ) < (V₂ : ℝ) := by positivity
  have hV_lt : (V₁ : ℝ) < (V₂ : ℝ) := by exact_mod_cast hV
  have hx_lt : x₂ < x₁ := one_div_lt_one_div_of_lt hV₁_pos hV_lt
  have hx₁_le : x₁ ≤ 1 := by
    rw [div_le_one hV₁_pos]
    exact_mod_cast hV₁
  have hx₂_pos : 0 < x₂ := by positivity
  rcases eq_or_lt_of_le hM with rfl | hM3
  · have hps1 : successProbFormula 2 2 V₁ ρ γ = 1 - q * (1 + x₁) / 2 :=
      successProbFormula_two_user_two_slots V₁ ρ γ hV₁
    have hps2 : successProbFormula 2 2 V₂ ρ γ = 1 - q * (1 + x₂) / 2 :=
      successProbFormula_two_user_two_slots V₂ ρ γ hV₂
    have hφ1 : dataSlotProbFormula 2 2 V₁ ρ γ 2 = 1 - q * (1 + x₁) / 2 :=
      dataSlotProbFormula_two_user_two 2 V₁ ρ γ hV₁
    have hφ2 : dataSlotProbFormula 2 2 V₂ ρ γ 2 = 1 - q * (1 + x₂) / 2 :=
      dataSlotProbFormula_two_user_two 2 V₂ ρ γ hV₂
    have hps1_pos : 0 < 1 - q * (1 + x₁) / 2 := by nlinarith
    have hps_lt : 1 - q * (1 + x₁) / 2 < 1 - q * (1 + x₂) / 2 := by nlinarith
    have hps2_pos : 0 < 1 - q * (1 + x₂) / 2 := lt_trans hps1_pos hps_lt
    have hdiv_lt :
        (2 : ℝ) / (γ * (1 - q * (1 + x₂) / 2) * p) <
          (2 : ℝ) / (γ * (1 - q * (1 + x₁) / 2) * p) := by
      refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
      have hmul : γ * (1 - q * (1 + x₁) / 2) < γ * (1 - q * (1 + x₂) / 2) :=
        mul_lt_mul_of_pos_left hps_lt hγ0
      exact mul_lt_mul_of_pos_right hmul hp_pos
    rw [averageAoI_def, averageAoI_def, hps1, hps2, Finset.Icc_self, Finset.sum_singleton,
      Finset.sum_singleton, hφ1, hφ2, hp_eq,
      mul_div_cancel_left₀ _ hps1_pos.ne', mul_div_cancel_left₀ _ hps2_pos.ne']
    norm_num at hdiv_lt ⊢
    linarith
  · have hsum_data : ∀ V : ℕ, 1 ≤ V →
        ∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula 2 M V ρ γ α * (α : ℝ) =
          (1 - q * (1 + 1 / (V : ℝ)) / 2) * 2 + (q * (1 - 1 / (V : ℝ)) / 2) * 3 := by
      intro V hV_ge
      have hsplit : Finset.Icc 2 M = insert 2 (insert 3 (Finset.Icc 4 M)) := by
        ext α
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hrest : ∑ α ∈ Finset.Icc 4 M, dataSlotProbFormula 2 M V ρ γ α * (α : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        rw [dataSlotProbFormula_two_user_of_four_le M V ρ γ (Finset.mem_Icc.mp hα).1, zero_mul]
      rw [hsplit, Finset.sum_insert (by simp : (2 : ℕ) ∉ insert 3 (Finset.Icc 4 M)),
        Finset.sum_insert (by simp : (3 : ℕ) ∉ Finset.Icc 4 M), hrest, add_zero,
        dataSlotProbFormula_two_user_two M V ρ γ hV_ge,
        dataSlotProbFormula_two_user_three M V ρ γ hV_ge]
      simp only [q, p]
      ring
    have hps1 : successProbFormula 2 M V₁ ρ γ = 1 - q * x₁ := by
      rw [successProbFormula_two_user_ge_three M V₁ ρ γ (by omega) hV₁]
      simp only [q, p, x₁]
      ring
    have hps2 : successProbFormula 2 M V₂ ρ γ = 1 - q * x₂ := by
      rw [successProbFormula_two_user_ge_three M V₂ ρ γ (by omega) hV₂]
      simp only [q, p, x₂]
      ring
    have hd1 : 0 < 1 - q * x₁ := by nlinarith
    have hd2 : 0 < 1 - q * x₂ := by nlinarith
    have hdiff_eq :
        averageAoI 2 M V₁ ρ γ - averageAoI 2 M V₂ ρ γ =
          (x₁ - x₂) * (2 * (M : ℝ) - q + q ^ 2) / (2 * (1 - q * x₁) * (1 - q * x₂)) := by
      rw [averageAoI_def, averageAoI_def, hps1, hps2, hsum_data V₁ hV₁, hsum_data V₂ hV₂, hp_eq]
      change (M : ℝ) / (γ * (1 - q * x₁) * p) - (M : ℝ) * (1 - ρ) ^ M / p + 1 / ρ -
          ((M : ℝ) + 1) / 2 +
          ((1 - q * (1 + x₁) / 2) * 2 + q * (1 - x₁) / 2 * 3) / (1 - q * x₁) -
        ((M : ℝ) / (γ * (1 - q * x₂) * p) - (M : ℝ) * (1 - ρ) ^ M / p + 1 / ρ -
          ((M : ℝ) + 1) / 2 +
          ((1 - q * (1 + x₂) / 2) * 2 + q * (1 - x₂) / 2 * 3) / (1 - q * x₂)) = _
      have hγ_ne : γ ≠ 0 := hγ0.ne'
      have hp_ne : p ≠ 0 := hp_pos.ne'
      have hd1_ne : 1 - q * x₁ ≠ 0 := hd1.ne'
      have hd2_ne : 1 - q * x₂ ≠ 0 := hd2.ne'
      field_simp [hγ_ne, hp_ne, hd1_ne, hd2_ne]
      have hq_def : q = p * γ := rfl
      rw [hq_def]
      ring
    have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
    have hnum_pos : 0 < (x₁ - x₂) * (2 * (M : ℝ) - q + q ^ 2) := by nlinarith
    have hden_pos : 0 < 2 * (1 - q * x₁) * (1 - q * x₂) := by positivity
    have hdiff_pos : 0 < averageAoI 2 M V₁ ρ γ - averageAoI 2 M V₂ ρ γ := by
      rw [hdiff_eq]
      exact div_pos hnum_pos hden_pos
    linarith

/-- Throwing $r + 1 \ge 2$ balls into a single bin ($V = 1$) never produces a singleton bin. -/
theorem szpankowskiProb_succ_one_one (r : ℕ) (hr : 1 ≤ r) :
    szpankowskiProb (r + 1) 1 1 = 0 := by
  have hr0 : r ≠ 0 := by omega
  simp [szpankowskiProb_def, hr0]

private lemma sum_binom_one_sub_mul (n : ℕ) (p γ : ℝ) :
    ∑ n₁ ∈ Finset.Icc 0 n,
      ((n.choose n₁ : ℝ) * (1 - p) ^ (n - n₁) * p ^ n₁ * (1 - γ) ^ n₁) =
      (1 - p * γ) ^ n := by
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hIcc, show (1 - p * γ : ℝ) = p * (1 - γ) + (1 - p) by ring, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow]
  ring

/-- Closed-form successful reservation probability with a single contention mini-slot ($V = 1$):
for any $N$ users and $M \ge 2$, a reserving user succeeds if and only if none of the other
$N - 1$ users reserve, giving $p_s = (1 - p \gamma)^{N - 1}$. -/
theorem successProbFormula_one_miniSlot (N M : ℕ) (ρ γ : ℝ) (hM : 2 ≤ M) :
    successProbFormula N M 1 ρ γ = (1 - packetAvailProb M ρ * γ) ^ (N - 1) := by
  rw [successProbFormula_def, ← sum_binom_one_sub_mul (N - 1) (packetAvailProb M ρ) γ]
  have hM1 : min 1 (M - 1) = 1 := Nat.min_eq_left (by omega)
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.zero_add, min_self, Finset.Icc_self, Finset.sum_singleton, hM1,
      szpankowskiProb_one_one le_rfl]
    simp
  · intro n₂ _ hn₂
    have hn₂_pos : 1 ≤ n₂ := by omega
    simp [szpankowskiProb_succ_one_one n₂ hn₂_pos]
  · intro h0
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) h0

/-- With a single contention mini-slot ($V = 1$), the probability of being assigned the first data
slot ($\alpha = 2$) equals $(1 - p \gamma)^{N - 1}$. -/
theorem dataSlotProbFormula_one_miniSlot_two (N M : ℕ) (ρ γ : ℝ) :
    dataSlotProbFormula N M 1 ρ γ 2 = (1 - packetAvailProb M ρ * γ) ^ (N - 1) := by
  rw [dataSlotProbFormula_def, ← sum_binom_one_sub_mul (N - 1) (packetAvailProb M ρ) γ]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [Finset.sum_eq_single 0]
  · simp [szpankowskiProb_one_one le_rfl]
  · intro n₂ _ hn₂
    have hn₂_pos : 1 ≤ n₂ := by omega
    simp [szpankowskiProb_succ_one_one n₂ hn₂_pos]
  · intro h0
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) h0

/-- With a single contention mini-slot ($V = 1$), at most one user can reserve without collision,
so data slots $\alpha \ge 3$ have probability zero. -/
theorem dataSlotProbFormula_one_miniSlot_of_three_le (N M : ℕ) (ρ γ : ℝ) {α : ℕ} (hα : 3 ≤ α) :
    dataSlotProbFormula N M 1 ρ γ α = 0 := by
  rw [dataSlotProbFormula_def]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun n₂ _ ↦ ?_
  rw [Finset.Icc_eq_empty (by omega : ¬(α - 1 ≤ min 1 (n₂ + 1))), Finset.sum_empty]

private lemma dataSlotProbFormula_nonneg (N M V : ℕ) (ρ γ : ℝ) (α : ℕ)
    (hV : 1 ≤ V) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 ≤ dataSlotProbFormula N M V ρ γ α := by
  have hp0 : 0 ≤ packetAvailProb M ρ := by
    rw [packetAvailProb_eq_frameArrivalProb]
    exact frameArrivalProb_nonneg hρ0 hρ1
  have hp1 : packetAvailProb M ρ ≤ 1 := by
    rw [packetAvailProb_eq_frameArrivalProb]
    exact frameArrivalProb_le_one hρ0 hρ1
  have h1p : 0 ≤ 1 - packetAvailProb M ρ := by linarith
  have h1γ : 0 ≤ 1 - γ := by linarith
  rw [dataSlotProbFormula_def]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun n₂ _ ↦ Finset.sum_nonneg fun n₃ _ ↦ ?_
  have hsz : 0 ≤ szpankowskiProb (n₂ + 1) V n₃ := szpankowskiProb_nonneg (n₂ + 1) V n₃ hV
  positivity

private lemma one_miniSlot_le_dataSlotProb_two (N M V : ℕ) (ρ γ : ℝ)
    (hV : 1 ≤ V) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 - packetAvailProb M ρ * γ) ^ (N - 1) ≤ dataSlotProbFormula N M V ρ γ 2 := by
  have hp0 : 0 ≤ packetAvailProb M ρ := by
    rw [packetAvailProb_eq_frameArrivalProb]
    exact frameArrivalProb_nonneg hρ0 hρ1
  have hp1 : packetAvailProb M ρ ≤ 1 := by
    rw [packetAvailProb_eq_frameArrivalProb]
    exact frameArrivalProb_le_one hρ0 hρ1
  have h1p : 0 ≤ 1 - packetAvailProb M ρ := by linarith
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hmin1 : min V 1 = 1 := Nat.min_eq_right hV
  rw [dataSlotProbFormula_def, ← sum_binom_one_sub_mul (N - 1) (packetAvailProb M ρ) γ]
  refine Finset.sum_le_sum fun n₁ _ ↦ ?_
  have h0mem : (0 : ℕ) ∈ Finset.Icc 0 n₁ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
  calc
    ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
        packetAvailProb M ρ ^ n₁ * (1 - γ) ^ n₁ =
      ∑ n₃ ∈ Finset.Icc (2 - 1) (min V (0 + 1)),
        ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
          packetAvailProb M ρ ^ n₁ *
        (n₁.choose 0 : ℝ) * (1 - γ) ^ (n₁ - 0) * γ ^ 0 *
        (1 / ((0 + 1 : ℕ) : ℝ)) * szpankowskiProb (0 + 1) V n₃ := by
          simp [hmin1, szpankowskiProb_one_one hV]
    _ ≤ ∑ n₂ ∈ Finset.Icc 0 n₁, ∑ n₃ ∈ Finset.Icc (2 - 1) (min V (n₂ + 1)),
        ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
          packetAvailProb M ρ ^ n₁ *
        (n₁.choose n₂ : ℝ) * (1 - γ) ^ (n₁ - n₂) * γ ^ n₂ *
        (1 / ((n₂ + 1 : ℕ) : ℝ)) * szpankowskiProb (n₂ + 1) V n₃ := by
          refine Finset.single_le_sum (f := fun n₂ ↦
            ∑ n₃ ∈ Finset.Icc (2 - 1) (min V (n₂ + 1)),
              ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
                packetAvailProb M ρ ^ n₁ *
              (n₁.choose n₂ : ℝ) * (1 - γ) ^ (n₁ - n₂) * γ ^ n₂ *
              (1 / ((n₂ + 1 : ℕ) : ℝ)) * szpankowskiProb (n₂ + 1) V n₃)
            (fun n₂ _ ↦ Finset.sum_nonneg fun n₃ _ ↦ ?_) h0mem
          have hsz := szpankowskiProb_nonneg (n₂ + 1) V n₃ hV
          positivity

/-- The total probability of being assigned a later data slot ($\alpha \ge 3$) under $V \ge 1$
contention mini-slots is bounded above by the gain in successful reservation probability
$p_{s,V} - p_{s,1}$ relative to a single mini-slot ($V = 1$). -/
theorem sum_dataSlotProb_three_le_le_diff (N M V : ℕ) (ρ γ : ℝ)
    (hM : 2 ≤ M) (hV : 1 ≤ V)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ α ∈ Finset.Icc 3 M, dataSlotProbFormula N M V ρ γ α ≤
      successProbFormula N M V ρ γ - successProbFormula N M 1 ρ γ := by
  have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
    ext α
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsum := sum_dataSlotProb_eq_successProb N M V hM ρ γ
  rw [hsplit, Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 M)] at hsum
  have hle := one_miniSlot_le_dataSlotProb_two N M V ρ γ hV hρ0 hρ1 hγ0 hγ1
  rw [successProbFormula_one_miniSlot N M ρ γ hM]
  linarith

/-- For every $N$, $M \ge 2$, $V \ge 1$, $\rho \in [0, 1]$, and $\gamma \in [0, 1]$, having $V$
contention mini-slots achieves at least as high a successful reservation probability as a single
contention mini-slot ($V = 1$). -/
theorem successProbFormula_one_miniSlot_le (N M V : ℕ) (ρ γ : ℝ)
    (hM : 2 ≤ M) (hV : 1 ≤ V)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    successProbFormula N M 1 ρ γ ≤ successProbFormula N M V ρ γ := by
  have hdiff := sum_dataSlotProb_three_le_le_diff N M V ρ γ hM hV hρ0 hρ1 hγ0 hγ1
  have hnn : 0 ≤ ∑ α ∈ Finset.Icc 3 M, dataSlotProbFormula N M V ρ γ α :=
    Finset.sum_nonneg fun α _ ↦ dataSlotProbFormula_nonneg N M V ρ γ α hV hρ0 hρ1 hγ0 hγ1
  linarith

/-- Universal $V \ge 1$ dominance over single-mini-slot reservation ($V = 1$): for any number of
users $N$, frame length $M \ge 2$, mini-slot count $V \ge 1$, arrival probability
$0 < \rho < 1$, and reservation probability $0 < \gamma \le 1$, the Average AoI with $V$
contention mini-slots is at most the Average AoI with a single contention mini-slot ($V = 1$). -/
theorem averageAoI_le_one_miniSlot (N M V : ℕ) (ρ γ : ℝ)
    (hM : 2 ≤ M) (hV : 1 ≤ V)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    averageAoI N M V ρ γ ≤ averageAoI N M 1 ρ γ := by
  set p : ℝ := packetAvailProb M ρ
  have hp_eq : 1 - (1 - ρ) ^ M = p := (packetAvailProb_def M ρ).symm
  have hp_pos : 0 < p := packetAvailProb_pos (by omega) hρ0 hρ1.le
  have hp_lt : p < 1 := by
    change packetAvailProb M ρ < 1
    rw [packetAvailProb_eq_frameArrivalProb]
    exact frameArrivalProb_lt_one hρ0.le hρ1
  set ps1 : ℝ := successProbFormula N M 1 ρ γ
  set psV : ℝ := successProbFormula N M V ρ γ
  have hps1_eq : ps1 = (1 - p * γ) ^ (N - 1) := successProbFormula_one_miniSlot N M ρ γ hM
  have hpγ_lt : p * γ < 1 := by
    calc
      p * γ ≤ p * 1 := mul_le_mul_of_nonneg_left hγ1 hp_pos.le
      _ < 1 := by linarith
  have hps1_pos : 0 < ps1 := by
    rw [hps1_eq]
    exact pow_pos (by linarith) _
  have hps1_le_one : ps1 ≤ 1 := by
    rw [hps1_eq]
    exact pow_le_one₀ (by linarith) (by nlinarith)
  have hps_le : ps1 ≤ psV :=
    successProbFormula_one_miniSlot_le N M V ρ γ hM hV hρ0.le hρ1.le hγ0.le hγ1
  have hpsV_pos : 0 < psV := lt_of_lt_of_le hps1_pos hps_le
  have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
    ext α
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hα1 :
      (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M 1 ρ γ α * (α : ℝ)) / ps1 = 2 := by
    have hrest : ∑ α ∈ Finset.Icc 3 M, dataSlotProbFormula N M 1 ρ γ α * (α : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [dataSlotProbFormula_one_miniSlot_of_three_le N M ρ γ (Finset.mem_Icc.mp hα).1, zero_mul]
    rw [hsplit, Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 M), hrest, add_zero,
      dataSlotProbFormula_one_miniSlot_two, ← hps1_eq, mul_div_cancel_left₀ _ hps1_pos.ne']
    norm_num
  have hαV_sub :
      (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) / psV - 2 ≤
        ((M : ℝ) - 2) * (psV - ps1) / psV := by
    have hnum_eq :
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) - 2 * psV =
          ∑ α ∈ Finset.Icc 3 M, dataSlotProbFormula N M V ρ γ α * ((α : ℝ) - 2) := by
      have hsum : ∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α = psV :=
        sum_dataSlotProb_eq_successProb N M V hM ρ γ
      calc
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) - 2 * psV =
            (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) -
              ∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * 2 := by
            rw [← hsum, ← Finset.sum_mul]
            ring
        _ = ∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * ((α : ℝ) - 2) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun α _ ↦ by ring
        _ = ∑ α ∈ Finset.Icc 3 M, dataSlotProbFormula N M V ρ γ α * ((α : ℝ) - 2) := by
            rw [hsplit, Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 M)]
            norm_num
    have hnum_le :
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) - 2 * psV ≤
          ((M : ℝ) - 2) * (psV - ps1) := by
      rw [hnum_eq]
      calc
        ∑ α ∈ Finset.Icc 3 M, dataSlotProbFormula N M V ρ γ α * ((α : ℝ) - 2) ≤
            ∑ α ∈ Finset.Icc 3 M, dataSlotProbFormula N M V ρ γ α * ((M : ℝ) - 2) := by
          refine Finset.sum_le_sum fun α hα ↦ ?_
          have hφ_nn :=
            dataSlotProbFormula_nonneg N M V ρ γ α hV hρ0.le hρ1.le hγ0.le hγ1
          have hαM : (α : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hα).2
          exact mul_le_mul_of_nonneg_left (by linarith) hφ_nn
        _ = ((M : ℝ) - 2) * ∑ α ∈ Finset.Icc 3 M, dataSlotProbFormula N M V ρ γ α := by
          rw [← Finset.sum_mul, mul_comm]
        _ ≤ ((M : ℝ) - 2) * (psV - ps1) := by
          have hM2 : (0 : ℝ) ≤ (M : ℝ) - 2 := by
            have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            linarith
          exact mul_le_mul_of_nonneg_left
            (sum_dataSlotProb_three_le_le_diff N M V ρ γ hM hV hρ0.le hρ1.le hγ0.le hγ1) hM2
    have hdiv_eq :
        (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) / psV - 2 =
          ((∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) - 2 * psV) /
            psV := by
      field_simp [hpsV_pos.ne']
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_right hnum_le hpsV_pos.le
  have hgain :
      ((M : ℝ) - 2) * (psV - ps1) / psV ≤
        (M : ℝ) / (γ * ps1 * p) - (M : ℝ) / (γ * psV * p) := by
    have hcoeff_le : (M : ℝ) - 2 ≤ (M : ℝ) / (γ * ps1 * p) := by
      have hden_pos : 0 < γ * ps1 * p := by positivity
      have hden_le : γ * ps1 * p ≤ 1 := by
        have h1 : γ * ps1 ≤ 1 := by
          calc
            γ * ps1 ≤ 1 * 1 := mul_le_mul hγ1 hps1_le_one hps1_pos.le zero_le_one
            _ = 1 := one_mul 1
        calc
          γ * ps1 * p ≤ 1 * p := mul_le_mul_of_nonneg_right h1 hp_pos.le
          _ ≤ 1 := by linarith
      have hM_le : (M : ℝ) ≤ (M : ℝ) / (γ * ps1 * p) := by
        simpa using div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (M : ℝ)) hden_pos hden_le
      linarith
    have hmul_le :
        ((M : ℝ) - 2) * ((psV - ps1) / psV) ≤
          ((M : ℝ) / (γ * ps1 * p)) * ((psV - ps1) / psV) :=
      mul_le_mul_of_nonneg_right hcoeff_le (div_nonneg (by linarith) hpsV_pos.le)
    have hrhs :
        ((M : ℝ) / (γ * ps1 * p)) * ((psV - ps1) / psV) =
          (M : ℝ) / (γ * ps1 * p) - (M : ℝ) / (γ * psV * p) := by
      field_simp [hγ0.ne', hp_pos.ne', hps1_pos.ne', hpsV_pos.ne']
    rw [← mul_div_assoc, hrhs] at hmul_le
    exact hmul_le
  rw [averageAoI_def, averageAoI_def, hp_eq]
  change (M : ℝ) / (γ * psV * p) - (M : ℝ) * (1 - ρ) ^ M / p + 1 / ρ - ((M : ℝ) + 1) / 2 +
      (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) / psV ≤
    (M : ℝ) / (γ * ps1 * p) - (M : ℝ) * (1 - ρ) ^ M / p + 1 / ρ - ((M : ℝ) + 1) / 2 +
      (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M 1 ρ γ α * (α : ℝ)) / ps1
  rw [hα1]
  linarith

/-- Universal physical lower bound on the Average AoI of FSA-RD:
for any $0 < N$, $2 \le M$, $0 < V$, $0 < \rho < 1$, and $0 < \gamma \le 1$, since
$0 < \gamma p_s \le 1$ and $\mathbb{E}[\alpha] \ge 2$, the Average AoI satisfies
$\frac{M + 3}{2} + \frac{1}{\rho} \le \bar{\Delta}$. -/
theorem lower_bound_le_averageAoI (N M V : ℕ) (ρ γ : ℝ)
    (hN : 0 < N) (hM : 2 ≤ M) (hV : 0 < V)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ((M : ℝ) + 3) / 2 + 1 / ρ ≤ averageAoI N M V ρ γ := by
  have hM0 : 0 < M := by omega
  have hp_pos' : 0 < 1 - (1 - ρ) ^ M := by
    rw [← packetAvailProb_def]
    exact packetAvailProb_pos hM0 hρ0 hρ1.le
  set p_s := successProbFormula N M V ρ γ
  have hps_pos : 0 < p_s :=
    successProbFormula_pos N M V hN hM hV ρ hρ0 hρ1.le γ hγ0 hγ1
      (Or.inr (Or.inr (Or.inl hρ1)))
  have hps_le : p_s ≤ 1 :=
    successProbFormula_le_one N M V hN hM hV ρ hρ0 hρ1.le γ hγ0 hγ1
  have hα_ge :
      2 ≤ (∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α * (α : ℝ)) / p_s :=
    two_le_expectedTransSlot N M V hN hM hV ρ hρ0 hρ1.le γ hγ0 hγ1 hps_pos
  have hqp_pos : 0 < γ * p_s * (1 - (1 - ρ) ^ M) := by positivity
  have hq_le : γ * p_s ≤ 1 := by
    calc
      γ * p_s ≤ 1 * 1 := mul_le_mul hγ1 hps_le hps_pos.le zero_le_one
      _ = 1 := one_mul 1
  have hqp_le : γ * p_s * (1 - (1 - ρ) ^ M) ≤ 1 - (1 - ρ) ^ M := by
    calc
      γ * p_s * (1 - (1 - ρ) ^ M) ≤ 1 * (1 - (1 - ρ) ^ M) :=
        mul_le_mul_of_nonneg_right hq_le hp_pos'.le
      _ = 1 - (1 - ρ) ^ M := one_mul _
  have h_first :
      (M : ℝ) / (1 - (1 - ρ) ^ M) ≤ (M : ℝ) / (γ * p_s * (1 - (1 - ρ) ^ M)) :=
    div_le_div_of_nonneg_left (by positivity) hqp_pos hqp_le
  have h_diff :
      (M : ℝ) / (1 - (1 - ρ) ^ M) - (M : ℝ) * (1 - ρ) ^ M / (1 - (1 - ρ) ^ M) = (M : ℝ) := by
    have hp_ne : 1 - (1 - ρ) ^ M ≠ 0 := hp_pos'.ne'
    field_simp [hp_ne]
  rw [averageAoI_def]
  linarith

/-- Strict positivity of the closed-form Average AoI `averageAoI N M V ρ γ` on the physical
parameter domain $0 < N$, $2 \le M$, $0 < V$, $0 < \rho < 1$, and $0 < \gamma \le 1$. -/
theorem averageAoI_pos (N M V : ℕ) (ρ γ : ℝ)
    (hN : 0 < N) (hM : 2 ≤ M) (hV : 0 < V)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    0 < averageAoI N M V ρ γ := by
  have h_lb := lower_bound_le_averageAoI N M V ρ γ hN hM hV hρ0 hρ1 hγ0 hγ1
  have h_pos : 0 < ((M : ℝ) + 3) / 2 + 1 / ρ := by positivity
  exact lt_of_lt_of_le h_pos h_lb

/-- Non-degenerate multi-user benchmark witness ($N = 30$ users, frame length $M = 3$, $V = 4$
reservation mini-slots, status generation probability $\rho = 1 / 10$, reservation probability
$\gamma = 1 / 2$): all physical hypotheses of the main closed-form AAoI theorem are jointly
satisfied and the resulting network-wide AAoI is strictly positive. -/
theorem fig3_benchmark_averageAoI_eq :
    aaoiFromFrameMoments
      (expectedFrameInterDeparture 3 (1 / 10) (1 / 2) (successProbFormula 30 3 4 (1 / 10) (1 / 2)))
      (expectedFrameInterDepartureSq 3 (1 / 10) (1 / 2)
        (successProbFormula 30 3 4 (1 / 10) (1 / 2)))
      (expectedServiceTimeFormula 30 3 4 (1 / 10) (1 / 2)) =
      averageAoI 30 3 4 (1 / 10) (1 / 2) ∧
    0 < successProbFormula 30 3 4 (1 / 10) (1 / 2) ∧
    0 < averageAoI 30 3 4 (1 / 10) (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact aaoiFromFrameMoments_eq_averageAoI_of_pos 30 3 4 (1 / 10) (1 / 2)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact successProbFormula_pos 30 3 4 (by decide) (by decide) (by decide)
      (1 / 10) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
      (Or.inl (by decide))
  · exact averageAoI_pos 30 3 4 (1 / 10) (1 / 2)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-degenerate 2-user multi-access witness ($N = 2$ users, $M = 3$ slots per frame, $V = 4$
reservation mini-slots, $\rho = 1 / 10$, $\gamma = 1 / 2$) verifying joint satisfiability of the
closed-form AAoI derivation and strict positivity. -/
theorem two_user_benchmark_averageAoI_eq :
    aaoiFromFrameMoments
      (expectedFrameInterDeparture 3 (1 / 10) (1 / 2) (successProbFormula 2 3 4 (1 / 10) (1 / 2)))
      (expectedFrameInterDepartureSq 3 (1 / 10) (1 / 2)
        (successProbFormula 2 3 4 (1 / 10) (1 / 2)))
      (expectedServiceTimeFormula 2 3 4 (1 / 10) (1 / 2)) =
      averageAoI 2 3 4 (1 / 10) (1 / 2) ∧
    0 < averageAoI 2 3 4 (1 / 10) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · exact aaoiFromFrameMoments_eq_averageAoI_of_pos 2 3 4 (1 / 10) (1 / 2)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact averageAoI_pos 2 3 4 (1 / 10) (1 / 2)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2206_00874
