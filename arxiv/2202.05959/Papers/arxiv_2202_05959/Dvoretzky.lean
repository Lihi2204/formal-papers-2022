module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Koundinya Vajjha, Barry Trager, Avraham Shinnar, and Vasily Pestun, "Formalization of a Stochastic
Approximation Theorem", arXiv:2202.05959, https://arxiv.org/abs/2202.05959 (DOI:
10.4230/LIPIcs.ITP.2022.31). Original paper copyright (c) 2022 Koundinya Vajjha, Barry Trager,
Avraham Shinnar, and Vasily Pestun, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_05959.DermanSacksSequence
public import Papers.arxiv_2202_05959.ProbabilityTools

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Regular and Extended Dvoretzky Stochastic Approximation Theorems

Complete formalization of Aryeh Dvoretzky's 1956 stochastic approximation theorems via the
Derman–Sacks proof (`arXiv:2202.05959`, Sections 2 and 3.1):

1. **Extended Dvoretzky's Theorem**:
   - `Papers.arxiv_2202_05959.extended_dvoretzky_ae_tendsto`
     (`Dvoretzky_DS_extended_simple_vec_theta`): almost-sure convergence `X n ω → xStar` when
     `X_{n+1} = T_n + W_n` with `ℱ`-adapted processes `X, T`, `L^2` martingale-difference noise
     `W` (`∑_n 𝔼[W_n^2] < ∞`), and nonnegative random processes `α, β, γ` satisfying `α_n → 0`,
     `∑_n β_n < ∞`, `∑_n γ_n = ∞` almost surely and
     `|T_n - x_*| ≤ max(α_n, (1 + β_n)|X_n - x_*| - γ_n)`.
   - `Papers.arxiv_2202_05959.extended_dvoretzky_measure_tendsto_eq_one`: probability-one
     formulation `P {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar)} = 1`.
   - `Papers.arxiv_2202_05959.extended_dvoretzky_adapted_operator_ae_tendsto`
     (`Dvoretzky_DS_extended_simple_vec`, Section 3.1 item 2b): full-history adapted operator
     version with measurable `T_n : ℝ^{n+1} × Ω → ℝ` evaluated on `(X_0, …, X_n)`.
2. **Regular Dvoretzky's Theorem**:
   - `Papers.arxiv_2202_05959.regular_dvoretzky_ae_tendsto` and
     `Papers.arxiv_2202_05959.regular_dvoretzky_measure_tendsto_eq_one`
     (`Dvoretzky_DS_simple_vec_theta` / `Dvoretzky_DS_simple_vec`): deterministic sequences
     `α_n, β_n, γ_n` and measurable history operators `T_n : ℝ^{n+1} → ℝ`.
3. **Multiplicative-Contraction Variants** (Section 3.1 item 3 /
   `Dvoretzky_DS_extended_alt_simple_vec_theta`):
   - `Papers.arxiv_2202_05959.extended_dvoretzky_mul_contraction_ae_tendsto` and
     `Papers.arxiv_2202_05959.regular_dvoretzky_mul_contraction_ae_tendsto`: replacing
     `(1 + β_n)|x - x_*| - γ_n` by `(1 + β_n - γ_n)|x - x_*|`.

## Source correspondence

* `main.tex`:
  -  (`Dvoretzky_DS_simple_vec_theta`):
    `regular_dvoretzky_ae_tendsto`, `regular_dvoretzky_measure_tendsto_eq_one`.
  -  (`Dvoretzky_DS_extended_simple_vec_theta`):
    `extended_dvoretzky_ae_tendsto`, `extended_dvoretzky_measure_tendsto_eq_one`.
* `sec3_1_form_overview.tex`:
  - Section 3.1: Derman–Sacks proof combining du Bois-Reymond's
    theorem, Loève's convergence theorem, Chebyshev's inequality, Borel–Cantelli, and
    `dermanSacks_sequence_tendsto_zero`.
  - Section 3.1 item 2b (`Dvoretzky_DS_extended_simple_vec`):
    `extended_dvoretzky_adapted_operator_ae_tendsto`,
    `extended_dvoretzky_adapted_operator_measure_tendsto_eq_one`.
  - Section 3.1 item 3 (`Dvoretzky_DS_extended_alt_simple_vec_theta`):
    `extended_dvoretzky_mul_contraction_ae_tendsto`,
    `regular_dvoretzky_mul_contraction_ae_tendsto`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Topology

namespace Papers.arxiv_2202_05959

/-! ### Internal measurability, probability-one, and series helpers -/

section Helpers

/-- Measurability of the convergence event `{ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar)}`
for an `ℱ`-adapted sequence of real-valued random variables `X`. -/
private lemma measurableSet_tendsto_nhds
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX_adapt : StronglyAdapted ℱ X) (xStar : ℝ) :
    MeasurableSet {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar)} := by
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ ((hX_adapt n).mono (ℱ.le n)).measurable
  have heq : {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {ω | |X n ω - xStar| < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
      Real.dist_eq]
    constructor
    · intro h k
      exact h (1 / ((k : ℝ) + 1)) (by positivity)
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h_eps : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hk1_pos]
        have h1 : 1 < ε * (k : ℝ) := (div_lt_iff₀' hε).mp hk
        linarith
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun n hn ↦ (hN n hn).trans h_eps⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_lt ((hX_meas n).sub measurable_const).norm measurable_const

/-- On a probability space, an almost-sure measurable event has measure `1`. -/
private lemma measure_eq_one_of_ae_measurableSet
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set Ω} (hS : MeasurableSet S) (hae : ∀ᵐ ω ∂P, ω ∈ S) :
    P S = 1 :=
  (prob_compl_eq_zero_iff hS).mp (ae_iff.mp hae)

/-- Evaluating a jointly measurable history operator `T_n : ℝ^{n+1} × Ω → ℝ` on the past
trajectory `(X_0, …, X_n)` yields an `ℱ_n`-strongly measurable random variable. -/
private lemma stronglyAdapted_comp_history
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX_adapt : StronglyAdapted ℱ X)
    {T : (n : ℕ) → (Fin (n + 1) → ℝ) → Ω → ℝ}
    (hT_meas : ∀ n, @Measurable ((Fin (n + 1) → ℝ) × Ω) ℝ
      (MeasurableSpace.pi.prod (ℱ n)) inferInstance (fun p ↦ T n p.1 p.2)) :
    StronglyAdapted ℱ (fun n ω ↦ T n (fun i : Fin (n + 1) ↦ X i.1 ω) ω) := by
  intro n
  have hhist : @Measurable Ω (Fin (n + 1) → ℝ) (ℱ n) MeasurableSpace.pi
      (fun ω (i : Fin (n + 1)) ↦ X i.1 ω) :=
    (@measurable_pi_iff Ω (Fin (n + 1)) (fun _ ↦ ℝ) (ℱ n) _).mpr fun i ↦
      ((hX_adapt i.1).mono (ℱ.mono (Nat.lt_succ_iff.mp i.2))).measurable
  have hpair : @Measurable Ω ((Fin (n + 1) → ℝ) × Ω) (ℱ n) (MeasurableSpace.pi.prod (ℱ n))
      (fun ω ↦ (fun i : Fin (n + 1) ↦ X i.1 ω, ω)) :=
    hhist.prodMk measurable_id
  exact ((hT_meas n).comp hpair).stronglyMeasurable

/-- Partial sums of a nonnegative non-summable real sequence tend to `+∞`. -/
private lemma tendsto_sum_range_atTop_of_nonneg_not_summable {u : ℕ → ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hu_nsum : ¬ Summable u) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, u k) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦ hu_nn k) ?_
  intro b
  by_contra h
  push Not at h
  exact hu_nsum (summable_of_sum_range_le hu_nn fun n ↦ (h n).le)

/-- Explicit Abel dampening sequence `ρ_n = (1 + ∑_{k ≤ n} u_k)⁻¹` for a nonnegative
non-summable sequence `u`: `ρ_n > 0`, `ρ_n → 0`, and `∑_n u_n ρ_n = ∞`. -/
private lemma inv_one_add_sum_props {u : ℕ → ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hu_nsum : ¬ Summable u) :
    let ρ : ℕ → ℝ := fun n ↦ 1 / (1 + ∑ k ∈ Finset.range (n + 1), u k)
    (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧ ¬ Summable (fun n ↦ u n * ρ n) := by
  let S : ℕ → ℝ := fun n ↦ 1 + ∑ k ∈ Finset.range (n + 1), u k
  let ρ : ℕ → ℝ := fun n ↦ 1 / S n
  have hS_pos : ∀ n, 0 < S n := fun n ↦ by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), u k := Finset.sum_nonneg fun k _ ↦ hu_nn k
    linarith
  have hS_mono : Monotone S := fun m n hmn ↦ by
    dsimp only [S]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun k _ _ ↦ hu_nn k]
  have hS_top : Tendsto S atTop atTop := by
    have h1 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), u k) atTop atTop :=
      (tendsto_sum_range_atTop_of_nonneg_not_summable hu_nn hu_nsum).comp
        (tendsto_add_atTop_nat 1)
    exact tendsto_atTop_add_const_left atTop 1 h1
  refine ⟨fun n ↦ one_div_pos.mpr (hS_pos n), ?_, ?_⟩
  · exact (tendsto_inv_atTop_zero.comp hS_top).congr fun _ ↦ (one_div _).symm
  · intro hsum
    have htail : Tendsto (fun N ↦ ∑' k, u (k + N) * ρ (k + N)) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun n ↦ u n * ρ n)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htail.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
    have hN' : ∑' k, u (k + N) * ρ (k + N) < 1 / 2 := hN N le_rfl
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (hS_top.eventually (eventually_ge_atTop (2 * S N + 1)))
    let K : ℕ := max M (N + 1)
    have hMN : N < K := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right M (N + 1))
    have hSK : 2 * S N ≤ S K := by
      have h1 : 2 * S N + 1 ≤ S K := hM K (le_max_left M (N + 1))
      linarith
    have hIco_sum : ∑ k ∈ Finset.Ico (N + 1) (K + 1), u k = S K - S N := by
      dsimp only [S]
      rw [Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right hMN.le 1)]
      ring
    have hlower : 1 / 2 ≤ ∑ k ∈ Finset.Ico (N + 1) (K + 1), u k * ρ k := by
      have h1 : ∑ k ∈ Finset.Ico (N + 1) (K + 1), u k * (1 / S K) ≤
          ∑ k ∈ Finset.Ico (N + 1) (K + 1), u k * ρ k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        dsimp only [ρ]
        refine mul_le_mul_of_nonneg_left ?_ (hu_nn k)
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
        exact one_div_le_one_div_of_le (hS_pos k) (hS_mono hkK)
      rw [← Finset.sum_mul, hIco_sum] at h1
      have h2 : 1 / 2 ≤ (S K - S N) * (1 / S K) := by
        rw [mul_one_div, le_div_iff₀ (hS_pos K)]
        linarith
      exact h2.trans h1
    have hupper : ∑ k ∈ Finset.Ico (N + 1) (K + 1), u k * ρ k ≤
        ∑' k, u (k + N) * ρ (k + N) := by
      have hsub : Finset.Ico (N + 1) (K + 1) ⊆ Finset.Ico N (K + 1) :=
        Finset.Ico_subset_Ico (Nat.le_succ N) le_rfl
      have hle1 : ∑ k ∈ Finset.Ico (N + 1) (K + 1), u k * ρ k ≤
          ∑ k ∈ Finset.Ico N (K + 1), u k * ρ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
          mul_nonneg (hu_nn k) (one_div_pos.mpr (hS_pos k)).le
      have hIco_eq : ∑ k ∈ Finset.Ico N (K + 1), u k * ρ k =
          ∑ j ∈ Finset.range (K + 1 - N), u (N + j) * ρ (N + j) :=
        Finset.sum_Ico_eq_sum_range (fun k ↦ u k * ρ k) N (K + 1)
      rw [hIco_eq] at hle1
      have hshift : Summable (fun j ↦ u (j + N) * ρ (j + N)) :=
        (summable_nat_add_iff N).mpr hsum
      have hle2 : ∑ j ∈ Finset.range (K + 1 - N), u (N + j) * ρ (N + j) ≤
          ∑' j, u (j + N) * ρ (j + N) := by
        have hrew : (∑ j ∈ Finset.range (K + 1 - N), u (N + j) * ρ (N + j)) =
            ∑ j ∈ Finset.range (K + 1 - N), u (j + N) * ρ (j + N) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [add_comm N j]
        rw [hrew]
        exact hshift.sum_le_tsum _ fun j _ ↦
          mul_nonneg (hu_nn (j + N)) (one_div_pos.mpr (hS_pos (j + N))).le
      exact hle1.trans hle2
    linarith

end Helpers

/-! ### Extended Dvoretzky's Theorem -/

section ExtendedDvoretzky

/-- **Extended Dvoretzky's Theorem**: let `X_{n+1} = T_n + W_n` on a probability space with
filtration `(ℱ_n)` where `T_n` is `ℱ_n`-measurable, `W_n` is an `L^2` martingale difference with
`∑_n 𝔼[W_n^2] < ∞`, and `α_n, β_n, γ_n ≥ 0` satisfy `α_n → 0`, `∑_n β_n < ∞`, `∑_n γ_n = ∞`
almost surely and `|T_n - x_*| ≤ max(α_n, (1 + β_n)|X_n - x_*| - γ_n)`. Then `X_n → x_*`
almost surely. -/
theorem extended_dvoretzky_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X T W α β γ : ℕ → Ω → ℝ} {xStar : ℝ}
    (hT_adapt : StronglyAdapted ℱ T)
    (hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n))
    (hstep : ∀ n ω, X (n + 1) ω = T n ω + W n ω)
    (hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0)
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P))
    (hα_nn : ∀ n ω, 0 ≤ α n ω)
    (hβ_nn : ∀ n ω, 0 ≤ β n ω)
    (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hα_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ α n ω) atTop (𝓝 0))
    (hβ_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ β n ω))
    (hγ_nsum : ∀ᵐ ω ∂P, ¬ Summable (fun n ↦ γ n ω))
    (hT_bnd : ∀ n ω,
      |T n ω - xStar| ≤ max (α n ω) ((1 + β n ω) * |X n ω - xStar| - γ n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) := by
  let X' : ℕ → Ω → ℝ := fun n ω ↦ X n ω - xStar
  let T' : ℕ → Ω → ℝ := fun n ω ↦ T n ω - xStar
  let ε : ℕ → Ω → ℝ := fun n ω ↦ dsSign (T' n ω)
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ε n ω * W n ω
  have hε_adapt : StronglyAdapted ℱ ε := fun n ↦
    (measurable_dsSign.comp
      ((hT_adapt n).sub stronglyMeasurable_const).measurable).stronglyMeasurable
  have hε_bdd : ∀ n ω, |ε n ω| ≤ 1 := fun n ω ↦ (abs_dsSign (T' n ω)).le
  have hW_md : IsMartingaleDifference W ℱ P :=
    isMartingaleDifference_iff.mpr ⟨hW_meas, fun n ↦ (hW_L2 n).integrable one_le_two, hW_cond⟩
  have hZ_conv :
      ∀ᵐ ω ∂P, ∃ S : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Z k ω) atTop (𝓝 S) :=
    loeve_ae_exists_tendsto_sum_range_adapted_mul hW_md hW_L2 hε_adapt hε_bdd hW_sum
  obtain ⟨a₀, ha₀_pos, ha₀_zero, ha₀_sum⟩ :=
    exists_pos_tendsto_zero_summable_div_sq_of_summable
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) hW_sum
  have hW_bc : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |W n ω| ≤ a₀ n :=
    ae_eventually_abs_le_of_summable_integral_sq_div_sq hW_L2 ha₀_pos ha₀_sum
  filter_upwards [hα_zero, hβ_sum, hγ_nsum, hZ_conv, hW_bc] with ω hα_ω hβ_ω hγ_ω ⟨S, hZ_ω⟩ hW_ω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hW_ω
  have hstep_ω : ∀ n, N₀ ≤ n →
      |X' (n + 1) ω| ≤
        max (2 * (α n ω + a₀ n)) ((1 + β n ω) * |X' n ω| + Z n ω - γ n ω) := by
    intro n hn
    have hX'_succ : X' (n + 1) ω = T' n ω + W n ω := by
      dsimp only [X', T']
      rw [hstep n ω]
      ring
    have hZw_le : |dsSign (T' n ω) * W n ω| ≤ α n ω + a₀ n := by
      rw [abs_mul, abs_dsSign, one_mul]
      linarith [hN₀ n hn, hα_nn n ω]
    have hT'_le : |T' n ω| ≤ max (α n ω + a₀ n) ((1 + β n ω) * |X' n ω| - γ n ω) := by
      refine (hT_bnd n ω).trans (max_le_max ?_ le_rfl)
      linarith [(ha₀_pos n).le]
    rw [hX'_succ]
    exact abs_step_le_max_two_mul_of_dsSign hZw_le hT'_le
  have ha_zero : Tendsto (fun n ↦ 2 * (α n ω + a₀ n)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hα_ω.add ha₀_zero).const_mul 2
  have hX'_abs_zero : Tendsto (fun n ↦ |X' n ω|) atTop (𝓝 0) :=
    dermanSacks_sequence_tendsto_zero
      (fun n ↦ mul_nonneg zero_le_two (add_nonneg (hα_nn n ω) (ha₀_pos n).le))
      (fun n ↦ hβ_nn n ω)
      (fun n ↦ hγ_nn n ω)
      (fun n ↦ abs_nonneg (X' n ω))
      ha_zero hβ_ω hγ_ω hZ_ω hstep_ω
  have hX'_zero : Tendsto (fun n ↦ X' n ω) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hX'_abs_zero
  simpa only [X', sub_add_cancel, zero_add] using hX'_zero.add_const xStar

/-- Probability-one formulation of Extended Dvoretzky's Theorem:
`P {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar)} = 1`. -/
theorem extended_dvoretzky_measure_tendsto_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X T W α β γ : ℕ → Ω → ℝ} {xStar : ℝ}
    (hX_adapt : StronglyAdapted ℱ X)
    (hT_adapt : StronglyAdapted ℱ T)
    (hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n))
    (hstep : ∀ n ω, X (n + 1) ω = T n ω + W n ω)
    (hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0)
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P))
    (hα_nn : ∀ n ω, 0 ≤ α n ω)
    (hβ_nn : ∀ n ω, 0 ≤ β n ω)
    (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hα_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ α n ω) atTop (𝓝 0))
    (hβ_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ β n ω))
    (hγ_nsum : ∀ᵐ ω ∂P, ¬ Summable (fun n ↦ γ n ω))
    (hT_bnd : ∀ n ω,
      |T n ω - xStar| ≤ max (α n ω) ((1 + β n ω) * |X n ω - xStar| - γ n ω)) :
    P {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar)} = 1 :=
  measure_eq_one_of_ae_measurableSet (measurableSet_tendsto_nhds hX_adapt xStar)
    (extended_dvoretzky_ae_tendsto hT_adapt hW_meas hstep hW_cond hW_L2 hW_sum
      hα_nn hβ_nn hγ_nn hα_zero hβ_sum hγ_nsum hT_bnd)

/-- Full-history adapted operator version of Extended Dvoretzky's Theorem:
`T_n : ℝ^{n+1} × Ω → ℝ` is jointly measurable with respect to `MeasurableSpace.pi.prod (ℱ n)` and
evaluated on `(X_0, …, X_n)`. -/
theorem extended_dvoretzky_adapted_operator_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X W α β γ : ℕ → Ω → ℝ}
    {T : (n : ℕ) → (Fin (n + 1) → ℝ) → Ω → ℝ} {xStar : ℝ}
    (hX_adapt : StronglyAdapted ℱ X)
    (hT_meas : ∀ n, @Measurable ((Fin (n + 1) → ℝ) × Ω) ℝ
      (MeasurableSpace.pi.prod (ℱ n)) inferInstance (fun p ↦ T n p.1 p.2))
    (hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n))
    (hstep : ∀ n ω, X (n + 1) ω = T n (fun i : Fin (n + 1) ↦ X i.1 ω) ω + W n ω)
    (hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0)
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P))
    (hα_nn : ∀ n ω, 0 ≤ α n ω)
    (hβ_nn : ∀ n ω, 0 ≤ β n ω)
    (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hα_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ α n ω) atTop (𝓝 0))
    (hβ_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ β n ω))
    (hγ_nsum : ∀ᵐ ω ∂P, ¬ Summable (fun n ↦ γ n ω))
    (hT_bnd : ∀ n ω (x : Fin (n + 1) → ℝ),
      |T n x ω - xStar| ≤
        max (α n ω) ((1 + β n ω) * |x ⟨n, Nat.lt_succ_self n⟩ - xStar| - γ n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) :=
  extended_dvoretzky_ae_tendsto (stronglyAdapted_comp_history hX_adapt hT_meas)
    hW_meas hstep hW_cond hW_L2 hW_sum hα_nn hβ_nn hγ_nn hα_zero hβ_sum hγ_nsum
    (fun n ω ↦ hT_bnd n ω (fun i : Fin (n + 1) ↦ X i.1 ω))

/-- Probability-one formulation of the full-history adapted operator Extended Dvoretzky's
Theorem. -/
theorem extended_dvoretzky_adapted_operator_measure_tendsto_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X W α β γ : ℕ → Ω → ℝ}
    {T : (n : ℕ) → (Fin (n + 1) → ℝ) → Ω → ℝ} {xStar : ℝ}
    (hX_adapt : StronglyAdapted ℱ X)
    (hT_meas : ∀ n, @Measurable ((Fin (n + 1) → ℝ) × Ω) ℝ
      (MeasurableSpace.pi.prod (ℱ n)) inferInstance (fun p ↦ T n p.1 p.2))
    (hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n))
    (hstep : ∀ n ω, X (n + 1) ω = T n (fun i : Fin (n + 1) ↦ X i.1 ω) ω + W n ω)
    (hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0)
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P))
    (hα_nn : ∀ n ω, 0 ≤ α n ω)
    (hβ_nn : ∀ n ω, 0 ≤ β n ω)
    (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hα_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ α n ω) atTop (𝓝 0))
    (hβ_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ β n ω))
    (hγ_nsum : ∀ᵐ ω ∂P, ¬ Summable (fun n ↦ γ n ω))
    (hT_bnd : ∀ n ω (x : Fin (n + 1) → ℝ),
      |T n x ω - xStar| ≤
        max (α n ω) ((1 + β n ω) * |x ⟨n, Nat.lt_succ_self n⟩ - xStar| - γ n ω)) :
    P {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar)} = 1 :=
  measure_eq_one_of_ae_measurableSet (measurableSet_tendsto_nhds hX_adapt xStar)
    (extended_dvoretzky_adapted_operator_ae_tendsto hX_adapt hT_meas hW_meas hstep hW_cond
      hW_L2 hW_sum hα_nn hβ_nn hγ_nn hα_zero hβ_sum hγ_nsum hT_bnd)

end ExtendedDvoretzky

/-! ### Regular Dvoretzky's Theorem -/

section RegularDvoretzky

/-- **Regular Dvoretzky's Theorem**, almost-sure convergence form: for deterministic nonnegative
sequences `α_n, β_n, γ_n` with `α_n → 0`, `∑_n β_n < ∞`, `∑_n γ_n = ∞`, measurable deterministic
history operators `T_n : ℝ^{n+1} → ℝ`, and `L^2` martingale-difference noise `W_n` with
`∑_n 𝔼[W_n^2] < ∞`, the iterates `X_{n+1} = T_n(X_0, …, X_n) + W_n` converge to `x_*`
almost surely. -/
theorem regular_dvoretzky_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X W : ℕ → Ω → ℝ}
    {T : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ} {α β γ : ℕ → ℝ} {xStar : ℝ}
    (hX_adapt : StronglyAdapted ℱ X)
    (hT_meas : ∀ n, Measurable (T n))
    (hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n))
    (hstep : ∀ n ω, X (n + 1) ω = T n (fun i : Fin (n + 1) ↦ X i.1 ω) + W n ω)
    (hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0)
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P))
    (hα_nn : ∀ n, 0 ≤ α n)
    (hβ_nn : ∀ n, 0 ≤ β n)
    (hγ_nn : ∀ n, 0 ≤ γ n)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hβ_sum : Summable β)
    (hγ_nsum : ¬ Summable γ)
    (hT_bnd : ∀ n (x : Fin (n + 1) → ℝ),
      |T n x - xStar| ≤ max (α n) ((1 + β n) * |x ⟨n, Nat.lt_succ_self n⟩ - xStar| - γ n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) :=
  extended_dvoretzky_adapted_operator_ae_tendsto
    (T := fun n x _ ↦ T n x)
    (α := fun n _ ↦ α n) (β := fun n _ ↦ β n) (γ := fun n _ ↦ γ n)
    hX_adapt (fun n ↦ (hT_meas n).comp measurable_fst) hW_meas hstep hW_cond hW_L2 hW_sum
    (fun n _ ↦ hα_nn n) (fun n _ ↦ hβ_nn n) (fun n _ ↦ hγ_nn n)
    (ae_of_all P fun _ ↦ hα_zero) (ae_of_all P fun _ ↦ hβ_sum) (ae_of_all P fun _ ↦ hγ_nsum)
    (fun n _ x ↦ hT_bnd n x)

/-- **Regular Dvoretzky's Theorem**, probability-one form:
`P {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar)} = 1`. -/
theorem regular_dvoretzky_measure_tendsto_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X W : ℕ → Ω → ℝ}
    {T : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ} {α β γ : ℕ → ℝ} {xStar : ℝ}
    (hX_adapt : StronglyAdapted ℱ X)
    (hT_meas : ∀ n, Measurable (T n))
    (hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n))
    (hstep : ∀ n ω, X (n + 1) ω = T n (fun i : Fin (n + 1) ↦ X i.1 ω) + W n ω)
    (hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0)
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P))
    (hα_nn : ∀ n, 0 ≤ α n)
    (hβ_nn : ∀ n, 0 ≤ β n)
    (hγ_nn : ∀ n, 0 ≤ γ n)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hβ_sum : Summable β)
    (hγ_nsum : ¬ Summable γ)
    (hT_bnd : ∀ n (x : Fin (n + 1) → ℝ),
      |T n x - xStar| ≤ max (α n) ((1 + β n) * |x ⟨n, Nat.lt_succ_self n⟩ - xStar| - γ n)) :
    P {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar)} = 1 :=
  measure_eq_one_of_ae_measurableSet (measurableSet_tendsto_nhds hX_adapt xStar)
    (regular_dvoretzky_ae_tendsto hX_adapt hT_meas hW_meas hstep hW_cond hW_L2 hW_sum
      hα_nn hβ_nn hγ_nn hα_zero hβ_sum hγ_nsum hT_bnd)

end RegularDvoretzky

/-! ### Multiplicative-Contraction Variants -/

section MultiplicativeContraction

/-- **Extended Dvoretzky's Theorem (Multiplicative-Contraction Variant)**: replaces the additive
contraction bound `(1 + β_n)|X_n - x_*| - γ_n` by the multiplicative bound
`(1 + β_n - γ_n)|X_n - x_*|`. -/
theorem extended_dvoretzky_mul_contraction_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X T W α β γ : ℕ → Ω → ℝ} {xStar : ℝ}
    (hT_adapt : StronglyAdapted ℱ T)
    (hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n))
    (hstep : ∀ n ω, X (n + 1) ω = T n ω + W n ω)
    (hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0)
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P))
    (hα_nn : ∀ n ω, 0 ≤ α n ω)
    (hβ_nn : ∀ n ω, 0 ≤ β n ω)
    (hγ_nn : ∀ n ω, 0 ≤ γ n ω)
    (hα_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ α n ω) atTop (𝓝 0))
    (hβ_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ β n ω))
    (hγ_nsum : ∀ᵐ ω ∂P, ¬ Summable (fun n ↦ γ n ω))
    (hT_bnd : ∀ n ω,
      |T n ω - xStar| ≤ max (α n ω) ((1 + β n ω - γ n ω) * |X n ω - xStar|)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) := by
  let ρ : ℕ → Ω → ℝ := fun n ω ↦ 1 / (1 + ∑ k ∈ Finset.range (n + 1), γ k ω)
  let α' : ℕ → Ω → ℝ := fun n ω ↦ max (α n ω) ((1 + β n ω) * ρ n ω)
  let γ' : ℕ → Ω → ℝ := fun n ω ↦ γ n ω * ρ n ω
  have hρ_pos : ∀ n ω, 0 < ρ n ω := fun n ω ↦ by
    dsimp only [ρ]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), γ k ω :=
      Finset.sum_nonneg fun k _ ↦ hγ_nn k ω
    positivity
  have hα'_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ α' n ω) atTop (𝓝 0) := by
    filter_upwards [hα_zero, hβ_sum, hγ_nsum] with ω hα_ω hβ_ω hγ_ω
    have ⟨_, hρ_ω, _⟩ := inv_one_add_sum_props (fun n ↦ hγ_nn n ω) hγ_ω
    have h1β_ω : Tendsto (fun n ↦ 1 + β n ω) atTop (𝓝 1) := by
      simpa only [add_zero] using hβ_ω.tendsto_atTop_zero.const_add 1
    have hprod_ω : Tendsto (fun n ↦ (1 + β n ω) * ρ n ω) atTop (𝓝 0) := by
      simpa only [mul_zero] using h1β_ω.mul hρ_ω
    simpa only [max_self] using hα_ω.max hprod_ω
  have hγ'_nsum : ∀ᵐ ω ∂P, ¬ Summable (fun n ↦ γ' n ω) := by
    filter_upwards [hγ_nsum] with ω hγ_ω
    exact (inv_one_add_sum_props (fun n ↦ hγ_nn n ω) hγ_ω).2.2
  refine extended_dvoretzky_ae_tendsto hT_adapt hW_meas hstep hW_cond hW_L2 hW_sum
    (fun n ω ↦ le_max_of_le_left (hα_nn n ω)) hβ_nn
    (fun n ω ↦ mul_nonneg (hγ_nn n ω) (hρ_pos n ω).le)
    hα'_zero hβ_sum hγ'_nsum ?_
  intro n ω
  exact (hT_bnd n ω).trans
    (max_mul_sub_le_max_sub_of_nonneg (hβ_nn n ω) (hγ_nn n ω))

/-- **Regular Dvoretzky's Theorem (Multiplicative-Contraction Variant)**: deterministic
`α_n, β_n, γ_n` and measurable history operators `T_n : ℝ^{n+1} → ℝ` satisfying
`|T_n(x_0, …, x_n) - x_*| ≤ max(α_n, (1 + β_n - γ_n)|x_n - x_*|)`. -/
theorem regular_dvoretzky_mul_contraction_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X W : ℕ → Ω → ℝ}
    {T : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ} {α β γ : ℕ → ℝ} {xStar : ℝ}
    (hX_adapt : StronglyAdapted ℱ X)
    (hT_meas : ∀ n, Measurable (T n))
    (hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n))
    (hstep : ∀ n ω, X (n + 1) ω = T n (fun i : Fin (n + 1) ↦ X i.1 ω) + W n ω)
    (hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0)
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P))
    (hα_nn : ∀ n, 0 ≤ α n)
    (hβ_nn : ∀ n, 0 ≤ β n)
    (hγ_nn : ∀ n, 0 ≤ γ n)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hβ_sum : Summable β)
    (hγ_nsum : ¬ Summable γ)
    (hT_bnd : ∀ n (x : Fin (n + 1) → ℝ),
      |T n x - xStar| ≤ max (α n) ((1 + β n - γ n) * |x ⟨n, Nat.lt_succ_self n⟩ - xStar|)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) :=
  extended_dvoretzky_mul_contraction_ae_tendsto
    (T := fun n ω ↦ T n (fun i : Fin (n + 1) ↦ X i.1 ω))
    (α := fun n _ ↦ α n) (β := fun n _ ↦ β n) (γ := fun n _ ↦ γ n)
    (stronglyAdapted_comp_history (T := fun n x _ ↦ T n x) hX_adapt
      fun n ↦ (hT_meas n).comp measurable_fst)
    hW_meas hstep hW_cond hW_L2 hW_sum
    (fun n _ ↦ hα_nn n) (fun n _ ↦ hβ_nn n) (fun n _ ↦ hγ_nn n)
    (ae_of_all P fun _ ↦ hα_zero) (ae_of_all P fun _ ↦ hβ_sum) (ae_of_all P fun _ ↦ hγ_nsum)
    (fun n _ ↦ hT_bnd n (fun i : Fin (n + 1) ↦ X i.1 _))

end MultiplicativeContraction

end Papers.arxiv_2202_05959
