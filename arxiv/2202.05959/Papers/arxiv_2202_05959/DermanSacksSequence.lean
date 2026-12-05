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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2202_05959.ClassicalSeries

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Deterministic Derman–Sacks Sequence Lemma and Step Inequalities

Deterministic analytic core of the Derman–Sacks proof of Dvoretzky's stochastic approximation
theorem (`arXiv:2202.05959`, Section 3.1):

1. **Finite products `prodOneAdd`**: properties of `∏_{j < n} (1 + b_j)` for `b_j ≥ 0`,
   including exponential upper bounds `prodOneAdd b n ≤ exp (∑' j, b_j)` when `Summable b` and
   monotonicity/lower-boundedness of `(prodOneAdd b n)⁻¹`.
2. **Backward-iteration inequality (`dermanSacks_backward_bound`)**: iterating
   `ξ_{n+1} ≤ max(a_n, (1 + b_n) ξ_n + δ_n - c_n)` backward from `n` to `N ≥ N₀`.
3. **Derman–Sacks sequence lemma (`dermanSacks_sequence_tendsto_zero`)**: if `a_n, b_n, c_n, ξ_n`
   are nonnegative real sequences with `a_n → 0`, `∑_n b_n < ∞`, `∑_n c_n = ∞`, `∑_n δ_n`
   converges, and `ξ_{n+1} ≤ max(a_n, (1 + b_n) ξ_n + δ_n - c_n)` for `n ≥ N₀`, then `ξ_n → 0`.
4. **Sign modulation and step bounds (`dsSign`, `abs_step_le_max_two_mul_of_dsSign`,
   `max_mul_sub_le_max_sub_of_nonneg`)**: elementary inequalities reducing Dvoretzky's stochastic
   recurrence (and its multiplicative-contraction variant) to the deterministic sequence lemma.

## Main declarations

* `Papers.arxiv_2202_05959.prodOneAdd`: partial products `∏ j ∈ Finset.range n, (1 + b j)`.
* `Papers.arxiv_2202_05959.dermanSacks_backward_bound`: backward-iteration inequality
  (`DS_1_helper`).
* `Papers.arxiv_2202_05959.dermanSacks_sequence_tendsto_zero`: deterministic Derman–Sacks
  convergence lemma (`DS_lemma1`).
* `Papers.arxiv_2202_05959.dsSign`: sign function `if 0 ≤ t then 1 else -1` (`sgn`).
* `Papers.arxiv_2202_05959.abs_add_le_max_two_mul_of_dsSign` and
  `Papers.arxiv_2202_05959.abs_step_le_max_two_mul_of_dsSign`: sign-modulated step bounds.
* `Papers.arxiv_2202_05959.max_mul_sub_le_max_sub_of_nonneg`: reduction from multiplicative
  contraction `(1 + β - γ) |x|` to additive contraction `(1 + β) |x| - γ ρ`.

## Source correspondence

* `sec3_1_form_overview.tex`:
  - Section 3.1 (`|X_{n+1}| ≤ max(2 α_n, (1 + β_n)|X_n| + Z_n - γ_n)`):
    `dsSign`, `measurable_dsSign`, `abs_add_le_max_two_mul_of_dsSign`,
    `abs_step_le_max_two_mul_of_dsSign`.
  -  (`DS_1_helper`, `DS_lemma1`):
    `dermanSacks_backward_bound`, `dermanSacks_sequence_tendsto_zero`.
  - Section 3.1 item 3 (`|T_n(x_1, …, x_n) - x_*| ≤ max(α_n, (1 + β_n - γ_n)|x_n - x_*|)`):
    `max_mul_sub_le_max_sub_of_nonneg`.

## Formalization Notes

None.
-/

public section

open Filter Finset Topology

namespace Papers.arxiv_2202_05959

/-! ### Finite products `∏_{j < n} (1 + b_j)` -/

section ProdOneAdd

/-- Partial product `∏_{j < n} (1 + b j)` of factors `1 + b j`. -/
def prodOneAdd (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + b j)

/-- Definitional expansion of `prodOneAdd`. -/
theorem prodOneAdd_def (b : ℕ → ℝ) :
    prodOneAdd b = fun n ↦ ∏ j ∈ Finset.range n, (1 + b j) := by
  funext n
  rfl

/-- The empty partial product `prodOneAdd b 0` equals `1`. -/
@[simp]
theorem prodOneAdd_zero (b : ℕ → ℝ) : prodOneAdd b 0 = 1 := by
  simp [prodOneAdd]

/-- Step relation `prodOneAdd b (n + 1) = prodOneAdd b n * (1 + b n)`. -/
@[simp]
theorem prodOneAdd_succ (b : ℕ → ℝ) (n : ℕ) :
    prodOneAdd b (n + 1) = prodOneAdd b n * (1 + b n) := by
  simp [prodOneAdd, Finset.prod_range_succ]

/-- When `b` is nonnegative, every partial product `prodOneAdd b n` is at least `1`. -/
theorem one_le_prodOneAdd {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (n : ℕ) :
    1 ≤ prodOneAdd b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prodOneAdd_succ]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ prodOneAdd b n * (1 + b n) :=
          mul_le_mul ih (by linarith [hb n]) zero_le_one (by linarith)

/-- When `b` is nonnegative, every partial product `prodOneAdd b n` is strictly positive. -/
theorem prodOneAdd_pos {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (n : ℕ) :
    0 < prodOneAdd b n :=
  lt_of_lt_of_le zero_lt_one (one_le_prodOneAdd hb n)

/-- When `b` is nonnegative, `prodOneAdd b` is monotone. -/
theorem prodOneAdd_mono {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    Monotone (prodOneAdd b) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [prodOneAdd_succ]
  calc prodOneAdd b n = prodOneAdd b n * 1 := (mul_one _).symm
    _ ≤ prodOneAdd b n * (1 + b n) :=
        mul_le_mul le_rfl (by linarith [hb n]) zero_le_one (prodOneAdd_pos hb n).le

/-- Exponential upper bound `∏_{j < n} (1 + b j) ≤ exp (∑_{j < n} b j)` via `1 + x ≤ exp x`. -/
theorem prodOneAdd_le_exp_sum {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (n : ℕ) :
    prodOneAdd b n ≤ Real.exp (∑ j ∈ Finset.range n, b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prodOneAdd_succ, Finset.sum_range_succ, Real.exp_add]
    refine mul_le_mul ih ?_ (by linarith [hb n]) (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (b n)]

/-- Uniform upper bound `prodOneAdd b n ≤ exp (∑' j, b j)` for a nonnegative summable sequence. -/
theorem prodOneAdd_le_exp_tsum {b : ℕ → ℝ} (hb_nn : ∀ n, 0 ≤ b n)
    (hb_sum : Summable b) (n : ℕ) :
    prodOneAdd b n ≤ Real.exp (∑' j, b j) :=
  (prodOneAdd_le_exp_sum hb_nn n).trans
    (Real.exp_le_exp.mpr (hb_sum.sum_le_tsum (Finset.range n) fun j _ ↦ hb_nn j))

/-- When `b` is nonnegative, the reciprocals `(prodOneAdd b n)⁻¹` form an antitone sequence. -/
theorem antitone_inv_prodOneAdd {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    Antitone (fun n ↦ (prodOneAdd b n)⁻¹) :=
  fun _ _ hmn ↦ inv_anti₀ (prodOneAdd_pos hb _) (prodOneAdd_mono hb hmn)

/-- When `b` is nonnegative, the range of `(prodOneAdd b n)⁻¹` is bounded below by `0`. -/
theorem bddBelow_range_inv_prodOneAdd {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    BddBelow (Set.range fun n ↦ (prodOneAdd b n)⁻¹) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact inv_nonneg.mpr (prodOneAdd_pos hb n).le⟩

end ProdOneAdd

/-! ### Backward-iteration inequality and Derman–Sacks convergence lemma -/

section DermanSacksSequence

/-- Backward-iteration bound for the Derman–Sacks recurrence
`ξ (n + 1) ≤ max (a n) ((1 + b n) * ξ n + δ n - c n)`. For `N₀ ≤ N < n`, either `ξ n` is
bounded by a term starting from `a k` at some intermediate index `k ∈ [N, n)`, or `ξ n` is
bounded by the propagated value starting from `ξ N`. -/
theorem dermanSacks_backward_bound {a b c δ ξ : ℕ → ℝ} {N₀ : ℕ}
    (hb_nn : ∀ n, 0 ≤ b n)
    (hstep : ∀ n, N₀ ≤ n → ξ (n + 1) ≤ max (a n) ((1 + b n) * ξ n + δ n - c n)) :
    ∀ {N n : ℕ}, N₀ ≤ N → N < n →
      (∃ k ∈ Finset.Ico N n,
        ξ n ≤ a k * (prodOneAdd b n / prodOneAdd b (k + 1)) +
          prodOneAdd b n * ∑ j ∈ Finset.Ico (k + 1) n, (δ j - c j) / prodOneAdd b (j + 1)) ∨
      ξ n ≤ prodOneAdd b n / prodOneAdd b N * ξ N +
        prodOneAdd b n * ∑ j ∈ Finset.Ico N n, (δ j - c j) / prodOneAdd b (j + 1) := by
  intro N n hN₀N hNn
  have hP_ne : ∀ m, prodOneAdd b m ≠ 0 := fun m ↦ (prodOneAdd_pos hb_nn m).ne'
  induction n, hNn using Nat.le_induction with
  | base =>
    rcases le_max_iff.mp (hstep N hN₀N) with hle | hle
    · left
      refine ⟨N, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self N⟩, ?_⟩
      rw [div_self (hP_ne (N + 1)), Finset.Ico_self, Finset.sum_empty, mul_one, mul_zero,
        add_zero]
      exact hle
    · right
      rw [Finset.sum_Ico_succ_top (le_refl N), Finset.Ico_self, Finset.sum_empty, zero_add,
        mul_div_cancel₀ _ (hP_ne (N + 1)), prodOneAdd_succ,
        mul_div_cancel_left₀ _ (hP_ne N)]
      linarith
  | succ m hNm ih =>
    have hN₀m : N₀ ≤ m := le_trans hN₀N (Nat.le_of_lt hNm)
    rcases le_max_iff.mp (hstep m hN₀m) with hle | hle
    · left
      refine ⟨m, Finset.mem_Ico.mpr ⟨Nat.le_of_lt hNm, Nat.lt_succ_self m⟩, ?_⟩
      rw [div_self (hP_ne (m + 1)), Finset.Ico_self, Finset.sum_empty, mul_one, mul_zero,
        add_zero]
      exact hle
    · have h1b : 0 ≤ 1 + b m := by linarith [hb_nn m]
      rcases ih with ⟨k, hk, hξm⟩ | hξm
      · left
        obtain ⟨hNk, hkm⟩ := Finset.mem_Ico.mp hk
        refine ⟨k, Finset.mem_Ico.mpr ⟨hNk, Nat.lt_succ_of_lt hkm⟩, ?_⟩
        have hmul := mul_le_mul_of_nonneg_left hξm h1b
        have hstep_eq :
            (1 + b m) * (a k * (prodOneAdd b m / prodOneAdd b (k + 1)) +
              prodOneAdd b m * ∑ j ∈ Finset.Ico (k + 1) m, (δ j - c j) / prodOneAdd b (j + 1)) +
              δ m - c m =
            a k * (prodOneAdd b (m + 1) / prodOneAdd b (k + 1)) +
              prodOneAdd b (m + 1) *
                ∑ j ∈ Finset.Ico (k + 1) (m + 1), (δ j - c j) / prodOneAdd b (j + 1) := by
          rw [Finset.sum_Ico_succ_top hkm, prodOneAdd_succ b m,
            mul_add (prodOneAdd b m * (1 + b m)),
            mul_div_cancel₀ _ (by rw [← prodOneAdd_succ]; exact hP_ne (m + 1))]
          ring
        linarith
      · right
        have hmul := mul_le_mul_of_nonneg_left hξm h1b
        have hstep_eq :
            (1 + b m) * (prodOneAdd b m / prodOneAdd b N * ξ N +
              prodOneAdd b m * ∑ j ∈ Finset.Ico N m, (δ j - c j) / prodOneAdd b (j + 1)) +
              δ m - c m =
            prodOneAdd b (m + 1) / prodOneAdd b N * ξ N +
              prodOneAdd b (m + 1) *
                ∑ j ∈ Finset.Ico N (m + 1), (δ j - c j) / prodOneAdd b (j + 1) := by
          rw [Finset.sum_Ico_succ_top (Nat.le_of_lt hNm), prodOneAdd_succ b m,
            mul_add (prodOneAdd b m * (1 + b m)),
            mul_div_cancel₀ _ (by rw [← prodOneAdd_succ]; exact hP_ne (m + 1))]
          ring
        linarith

/-- Helper: partial sums of a nonnegative non-summable series tend to `+∞`. -/
private lemma tendsto_sum_range_atTop_of_nonneg_not_summable {u : ℕ → ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hu_nsum : ¬ Summable u) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, u k) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦ hu_nn k) ?_
  intro b
  by_contra h
  push Not at h
  exact hu_nsum (summable_of_sum_range_le hu_nn fun n ↦ (h n).le)

/-- **Derman–Sacks Sequence Lemma**: if `{a_n}`, `{b_n}`, `{c_n}`, `{ξ_n}` are nonnegative real
sequences with `a_n → 0`, `∑_n b_n < ∞`, `∑_n c_n = ∞`, `∑_n δ_n` convergent, and
`ξ_{n+1} ≤ max(a_n, (1 + b_n) ξ_n + δ_n - c_n)` for all `n ≥ N₀`, then `ξ_n → 0`. -/
theorem dermanSacks_sequence_tendsto_zero {a b c δ ξ : ℕ → ℝ} {N₀ : ℕ} {S : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n)
    (hb_nn : ∀ n, 0 ≤ b n)
    (hc_nn : ∀ n, 0 ≤ c n)
    (hξ_nn : ∀ n, 0 ≤ ξ n)
    (ha_zero : Tendsto a atTop (𝓝 0))
    (hb_sum : Summable b)
    (hc_nsum : ¬ Summable c)
    (hδ_conv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, δ k) atTop (𝓝 S))
    (hstep : ∀ n, N₀ ≤ n → ξ (n + 1) ≤ max (a n) ((1 + b n) * ξ n + δ n - c n)) :
    Tendsto ξ atTop (𝓝 0) := by
  let E : ℝ := Real.exp (∑' j, b j)
  have hE_pos : 0 < E := Real.exp_pos _
  have hP_le_E : ∀ m, prodOneAdd b m ≤ E := prodOneAdd_le_exp_tsum hb_nn hb_sum
  have hP_div_le_E : ∀ k n, prodOneAdd b n / prodOneAdd b k ≤ E := fun k n ↦
    (div_le_self (prodOneAdd_pos hb_nn n).le (one_le_prodOneAdd hb_nn k)).trans (hP_le_E n)
  have hδP_conv : ∃ L : ℝ,
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, δ j / prodOneAdd b (j + 1)) atTop (𝓝 L) := by
    have hanti : Antitone (fun j ↦ (prodOneAdd b (j + 1))⁻¹) :=
      fun _ _ hmn ↦ antitone_inv_prodOneAdd hb_nn (Nat.add_le_add_right hmn 1)
    have hbdd : BddBelow (Set.range fun j ↦ (prodOneAdd b (j + 1))⁻¹) :=
      ⟨0, by rintro _ ⟨j, rfl⟩; exact inv_nonneg.mpr (prodOneAdd_pos hb_nn (j + 1)).le⟩
    obtain ⟨L, hL⟩ := tendsto_sum_mul_of_antitone_bddBelow hanti hbdd hδ_conv
    refine ⟨L, hL.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_⟩
    rw [inv_mul_eq_div]
  obtain ⟨L, hδP_lim⟩ := hδP_conv
  have hcP_top :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c j / prodOneAdd b (j + 1)) atTop atTop := by
    have hcE_nsum : ¬ Summable (fun j ↦ c j / E) := by
      intro hsum
      apply hc_nsum
      exact (hsum.mul_right E).congr fun j ↦ div_mul_cancel₀ (c j) hE_pos.ne'
    have hcE_top : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c j / E) atTop atTop :=
      tendsto_sum_range_atTop_of_nonneg_not_summable
        (fun j ↦ div_nonneg (hc_nn j) hE_pos.le) hcE_nsum
    refine tendsto_atTop_mono (fun n ↦ Finset.sum_le_sum fun j _ ↦ ?_) hcE_top
    exact div_le_div_of_nonneg_left (hc_nn j) (prodOneAdd_pos hb_nn (j + 1)) (hP_le_E (j + 1))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ha_zero (ε / (2 * E)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hδP_lim.cauchySeq (ε / (2 * E)) (by positivity)
  let N : ℕ := max N₀ (max N₁ N₂)
  have hN₀N : N₀ ≤ N := le_max_left _ _
  have hN₁N : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN₂N : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have htail_Ico : ∀ {p q : ℕ}, N₂ ≤ p → p ≤ q →
      prodOneAdd b q * ∑ j ∈ Finset.Ico p q, (δ j - c j) / prodOneAdd b (j + 1) ≤ ε / 2 := by
    intro p q hp hpq
    have hsplit :
        ∑ j ∈ Finset.Ico p q, (δ j - c j) / prodOneAdd b (j + 1) =
          (∑ j ∈ Finset.Ico p q, δ j / prodOneAdd b (j + 1)) -
            (∑ j ∈ Finset.Ico p q, c j / prodOneAdd b (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ sub_div _ _ _
    have hc_sum_nn : 0 ≤ ∑ j ∈ Finset.Ico p q, c j / prodOneAdd b (j + 1) :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (hc_nn j) (prodOneAdd_pos hb_nn (j + 1)).le
    have hδ_diff : ∑ j ∈ Finset.Ico p q, δ j / prodOneAdd b (j + 1) < ε / (2 * E) := by
      rw [Finset.sum_Ico_eq_sub _ hpq]
      have hdist := hN₂ q (hp.trans hpq) p hp
      rw [Real.dist_eq] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    have hsum_le : ∑ j ∈ Finset.Ico p q, (δ j - c j) / prodOneAdd b (j + 1) ≤ ε / (2 * E) := by
      linarith
    have hP_pos : 0 < prodOneAdd b q := prodOneAdd_pos hb_nn q
    have hP_le : prodOneAdd b q ≤ E := hP_le_E q
    by_cases hnonneg : 0 ≤ ∑ j ∈ Finset.Ico p q, (δ j - c j) / prodOneAdd b (j + 1)
    · calc prodOneAdd b q * ∑ j ∈ Finset.Ico p q, (δ j - c j) / prodOneAdd b (j + 1)
          ≤ E * (ε / (2 * E)) := mul_le_mul hP_le hsum_le hnonneg hE_pos.le
        _ = ε / 2 := by field_simp
    · have hneg : prodOneAdd b q * ∑ j ∈ Finset.Ico p q, (δ j - c j) / prodOneAdd b (j + 1) < 0 :=
        mul_neg_of_pos_of_neg hP_pos (not_le.mp hnonneg)
      linarith
  let C₀ : ℝ :=
    (∑ j ∈ Finset.range N, c j / prodOneAdd b (j + 1)) +
      (L + 1 - ∑ j ∈ Finset.range N, δ j / prodOneAdd b (j + 1)) + E * ξ N
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hcP_top.eventually (eventually_ge_atTop C₀))
  obtain ⟨N₄, hN₄⟩ := Metric.tendsto_atTop.mp hδP_lim 1 zero_lt_one
  refine ⟨max (N + 1) (max N₃ N₄), fun n hn ↦ ?_⟩
  have hNn : N < n := Nat.lt_of_succ_le (le_of_max_le_left hn)
  have hN₃n : N₃ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hN₄n : N₄ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hξn_lt : ξ n < ε := by
    rcases dermanSacks_backward_bound hb_nn hstep hN₀N hNn with ⟨k, hk, hbound⟩ | hbound
    · obtain ⟨hNk, hkn⟩ := Finset.mem_Ico.mp hk
      have hak : a k < ε / (2 * E) := by
        have hdist := hN₁ k (hN₁N.trans hNk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn k)] at hdist
        exact hdist
      have hterm1 : a k * (prodOneAdd b n / prodOneAdd b (k + 1)) < ε / 2 := by
        calc a k * (prodOneAdd b n / prodOneAdd b (k + 1))
            ≤ a k * E := mul_le_mul_of_nonneg_left (hP_div_le_E (k + 1) n) (ha_nn k)
          _ < (ε / (2 * E)) * E := mul_lt_mul_of_pos_right hak hE_pos
          _ = ε / 2 := by field_simp
      have hterm2 :
          prodOneAdd b n * ∑ j ∈ Finset.Ico (k + 1) n, (δ j - c j) / prodOneAdd b (j + 1) ≤
            ε / 2 :=
        htail_Ico (hN₂N.trans (hNk.trans (Nat.le_succ k))) hkn
      linarith
    · have hterm1 : prodOneAdd b n / prodOneAdd b N * ξ N ≤ E * ξ N :=
        mul_le_mul_of_nonneg_right (hP_div_le_E N n) (hξ_nn N)
      have hδn_le : ∑ j ∈ Finset.range n, δ j / prodOneAdd b (j + 1) ≤ L + 1 := by
        have hdist := hN₄ n hN₄n
        rw [Real.dist_eq] at hdist
        linarith [le_abs_self ((∑ j ∈ Finset.range n, δ j / prodOneAdd b (j + 1)) - L)]
      have hsum_le :
          ∑ j ∈ Finset.Ico N n, (δ j - c j) / prodOneAdd b (j + 1) ≤ -(E * ξ N) := by
        have hsplit :
            ∑ j ∈ Finset.Ico N n, (δ j - c j) / prodOneAdd b (j + 1) =
              ((∑ j ∈ Finset.range n, δ j / prodOneAdd b (j + 1)) -
                  ∑ j ∈ Finset.range N, δ j / prodOneAdd b (j + 1)) -
                ((∑ j ∈ Finset.range n, c j / prodOneAdd b (j + 1)) -
                  ∑ j ∈ Finset.range N, c j / prodOneAdd b (j + 1)) := by
          rw [← Finset.sum_Ico_eq_sub _ hNn.le, ← Finset.sum_Ico_eq_sub _ hNn.le,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ sub_div _ _ _
        have hcn := hN₃ n hN₃n
        dsimp only [C₀] at hcn
        linarith
      have hneg_rhs : -(E * ξ N) ≤ 0 := neg_nonpos.mpr (mul_nonneg hE_pos.le (hξ_nn N))
      have hterm2 :
          prodOneAdd b n * ∑ j ∈ Finset.Ico N n, (δ j - c j) / prodOneAdd b (j + 1) ≤
            -(E * ξ N) := by
        calc prodOneAdd b n * ∑ j ∈ Finset.Ico N n, (δ j - c j) / prodOneAdd b (j + 1)
            ≤ prodOneAdd b n * (-(E * ξ N)) :=
              mul_le_mul_of_nonneg_left hsum_le (prodOneAdd_pos hb_nn n).le
          _ ≤ 1 * (-(E * ξ N)) :=
              mul_le_mul_of_nonpos_right (one_le_prodOneAdd hb_nn n) hneg_rhs
          _ = -(E * ξ N) := one_mul _
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hξ_nn n)]
  exact hξn_lt

end DermanSacksSequence

/-! ### Sign modulation and step inequalities -/

section SignAndStepBounds

/-- Sign function taking value `1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
noncomputable def dsSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- Definitional expansion of `dsSign`. -/
theorem dsSign_def : dsSign = fun t ↦ if 0 ≤ t then 1 else -1 := by
  funext t
  rfl

/-- Multiplying `t` by `dsSign t` yields `|t|`. -/
@[simp]
theorem dsSign_mul_self_abs (t : ℝ) : dsSign t * t = |t| := by
  dsimp only [dsSign]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

/-- The absolute value of `dsSign t` is always `1`. -/
@[simp]
theorem abs_dsSign (t : ℝ) : |dsSign t| = 1 := by
  dsimp only [dsSign]
  split_ifs <;> norm_num

/-- The square of `dsSign t` is always `1`. -/
@[simp]
theorem dsSign_sq (t : ℝ) : dsSign t ^ 2 = 1 := by
  dsimp only [dsSign]
  split_ifs <;> norm_num

/-- `dsSign : ℝ → ℝ` is Borel measurable. -/
theorem measurable_dsSign : Measurable dsSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- If `|dsSign t * w| ≤ α`, then `|t + w| ≤ max (2 * α) (|t| + dsSign t * w)`. -/
theorem abs_add_le_max_two_mul_of_dsSign {t w α : ℝ} (hw : |dsSign t * w| ≤ α) :
    |t + w| ≤ max (2 * α) (|t| + dsSign t * w) := by
  have habs_eq : |t + w| = |(|t| + dsSign t * w)| := by
    calc |t + w| = |dsSign t| * |t + w| := by rw [abs_dsSign, one_mul]
      _ = |dsSign t * (t + w)| := (abs_mul _ _).symm
      _ = |dsSign t * t + dsSign t * w| := by rw [mul_add]
      _ = |(|t| + dsSign t * w)| := by rw [dsSign_mul_self_abs]
  rw [habs_eq]
  by_cases hu : 0 ≤ |t| + dsSign t * w
  · rw [abs_of_nonneg hu]
    exact le_max_right _ _
  · rw [abs_of_neg (not_le.mp hu)]
    have h1 : -dsSign t * w ≤ |dsSign t * w| := by
      rw [neg_mul]
      exact neg_le_abs _
    have hα_nn : 0 ≤ α := (abs_nonneg _).trans hw
    have h2 : -(|t| + dsSign t * w) ≤ 2 * α := by
      linarith [abs_nonneg t]
    exact h2.trans (le_max_left _ _)

/-- Combining `|dsSign t * w| ≤ α` with `|t| ≤ max α ((1 + β) * |x| - γ)` yields
`|t + w| ≤ max (2 * α) ((1 + β) * |x| + dsSign t * w - γ)`. -/
theorem abs_step_le_max_two_mul_of_dsSign {t w x α β γ : ℝ}
    (hw : |dsSign t * w| ≤ α) (ht : |t| ≤ max α ((1 + β) * |x| - γ)) :
    |t + w| ≤ max (2 * α) ((1 + β) * |x| + dsSign t * w - γ) := by
  have h1 := abs_add_le_max_two_mul_of_dsSign hw
  have hzw : dsSign t * w ≤ α := (le_abs_self _).trans hw
  rcases le_max_iff.mp h1 with hleft | hright
  · exact hleft.trans (le_max_left _ _)
  · rcases le_max_iff.mp ht with ht1 | ht2
    · exact hright.trans ((by linarith : |t| + dsSign t * w ≤ 2 * α).trans (le_max_left _ _))
    · exact hright.trans
        ((by linarith : |t| + dsSign t * w ≤ (1 + β) * |x| + dsSign t * w - γ).trans
          (le_max_right _ _))

/-- Reduction from a multiplicative contraction `(1 + β - γ) * |x|` to an additive contraction
`(1 + β) * |x| - γ * ρ` for `0 ≤ β` and `0 ≤ γ`. -/
theorem max_mul_sub_le_max_sub_of_nonneg {α β γ ρ x : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    max α ((1 + β - γ) * |x|) ≤ max (max α ((1 + β) * ρ)) ((1 + β) * |x| - γ * ρ) := by
  refine max_le ((le_max_left α _).trans (le_max_left _ _)) ?_
  by_cases hx : |x| ≤ ρ
  · have h1 : (1 + β) * |x| ≤ (1 + β) * ρ :=
      mul_le_mul_of_nonneg_left hx (by linarith)
    have h2 : 0 ≤ γ * |x| := mul_nonneg hγ (abs_nonneg x)
    have h3 : (1 + β - γ) * |x| ≤ (1 + β) * ρ := by linarith
    exact h3.trans ((le_max_right α _).trans (le_max_left _ _))
  · have hx' : ρ ≤ |x| := (not_le.mp hx).le
    have h1 : γ * ρ ≤ γ * |x| := mul_le_mul_of_nonneg_left hx' hγ
    have h2 : (1 + β - γ) * |x| ≤ (1 + β) * |x| - γ * ρ := by linarith
    exact h2.trans (le_max_right _ _)

end SignAndStepBounds

end Papers.arxiv_2202_05959
