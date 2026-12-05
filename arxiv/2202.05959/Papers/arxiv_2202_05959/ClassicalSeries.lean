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

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Classical Series Theorems for the Derman–Sacks Proof of Dvoretzky's Theorem

Classical real-analysis series theorems used in the Derman–Sacks proof of Dvoretzky's stochastic
approximation theorem (`arXiv:2202.05959`, Section 4):

1. **Du Bois-Reymond's theorem** (no worst convergent series): for a nonnegative sequence
   `a : ℕ → ℝ`, `Summable a` if and only if there exists a positive sequence `b : ℕ → ℝ` tending to
   `+∞` with `Summable (fun n ↦ a n * b n)`.
2. **Abel's theorem** (no best divergent series): for a nonnegative sequence `a : ℕ → ℝ`,
   `¬ Summable a` if and only if there exists a positive sequence `ρ : ℕ → ℝ` tending to `0` with
   `¬ Summable (fun n ↦ a n * ρ n)`.
3. **Abel's descending convergence criterion**: if a real series `∑_n b_n` converges and `a : ℕ → ℝ`
   is antitone and bounded below, then `∑_n a_n * b_n` converges.

## Main declarations

* `Papers.arxiv_2202_05959.summable_iff_exists_pos_tendsto_atTop_summable_mul`: du Bois-Reymond's
  theorem (`no_worst_converge_iff`).
* `Papers.arxiv_2202_05959.exists_pos_tendsto_atTop_summable_mul_of_summable`: forward direction
  of du Bois-Reymond's theorem, also providing a positive sequence `α : ℕ → ℝ` tending to `0` with
  `Summable (fun n ↦ a n / α n ^ 2)`
  (`Papers.arxiv_2202_05959.exists_pos_tendsto_zero_summable_div_sq_of_summable`).
* `Papers.arxiv_2202_05959.not_summable_iff_exists_pos_tendsto_zero_not_summable_mul`: Abel's
  theorem on divergent series (`no_best_diverge_iff`).
* `Papers.arxiv_2202_05959.tendsto_sum_mul_of_antitone_bddBelow`: Abel's descending convergence
  criterion (`Abel_descending_convergence`).

## Source correspondence

* `sec3_1_form_overview.tex`:
  - : `summable_iff_exists_pos_tendsto_atTop_summable_mul`,
    `exists_pos_tendsto_atTop_summable_mul_of_summable`,
    `exists_pos_tendsto_zero_summable_div_sq_of_summable`.
  - Section 3.1 (Abel's descending convergence criterion):
    `tendsto_sum_mul_of_antitone_bddBelow`.
  - Section 3.1 item 3 (Abel's theorem `no_best_diverge_iff`):
    `not_summable_iff_exists_pos_tendsto_zero_not_summable_mul`.

## Formalization Notes

None.
-/

public section

open Filter Finset Topology

namespace Papers.arxiv_2202_05959

/-! ### Du Bois-Reymond's theorem (no worst convergent series) -/

section DuBoisReymond

/-- Elementary algebraic inequality `a / (√r + √s) ≤ 2 * (√r - √s)` when `a = r - s ≥ 0` and
`r > 0`, used to telescope `∑ a_n / √r_n`. -/
private lemma div_sqrt_le_two_mul_sub_sqrt {r s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    (r - s) / (Real.sqrt r + Real.sqrt s) ≤ Real.sqrt r - Real.sqrt s := by
  by_cases h0 : Real.sqrt r + Real.sqrt s = 0
  · have hr0 : Real.sqrt r = 0 := by nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg s]
    have hs0 : Real.sqrt s = 0 := by nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg s]
    rw [h0, div_zero, hr0, hs0, sub_self]
  · have hpos : 0 < Real.sqrt r + Real.sqrt s :=
      lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg s)) (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    have hsq : (Real.sqrt r - Real.sqrt s) * (Real.sqrt r + Real.sqrt s) = r - s := by
      nlinarith [Real.mul_self_sqrt (hs.trans hsr), Real.mul_self_sqrt hs]
    exact hsq.ge

/-- Forward direction of du Bois-Reymond's theorem: for any nonnegative summable sequence `a`,
there exists a strictly positive sequence `b : ℕ → ℝ` tending to `+∞` such that `a * b` is
summable. -/
theorem exists_pos_tendsto_atTop_summable_mul_of_summable {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Tendsto b atTop atTop ∧ Summable (fun n ↦ a n * b n) := by
  let r : ℕ → ℝ := fun n ↦ ∑' k, a (k + n)
  have hr_nn : ∀ n, 0 ≤ r n := fun n ↦ tsum_nonneg fun k ↦ ha_nn (k + n)
  have hr_tendsto : Tendsto r atTop (𝓝 0) := tendsto_sum_nat_add a
  have hr_step : ∀ n, r n - r (n + 1) = a n := fun n ↦ by
    have hshift : Summable (fun k ↦ a (k + n)) := (summable_nat_add_iff n).mpr ha_sum
    have hsplit := hshift.tsum_eq_zero_add
    dsimp only [r]
    have hrew : (∑' k, a (k + 1 + n)) = ∑' k, a (k + (n + 1)) := by
      congr 1; ext k; congr 1; omega
    rw [hsplit, zero_add, hrew]; ring
  let b : ℕ → ℝ := fun n ↦
    if hr : 0 < r n then 1 / Real.sqrt (r n) else (n : ℝ) + 1
  have hb_pos : ∀ n, 0 < b n := fun n ↦ by
    dsimp only [b]
    split_ifs with h
    · exact one_div_pos.mpr (Real.sqrt_pos.mpr h)
    · positivity
  have hb_top : Tendsto b atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hev : ∀ᶠ n in atTop, r n < (1 / M') ^ 2 := by
      have hpos : (0 : ℝ) < (1 / M') ^ 2 := sq_pos_of_pos (one_div_pos.mpr hM'_pos)
      exact hr_tendsto.eventually (gt_mem_nhds hpos)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge M
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    dsimp only [b]
    split_ifs with h
    · have hrlt : r n < (1 / M') ^ 2 := hN₁ n (le_of_max_le_left hn)
      have hsqrt_lt : Real.sqrt (r n) < 1 / M' := by
        rw [← Real.sqrt_sq (one_div_nonneg.mpr hM'_pos.le)]
        exact Real.sqrt_lt_sqrt (hr_nn n) hrlt
      have hle : M' ≤ 1 / Real.sqrt (r n) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr h)]
        have hmul := mul_lt_mul_of_pos_left hsqrt_lt hM'_pos
        rw [mul_one_div_cancel hM'_pos.ne'] at hmul
        exact hmul.le
      exact (le_max_left M 1).trans hle
    · have hN2n : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_right hn)
      linarith
  have hterm_le : ∀ n, a n * b n ≤ 2 * (Real.sqrt (r n) - Real.sqrt (r (n + 1))) := fun n ↦ by
    dsimp only [b]
    split_ifs with h
    · have hstep := hr_step n
      have hr_le : r (n + 1) ≤ r n := by linarith [ha_nn n]
      have hsqrt_le : Real.sqrt (r (n + 1)) ≤ Real.sqrt (r n) := Real.sqrt_le_sqrt hr_le
      have hdenom : Real.sqrt (r n) + Real.sqrt (r (n + 1)) ≤ 2 * Real.sqrt (r n) := by linarith
      have hpos1 : 0 < Real.sqrt (r n) + Real.sqrt (r (n + 1)) :=
        add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr h) (Real.sqrt_nonneg _)
      calc a n * (1 / Real.sqrt (r n))
          = 2 * (a n / (2 * Real.sqrt (r n))) := by ring
        _ ≤ 2 * (a n / (Real.sqrt (r n) + Real.sqrt (r (n + 1)))) := by
            gcongr
            exact ha_nn n
        _ = 2 * ((r n - r (n + 1)) / (Real.sqrt (r n) + Real.sqrt (r (n + 1)))) := by
            rw [hstep]
        _ ≤ 2 * (Real.sqrt (r n) - Real.sqrt (r (n + 1))) := by
            gcongr
            exact div_sqrt_le_two_mul_sub_sqrt (hr_nn (n + 1)) hr_le
    · have hr0 : r n = 0 := le_antisymm (not_lt.mp h) (hr_nn n)
      have ha0 : a n = 0 := by
        have hstep := hr_step n
        linarith [hr_nn (n + 1), ha_nn n]
      have hr1 : r (n + 1) = 0 := by
        have hstep := hr_step n
        linarith
      rw [ha0, zero_mul, hr0, hr1, sub_self, mul_zero]
  have hab_sum : Summable (fun n ↦ a n * b n) := by
    refine summable_of_sum_range_le (c := 2 * Real.sqrt (r 0))
      (fun n ↦ mul_nonneg (ha_nn n) (hb_pos n).le) fun N ↦ ?_
    calc ∑ n ∈ Finset.range N, a n * b n
        ≤ ∑ n ∈ Finset.range N, 2 * (Real.sqrt (r n) - Real.sqrt (r (n + 1))) :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = 2 * ∑ n ∈ Finset.range N, (Real.sqrt (r n) - Real.sqrt (r (n + 1))) := by
          rw [← Finset.mul_sum]
      _ = 2 * (Real.sqrt (r 0) - Real.sqrt (r N)) := by
          rw [Finset.sum_range_sub' (fun n ↦ Real.sqrt (r n)) N]
      _ ≤ 2 * Real.sqrt (r 0) := by
          linarith [Real.sqrt_nonneg (r N)]
  exact ⟨b, hb_pos, hb_top, hab_sum⟩

/-- **Du Bois-Reymond's theorem** (no worst convergent series): a nonnegative sequence `a : ℕ → ℝ`
is summable if and only if there exists a strictly positive sequence `b : ℕ → ℝ` tending to `+∞`
such that `fun n ↦ a n * b n` is summable. -/
theorem summable_iff_exists_pos_tendsto_atTop_summable_mul {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) :
    Summable a ↔
      ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Tendsto b atTop atTop ∧ Summable (fun n ↦ a n * b n) := by
  constructor
  · exact exists_pos_tendsto_atTop_summable_mul_of_summable ha_nn
  · rintro ⟨b, hb_pos, hb_top, hab_sum⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hb_top.eventually (eventually_ge_atTop 1))
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun n ↦ ha_nn (n + N)) (fun n ↦ ?_)
      ((summable_nat_add_iff N).mpr hab_sum)
    calc a (n + N) = a (n + N) * 1 := (mul_one _).symm
      _ ≤ a (n + N) * b (n + N) :=
          mul_le_mul_of_nonneg_left (hN (n + N) (Nat.le_add_left N n)) (ha_nn (n + N))

/-- Square-root corollary of du Bois-Reymond's theorem used in the Derman–Sacks proof: for any
nonnegative summable sequence `a : ℕ → ℝ`, there exists a strictly positive sequence `α : ℕ → ℝ`
tending to `0` such that `fun n ↦ a n / α n ^ 2` is summable. -/
theorem exists_pos_tendsto_zero_summable_div_sq_of_summable {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a) :
    ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ Tendsto α atTop (𝓝 0) ∧
      Summable (fun n ↦ a n / α n ^ 2) := by
  obtain ⟨b, hb_pos, hb_top, hab_sum⟩ :=
    exists_pos_tendsto_atTop_summable_mul_of_summable ha_nn ha_sum
  refine ⟨fun n ↦ 1 / Real.sqrt (b n), fun n ↦ one_div_pos.mpr (Real.sqrt_pos.mpr (hb_pos n)),
    ?_, ?_⟩
  · have hsqrt_top : Tendsto (fun n ↦ Real.sqrt (b n)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun M ↦ by
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hb_top ((max M 0) ^ 2)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hle : max M 0 ≤ Real.sqrt (b n) := by
          rw [← Real.sqrt_sq (le_max_right M 0)]
          exact Real.sqrt_le_sqrt (hN n hn)
        exact (le_max_left M 0).trans hle)
    exact (tendsto_inv_atTop_zero.comp hsqrt_top).congr fun _ ↦ (one_div _).symm
  · refine hab_sum.congr fun n ↦ ?_
    dsimp only
    rw [one_div, inv_pow, div_inv_eq_mul, Real.sq_sqrt (hb_pos n).le]

end DuBoisReymond

/-! ### Abel's theorem on divergent series (no best divergent series) -/

section AbelDivergence

/-- Partial-sum divergence helper: if `0 ≤ a` and `¬ Summable a`, then `∑_{k<n} a_k → +∞`. -/
private lemma tendsto_sum_range_atTop_of_not_summable {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_nsum : ¬ Summable a) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦ ha_nn k) ?_
  intro b
  by_contra h
  push Not at h
  exact ha_nsum (summable_of_sum_range_le ha_nn fun n ↦ (h n).le)

/-- **Abel's theorem on divergent series** (no best divergent series): a nonnegative sequence
`a : ℕ → ℝ` is not summable if and only if there exists a strictly positive sequence `ρ : ℕ → ℝ`
tending to `0` such that `fun n ↦ a n * ρ n` is still not summable. -/
theorem not_summable_iff_exists_pos_tendsto_zero_not_summable_mul {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) :
    ¬ Summable a ↔
      ∃ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
        ¬ Summable (fun n ↦ a n * ρ n) := by
  constructor
  · intro ha_nsum
    let S : ℕ → ℝ := fun n ↦ 1 + ∑ k ∈ Finset.range (n + 1), a k
    have hS_pos : ∀ n, 0 < S n := fun n ↦ by
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), a k := Finset.sum_nonneg fun k _ ↦ ha_nn k
      linarith
    have hS_mono : Monotone S := fun m n hmn ↦ by
      dsimp only [S]
      linarith [Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun k _ _ ↦ ha_nn k]
    have hS_top : Tendsto S atTop atTop := by
      have h1 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k) atTop atTop :=
        (tendsto_sum_range_atTop_of_not_summable ha_nn ha_nsum).comp (tendsto_add_atTop_nat 1)
      exact tendsto_atTop_add_const_left atTop 1 h1
    let ρ : ℕ → ℝ := fun n ↦ 1 / S n
    refine ⟨ρ, fun n ↦ one_div_pos.mpr (hS_pos n), ?_, ?_⟩
    · exact (tendsto_inv_atTop_zero.comp hS_top).congr fun _ ↦ (one_div _).symm
    · intro hsum
      have htail : Tendsto (fun N ↦ ∑' k, a (k + N) * ρ (k + N)) atTop (𝓝 0) :=
        tendsto_sum_nat_add (fun n ↦ a n * ρ n)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htail.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
      have hN' : ∑' k, a (k + N) * ρ (k + N) < 1 / 2 := hN N le_rfl
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (hS_top.eventually (eventually_ge_atTop (2 * S N + 1)))
      have hMN : N < max M (N + 1) := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right M (N + 1))
      let K : ℕ := max M (N + 1)
      have hSK : 2 * S N ≤ S K := by
        have h1 : 2 * S N + 1 ≤ S K := hM K (le_max_left M (N + 1))
        linarith
      have hIco_sum : ∑ k ∈ Finset.Ico (N + 1) (K + 1), a k = S K - S N := by
        dsimp only [S]
        rw [Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right hMN.le 1)]
        ring
      have hlower : 1 / 2 ≤ ∑ k ∈ Finset.Ico (N + 1) (K + 1), a k * ρ k := by
        have h1 : ∑ k ∈ Finset.Ico (N + 1) (K + 1), a k * (1 / S K) ≤
            ∑ k ∈ Finset.Ico (N + 1) (K + 1), a k * ρ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          dsimp only [ρ]
          refine mul_le_mul_of_nonneg_left ?_ (ha_nn k)
          have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
          exact one_div_le_one_div_of_le (hS_pos k) (hS_mono hkK)
        rw [← Finset.sum_mul, hIco_sum] at h1
        have h2 : 1 / 2 ≤ (S K - S N) * (1 / S K) := by
          rw [mul_one_div, le_div_iff₀ (hS_pos K)]
          linarith
        exact h2.trans h1
      have hupper : ∑ k ∈ Finset.Ico (N + 1) (K + 1), a k * ρ k ≤
          ∑' k, a (k + N) * ρ (k + N) := by
        have hsub : Finset.Ico (N + 1) (K + 1) ⊆ Finset.Ico N (K + 1) :=
          Finset.Ico_subset_Ico (Nat.le_succ N) le_rfl
        have hle1 : ∑ k ∈ Finset.Ico (N + 1) (K + 1), a k * ρ k ≤
            ∑ k ∈ Finset.Ico N (K + 1), a k * ρ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            mul_nonneg (ha_nn k) (one_div_pos.mpr (hS_pos k)).le
        have hIco_eq : ∑ k ∈ Finset.Ico N (K + 1), a k * ρ k =
            ∑ j ∈ Finset.range (K + 1 - N), a (N + j) * ρ (N + j) :=
          Finset.sum_Ico_eq_sum_range (fun k ↦ a k * ρ k) N (K + 1)
        rw [hIco_eq] at hle1
        have hshift : Summable (fun j ↦ a (j + N) * ρ (j + N)) :=
          (summable_nat_add_iff N).mpr hsum
        have hle2 : ∑ j ∈ Finset.range (K + 1 - N), a (N + j) * ρ (N + j) ≤
            ∑' j, a (j + N) * ρ (j + N) := by
          have hrew : (∑ j ∈ Finset.range (K + 1 - N), a (N + j) * ρ (N + j)) =
              ∑ j ∈ Finset.range (K + 1 - N), a (j + N) * ρ (j + N) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [add_comm N j]
          rw [hrew]
          exact hshift.sum_le_tsum _ fun j _ ↦
            mul_nonneg (ha_nn (j + N)) (one_div_pos.mpr (hS_pos (j + N))).le
        exact hle1.trans hle2
      linarith
  · rintro ⟨ρ, hρ_pos, hρ_zero, hnsum⟩ hsum
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hρ_zero.eventually (gt_mem_nhds one_pos))
    apply hnsum
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha_nn _) (hρ_pos _).le)
      (fun n ↦ ?_) ((summable_nat_add_iff N).mpr hsum)
    calc a (n + N) * ρ (n + N) ≤ a (n + N) * 1 :=
          mul_le_mul_of_nonneg_left (hN (n + N) (Nat.le_add_left N n)).le (ha_nn _)
      _ = a (n + N) := mul_one _

end AbelDivergence

/-! ### Abel's descending convergence criterion -/

section AbelDescending

/-- Finite summation by parts (Abel's identity) over `Finset.Ico m n`. -/
private lemma sum_Ico_mul_eq_summation_by_parts (a b : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    let B : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, b j
    ∑ k ∈ Finset.Ico m n, a k * b k =
      a n * B n - a m * B m + ∑ k ∈ Finset.Ico m n, (a k - a (k + 1)) * B (k + 1) := by
  intro B
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, Finset.sum_Ico_succ_top hmk, ih]
    have hBk : B (k + 1) = B k + b k := by
      simp only [B, Finset.sum_range_succ]
    rw [hBk]
    ring

/-- **Abel's descending convergence criterion**: if the partial sums `∑_{k < n} b_k` converge to a
finite limit and `a : ℕ → ℝ` is antitone and bounded below, then the partial sums
`∑_{k < n} a_k * b_k` converge to a finite limit. -/
theorem tendsto_sum_mul_of_antitone_bddBelow {a b : ℕ → ℝ} {L : ℝ}
    (ha_anti : Antitone a) (ha_bdd : BddBelow (Set.range a))
    (hb_conv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, b k) atTop (𝓝 L)) :
    ∃ S : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k * b k) atTop (𝓝 S) := by
  let B : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, b j
  have hB_bdd : ∃ M : ℝ, 0 < M ∧ ∀ k, |B k| ≤ M := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb_conv 1 one_pos
    let M₁ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun k ↦ |B k|)
    refine ⟨max (|L| + 1) M₁ + 1, by positivity, fun k ↦ ?_⟩
    by_cases hk : N ≤ k
    · have hdist : |B k - L| < 1 := by simpa only [Real.dist_eq] using hN k hk
      have hBk : |B k| ≤ |L| + 1 := by
        have htri : |B k| - |L| ≤ |B k - L| := abs_sub_abs_le_abs_sub (B k) L
        linarith
      exact hBk.trans (by linarith [le_max_left (|L| + 1) M₁])
    · have hkmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun j ↦ |B j|) hkmem).trans
        (by linarith [le_max_right (|L| + 1) M₁])
  obtain ⟨M, hM_pos, hBM⟩ := hB_bdd
  let l : ℝ := ⨅ n, a n
  have hl : Tendsto a atTop (𝓝 l) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hS_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k * b k) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ha_cauchy : CauchySeq a := hl.cauchySeq
    have hB_cauchy : CauchySeq B := hb_conv.cauchySeq
    have hA_bound : ∃ A : ℝ, 0 < A ∧ ∀ k, |a k| ≤ A := by
      obtain ⟨c, hc⟩ := ha_bdd
      refine ⟨max (|a 0|) (|c|) + 1, by positivity, fun k ↦ ?_⟩
      have hlo : c ≤ a k := hc ⟨k, rfl⟩
      have hhi : a k ≤ a 0 := ha_anti (Nat.zero_le k)
      have h1 : |a 0| ≤ max (|a 0|) (|c|) := le_max_left _ _
      have h2 : |c| ≤ max (|a 0|) (|c|) := le_max_right _ _
      rw [abs_le]
      constructor <;> linarith [neg_abs_le c, le_abs_self (a 0)]
    obtain ⟨A, hA_pos, hAM⟩ := hA_bound
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp ha_cauchy (ε / (4 * M)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hB_cauchy (ε / (2 * A)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [Real.dist_eq, show (∑ k ∈ Finset.range m, a k * b k) - ∑ k ∈ Finset.range n, a k * b k =
        -(∑ k ∈ Finset.Ico m n, a k * b k) by
          rw [Finset.sum_Ico_eq_sub _ hmn]; ring, abs_neg]
    rw [sum_Ico_mul_eq_summation_by_parts a b hmn]
    have hsplit : a n * B n - a m * B m = a n * (B n - B m) + (a n - a m) * B m := by ring
    rw [hsplit]
    have hterm1 : |a n * (B n - B m)| < ε / 2 := by
      rw [abs_mul]
      have hBnBm : |B n - B m| < ε / (2 * A) := by
        simpa [Real.dist_eq] using hN₂ n (le_of_max_le_right hn) m (le_of_max_le_right hm)
      calc |a n| * |B n - B m| ≤ A * |B n - B m| :=
            mul_le_mul_of_nonneg_right (hAM n) (abs_nonneg _)
        _ < A * (ε / (2 * A)) := mul_lt_mul_of_pos_left hBnBm hA_pos
        _ = ε / 2 := by field_simp
    have han_am : |a n - a m| < ε / (4 * M) := by
      simpa [Real.dist_eq] using hN₁ n (le_of_max_le_left hn) m (le_of_max_le_left hm)
    have hterm2 : |(a n - a m) * B m| < ε / 4 := by
      rw [abs_mul]
      calc |a n - a m| * |B m| ≤ |a n - a m| * M :=
            mul_le_mul_of_nonneg_left (hBM m) (abs_nonneg _)
        _ < (ε / (4 * M)) * M := mul_lt_mul_of_pos_right han_am hM_pos
        _ = ε / 4 := by field_simp
    have hterm3 : |∑ k ∈ Finset.Ico m n, (a k - a (k + 1)) * B (k + 1)| < ε / 4 := by
      have hstep : ∀ k ∈ Finset.Ico m n,
          |(a k - a (k + 1)) * B (k + 1)| ≤ (a k - a (k + 1)) * M := fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ha_anti (Nat.le_succ k)))]
        exact mul_le_mul_of_nonneg_left (hBM (k + 1)) (sub_nonneg.mpr (ha_anti (Nat.le_succ k)))
      have htel : ∑ k ∈ Finset.Ico m n, (a k - a (k + 1)) = a m - a n := by
        clear hn hsplit hterm1 han_am hterm2 hstep
        induction n, hmn using Nat.le_induction with
        | base => simp
        | succ k hmk ih => rw [Finset.sum_Ico_succ_top hmk, ih]; ring
      calc |∑ k ∈ Finset.Ico m n, (a k - a (k + 1)) * B (k + 1)|
          ≤ ∑ k ∈ Finset.Ico m n, |(a k - a (k + 1)) * B (k + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico m n, (a k - a (k + 1)) * M := Finset.sum_le_sum hstep
        _ = (∑ k ∈ Finset.Ico m n, (a k - a (k + 1))) * M := (Finset.sum_mul _ _ _).symm
        _ = (a m - a n) * M := by rw [htel]
        _ ≤ |a n - a m| * M := by
            rw [abs_sub_comm]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hM_pos.le
        _ < (ε / (4 * M)) * M := mul_lt_mul_of_pos_right han_am hM_pos
        _ = ε / 4 := by field_simp
    calc |a n * (B n - B m) + (a n - a m) * B m +
            ∑ k ∈ Finset.Ico m n, (a k - a (k + 1)) * B (k + 1)|
        ≤ |a n * (B n - B m) + (a n - a m) * B m| +
            |∑ k ∈ Finset.Ico m n, (a k - a (k + 1)) * B (k + 1)| := abs_add_le _ _
      _ ≤ |a n * (B n - B m)| + |(a n - a m) * B m| +
            |∑ k ∈ Finset.Ico m n, (a k - a (k + 1)) * B (k + 1)| := by
          gcongr; exact abs_add_le _ _
      _ < ε / 2 + ε / 4 + ε / 4 := by linarith
      _ = ε := by ring
  exact cauchySeq_tendsto_of_complete hS_cauchy

end AbelDescending

end Papers.arxiv_2202_05959
