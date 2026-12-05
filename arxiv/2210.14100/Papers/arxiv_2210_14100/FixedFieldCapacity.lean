module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14100.FixedFieldKAmmc

/-!
# Fixed-Field Capacity of the AMMC

This module formalizes the fixed-field ($\ell \to \infty$, fixed prime power $q$) asymptotic
channel capacity of the Additive-Multiplicative Matrix Channel (AMMC) from Simon R. Blackburn and
Jessica Claridge, *The Capacity of a Finite Field Matrix Channel* (`arXiv:2210.14100`):

- Asymptotic base-$q$ capacity of the AMMC as $\ell \to \infty$ with
  $n = \lfloor \nu \ell \rfloor$, $m = \lfloor \mu \ell \rfloor$, and
  $t = \lfloor \tau \ell \rfloor$: $(\mu - \nu)(\nu - \tau) \ell^2 + O(\ell \log_q \ell)$ when
  $2\nu \le \mu + \tau$, and $\frac{1}{4}(\mu - \tau)^2 \ell^2 + O(\ell \log_q \ell)$ when
  $\mu + \tau < 2\nu$, together with universal arbitrary-finite-field formulations.
- Formal disproofs of the unsquared exponent typo in the second branch across $\tau < \mu$, a
  concrete counterexample at $(q, \nu, \mu, \tau) = (2, 3/4, 1/2, 1/4)$, the exact $\tau = \mu$
  characterization of the literal unsquared formula, and joint intended-domain non-vacuity
  witnesses across both regimes.

## Main declarations

- `Papers.arxiv_2210_14100.thm_fixed_q_ammc_repaired_field`: universal arbitrary-finite-field
  asymptotic capacity of the AMMC as $\ell \to \infty$.
- `Papers.arxiv_2210_14100.thm_fixed_q_ammc_of_two_mul_le`: first branch of the fixed-field AMMC
  capacity ($2\nu \le \mu + \tau$, faithful as stated).
- `Papers.arxiv_2210_14100.thm_fixed_q_ammc_of_lt_two_mul_repaired`: repaired second branch of
  the fixed-field AMMC capacity ($\mu + \tau < 2\nu$, with $(\mu - \tau)^2$).
- `Papers.arxiv_2210_14100.thm_fixed_q_ammc_repaired`: combined two-regime repaired asymptotic
  capacity of the AMMC.
- `Papers.arxiv_2210_14100.not_thm_fixed_q_ammc_unsquared_of_lt`,
  `Papers.arxiv_2210_14100.not_thm_fixed_q_ammc_unsquared_counterexample`,
  `Papers.arxiv_2210_14100.thm_fixed_q_ammc_unsquared_iff_eq`: general disproof for $\tau < \mu$,
  concrete counterexample at $(q, \nu, \mu, \tau) = (2, 3/4, 1/2, 1/4)$, and exact $\tau = \mu$
  characterization of the literal unsquared claim.
- `Papers.arxiv_2210_14100.exists_thm_fixed_q_ammc_repaired_witnesses`: concrete intended-domain
  non-vacuity witnesses across both asymptotic regimes, including strict generality over
  Silva–Kschischang–Kötter ($\mu < 2\nu \le \mu + \tau$).

## Source correspondence

- `main.tex`:
  - , :
    `Papers.arxiv_2210_14100.thm_fixed_q_ammc_repaired_field`,
    `Papers.arxiv_2210_14100.thm_fixed_q_ammc_of_two_mul_le`,
    `Papers.arxiv_2210_14100.thm_fixed_q_ammc_of_lt_two_mul_repaired`,
    `Papers.arxiv_2210_14100.thm_fixed_q_ammc_repaired`,
    `Papers.arxiv_2210_14100.not_thm_fixed_q_ammc_unsquared_of_lt`,
    `Papers.arxiv_2210_14100.not_thm_fixed_q_ammc_unsquared_counterexample`,
    `Papers.arxiv_2210_14100.thm_fixed_q_ammc_unsquared_iff_eq`,
    `Papers.arxiv_2210_14100.exists_thm_fixed_q_ammc_repaired_witnesses`.

## Formalization Notes

- **Missing square exponent in the second branch of the fixed-field AMMC capacity theorem
  (`main.tex`, lines 825--829)**:
  The compiled statement on line 828 writes that when $\mu + \tau < 2\nu$, the capacity of the
  AMMC is $\frac{1}{4}(\mu - \tau)\ell^2 + O(\ell \log_q \ell)$, omitting the exponent $2$ on
  $(\mu - \tau)$ (whereas line 164 states $(m - t)^2 / 4$ and the proof on line 831 explicitly
  computes $\lceil (m - t)/2 \rceil \cdot \lfloor (m - t)/2 \rfloor =
  (\mu - \tau)^2 \ell^2 / 4 + O(\ell)$). Whenever $\nu, \mu, \tau \in (0, 1)$ satisfy
  $\tau \le \min\{\nu, \mu\}$, $\mu + \tau < 2\nu$, and $\tau < \mu$, we have $0 < \mu - \tau < 1$,
  so the discrepancy between $\frac{1}{4}(\mu - \tau)^2 \ell^2$ and
  $\frac{1}{4}(\mu - \tau)\ell^2$ is $\frac{1}{4}(\mu - \tau)(1 - (\mu - \tau))\ell^2 =
  \Theta(\ell^2)$, which is not $O(\ell \log_q \ell)$ since
  $(\ell \log_q \ell) / \ell^2 = (\log_q \ell) / \ell \to 0$.
  `Papers.arxiv_2210_14100.not_thm_fixed_q_ammc_unsquared_of_lt` refutes the unsquared claim
  across the entire open regime $\tau < \mu$ with $\mu + \tau < 2\nu$,
  `Papers.arxiv_2210_14100.not_thm_fixed_q_ammc_unsquared_counterexample` exhibits the concrete
  counterexample $(q, \nu, \mu, \tau) = (2, 3/4, 1/2, 1/4)$,
  `Papers.arxiv_2210_14100.thm_fixed_q_ammc_of_lt_two_mul_repaired` and
  `Papers.arxiv_2210_14100.thm_fixed_q_ammc_repaired` prove the sharp repair replacing
  $(\mu - \tau)$ by $(\mu - \tau)^2$, and
  `Papers.arxiv_2210_14100.thm_fixed_q_ammc_unsquared_iff_eq` proves that under
  $\mu + \tau < 2\nu$ the unsquared formula holds if and only if $\tau = \mu$.
-/

public section

namespace Papers.arxiv_2210_14100

open InformationTheory Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Fixed-Field Asymptotic Capacity of the AMMC and Errata -/

section FixedQAMMC

private lemma natFloor_tau_le_min {ν μ τ : ℝ} (hτ_le : τ ≤ min ν μ) (l : ℕ) :
    ⌊τ * (l : ℝ)⌋₊ ≤ min ⌊ν * (l : ℝ)⌋₊ ⌊μ * (l : ℝ)⌋₊ :=
  le_min
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
      (Nat.cast_nonneg l)))
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
      (Nat.cast_nonneg l)))

private lemma logb_bounds_of_threshold {q : ℕ} (hq2 : 2 ≤ q) {ν μ τ : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) {ℓ : ℕ}
    (hℓ : 16 + Real.sqrt (1 + (⌊τ * (ℓ : ℝ)⌋₊ : ℝ) + (⌊ν * (ℓ : ℝ)⌋₊ : ℝ)) +
      (q : ℝ) ^ 9 + (14 : ℝ) ^ 2 / (ν + μ) ^ 2 ≤ (ℓ : ℝ)) :
    9 < Real.logb q ℓ ∧ Real.logb q 4 ≤ 2 := by
  have hq2_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq1_r : (1 : ℝ) < (q : ℝ) := by linarith
  have hνμ_pos : 0 < ν + μ := by linarith [hν.1, hμ.1]
  have hfrac_pos : 0 < (14 : ℝ) ^ 2 / (ν + μ) ^ 2 := by positivity
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + (⌊τ * (ℓ : ℝ)⌋₊ : ℝ) + (⌊ν * (ℓ : ℝ)⌋₊ : ℝ)) :=
    Real.sqrt_nonneg _
  have hq9_pos : (0 : ℝ) < (q : ℝ) ^ 9 := by positivity
  have hq9_lt : (q : ℝ) ^ 9 < (ℓ : ℝ) := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have h9_lt : 9 < Real.logb q ℓ := by
    have hlog := (Real.strictMonoOn_logb hq1_r) hq9_pos hℓ_pos hq9_lt
    rwa [Real.logb_pow, Real.logb_self_eq_one hq1_r, mul_one, Nat.cast_ofNat] at hlog
  have hlog4 : Real.logb q 4 ≤ 2 := by
    rw [Real.logb_le_iff_le_rpow hq1_r (by norm_num),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  exact ⟨h9_lt, hlog4⟩

private lemma eventually_qfixed_threshold (q : ℕ) {ν μ τ : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1) :
    ∀ᶠ l : {l : ℕ // 0 < l} in Filter.atTop,
      16 + Real.sqrt (1 + (⌊τ * (l.1 : ℝ)⌋₊ : ℝ) + (⌊ν * (l.1 : ℝ)⌋₊ : ℝ)) +
        (q : ℝ) ^ 9 + (14 : ℝ) ^ 2 / (ν + μ) ^ 2 ≤ (l.1 : ℝ) := by
  set C : ℝ := 16 + (q : ℝ) ^ 9 + (14 : ℝ) ^ 2 / (ν + μ) ^ 2
  have h2C_pos : 0 < 2 * C := by
    have : 0 < ν + μ := by linarith [hν.1, hμ.1]
    dsimp only [C]
    positivity
  set N : ℕ := ⌈max (2 * C) 36⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  refine Filter.eventually_atTop.mpr ⟨⟨N, hN_pos⟩, fun l hl ↦ ?_⟩
  have hl_ge : (N : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast (show N ≤ l.1 from hl)
  have hceil_lt : (⌈max (2 * C) 36⌉₊ : ℝ) < (N : ℝ) := by
    dsimp only [N]; push_cast; linarith
  have hmax_le : max (2 * C) 36 ≤ (l.1 : ℝ) :=
    (Nat.le_ceil _).trans (hceil_lt.le.trans hl_ge)
  have h2C : 2 * C ≤ (l.1 : ℝ) := (le_max_left _ _).trans hmax_le
  have h36 : (36 : ℝ) ≤ (l.1 : ℝ) := (le_max_right _ _).trans hmax_le
  have ht_le : (⌊τ * (l.1 : ℝ)⌋₊ : ℝ) ≤ (l.1 : ℝ) := by
    exact_mod_cast Nat.floor_le_of_le (by nlinarith [hτ.2])
  have hn_le : (⌊ν * (l.1 : ℝ)⌋₊ : ℝ) ≤ (l.1 : ℝ) := by
    exact_mod_cast Nat.floor_le_of_le (by nlinarith [hν.2])
  have hsqrt_le : Real.sqrt (1 + (⌊τ * (l.1 : ℝ)⌋₊ : ℝ) + (⌊ν * (l.1 : ℝ)⌋₊ : ℝ)) ≤
      (l.1 : ℝ) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  dsimp only [C] at h2C
  linarith

private lemma ammcAsymptoticFormula_dist_target_le {ν μ τ : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) {l : ℕ}
    (hsep : ¬ (2 * ν ≤ μ + τ) → (2 / (2 * ν - (μ + τ)) : ℝ) < (l : ℝ)) :
    let n : ℕ := ⌊ν * (l : ℝ)⌋₊
    let m : ℕ := ⌊μ * (l : ℝ)⌋₊
    let t : ℕ := ⌊τ * (l : ℝ)⌋₊
    |ammcAsymptoticFormula n m t -
        (if 2 * ν ≤ μ + τ then (μ - ν) * (ν - τ) * (l : ℝ) ^ 2
          else (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l : ℝ) ^ 2)| ≤ 4 * (l : ℝ) + 3 := by
  intro n m t
  have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hn_le : (n : ℝ) ≤ ν * (l : ℝ) := Nat.floor_le (mul_nonneg hν.1.le hl_nn)
  have hn_gt : ν * (l : ℝ) - 1 < (n : ℝ) := Nat.sub_one_lt_floor _
  have hm_le : (m : ℝ) ≤ μ * (l : ℝ) := Nat.floor_le (mul_nonneg hμ.1.le hl_nn)
  have hm_gt : μ * (l : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  have ht_le : (t : ℝ) ≤ τ * (l : ℝ) := Nat.floor_le (mul_nonneg hτ.1.le hl_nn)
  have ht_gt : τ * (l : ℝ) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  have htm : t ≤ m :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _)) hl_nn)
  have hcf_dist :
      |(⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ) -
          (1 / 4 : ℝ) * ((m : ℝ) - t) ^ 2| ≤ 1 / 4 := by
    have hmt_sub : (m : ℝ) - t = ((m - t : ℕ) : ℝ) := (Nat.cast_sub htm).symm
    rw [hmt_sub]
    rcases Nat.even_or_odd' (m - t) with ⟨a, ha | ha⟩
    · rw [ha]
      have hhalf : ((2 * a : ℕ) : ℝ) / 2 = (a : ℝ) := by push_cast; ring
      rw [hhalf, Int.ceil_natCast, Int.floor_natCast]
      have heq : ((a : ℤ) : ℝ) * ((a : ℤ) : ℝ) - (1 / 4 : ℝ) * ((2 * a : ℕ) : ℝ) ^ 2 = 0 := by
        push_cast; ring
      rw [heq, abs_zero]
      norm_num
    · rw [ha]
      have hceil : ⌈((2 * a + 1 : ℕ) : ℝ) / 2⌉ = ((a + 1 : ℕ) : ℤ) := by
        rw [Int.ceil_eq_iff]; constructor <;> push_cast <;> linarith
      have hfloor : ⌊((2 * a + 1 : ℕ) : ℝ) / 2⌋ = (a : ℤ) := by
        rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
      rw [hceil, hfloor]
      have heq : (((a + 1 : ℕ) : ℤ) : ℝ) * ((a : ℤ) : ℝ) -
          (1 / 4 : ℝ) * ((2 * a + 1 : ℕ) : ℝ) ^ 2 = -(1 / 4 : ℝ) := by
        push_cast; ring
      rw [heq, abs_neg, abs_of_pos (by norm_num)]
  have hceil_floor_approx :
      |(⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ) -
          (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l : ℝ) ^ 2| ≤ (l : ℝ) + 1 := by
    have hmt_diff : |((m : ℝ) - t) - (μ - τ) * (l : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hmt_sum : |((m : ℝ) - t) + (μ - τ) * (l : ℝ)| ≤ 2 * (l : ℝ) := by
      have h1 : 0 ≤ (m : ℝ) - t := sub_nonneg.mpr (by exact_mod_cast htm)
      have h2 : (m : ℝ) - t ≤ (l : ℝ) := by nlinarith [hμ.2, Nat.cast_nonneg (α := ℝ) t]
      have h3 : 0 ≤ (μ - τ) * (l : ℝ) :=
        mul_nonneg (sub_nonneg.mpr (hτ_le.trans (min_le_right _ _))) hl_nn
      have h4 : (μ - τ) * (l : ℝ) ≤ (l : ℝ) := by nlinarith [hμ.2, hτ.1]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hsq_dist :
        |(1 / 4 : ℝ) * ((m : ℝ) - t) ^ 2 - (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l : ℝ) ^ 2| ≤
          (1 / 2 : ℝ) * (l : ℝ) := by
      have hfac : (1 / 4 : ℝ) * ((m : ℝ) - t) ^ 2 - (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l : ℝ) ^ 2 =
          (1 / 4 : ℝ) * (((m : ℝ) - t) - (μ - τ) * (l : ℝ)) *
            (((m : ℝ) - t) + (μ - τ) * (l : ℝ)) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      calc (1 / 4 : ℝ) * |((m : ℝ) - t) - (μ - τ) * (l : ℝ)| *
              |((m : ℝ) - t) + (μ - τ) * (l : ℝ)|
          ≤ (1 / 4 : ℝ) * 1 * (2 * (l : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * (l : ℝ) := by ring
    have htri := abs_sub_le
      ((⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ))
      ((1 / 4 : ℝ) * ((m : ℝ) - t) ^ 2)
      ((1 / 4 : ℝ) * (μ - τ) ^ 2 * (l : ℝ) ^ 2)
    linarith
  have hprod_approx :
      |(((m : ℤ) - n) * ((n : ℤ) - t) : ℝ) - (μ - ν) * (ν - τ) * (l : ℝ) ^ 2| ≤
        2 * (l : ℝ) + 1 := by
    have hcast : (((m : ℤ) - n) * ((n : ℤ) - t) : ℝ) = ((m : ℝ) - n) * ((n : ℝ) - t) := by
      push_cast; rfl
    rw [hcast]
    have hd1 : |((m : ℝ) - n) - (μ - ν) * (l : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hd2 : |((n : ℝ) - t) - (ν - τ) * (l : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hb1 : |(m : ℝ) - n| ≤ (l : ℝ) := by
      rw [abs_le]; constructor <;> nlinarith [hν.2, hμ.2, Nat.cast_nonneg (α := ℝ) m,
        Nat.cast_nonneg (α := ℝ) n]
    have hb2 : |(ν - τ) * (l : ℝ)| ≤ (l : ℝ) := by
      rw [abs_mul, abs_of_nonneg hl_nn]
      have hντ : |ν - τ| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hν.1, hν.2, hτ.1, hτ.2]
      nlinarith
    have hdecomp : ((m : ℝ) - n) * ((n : ℝ) - t) - (μ - ν) * (ν - τ) * (l : ℝ) ^ 2 =
        ((m : ℝ) - n) * (((n : ℝ) - t) - (ν - τ) * (l : ℝ)) +
          (((m : ℝ) - n) - (μ - ν) * (l : ℝ)) * ((ν - τ) * (l : ℝ)) := by ring
    rw [hdecomp]
    calc |((m : ℝ) - n) * (((n : ℝ) - t) - (ν - τ) * (l : ℝ)) +
            (((m : ℝ) - n) - (μ - ν) * (l : ℝ)) * ((ν - τ) * (l : ℝ))|
        ≤ |(m : ℝ) - n| * |((n : ℝ) - t) - (ν - τ) * (l : ℝ)| +
            |((m : ℝ) - n) - (μ - ν) * (l : ℝ)| * |(ν - τ) * (l : ℝ)| := by
          simpa only [abs_mul] using abs_add_le
            (((m : ℝ) - n) * (((n : ℝ) - t) - (ν - τ) * (l : ℝ)))
            ((((m : ℝ) - n) - (μ - ν) * (l : ℝ)) * ((ν - τ) * (l : ℝ)))
      _ ≤ (l : ℝ) * 1 + 1 * (l : ℝ) := by gcongr
      _ ≤ 2 * (l : ℝ) + 1 := by linarith
  rw [ammcAsymptoticFormula_def]
  by_cases h2ν : 2 * ν ≤ μ + τ
  · simp only [h2ν, ↓reduceIte]
    split_ifs with h2n
    · exact hprod_approx.trans (by linarith)
    · push Not at h2n
      have hgap : (2 * (n : ℝ) - ((m : ℝ) + t)) ≤ 2 := by nlinarith
      have hgap_nn : 0 ≤ 2 * (n : ℝ) - ((m : ℝ) + t) := by
        exact_mod_cast (show (0 : ℤ) ≤ 2 * (n : ℤ) - ((m : ℤ) + t) by omega)
      have hsq_gap : (1 / 4 : ℝ) * ((m : ℝ) - t) ^ 2 - ((m : ℝ) - n) * ((n : ℝ) - t) =
          (1 / 4 : ℝ) * (2 * (n : ℝ) - ((m : ℝ) + t)) ^ 2 := by ring
      have hbridge_disc :
          |(⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ) -
              (((m : ℤ) - n) * ((n : ℤ) - t) : ℝ)| ≤ 2 := by
        have hcast : (((m : ℤ) - n) * ((n : ℤ) - t) : ℝ) = ((m : ℝ) - n) * ((n : ℝ) - t) := by
          push_cast; rfl
        rw [hcast]
        have hgap_sq_le : |(1 / 4 : ℝ) * ((m : ℝ) - t) ^ 2 - ((m : ℝ) - n) * ((n : ℝ) - t)| ≤
            1 := by
          rw [hsq_gap, abs_of_nonneg (by positivity)]
          nlinarith
        have htri := abs_sub_le
          ((⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ))
          ((1 / 4 : ℝ) * ((m : ℝ) - t) ^ 2)
          (((m : ℝ) - n) * ((n : ℝ) - t))
        linarith
      have htri := abs_sub_le
        ((⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ))
        ((((m : ℤ) - n) * ((n : ℤ) - t) : ℝ))
        ((μ - ν) * (ν - τ) * (l : ℝ) ^ 2)
      linarith [hprod_approx, hbridge_disc]
  · simp only [h2ν, ↓reduceIte]
    have hlt_real : μ + τ < 2 * ν := lt_of_not_ge h2ν
    have hl_sep := hsep h2ν
    have h2n_gt : m + t < 2 * n := by
      have hpos : 0 < 2 * ν - (μ + τ) := sub_pos.mpr hlt_real
      have hmul : 2 < (l : ℝ) * (2 * ν - (μ + τ)) := (div_lt_iff₀ hpos).mp hl_sep
      have hr : (m : ℝ) + t < 2 * (n : ℝ) := by nlinarith
      exact_mod_cast hr
    simp only [not_le.mpr h2n_gt, ↓reduceIte]
    exact hceil_floor_approx.trans (by linarith)

/-- Universal arbitrary-finite-field asymptotic capacity of the AMMC: for any finite field $F$ and
fixed $\nu, \mu, \tau \in (0, 1)$ with $\tau \le \min\{\nu, \mu\}$, as $\ell \to \infty$ over
positive integers, the base-$|F|$ capacity of the AMMC over $F$ with
$n = \lfloor \nu \ell \rfloor$, $m = \lfloor \mu \ell \rfloor$, and $t = \lfloor \tau \ell \rfloor$
deviates from $(\mu - \nu)(\nu - \tau)\ell^2$ (if $2\nu \le \mu + \tau$) or
$\frac{1}{4}(\mu - \tau)^2 \ell^2$ (if $\mu + \tau < 2\nu$) by $O(\ell \log_{|F|} \ell)$. -/
theorem thm_fixed_q_ammc_repaired_field (F : Type*) [Field F] [Fintype F]
    {ν μ τ : ℝ} (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) :
    (fun l : {l : ℕ // 0 < l} ↦
      infoCapacityBase (Fintype.card F)
        (ammcChannel F ⌊ν * (l.1 : ℝ)⌋₊ ⌊μ * (l.1 : ℝ)⌋₊ ⌊τ * (l.1 : ℝ)⌋₊
          (le_min
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
              (Nat.cast_nonneg l.1)))
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
              (Nat.cast_nonneg l.1))))) -
        (if 2 * ν ≤ μ + τ then (μ - ν) * (ν - τ) * (l.1 : ℝ) ^ 2
          else (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l.1 : ℝ) ^ 2))
      =O[Filter.atTop]
      (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb (Fintype.card F) l.1) := by
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hev_thresh := eventually_qfixed_threshold q hν hμ hτ
  have hev_sep : ∀ᶠ l : {l : ℕ // 0 < l} in Filter.atTop,
      ¬ (2 * ν ≤ μ + τ) → (2 / (2 * ν - (μ + τ)) : ℝ) < (l.1 : ℝ) := by
    by_cases h2ν : 2 * ν ≤ μ + τ
    · exact Filter.Eventually.of_forall fun _ hnot ↦ False.elim (hnot h2ν)
    · set N : ℕ := ⌈max (0 : ℝ) (2 / (2 * ν - (μ + τ)))⌉₊ + 1
      refine Filter.eventually_atTop.mpr ⟨⟨N, Nat.succ_pos _⟩, fun l hl _ ↦ ?_⟩
      have hl_ge : (N : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast (show N ≤ l.1 from hl)
      have hceil : (2 / (2 * ν - (μ + τ)) : ℝ) ≤ ⌈max (0 : ℝ) (2 / (2 * ν - (μ + τ)))⌉₊ :=
        (le_max_right _ _).trans (Nat.le_ceil _)
      have hlt : (⌈max (0 : ℝ) (2 / (2 * ν - (μ + τ)))⌉₊ : ℝ) < (N : ℝ) := by
        dsimp only [N]; push_cast; linarith
      linarith
  refine Asymptotics.IsBigO.of_bound 60 ?_
  filter_upwards [hev_thresh, hev_sep] with l hl_thresh hl_sep
  set n : ℕ := ⌊ν * (l.1 : ℝ)⌋₊
  set m : ℕ := ⌊μ * (l.1 : ℝ)⌋₊
  set t : ℕ := ⌊τ * (l.1 : ℝ)⌋₊
  set ht : t ≤ min n m := natFloor_tau_le_min hτ_le l.1
  obtain ⟨h9_lt, hlog4_le⟩ := logb_bounds_of_threshold hq2 hν hμ hl_thresh
  set L : ℝ := Real.logb q l.1
  set f : ℝ := 13 * L
  have hl_pos : (0 : ℝ) < (l.1 : ℝ) := Nat.cast_pos.mpr l.2
  have hl_ge1 : (1 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast l.2
  have hn_le_l : n ≤ l.1 := Nat.floor_le_of_le (by nlinarith [hν.2])
  have hm_le_l : m ≤ l.1 := Nat.floor_le_of_le (by nlinarith [hμ.2])
  have hmn_le : ((m + n : ℕ) : ℝ) ≤ 2 * (l.1 : ℝ) := by
    rw [Nat.cast_add]
    have h1 : (m : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast hm_le_l
    have h2 : (n : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast hn_le_l
    linarith
  set S := (Finset.range (min n m + 1)).attach
  have hS : S.Nonempty := by simp [S]
  set supCap : ℝ := S.sup' hS fun ⟨k, hk⟩ ↦
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
      nonempty_matrix_rank_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    infoCapacityBase (q : ℝ) (kAmmcChannel F n m k t ht)
  have hcap_ge_sup : supCap ≤ infoCapacityBase (q : ℝ) (ammcChannel F n m t ht) := by
    rw [Finset.sup'_le_iff]
    intro ⟨k, hk⟩ _
    exact channelCapacityBase_kAmmcChannel_le_ammcChannel F
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht
  have hcap_le_sup : infoCapacityBase (q : ℝ) (ammcChannel F n m t ht) ≤
      supCap + Real.logb q (min n m + 1) :=
    channelCapacityBase_ammcChannel_le_sup_add_logb F ht
  set errLow : ℝ := 2 * ((m + n : ℕ) : ℝ) * f + ((m + n : ℕ) : ℝ) ^ 2 / (l.1 : ℝ) ^ 3 +
    Real.logb q 4
  set errUp : ℝ := ((m + n : ℕ) : ℝ) * f + Real.logb q 4 +
    4 * ((m + n : ℕ) : ℝ) ^ 2 / (l.1 : ℝ) ^ 3
  have hsup_ge : ammcAsymptoticFormula n m t - errLow ≤ supCap := by
    obtain ⟨k₀, hk₀_le, hk₀_eq⟩ := exists_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula ht
    have hmem : (⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le)⟩ :
        {x // x ∈ Finset.range (min n m + 1)}) ∈ S := Finset.mem_attach _ _
    have hk₀_bd := (thm_qfixed_k_ammc_capacity_field F hν hμ hτ hτ_le l.2 hk₀_le hl_thresh).1
    have hle_sup := Finset.le_sup'
      (f := fun x : {x // x ∈ Finset.range (min n m + 1)} ↦
        let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = x.1} :=
          nonempty_matrix_rank_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2))
        infoCapacityBase (q : ℝ) (kAmmcChannel F n m x.1 t ht)) hmem
    dsimp only at hk₀_bd hle_sup
    rw [← kAmmcAsymptoticFormula_def, hk₀_eq] at hk₀_bd
    exact hk₀_bd.trans hle_sup
  have hsup_le : supCap ≤ ammcAsymptoticFormula n m t + errUp := by
    rw [Finset.sup'_le_iff]
    intro ⟨k, hk⟩ _
    have hk_le : k ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_bd := (thm_qfixed_k_ammc_capacity_field F hν hμ hτ hτ_le l.2 hk_le hl_thresh).2
    dsimp only at hk_bd ⊢
    rw [← kAmmcAsymptoticFormula_def] at hk_bd
    linarith [kAmmcAsymptoticFormula_le_ammcAsymptoticFormula hk_le ht]
  have hlog_min_le : Real.logb q (min n m + 1 : ℝ) ≤ L := by
    have hm_lt : m < l.1 := by
      have h1 : (m : ℝ) ≤ μ * (l.1 : ℝ) := Nat.floor_le (mul_nonneg hμ.1.le hl_pos.le)
      have h2 : μ * (l.1 : ℝ) < (l.1 : ℝ) := by nlinarith [hμ.2]
      exact_mod_cast h1.trans_lt h2
    have hmin_le : min n m + 1 ≤ l.1 := by
      have := Nat.min_le_right n m
      omega
    have hc_le : ((min n m : ℕ) : ℝ) + 1 ≤ (l.1 : ℝ) := by
      have h1 : (((min n m + 1 : ℕ) : ℝ)) ≤ (l.1 : ℝ) := Nat.cast_le.mpr hmin_le
      rwa [Nat.cast_add, Nat.cast_one] at h1
    exact Real.logb_le_logb_of_le hq1 (by positivity) hc_le
  have hsq_div_le : ((m + n : ℕ) : ℝ) ^ 2 / (l.1 : ℝ) ^ 3 ≤ 4 := by
    have hnum : ((m + n : ℕ) : ℝ) ^ 2 ≤ 4 * (l.1 : ℝ) ^ 2 := by nlinarith [hmn_le]
    have hden : 4 * (l.1 : ℝ) ^ 2 ≤ 4 * (l.1 : ℝ) ^ 3 := by
      nlinarith [hl_ge1, sq_nonneg (l.1 : ℝ)]
    rw [div_le_iff₀ (pow_pos hl_pos 3)]
    linarith
  have herrLow_le : errLow ≤ 52 * ((l.1 : ℝ) * L) + 6 := by
    dsimp only [errLow, f]
    nlinarith [hmn_le, hsq_div_le, hlog4_le, h9_lt]
  have herrUp_le : errUp + Real.logb q (min n m + 1 : ℝ) ≤ 27 * ((l.1 : ℝ) * L) + 18 := by
    have hdiv4 : 4 * ((m + n : ℕ) : ℝ) ^ 2 / (l.1 : ℝ) ^ 3 ≤ 16 := by
      calc 4 * ((m + n : ℕ) : ℝ) ^ 2 / (l.1 : ℝ) ^ 3
          = 4 * (((m + n : ℕ) : ℝ) ^ 2 / (l.1 : ℝ) ^ 3) := by ring
        _ ≤ 4 * 4 := by linarith [hsq_div_le]
        _ = 16 := by norm_num
    dsimp only [errUp, f]
    nlinarith [hmn_le, hdiv4, hlog4_le, hlog_min_le, hl_ge1, h9_lt]
  have hcap_dist_disc :
      |infoCapacityBase (q : ℝ) (ammcChannel F n m t ht) - ammcAsymptoticFormula n m t| ≤
        52 * ((l.1 : ℝ) * L) + 18 := by
    have hlL_nn : 0 ≤ (l.1 : ℝ) * L := mul_nonneg hl_pos.le (by linarith [h9_lt])
    rw [abs_le]
    constructor <;> linarith [hcap_ge_sup, hcap_le_sup, hsup_ge, hsup_le, herrLow_le, herrUp_le,
      hlL_nn]
  have hdisc_dist_tgt :
      |ammcAsymptoticFormula n m t -
          (if 2 * ν ≤ μ + τ then (μ - ν) * (ν - τ) * (l.1 : ℝ) ^ 2
            else (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l.1 : ℝ) ^ 2)| ≤ 4 * (l.1 : ℝ) + 3 :=
    ammcAsymptoticFormula_dist_target_le hν hμ hτ hτ_le hl_sep
  have htot :
      |infoCapacityBase (q : ℝ) (ammcChannel F n m t ht) -
          (if 2 * ν ≤ μ + τ then (μ - ν) * (ν - τ) * (l.1 : ℝ) ^ 2
            else (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l.1 : ℝ) ^ 2)| ≤
        60 * ((l.1 : ℝ) * L) := by
    have htri := abs_sub_le
      (infoCapacityBase (q : ℝ) (ammcChannel F n m t ht))
      (ammcAsymptoticFormula n m t)
      (if 2 * ν ≤ μ + τ then (μ - ν) * (ν - τ) * (l.1 : ℝ) ^ 2
        else (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l.1 : ℝ) ^ 2)
    nlinarith [hcap_dist_disc, hdisc_dist_tgt, h9_lt, hl_ge1]
  have hrhs_nn : 0 ≤ (l.1 : ℝ) * L := mul_nonneg hl_pos.le (by linarith [h9_lt])
  simpa only [Real.norm_eq_abs, abs_of_nonneg hrhs_nn] using htot

/-- First branch of the fixed-field AMMC capacity ($2\nu \le \mu + \tau$): for a fixed prime power
$q$ and $\nu, \mu, \tau \in (0, 1)$ satisfying $\tau \le \min\{\nu, \mu\}$ and
$2\nu \le \mu + \tau$, the base-$q$ capacity of the AMMC over $\mathbb{F}_q$ with
$n = \lfloor \nu \ell \rfloor$, $m = \lfloor \mu \ell \rfloor$, and $t = \lfloor \tau \ell \rfloor$
is $(\mu - \nu)(\nu - \tau)\ell^2 + O(\ell \log_q \ell)$ as $\ell \to \infty$. -/
theorem thm_fixed_q_ammc_of_two_mul_le (q : {q : ℕ // IsPrimePow q})
    {ν μ τ : ℝ} (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) (h2ν : 2 * ν ≤ μ + τ) :
    (fun l : {l : ℕ // 0 < l} ↦
      infoCapacityBase (q.1 : ℝ)
        (ammcChannel (PrimePowField q) ⌊ν * (l.1 : ℝ)⌋₊ ⌊μ * (l.1 : ℝ)⌋₊ ⌊τ * (l.1 : ℝ)⌋₊
          (le_min
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
              (Nat.cast_nonneg l.1)))
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
              (Nat.cast_nonneg l.1))))) -
        (μ - ν) * (ν - τ) * (l.1 : ℝ) ^ 2)
      =O[Filter.atTop]
      (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1) := by
  have h := thm_fixed_q_ammc_repaired_field (PrimePowField q) hν hμ hτ hτ_le
  simpa only [card_primePowField, h2ν, ↓reduceIte] using h

/-- Repaired second branch of the fixed-field AMMC capacity ($\mu + \tau < 2\nu$): for a fixed
prime power $q$ and $\nu, \mu, \tau \in (0, 1)$ satisfying $\tau \le \min\{\nu, \mu\}$ and
$\mu + \tau < 2\nu$, the base-$q$ capacity of the AMMC over $\mathbb{F}_q$ with
$n = \lfloor \nu \ell \rfloor$, $m = \lfloor \mu \ell \rfloor$, and $t = \lfloor \tau \ell \rfloor$
is $\frac{1}{4}(\mu - \tau)^2 \ell^2 + O(\ell \log_q \ell)$ as $\ell \to \infty$. -/
theorem thm_fixed_q_ammc_of_lt_two_mul_repaired (q : {q : ℕ // IsPrimePow q})
    {ν μ τ : ℝ} (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) (hlt : μ + τ < 2 * ν) :
    (fun l : {l : ℕ // 0 < l} ↦
      infoCapacityBase (q.1 : ℝ)
        (ammcChannel (PrimePowField q) ⌊ν * (l.1 : ℝ)⌋₊ ⌊μ * (l.1 : ℝ)⌋₊ ⌊τ * (l.1 : ℝ)⌋₊
          (le_min
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
              (Nat.cast_nonneg l.1)))
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
              (Nat.cast_nonneg l.1))))) -
        (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l.1 : ℝ) ^ 2)
      =O[Filter.atTop]
      (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1) := by
  have h := thm_fixed_q_ammc_repaired_field (PrimePowField q) hν hμ hτ hτ_le
  simpa only [card_primePowField, not_le.mpr hlt, ↓reduceIte] using h

/-- Combined repaired fixed-field AMMC capacity: for a fixed prime power $q$ and
$\nu, \mu, \tau \in (0, 1)$ satisfying $\tau \le \min\{\nu, \mu\}$, as $\ell \to \infty$ over
positive integers with $n = \lfloor \nu \ell \rfloor$, $m = \lfloor \mu \ell \rfloor$, and
$t = \lfloor \tau \ell \rfloor$, the base-$q$ capacity of the AMMC over $\mathbb{F}_q$ is
$(\mu - \nu)(\nu - \tau)\ell^2 + O(\ell \log_q \ell)$ when $2\nu \le \mu + \tau$, and
$\frac{1}{4}(\mu - \tau)^2 \ell^2 + O(\ell \log_q \ell)$ otherwise. -/
theorem thm_fixed_q_ammc_repaired (q : {q : ℕ // IsPrimePow q})
    {ν μ τ : ℝ} (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) :
    (fun l : {l : ℕ // 0 < l} ↦
      infoCapacityBase (q.1 : ℝ)
        (ammcChannel (PrimePowField q) ⌊ν * (l.1 : ℝ)⌋₊ ⌊μ * (l.1 : ℝ)⌋₊ ⌊τ * (l.1 : ℝ)⌋₊
          (le_min
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
              (Nat.cast_nonneg l.1)))
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
              (Nat.cast_nonneg l.1))))) -
        (if 2 * ν ≤ μ + τ then (μ - ν) * (ν - τ) * (l.1 : ℝ) ^ 2
          else (1 / 4 : ℝ) * (μ - τ) ^ 2 * (l.1 : ℝ) ^ 2))
      =O[Filter.atTop]
      (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1) := by
  have h := thm_fixed_q_ammc_repaired_field (PrimePowField q) hν hμ hτ hτ_le
  simpa only [card_primePowField] using h

private lemma not_const_mul_sq_isBigO_mul_logb (q : {q : ℕ // IsPrimePow q})
    {a : ℝ} (ha : a ≠ 0) :
    ¬ ((fun l : {l : ℕ // 0 < l} ↦ a * (l.1 : ℝ) ^ 2) =O[Filter.atTop]
        (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1)) := by
  intro hO
  obtain ⟨c, hc_pos, hc⟩ := Asymptotics.isBigO_iff'.mp hO
  have hq1 : (1 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2.one_lt
  have hlog_pos : 0 < Real.log (q.1 : ℝ) := Real.log_pos hq1
  have hlo : Real.log =o[Filter.atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_atTop zero_lt_one
  have htend_real : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    have h := hlo.tendsto_div_nhds_zero
    simpa only [Real.rpow_one] using h
  have htend_sub : Filter.Tendsto (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    set N : ℕ := ⌈max 0 b⌉₊ + 1
    refine ⟨⟨N, Nat.succ_pos _⟩, fun l hl ↦ ?_⟩
    have hl_ge : (N : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast (show N ≤ l.1 from hl)
    have hceil : b ≤ ⌈max 0 b⌉₊ := (le_max_right _ _).trans (Nat.le_ceil _)
    have hlt : (⌈max 0 b⌉₊ : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    linarith
  have htend_logb_div : Filter.Tendsto
      (fun l : {l : ℕ // 0 < l} ↦ c * (Real.logb q.1 l.1 / (l.1 : ℝ)))
      Filter.atTop (nhds 0) := by
    have hcomp := htend_real.comp htend_sub
    have hmul := hcomp.const_mul (c / Real.log (q.1 : ℝ))
    rw [mul_zero] at hmul
    refine hmul.congr fun l ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.logb]
    ring
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hev_lt : ∀ᶠ l : {l : ℕ // 0 < l} in Filter.atTop,
      c * (Real.logb q.1 l.1 / (l.1 : ℝ)) < |a| :=
    (tendsto_order.mp htend_logb_div).2 |a| ha_pos
  have hev_ge1 : ∀ᶠ l : {l : ℕ // 0 < l} in Filter.atTop, 1 ≤ l.1 :=
    Filter.Eventually.of_forall fun l ↦ l.2
  obtain ⟨l, hl_bd, hl_lt, hl_1⟩ := (hc.and (hev_lt.and hev_ge1)).exists
  have hl_pos : (0 : ℝ) < (l.1 : ℝ) := Nat.cast_pos.mpr l.2
  have hlogb_nn : 0 ≤ Real.logb q.1 l.1 :=
    Real.logb_nonneg hq1 (by exact_mod_cast hl_1)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hl_pos, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hl_pos.le hlogb_nn)] at hl_bd
  have hdiv : |a| ≤ c * (Real.logb q.1 l.1 / (l.1 : ℝ)) := by
    have hsq : |a| * ((l.1 : ℝ) * (l.1 : ℝ)) ≤ c * ((l.1 : ℝ) * Real.logb q.1 l.1) := by
      simpa only [sq] using hl_bd
    have hlin : |a| * (l.1 : ℝ) ≤ c * Real.logb q.1 l.1 :=
      le_of_mul_le_mul_left (by linarith) hl_pos
    rw [mul_div_assoc', le_div_iff₀ hl_pos]
    linarith
  linarith

/-- Disproof of the literal unsquared second branch across the open regime $\tau < \mu$: for every
prime power $q$ and every $\nu, \mu, \tau \in (0, 1)$ satisfying $\tau \le \min\{\nu, \mu\}$,
$\mu + \tau < 2\nu$, and $\tau < \mu$, the unsquared formula
$\frac{1}{4}(\mu - \tau)\ell^2 + O(\ell \log_q \ell)$ is false. -/
theorem not_thm_fixed_q_ammc_unsquared_of_lt (q : {q : ℕ // IsPrimePow q})
    {ν μ τ : ℝ} (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) (hlt : μ + τ < 2 * ν) (hτμ : τ < μ) :
    ¬ ((fun l : {l : ℕ // 0 < l} ↦
      infoCapacityBase (q.1 : ℝ)
        (ammcChannel (PrimePowField q) ⌊ν * (l.1 : ℝ)⌋₊ ⌊μ * (l.1 : ℝ)⌋₊ ⌊τ * (l.1 : ℝ)⌋₊
          (le_min
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
              (Nat.cast_nonneg l.1)))
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
              (Nat.cast_nonneg l.1))))) -
        (1 / 4 : ℝ) * (μ - τ) * (l.1 : ℝ) ^ 2)
      =O[Filter.atTop]
      (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1)) := by
  intro hunsquared
  have hrep := thm_fixed_q_ammc_of_lt_two_mul_repaired q hν hμ hτ hτ_le hlt
  have hdiff := hrep.sub hunsquared
  have hcongr :
      (fun l : {l : ℕ // 0 < l} ↦
        (1 / 4 : ℝ) * (μ - τ) * (1 - (μ - τ)) * (l.1 : ℝ) ^ 2) =O[Filter.atTop]
      (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1) := by
    refine hdiff.congr' (Filter.Eventually.of_forall fun l ↦ ?_) Filter.EventuallyEq.rfl
    ring
  have ha_ne : (1 / 4 : ℝ) * (μ - τ) * (1 - (μ - τ)) ≠ 0 := by
    have h1 : 0 < μ - τ := sub_pos.mpr hτμ
    have h2 : 0 < 1 - (μ - τ) := by linarith [hμ.2, hτ.1]
    positivity
  exact not_const_mul_sq_isBigO_mul_logb q ha_ne hcongr

/-- Concrete counterexample to the unsquared second branch of the fixed-field AMMC capacity:
at $q = 2$, $\nu = 3/4$, $\mu = 1/2$, and $\tau = 1/4$, all hypotheses
($\nu, \mu, \tau \in (0, 1)$, $\tau \le \min\{\nu, \mu\}$, and $\mu + \tau < 2\nu$) hold, yet the
literal unsquared formula $\frac{1}{4}(\mu - \tau)\ell^2 + O(\ell \log_q \ell)$ fails. -/
theorem not_thm_fixed_q_ammc_unsquared_counterexample :
    let q : {q : ℕ // IsPrimePow q} := ⟨2, Nat.prime_two.isPrimePow⟩
    let ν : ℝ := 3 / 4
    let μ : ℝ := 1 / 2
    let τ : ℝ := 1 / 4
    ν ∈ Set.Ioo 0 1 ∧ μ ∈ Set.Ioo 0 1 ∧ τ ∈ Set.Ioo 0 1 ∧
      τ ≤ min ν μ ∧ μ + τ < 2 * ν ∧
      ∃ ht_le : τ ≤ min ν μ,
        ¬ ((fun l : {l : ℕ // 0 < l} ↦
          infoCapacityBase (q.1 : ℝ)
            (ammcChannel (PrimePowField q) ⌊ν * (l.1 : ℝ)⌋₊ ⌊μ * (l.1 : ℝ)⌋₊ ⌊τ * (l.1 : ℝ)⌋₊
              (le_min
                (Nat.floor_mono (mul_le_mul_of_nonneg_right (ht_le.trans (min_le_left _ _))
                  (Nat.cast_nonneg l.1)))
                (Nat.floor_mono (mul_le_mul_of_nonneg_right (ht_le.trans (min_le_right _ _))
                  (Nat.cast_nonneg l.1))))) -
            (1 / 4 : ℝ) * (μ - τ) * (l.1 : ℝ) ^ 2)
          =O[Filter.atTop]
          (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1)) := by
  intro q ν μ τ
  have hν : ν ∈ Set.Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hμ : μ ∈ Set.Ioo 0 1 := ⟨by norm_num [μ], by norm_num [μ]⟩
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨by norm_num [τ], by norm_num [τ]⟩
  have hτ_le : τ ≤ min ν μ := by norm_num [ν, μ, τ]
  have hlt : μ + τ < 2 * ν := by norm_num [ν, μ, τ]
  refine ⟨hν, hμ, hτ, hτ_le, hlt, hτ_le, ?_⟩
  exact not_thm_fixed_q_ammc_unsquared_of_lt q hν hμ hτ hτ_le hlt (by norm_num [μ, τ])

/-- Exact sharpness of the squared exponent in the second branch: under $\nu, \mu, \tau \in (0, 1)$,
$\tau \le \min\{\nu, \mu\}$, and $\mu + \tau < 2\nu$, the literal unsquared formula
$\frac{1}{4}(\mu - \tau)\ell^2 + O(\ell \log_q \ell)$ holds if and only if $\tau = \mu$. -/
theorem thm_fixed_q_ammc_unsquared_iff_eq (q : {q : ℕ // IsPrimePow q})
    {ν μ τ : ℝ} (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) (hlt : μ + τ < 2 * ν) :
    ((fun l : {l : ℕ // 0 < l} ↦
      infoCapacityBase (q.1 : ℝ)
        (ammcChannel (PrimePowField q) ⌊ν * (l.1 : ℝ)⌋₊ ⌊μ * (l.1 : ℝ)⌋₊ ⌊τ * (l.1 : ℝ)⌋₊
          (le_min
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
              (Nat.cast_nonneg l.1)))
            (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
              (Nat.cast_nonneg l.1))))) -
        (1 / 4 : ℝ) * (μ - τ) * (l.1 : ℝ) ^ 2)
      =O[Filter.atTop]
      (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1)) ↔ τ = μ := by
  constructor
  · intro hO
    have hle : τ ≤ μ := hτ_le.trans (min_le_right _ _)
    rcases eq_or_lt_of_le hle with heq | hstrict
    · exact heq
    · exact False.elim (not_thm_fixed_q_ammc_unsquared_of_lt q hν hμ hτ hτ_le hlt hstrict hO)
  · intro h_eq
    have hrep := thm_fixed_q_ammc_of_lt_two_mul_repaired q hν hμ hτ hτ_le hlt
    have hsub0 : μ - τ = 0 := sub_eq_zero.mpr h_eq.symm
    refine hrep.congr' (Filter.Eventually.of_forall fun l ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only
    rw [hsub0]
    ring

end FixedQAMMC

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Intended-domain witnesses across all regimes of `thm_fixed_q_ammc_repaired`:
over $\mathbb{F}_2$, certifies jointly satisfied hypotheses and positive leading quadratic
coefficients in:
1. the strict generalization $\mu < 2\nu \le \mu + \tau$ beyond Silva–Kschischang–Kötter at
   $(\nu, \mu, \tau) = (1/2, 3/4, 1/3)$ (leading coefficient $1/24 > 0$, strictly distinct from
   $\frac{1}{4}(\mu - \tau)^2 = 25/576$);
2. the second regime $\mu + \tau < 2\nu$ at $(\nu, \mu, \tau) = (3/4, 1/2, 1/4)$ (repaired
   leading coefficient $1/64 > 0$). -/
theorem exists_thm_fixed_q_ammc_repaired_witnesses :
    let q : {q : ℕ // IsPrimePow q} := ⟨2, Nat.prime_two.isPrimePow⟩
    ((3 / 4 : ℝ) < 2 * (1 / 2) ∧ 2 * (1 / 2 : ℝ) ≤ 3 / 4 + 1 / 3 ∧
      (0 : ℝ) < (3 / 4 - 1 / 2) * (1 / 2 - 1 / 3) ∧
      ((3 / 4 - 1 / 2 : ℝ) * (1 / 2 - 1 / 3) ≠ (1 / 4) * (3 / 4 - 1 / 3) ^ 2) ∧
      (fun l : {l : ℕ // 0 < l} ↦
        infoCapacityBase (q.1 : ℝ)
          (ammcChannel (PrimePowField q) ⌊(1 / 2 : ℝ) * (l.1 : ℝ)⌋₊
            ⌊(3 / 4 : ℝ) * (l.1 : ℝ)⌋₊ ⌊(1 / 3 : ℝ) * (l.1 : ℝ)⌋₊
            (le_min
              (Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg l.1)))
              (Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg l.1))))) -
          (1 / 24 : ℝ) * (l.1 : ℝ) ^ 2)
        =O[Filter.atTop]
        (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1)) ∧
    ((1 / 2 : ℝ) + 1 / 4 < 2 * (3 / 4) ∧ (0 : ℝ) < (1 / 4) * (1 / 2 - 1 / 4) ^ 2 ∧
      (fun l : {l : ℕ // 0 < l} ↦
        infoCapacityBase (q.1 : ℝ)
          (ammcChannel (PrimePowField q) ⌊(3 / 4 : ℝ) * (l.1 : ℝ)⌋₊
            ⌊(1 / 2 : ℝ) * (l.1 : ℝ)⌋₊ ⌊(1 / 4 : ℝ) * (l.1 : ℝ)⌋₊
            (le_min
              (Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg l.1)))
              (Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg l.1))))) -
          (1 / 64 : ℝ) * (l.1 : ℝ) ^ 2)
        =O[Filter.atTop]
        (fun l : {l : ℕ // 0 < l} ↦ (l.1 : ℝ) * Real.logb q.1 l.1)) := by
  intro q
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, ?_⟩⟩
  · have h := thm_fixed_q_ammc_of_two_mul_le q
      (ν := 1 / 2) (μ := 3 / 4) (τ := 1 / 3)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) (by norm_num)
    refine h.congr' (Filter.Eventually.of_forall fun l ↦ ?_) Filter.EventuallyEq.rfl
    ring
  · have h := thm_fixed_q_ammc_of_lt_two_mul_repaired q
      (ν := 3 / 4) (μ := 1 / 2) (τ := 1 / 4)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) (by norm_num)
    refine h.congr' (Filter.Eventually.of_forall fun l ↦ ?_) Filter.EventuallyEq.rfl
    ring

end NonVacuityWitnesses

end Papers.arxiv_2210_14100

end
