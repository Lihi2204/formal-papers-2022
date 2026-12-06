module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer,
   "Transcendental solution to linear coefficient non-homogeneous second order recurrence
   relation with constant non-homogenity", arXiv:2204.12136v3 (submitted 2022-04-26, updated
   2022-08-17), https://arxiv.org/abs/2204.12136v3.
   Original paper copyright (c) 2022 Jens Walter Fischer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LerchTranscendent
public import PaperLib.NumberTheory.Transcendental.ElementaryValues

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lerch-Type Power Series and Transcendence Results (`arXiv:2204.12136v3`)

Formalization of the Lerch-type power series $\Phi_n(z) = \sum_{k=0}^{\infty} \frac{z^k}{n+k}$
(`Publication_transcendental_positive_sol_Recurrence_order_2.tex`, Eq. (3.6)), realized as the
specialization `Real.lerchPhi z 1 (n : ℝ)` of the canonical Lerch transcendent, its analytic
properties on the open unit interval $(-1, 1)$, explicit numerical bounds for the Figure 1
parameter choice $n = 5$, algebraic/transcendental closure lemmas, transcendence of principal
logarithms of algebraic numbers, and transcendence of the shifted values $\Phi_n(r) - n^{-1}$ for
algebraic $r \in (0, 1)$, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2204_12136.lerchPhi`, `Papers.arxiv_2204_12136.lerchPhi_def`,
  `Papers.arxiv_2204_12136.lerchPhi_eq_tsum`, `Papers.arxiv_2204_12136.lerchPhi_zero`:
  Lerch-type power series $\Phi_n(z) = \Phi(z, 1, n)$ defined via `Real.lerchPhi`, its unfolding
  identity, its series representation on `|z| < 1`, and its evaluation at `0`.
- `Papers.arxiv_2204_12136.summable_lerchPhi`, `Papers.arxiv_2204_12136.summable_lerchPhi_tail`,
  `Papers.arxiv_2204_12136.lerchPhi_sub_inv_eq`, `Papers.arxiv_2204_12136.lerchPhi_sub_inv_pos`,
  `Papers.arxiv_2204_12136.lerchPhi_pos`:
  summability, tail extraction $\Phi_n(z) - n^{-1}$, and positivity on $[0, 1)$.
- `Papers.arxiv_2204_12136.continuousOn_lerchPhi`: continuity of
  `Papers.arxiv_2204_12136.lerchPhi n` on `Set.Ioo (-1) 1` for `0 < n` via uniform convergence
  on compact subintervals `Set.Icc (-r) r`.
- `Papers.arxiv_2204_12136.mul_lerchPhi_one_eq_neg_log`,
  `Papers.arxiv_2204_12136.mul_lerchPhi_sub_inv_shift`: logarithmic identity
  $z\,\Phi_1(z) = -\log(1 - z)$ and the index-shift identity relating $\Phi_{m+1}(z)$ to
  $\Phi_m(z)$ on $|z| < 1$.
- `Papers.arxiv_2204_12136.lerchPhi_five_sub_inv_bounds`: explicit rational enclosure
  $0.04620 < \Phi_5(z) - 5^{-1} < 0.04625$ for $z \in [0.223916, 0.223967]$.
- `Papers.arxiv_2204_12136.lemma_structure_algebraic_numbers`: closure of algebraic and
  transcendental complex numbers under rational inclusions, algebraic translation, and nonzero
  algebraic scaling.
- `Papers.arxiv_2204_12136.logarithm_algebraic_transcendent`,
  `Papers.arxiv_2204_12136.real_logarithm_algebraic_transcendent`: transcendence over `ℚ` of
  `Complex.log z` (for `z ≠ 0`, `z ≠ 1`) and `Real.log x` (for `x > 0`, `x ≠ 1`) at algebraic
  arguments.
- `Papers.arxiv_2204_12136.transcendental_rat_lerchPhi_sub_inv`: transcendence over `ℚ` of
  $\Phi_n(r) - n^{-1}$ for every $n \ge 1$ and algebraic $r \in (0, 1)$.

## Source correspondence

- Section 3, Eq. (3.6):
  `Papers.arxiv_2204_12136.lerchPhi`, `Papers.arxiv_2204_12136.lerchPhi_def`,
  `Papers.arxiv_2204_12136.lerchPhi_eq_tsum`, `Papers.arxiv_2204_12136.summable_lerchPhi`,
  `Papers.arxiv_2204_12136.continuousOn_lerchPhi`.
- Section 4, Figure 1 (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:465–470`
  and `Expected_value_recurrence_simulation_attempts.tex`):
  `Papers.arxiv_2204_12136.lerchPhi_five_sub_inv_bounds`.
- Section 4, Lemma 4.1 (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:433–440`):
  `Papers.arxiv_2204_12136.lemma_structure_algebraic_numbers`.
- Section 4, Theorem 4.2 (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:442–444`):
  `Papers.arxiv_2204_12136.logarithm_algebraic_transcendent`,
  `Papers.arxiv_2204_12136.real_logarithm_algebraic_transcendent`,
  `Papers.arxiv_2204_12136.isAlgebraic_complex_log_zero`,
  `Papers.arxiv_2204_12136.isAlgebraic_real_log_neg_one`.
- Section 4, proof of Theorem 2.1
  (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:446–463`):
  `Papers.arxiv_2204_12136.lerchPhi_sub_inv_eq`,
  `Papers.arxiv_2204_12136.mul_lerchPhi_one_eq_neg_log`,
  `Papers.arxiv_2204_12136.mul_lerchPhi_sub_inv_shift`,
  `Papers.arxiv_2204_12136.transcendental_rat_lerchPhi_sub_inv`.

## Formalization Notes

- Definition 1.1 (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:155–157`)
  writes "non-zero root of some rational polynomial", whereas the intended standard definition
  (matching Lemma 4.1(a) at `p = 0`) is a root of a non-zero rational polynomial, formalized via
  Mathlib's `IsAlgebraic ℚ` and `Transcendental ℚ`.
- Theorem 4.2 (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:442–444`) omits the
  implicit domain guard `z ≠ 0` (and `0 < x` in the real case); in Lean, Mathlib totalizes
  `Complex.log 0 = 0` and `Real.log (-1) = 0` (witnessed algebraic by
  `isAlgebraic_complex_log_zero` and `isAlgebraic_real_log_neg_one`).
-/

public section

namespace Papers.arxiv_2204_12136

open scoped Topology

/-- The Lerch-type power series $\Phi_n(z) = \Phi(z, 1, n)$, defined as the specialization of
`Real.lerchPhi` at `s = 1` and `a = n`, equal to $\sum_{k=0}^{\infty} \frac{z^k}{n + k}$ for
`0 < n` and `|z| < 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lerchPhi (n : ℕ) (z : ℝ) : ℝ :=
  Real.lerchPhi z 1 (n : ℝ)

/-- Unfolding identity for `Papers.arxiv_2204_12136.lerchPhi`. -/
theorem lerchPhi_def (n : ℕ) (z : ℝ) :
    lerchPhi n z = Real.lerchPhi z 1 (n : ℝ) := rfl

/-- Series representation of `Papers.arxiv_2204_12136.lerchPhi`: for `0 < n` and `|z| < 1`,
$\Phi_n(z) = \sum_{k=0}^{\infty} \frac{z^k}{n + k}$. -/
theorem lerchPhi_eq_tsum {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : |z| < 1) :
    lerchPhi n z = ∑' k : ℕ, z ^ k / ((n + k : ℕ) : ℝ) := by
  rw [lerchPhi_def, ← Real.tsum_eq_lerchPhi (by norm_num : (-1 : ℝ) < 1) (Nat.cast_pos.mpr hn) hz]
  refine tsum_congr fun k ↦ ?_
  rw [Real.rpow_one, Nat.cast_add, add_comm]

/-- For `0 < n` and `|z| < 1`, the defining series of `Papers.arxiv_2204_12136.lerchPhi n z` is
summable. -/
theorem summable_lerchPhi {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : |z| < 1) :
    Summable (fun k : ℕ ↦ z ^ k / ((n + k : ℕ) : ℝ)) := by
  refine .of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hz) fun k ↦ ?_
  have hnk : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.add_pos_left hn k)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (lt_of_lt_of_le zero_lt_one hnk)]
  exact div_le_self (pow_nonneg (abs_nonneg z) k) hnk

/-- For `0 < n` and `|z| < 1`, the tail series of `Papers.arxiv_2204_12136.lerchPhi n z` starting
at degree `1` is summable. -/
theorem summable_lerchPhi_tail {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : |z| < 1) :
    Summable (fun k : ℕ ↦ z ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ)) := by
  have h := (summable_nat_add_iff 1).2 (summable_lerchPhi hn hz)
  refine h.congr fun k ↦ ?_
  rw [Nat.add_comm n (k + 1)]

/-- For `0 < n` and `|z| < 1`, subtracting `n⁻¹` from `Papers.arxiv_2204_12136.lerchPhi n z`
yields the degree-shifted tail series $\sum_{k=0}^{\infty} \frac{z^{k+1}}{k + 1 + n}$. -/
theorem lerchPhi_sub_inv_eq {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : |z| < 1) :
    lerchPhi n z - (n : ℝ)⁻¹ = ∑' k : ℕ, z ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ) := by
  rw [lerchPhi_eq_tsum hn hz, (summable_lerchPhi hn hz).tsum_eq_zero_add]
  have h0 : z ^ 0 / ((n + 0 : ℕ) : ℝ) = (n : ℝ)⁻¹ := by
    rw [pow_zero, add_zero, one_div]
  have htail : (∑' k : ℕ, z ^ (k + 1) / ((n + (k + 1) : ℕ) : ℝ)) =
      ∑' k : ℕ, z ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ) :=
    tsum_congr fun k ↦ by rw [Nat.add_comm n (k + 1)]
  rw [h0, htail, add_sub_cancel_left]

/-- Evaluation of `Papers.arxiv_2204_12136.lerchPhi` at `z = 0`: for `0 < n`,
$\Phi_n(0) = n^{-1}$. -/
@[simp, grind =]
theorem lerchPhi_zero {n : ℕ} (hn : 0 < n) : lerchPhi n 0 = (n : ℝ)⁻¹ := by
  rw [lerchPhi_def, Real.lerchPhi_zero_left (by norm_num : (-1 : ℝ) < 1) (Nat.cast_pos.mpr hn),
    Real.rpow_neg_one]

/-- For `0 < n` and `0 < z < 1`, `Papers.arxiv_2204_12136.lerchPhi n z - n⁻¹` is strictly
positive. -/
theorem lerchPhi_sub_inv_pos {n : ℕ} (hn : 0 < n) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < lerchPhi n z - (n : ℝ)⁻¹ := by
  have hz : |z| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  rw [lerchPhi_sub_inv_eq hn hz]
  refine (summable_lerchPhi_tail hn hz).tsum_pos (fun k ↦ by positivity) 0 ?_
  rw [zero_add, pow_one]
  positivity

/-- For `0 < n` and `0 ≤ z < 1`, `Papers.arxiv_2204_12136.lerchPhi n z` is strictly positive. -/
theorem lerchPhi_pos {n : ℕ} (hn : 0 < n) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 < lerchPhi n z := by
  have hz : |z| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  rw [lerchPhi_eq_tsum hn hz]
  refine (summable_lerchPhi hn hz).tsum_pos (fun k ↦ by positivity) 0 ?_
  rw [pow_zero, add_zero]
  positivity

/-- For `0 < n`, `Papers.arxiv_2204_12136.lerchPhi n` is continuous on the open unit interval
`(-1, 1)`. -/
theorem continuousOn_lerchPhi {n : ℕ} (hn : 0 < n) :
    ContinuousOn (lerchPhi n) (Set.Ioo (-1 : ℝ) 1) := by
  intro z hz
  have hz_abs : |z| < 1 := abs_lt.mpr hz
  set r : ℝ := (|z| + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hzr : |z| < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hcont_tsum : ContinuousOn (fun w : ℝ ↦ ∑' k : ℕ, w ^ k / ((n + k : ℕ) : ℝ))
      (Set.Icc (-r) r) := by
    refine continuousOn_tsum (u := fun k : ℕ ↦ r ^ k) (fun k ↦ ?_)
      (summable_geometric_of_lt_one hr0 hr1) fun k w hw ↦ ?_
    · exact ((continuous_pow k).div_const _).continuousOn
    · have hw_abs : |w| ≤ r := abs_le.mpr hw
      have hnk : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.add_pos_left hn k)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (lt_of_lt_of_le zero_lt_one hnk)]
      exact (div_le_self (pow_nonneg (abs_nonneg w) k) hnk).trans
        (pow_le_pow_left₀ (abs_nonneg w) hw_abs k)
  have hcont_Icc : ContinuousOn (lerchPhi n) (Set.Icc (-r) r) :=
    hcont_tsum.congr fun w hw ↦ lerchPhi_eq_tsum hn ((abs_le.mpr hw).trans_lt hr1)
  have hnhds : Set.Icc (-r) r ∈ 𝓝 z := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ?_) Set.Ioo_subset_Icc_self
    exact abs_lt.mp hzr
  exact (hcont_Icc.continuousAt hnhds).continuousWithinAt

/-- Logarithmic identity for `Papers.arxiv_2204_12136.lerchPhi 1`: for `|z| < 1`,
$z\,\Phi_1(z) = -\log(1 - z)$. -/
theorem mul_lerchPhi_one_eq_neg_log {z : ℝ} (hz : |z| < 1) :
    z * lerchPhi 1 z = -Real.log (1 - z) := by
  rw [lerchPhi_eq_tsum Nat.one_pos hz, ← tsum_mul_left]
  have hterm : (fun k : ℕ ↦ z * (z ^ k / ((1 + k : ℕ) : ℝ))) =
      fun k : ℕ ↦ z ^ (k + 1) / ((k : ℝ) + 1) := by
    ext k
    rw [pow_succ', mul_div_assoc', Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ) (k : ℝ)]
  rw [hterm]
  exact (Real.hasSum_pow_div_log_of_abs_lt_one hz).tsum_eq

/-- Index-shift identity for `Papers.arxiv_2204_12136.lerchPhi`: for `0 < m` and `|z| < 1`,
$z(\Phi_{m+1}(z) - (m+1)^{-1}) = (\Phi_m(z) - m^{-1}) - \frac{z}{m+1}$. -/
theorem mul_lerchPhi_sub_inv_shift {m : ℕ} (hm : 0 < m) {z : ℝ} (hz : |z| < 1) :
    z * (lerchPhi (m + 1) z - ((m + 1 : ℕ) : ℝ)⁻¹) =
      (lerchPhi m z - (m : ℝ)⁻¹) - z / ((m + 1 : ℕ) : ℝ) := by
  have h := Real.lerchPhi_add_one (z := z) (s := 1) (a := (m : ℝ))
    (by norm_num) (Nat.cast_pos.mpr hm) (abs_lt.mp hz).2
  rw [Real.rpow_neg_one, ← Nat.cast_add_one] at h
  change lerchPhi m z = (m : ℝ)⁻¹ + z * lerchPhi (m + 1) z at h
  rw [h, div_eq_mul_inv]
  ring

/-- Explicit numerical bounds for $\Phi_5(z) - 5^{-1}$ when $z \in [0.223916, 0.223967]$. -/
theorem lerchPhi_five_sub_inv_bounds {z : ℝ} (hz_lo : 223916 / 1000000 ≤ z)
    (hz_hi : z ≤ 223967 / 1000000) :
    4620 / 100000 < lerchPhi 5 z - (5 : ℝ)⁻¹ ∧
      lerchPhi 5 z - (5 : ℝ)⁻¹ < 4625 / 100000 := by
  have hz0 : 0 ≤ z := by linarith
  have hz1 : z < 1 := by linarith
  have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  let f : ℕ → ℝ := fun k ↦ z ^ (k + 1) / ((k + 1 + 5 : ℕ) : ℝ)
  have hsum : Summable f := summable_lerchPhi_tail (by norm_num) hz_abs
  have hphi := lerchPhi_sub_inv_eq (n := 5) (by norm_num) hz_abs
  rw [Nat.cast_ofNat] at hphi
  rw [hphi]
  change 4620 / 100000 < ∑' k : ℕ, f k ∧ ∑' k : ℕ, f k < 4625 / 100000
  constructor
  · have hpart_le : ∑ k ∈ Finset.range 6, f k ≤ ∑' k : ℕ, f k :=
      hsum.sum_le_tsum (Finset.range 6) fun _ _ ↦ by dsimp [f]; positivity
    have hlo_le :
        ∑ k ∈ Finset.range 6, (223916 / 1000000 : ℝ) ^ (k + 1) / ((k + 1 + 5 : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.range 6, f k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp [f]
      gcongr
    have hlo_num :
        (4620 / 100000 : ℝ) <
          ∑ k ∈ Finset.range 6,
            (223916 / 1000000 : ℝ) ^ (k + 1) / ((k + 1 + 5 : ℕ) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith
  · have hsplit := hsum.sum_add_tsum_nat_add 6
    have hhi_part :
        ∑ k ∈ Finset.range 6, f k ≤
          ∑ k ∈ Finset.range 6, (223967 / 1000000 : ℝ) ^ (k + 1) / ((k + 1 + 5 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp [f]
      gcongr
    let q : ℝ := 223967 / 1000000
    have hq0 : 0 ≤ q := by dsimp [q]; norm_num
    have hq1 : q < 1 := by dsimp [q]; norm_num
    have hgeom : Summable (fun k : ℕ ↦ (q ^ 7 / 12) * q ^ k) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    have htail_sum : Summable (fun k : ℕ ↦ f (k + 6)) := (summable_nat_add_iff 6).2 hsum
    have htail_le : ∑' k : ℕ, f (k + 6) ≤ ∑' k : ℕ, (q ^ 7 / 12) * q ^ k := by
      refine htail_sum.tsum_le_tsum (fun k ↦ ?_) hgeom
      have hden : (12 : ℝ) ≤ ((k + 6 + 1 + 5 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 12 ≤ k + 6 + 1 + 5)
      have hpow : z ^ (k + 6 + 1) = z ^ 7 * z ^ k := by
        rw [← pow_add]
        congr 1
        omega
      dsimp [f]
      rw [hpow]
      calc
        z ^ 7 * z ^ k / ((k + 6 + 1 + 5 : ℕ) : ℝ)
            ≤ z ^ 7 * z ^ k / 12 := by gcongr
        _ = (z ^ 7 / 12) * z ^ k := by ring
        _ ≤ (q ^ 7 / 12) * q ^ k := by gcongr
    have hgeom_eq : ∑' k : ℕ, (q ^ 7 / 12) * q ^ k = (q ^ 7 / 12) * (1 - q)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have hhi_num :
        (∑ k ∈ Finset.range 6,
            (223967 / 1000000 : ℝ) ^ (k + 1) / ((k + 1 + 5 : ℕ) : ℝ)) +
          (q ^ 7 / 12) * (1 - q)⁻¹ < 4625 / 100000 := by
      dsimp [q]
      norm_num [Finset.sum_range_succ]
    linarith

/-- Closure properties of algebraic and transcendental complex numbers over `ℚ`. -/
theorem lemma_structure_algebraic_numbers :
    (∀ p : ℚ, IsAlgebraic ℚ (p : ℂ)) ∧
      (∀ {z w : ℂ}, Transcendental ℚ z → IsAlgebraic ℚ w → Transcendental ℚ (z + w)) ∧
      (∀ {z w : ℂ}, Transcendental ℚ z → IsAlgebraic ℚ w → w ≠ 0 → Transcendental ℚ (z * w)) := by
  refine ⟨fun p ↦ isAlgebraic_ratCast ℚ p, ?_, ?_⟩
  · intro z w hz hw hzw
    exact hz (by simpa using hzw.sub hw)
  · intro z w hz hw hw0 hzw
    exact hz (by simpa [hw0] using hzw.mul hw.inv)

/-- For every nonzero algebraic complex number `z ≠ 1`, its principal complex logarithm
`Complex.log z` is transcendental over `ℚ`. -/
theorem logarithm_algebraic_transcendent {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hz : IsAlgebraic ℚ z) : Transcendental ℚ (Complex.log z) :=
  Complex.transcendental_rat_log_of_isAlgebraic hz0 hz1 hz

/-- Real counterpart of `Papers.arxiv_2204_12136.logarithm_algebraic_transcendent`: for every
positive algebraic real number `x ≠ 1`, `Real.log x` is transcendental over `ℚ`. -/
theorem real_logarithm_algebraic_transcendent {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1)
    (hx : IsAlgebraic ℚ x) : Transcendental ℚ (Real.log x) :=
  Real.transcendental_rat_log_of_isAlgebraic hx0 hx1 hx

/-- Totalization sharpness witness for `Papers.arxiv_2204_12136.logarithm_algebraic_transcendent`:
at `z = 0`, Mathlib's `Complex.log 0 = 0` is algebraic over `ℚ`. -/
theorem isAlgebraic_complex_log_zero : IsAlgebraic ℚ (Complex.log 0) := by
  simpa using isAlgebraic_zero

/-- Totalization sharpness witness for
`Papers.arxiv_2204_12136.real_logarithm_algebraic_transcendent`: at `x = -1`, Mathlib's
`Real.log (-1) = 0` is algebraic over `ℚ`. -/
theorem isAlgebraic_real_log_neg_one : IsAlgebraic ℚ (Real.log (-1)) := by
  simpa using isAlgebraic_zero

/-- For every positive integer `n` and algebraic real number `r ∈ (0, 1)`, the shifted Lerch
value `Papers.arxiv_2204_12136.lerchPhi n r - n⁻¹` is transcendental over `ℚ`. -/
theorem transcendental_rat_lerchPhi_sub_inv {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hr : IsAlgebraic ℚ r) :
    Transcendental ℚ (lerchPhi n r - (n : ℝ)⁻¹) := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hle : 1 ≤ n := hn
  clear hn
  induction n, hle using Nat.le_induction with
  | base =>
    have h1r0 : 0 < 1 - r := sub_pos.mpr hr1
    have h1r1 : 1 - r ≠ 1 := by linarith
    have hlog : Transcendental ℚ (Real.log (1 - r)) :=
      real_logarithm_algebraic_transcendent h1r0 h1r1 (isAlgebraic_one.sub hr)
    intro halg
    apply hlog
    have hmul := mul_lerchPhi_one_eq_neg_log hr_abs
    have hrel : Real.log (1 - r) = -(r * (lerchPhi 1 r - (1 : ℝ)⁻¹) + r) := by linarith
    have halg1 : IsAlgebraic ℚ (lerchPhi 1 r - (1 : ℝ)⁻¹) := by
      simpa only [Nat.cast_one] using halg
    rw [hrel]
    exact ((hr.mul halg1).add hr).neg
  | succ m hm ih =>
    intro halg
    apply ih
    have hshift := mul_lerchPhi_sub_inv_shift hm hr_abs
    have hrel : lerchPhi m r - (m : ℝ)⁻¹ =
        r * (lerchPhi (m + 1) r - ((m + 1 : ℕ) : ℝ)⁻¹) + r / ((m + 1 : ℕ) : ℝ) := by
      linarith
    rw [hrel]
    exact (hr.mul halg).add (hr.mul (isAlgebraic_natCast (m + 1)).inv)

end Papers.arxiv_2204_12136
