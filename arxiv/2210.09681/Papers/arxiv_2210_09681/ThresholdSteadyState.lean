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

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2210_09681.ModelAndBelief

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Threshold DTMC Stationary Distributions and Closed-Form Steady-State Metrics

Formalizes Section 3.3 (Propositions 1–3, Eqs. (17)–(23)) and Appendix C of Kriouile and Assaad,
*"Minimizing the Age of Incorrect Information for Unknown Markovian Source"*
(`arXiv:2210.09681v1`):

## Main declarations

- **Section 1 (DTMC transition kernel & Proposition 1 stationary distributions, Eqs. (17)–(19))**:
  `dtmcStepProb`, `dtmcStepProb_nonneg`, `hasSum_dtmcStepProb`, `tsum_dtmcStepProb`,
  `tsum_mul_dtmcStepProb_succ`, `summable_mul_dtmcStepProb_zero`, `stationaryDistCase1`,
  `stationaryDistCase1_nonneg`, `hasSum_stationaryDistCase1`, `summable_stationaryDistCase1`,
  `tsum_stationaryDistCase1`, `stationaryDistCase1_balance`, `maoiiSeq_le_iff_le`,
  `stationaryDistCase2Even`, `stationaryDistCase2Even_nonneg`, `hasSum_stationaryDistCase2Even`,
  `summable_stationaryDistCase2Even`, `tsum_stationaryDistCase2Even`,
  `stationaryDistCase2Even_balance`, `maoiiSeq_case2_even_le_iff`, `maoiiSeq_case2_odd_le_iff`,
  `no_stationaryDist_case2Odd_kernel`, `no_stationaryDist_case2Odd`,
  `no_stationaryDist_case2Odd_explicit`.
- **Section 2 (Closed-form stationary MAoII & active rate, Propositions 2–3, Eqs. (20)–(23))**:
  `avgMaoiiCase1`, `avgMaoiiCase1Closed`, `avgMaoiiCase1_eq_simplified`,
  `avgMaoiiCase1_eq_closed`, `paperEq21Rhs`, `erratum2_prop2_eq21_counterexample`,
  `avgMaoiiCase2Even`, `avgMaoiiCase2EvenClosed`, `avgMaoiiCase2Even_eq_simplified`,
  `avgMaoiiCase2Even_eq_closed`, `avgActiveCase1`, `avgActiveCase1_eq`,
  `avgActiveCase2Even`, `avgActiveCase2Even_eq`.

## Formalization Notes

- **Erratum 2 (Proposition 2, Eq. (20))**: In `arXiv:2210.09681v1`, Eq. (20) writes
  `N r (1 - (1 - ρ)(1 - r))` instead of `N r (1 - (1 - ρ)(1 - N r))` in the fourth term of the
  monotone-regime steady-state MAoII (`erratum2_prop2_eq21_counterexample` at
  `N = 5, p = 0, r = 1 / 4, ρ = 1 / 2, n = 0`, where the true value is `32 / 45` vs `18 / 25`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2210_09681

/-! ### Section 1: DTMC Transition Kernel and Stationary Distributions -/

section StationaryDistributions

/-- One-step transition probability `P(i → j)` of the age-index DTMC under action map `active`
and channel success probability `ρ`. -/
def dtmcStepProb (active : ℕ → Bool) (ρ : ℝ) (i j : ℕ) : ℝ :=
  if active i then (if j = 0 then ρ else if j = i + 1 then 1 - ρ else 0)
  else (if j = i + 1 then 1 else 0)

@[simp] theorem dtmcStepProb_apply (active : ℕ → Bool) (ρ : ℝ) (i j : ℕ) :
    dtmcStepProb active ρ i j =
      if active i then (if j = 0 then ρ else if j = i + 1 then 1 - ρ else 0)
      else (if j = i + 1 then 1 else 0) := rfl

theorem dtmcStepProb_nonneg {active : ℕ → Bool} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (i j : ℕ) : 0 ≤ dtmcStepProb active ρ i j := by
  rw [dtmcStepProb_apply]
  split_ifs <;> linarith

theorem hasSum_dtmcStepProb (active : ℕ → Bool) (ρ : ℝ) (i : ℕ) :
    HasSum (dtmcStepProb active ρ i) 1 := by
  have hsub : HasSum (dtmcStepProb active ρ i)
      (∑ j ∈ ({0, i + 1} : Finset ℕ), dtmcStepProb active ρ i j) :=
    hasSum_sum_of_ne_finset_zero fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [dtmcStepProb_apply]
      split_ifs <;> simp_all
  have hsum : (∑ j ∈ ({0, i + 1} : Finset ℕ), dtmcStepProb active ρ i j) = 1 := by
    rw [Finset.sum_pair (by omega), dtmcStepProb_apply, dtmcStepProb_apply]
    cases active i <;> simp
  exact hsum ▸ hsub

theorem tsum_dtmcStepProb (active : ℕ → Bool) (ρ : ℝ) (i : ℕ) :
    ∑' j, dtmcStepProb active ρ i j = 1 := (hasSum_dtmcStepProb active ρ i).tsum_eq

theorem tsum_mul_dtmcStepProb_succ (u : ℕ → ℝ) (active : ℕ → Bool) (ρ : ℝ) (m : ℕ) :
    ∑' i, u i * dtmcStepProb active ρ i (m + 1) = u m * (if active m then 1 - ρ else 1) := by
  rw [tsum_eq_single m]
  · rw [dtmcStepProb_apply]
    cases active m <;> simp
  · intro i him
    have h1 : m ≠ i := him.symm
    rw [dtmcStepProb_apply]
    cases active i <;> simp [h1]

theorem summable_mul_dtmcStepProb_zero {u : ℕ → ℝ} (hu : Summable u)
    (active : ℕ → Bool) (ρ : ℝ) : Summable (fun i ↦ u i * dtmcStepProb active ρ i 0) := by
  refine (hu.abs.mul_right |ρ|).of_norm_bounded fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, dtmcStepProb_apply]
  cases active i
  · rw [ite_eq_right (by decide : ¬(false = true)), ite_eq_right (Nat.zero_ne_add_one i),
      abs_zero, mul_zero]
    positivity
  · rw [ite_eq_left rfl, ite_eq_left rfl]

/-- Helper for summing a sequence with a finite prefix of length `K` and a geometric tail. -/
theorem hasSum_piecewise_geom (K : ℕ) (f : ℕ → ℝ) (c q : ℝ) (hq : |q| < 1)
    (htail : ∀ m : ℕ, f (m + K) = c * q ^ m) :
    HasSum f (c / (1 - q) + ∑ i ∈ Finset.range K, f i) := by
  rw [← hasSum_nat_add_iff' K]
  convert (hasSum_geometric_of_abs_lt_one hq).mul_left c using 1
  · ext m
    exact htail m
  · ring

/-- Stationary distribution `u_n(a_i)` of the threshold DTMC in the monotone regime
`1 - r ≥ |p - r|`. -/
def stationaryDistCase1 (ρ : ℝ) (n i : ℕ) : ℝ :=
  if i ≤ n then ρ / ((n : ℝ) * ρ + 1) else (1 - ρ) ^ (i - n) * ρ / ((n : ℝ) * ρ + 1)

@[simp] theorem stationaryDistCase1_apply (ρ : ℝ) (n i : ℕ) :
    stationaryDistCase1 ρ n i =
      if i ≤ n then ρ / ((n : ℝ) * ρ + 1) else (1 - ρ) ^ (i - n) * ρ / ((n : ℝ) * ρ + 1) := rfl

theorem stationaryDistCase1_nonneg {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n i : ℕ) :
    0 ≤ stationaryDistCase1 ρ n i := by
  have hden : 0 < (n : ℝ) * ρ + 1 := by positivity
  rw [stationaryDistCase1_apply]
  split_ifs <;> positivity

theorem hasSum_stationaryDistCase1 {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    HasSum (stationaryDistCase1 ρ n) 1 := by
  have hq : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hρ_ne : ρ ≠ 0 := hρ₀.ne'
  have hden : (n : ℝ) * ρ + 1 ≠ 0 := by positivity
  have hsum := hasSum_piecewise_geom (n + 1) (stationaryDistCase1 ρ n)
    ((1 - ρ) * ρ / ((n : ℝ) * ρ + 1)) (1 - ρ) hq fun m ↦ by
      rw [stationaryDistCase1_apply, ite_eq_right (by omega : ¬(m + (n + 1) ≤ n)),
        show m + (n + 1) - n = m + 1 by omega, pow_succ']
      ring
  have hpref : (∑ i ∈ Finset.range (n + 1), stationaryDistCase1 ρ n i) =
      ((n : ℝ) + 1) * ρ / ((n : ℝ) * ρ + 1) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [stationaryDistCase1_apply, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hpref, show (1 : ℝ) - (1 - ρ) = ρ by ring] at hsum
  convert hsum using 1
  field_simp [hden, hρ_ne]
  ring

theorem summable_stationaryDistCase1 {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    Summable (stationaryDistCase1 ρ n) := (hasSum_stationaryDistCase1 hρ₀ hρ₁ n).summable

theorem tsum_stationaryDistCase1 {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    ∑' i, stationaryDistCase1 ρ n i = 1 := (hasSum_stationaryDistCase1 hρ₀ hρ₁ n).tsum_eq

theorem stationaryDistCase1_balance {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n j : ℕ) :
    ∑' i, stationaryDistCase1 ρ n i * dtmcStepProb (fun k ↦ decide (n ≤ k)) ρ i j =
      stationaryDistCase1 ρ n j := by
  have hρ_ne : ρ ≠ 0 := hρ₀.ne'
  have hden : (n : ℝ) * ρ + 1 ≠ 0 := by positivity
  cases j with
  | zero =>
    have hq : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hterm : ∀ i : ℕ, stationaryDistCase1 ρ n i *
        dtmcStepProb (fun k ↦ decide (n ≤ k)) ρ i 0 =
        if n ≤ i then stationaryDistCase1 ρ n i * ρ else 0 := fun i ↦ by
      rw [dtmcStepProb_apply]
      by_cases hni : n ≤ i <;> simp [hni]
    simp_rw [hterm]
    have hsum := hasSum_piecewise_geom n
      (fun i ↦ if n ≤ i then stationaryDistCase1 ρ n i * ρ else 0)
      (ρ ^ 2 / ((n : ℝ) * ρ + 1)) (1 - ρ) hq fun m ↦ by
        rw [ite_eq_left (by omega : n ≤ m + n), stationaryDistCase1_apply]
        by_cases hm : m = 0
        · subst hm; simp; ring
        · rw [ite_eq_right (by omega : ¬(m + n ≤ n)), Nat.add_sub_cancel]; ring
    have hpref : (∑ i ∈ Finset.range n,
        if n ≤ i then stationaryDistCase1 ρ n i * ρ else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)
    rw [hpref, add_zero, show (1 : ℝ) - (1 - ρ) = ρ by ring] at hsum
    rw [hsum.tsum_eq, stationaryDistCase1_apply, ite_eq_left (Nat.zero_le n)]
    field_simp [hden, hρ_ne]
  | succ m =>
    rw [tsum_mul_dtmcStepProb_succ, stationaryDistCase1_apply, stationaryDistCase1_apply]
    by_cases hmn : m < n
    · rw [ite_eq_left (by omega : m + 1 ≤ n), ite_eq_left hmn.le,
        decide_eq_false (by omega : ¬(n ≤ m)),
        ite_eq_right (by decide : ¬(false = true)), mul_one]
    · have hsub : m + 1 - n = (m - n) + 1 := by omega
      rw [ite_eq_right (by omega : ¬(m + 1 ≤ n)), decide_eq_true (by omega : n ≤ m), hsub,
        pow_succ']
      by_cases hmeq : m = n
      · subst hmeq; simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero]; ring
      · rw [ite_eq_right (by omega : ¬(m ≤ n))]; simp only [↓reduceIte]; ring

theorem maoiiSeq_le_iff_le (N : ℕ) (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| < 1 - r) (n k : ℕ) :
    maoiiSeq N p r n ≤ maoiiSeq N p r k ↔ n ≤ k :=
  (maoiiSeq_strictMono N hN hr hpr habs).le_iff_le

/-- Stationary distribution `u_{2k}(a_i)` of the threshold DTMC in the oscillating volatile
regime `1 - r < |p - r|` for even threshold index `n = 2 * k`. -/
def stationaryDistCase2Even (ρ : ℝ) (k i : ℕ) : ℝ :=
  if i < 2 * k then (1 - ρ) ^ (i / 2) * ρ / (2 - (1 - ρ) ^ k)
  else (1 - ρ) ^ (i - k) * ρ / (2 - (1 - ρ) ^ k)

@[simp] theorem stationaryDistCase2Even_apply (ρ : ℝ) (k i : ℕ) :
    stationaryDistCase2Even ρ k i =
      if i < 2 * k then (1 - ρ) ^ (i / 2) * ρ / (2 - (1 - ρ) ^ k)
      else (1 - ρ) ^ (i - k) * ρ / (2 - (1 - ρ) ^ k) := rfl

/-- Positivity of `2 - (1 - ρ) ^ k` for `0 ≤ ρ ≤ 1`. -/
theorem two_sub_one_sub_pow_pos {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (k : ℕ) :
    0 < 2 - (1 - ρ) ^ k := by
  have h1 : (1 - ρ) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hρ₁) (by linarith)
  linarith

theorem stationaryDistCase2Even_nonneg {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (k i : ℕ) :
    0 ≤ stationaryDistCase2Even ρ k i := by
  have hden := two_sub_one_sub_pow_pos hρ₀ hρ₁ k
  rw [stationaryDistCase2Even_apply]
  split_ifs <;> positivity

private theorem sum_range_two_mul_half_pow {ρ : ℝ} (hρ₀ : ρ ≠ 0) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), (1 - ρ) ^ (i / 2)) = 2 * (1 - (1 - ρ) ^ k) / ρ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, show (2 * k) / 2 = k by omega,
      show (2 * k + 1) / 2 = k by omega, pow_succ]
    field_simp [hρ₀]
    ring

theorem hasSum_stationaryDistCase2Even {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    HasSum (stationaryDistCase2Even ρ k) 1 := by
  have hq : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hρ_ne : ρ ≠ 0 := hρ₀.ne'
  have hden : 2 - (1 - ρ) ^ k ≠ 0 := (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le k).ne'
  have hsum := hasSum_piecewise_geom (2 * k) (stationaryDistCase2Even ρ k)
    ((1 - ρ) ^ k * ρ / (2 - (1 - ρ) ^ k)) (1 - ρ) hq fun m ↦ by
      rw [stationaryDistCase2Even_apply, ite_eq_right (by omega : ¬(m + 2 * k < 2 * k)),
        show m + 2 * k - k = k + m by omega, pow_add]
      ring
  have hpref : (∑ i ∈ Finset.range (2 * k), stationaryDistCase2Even ρ k i) =
      (∑ i ∈ Finset.range (2 * k), (1 - ρ) ^ (i / 2)) * (ρ / (2 - (1 - ρ) ^ k)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [stationaryDistCase2Even_apply, ite_eq_left (Finset.mem_range.mp hi)]
    ring
  rw [hpref, sum_range_two_mul_half_pow hρ_ne k, show (1 : ℝ) - (1 - ρ) = ρ by ring] at hsum
  convert hsum using 1
  field_simp [hden, hρ_ne]
  ring

theorem summable_stationaryDistCase2Even {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    Summable (stationaryDistCase2Even ρ k) := (hasSum_stationaryDistCase2Even hρ₀ hρ₁ k).summable

theorem tsum_stationaryDistCase2Even {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    ∑' i, stationaryDistCase2Even ρ k i = 1 := (hasSum_stationaryDistCase2Even hρ₀ hρ₁ k).tsum_eq

private theorem sum_range_two_mul_odd_half_pow {ρ : ℝ} (hρ₀ : ρ ≠ 0) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), if i % 2 = 1 then (1 - ρ) ^ (i / 2) else 0) =
      (1 - (1 - ρ) ^ k) / ρ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, show (2 * k) % 2 = 0 by omega,
      show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, pow_succ,
      ite_eq_right (by decide : ¬((0 : ℕ) = 1)), ite_eq_left rfl, add_zero]
    field_simp [hρ₀]
    ring

theorem stationaryDistCase2Even_balance {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k j : ℕ) :
    ∑' i, stationaryDistCase2Even ρ k i *
        dtmcStepProb (fun m ↦ decide (2 * k ≤ m ∨ m % 2 = 1)) ρ i j =
      stationaryDistCase2Even ρ k j := by
  have hρ_ne : ρ ≠ 0 := hρ₀.ne'
  have hden : 2 - (1 - ρ) ^ k ≠ 0 := (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le k).ne'
  cases j with
  | zero =>
    have hq : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hterm : ∀ i : ℕ, stationaryDistCase2Even ρ k i *
        dtmcStepProb (fun m ↦ decide (2 * k ≤ m ∨ m % 2 = 1)) ρ i 0 =
        if 2 * k ≤ i ∨ i % 2 = 1 then stationaryDistCase2Even ρ k i * ρ else 0 := fun i ↦ by
      rw [dtmcStepProb_apply]
      by_cases hi : 2 * k ≤ i ∨ i % 2 = 1 <;> simp [hi]
    simp_rw [hterm]
    have hsum := hasSum_piecewise_geom (2 * k)
      (fun i ↦ if 2 * k ≤ i ∨ i % 2 = 1 then stationaryDistCase2Even ρ k i * ρ else 0)
      ((1 - ρ) ^ k * ρ ^ 2 / (2 - (1 - ρ) ^ k)) (1 - ρ) hq fun m ↦ by
        rw [ite_eq_left (Or.inl (by omega : 2 * k ≤ m + 2 * k)), stationaryDistCase2Even_apply,
          ite_eq_right (by omega : ¬(m + 2 * k < 2 * k)),
          show m + 2 * k - k = k + m by omega, pow_add]
        ring
    have hpref : (∑ i ∈ Finset.range (2 * k),
        if 2 * k ≤ i ∨ i % 2 = 1 then stationaryDistCase2Even ρ k i * ρ else 0) =
        (∑ i ∈ Finset.range (2 * k), if i % 2 = 1 then (1 - ρ) ^ (i / 2) else 0) *
          (ρ ^ 2 / (2 - (1 - ρ) ^ k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik := Finset.mem_range.mp hi
      rw [stationaryDistCase2Even_apply, ite_eq_left hik]
      by_cases hmod : i % 2 = 1
      · simp [hmod]; ring
      · rw [ite_eq_right (by omega : ¬(2 * k ≤ i ∨ i % 2 = 1)), ite_eq_right hmod, zero_mul]
    rw [hpref, sum_range_two_mul_odd_half_pow hρ_ne k, show (1 : ℝ) - (1 - ρ) = ρ by ring] at hsum
    rw [hsum.tsum_eq, stationaryDistCase2Even_apply]
    cases k with
    | zero => simp; field_simp [hρ_ne]
    | succ k => simp; field_simp [hden, hρ_ne]; ring
  | succ m =>
    rw [tsum_mul_dtmcStepProb_succ, stationaryDistCase2Even_apply, stationaryDistCase2Even_apply]
    by_cases hm1 : m + 1 < 2 * k
    · have hm : m < 2 * k := by omega
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hno : ¬(2 * k ≤ q + q ∨ (q + q) % 2 = 1) := by omega
        rw [ite_eq_left hm1, ite_eq_left hm, decide_eq_false hno]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one,
          (by omega : (q + q + 1) / 2 = q), (by omega : (q + q) / 2 = q)]
      · have hyes : 2 * k ≤ 2 * q + 1 ∨ (2 * q + 1) % 2 = 1 := Or.inr (by omega)
        rw [ite_eq_left hm1, ite_eq_left hm, decide_eq_true hyes]
        simp [(by omega : (2 * q + 1 + 1) / 2 = q + 1), (by omega : (2 * q + 1) / 2 = q), pow_succ']
        ring
    · rw [ite_eq_right hm1]
      by_cases hmeq : m + 1 = 2 * k
      · have hk1 : 1 ≤ k := by omega
        rw [ite_eq_left (by omega : m < 2 * k),
          decide_eq_true (Or.inr (by omega : m % 2 = 1)),
          show m / 2 = k - 1 by omega, show m + 1 - k = k by omega]
        simp only [↓reduceIte]
        rw [div_mul_eq_mul_div, mul_right_comm ((1 - ρ) ^ (k - 1)) ρ (1 - ρ),
          ← pow_succ (1 - ρ) (k - 1), Nat.sub_add_cancel hk1]
      · rw [ite_eq_right (by omega : ¬(m < 2 * k)),
          decide_eq_true (Or.inl (by omega : 2 * k ≤ m))]
        simp [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
        ring

theorem maoiiSeq_case2_even_le_iff {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource 2 p r) (k m : ℕ) :
    maoiiSeq 2 p r (2 * k) ≤ maoiiSeq 2 p r m ↔ 2 * k ≤ m ∨ m % 2 = 1 := by
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hiff : (2 * k ≤ 2 * q ∨ (2 * q) % 2 = 1) ↔ k ≤ q := by omega
    rw [show q + q = 2 * q by ring, hiff,
      (maoiiSeq_even_strictMono 2 le_rfl hp hr hr1 hpr habs).le_iff_le]
  · exact iff_of_true (maoiiSeq_even_lt_odd 2 le_rfl hp hr hr1 hpr habs hvol k q).le
      (Or.inr (by omega))

theorem maoiiSeq_case2_odd_le_iff {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource 2 p r) (k i : ℕ) :
    maoiiSeq 2 p r (2 * k + 1) ≤ maoiiSeq 2 p r i ↔ i ≤ 2 * k + 1 ∧ i % 2 = 1 := by
  rcases Nat.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hlt := maoiiSeq_even_lt_odd 2 le_rfl hp hr hr1 hpr habs hvol q k
    rw [show q + q = 2 * q by ring, show (2 * q) % 2 = 0 by omega]
    simp [hlt]
  · rw [(maoiiSeq_odd_strictAnti 2 le_rfl hp hr hr1 hpr habs hvol).le_iff_ge]
    simp only [(by omega : (2 * q + 1) % 2 = 1), and_true]
    omega

theorem no_stationaryDist_case2Odd_kernel {ρ : ℝ} (_hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ)
    (active : ℕ → Bool) (hge : ∀ j, 2 * k + 2 ≤ j → active j = false)
    (heven : ∀ q ≤ k, active (2 * q) = false) (hodd : ∀ q ≤ k, active (2 * q + 1) = true)
    (u : ℕ → ℝ) (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑' i, u i = 1)
    (hbal : ∀ j, ∑' i, u i * dtmcStepProb active ρ i j = u j) : False := by
  have husum : Summable u := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hu_sum
    exact zero_ne_one hu_sum
  have hsucc : ∀ m : ℕ, u (m + 1) = u m * (if active m then 1 - ρ else 1) := fun m ↦ by
    rw [← hbal (m + 1), tsum_mul_dtmcStepProb_succ]
  have htail_eq : ∀ d : ℕ, u (2 * k + 2 + d) = u (2 * k + 2) := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, hsucc (2 * k + 2 + d), hge _ (by omega)]; simp [ih]
  have htend : Tendsto (fun d : ℕ ↦ u (2 * k + 2 + d)) atTop (nhds 0) :=
    husum.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat (2 * k + 2)).congr
      fun d ↦ add_comm d (2 * k + 2))
  have htop_zero : u (2 * k + 2) = 0 :=
    le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun d ↦ (htail_eq d).ge))
      (hu_nn (2 * k + 2))
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ₁.ne'
  have htop_odd : u (2 * k + 1) = 0 := by
    have hs := hsucc (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, htop_zero, hodd k le_rfl] at hs
    exact (mul_eq_zero.mp (by simpa using hs.symm)).resolve_right h1ρ
  have hdown : ∀ d : ℕ, d ≤ k → u (2 * (k - d) + 1) = 0 ∧ u (2 * (k - d)) = 0 := fun d ↦ by
    induction d with
    | zero =>
      intro _
      exact ⟨htop_odd, by simpa [htop_odd, heven k le_rfl] using (hsucc (2 * k)).symm⟩
    | succ d ih =>
      intro hd
      obtain ⟨_, ih2⟩ := ih (by omega)
      set q := k - (d + 1)
      have hq : q ≤ k := Nat.sub_le k (d + 1)
      rw [show k - d = q + 1 by omega, show 2 * (q + 1) = (2 * q + 1) + 1 by ring] at ih2
      have hq1 : u (2 * q + 1) = 0 := by
        have hs := hsucc (2 * q + 1)
        rw [ih2, hodd q hq] at hs
        exact (mul_eq_zero.mp (by simpa using hs.symm)).resolve_right h1ρ
      exact ⟨hq1, by simpa [hq1, heven q hq] using (hsucc (2 * q)).symm⟩
  have hall : ∀ j : ℕ, u j = 0 := fun j ↦ by
    by_cases hj : 2 * k + 2 ≤ j
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [add_comm, htail_eq d, htop_zero]
    · set q := j / 2
      have hq : q ≤ k := by omega
      obtain ⟨h1, h0⟩ := hdown (k - q) (Nat.sub_le k q)
      rw [Nat.sub_sub_self hq] at h1 h0
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hmq : q = m := by omega
        clear_value q
        subst hmq
        simpa [two_mul] using h0
      · have hmq : q = m := by omega
        clear_value q
        subst hmq
        exact h1
  rw [show (∑' i, u i) = 0 by simp [hall]] at hu_sum
  exact zero_ne_one hu_sum

theorem no_stationaryDist_case2Odd {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource 2 p r) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ)
    (u : ℕ → ℝ) (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑' i, u i = 1)
    (hbal : ∀ j, ∑' i, u i * dtmcStepProb
      (fun i ↦ decide (maoiiSeq 2 p r (2 * k + 1) ≤ maoiiSeq 2 p r i)) ρ i j = u j) :
    False := by
  refine no_stationaryDist_case2Odd_kernel hρ₀ hρ₁ k _ ?_ ?_ ?_ u hu_nn hu_sum hbal <;>
    intro q <;> simp [maoiiSeq_case2_odd_le_iff hp hr hr1 hpr habs hvol]
  omega

theorem no_stationaryDist_case2Odd_explicit {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ)
    (u : ℕ → ℝ) (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑' i, u i = 1)
    (hbal : ∀ j, ∑' i, u i *
      dtmcStepProb (fun i ↦ decide (i ≤ 2 * k + 1 ∧ i % 2 = 1)) ρ i j = u j) :
    False :=
  no_stationaryDist_case2Odd_kernel hρ₀ hρ₁ k _
    (fun j hj ↦ decide_eq_false (by omega)) (fun q hq ↦ decide_eq_false (by omega))
    (fun q hq ↦ decide_eq_true (by omega)) u hu_nn hu_sum hbal

end StationaryDistributions

/-! ### Section 2: Closed-Form Stationary MAoII, Active Time, and Erratum 2 -/

section ClosedFormSteadyState

/-- Steady-state MAoII under threshold `a_n` in the monotone regime (`1 - r ≥ |p - r|`). -/
def avgMaoiiCase1 (N : ℕ) (p r ρ : ℝ) (n : ℕ) : ℝ :=
  ∑' i, stationaryDistCase1 ρ n i * maoiiSeq N p r i

theorem avgMaoiiCase1_def (N : ℕ) (p r ρ : ℝ) (n : ℕ) :
    avgMaoiiCase1 N p r ρ n = ∑' i, stationaryDistCase1 ρ n i * maoiiSeq N p r i := rfl

/-- Corrected closed-form steady-state MAoII in the monotone regime (Proposition 2, Eq. 21
with corrected denominator `N r (1 - (1 - ρ)(1 - N r))`). -/
def avgMaoiiCase1Closed (N : ℕ) (_p r ρ : ℝ) (n : ℕ) : ℝ :=
  let c := (1 - (N : ℝ) * r) ^ 2 / ((N : ℝ) * r) ^ 2 - (1 - r) ^ 2 / r ^ 2 +
    (N - 1 : ℝ) * (1 - ρ) / ((N : ℝ) * r * ρ)
  (ρ / ((n : ℝ) * ρ + 1)) * (
    (n : ℝ) * (N - 1 : ℝ) / ((N : ℝ) * r)
    - (1 - (N : ℝ) * r) ^ (n + 2) / ((N : ℝ) * r) ^ 2 + (1 - r) ^ (n + 2) / r ^ 2
    + (1 - ρ) * (1 - (N : ℝ) * r) ^ (n + 2) /
        ((N : ℝ) * r * (1 - (1 - ρ) * (1 - (N : ℝ) * r)))
    - (1 - ρ) * (1 - r) ^ (n + 2) / (r * (1 - (1 - ρ) * (1 - r))) + c)

theorem avgMaoiiCase1Closed_def (N : ℕ) (p r ρ : ℝ) (n : ℕ) :
    avgMaoiiCase1Closed N p r ρ n =
      (ρ / ((n : ℝ) * ρ + 1)) * (
        (n : ℝ) * (N - 1 : ℝ) / ((N : ℝ) * r)
        - (1 - (N : ℝ) * r) ^ (n + 2) / ((N : ℝ) * r) ^ 2 + (1 - r) ^ (n + 2) / r ^ 2
        + (1 - ρ) * (1 - (N : ℝ) * r) ^ (n + 2) /
            ((N : ℝ) * r * (1 - (1 - ρ) * (1 - (N : ℝ) * r)))
        - (1 - ρ) * (1 - r) ^ (n + 2) / (r * (1 - (1 - ρ) * (1 - r)))
        + ((1 - (N : ℝ) * r) ^ 2 / ((N : ℝ) * r) ^ 2 - (1 - r) ^ 2 / r ^ 2 +
            (N - 1 : ℝ) * (1 - ρ) / ((N : ℝ) * r * ρ))) := rfl

private theorem sum_range_pow_succ_eq {α : ℝ} (hα : α ≠ 1) (m : ℕ) :
    (∑ i ∈ Finset.range m, α ^ (i + 1)) = α * (1 - α ^ m) / (1 - α) := by
  have h1 : (∑ i ∈ Finset.range m, α ^ i) * (1 - α) = 1 - α ^ m := by
    rw [← neg_sub α 1, mul_neg, geom_sum_mul]
    ring
  rw [eq_div_iff (sub_ne_zero.mpr hα.symm)]
  calc (∑ i ∈ Finset.range m, α ^ (i + 1)) * (1 - α)
      = α * ((∑ i ∈ Finset.range m, α ^ i) * (1 - α)) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
    _ = α * (1 - α ^ m) := by rw [h1]

private theorem hasSum_stationaryDistCase1_mul_pow {ρ α : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hα : |α| < 1) (n : ℕ) :
    HasSum (fun i ↦ stationaryDistCase1 ρ n i * α ^ (i + 1))
      ((ρ / ((n : ℝ) * ρ + 1)) * (
        α / (1 - α) - ρ * α ^ (n + 2) / ((1 - α) * (1 - (1 - ρ) * α)))) := by
  have hq_abs : |(1 - ρ) * α| < 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hρ₁)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt hα
  have hden1 : (n : ℝ) * ρ + 1 ≠ 0 := by positivity
  have hden2 : 1 - α ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hα).2.ne'
  have hden3 : 1 - (1 - ρ) * α ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hq_abs).2.ne'
  have hsum := hasSum_piecewise_geom (n + 1)
    (fun i ↦ stationaryDistCase1 ρ n i * α ^ (i + 1))
    ((1 - ρ) * ρ / ((n : ℝ) * ρ + 1) * α ^ (n + 2)) ((1 - ρ) * α) hq_abs fun m ↦ by
      rw [stationaryDistCase1_apply, ite_eq_right (by omega : ¬(m + (n + 1) ≤ n)),
        show m + (n + 1) - n = m + 1 by omega, mul_pow, pow_succ' (1 - ρ) m,
        show m + (n + 1) + 1 = (n + 2) + m by omega, pow_add α (n + 2) m]
      ring
  have hpref : (∑ i ∈ Finset.range (n + 1), stationaryDistCase1 ρ n i * α ^ (i + 1)) =
      (ρ / ((n : ℝ) * ρ + 1)) * (α * (1 - α ^ (n + 1)) / (1 - α)) := by
    rw [← sum_range_pow_succ_eq (abs_lt.mp hα).2.ne (n + 1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [stationaryDistCase1_apply, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [hpref] at hsum
  convert hsum using 1
  rw [show α ^ (n + 2) = α ^ (n + 1) * α from pow_succ α (n + 1)]
  set d := 1 - (1 - ρ) * α
  have hd : d ≠ 0 := hden3
  field_simp [hden1, hden2, hd]
  ring

/-- Bound `|p - r| < 1` from `p + (N - 1) r = 1` with `N ≥ 2` and `0 < r < 1`. -/
theorem abs_p_sub_r_lt_one (N : ℕ) (hN : 2 ≤ N) {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) : |p - r| < 1 := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hp_le : p ≤ 1 - r := by nlinarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Nonvanishing of monotone-regime steady-state denominators. -/
theorem case1_den_ne (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    1 - (1 - ρ) * (1 - (N : ℝ) * r) ≠ 0 ∧ 1 - (1 - ρ) * (1 - r) ≠ 0 := by
  have habs1 : |1 - (N : ℝ) * r| < 1 :=
    (show p - r = 1 - (N : ℝ) * r by linarith) ▸ abs_p_sub_r_lt_one N hN hp hr hr1 hpr
  exact ⟨by have := (abs_lt.mp habs1).1; have := (abs_lt.mp habs1).2; nlinarith, by nlinarith⟩

theorem avgMaoiiCase1_eq_simplified (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    avgMaoiiCase1 N p r ρ n =
      (N - 1 : ℝ) / ((N : ℝ) * r) + (ρ / ((n : ℝ) * ρ + 1)) * (
        (1 - (N : ℝ) * r) / ((N : ℝ) * r) ^ 2
        - ρ * (1 - (N : ℝ) * r) ^ (n + 2) /
            (((N : ℝ) * r) ^ 2 * (1 - (1 - ρ) * (1 - (N : ℝ) * r)))
        - (1 - r) / r ^ 2 + ρ * (1 - r) ^ (n + 2) / (r ^ 2 * (1 - (1 - ρ) * (1 - r)))) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hNr_ne : (N : ℝ) * r ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := hr.ne'
  have hden : (n : ℝ) * ρ + 1 ≠ 0 := by positivity
  have hpr_eq : p - r = 1 - (N : ℝ) * r := by linarith
  have habs1 : |1 - (N : ℝ) * r| < 1 := hpr_eq ▸ abs_p_sub_r_lt_one N hN hp hr hr1 hpr
  have habs2 : |1 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h0 : HasSum (fun i ↦ stationaryDistCase1 ρ n i * ((N - 1 : ℝ) / ((N : ℝ) * r)))
      ((N - 1 : ℝ) / ((N : ℝ) * r)) := by
    simpa using (hasSum_stationaryDistCase1 hρ₀ hρ₁ n).mul_right ((N - 1 : ℝ) / ((N : ℝ) * r))
  have h1 := (hasSum_stationaryDistCase1_mul_pow hρ₀ hρ₁ habs1 n).div_const ((N : ℝ) * r)
  have h2 := (hasSum_stationaryDistCase1_mul_pow hρ₀ hρ₁ habs2 n).div_const r
  have hfun : (fun i ↦ stationaryDistCase1 ρ n i * maoiiSeq N p r i) =
      fun i ↦ stationaryDistCase1 ρ n i * ((N - 1 : ℝ) / ((N : ℝ) * r)) +
        stationaryDistCase1 ρ n i * (1 - (N : ℝ) * r) ^ (i + 1) / ((N : ℝ) * r) -
        stationaryDistCase1 ρ n i * (1 - r) ^ (i + 1) / r := by
    ext i
    rw [maoiiSeq_eq N hN hr hpr i, hpr_eq]
    ring
  rw [avgMaoiiCase1, hfun, ((h0.add h1).sub h2).tsum_eq]
  obtain ⟨hq1, hq2⟩ := case1_den_ne N hN hp hr hr1 hpr hρ₀ hρ₁
  rw [show 1 - (1 - (N : ℝ) * r) = (N : ℝ) * r by ring, show 1 - (1 - r) = r by ring]
  field_simp [hNr_ne, hr_ne, hden, hq1, hq2]
  ring

theorem avgMaoiiCase1_eq_closed (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    avgMaoiiCase1 N p r ρ n = avgMaoiiCase1Closed N p r ρ n := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hNr_ne : (N : ℝ) * r ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := hr.ne'
  have hρ_ne : ρ ≠ 0 := hρ₀.ne'
  have hden : (n : ℝ) * ρ + 1 ≠ 0 := by positivity
  obtain ⟨hq1, hq2⟩ := case1_den_ne N hN hp hr hr1 hpr hρ₀ hρ₁
  rw [avgMaoiiCase1_eq_simplified N hN hp hr hr1 hpr hρ₀ hρ₁ n, avgMaoiiCase1Closed_def]
  set d1 := 1 - (1 - ρ) * (1 - (N : ℝ) * r)
  set d2 := 1 - (1 - ρ) * (1 - r)
  have hd1 : d1 ≠ 0 := hq1
  have hd2 : d2 ≠ 0 := hq2
  field_simp [hNr_ne, hr_ne, hρ_ne, hden, hd1, hd2]
  dsimp only [d1, d2]
  ring

/-- Unrepaired right-hand side of Proposition 2 (Eq. 21 in `arXiv:2210.09681v1`), containing the
denominator `N r (1 - (1 - ρ)(1 - r))` instead of `N r (1 - (1 - ρ)(1 - N r))`. -/
def paperEq21Rhs (N : ℕ) (_p r ρ : ℝ) (n : ℕ) : ℝ :=
  let c := (1 - (N : ℝ) * r) ^ 2 / ((N : ℝ) * r) ^ 2 - (1 - r) ^ 2 / r ^ 2 +
    (N - 1 : ℝ) * (1 - ρ) / ((N : ℝ) * r * ρ)
  (ρ / ((n : ℝ) * ρ + 1)) * (
    (n : ℝ) * (N - 1 : ℝ) / ((N : ℝ) * r)
    - (1 - (N : ℝ) * r) ^ (n + 2) / ((N : ℝ) * r) ^ 2 + (1 - r) ^ (n + 2) / r ^ 2
    + (1 - ρ) * (1 - (N : ℝ) * r) ^ (n + 2) / ((N : ℝ) * r * (1 - (1 - ρ) * (1 - r)))
    - (1 - ρ) * (1 - r) ^ (n + 2) / (r * (1 - (1 - ρ) * (1 - r))) + c)

theorem erratum2_prop2_eq21_counterexample :
    IsVolatileSource 5 0 (1 / 4 : ℝ) ∧ |(0 : ℝ) - 1 / 4| ≤ 1 - 1 / 4 ∧
    avgMaoiiCase1 5 0 (1 / 4) (1 / 2) 0 = 32 / 45 ∧
    paperEq21Rhs 5 0 (1 / 4) (1 / 2) 0 = 18 / 25 ∧
    avgMaoiiCase1 5 0 (1 / 4) (1 / 2) 0 ≠ paperEq21Rhs 5 0 (1 / 4) (1 / 2) 0 := by
  have h1 : avgMaoiiCase1 5 0 (1 / 4) (1 / 2) 0 = 32 / 45 := by
    rw [avgMaoiiCase1_eq_closed 5 (by omega) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 0, avgMaoiiCase1Closed_def]
    norm_num
  have h2 : paperEq21Rhs 5 0 (1 / 4) (1 / 2) 0 = 18 / 25 := by
    rw [paperEq21Rhs]
    norm_num
  refine ⟨by rw [isVolatileSource_iff]; norm_num, by norm_num, h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Steady-state MAoII under even threshold `a_{2k}` in the two-state oscillating volatile
regime (`1 - r < |p - r|`). -/
def avgMaoiiCase2Even (p r ρ : ℝ) (k : ℕ) : ℝ :=
  ∑' i, stationaryDistCase2Even ρ k i * maoiiSeq 2 p r i

theorem avgMaoiiCase2Even_def (p r ρ : ℝ) (k : ℕ) :
    avgMaoiiCase2Even p r ρ k = ∑' i, stationaryDistCase2Even ρ k i * maoiiSeq 2 p r i := rfl

/-- Closed-form steady-state MAoII under even threshold `a_{2k}` (Proposition 2, Eq. 22). -/
def avgMaoiiCase2EvenClosed (p r ρ : ℝ) (k : ℕ) : ℝ :=
  (2 - 1 : ℝ) / (2 * r)
  + (ρ * (p - r)) / ((2 - (1 - ρ) ^ k) * (2 * r)) *
      ((2 - 2 * r) * (1 - (1 - ρ) * (p - r)) -
        ρ * (1 - 2 * r) ^ (2 * k + 1) * (1 - ρ) ^ k) /
      ((1 - (1 - ρ) * (p - r) ^ 2) * (1 - (1 - ρ) * (p - r)))
  - (ρ * (1 - r)) / ((2 - (1 - ρ) ^ k) * r) *
      ((2 - r) * (1 - (1 - ρ) * (1 - r)) - ρ * (1 - r) ^ (2 * k + 1) * (1 - ρ) ^ k) /
      ((1 - (1 - ρ) * (1 - r) ^ 2) * (1 - (1 - ρ) * (1 - r)))

theorem avgMaoiiCase2EvenClosed_def (p r ρ : ℝ) (k : ℕ) :
    avgMaoiiCase2EvenClosed p r ρ k =
      (2 - 1 : ℝ) / (2 * r)
      + (ρ * (p - r)) / ((2 - (1 - ρ) ^ k) * (2 * r)) *
          ((2 - 2 * r) * (1 - (1 - ρ) * (p - r)) -
            ρ * (1 - 2 * r) ^ (2 * k + 1) * (1 - ρ) ^ k) /
          ((1 - (1 - ρ) * (p - r) ^ 2) * (1 - (1 - ρ) * (p - r)))
      - (ρ * (1 - r)) / ((2 - (1 - ρ) ^ k) * r) *
          ((2 - r) * (1 - (1 - ρ) * (1 - r)) - ρ * (1 - r) ^ (2 * k + 1) * (1 - ρ) ^ k) /
          ((1 - (1 - ρ) * (1 - r) ^ 2) * (1 - (1 - ρ) * (1 - r))) := rfl

private theorem sum_range_two_mul_pair_geom (ρ α : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), (1 - ρ) ^ (i / 2) * α ^ (i + 1)) =
      α * (1 + α) * ∑ q ∈ Finset.range k, ((1 - ρ) * α ^ 2) ^ q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add,
      show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, mul_pow, ← pow_mul]
    ring

private theorem sum_range_geom_eq {x : ℝ} (hx : x ≠ 1) (k : ℕ) :
    (∑ q ∈ Finset.range k, x ^ q) = (1 - x ^ k) / (1 - x) := by
  rw [eq_div_iff (sub_ne_zero.mpr hx.symm), ← neg_sub x 1, mul_neg, geom_sum_mul]
  ring

private theorem hasSum_stationaryDistCase2Even_mul_pow {ρ α : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hα : |α| < 1) (k : ℕ) :
    HasSum (fun i ↦ stationaryDistCase2Even ρ k i * α ^ (i + 1))
      ((1 / (2 - (1 - ρ) ^ k)) * (
        ρ * α * (1 + α) / (1 - (1 - ρ) * α ^ 2) -
        ρ ^ 2 * α ^ 2 * ((1 - ρ) * α ^ 2) ^ k /
          ((1 - (1 - ρ) * α ^ 2) * (1 - (1 - ρ) * α)))) := by
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁.le
  have hq_abs : |(1 - ρ) * α| < 1 := by
    rw [abs_mul, abs_of_nonneg h1ρ_nn]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt hα
  have hα2 : α ^ 2 < 1 := by nlinarith [abs_nonneg α, abs_lt.mp hα]
  have hq2_abs : |(1 - ρ) * α ^ 2| < 1 := by
    rw [abs_mul, abs_of_nonneg h1ρ_nn, abs_of_nonneg (sq_nonneg α)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans_lt hα2
  have hden : 2 - (1 - ρ) ^ k ≠ 0 := (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le k).ne'
  have hden1 : 1 - (1 - ρ) * α ^ 2 ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hq2_abs).2.ne'
  have hden2 : 1 - (1 - ρ) * α ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hq_abs).2.ne'
  have hsum := hasSum_piecewise_geom (2 * k)
    (fun i ↦ stationaryDistCase2Even ρ k i * α ^ (i + 1))
    ((1 - ρ) ^ k * ρ / (2 - (1 - ρ) ^ k) * α ^ (2 * k + 1)) ((1 - ρ) * α) hq_abs fun m ↦ by
      rw [stationaryDistCase2Even_apply, ite_eq_right (by omega : ¬(m + 2 * k < 2 * k)),
        show m + 2 * k - k = k + m by omega, mul_pow, pow_add (1 - ρ) k m,
        show m + 2 * k + 1 = (2 * k + 1) + m by omega, pow_add α (2 * k + 1) m]
      ring
  have hpref : (∑ i ∈ Finset.range (2 * k), stationaryDistCase2Even ρ k i * α ^ (i + 1)) =
      (ρ / (2 - (1 - ρ) ^ k)) *
        (α * (1 + α) * ((1 - ((1 - ρ) * α ^ 2) ^ k) / (1 - (1 - ρ) * α ^ 2))) := by
    rw [← sum_range_geom_eq (abs_lt.mp hq2_abs).2.ne k, ← sum_range_two_mul_pair_geom ρ α k,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [stationaryDistCase2Even_apply, ite_eq_left (Finset.mem_range.mp hi)]
      ring
  rw [hpref] at hsum
  convert hsum using 1
  rw [mul_pow, ← pow_mul, pow_succ α (2 * k)]
  field_simp [hden, hden1, hden2]
  ring

/-- Nonvanishing of oscillating-regime steady-state denominators. -/
theorem case2_den_ne {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    1 - (1 - ρ) * (p - r) ≠ 0 ∧ 1 - (1 - ρ) * (p - r) ^ 2 ≠ 0 ∧
    1 - (1 - ρ) * (1 - r) ≠ 0 ∧ 1 - (1 - ρ) * (1 - r) ^ 2 ≠ 0 := by
  have habs1 : |p - r| < 1 := abs_p_sub_r_lt_one 2 le_rfl hp hr hr1 hpr
  have habs2 : |1 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h1 : (p - r) ^ 2 < 1 := by nlinarith [abs_nonneg (p - r), abs_lt.mp habs1]
  have h2 : (1 - r) ^ 2 < 1 := by nlinarith [abs_nonneg (1 - r), abs_lt.mp habs2]
  exact ⟨by have := (abs_lt.mp habs1).1; have := (abs_lt.mp habs1).2; nlinarith,
    by nlinarith [sq_nonneg (p - r)], by nlinarith, by nlinarith [sq_nonneg (1 - r)]⟩

theorem avgMaoiiCase2Even_eq_simplified {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    avgMaoiiCase2Even p r ρ k =
      1 / (2 * r) + (1 / (2 - (1 - ρ) ^ k)) * (
        (ρ * (p - r) * (1 + (p - r)) / (1 - (1 - ρ) * (p - r) ^ 2)
          - ρ ^ 2 * (p - r) ^ 2 * ((1 - ρ) * (p - r) ^ 2) ^ k /
            ((1 - (1 - ρ) * (p - r) ^ 2) * (1 - (1 - ρ) * (p - r)))) / (2 * r)
        - (ρ * (1 - r) * (1 + (1 - r)) / (1 - (1 - ρ) * (1 - r) ^ 2)
          - ρ ^ 2 * (1 - r) ^ 2 * ((1 - ρ) * (1 - r) ^ 2) ^ k /
            ((1 - (1 - ρ) * (1 - r) ^ 2) * (1 - (1 - ρ) * (1 - r)))) / r) := by
  have habs1 : |p - r| < 1 := abs_p_sub_r_lt_one 2 le_rfl hp hr hr1 hpr
  have habs2 : |1 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h0 : HasSum (fun i ↦ stationaryDistCase2Even ρ k i * ((2 - 1 : ℝ) / (2 * r)))
      ((2 - 1 : ℝ) / (2 * r)) := by
    simpa using (hasSum_stationaryDistCase2Even hρ₀ hρ₁ k).mul_right ((2 - 1 : ℝ) / (2 * r))
  have h1 := (hasSum_stationaryDistCase2Even_mul_pow hρ₀ hρ₁ habs1 k).div_const (2 * r)
  have h2 := (hasSum_stationaryDistCase2Even_mul_pow hρ₀ hρ₁ habs2 k).div_const r
  have hfun : (fun i ↦ stationaryDistCase2Even ρ k i * maoiiSeq 2 p r i) =
      fun i ↦ stationaryDistCase2Even ρ k i * ((2 - 1 : ℝ) / (2 * r)) +
        stationaryDistCase2Even ρ k i * (p - r) ^ (i + 1) / (2 * r) -
        stationaryDistCase2Even ρ k i * (1 - r) ^ (i + 1) / r := by
    ext i
    rw [maoiiSeq_eq 2 le_rfl hr hpr i]
    ring
  rw [avgMaoiiCase2Even, hfun, ((h0.add h1).sub h2).tsum_eq, show (2 - 1 : ℝ) = 1 by norm_num]
  ring

theorem avgMaoiiCase2Even_eq_closed {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (2 - 1 : ℝ) * r = 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    avgMaoiiCase2Even p r ρ k = avgMaoiiCase2EvenClosed p r ρ k := by
  have hden : 2 - (1 - ρ) ^ k ≠ 0 := (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le k).ne'
  have hr_ne : r ≠ 0 := hr.ne'
  obtain ⟨hq1, hq1_sq, hq2, hq2_sq⟩ := case2_den_ne hp hr hr1 hpr hρ₀ hρ₁
  have hp1 : ((1 - ρ) * (p - r) ^ 2) ^ k = (1 - ρ) ^ k * (p - r) ^ (2 * k) := by
    rw [mul_pow, ← pow_mul]
  have hp2 : ((1 - ρ) * (1 - r) ^ 2) ^ k = (1 - ρ) ^ k * (1 - r) ^ (2 * k) := by
    rw [mul_pow, ← pow_mul]
  rw [avgMaoiiCase2Even_eq_simplified hp hr hr1 hpr hρ₀ hρ₁ k, avgMaoiiCase2EvenClosed_def,
    show 1 - 2 * r = p - r by linarith, show 2 - 2 * r = 1 + (p - r) by linarith,
    hp1, hp2, pow_succ (p - r) (2 * k), pow_succ (1 - r) (2 * k)]
  field_simp [hden, hr_ne, hq1, hq1_sq, hq2, hq2_sq]
  ring

/-- Stationary average active transmission rate `d^n` in the monotone regime (Proposition 3). -/
def avgActiveCase1 (ρ : ℝ) (n : ℕ) : ℝ :=
  ∑' i, stationaryDistCase1 ρ n i * (if n ≤ i then 1 else 0)

theorem avgActiveCase1_def (ρ : ℝ) (n : ℕ) :
    avgActiveCase1 ρ n = ∑' i, stationaryDistCase1 ρ n i * (if n ≤ i then 1 else 0) := rfl

theorem avgActiveCase1_eq {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    avgActiveCase1 ρ n = 1 / ((n : ℝ) * ρ + 1) := by
  have hρ_ne : ρ ≠ 0 := hρ₀.ne'
  have hden : (n : ℝ) * ρ + 1 ≠ 0 := by positivity
  have hq : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsum := hasSum_piecewise_geom n
    (fun i ↦ stationaryDistCase1 ρ n i * (if n ≤ i then 1 else 0))
    (ρ / ((n : ℝ) * ρ + 1)) (1 - ρ) hq fun m ↦ by
      rw [ite_eq_left (by omega : n ≤ m + n), mul_one, stationaryDistCase1_apply]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [ite_eq_right (by omega : ¬(m + n ≤ n)), Nat.add_sub_cancel]; ring
  have hpref : (∑ i ∈ Finset.range n,
      stationaryDistCase1 ρ n i * (if n ≤ i then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ite_eq_right (by have := Finset.mem_range.mp hi; omega), mul_zero]
  rw [hpref, add_zero, show (1 : ℝ) - (1 - ρ) = ρ by ring] at hsum
  rw [avgActiveCase1, hsum.tsum_eq]
  field_simp [hden, hρ_ne]

/-- Stationary average active transmission rate `d^{2k}` in the oscillating volatile regime
for even threshold `2 * k` (Proposition 3). -/
def avgActiveCase2Even (ρ : ℝ) (k : ℕ) : ℝ :=
  ∑' i, stationaryDistCase2Even ρ k i * (if 2 * k ≤ i ∨ i % 2 = 1 then 1 else 0)

theorem avgActiveCase2Even_def (ρ : ℝ) (k : ℕ) :
    avgActiveCase2Even ρ k =
      ∑' i, stationaryDistCase2Even ρ k i * (if 2 * k ≤ i ∨ i % 2 = 1 then 1 else 0) := rfl

theorem avgActiveCase2Even_eq {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (k : ℕ) :
    avgActiveCase2Even ρ k = 1 / (2 - (1 - ρ) ^ k) := by
  have hρ_ne : ρ ≠ 0 := hρ₀.ne'
  have hden : 2 - (1 - ρ) ^ k ≠ 0 := (two_sub_one_sub_pow_pos hρ₀.le hρ₁.le k).ne'
  have hq : |1 - ρ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsum := hasSum_piecewise_geom (2 * k)
    (fun i ↦ stationaryDistCase2Even ρ k i * (if 2 * k ≤ i ∨ i % 2 = 1 then 1 else 0))
    ((1 - ρ) ^ k * ρ / (2 - (1 - ρ) ^ k)) (1 - ρ) hq fun m ↦ by
      rw [ite_eq_left (Or.inl (by omega : 2 * k ≤ m + 2 * k)), mul_one,
        stationaryDistCase2Even_apply, ite_eq_right (by omega : ¬(m + 2 * k < 2 * k)),
        show m + 2 * k - k = k + m by omega, pow_add]
      ring
  have hpref : (∑ i ∈ Finset.range (2 * k),
      stationaryDistCase2Even ρ k i * (if 2 * k ≤ i ∨ i % 2 = 1 then 1 else 0)) =
      (∑ i ∈ Finset.range (2 * k), if i % 2 = 1 then (1 - ρ) ^ (i / 2) else 0) *
        (ρ / (2 - (1 - ρ) ^ k)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik := Finset.mem_range.mp hi
    rw [stationaryDistCase2Even_apply, ite_eq_left hik]
    by_cases hmod : i % 2 = 1
    · simp [hmod]; ring
    · rw [ite_eq_right (by omega : ¬(2 * k ≤ i ∨ i % 2 = 1)), ite_eq_right hmod,
        mul_zero, zero_mul]
  rw [hpref, sum_range_two_mul_odd_half_pow hρ_ne k, show (1 : ℝ) - (1 - ρ) = ρ by ring] at hsum
  rw [avgActiveCase2Even, hsum.tsum_eq]
  field_simp [hden, hρ_ne]
  ring

end ClosedFormSteadyState

end Papers.arxiv_2210_09681

end
