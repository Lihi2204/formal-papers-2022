module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_05077.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic-Interpolation Caputo Quadrature Weights and Discrete Caputo Operators

Formalizes the quadratic-interpolation Caputo quadrature weights, their telescoping sum identities,
the scaled full-step, half-step, initial-shift, and extended quadrature weight sequences, the
discrete Caputo fractional derivative operators, and the Section 2 parity/initial-weight discrepancy
witnesses from Eric Ngondiep (`arXiv:2205.05077v1`).

## Main declarations

- **Unscaled quadrature coefficients**: `caputoTD`, `caputoTF`, `caputoCoeffFull`,
  `caputoCoeffHalfRepaired`, `caputoCoeffHalfPaper`, `caputoCoeffFull_sum_eq`,
  `caputoCoeffHalfRepaired_sum_eq`.
- **Scaled & extended quadrature weights**: `thetaWeightFull`, `thetaWeightHalfRepaired`,
  `thetaWeightHalfPaper`, `thetaWeightInitAlpha`, `thetaHatStep1`, `thetaHatStep2`.
- **Discrete Caputo operators**: `discreteCaputoFull`, `discreteCaputoHalfRepaired`,
  `discreteCaputoHalfPaper`, `discreteCaputoInitAlpha`.
- **Discrepancy witnesses**: `caputoCoeffHalfPaper_zero_zero_ne`, `caputoCoeffHalfPaper_sum_two_ne`.

## Source correspondence

- `A_two_step_explicit_Euler_Crank_Nicolson_mobile_immobile_model.tex`:
  - Section 2 (`\label{10}`, `\label{12}`–`\label{21}`, `\label{33a}`, `\label{35a}`): `caputoTD`,
    `caputoTF`, `caputoCoeffFull`, `caputoCoeffHalfRepaired`, `caputoCoeffHalfPaper`,
    `thetaWeightFull`, `thetaWeightHalfRepaired`, `thetaWeightHalfPaper`, `thetaWeightInitAlpha`,
    `discreteCaputoFull`, `discreteCaputoHalfRepaired`, `discreteCaputoHalfPaper`,
    `discreteCaputoInitAlpha`.
  - Section 3 (`\label{64}`): `thetaHatStep1`, `thetaHatStep2`.

## Formalization notes

Equations `\label{12}`–`\label{13}` (`caputoCoeffHalfPaper` vs. `caputoCoeffHalfRepaired`): at
`n = 0`, `\label{12}` prints `(1/2) α^{-β}` (the `t_α` weight from `\label{16}`) instead of
`(1/2 + α)^{1 - β}` (`\tilde{f}_{1/2, 0}` in `\label{14}`); for `n ≥ 1`, `\label{13}` swaps the
integer and half-integer parity branches so the weights fail to sum to `(n + 1/2 + α)^{1 - β}`
(`caputoCoeffHalfPaper_sum_two_ne`).
-/

public section

namespace Papers.arxiv_2205_05077

noncomputable section

open MeasureTheory NumericalAnalysis

/-! ### 1. Caputo Quadrature Weights & Discrete Caputo Operators -/

section CaputoWeightsAndOperators

/-- Difference of fractional powers `x^{1 - β} - (x - 1)^{1 - β}`. -/
def caputoTD (x β : ℝ) : ℝ := x ^ (1 - β) - (x - 1) ^ (1 - β)

lemma caputoTD_def (x β : ℝ) : caputoTD x β = x ^ (1 - β) - (x - 1) ^ (1 - β) := by rfl

/-- Quadratic-interpolation fractional integral weight
`(2 / (2 - β)) * (x^{2 - β} - (x - 1)^{2 - β}) - (1 / 2) * (x^{1 - β} + 3 * (x - 1)^{1 - β})`. -/
def caputoTF (x β : ℝ) : ℝ :=
  (2 / (2 - β)) * (x ^ (2 - β) - (x - 1) ^ (2 - β)) -
    (1 / 2) * (x ^ (1 - β) + 3 * (x - 1) ^ (1 - β))

lemma caputoTF_def (x β : ℝ) : caputoTF x β = (2 / (2 - β)) * (x ^ (2 - β) -
    (x - 1) ^ (2 - β)) - (1 / 2) * (x ^ (1 - β) + 3 * (x - 1) ^ (1 - β)) := by rfl

/-- Full-step Caputo quadrature coefficients `a_{n+1, m/2 + 1/2}^{α, β}` for `0 ≤ m ≤ 2n + 1`. -/
def caputoCoeffFull (α β : ℝ) (n m : ℕ) : ℝ :=
  if 2 * n + 1 < m then 0
  else if m = 2 * n + 1 then caputoTF (1 + α) β + α ^ (1 - β)
  else if m % 2 = 0 then
    caputoTD ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β -
      caputoTF ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β
  else caputoTF ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β

lemma caputoCoeffFull_def (α β : ℝ) (n m : ℕ) :
    caputoCoeffFull α β n m =
      if 2 * n + 1 < m then 0
      else if m = 2 * n + 1 then caputoTF (1 + α) β + α ^ (1 - β)
      else if m % 2 = 0 then
        caputoTD ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β -
          caputoTF ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β
      else caputoTF ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β := by rfl

lemma caputoCoeffFull_of_gt {α β : ℝ} {n m : ℕ} (hm : 2 * n + 1 < m) :
    caputoCoeffFull α β n m = 0 := by rw [caputoCoeffFull_def]; simp [hm]

lemma caputoCoeffFull_last (α β : ℝ) (n : ℕ) :
    caputoCoeffFull α β n (2 * n + 1) = caputoTF (1 + α) β + α ^ (1 - β) := by
  rw [caputoCoeffFull_def]; split_ifs <;> first | rfl | omega

lemma caputoCoeffFull_even {α β : ℝ} {n i : ℕ} (hi : i ≤ n) : caputoCoeffFull α β n (2 * i) =
    caputoTD ((n + 1 : ℝ) + α - (i : ℝ)) β - caputoTF ((n + 1 : ℝ) + α - (i : ℝ)) β := by
  rw [caputoCoeffFull_def]; split_ifs <;> try omega
  simp [show 2 * i / 2 = i by omega]

lemma caputoCoeffFull_odd {α β : ℝ} {n i : ℕ} (hi : i < n) :
    caputoCoeffFull α β n (2 * i + 1) = caputoTF ((n + 1 : ℝ) + α - (i : ℝ)) β := by
  rw [caputoCoeffFull_def]; split_ifs <;> try omega
  simp [show (2 * i + 1) / 2 = i by omega]

private lemma sum_pairs_eq {f : ℕ → ℝ} (k : ℕ) :
    ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) = ∑ r ∈ Finset.range (2 * k), f r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private lemma sum_caputoTD_range (α β : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, caputoTD ((n + 1 : ℝ) + α - (i : ℝ)) β =
      ((n + 1 : ℝ) + α) ^ (1 - β) - (1 + α) ^ (1 - β) := by
  have hterm : ∀ i ∈ Finset.range n, caputoTD ((n + 1 : ℝ) + α - (i : ℝ)) β =
      ((n + 1 : ℝ) - (i : ℝ) + α) ^ (1 - β) - ((n + 1 : ℝ) - ((i + 1 : ℕ) : ℝ) + α) ^ (1 - β) :=
    fun i _ ↦ by rw [caputoTD_def, Nat.cast_add, Nat.cast_one]; ring_nf
  rw [Finset.sum_congr rfl hterm]
  simpa [Nat.cast_zero, sub_zero, show (n + 1 : ℝ) - (n : ℝ) + α = 1 + α by ring] using
    Finset.sum_range_sub' (fun i : ℕ ↦ ((n + 1 : ℝ) - (i : ℝ) + α) ^ (1 - β)) n

/-- Telescoping sum of `caputoCoeffFull`:
`∑_{m=0}^{2n+1} a_{n+1, m/2+1/2}^{α, β} = (n + 1 + α)^{1 - β}`. -/
theorem caputoCoeffFull_sum_eq (α β : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n + 2), caputoCoeffFull α β n m = ((n + 1 : ℝ) + α) ^ (1 - β) := by
  have hpair : ∑ m ∈ Finset.range (2 * n), caputoCoeffFull α β n m =
      ∑ i ∈ Finset.range n, caputoTD ((n + 1 : ℝ) + α - (i : ℝ)) β := by
    rw [← sum_pairs_eq n]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [caputoCoeffFull_even hi.le, caputoCoeffFull_odd hi]; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hpair, sum_caputoTD_range,
    caputoCoeffFull_even le_rfl, caputoCoeffFull_last,
    show (n + 1 : ℝ) + α - (n : ℝ) = 1 + α by ring, caputoTD_def, show 1 + α - 1 = α by ring]; ring

/-- Mathematically consistent half-step Caputo quadrature coefficients
`a_{n+1/2, m/2 + 1/2}^{α, β}` for `0 ≤ m ≤ 2n`. -/
def caputoCoeffHalfRepaired (α β : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => (1 / 2 + α) ^ (1 - β)
  | 0, _ + 1 => 0
  | n + 1, m => if 2 * (n + 1) < m then 0
      else if m = 0 then ((n + 1 : ℝ) + 1 / 2 + α) ^ (1 - β) - ((n + 1 : ℝ) + α) ^ (1 - β)
      else if m = 2 * (n + 1) then caputoTF (1 + α) β + α ^ (1 - β)
      else if m % 2 = 1 then caputoTD ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β -
        caputoTF ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β
      else caputoTF ((n + 1 : ℝ) + α - (((m / 2 - 1 : ℕ) : ℝ))) β

@[simp, grind =] lemma caputoCoeffHalfRepaired_zero_zero (α β : ℝ) :
    caputoCoeffHalfRepaired α β 0 0 = (1 / 2 + α) ^ (1 - β) := by rfl

lemma caputoCoeffHalfRepaired_of_gt {α β : ℝ} {n m : ℕ} (hm : 2 * n < m) :
    caputoCoeffHalfRepaired α β n m = 0 := by
  cases n with
  | zero => cases m with | zero => omega | succ _ => rfl
  | succ n => dsimp only [caputoCoeffHalfRepaired]; simp [hm]

lemma caputoCoeffHalfRepaired_succ_zero (α β : ℝ) (n : ℕ) :
    caputoCoeffHalfRepaired α β (n + 1) 0 =
      ((n + 1 : ℝ) + 1 / 2 + α) ^ (1 - β) - ((n + 1 : ℝ) + α) ^ (1 - β) := by
  simp [caputoCoeffHalfRepaired]

lemma caputoCoeffHalfRepaired_succ_last (α β : ℝ) (n : ℕ) :
    caputoCoeffHalfRepaired α β (n + 1) (2 * (n + 1)) = caputoTF (1 + α) β + α ^ (1 - β) := by
  simp [caputoCoeffHalfRepaired]

lemma caputoCoeffHalfRepaired_succ_odd {α β : ℝ} {n i : ℕ} (hi : i ≤ n) :
    caputoCoeffHalfRepaired α β (n + 1) (2 * i + 1) =
      caputoTD ((n + 1 : ℝ) + α - (i : ℝ)) β - caputoTF ((n + 1 : ℝ) + α - (i : ℝ)) β := by
  dsimp only [caputoCoeffHalfRepaired]; have hdiv : (2 * i + 1) / 2 = i := by omega
  split_ifs <;> first | contradiction | omega | rw [hdiv]

lemma caputoCoeffHalfRepaired_succ_even {α β : ℝ} {n i : ℕ} (hi : i < n) :
    caputoCoeffHalfRepaired α β (n + 1) (2 * (i + 1)) =
      caputoTF ((n + 1 : ℝ) + α - (i : ℝ)) β := by
  dsimp only [caputoCoeffHalfRepaired]; have hdiv : 2 * (i + 1) / 2 - 1 = i := by omega
  split_ifs <;> first | contradiction | omega | rw [hdiv]

lemma caputoCoeffHalfRepaired_last_eq_caputoCoeffFull_last (α β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    caputoCoeffHalfRepaired α β n (2 * n) = caputoCoeffFull α β n (2 * n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [caputoCoeffHalfRepaired_succ_last, caputoCoeffFull_last]

/-- Telescoping sum of `caputoCoeffHalfRepaired`:
`∑_{m=0}^{2n} a_{n+1/2, m/2+1/2}^{α, β} = (n + 1/2 + α)^{1 - β}`. -/
theorem caputoCoeffHalfRepaired_sum_eq (α β : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n + 1), caputoCoeffHalfRepaired α β n m =
      ((n : ℝ) + 1 / 2 + α) ^ (1 - β) := by
  cases n with
  | zero => simp [caputoCoeffHalfRepaired_zero_zero]
  | succ k =>
    have hhead : ∑ m ∈ Finset.range (2 * (k + 1) + 1), caputoCoeffHalfRepaired α β (k + 1) m =
        caputoCoeffHalfRepaired α β (k + 1) 0 +
          ∑ m ∈ Finset.range (2 * k + 2), caputoCoeffHalfRepaired α β (k + 1) (m + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Finset.sum_range_succ']; ring
    have htail : ∑ m ∈ Finset.range (2 * k + 2), caputoCoeffHalfRepaired α β (k + 1) (m + 1) =
        (∑ m ∈ Finset.range (2 * k), caputoCoeffHalfRepaired α β (k + 1) (m + 1)) +
          caputoCoeffHalfRepaired α β (k + 1) (2 * k + 1) +
          caputoCoeffHalfRepaired α β (k + 1) (2 * (k + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring_nf
    have hpair : ∑ m ∈ Finset.range (2 * k), caputoCoeffHalfRepaired α β (k + 1) (m + 1) =
        ∑ i ∈ Finset.range k, caputoTD ((k + 1 : ℝ) + α - (i : ℝ)) β := by
      rw [← sum_pairs_eq (f := fun r ↦ caputoCoeffHalfRepaired α β (k + 1) (r + 1)) k]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; rw [caputoCoeffHalfRepaired_succ_odd hi.le,
        show 2 * i + 1 + 1 = 2 * (i + 1) by omega, caputoCoeffHalfRepaired_succ_even hi]; ring
    rw [hhead, htail, hpair, sum_caputoTD_range, caputoCoeffHalfRepaired_succ_zero,
      caputoCoeffHalfRepaired_succ_odd (i := k) le_rfl, caputoCoeffHalfRepaired_succ_last,
      show (k + 1 : ℝ) + α - (k : ℝ) = 1 + α by ring, caputoTD_def, show 1 + α - 1 = α by ring]
    push_cast; ring

/-- Verbatim printed half-step Caputo weights with `(1 / 2) * α ^ (-β)` at `n = 0` and swapped
even/odd parity branches for `n ≥ 1`. -/
def caputoCoeffHalfPaper (α β : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => (1 / 2) * α ^ (-β)
  | 0, _ + 1 => 0
  | n + 1, m => if 2 * (n + 1) < m then 0
      else if m = 0 then ((n + 1 : ℝ) + 1 / 2 + α) ^ (1 - β) - ((n + 1 : ℝ) + α) ^ (1 - β)
      else if m = 2 * (n + 1) then caputoTF (1 + α) β + α ^ (1 - β)
      else if m % 2 = 0 then caputoTD ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β -
        caputoTF ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β
      else caputoTF ((n + 1 : ℝ) + α - ((m / 2 : ℕ) : ℝ)) β

@[simp, grind =] lemma caputoCoeffHalfPaper_zero_zero (α β : ℝ) :
    caputoCoeffHalfPaper α β 0 0 = (1 / 2) * α ^ (-β) := by rfl

lemma caputoCoeffHalfPaper_of_gt {α β : ℝ} {n m : ℕ} (hm : 2 * n < m) :
    caputoCoeffHalfPaper α β n m = 0 := by
  cases n with
  | zero => cases m with | zero => omega | succ _ => rfl
  | succ _ => dsimp only [caputoCoeffHalfPaper]; simp [hm]

lemma caputoCoeffHalfPaper_succ_zero (α β : ℝ) (n : ℕ) :
    caputoCoeffHalfPaper α β (n + 1) 0 =
      ((n + 1 : ℝ) + 1 / 2 + α) ^ (1 - β) - ((n + 1 : ℝ) + α) ^ (1 - β) := by
  simp [caputoCoeffHalfPaper]

lemma caputoCoeffHalfPaper_succ_last (α β : ℝ) (n : ℕ) :
    caputoCoeffHalfPaper α β (n + 1) (2 * (n + 1)) = caputoTF (1 + α) β + α ^ (1 - β) := by
  simp [caputoCoeffHalfPaper]

lemma caputoCoeffHalfPaper_succ_even {α β : ℝ} {n i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ n) :
    caputoCoeffHalfPaper α β (n + 1) (2 * i) =
      caputoTD ((n + 1 : ℝ) + α - (i : ℝ)) β - caputoTF ((n + 1 : ℝ) + α - (i : ℝ)) β := by
  dsimp only [caputoCoeffHalfPaper]; have hdiv : 2 * i / 2 = i := by omega
  split_ifs <;> first | omega | rw [hdiv]

lemma caputoCoeffHalfPaper_succ_odd {α β : ℝ} {n i : ℕ} (hi : i ≤ n) :
    caputoCoeffHalfPaper α β (n + 1) (2 * i + 1) =
      caputoTF ((n + 1 : ℝ) + α - (i : ℝ)) β := by
  dsimp only [caputoCoeffHalfPaper]; have hdiv : (2 * i + 1) / 2 = i := by omega
  split_ifs <;> first | contradiction | omega | rw [hdiv]

/-- Scaled full-step Caputo quadrature weight `θ_{m/2 + 1/2}^{n + 1 + α}`. -/
def thetaWeightFull (k α β : ℝ) (n m : ℕ) : ℝ :=
  k ^ (1 - β) / Real.Gamma (2 - β) * caputoCoeffFull α β n m

lemma thetaWeightFull_def (k α β : ℝ) (n m : ℕ) :
    thetaWeightFull k α β n m = k ^ (1 - β) / Real.Gamma (2 - β) * caputoCoeffFull α β n m := by
  rfl

/-- Scaled repaired half-step Caputo quadrature weight `θ_{m/2 + 1/2}^{n + 1/2 + α}`. -/
def thetaWeightHalfRepaired (k α β : ℝ) (n m : ℕ) : ℝ :=
  k ^ (1 - β) / Real.Gamma (2 - β) * caputoCoeffHalfRepaired α β n m

lemma thetaWeightHalfRepaired_def (k α β : ℝ) (n m : ℕ) : thetaWeightHalfRepaired k α β n m =
    k ^ (1 - β) / Real.Gamma (2 - β) * caputoCoeffHalfRepaired α β n m := by rfl

/-- Verbatim printed scaled half-step Caputo quadrature weight. -/
def thetaWeightHalfPaper (k α β : ℝ) (n m : ℕ) : ℝ :=
  k ^ (1 - β) / Real.Gamma (2 - β) * caputoCoeffHalfPaper α β n m

lemma thetaWeightHalfPaper_def (k α β : ℝ) (n m : ℕ) : thetaWeightHalfPaper k α β n m =
    k ^ (1 - β) / Real.Gamma (2 - β) * caputoCoeffHalfPaper α β n m := by rfl

/-- Initial `t_α` scaled quadrature weight `θ_0^α = k^{1 - β} / Γ(2 - β) * ((1 / 2) * α^{-β})`. -/
def thetaWeightInitAlpha (k α β : ℝ) : ℝ :=
  k ^ (1 - β) / Real.Gamma (2 - β) * ((1 / 2) * α ^ (-β))

lemma thetaWeightInitAlpha_def (k α β : ℝ) : thetaWeightInitAlpha k α β =
    k ^ (1 - β) / Real.Gamma (2 - β) * ((1 / 2) * α ^ (-β)) := by rfl

lemma thetaWeightHalfRepaired_last_eq_thetaWeightFull_last (k α β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    thetaWeightHalfRepaired k α β n (2 * n) = thetaWeightFull k α β n (2 * n + 1) := by
  rw [thetaWeightHalfRepaired_def, thetaWeightFull_def,
    caputoCoeffHalfRepaired_last_eq_caputoCoeffFull_last α β hn]

/-- Extended first-step quadrature sequence `\hat{θ}_{m/2 + 1/2}^{n + α}` for `n ≥ 1`, duplicating
the top coefficient `θ_n^{n + α}` at `m = 2n`. -/
def thetaHatStep1 (k α β : ℝ) (n m : ℕ) : ℝ :=
  if m < 2 * n then thetaWeightFull k α β (n - 1) m
  else if m = 2 * n then thetaWeightFull k α β (n - 1) (2 * n - 1)
  else 0

lemma thetaHatStep1_def (k α β : ℝ) (n m : ℕ) :
    thetaHatStep1 k α β n m =
      if m < 2 * n then thetaWeightFull k α β (n - 1) m
      else if m = 2 * n then thetaWeightFull k α β (n - 1) (2 * n - 1)
      else 0 := by rfl

lemma thetaHatStep1_of_lt (k α β : ℝ) {n m : ℕ} (hm : m < 2 * n) :
    thetaHatStep1 k α β n m = thetaWeightFull k α β (n - 1) m := by
  rw [thetaHatStep1_def]; simp [hm]

@[simp] lemma thetaHatStep1_last (k α β : ℝ) (n : ℕ) :
    thetaHatStep1 k α β n (2 * n) = thetaWeightFull k α β (n - 1) (2 * n - 1) := by
  rw [thetaHatStep1_def]; simp

/-- Extended second-step quadrature sequence `\hat{θ}_{m/2 + 1/2}^{n + 1/2 + α}`, duplicating the
top coefficient `θ_{n + 1/2}^{n + 1/2 + α}` at `m = 2n + 1`. -/
def thetaHatStep2 (k α β : ℝ) (n m : ℕ) : ℝ :=
  if m ≤ 2 * n then thetaWeightHalfRepaired k α β n m
  else if m = 2 * n + 1 then thetaWeightHalfRepaired k α β n (2 * n)
  else 0

lemma thetaHatStep2_def (k α β : ℝ) (n m : ℕ) :
    thetaHatStep2 k α β n m =
      if m ≤ 2 * n then thetaWeightHalfRepaired k α β n m
      else if m = 2 * n + 1 then thetaWeightHalfRepaired k α β n (2 * n)
      else 0 := by rfl

lemma thetaHatStep2_of_le (k α β : ℝ) {n m : ℕ} (hm : m ≤ 2 * n) :
    thetaHatStep2 k α β n m = thetaWeightHalfRepaired k α β n m := by
  rw [thetaHatStep2_def]; simp [hm]

@[simp] lemma thetaHatStep2_last (k α β : ℝ) (n : ℕ) :
    thetaHatStep2 k α β n (2 * n + 1) = thetaWeightHalfRepaired k α β n (2 * n) := by
  rw [thetaHatStep2_def]; split_ifs <;> first | rfl | omega

/-- Full-step discrete Caputo operator `cΔ_{0t}^β u^{n+1+α}`. -/
def discreteCaputoFull (k α β : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (2 * n + 2), thetaWeightFull k α β n m * ((u (m + 1) - u m) / (k / 2))

lemma discreteCaputoFull_def (k α β : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    discreteCaputoFull k α β u n = ∑ m ∈ Finset.range (2 * n + 2),
      thetaWeightFull k α β n m * ((u (m + 1) - u m) / (k / 2)) := by rfl

/-- Repaired half-step discrete Caputo operator `cΔ_{0t}^β u^{n+1/2+α}`. -/
def discreteCaputoHalfRepaired (k α β : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (2 * n + 1), thetaWeightHalfRepaired k α β n m * ((u (m + 1) - u m) / (k / 2))

lemma discreteCaputoHalfRepaired_def (k α β : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    discreteCaputoHalfRepaired k α β u n = ∑ m ∈ Finset.range (2 * n + 1),
      thetaWeightHalfRepaired k α β n m * ((u (m + 1) - u m) / (k / 2)) := by rfl

/-- Verbatim printed half-step discrete Caputo operator `cΔ_{0t}^β u^{n+1/2+α}`. -/
def discreteCaputoHalfPaper (k α β : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (2 * n + 1), thetaWeightHalfPaper k α β n m * ((u (m + 1) - u m) / (k / 2))

lemma discreteCaputoHalfPaper_def (k α β : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    discreteCaputoHalfPaper k α β u n = ∑ m ∈ Finset.range (2 * n + 1),
      thetaWeightHalfPaper k α β n m * ((u (m + 1) - u m) / (k / 2)) := by rfl

/-- Initial `t_α` discrete Caputo operator `cΔ_{0t}^β u^α = θ_0^α δ_t^α u^0`. -/
def discreteCaputoInitAlpha (k α β u₀ uα : ℝ) : ℝ :=
  thetaWeightInitAlpha k α β * initAlphaTimeDiff k u₀ uα

lemma discreteCaputoInitAlpha_def (k α β u₀ uα : ℝ) :
    discreteCaputoInitAlpha k α β u₀ uα =
      thetaWeightInitAlpha k α β * initAlphaTimeDiff k u₀ uα := by rfl

lemma thetaWeightFull_eq_inv_mul {β : ℝ} (hβ : β ≠ 1) (k α : ℝ) (n m : ℕ) :
    k ^ (1 - β) * (1 - β)⁻¹ * (Real.Gamma (1 - β))⁻¹ * caputoCoeffFull α β n m =
      thetaWeightFull k α β n m := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [thetaWeightFull_def, show 2 - β = (1 - β) + 1 by ring, Real.Gamma_add_one h1β]
  field_simp [h1β]

lemma discreteCaputoFull_sub (k α β : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    discreteCaputoFull k α β (u - v) n =
      discreteCaputoFull k α β u n - discreteCaputoFull k α β v n := by
  simp only [discreteCaputoFull_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma discreteCaputoHalfRepaired_sub (k α β : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    discreteCaputoHalfRepaired k α β (u - v) n =
      discreteCaputoHalfRepaired k α β u n - discreteCaputoHalfRepaired k α β v n := by
  simp only [discreteCaputoHalfRepaired_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] lemma discreteCaputoFull_const (k α β c : ℝ) (n : ℕ) :
    discreteCaputoFull k α β (fun _ ↦ c) n = 0 := by
  simp [discreteCaputoFull_def]

@[simp] lemma discreteCaputoHalfRepaired_const (k α β c : ℝ) (n : ℕ) :
    discreteCaputoHalfRepaired k α β (fun _ ↦ c) n = 0 := by
  simp [discreteCaputoHalfRepaired_def]

/-! ### 2. Half-Step Quadrature Weight Discrepancy Counterexamples -/

/-- Discrepancy witness: the printed `n = 0` weight `(1 / 2) * α ^ (-β)` differs from
`(1 / 2 + α) ^ (1 - β)` at `α = 1 / 4`, `β = 1 / 2`. -/
theorem caputoCoeffHalfPaper_zero_zero_ne :
    caputoCoeffHalfPaper (1 / 4) (1 / 2) 0 0 ≠ caputoCoeffHalfRepaired (1 / 4) (1 / 2) 0 0 := by
  rw [caputoCoeffHalfPaper_zero_zero, caputoCoeffHalfRepaired_zero_zero,
    show (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
      norm_num]
  intro heq
  have hsq : ((1 : ℝ) / 2 * 2) ^ 2 = ((1 / 2 + 1 / 4 : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 := by rw [heq]
  nth_rw 2 [← Real.rpow_natCast _ 2] at hsq
  rw [← Real.rpow_mul (by norm_num)] at hsq; norm_num at hsq

/-- Discrepancy witness: the verbatim parity branches in `caputoCoeffHalfPaper` fail the
telescoping sum `(2 + 1 / 2 + α)^{1 - β}` at `n = 2`, `α = 1 / 4`, `β = 1 / 2`. -/
theorem caputoCoeffHalfPaper_sum_two_ne :
    ∑ m ∈ Finset.range 5, caputoCoeffHalfPaper (1 / 4) (1 / 2) 2 m ≠
      ((2 : ℝ) + 1 / 2 + 1 / 4) ^ (1 - (1 / 2 : ℝ)) := by
  have hrep := caputoCoeffHalfRepaired_sum_eq (1 / 4) (1 / 2) 2
  rw [show 2 * 2 + 1 = 5 by norm_num] at hrep; push_cast at hrep
  have hdiff : ∑ m ∈ Finset.range 5, caputoCoeffHalfPaper (1 / 4) (1 / 2) 2 m -
      ∑ m ∈ Finset.range 5, caputoCoeffHalfRepaired (1 / 4) (1 / 2) 2 m =
      caputoTF (9 / 4) (1 / 2) + caputoTF (5 / 4) (1 / 2) - caputoTD (9 / 4) (1 / 2) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      caputoCoeffHalfPaper, caputoCoeffHalfRepaired]; norm_num; ring
  have hpow1 : ∀ a b : ℝ, 0 < a → 0 ≤ b → a = b * b → a ^ (1 - (1 / 2 : ℝ)) = b ∧
      a ^ (2 - (1 / 2 : ℝ)) = a * b := fun a b ha hb heq ↦ by
    have hs : a ^ (1 - (1 / 2 : ℝ)) = b := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_eq_iff_mul_self_eq ha.le hb).mpr heq
    exact ⟨hs, by rw [show (2 : ℝ) - 1 / 2 = 1 + (1 - 1 / 2) by norm_num,
      Real.rpow_add ha, Real.rpow_one, hs]⟩
  have hval : caputoTF (9 / 4) (1 / 2) + caputoTF (5 / 4) (1 / 2) - caputoTD (9 / 4) (1 / 2) =
      4 / 3 - Real.sqrt (5 / 4) := by
    rw [caputoTF_def, caputoTF_def, caputoTD_def]
    obtain ⟨h94, h94'⟩ := hpow1 (9 / 4) (3 / 2) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h14, h14'⟩ := hpow1 (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h54, h54'⟩ := hpow1 (5 / 4) (Real.sqrt (5 / 4)) (by norm_num) (Real.sqrt_nonneg _)
      (Real.mul_self_sqrt (by norm_num)).symm
    rw [show (9 / 4 : ℝ) - 1 = 5 / 4 by norm_num, show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num,
      h94, h94', h14, h14', h54, h54']; ring
  intro heq; rw [← hrep] at heq
  have hsq : Real.sqrt (5 / 4 : ℝ) ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt (5 / 4 : ℝ) := Real.sqrt_nonneg _; nlinarith

end CaputoWeightsAndOperators

end

end Papers.arxiv_2205_05077
