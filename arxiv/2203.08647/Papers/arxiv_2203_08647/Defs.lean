module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. Alameda, Caroline Bang, Zachary
   Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel, "Cutoff in the
   Bernoulli-Laplace model with $O(n)$ swaps", arXiv:2203.08647,
   https://arxiv.org/abs/2203.08647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MixingCutoff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Basic Structure of the $(n,k)$-Bernoulli–Laplace Model

This module defines the $(n, k)$-Bernoulli–Laplace Markov chain on the state space
$\mathcal{X}_n = \{0, 1, \dots, n\}$ (`Fin (n + 1)`), its hypergeometric stationary distribution
$\pi_n$, its total-variation discrepancy $d^{(n)}(t)$ and mixing time
$t_{\mathrm{mix}}^{(n)}(\varepsilon)$, the swap-rate asymptotic hypothesis (`BLSwapAssump`), the
cutoff and window scales $t_n$ and $s_n$, and the dual Hahn polynomial functions $f_1, f_2, f_3$.

## Main declarations

* `Papers.arxiv_2203_08647.blStepProb`, `Papers.arxiv_2203_08647.blMatrix`: one-step transition
  probabilities and transition matrix of the $(n, k)$-Bernoulli–Laplace chain on `Fin (n + 1)`.
* `Papers.arxiv_2203_08647.blStationary`: the hypergeometric stationary distribution $\pi_n$.
* `Papers.arxiv_2203_08647.isStochasticMatrix_blMatrix`,
  `Papers.arxiv_2203_08647.isProbDist_blStationary`,
  `Papers.arxiv_2203_08647.isReversibleMeasure_blMatrix`,
  `Papers.arxiv_2203_08647.isStationaryMeasure_blMatrix`: row-stochasticity, probability mass
  normalization, detailed balance, and stationarity.
* `Papers.arxiv_2203_08647.blTvDist`, `Papers.arxiv_2203_08647.blMixingTime`: worst-case
  total variation distance $d^{(n)}(t)$ and $\varepsilon$-mixing time
  $t_{\mathrm{mix}}^{(n)}(\varepsilon)$.
* `Papers.arxiv_2203_08647.BLSwapAssump`, `Papers.arxiv_2203_08647.blSwapAssump_witness`:
  the $O(n)$ swap asymptotic hypothesis (`(c0)`–`(c2)`) and an explicit witness $k(n) = \lfloor n/4
  \rfloor$, $\lambda = 1/4$.
* `Papers.arxiv_2203_08647.blWindowScale`, `Papers.arxiv_2203_08647.blCutoffTime`: the scales
  $s_n = \lambda^{-1} \log \log n$ and $t_n = \frac{\log n}{2 |\log(1 - 2\lambda)|}$.
* `Papers.arxiv_2203_08647.blEigen1`, `Papers.arxiv_2203_08647.blEigen2`,
  `Papers.arxiv_2203_08647.blEigen3`: the auxiliary functions $f_1, f_2, f_3$ and bounds.

## Source correspondence

`mixing_penultimate.tex` (`arXiv:2203.08647`):
* Section 1.1:
  `blStepProb`, `blMatrix`, `blStationary`, `isStochasticMatrix_blMatrix`,
  `isProbDist_blStationary`, `isReversibleMeasure_blMatrix`, `isStationaryMeasure_blMatrix`,
  `blTvDist`, `blMixingTime`.
* Section 1.2: `BLSwapAssump`, `blSwapAssump_witness`,
  `blWindowScale`, `blCutoffTime`.
* Section 3.1: `blEigen1`, `blEigen2`, `blEigen3`,
  `abs_blEigen1_le_one`, `blEigen1_sq_eq`, `blEigen2_mem_Icc`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2203_08647

/-! ### 1. Transition Probabilities and Stationary Distribution -/

/-- One-step transition probability $p_1(x, y)$ of the $(n, k)$-Bernoulli–Laplace chain on
$\{0, \dots, n\}$: when $k \le n$, $H_0 \sim \mathrm{Hyper}(n, x, k)$ red balls leave the left urn
and $H_1 \sim \mathrm{Hyper}(n, n - x, k)$ red balls enter from the right urn, giving
$y = x - H_0 + H_1$. For $n < k$ it defaults to the identity transition so the matrix remains
row-stochastic for all $(n, k) \in \mathbb{N}^2$. -/
noncomputable def blStepProb (n k : ℕ) (x y : Fin (n + 1)) : ℝ :=
  if k ≤ n then
    ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
      if (x : ℕ) + j = (y : ℕ) + i then
        (hypergeometricWeight n x k i).toReal *
          (hypergeometricWeight n (n - x) k j).toReal
      else 0
  else if x = y then 1 else 0

/-- Unfolding formula for `blStepProb`. -/
theorem blStepProb_def (n k : ℕ) (x y : Fin (n + 1)) :
    blStepProb n k x y =
      if k ≤ n then
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          if (x : ℕ) + j = (y : ℕ) + i then
            (hypergeometricWeight n x k i).toReal *
              (hypergeometricWeight n (n - x) k j).toReal
          else 0
      else if x = y then 1 else 0 := rfl

/-- Unfolding formula for `blStepProb` when $k \le n$. -/
theorem blStepProb_of_le {n k : ℕ} (hk : k ≤ n) (x y : Fin (n + 1)) :
    blStepProb n k x y =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        if (x : ℕ) + j = (y : ℕ) + i then
          (hypergeometricWeight n x k i).toReal *
            (hypergeometricWeight n (n - x) k j).toReal
        else 0 := by
  simp [blStepProb, hk]

/-- One-step transition matrix $P_{n,k}$ of the $(n, k)$-Bernoulli–Laplace Markov chain on
`Fin (n + 1)`. -/
noncomputable def blMatrix (n k : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (blStepProb n k)

/-- Unfolding formula for entries of `blMatrix`. -/
@[simp, grind =]
theorem blMatrix_apply (n k : ℕ) (x y : Fin (n + 1)) :
    blMatrix n k x y = blStepProb n k x y := rfl

/-- Every entry of `blStepProb` is nonnegative. -/
theorem blStepProb_nonneg (n k : ℕ) (x y : Fin (n + 1)) : 0 ≤ blStepProb n k x y := by
  rw [blStepProb]
  split_ifs with hk hxy
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> positivity
  · norm_num
  · norm_num

private lemma blStepProb_support_mem {n k i j : ℕ} {x : Fin (n + 1)}
    (hi : hypergeometricWeight n x k i ≠ 0)
    (hj : hypergeometricWeight n (n - x) k j ≠ 0) :
    (x : ℕ) - i + j ≤ n ∧ (x : ℕ) + j = ((x : ℕ) - i + j) + i := by
  obtain ⟨hix, _, hki⟩ := (hypergeometricWeight_ne_zero_iff n x k i).mp hi
  obtain ⟨hjnx, _, hkj⟩ := (hypergeometricWeight_ne_zero_iff n (n - x) k j).mp hj
  have hxle : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.2
  omega

/-- Row sums of `blStepProb` equal $1$. -/
theorem sum_blStepProb (n k : ℕ) (x : Fin (n + 1)) :
    ∑ y : Fin (n + 1), blStepProb n k x y = 1 := by
  classical
  by_cases hk : k ≤ n
  · have hxle : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.2
    simp only [blStepProb_of_le hk]
    rw [Finset.sum_comm]
    have hinner :
        ∀ i ∈ Finset.range (k + 1),
          (∑ y : Fin (n + 1), ∑ j ∈ Finset.range (k + 1),
            if (x : ℕ) + j = (y : ℕ) + i then
              (hypergeometricWeight n x k i).toReal *
                (hypergeometricWeight n (n - x) k j).toReal
            else 0) =
          ∑ j ∈ Finset.range (k + 1),
            (hypergeometricWeight n x k i).toReal *
              (hypergeometricWeight n (n - x) k j).toReal := by
      intro i _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hsupp :
          hypergeometricWeight n x k i ≠ 0 ∧ hypergeometricWeight n (n - x) k j ≠ 0
      · obtain ⟨hbound, heq⟩ := blStepProb_support_mem hsupp.1 hsupp.2
        let y₀ : Fin (n + 1) := ⟨(x : ℕ) - i + j, Nat.lt_succ_of_le hbound⟩
        rw [Finset.sum_eq_single y₀]
        · simp [y₀, heq]
        · intro y _ hyne
          have hne : (x : ℕ) + j ≠ (y : ℕ) + i := by
            intro h
            apply hyne
            ext
            dsimp [y₀]
            omega
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ y₀) hmem
      · rw [not_and_or, not_ne_iff, not_ne_iff] at hsupp
        have hzero :
            (hypergeometricWeight n x k i).toReal *
              (hypergeometricWeight n (n - x) k j).toReal = 0 := by
          rcases hsupp with hi0 | hj0
          · simp [hi0]
          · simp [hj0]
        simp [hzero]
    rw [Finset.sum_congr rfl hinner]
    have hsum1 :
        ∑ i ∈ Finset.range (k + 1), (hypergeometricWeight n x k i).toReal = 1 := by
      have h := congrArg ENNReal.toReal (sum_hypergeometricWeight hxle hk)
      rw [ENNReal.toReal_sum (fun i _ ↦ hypergeometricWeight_ne_top n x k i hk),
        ENNReal.toReal_one] at h
      exact h
    have hsum2 :
        ∑ j ∈ Finset.range (k + 1), (hypergeometricWeight n (n - x) k j).toReal = 1 := by
      have h := congrArg ENNReal.toReal
        (sum_hypergeometricWeight (Nat.sub_le n x) hk)
      rw [ENNReal.toReal_sum (fun j _ ↦ hypergeometricWeight_ne_top n (n - x) k j hk),
        ENNReal.toReal_one] at h
      exact h
    simp_rw [← Finset.mul_sum, hsum2, mul_one, hsum1]
  · simp [blStepProb, hk]

/-- The $(n, k)$-Bernoulli–Laplace transition matrix `blMatrix n k` is row-stochastic. -/
theorem isStochasticMatrix_blMatrix (n k : ℕ) : IsStochasticMatrix (blMatrix n k) :=
  (isStochasticMatrix_iff _).mpr ⟨blStepProb_nonneg n k, sum_blStepProb n k⟩

/-- The hypergeometric stationary distribution $\pi_n(x) =
\binom{n}{x}\binom{n}{n-x} / \binom{2n}{n}$ on `Fin (n + 1)`. -/
noncomputable def blStationary (n : ℕ) (x : Fin (n + 1)) : ℝ :=
  (hypergeometricWeight (2 * n) n n x).toReal

/-- Unfolding formula for `blStationary`. -/
theorem blStationary_def (n : ℕ) (x : Fin (n + 1)) :
    blStationary n x = (hypergeometricWeight (2 * n) n n x).toReal := rfl

/-- Explicit binomial-coefficient formula for `blStationary`. -/
theorem blStationary_eq_choose (n : ℕ) (x : Fin (n + 1)) :
    blStationary n x =
      ((n.choose (x : ℕ) : ℝ) * (n.choose (n - (x : ℕ)) : ℝ)) /
        ((2 * n).choose n : ℝ) := by
  have hx : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.2
  rw [blStationary_def, hypergeometricWeight_of_le hx, ENNReal.toReal_div, ENNReal.toReal_mul,
    show 2 * n - n = n by omega]
  norm_cast

/-- The stationary weights `blStationary n` form a probability distribution on `Fin (n + 1)`. -/
theorem isProbDist_blStationary (n : ℕ) : IsProbDist (blStationary n) := by
  refine ⟨fun x ↦ ENNReal.toReal_nonneg, ?_⟩
  have hsum := congrArg ENNReal.toReal
    (sum_hypergeometricWeight (N := 2 * n) (K := n) (n := n) (by omega) (by omega))
  rw [ENNReal.toReal_sum (fun i _ ↦ hypergeometricWeight_ne_top (2 * n) n n i (by omega)),
    ENNReal.toReal_one] at hsum
  change ∑ x : Fin (n + 1), (hypergeometricWeight (2 * n) n n x).toReal = 1
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ (hypergeometricWeight (2 * n) n n a).toReal)]
  exact hsum

private lemma choose_mul_choose_mul_choose_eq {n k i j xv yv : ℕ}
    (hik : i ≤ k) (hjk : j ≤ k) (hx : xv ≤ n) (hy : yv ≤ n)
    (hix : i ≤ xv) (hki : k - i ≤ n - xv)
    (hjnx : j ≤ n - xv) (hkj : k - j ≤ xv) (hxy : xv + j = yv + i) :
    n.choose xv * (xv.choose i * (n - xv).choose (k - i)) *
      (n.choose (n - xv) * ((n - xv).choose j * xv.choose (k - j))) =
    n.choose yv * (yv.choose j * (n - yv).choose (k - j)) *
      (n.choose (n - yv) * ((n - yv).choose i * yv.choose (k - i))) := by
  have h1 : n.choose xv * (xv.choose i * (n - xv).choose (k - i)) *
      (i.factorial * (xv - i).factorial * ((k - i).factorial *
        (n - xv - (k - i)).factorial)) = n.factorial := by
    have ha := Nat.choose_mul_factorial_mul_factorial hx
    have hb := Nat.choose_mul_factorial_mul_factorial hix
    have hc := Nat.choose_mul_factorial_mul_factorial hki
    calc n.choose xv * (xv.choose i * (n - xv).choose (k - i)) *
          (i.factorial * (xv - i).factorial * ((k - i).factorial *
            (n - xv - (k - i)).factorial))
        = n.choose xv * ((xv.choose i * i.factorial * (xv - i).factorial) *
            ((n - xv).choose (k - i) * (k - i).factorial *
              (n - xv - (k - i)).factorial)) := by ring
      _ = n.choose xv * (xv.factorial * (n - xv).factorial) := by rw [hb, hc]
      _ = n.choose xv * xv.factorial * (n - xv).factorial := by ring
      _ = n.factorial := ha
  have h2 : n.choose (n - xv) * ((n - xv).choose j * xv.choose (k - j)) *
      (j.factorial * (n - xv - j).factorial * ((k - j).factorial *
        (xv - (k - j)).factorial)) = n.factorial := by
    have ha := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n xv)
    have hb := Nat.choose_mul_factorial_mul_factorial hjnx
    have hc := Nat.choose_mul_factorial_mul_factorial hkj
    rw [Nat.sub_sub_self hx] at ha
    calc n.choose (n - xv) * ((n - xv).choose j * xv.choose (k - j)) *
          (j.factorial * (n - xv - j).factorial * ((k - j).factorial *
            (xv - (k - j)).factorial))
        = n.choose (n - xv) *
            (((n - xv).choose j * j.factorial * (n - xv - j).factorial) *
              (xv.choose (k - j) * (k - j).factorial *
                (xv - (k - j)).factorial)) := by ring
      _ = n.choose (n - xv) * ((n - xv).factorial * xv.factorial) := by rw [hb, hc]
      _ = n.choose (n - xv) * (n - xv).factorial * xv.factorial := by ring
      _ = n.factorial := ha
  have hjy : j ≤ yv := by omega
  have hkj' : k - j ≤ n - yv := by omega
  have hiny : i ≤ n - yv := by omega
  have hki' : k - i ≤ yv := by omega
  have h3 : n.choose yv * (yv.choose j * (n - yv).choose (k - j)) *
      (j.factorial * (yv - j).factorial * ((k - j).factorial *
        (n - yv - (k - j)).factorial)) = n.factorial := by
    have ha := Nat.choose_mul_factorial_mul_factorial hy
    have hb := Nat.choose_mul_factorial_mul_factorial hjy
    have hc := Nat.choose_mul_factorial_mul_factorial hkj'
    calc n.choose yv * (yv.choose j * (n - yv).choose (k - j)) *
          (j.factorial * (yv - j).factorial * ((k - j).factorial *
            (n - yv - (k - j)).factorial))
        = n.choose yv * ((yv.choose j * j.factorial * (yv - j).factorial) *
            ((n - yv).choose (k - j) * (k - j).factorial *
              (n - yv - (k - j)).factorial)) := by ring
      _ = n.choose yv * (yv.factorial * (n - yv).factorial) := by rw [hb, hc]
      _ = n.choose yv * yv.factorial * (n - yv).factorial := by ring
      _ = n.factorial := ha
  have h4 : n.choose (n - yv) * ((n - yv).choose i * yv.choose (k - i)) *
      (i.factorial * (n - yv - i).factorial * ((k - i).factorial *
        (yv - (k - i)).factorial)) = n.factorial := by
    have ha := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n yv)
    have hb := Nat.choose_mul_factorial_mul_factorial hiny
    have hc := Nat.choose_mul_factorial_mul_factorial hki'
    rw [Nat.sub_sub_self hy] at ha
    calc n.choose (n - yv) * ((n - yv).choose i * yv.choose (k - i)) *
          (i.factorial * (n - yv - i).factorial * ((k - i).factorial *
            (yv - (k - i)).factorial))
        = n.choose (n - yv) *
            (((n - yv).choose i * i.factorial * (n - yv - i).factorial) *
              (yv.choose (k - i) * (k - i).factorial *
                (yv - (k - i)).factorial)) := by ring
      _ = n.choose (n - yv) * ((n - yv).factorial * yv.factorial) := by rw [hb, hc]
      _ = n.choose (n - yv) * (n - yv).factorial * yv.factorial := by ring
      _ = n.factorial := ha
  have hid1 : xv - i = yv - j := by omega
  have hid2 : n - xv - (k - i) = n - yv - (k - j) := by omega
  have hid3 : n - xv - j = n - yv - i := by omega
  have hid4 : xv - (k - j) = yv - (k - i) := by omega
  have hfac_eq :
      (i.factorial * (xv - i).factorial * ((k - i).factorial *
        (n - xv - (k - i)).factorial)) *
      (j.factorial * (n - xv - j).factorial * ((k - j).factorial *
        (xv - (k - j)).factorial)) =
      (j.factorial * (yv - j).factorial * ((k - j).factorial *
        (n - yv - (k - j)).factorial)) *
      (i.factorial * (n - yv - i).factorial * ((k - i).factorial *
        (yv - (k - i)).factorial)) := by
    rw [hid1, hid2, hid3, hid4]; ring
  have hfac_pos :
      0 < (i.factorial * (xv - i).factorial * ((k - i).factorial *
        (n - xv - (k - i)).factorial)) *
      (j.factorial * (n - xv - j).factorial * ((k - j).factorial *
        (xv - (k - j)).factorial)) := by
    positivity
  have hprod1 :
      (n.choose xv * (xv.choose i * (n - xv).choose (k - i)) *
        (n.choose (n - xv) * ((n - xv).choose j * xv.choose (k - j)))) *
      ((i.factorial * (xv - i).factorial * ((k - i).factorial *
          (n - xv - (k - i)).factorial)) *
        (j.factorial * (n - xv - j).factorial * ((k - j).factorial *
          (xv - (k - j)).factorial))) =
      n.factorial * n.factorial := by
    calc _ = (n.choose xv * (xv.choose i * (n - xv).choose (k - i)) *
            (i.factorial * (xv - i).factorial * ((k - i).factorial *
              (n - xv - (k - i)).factorial))) *
          (n.choose (n - xv) * ((n - xv).choose j * xv.choose (k - j)) *
            (j.factorial * (n - xv - j).factorial * ((k - j).factorial *
              (xv - (k - j)).factorial))) := by ring
      _ = n.factorial * n.factorial := by rw [h1, h2]
  have hprod2 :
      (n.choose yv * (yv.choose j * (n - yv).choose (k - j)) *
        (n.choose (n - yv) * ((n - yv).choose i * yv.choose (k - i)))) *
      ((j.factorial * (yv - j).factorial * ((k - j).factorial *
          (n - yv - (k - j)).factorial)) *
        (i.factorial * (n - yv - i).factorial * ((k - i).factorial *
          (yv - (k - i)).factorial))) =
      n.factorial * n.factorial := by
    calc _ = (n.choose yv * (yv.choose j * (n - yv).choose (k - j)) *
            (j.factorial * (yv - j).factorial * ((k - j).factorial *
              (n - yv - (k - j)).factorial))) *
          (n.choose (n - yv) * ((n - yv).choose i * yv.choose (k - i)) *
            (i.factorial * (n - yv - i).factorial * ((k - i).factorial *
              (yv - (k - i)).factorial))) := by ring
      _ = n.factorial * n.factorial := by rw [h3, h4]
  rw [← hfac_eq] at hprod2
  exact Nat.eq_of_mul_eq_mul_right hfac_pos (hprod1.trans hprod2.symm)

/-- The $(n, k)$-Bernoulli–Laplace chain is reversible with respect to `blStationary n`. -/
theorem isReversibleMeasure_blMatrix (n k : ℕ) :
    IsReversibleMeasure (blMatrix n k) (blStationary n) := by
  intro x y
  by_cases hk : k ≤ n
  · have hx : (x : ℕ) ≤ n := Nat.lt_succ_iff.mp x.2
    have hy : (y : ℕ) ≤ n := Nat.lt_succ_iff.mp y.2
    simp only [blMatrix_apply, blStepProb_of_le hk, blStationary_eq_choose]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
    have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
    by_cases hxy : (x : ℕ) + j = (y : ℕ) + i
    · have hyx : (y : ℕ) + i = (x : ℕ) + j := hxy.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h), ite_eq_left_iff.mpr (fun h ↦ absurd hyx h)]
      rw [hypergeometricWeight_of_le hik, hypergeometricWeight_of_le hjk,
        hypergeometricWeight_of_le hjk, hypergeometricWeight_of_le hik,
        Nat.sub_sub_self hx, Nat.sub_sub_self hy]
      simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      by_cases hsupp : i ≤ (x : ℕ) ∧ k - i ≤ n - (x : ℕ) ∧ j ≤ n - (x : ℕ) ∧ k - j ≤ (x : ℕ)
      · obtain ⟨hix, hki, hjnx, hkj⟩ := hsupp
        have h2n : (((2 * n).choose n : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast Nat.choose_ne_zero (show n ≤ 2 * n by omega)
        have hnk : ((n.choose k : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast Nat.choose_ne_zero hk
        field_simp [h2n, hnk]
        have hchoose :
            ((n.choose (x : ℕ) * ((x : ℕ).choose i * (n - (x : ℕ)).choose (k - i)) *
              (n.choose (n - (x : ℕ)) * ((n - (x : ℕ)).choose j * (x : ℕ).choose (k - j))) : ℕ) :
              ℝ) =
            ((n.choose (y : ℕ) * ((y : ℕ).choose j * (n - (y : ℕ)).choose (k - j)) *
              (n.choose (n - (y : ℕ)) * ((n - (y : ℕ)).choose i * (y : ℕ).choose (k - i))) : ℕ) :
              ℝ) := by
          exact_mod_cast choose_mul_choose_mul_choose_eq hik hjk hx hy hix hki hjnx hkj hxy
        push_cast at hchoose
        linear_combination hchoose
      · have hyx_supp :
            ¬ (j ≤ (y : ℕ) ∧ k - j ≤ n - (y : ℕ) ∧ i ≤ n - (y : ℕ) ∧ k - i ≤ (y : ℕ)) := by
          omega
        have hlhs0 :
            (((x : ℕ).choose i : ℕ) : ℝ) * (((n - (x : ℕ)).choose (k - i) : ℕ) : ℝ) *
              (((n - (x : ℕ)).choose j : ℕ) : ℝ) * (((x : ℕ).choose (k - j) : ℕ) : ℝ) = 0 := by
          simp only [not_and_or, not_le] at hsupp
          rcases hsupp with h1 | h2 | h3 | h4
          · rw [Nat.choose_eq_zero_of_lt h1, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
          · rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
          · rw [Nat.choose_eq_zero_of_lt h3, Nat.cast_zero, mul_zero, zero_mul]
          · rw [Nat.choose_eq_zero_of_lt h4, Nat.cast_zero, mul_zero]
        have hrhs0 :
            (((y : ℕ).choose j : ℕ) : ℝ) * (((n - (y : ℕ)).choose (k - j) : ℕ) : ℝ) *
              (((n - (y : ℕ)).choose i : ℕ) : ℝ) * (((y : ℕ).choose (k - i) : ℕ) : ℝ) = 0 := by
          simp only [not_and_or, not_le] at hyx_supp
          rcases hyx_supp with h1 | h2 | h3 | h4
          · rw [Nat.choose_eq_zero_of_lt h1, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
          · rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
          · rw [Nat.choose_eq_zero_of_lt h3, Nat.cast_zero, mul_zero, zero_mul]
          · rw [Nat.choose_eq_zero_of_lt h4, Nat.cast_zero, mul_zero]
        calc _ = ((n.choose (x : ℕ) : ℝ) * (n.choose (n - (x : ℕ)) : ℝ) *
                ((((x : ℕ).choose i : ℕ) : ℝ) * (((n - (x : ℕ)).choose (k - i) : ℕ) : ℝ) *
                  (((n - (x : ℕ)).choose j : ℕ) : ℝ) *
                  (((x : ℕ).choose (k - j) : ℕ) : ℝ))) /
              (((2 * n).choose n : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) /
              ((n.choose k : ℕ) : ℝ) := by ring
          _ = 0 := by rw [hlhs0]; ring
          _ = ((n.choose (y : ℕ) : ℝ) * (n.choose (n - (y : ℕ)) : ℝ) *
                ((((y : ℕ).choose j : ℕ) : ℝ) * (((n - (y : ℕ)).choose (k - j) : ℕ) : ℝ) *
                  (((n - (y : ℕ)).choose i : ℕ) : ℝ) *
                  (((y : ℕ).choose (k - i) : ℕ) : ℝ))) /
              (((2 * n).choose n : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) /
              ((n.choose k : ℕ) : ℝ) := by rw [hrhs0]; ring
          _ = _ := by ring
    · rw [ite_eq_right (fun h ↦ absurd h hxy), ite_eq_right (fun h ↦ absurd h (Ne.symm hxy)),
        mul_zero, mul_zero]
  · by_cases hxy : x = y
    · subst hxy; rfl
    · simp [blMatrix_apply, blStepProb, hk, hxy, Ne.symm hxy]

/-- `blStationary n` is a stationary distribution of `blMatrix n k`. -/
theorem isStationaryMeasure_blMatrix (n k : ℕ) :
    IsStationaryMeasure (blMatrix n k) (blStationary n) :=
  (isReversibleMeasure_blMatrix n k).isStationaryMeasure (isStochasticMatrix_blMatrix n k)

/-! ### 2. Total Variation Distance, Mixing Time, Swap Assumptions, and Time Scales -/

/-- Worst-case total variation distance $d^{(n)}(t) = \max_{x \in \mathcal{X}_n}
\|P_t(x, \cdot) - \pi_n(\cdot)\|_{\mathrm{TV}}$. -/
noncomputable def blTvDist (n k t : ℕ) : ℝ :=
  (blMatrix n k).maxTvDist (blStationary n) t

/-- Unfolding formula for `blTvDist`. -/
theorem blTvDist_def (n k t : ℕ) :
    blTvDist n k t = (blMatrix n k).maxTvDist (blStationary n) t := rfl

/-- `blTvDist n k t` equals the maximum of `tvDistVec ((blMatrix n k ^ t) x) (blStationary n)`
over all initial states $x \in \{0, \dots, n\}$. -/
theorem blTvDist_eq_sup' (n k t : ℕ) :
    blTvDist n k t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : Fin (n + 1) ↦ tvDistVec (((blMatrix n k) ^ t) x) (blStationary n)) :=
  (blMatrix n k).maxTvDist_eq_sup' (blStationary n) t

/-- `blTvDist n k` is antitone in the step count $t$. -/
theorem blTvDist_antitone (n k : ℕ) : Antitone (blTvDist n k) :=
  Matrix.maxTvDist_antitone (isStochasticMatrix_blMatrix n k) (isStationaryMeasure_blMatrix n k)

/-- The $\varepsilon$-mixing time $t_{\mathrm{mix}}^{(n)}(\varepsilon) =
\min \{t \in \mathbb{N} : d^{(n)}(t) \le \varepsilon\}$. -/
noncomputable def blMixingTime (n k : ℕ) (ε : ℝ) : ℕ :=
  (blMatrix n k).mixingTime (blStationary n) ε

/-- `blMixingTime n k ε` coincides with `ProbabilityTheory.profileMixingTime (blTvDist n k) ε`. -/
theorem blMixingTime_eq_profileMixingTime (n k : ℕ) (ε : ℝ) :
    blMixingTime n k ε = profileMixingTime (blTvDist n k) ε := rfl

/-- Asymptotic $O(n)$ swap regime hypothesis for $k = k(n)$ and $\lambda \in (0, 1/2)$:
* `(c0)`: $k(n)/n \to \lambda \in (0, 1/2)$ as $n \to \infty$,
* `(c1)`: there exists $\delta \in (0, 1/2)$ such that $k(n)/n \in (0, \delta)$ for all $n \ge 3$,
* `(c2)`: $\Delta_n := k(n)/n - \lambda = o(1 / \log n)$ as $n \to \infty$. -/
def BLSwapAssump (k : ℕ → ℕ) (lam : ℝ) : Prop :=
  0 < lam ∧ lam < 1 / 2 ∧
  Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 lam) ∧
  (∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ n : ℕ, 3 ≤ n → (k n : ℝ) / n ∈ Set.Ioo 0 δ) ∧
  Tendsto (fun n : ℕ ↦ ((k n : ℝ) / n - lam) * Real.log n) atTop (𝓝 0)

/-- Non-vacuity witness for `BLSwapAssump`: $k(n) = \max 1 (n / 4)$ with $\lambda = 1/4$
satisfies `BLSwapAssump`. -/
theorem blSwapAssump_witness :
    BLSwapAssump (fun n : ℕ ↦ max 1 (n / 4)) (1 / 4 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hlower :
        ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) - 1 / n ≤ ((max 1 (n / 4) : ℕ) : ℝ) / n := by
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hmax : max 1 (n / 4) = n / 4 := Nat.max_eq_right (by omega)
      rw [hmax, sub_le_iff_le_add]
      have h1 : ((n / 4 : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ) =
          (1 + ((n / 4 : ℕ) : ℝ)) / (n : ℝ) := by ring
      rw [h1, div_le_div_iff₀ (by norm_num) hn_pos]
      have hremR : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by
        exact_mod_cast (show n ≤ 4 * (n / 4) + 3 by omega)
      linarith
    have hupper : ∀ᶠ n : ℕ in atTop, ((max 1 (n / 4) : ℕ) : ℝ) / n ≤ 1 / 4 := by
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hmax : max 1 (n / 4) = n / 4 := Nat.max_eq_right (by omega)
      rw [hmax, div_le_div_iff₀ hn_pos (by norm_num)]
      have hmulR : 4 * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.mul_div_le n 4
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds hlower hupper
    simpa [sub_eq_add_neg] using
      (tendsto_const_nhds (x := (1 / 4 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat.neg
  · refine ⟨3 / 8, ⟨by norm_num, by norm_num⟩, fun n hn ↦ ⟨?_, ?_⟩⟩
    · dsimp only
      have hn_pos : (0 : ℝ) < n := by positivity
      have hk_pos : (0 : ℝ) < (max 1 (n / 4) : ℕ) := by positivity
      exact div_pos hk_pos hn_pos
    · dsimp only
      rcases lt_or_ge n 4 with hn4 | hn4
      · have hmax : max 1 (n / 4) = 1 := by omega
        rw [hmax]
        interval_cases n; norm_num
      · have hn_pos : (0 : ℝ) < n := by positivity
        have hmax : max 1 (n / 4) = n / 4 := Nat.max_eq_right (by omega)
        rw [hmax, div_lt_iff₀ hn_pos]
        have hmul : ((n / 4 : ℕ) : ℝ) * 4 ≤ (n : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self n 4
        linarith
  · have hbound : ∀ᶠ n : ℕ in atTop,
        |((max 1 (n / 4) : ℕ) : ℝ) / n - 1 / 4| * |Real.log n| ≤ Real.log n / n := by
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
      have hmax : max 1 (n / 4) = n / 4 := Nat.max_eq_right (by omega)
      rw [hmax, abs_of_nonneg hlog_nn]
      have hle0 : ((n / 4 : ℕ) : ℝ) / n - 1 / 4 ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ hn_pos (by norm_num)]
        have hmulR : 4 * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.mul_div_le n 4
        linarith
      have hge : -(1 / (n : ℝ)) ≤ ((n / 4 : ℕ) : ℝ) / n - 1 / 4 := by
        have h1 : (1 / (n : ℝ)) + ((n / 4 : ℕ) : ℝ) / (n : ℝ) =
            (1 + ((n / 4 : ℕ) : ℝ)) / (n : ℝ) := by ring
        have h2 : (1 / 4 : ℝ) ≤ (1 + ((n / 4 : ℕ) : ℝ)) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hn_pos]
          have hremR : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by
            exact_mod_cast (show n ≤ 4 * (n / 4) + 3 by omega)
          linarith
        linarith
      rw [abs_of_nonpos hle0]
      calc (-(((n / 4 : ℕ) : ℝ) / n - 1 / 4)) * Real.log n
          ≤ (1 / (n : ℝ)) * Real.log n := by nlinarith
        _ = Real.log n / n := by ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
      have hc := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using hc
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlog_lim
    filter_upwards [hbound] with n hn
    simpa [Real.norm_eq_abs, abs_mul] using hn

/-- The cutoff window scale $s_n = \lambda^{-1} \log \log n$. -/
noncomputable def blWindowScale (lam : ℝ) (n : ℕ) : ℝ :=
  lam⁻¹ * Real.log (Real.log n)

/-- The cutoff mixing time threshold $t_n = \frac{\log n}{2 |\log(1 - 2\lambda)|}$. -/
noncomputable def blCutoffTime (lam : ℝ) (n : ℕ) : ℝ :=
  Real.log n / (2 * |Real.log (1 - 2 * lam)|)

/-- Unfolding formula for `blWindowScale`. -/
theorem blWindowScale_def (lam : ℝ) (n : ℕ) :
    blWindowScale lam n = lam⁻¹ * Real.log (Real.log n) := rfl

/-- Unfolding formula for `blCutoffTime`. -/
theorem blCutoffTime_def (lam : ℝ) (n : ℕ) :
    blCutoffTime lam n = Real.log n / (2 * |Real.log (1 - 2 * lam)|) := rfl

/-! ### 3. Dual Hahn Polynomial Functions and Pointwise Bounds -/

/-- First dual Hahn polynomial $f_1(x) = 1 - \frac{2x}{n}$. -/
noncomputable def blEigen1 (n : ℕ) (x : ℝ) : ℝ :=
  1 - 2 * x / n

/-- Second dual Hahn polynomial $f_2(x) = 1 - \frac{2(2n-1)x}{n^2} +
\frac{2(2n-1)x(x-1)}{n^2(n-1)}$. -/
noncomputable def blEigen2 (n : ℕ) (x : ℝ) : ℝ :=
  1 - 2 * (2 * (n : ℝ) - 1) * x / (n : ℝ) ^ 2 +
    2 * (2 * (n : ℝ) - 1) * x * (x - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))

/-- Auxiliary quadratic $f_3(x) = 1 - \frac{2x(n-x)}{n^2}$. -/
noncomputable def blEigen3 (n : ℕ) (x : ℝ) : ℝ :=
  1 - 2 * x * ((n : ℝ) - x) / (n : ℝ) ^ 2

/-- Unfolding formula for `blEigen1`. -/
theorem blEigen1_def (n : ℕ) (x : ℝ) : blEigen1 n x = 1 - 2 * x / n := rfl
/-- Unfolding formula for `blEigen2`. -/
theorem blEigen2_def (n : ℕ) (x : ℝ) :
    blEigen2 n x = 1 - 2 * (2 * (n : ℝ) - 1) * x / (n : ℝ) ^ 2 +
      2 * (2 * (n : ℝ) - 1) * x * (x - 1) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := rfl
/-- Unfolding formula for `blEigen3`. -/
theorem blEigen3_def (n : ℕ) (x : ℝ) :
    blEigen3 n x = 1 - 2 * x * ((n : ℝ) - x) / (n : ℝ) ^ 2 := rfl

/-- Algebraic relation $f_1(x)^2 = \frac{1}{2n-1} + \frac{2n-2}{2n-1} f_2(x)$. -/
theorem blEigen1_sq_eq {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    blEigen1 n x ^ 2 =
      1 / (2 * (n : ℝ) - 1) + (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) * blEigen2 n x := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  dsimp only [blEigen1, blEigen2]
  field_simp [hn0, hn1, h2n1]
  ring

/-- On $[0, n]$, $|f_1(x)| \le 1$. -/
theorem abs_blEigen1_le_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    |blEigen1 n x| ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [blEigen1]
  rw [abs_le]
  constructor
  · have hdiv : 2 * x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  · have hdiv : 0 ≤ 2 * x / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
    linarith

/-- On $[0, n]$ for $n \ge 2$, $1 - \frac{2n-1}{2n-2} \le f_2(x) \le 1$. -/
theorem blEigen2_mem_Icc {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    blEigen2 n x ∈ Set.Icc (1 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2)) 1 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2n2 : 2 * (n : ℝ) - 2 ≠ 0 := by linarith
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hden_pos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) :=
    mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  constructor
  · have hid :
        blEigen2 n x - (1 - (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2)) =
          (2 * (n : ℝ) - 1) * (2 * x - (n : ℝ)) ^ 2 /
            (2 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
      dsimp only [blEigen2]
      field_simp [hn0, hn1, h2n2]
      ring
    rw [← sub_nonneg, hid]
    exact div_nonneg (mul_nonneg h2n1_pos.le (sq_nonneg _))
      (mul_pos (by norm_num : (0 : ℝ) < 2) hden_pos).le
  · have hid :
        1 - blEigen2 n x =
          2 * (2 * (n : ℝ) - 1) * x * ((n : ℝ) - x) /
            ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
      dsimp only [blEigen2]
      field_simp [hn0, hn1]
      ring
    rw [← sub_nonneg, hid]
    have hxn' : 0 ≤ (n : ℝ) - x := sub_nonneg.mpr hxn
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2) h2n1_pos).le hx0)
      hxn') hden_pos.le

end Papers.arxiv_2203_08647
