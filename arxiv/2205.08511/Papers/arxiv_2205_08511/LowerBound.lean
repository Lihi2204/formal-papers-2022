module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "A counterexample of two
   Romanov type conjectures", arXiv:2205.08511, https://arxiv.org/abs/2205.08511. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2205_08511.Defs
public import Papers.arxiv_2205_08511.DensityAndConjectures
public import Papers.arxiv_2205_08511.DingSetup

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Odd-Primorial Upper Bounds and Lower Counting Estimates for Ding's Set $\mathscr{B}$

Lower-bound half of Yuchen Ding's counterexample to Chen's Romanov-type conjectures:

1. **Odd-primorial exponential & Chebyshev/PNT bounds**: exact prime-logarithm sum formula for
   $d_j = p_1 \cdots p_j$, relation to $\vartheta(p_j) - \log 2$, eventual bound
   $\sum_{2 < p \le p_j} \log p \le 2 j \log j$ from the standard Lean axioms classical Prime Number
   Theorem,
   and the full three-step upper-bound chain on $d_{j(x)}$ culminating in
   $d_{j(x)} \le \exp(3 \sqrt{\log \log x} \log \log \log x)$.
2. **Block-counting lower bounds on $\mathscr{B}(x)$**: explicit two-block and combined explicit
   lower bounds valid for every $x \ge 65536$ ($j(x) \ge 2$), together with the explicit eventual
   half-factor bound and asymptotic $\gg$ relation against
   $x / \exp(3 \sqrt{\log \log x} \log \log \log x)$.
3. **Product growth $\mathscr{A}(\log x / \log 2)\mathscr{B}(x) > c x$ and super-$x / \log x$
   density**: asymptotic $\gg$ bound for $\mathscr{A}(\log x / \log 2)\mathscr{B}(x)$, eventual and
   frequent dominance over $c x$ for every $c \in \mathbb{R}$ (and in particular $> x$), and proof
   that $\mathscr{B}(x) \ne O(x / \log x)$ explaining the hypothesis of `DingOpenQuestion`.

## Main declarations

* Odd-primorial & prime-sum estimates:
  `Papers.arxiv_2205_08511.sum_log_oddPrime_eq_theta_sub_log_two`,
  `Papers.arxiv_2205_08511.cast_oddPrimorial_eq_exp_sum_log`,
  `Papers.arxiv_2205_08511.eventually_theta_oddPrime_le_two_mul_log`,
  `Papers.arxiv_2205_08511.eventually_sum_log_oddPrime_le_two_mul_log`,
  `Papers.arxiv_2205_08511.eventually_oddPrimorial_le_exp_two_mul_log`,
  `Papers.arxiv_2205_08511.cast_oddPrimorial_dingIndex_eq_exp_sum_log`,
  `Papers.arxiv_2205_08511.eventually_oddPrimorial_dingIndex_eq_exp_sum_log`,
  `Papers.arxiv_2205_08511.eventually_oddPrimorial_dingIndex_le_exp_two_mul_log`,
  `Papers.arxiv_2205_08511.eventually_exp_two_mul_dingIndex_log_le_exp`,
  `Papers.arxiv_2205_08511.eventually_oddPrimorial_dingIndex_le_exp`.
* Block-counting lower bounds on $\mathscr{B}(x)$:
  `Papers.arxiv_2205_08511.posCount_dingSetB_ge_two_block`,
  `Papers.arxiv_2205_08511.posCount_dingSetB_ge_combined`,
  `Papers.arxiv_2205_08511.eventually_half_div_exp_le_posCount_dingSetB`,
  `Papers.arxiv_2205_08511.div_exp_isBigO_posCount_dingSetB`.
* Product lower bounds & non-$O(x / \log x)$ growth:
  `Papers.arxiv_2205_08511.eventually_quarter_mul_log_div_exp_le_posCount_mul`,
  `Papers.arxiv_2205_08511.mul_log_div_exp_isBigO_posCount_mul`,
  `Papers.arxiv_2205_08511.eventually_mul_lt_mul_log_div_exp`,
  `Papers.arxiv_2205_08511.eventually_self_lt_mul_log_div_exp`,
  `Papers.arxiv_2205_08511.eventually_lt_posCount_dingSetA_mul_dingSetB`,
  `Papers.arxiv_2205_08511.eventually_self_lt_posCount_dingSetA_mul_dingSetB`,
  `Papers.arxiv_2205_08511.frequently_lt_posCount_dingSetA_mul_dingSetB`,
  `Papers.arxiv_2205_08511.not_posCount_dingSetB_isBigO_div_log`.

## Source correspondence

Corresponds to `main.tex`:
*  (lines 122–127):
  `Papers.arxiv_2205_08511.sum_log_oddPrime_eq_theta_sub_log_two`,
  `Papers.arxiv_2205_08511.cast_oddPrimorial_eq_exp_sum_log`,
  `Papers.arxiv_2205_08511.eventually_theta_oddPrime_le_two_mul_log`,
  `Papers.arxiv_2205_08511.eventually_sum_log_oddPrime_le_two_mul_log`,
  `Papers.arxiv_2205_08511.eventually_oddPrimorial_le_exp_two_mul_log`,
  `Papers.arxiv_2205_08511.cast_oddPrimorial_dingIndex_eq_exp_sum_log`,
  `Papers.arxiv_2205_08511.eventually_oddPrimorial_dingIndex_eq_exp_sum_log`,
  `Papers.arxiv_2205_08511.eventually_oddPrimorial_dingIndex_le_exp_two_mul_log`,
  `Papers.arxiv_2205_08511.eventually_exp_two_mul_dingIndex_log_le_exp`,
  `Papers.arxiv_2205_08511.eventually_oddPrimorial_dingIndex_le_exp`.
*  (lines 129–133):
  `Papers.arxiv_2205_08511.posCount_dingSetB_ge_two_block`,
  `Papers.arxiv_2205_08511.posCount_dingSetB_ge_combined`,
  `Papers.arxiv_2205_08511.eventually_half_div_exp_le_posCount_dingSetB`,
  `Papers.arxiv_2205_08511.div_exp_isBigO_posCount_dingSetB`.
*  (lines 135–137):
  `Papers.arxiv_2205_08511.eventually_quarter_mul_log_div_exp_le_posCount_mul`,
  `Papers.arxiv_2205_08511.mul_log_div_exp_isBigO_posCount_mul`,
  `Papers.arxiv_2205_08511.eventually_mul_lt_mul_log_div_exp`,
  `Papers.arxiv_2205_08511.eventually_self_lt_mul_log_div_exp`,
  `Papers.arxiv_2205_08511.eventually_lt_posCount_dingSetA_mul_dingSetB`,
  `Papers.arxiv_2205_08511.eventually_self_lt_posCount_dingSetA_mul_dingSetB`,
  `Papers.arxiv_2205_08511.frequently_lt_posCount_dingSetA_mul_dingSetB`.
* Lines 180–182 ($\mathscr{B}(x) \ne O(x / \log x)$ in relation to `DingOpenQuestion`):
  `Papers.arxiv_2205_08511.not_posCount_dingSetB_isBigO_div_log`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_08511

open Filter Set
open scoped Topology Asymptotics

/-! ### Part 1: Odd-primorial exponential identity and Chebyshev/PNT upper bounds -/

section OddPrimorialBounds

private lemma filter_prime_gt_two_eq_image_oddPrime {j : ℕ} (hj : 1 ≤ j) :
    (Finset.Icc 1 (oddPrime j)).filter (fun p : ℕ ↦ p.Prime ∧ 2 < p) =
      (Finset.Icc 1 j).image oddPrime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hmem := Finset.ext_iff.mp (insert_two_image_oddPrime_Icc hj) p
  simp only [Finset.mem_insert, Nat.mem_primesLE] at hmem
  constructor
  · rintro ⟨⟨_, hple⟩, hp, hp2⟩
    rcases hmem.mpr ⟨hple, hp⟩ with rfl | himg
    · omega
    · exact himg
  · intro himg
    obtain ⟨hple, hp⟩ := hmem.mp (Or.inr himg)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨⟨hp.one_le, hple⟩, hp, two_lt_oddPrime i⟩

/-- For $j \ge 1$, the sum of $\log p$ over odd primes $2 < p \le p_j$ equals
$\vartheta(p_j) - \log 2$. -/
theorem sum_log_oddPrime_eq_theta_sub_log_two {j : ℕ} (hj : 1 ≤ j) :
    (∑ p ∈ (Finset.Icc 1 (oddPrime j)).filter (fun p : ℕ ↦ p.Prime ∧ 2 < p),
      Real.log (p : ℝ)) =
      Chebyshev.theta (oddPrime j : ℝ) - Real.log 2 := by
  have hnot2 : 2 ∉ (Finset.Icc 1 j).image oddPrime := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun i _ ↦ (two_lt_oddPrime i).ne'
  rw [filter_prime_gt_two_eq_image_oddPrime hj, Chebyshev.theta_eq_sum_primesLE_log,
    ← insert_two_image_oddPrime_Icc hj, Finset.sum_insert hnot2]
  push_cast
  ring

/-- Exact prime-sum exponential identity for the odd primorial: for $j \ge 1$,
$d_j = \exp\bigl(\sum_{2 < p \le p_j} \log p\bigr)$. -/
theorem cast_oddPrimorial_eq_exp_sum_log {j : ℕ} (hj : 1 ≤ j) :
    (oddPrimorial j : ℝ) =
      Real.exp
        (∑ p ∈ (Finset.Icc 1 (oddPrime j)).filter (fun p : ℕ ↦ p.Prime ∧ 2 < p),
          Real.log (p : ℝ)) := by
  have hinj : Set.InjOn oddPrime (Finset.Icc 1 j : Set ℕ) :=
    strictMonoOn_oddPrime.injOn.mono fun i hi ↦ (Finset.mem_Icc.mp hi).1
  rw [filter_prime_gt_two_eq_image_oddPrime hj, Finset.sum_image hinj, Real.exp_sum,
    oddPrimorial_def, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Real.exp_log (Nat.cast_pos.mpr (oddPrime_prime i).pos)).symm

private lemma eventually_theta_sandwich :
    ∀ᶠ y : ℝ in Filter.atTop,
      (5 / 6 : ℝ) * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ (4 / 3 : ℝ) * y := by
  obtain ⟨c, C, hc, _, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  have hsqrt : Filter.Tendsto (fun y : ℝ ↦ c * Real.sqrt (Real.log y))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hexp : Filter.Tendsto (fun y : ℝ ↦ C * Real.exp (-c * Real.sqrt (Real.log y)))
      Filter.atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsqrt)).const_mul C
    simpa only [mul_zero, Function.comp_apply, neg_mul] using h
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    hexp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with y hy2 hsmall
  have herr : |Chebyshev.theta y - y| ≤ (1 / 6 : ℝ) * y := by
    calc |Chebyshev.theta y - y|
        ≤ C * y * Real.exp (-c * Real.sqrt (Real.log y)) := htheta y hy2
      _ = y * (C * Real.exp (-c * Real.sqrt (Real.log y))) := by ring
      _ ≤ y * (1 / 6) := mul_le_mul_of_nonneg_left hsmall.le (by linarith)
      _ = (1 / 6 : ℝ) * y := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  exact ⟨by linarith, by linarith⟩

/-- For all sufficiently large $j \in \mathbb{N}$, Chebyshev's first function at the $j$-th odd
prime satisfies $\vartheta(p_j) \le 2 j \log j$. -/
theorem eventually_theta_oddPrime_le_two_mul_log :
    ∀ᶠ j : ℕ in Filter.atTop,
      Chebyshev.theta (oddPrime j : ℝ) ≤ 2 * (j : ℝ) * Real.log (j : ℝ) := by
  let y : ℕ → ℝ := fun j ↦ (3 / 2 : ℝ) * (j : ℝ) * Real.log (j : ℝ)
  have hlog_nat : Filter.Tendsto (fun j : ℕ ↦ Real.log (j : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy_top : Filter.Tendsto y Filter.atTop Filter.atTop := by
    have hmul := Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hlog_nat
    have hc := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2) hmul
    exact hc.congr fun j ↦ by dsimp [y]; ring
  filter_upwards [Filter.eventually_ge_atTop 2,
    hlog_nat.eventually (Filter.eventually_ge_atTop (max 2 (16 * Real.log 24))),
    hy_top.eventually eventually_theta_sandwich] with j hj2 hlog_big ⟨hth_lo, hth_hi⟩
  have hj1 : 1 ≤ j := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  set u : ℝ := Real.log (j : ℝ)
  have hu_ge2 : 2 ≤ u := (le_max_left _ _).trans hlog_big
  have hu_ge16 : 16 * Real.log 24 ≤ u := (le_max_right _ _).trans hlog_big
  have hu_pos : 0 < u := by linarith
  have hy_ge2 : 2 ≤ y j := by
    have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
    dsimp [y]; nlinarith
  have hlog_y : Real.log (y j) < (9 / 8 : ℝ) * u := by
    have hy_eq : y j = (24 * (u / 16)) * (j : ℝ) := by dsimp [y]; ring
    rw [hy_eq, Real.log_mul (by positivity) hj_pos.ne',
      Real.log_mul (by norm_num) (by positivity)]
    have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 16)
    linarith
  have hpj_le : (oddPrime j : ℝ) ≤ y j := by
    by_contra! hgt
    have hfl_lt : ⌊y j⌋₊ < oddPrime j := by
      by_contra! hge
      have hle : (oddPrime j : ℝ) ≤ y j :=
        (Nat.cast_le.mpr hge).trans (Nat.floor_le (by linarith))
      linarith
    have hpi_le : Nat.primeCounting ⌊y j⌋₊ ≤ j := by
      calc Nat.primeCounting ⌊y j⌋₊
          = Nat.primeCounting' (⌊y j⌋₊ + 1) := Nat.primeCounting_eq_primeCounting'_succ _
        _ ≤ Nat.primeCounting' (oddPrime j) := Nat.monotone_primeCounting' hfl_lt
        _ = Nat.primeCounting' (Nat.nth Nat.Prime j) := by rw [oddPrime_eq_nth_prime hj1]
        _ = j := Nat.primeCounting'_nth_eq j
    have hpi_cast : (Nat.primeCounting ⌊y j⌋₊ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hpi_le
    have htheta_pi := Chebyshev.theta_le_pi_mul_log' (y j)
    have hlog_y_pos : 0 < Real.log (y j) := Real.log_pos (by linarith)
    have hprod_le : (Nat.primeCounting ⌊y j⌋₊ : ℝ) * Real.log (y j) ≤
        (j : ℝ) * ((9 / 8 : ℝ) * u) :=
      mul_le_mul hpi_cast hlog_y.le hlog_y_pos.le hj_pos.le
    have h54 : (5 / 4 : ℝ) * (j : ℝ) * u ≤ Chebyshev.theta (y j) := by
      dsimp [y] at hth_lo; linarith
    have hju_pos : 0 < (j : ℝ) * u := mul_pos hj_pos hu_pos
    nlinarith
  calc Chebyshev.theta (oddPrime j : ℝ)
      ≤ Chebyshev.theta (y j) := Chebyshev.theta_mono hpj_le
    _ ≤ (4 / 3 : ℝ) * y j := hth_hi
    _ = 2 * (j : ℝ) * u := by dsimp [y]; ring

/-- Asymptotic prime-sum upper bound: for all sufficiently large $j \in \mathbb{N}$,
$\sum_{2 < p \le p_j} \log p \le 2 j \log j$. -/
theorem eventually_sum_log_oddPrime_le_two_mul_log :
    ∀ᶠ j : ℕ in Filter.atTop,
      (∑ p ∈ (Finset.Icc 1 (oddPrime j)).filter (fun p : ℕ ↦ p.Prime ∧ 2 < p),
        Real.log (p : ℝ)) ≤
        2 * (j : ℝ) * Real.log (j : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_theta_oddPrime_le_two_mul_log]
    with j hj1 htheta
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [sum_log_oddPrime_eq_theta_sub_log_two hj1]
  linarith

/-- Asymptotic odd-primorial upper bound: for all sufficiently large $j \in \mathbb{N}$,
$d_j \le \exp(2 j \log j)$. -/
theorem eventually_oddPrimorial_le_exp_two_mul_log :
    ∀ᶠ j : ℕ in Filter.atTop,
      (oddPrimorial j : ℝ) ≤ Real.exp (2 * (j : ℝ) * Real.log (j : ℝ)) := by
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_sum_log_oddPrime_le_two_mul_log]
    with j hj1 hsum
  rw [cast_oddPrimorial_eq_exp_sum_log hj1]
  exact Real.exp_le_exp.mpr hsum

/-- For every $x \ge 4$, $d_{j(x)} = \exp\bigl(\sum_{2 < p \le p_{j(x)}} \log p\bigr)$. -/
theorem cast_oddPrimorial_dingIndex_eq_exp_sum_log {x : ℝ} (hx : 4 ≤ x) :
    (oddPrimorial (dingIndex x) : ℝ) =
      Real.exp
        (∑ p ∈ (Finset.Icc 1 (oddPrime (dingIndex x))).filter
          (fun p : ℕ ↦ p.Prime ∧ 2 < p), Real.log (p : ℝ)) :=
  cast_oddPrimorial_eq_exp_sum_log (one_le_dingIndex hx)

/-- Eventual form of the prime-sum exponential identity for $d_{j(x)}$ along $x \to \infty$. -/
theorem eventually_oddPrimorial_dingIndex_eq_exp_sum_log :
    ∀ᶠ x : ℝ in Filter.atTop,
      (oddPrimorial (dingIndex x) : ℝ) =
        Real.exp
          (∑ p ∈ (Finset.Icc 1 (oddPrime (dingIndex x))).filter
            (fun p : ℕ ↦ p.Prime ∧ 2 < p), Real.log (p : ℝ)) := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with x hx
  exact cast_oddPrimorial_dingIndex_eq_exp_sum_log hx

/-- For all sufficiently large $x \in \mathbb{R}$,
$d_{j(x)} \le \exp\bigl(2 j(x) \log j(x)\bigr)$. -/
theorem eventually_oddPrimorial_dingIndex_le_exp_two_mul_log :
    ∀ᶠ x : ℝ in Filter.atTop,
      (oddPrimorial (dingIndex x) : ℝ) ≤
        Real.exp (2 * (dingIndex x : ℝ) * Real.log (dingIndex x : ℝ)) :=
  tendsto_dingIndex_atTop.eventually eventually_oddPrimorial_le_exp_two_mul_log

/-- For all sufficiently large $x \in \mathbb{R}$,
$\exp\bigl(2 j(x) \log j(x)\bigr) \le \exp\bigl(3 \sqrt{\log \log x} \log \log \log x\bigr)$. -/
theorem eventually_exp_two_mul_dingIndex_log_le_exp :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (2 * (dingIndex x : ℝ) * Real.log (dingIndex x : ℝ)) ≤
        Real.exp
          (3 * Real.sqrt (Real.log (Real.log x)) * Real.log (Real.log (Real.log x))) := by
  have hll : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hll
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ),
    hll.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
    hlll.eventually (Filter.eventually_ge_atTop (max 1 (10 * Real.log (5 / 2))))]
    with x hx4 hll2 hlll_big
  have hj1 : 1 ≤ dingIndex x := one_le_dingIndex hx4
  have hj_pos : (0 : ℝ) < (dingIndex x : ℝ) := Nat.cast_pos.mpr hj1
  have hlog2_gt : (16 / 25 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt_log2 : (4 / 5 : ℝ) ≤ Real.sqrt (Real.log 2) := by
    rw [show (4 / 5 : ℝ) = Real.sqrt ((4 / 5 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; exact hlog2_gt.le)
  have hinv_le : 2 * (Real.sqrt (Real.log 2))⁻¹ ≤ 5 / 2 := by
    have hinv : (Real.sqrt (Real.log 2))⁻¹ ≤ (4 / 5 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hsqrt_log2
    linarith [show (4 / 5 : ℝ)⁻¹ = 5 / 4 by norm_num]
  set v : ℝ := Real.log (Real.log x)
  set w : ℝ := Real.log v
  have hv_pos : 0 < v := by linarith
  have hw_ge10 : 10 * Real.log (5 / 2) ≤ w := (le_max_right _ _).trans hlll_big
  have hj_le : (dingIndex x : ℝ) ≤ (5 / 2 : ℝ) * Real.sqrt v :=
    (dingIndex_le_two_inv_sqrt_log_two_mul_sqrt_log_log hx4).trans
      (mul_le_mul_of_nonneg_right hinv_le (Real.sqrt_nonneg v))
  have hlog_j : Real.log (dingIndex x : ℝ) ≤ Real.log (5 / 2) + w / 2 := by
    calc Real.log (dingIndex x : ℝ)
        ≤ Real.log ((5 / 2 : ℝ) * Real.sqrt v) := Real.log_le_log hj_pos hj_le
      _ = Real.log (5 / 2) + Real.log (Real.sqrt v) :=
          Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hv_pos).ne'
      _ = Real.log (5 / 2) + w / 2 := by rw [Real.log_sqrt hv_pos.le]
  refine Real.exp_le_exp.mpr ?_
  have hlog52_pos : 0 ≤ Real.log (5 / 2) := Real.log_nonneg (by norm_num)
  have hw_pos : 0 ≤ w := by linarith [(le_max_left 1 (10 * Real.log (5 / 2))).trans hlll_big]
  calc 2 * (dingIndex x : ℝ) * Real.log (dingIndex x : ℝ)
      ≤ 2 * ((5 / 2 : ℝ) * Real.sqrt v) * (Real.log (5 / 2) + w / 2) := by
        have hm1 : 2 * (dingIndex x : ℝ) ≤ 2 * ((5 / 2 : ℝ) * Real.sqrt v) := by linarith
        exact mul_le_mul hm1 hlog_j (Real.log_nonneg (Nat.one_le_cast.mpr hj1)) (by positivity)
    _ = Real.sqrt v * (5 * Real.log (5 / 2) + (5 / 2 : ℝ) * w) := by ring
    _ ≤ Real.sqrt v * (3 * w) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg v)
    _ = 3 * Real.sqrt v * w := by ring

/-- Combined iterated-logarithm upper bound on $d_{j(x)}$: for all sufficiently large
$x \in \mathbb{R}$,
$d_{j(x)} \le \exp\bigl(3 \sqrt{\log \log x} \log \log \log x\bigr)$. -/
theorem eventually_oddPrimorial_dingIndex_le_exp :
    ∀ᶠ x : ℝ in Filter.atTop,
      (oddPrimorial (dingIndex x) : ℝ) ≤
        Real.exp
          (3 * Real.sqrt (Real.log (Real.log x)) * Real.log (Real.log (Real.log x))) := by
  filter_upwards [eventually_oddPrimorial_dingIndex_le_exp_two_mul_log,
    eventually_exp_two_mul_dingIndex_log_le_exp] with x h1 h2
  exact h1.trans h2

end OddPrimorialBounds

/-! ### Part 2: Lower bounds on $\mathscr{B}(x)$ from the top two blocks -/

section DingSetBLowerBound

private lemma ncard_dvd_Icc {d A B : ℕ} (hd : 0 < d) (hA : 1 ≤ A) :
    {n : ℕ | d ∣ n ∧ A ≤ n ∧ n ≤ B}.ncard = B / d - (A - 1) / d := by
  have himg : (fun q : ℕ ↦ d * q) '' Set.Ioc ((A - 1) / d) (B / d) =
      {n : ℕ | d ∣ n ∧ A ≤ n ∧ n ≤ B} := by
    ext n
    simp only [Set.mem_image, Set.mem_Ioc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨dvd_mul_right d q, ?_, ?_⟩
      · have hlt : A - 1 < d * ((A - 1) / d + 1) := by
          have hdiv := Nat.div_add_mod (A - 1) d
          have hmod := Nat.mod_lt (A - 1) hd
          nlinarith
        have hle : d * ((A - 1) / d + 1) ≤ d * q := Nat.mul_le_mul_left d hq1
        omega
      · exact (Nat.mul_le_mul_left d hq2).trans (Nat.mul_div_le B d)
    · rintro ⟨⟨q, rfl⟩, hAn, hnB⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · by_contra! hle
        have hle' : d * q ≤ A - 1 :=
          (Nat.mul_le_mul_left d hle).trans (Nat.mul_div_le (A - 1) d)
        omega
      · rw [← Nat.mul_div_right q hd]
        exact Nat.div_le_div_right hnB
  rw [← himg, Set.ncard_image_of_injective _ (mul_right_injective₀ hd.ne'),
    ← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]

private lemma sub_div_sub_one_lt_cast_div_sub {d A : ℕ} {x : ℝ}
    (hd : 0 < d) (hA : 1 ≤ A) (hAx : (A : ℝ) ≤ x) :
    (x - (A : ℝ)) / (d : ℝ) - 1 < ((⌊x⌋₊ / d - (A - 1) / d : ℕ) : ℝ) := by
  set B : ℕ := ⌊x⌋₊
  have hx0 : 0 ≤ x := (Nat.cast_nonneg A).trans hAx
  have hAB : A ≤ B := (Nat.le_floor_iff hx0).mpr hAx
  have hq_le : (A - 1) / d ≤ B / d := Nat.div_le_div_right (by omega)
  have hB_lt : B + 1 ≤ (B / d + 1) * d := by
    have hdiv := Nat.div_add_mod B d
    have hmod := Nat.mod_lt B hd
    nlinarith
  have hA_ge : ((A - 1) / d) * d + 1 ≤ A := by
    have hle : d * ((A - 1) / d) ≤ A - 1 := Nat.mul_div_le (A - 1) d
    have hcomm : ((A - 1) / d) * d = d * ((A - 1) / d) := mul_comm _ _
    omega
  have hx_lt : x < (((B / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
    have h1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (B : ℝ) + 1 ≤ (((B / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hB_lt
    linarith
  have hA_ge' : (((A - 1) / d : ℕ) : ℝ) * (d : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast hA_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.cast_sub hq_le]
  have hdiff : x - (A : ℝ) <
      (((B / d : ℕ) : ℝ) - (((A - 1) / d : ℕ) : ℝ) + 1) * (d : ℝ) := by linarith
  have hdiv' : (x - (A : ℝ)) / (d : ℝ) <
      ((B / d : ℕ) : ℝ) - (((A - 1) / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr hdiff
  linarith

private lemma sub_div_sub_one_lt_cast_div_sub_nat {d A M : ℕ}
    (hd : 0 < d) (hA : 1 ≤ A) (hAM : A < M) :
    ((M : ℝ) - (A : ℝ)) / (d : ℝ) - 1 < (((M - 1) / d - (A - 1) / d : ℕ) : ℝ) := by
  have hq_le : (A - 1) / d ≤ (M - 1) / d := Nat.div_le_div_right (by omega)
  have hM_le : M ≤ ((M - 1) / d + 1) * d := by
    have hdiv := Nat.div_add_mod (M - 1) d
    have hmod := Nat.mod_lt (M - 1) hd
    have hmul : ((M - 1) / d + 1) * d = d * ((M - 1) / d) + d := by ring
    omega
  have hA_ge : ((A - 1) / d) * d + 1 ≤ A := by
    have hle : d * ((A - 1) / d) ≤ A - 1 := Nat.mul_div_le (A - 1) d
    have hcomm : ((A - 1) / d) * d = d * ((A - 1) / d) := mul_comm _ _
    omega
  have hM_le' : (M : ℝ) ≤ ((((M - 1) / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hM_le
  have hA_ge' : (((A - 1) / d : ℕ) : ℝ) * (d : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast hA_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.cast_sub hq_le]
  have hdiff : (M : ℝ) - (A : ℝ) <
      ((((M - 1) / d : ℕ) : ℝ) - (((A - 1) / d : ℕ) : ℝ) + 1) * (d : ℝ) := by linarith
  have hdiv' : ((M : ℝ) - (A : ℝ)) / (d : ℝ) <
      (((M - 1) / d : ℕ) : ℝ) - (((A - 1) / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr hdiff
  linarith

/-- Explicit two-block lower bound on $\mathscr{B}(x)$: for every $x \ge 65536$ (so
$j(x) \ge 2$),
$$\frac{x - 2^{2^{j(x)^2}}}{d_{j(x)}} +
  \frac{2^{2^{j(x)^2}} - 2^{2^{(j(x)-1)^2}}}{d_{j(x)-1}} - 2 \le \mathscr{B}(x).$$ -/
theorem posCount_dingSetB_ge_two_block {x : ℝ} (hx : 65536 ≤ x) :
    (x - (dingTower (dingIndex x) : ℝ)) / (oddPrimorial (dingIndex x) : ℝ) +
      ((dingTower (dingIndex x) : ℝ) - (dingTower (dingIndex x - 1) : ℝ)) /
        (oddPrimorial (dingIndex x - 1) : ℝ) - 2 ≤
      (posCount dingSetB x : ℝ) := by
  set j : ℕ := dingIndex x
  have hj2 : 2 ≤ j := two_le_dingIndex_iff.mpr hx
  have hj1 : 1 ≤ j := by omega
  have hj_sub1 : 1 ≤ j - 1 := by omega
  have hx4 : 4 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨_, hTj_le, hx_lt_Tj1⟩ := dingIndex_spec hx4
  set N : ℕ := ⌊x⌋₊
  have hTj_N : dingTower j ≤ N := (Nat.le_floor_iff hx0).mpr hTj_le
  have hN_lt_Tj1 : N < dingTower (j + 1) :=
    Nat.cast_lt.mp ((Nat.floor_le hx0).trans_lt hx_lt_Tj1)
  have hT_lt : dingTower (j - 1) < dingTower j := strictMono_dingTower (by omega)
  have h4_j : 4 ≤ dingTower j := four_le_dingTower hj1
  have h4_sub : 4 ≤ dingTower (j - 1) := four_le_dingTower hj_sub1
  set S₁ : Set ℕ := dingBlock j ∩ Set.Icc 1 N
  set S₂ : Set ℕ := dingBlock (j - 1) ∩ Set.Icc 1 N
  have hfin_Icc : (Set.Icc 1 N).Finite := Set.finite_Icc 1 N
  have hS₁_sub : S₁ ⊆ dingSetB ∩ Set.Icc 1 N :=
    Set.inter_subset_inter_left _ fun n hn ↦ mem_dingSetB_iff.mpr ⟨j, hj1, hn⟩
  have hS₂_sub : S₂ ⊆ dingSetB ∩ Set.Icc 1 N :=
    Set.inter_subset_inter_left _ fun n hn ↦ mem_dingSetB_iff.mpr ⟨j - 1, hj_sub1, hn⟩
  have hdisj : Disjoint S₁ S₂ :=
    (pairwiseDisjoint_dingBlock (Set.mem_univ j) (Set.mem_univ (j - 1)) (by omega)).mono
      Set.inter_subset_left Set.inter_subset_left
  have hcount_ge : S₁.ncard + S₂.ncard ≤ posCount dingSetB x := by
    rw [posCount_def, Dynamics.prefixCardIcc_def,
      ← Set.ncard_union_eq hdisj (hfin_Icc.subset Set.inter_subset_right)
        (hfin_Icc.subset Set.inter_subset_right)]
    exact Set.ncard_le_ncard (Set.union_subset hS₁_sub hS₂_sub)
      (hfin_Icc.subset Set.inter_subset_right)
  have hS₁_eq : S₁ = {n : ℕ | oddPrimorial j ∣ n ∧ dingTower j ≤ n ∧ n ≤ N} := by
    ext n
    simp only [S₁, Set.mem_inter_iff, mem_dingBlock_iff, Set.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hdvd, hlo, _⟩, _, hhi⟩ ↦ ⟨hdvd, hlo, hhi⟩,
      fun ⟨hdvd, hlo, hhi⟩ ↦ ⟨⟨hj1, hdvd, hlo, hhi.trans_lt hN_lt_Tj1⟩, by omega, hhi⟩⟩
  have hS₂_eq : S₂ =
      {n : ℕ | oddPrimorial (j - 1) ∣ n ∧ dingTower (j - 1) ≤ n ∧ n ≤ dingTower j - 1} := by
    ext n
    have hj_add : j - 1 + 1 = j := by omega
    simp only [S₂, Set.mem_inter_iff, mem_dingBlock_iff, hj_add, Set.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hdvd, hlo, hlt⟩, _, _⟩ ↦ ⟨hdvd, hlo, by omega⟩,
      fun ⟨hdvd, hlo, hhi⟩ ↦ ⟨⟨hj_sub1, hdvd, hlo, by omega⟩, by omega, by omega⟩⟩
  have hS₁_card : S₁.ncard = N / oddPrimorial j - (dingTower j - 1) / oddPrimorial j := by
    rw [hS₁_eq]
    exact ncard_dvd_Icc (oddPrimorial_pos j) (by omega)
  have hS₂_card : S₂.ncard =
      (dingTower j - 1) / oddPrimorial (j - 1) -
        (dingTower (j - 1) - 1) / oddPrimorial (j - 1) := by
    rw [hS₂_eq]
    exact ncard_dvd_Icc (oddPrimorial_pos (j - 1)) (by omega)
  have hb₁ :=
    sub_div_sub_one_lt_cast_div_sub (oddPrimorial_pos j) (by omega : 1 ≤ dingTower j) hTj_le
  have hb₂ := sub_div_sub_one_lt_cast_div_sub_nat (oddPrimorial_pos (j - 1))
    (by omega : 1 ≤ dingTower (j - 1)) hT_lt
  rw [← hS₁_card] at hb₁
  rw [← hS₂_card] at hb₂
  have hcount_cast : (S₁.ncard : ℝ) + (S₂.ncard : ℝ) ≤ (posCount dingSetB x : ℝ) := by
    exact_mod_cast hcount_ge
  linarith

/-- Combined single-denominator lower bound on $\mathscr{B}(x)$: for every $x \ge 65536$,
$$\frac{x - 2^{2^{(j(x)-1)^2}}}{d_{j(x)}} - 2 \le \mathscr{B}(x).$$ -/
theorem posCount_dingSetB_ge_combined {x : ℝ} (hx : 65536 ≤ x) :
    (x - (dingTower (dingIndex x - 1) : ℝ)) / (oddPrimorial (dingIndex x) : ℝ) - 2 ≤
      (posCount dingSetB x : ℝ) := by
  set j : ℕ := dingIndex x
  have hT_le : (dingTower (j - 1) : ℝ) ≤ (dingTower j : ℝ) :=
    Nat.cast_le.mpr (strictMono_dingTower.monotone (Nat.sub_le j 1))
  have hd_pos : (0 : ℝ) < (oddPrimorial (j - 1) : ℝ) :=
    Nat.cast_pos.mpr (oddPrimorial_pos (j - 1))
  have hd_le : (oddPrimorial (j - 1) : ℝ) ≤ (oddPrimorial j : ℝ) :=
    Nat.cast_le.mpr (oddPrimorial_mono (Nat.sub_le j 1))
  have hdiv_le :
      ((dingTower j : ℝ) - (dingTower (j - 1) : ℝ)) / (oddPrimorial j : ℝ) ≤
        ((dingTower j : ℝ) - (dingTower (j - 1) : ℝ)) / (oddPrimorial (j - 1) : ℝ) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hT_le) hd_pos hd_le
  have hsplit : (x - (dingTower (j - 1) : ℝ)) / (oddPrimorial j : ℝ) =
      (x - (dingTower j : ℝ)) / (oddPrimorial j : ℝ) +
        ((dingTower j : ℝ) - (dingTower (j - 1) : ℝ)) / (oddPrimorial j : ℝ) := by ring
  linarith [posCount_dingSetB_ge_two_block hx]

private lemma eventually_mul_exp_lt_log (K : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      K * Real.exp (3 * Real.sqrt (Real.log (Real.log x)) * Real.log (Real.log (Real.log x))) <
        Real.log x := by
  let s : ℝ → ℝ := fun x ↦ Real.sqrt (Real.log (Real.log x))
  have hll : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hs : Filter.Tendsto s Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hll
  have hexp_s : Filter.Tendsto (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * (s x) ^ 2))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hs))
  filter_upwards [Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
    hll.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
    hs.eventually (Filter.eventually_ge_atTop (max 2 (24 * Real.log 12))),
    hexp_s.eventually (Filter.eventually_gt_atTop (max K 1))]
    with x hu2 hv4 hs_big hexp_big
  set u : ℝ := Real.log x
  set v : ℝ := Real.log u
  have hu_pos : 0 < u := by linarith
  have hv_nonneg : 0 ≤ v := by linarith
  have hs_pos : 0 < s x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hs_big)
  have hs24 : 24 * Real.log 12 ≤ s x := (le_max_right _ _).trans hs_big
  have hs_sq : (s x) ^ 2 = v := Real.sq_sqrt hv_nonneg
  have hlog_v : Real.log v = 2 * Real.log (s x) := by
    rw [← hs_sq, Real.log_pow]; push_cast; rfl
  have hlog_s : Real.log (s x) ≤ Real.log 12 + (s x / 12 - 1) := by
    have heq : s x = 12 * (s x / 12) := by ring
    conv_lhs => rw [heq]
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < s x / 12)]
  have hexp_le :
      Real.exp (3 * s x * Real.log v) ≤ Real.exp ((3 / 4 : ℝ) * (s x) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hlog_v]
    have hmul : 3 * s x * (2 * Real.log (s x)) ≤
        6 * s x * (Real.log 12 + (s x / 12 - 1)) := by
      have h6 : 0 ≤ 6 * s x := by positivity
      nlinarith
    nlinarith
  have hK_lt : K < Real.exp ((1 / 4 : ℝ) * (s x) ^ 2) :=
    (le_max_left K 1).trans_lt hexp_big
  set E : ℝ := Real.exp (3 * s x * Real.log v)
  calc K * E
      < Real.exp ((1 / 4 : ℝ) * (s x) ^ 2) * E :=
        mul_lt_mul_of_pos_right hK_lt (Real.exp_pos _)
    _ ≤ Real.exp ((1 / 4 : ℝ) * (s x) ^ 2) * Real.exp ((3 / 4 : ℝ) * (s x) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp ((s x) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    _ = u := by rw [hs_sq, Real.exp_log hu_pos]

/-- Explicit eventual lower bound on $\mathscr{B}(x)$: for all sufficiently large
$x \in \mathbb{R}$,
$$\frac{1}{2} \cdot \frac{x}{\exp(3 \sqrt{\log \log x} \log \log \log x)} \le \mathscr{B}(x).$$ -/
theorem eventually_half_div_exp_le_posCount_dingSetB :
    ∀ᶠ x : ℝ in Filter.atTop,
      (1 / 2 : ℝ) *
        (x / Real.exp (3 * Real.sqrt (Real.log (Real.log x)) *
          Real.log (Real.log (Real.log x)))) ≤
        (posCount dingSetB x : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (65536 : ℝ),
    eventually_oddPrimorial_dingIndex_le_exp,
    eventually_mul_exp_lt_log 8] with x hx hd_le h8
  set E : ℝ := Real.exp (3 * Real.sqrt (Real.log (Real.log x)) * Real.log (Real.log (Real.log x)))
  have hE_pos : 0 < E := Real.exp_pos _
  have hx_pos : 0 < x := by linarith
  have hsqrt_le : Real.sqrt x ≤ (1 / 4 : ℝ) * x := by
    have h4 : 0 ≤ (1 / 4 : ℝ) * x := by linarith
    rw [← Real.sqrt_sq h4]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hT_lt : (dingTower (dingIndex x - 1) : ℝ) < (1 / 4 : ℝ) * x :=
    (dingTower_dingIndex_sub_one_lt_sqrt hx).trans_le hsqrt_le
  have hnum : (3 / 4 : ℝ) * x ≤ x - (dingTower (dingIndex x - 1) : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (oddPrimorial (dingIndex x) : ℝ) :=
    Nat.cast_pos.mpr (oddPrimorial_pos (dingIndex x))
  have hdiv : ((3 / 4 : ℝ) * x) / E ≤
      (x - (dingTower (dingIndex x - 1) : ℝ)) / (oddPrimorial (dingIndex x) : ℝ) := by
    calc ((3 / 4 : ℝ) * x) / E
        ≤ (x - (dingTower (dingIndex x - 1) : ℝ)) / E :=
          div_le_div_of_nonneg_right hnum hE_pos.le
      _ ≤ (x - (dingTower (dingIndex x - 1) : ℝ)) / (oddPrimorial (dingIndex x) : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hd_pos hd_le
  have hlog_lt_x : Real.log x < x := by
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  have h8_div : 8 ≤ x / E := (le_div_iff₀ hE_pos).mpr (by linarith)
  have hcomb := posCount_dingSetB_ge_combined hx
  have hrew : ((3 / 4 : ℝ) * x) / E = (3 / 4 : ℝ) * (x / E) := by ring
  linarith

/-- Asymptotic $\gg$ lower bound on $\mathscr{B}(x)$:
$x / \exp(3 \sqrt{\log \log x} \log \log \log x) = O(\mathscr{B}(x))$ as $x \to \infty$. -/
theorem div_exp_isBigO_posCount_dingSetB :
    (fun x : ℝ ↦
      x / Real.exp (3 * Real.sqrt (Real.log (Real.log x)) *
        Real.log (Real.log (Real.log x)))) =O[Filter.atTop]
    (fun x : ℝ ↦ (posCount dingSetB x : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
    eventually_half_div_exp_le_posCount_dingSetB] with x hx0 hle
  have hnonneg : 0 ≤ x / Real.exp (3 * Real.sqrt (Real.log (Real.log x)) *
      Real.log (Real.log (Real.log x))) :=
    div_nonneg hx0 (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end DingSetBLowerBound

/-! ### Part 3: Product growth $\mathscr{A}(\log x / \log 2)\mathscr{B}(x) > c x$ and
non-$O(x / \log x)$ density -/

section ProductLowerBound

/-- Explicit eventual lower bound on $\mathscr{A}(\log x / \log 2)\mathscr{B}(x)$: for all
sufficiently large $x \in \mathbb{R}$,
$$\frac{1}{4} \cdot
  \frac{x \log x}{\exp(3 \sqrt{\log \log x} \log \log \log x)} \le
  \mathscr{A}(\log x / \log 2)\mathscr{B}(x).$$ -/
theorem eventually_quarter_mul_log_div_exp_le_posCount_mul :
    ∀ᶠ x : ℝ in Filter.atTop,
      (1 / 4 : ℝ) *
        (x * Real.log x /
          Real.exp (3 * Real.sqrt (Real.log (Real.log x)) *
            Real.log (Real.log (Real.log x)))) ≤
        (posCount dingSetA (Real.log x / Real.log 2) : ℝ) * (posCount dingSetB x : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ),
    eventually_half_div_exp_le_posCount_dingSetB] with x hx4 hB
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog4 : 2 * Real.log 2 ≤ Real.log x := by
    have h4 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hdiv_ge2 : 2 ≤ Real.log x / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlog4
  have hlog_le_div : Real.log x ≤ Real.log x / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
  have hA : (1 / 2 : ℝ) * Real.log x ≤ (posCount dingSetA (Real.log x / Real.log 2) : ℝ) := by
    rw [posCount_dingSetA]
    have hfl := Nat.sub_one_lt_floor (Real.log x / Real.log 2)
    linarith
  set E : ℝ := Real.exp (3 * Real.sqrt (Real.log (Real.log x)) * Real.log (Real.log (Real.log x)))
  have hmul := mul_le_mul hA hB (by positivity) (Nat.cast_nonneg _)
  calc (1 / 4 : ℝ) * (x * Real.log x / E)
      = ((1 / 2 : ℝ) * Real.log x) * ((1 / 2 : ℝ) * (x / E)) := by ring
    _ ≤ (posCount dingSetA (Real.log x / Real.log 2) : ℝ) * (posCount dingSetB x : ℝ) := hmul

/-- Asymptotic $\gg$ lower bound on the counting product:
$x \log x / \exp(3 \sqrt{\log \log x} \log \log \log x) =
O\bigl(\mathscr{A}(\log x / \log 2)\mathscr{B}(x)\bigr)$ as $x \to \infty$. -/
theorem mul_log_div_exp_isBigO_posCount_mul :
    (fun x : ℝ ↦
      x * Real.log x /
        Real.exp (3 * Real.sqrt (Real.log (Real.log x)) *
          Real.log (Real.log (Real.log x)))) =O[Filter.atTop]
    (fun x : ℝ ↦
      (posCount dingSetA (Real.log x / Real.log 2) : ℝ) * (posCount dingSetB x : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    eventually_quarter_mul_log_div_exp_le_posCount_mul] with x hx1 hle
  have hnonneg : 0 ≤ x * Real.log x /
      Real.exp (3 * Real.sqrt (Real.log (Real.log x)) * Real.log (Real.log (Real.log x))) :=
    div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hx1)) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  linarith

/-- For every constant $c \in \mathbb{R}$, eventually
$$c x < \frac{x \log x}{\exp(3 \sqrt{\log \log x} \log \log \log x)}$$
as $x \to \infty$. -/
theorem eventually_mul_lt_mul_log_div_exp (c : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      c * x <
        x * Real.log x /
          Real.exp (3 * Real.sqrt (Real.log (Real.log x)) *
            Real.log (Real.log (Real.log x))) := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), eventually_mul_exp_lt_log c] with x hx hlt
  set E : ℝ := Real.exp (3 * Real.sqrt (Real.log (Real.log x)) * Real.log (Real.log (Real.log x)))
  have hc_lt : c < Real.log x / E := (lt_div_iff₀ (Real.exp_pos _)).mpr hlt
  calc c * x < (Real.log x / E) * x := mul_lt_mul_of_pos_right hc_lt hx
    _ = x * Real.log x / E := by ring

/-- Eventually $x < x \log x / \exp(3 \sqrt{\log \log x} \log \log \log x)$ as $x \to \infty$. -/
theorem eventually_self_lt_mul_log_div_exp :
    ∀ᶠ x : ℝ in Filter.atTop,
      x <
        x * Real.log x /
          Real.exp (3 * Real.sqrt (Real.log (Real.log x)) *
            Real.log (Real.log (Real.log x))) := by
  simpa only [one_mul] using eventually_mul_lt_mul_log_div_exp 1

/-- For every constant $c \in \mathbb{R}$, eventually
$c x < \mathscr{A}(\log x / \log 2)\mathscr{B}(x)$ as $x \to \infty$. -/
theorem eventually_lt_posCount_dingSetA_mul_dingSetB (c : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      c * x <
        (posCount dingSetA (Real.log x / Real.log 2) : ℝ) * (posCount dingSetB x : ℝ) := by
  filter_upwards [eventually_mul_lt_mul_log_div_exp (4 * c),
    eventually_quarter_mul_log_div_exp_le_posCount_mul] with x hlt hle
  linarith

/-- Eventually $x < \mathscr{A}(\log x / \log 2)\mathscr{B}(x)$ as $x \to \infty$. -/
theorem eventually_self_lt_posCount_dingSetA_mul_dingSetB :
    ∀ᶠ x : ℝ in Filter.atTop,
      x < (posCount dingSetA (Real.log x / Real.log 2) : ℝ) * (posCount dingSetB x : ℝ) := by
  simpa only [one_mul] using eventually_lt_posCount_dingSetA_mul_dingSetB 1

/-- For every constant $c \in \mathbb{R}$, $c x < \mathscr{A}(\log x / \log 2)\mathscr{B}(x)$ holds
for arbitrarily large $x \to \infty$. -/
theorem frequently_lt_posCount_dingSetA_mul_dingSetB (c : ℝ) :
    ∃ᶠ x : ℝ in Filter.atTop,
      c * x <
        (posCount dingSetA (Real.log x / Real.log 2) : ℝ) * (posCount dingSetB x : ℝ) :=
  (eventually_lt_posCount_dingSetA_mul_dingSetB c).frequently

/-- Ding's set $\mathscr{B}$ grows strictly faster than $x / \log x$:
$\mathscr{B}(x) \ne O(x / \log x)$ as $x \to \infty$. -/
theorem not_posCount_dingSetB_isBigO_div_log :
    ¬ (fun x : ℝ ↦ (posCount dingSetB x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log x) := by
  intro hO
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hev : ∀ᶠ x : ℝ in Filter.atTop, False := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
      eventually_half_div_exp_le_posCount_dingSetB, hC,
      eventually_mul_exp_lt_log (2 * C)] with x hx2 hlo hhi hlt
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    set E : ℝ := Real.exp (3 * Real.sqrt (Real.log (Real.log x)) * Real.log (Real.log (Real.log x)))
    have hE_pos : 0 < E := Real.exp_pos _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg hx_pos.le hlog_pos.le)] at hhi
    have hineq : (1 / 2 : ℝ) * (x / E) ≤ C * (x / Real.log x) := hlo.trans hhi
    have h1 : x * Real.log x ≤ (2 * C * E) * x := by
      have hm := mul_le_mul_of_nonneg_right hineq (mul_nonneg hE_pos.le hlog_pos.le)
      have hleft : (1 / 2 : ℝ) * (x / E) * (E * Real.log x) = (1 / 2 : ℝ) * (x * Real.log x) := by
        field_simp [hE_pos.ne']
      have hright : C * (x / Real.log x) * (E * Real.log x) = C * E * x := by
        field_simp [hlog_pos.ne']
      linarith
    have h2 : Real.log x ≤ (2 * C) * E := le_of_mul_le_mul_right (by linarith) hx_pos
    linarith
  exact (hev.exists).elim fun _ h ↦ h

end ProductLowerBound

end Papers.arxiv_2205_08511
