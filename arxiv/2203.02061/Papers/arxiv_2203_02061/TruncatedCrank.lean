module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca, "Dyson's
   crank and unimodal compositions", arXiv:2203.02061 (v1), https://arxiv.org/abs/2203.02061.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02061.AndrewsMercaBounds
public import Papers.arxiv_2203_02061.CrankDecomposition
public import Papers.arxiv_2203_02061.UnimodalIdentity
public import Papers.arxiv_2203_02061.XiaZhaoCombinatorial

/-!
# Truncated Pentagonal Crank–Unimodal Identities, Inequalities, and Decompositions

This module proves the main identities, linear inequalities, and bilateral/unilateral series
decompositions connecting Dyson's crank counts $C_m(n)$, unimodal composition counts $u_m(n)$,
Andrews–Merca's partition function $M_k(n)$, and Xia–Zhao's partition function
$\widetilde{P}_k(n)$ from Cristina Ballantine and Mircea Merca, *Dyson's crank and unimodal
compositions* (`arXiv:2203.02061v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_02061.truncated_crank_andrews_merca_series`,
  `truncated_crank_andrews_merca`: truncated pentagonal crank–unimodal convolution identity
  with $M_k(n)$.
* `Papers.arxiv_2203_02061.truncated_crank_andrews_merca_nonneg`,
  `truncated_crank_andrews_merca_pos_iff`,
  `corollary_one_three_strict_boundary_counterexamples`,
  `truncated_crank_inequality_k_one`, `truncated_crank_inequality_k_two`,
  `truncated_crank_inequality_k_three`: infinite family of linear inequalities, exact strict
  positivity characterization, boundary counterexamples, and explicit $k = 1, 2, 3$ cases.
* `Papers.arxiv_2203_02061.truncated_crank_xia_zhao_series`,
  `truncated_crank_xia_zhao`, `truncated_crank_xia_zhao_nonneg`: truncated pentagonal
  crank–unimodal convolution identity and linear inequalities with $\widetilde{P}_k(n)$.
* `Papers.arxiv_2203_02061.eventually_truncated_unimodal_eq_crankCount`: analytic $k \to \infty$
  stabilization of the truncated pentagonal sum to $C_m(n)$.
* `Papers.arxiv_2203_02061.hasSum_unimodalCount_crank_mul_add`,
  `unimodalCount_eq_tsum_crank_mul_add`: unilateral series decomposition of $u_m(n)$ in terms of
  $C_m$ and $M_k + \widetilde{P}_k$.
* `Papers.arxiv_2203_02061.joint_intended_domain_nonvacuity`: joint non-degenerate verification
  across $m \in \{0, 1, 2\}$ on $(k, n) = (2, 17)$.

## Source correspondence

* `main.tex` lines 221–227, 444–455: `truncated_crank_andrews_merca_series`,
  `truncated_crank_andrews_merca`.
* `main.tex` lines 232–246: `truncated_crank_andrews_merca_nonneg`,
  `truncated_crank_andrews_merca_pos_iff`, `truncated_crank_inequality_k_one`,
  `truncated_crank_inequality_k_two`, `truncated_crank_inequality_k_three`.
* `main.tex` lines 263–280, 457–482: `truncated_crank_xia_zhao_series`,
  `truncated_crank_xia_zhao`, `truncated_crank_xia_zhao_nonneg`.
* `main.tex` lines 282–290 (, Eq. ):
  `eventually_truncated_unimodal_eq_crankCount` (complementing Section 5's combinatorial proof
  `hasSum_crankCount_unimodal` / `crankCount_eq_tsum_unimodal` in `CrankDecomposition.lean`).
* `main.tex` lines 298–306 (, Eq. ):
  `hasSum_unimodalCount_crank_mul_add`, `unimodalCount_eq_tsum_crank_mul_add`.

## Formalization Notes

* In `main.tex` line 237 (`arXiv:2203.02061v1`), strict inequality in the first corollary is
  stated uniformly for $n \ge k(3k+1)/2$. While non-strict inequality $\ge 0$ holds for all
  $k, n \ge 1$ and $m \in \{0, 1, 2\}$, and strict inequality holds for all $n \ge k(3k+1)/2$
  when $m = 1$, the convolution vanishes at $(m, n) = (0, k(3k+1)/2)$ (since $C_0(0) = 0$) and at
  $(m, n) = (2, k(3k+1)/2 + 1)$ (since $C_2(1) = -1$ and $M_k(N_k + 1) = M_k(N_k) = 1$). Both
  boundary exceptions and the exact if-and-only-if strictness condition are proved below; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_02061

open Finset PowerSeries

/-! ### Truncated Andrews–Merca Crank–Unimodal Identity and Inequalities -/

private theorem coeff_X_pow_mul_unimodalSeries (m d n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X : ℤ⟦X⟧) ^ d * unimodalSeries m) =
      Int.extendZero (fun r ↦ (unimodalCount m r : ℤ)) ((n : ℤ) - (d : ℤ)) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_unimodalSeries, Int.extendZero_of_nonneg _ (by omega),
      show (n : ℤ) - (d : ℤ) = ((n - d : ℕ) : ℤ) by omega, Int.toNat_natCast]
  · rw [Int.extendZero_of_neg _ (by omega)]

/-- Formal power-series identity multiplying the Andrews–Merca truncated pentagonal series by
$\sum_{n=0}^\infty C_m(n) X^n$ for $k \ge 1$ and $m \in \{0, 1, 2\}$. -/
theorem truncated_crank_andrews_merca_series {k m : ℕ} (hk : 1 ≤ k)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    (-1 : ℤ⟦X⟧) ^ (k - 1) *
        (unimodalSeries m *
          (∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
            (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) -
          crankSeries m) =
      crankSeries m * andrewsMercaSeries k := by
  have hmul := congrArg (· * crankSeries m) (andrews_merca_truncated_pentagonal_series hk)
  have hbridge := unimodalSeries_eq_partitionSeries_mul_crankSeries hm
  calc (-1 : ℤ⟦X⟧) ^ (k - 1) *
          (unimodalSeries m *
            (∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
              (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) -
            crankSeries m)
      = (-1 : ℤ⟦X⟧) ^ (k - 1) *
          ((Nat.Partition.partitionSeries ℤ * crankSeries m) *
            (∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
              (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j)) -
          (-1 : ℤ⟦X⟧) ^ (k - 1) * crankSeries m := by
          rw [hbridge]; ring
    _ = ((-1 : ℤ⟦X⟧) ^ (k - 1) * Nat.Partition.partitionSeries ℤ *
          (∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
            (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j)) * crankSeries m -
          (-1 : ℤ⟦X⟧) ^ (k - 1) * crankSeries m := by ring
    _ = ((-1 : ℤ⟦X⟧) ^ (k - 1) + andrewsMercaSeries k) * crankSeries m -
          (-1 : ℤ⟦X⟧) ^ (k - 1) * crankSeries m := by rw [hmul]
    _ = crankSeries m * andrewsMercaSeries k := by ring

/-- Truncated pentagonal identity relating Dyson's crank counts $C_m(n)$, unimodal composition
counts $u_m$, and Andrews–Merca's partition function $M_k$ for all $k \ge 1$, $n \ge 0$, and
$m \in \{0, 1, 2\}$. -/
theorem truncated_crank_andrews_merca {k m : ℕ} (hk : 1 ≤ k)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) (n : ℕ) :
    (-1 : ℤ) ^ k *
        (crankCount m n -
          ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
            (j.negOnePow : ℤ) *
              Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                ((n : ℤ) - j * (3 * j - 1) / 2)) =
      ∑ j ∈ Finset.range (n + 1), crankCount m j * (andrewsMercaCount k (n - j) : ℤ) := by
  have hc := congrArg (PowerSeries.coeff n) (truncated_crank_andrews_merca_series hk hm)
  have hC : (PowerSeries.C ((-1 : ℤ) ^ (k - 1)) : ℤ⟦X⟧) = (-1 : ℤ⟦X⟧) ^ (k - 1) := by simp
  rw [← hC, PowerSeries.coeff_C_mul, map_sub, coeff_crankSeries, Finset.mul_sum, map_sum,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hsum :
      (∑ x ∈ Finset.Icc (1 - (k : ℤ)) k,
        PowerSeries.coeff n
          (unimodalSeries m * ((x.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal x))) =
      ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
        (j.negOnePow : ℤ) *
          Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
            ((n : ℤ) - j * (3 * j - 1) / 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm :
        unimodalSeries m * ((j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) =
          PowerSeries.C (j.negOnePow : ℤ) *
            ((PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j * unimodalSeries m) := by
      rw [zsmul_eq_mul, show ((j.negOnePow : ℤ) : ℤ⟦X⟧) = PowerSeries.C (j.negOnePow : ℤ) by simp]
      ring
    rw [hterm, PowerSeries.coeff_C_mul, coeff_X_pow_mul_unimodalSeries, natCast_pentagonal]
  rw [hsum] at hc
  have hpow : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  calc -((-1 : ℤ) ^ (k - 1)) *
          (crankCount m n -
            ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
              (j.negOnePow : ℤ) *
                Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                  ((n : ℤ) - j * (3 * j - 1) / 2))
      = (-1 : ℤ) ^ (k - 1) *
          ((∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
              (j.negOnePow : ℤ) *
                Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                  ((n : ℤ) - j * (3 * j - 1) / 2)) -
            crankCount m n) := by ring
    _ = ∑ x ∈ Finset.range (n + 1),
          PowerSeries.coeff x (crankSeries m) * PowerSeries.coeff (n - x) (andrewsMercaSeries k) :=
        hc
    _ = ∑ j ∈ Finset.range (n + 1), crankCount m j * (andrewsMercaCount k (n - j) : ℤ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_crankSeries, coeff_andrewsMercaSeries]

/-- Non-strict truncated pentagonal linear inequalities for $C_m(n)$ and $u_m$ for all $k, n \ge 1$
and $m \in \{0, 1, 2\}$. -/
theorem truncated_crank_andrews_merca_nonneg {k n m : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    0 ≤ (-1 : ℤ) ^ k *
        (crankCount m n -
          ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
            (j.negOnePow : ℤ) *
              Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                ((n : ℤ) - j * (3 * j - 1) / 2)) := by
  rw [truncated_crank_andrews_merca hk hm n]
  exact convCrankAM_nonneg hk hn hm

/-- Necessary and sufficient strict-inequality characterization above the pentagonal threshold
$n \ge k(3k+1)/2$ for $k \ge 1$ and $m \in \{0, 1, 2\}$. -/
theorem truncated_crank_andrews_merca_pos_iff {k n m : ℕ} (hk : 1 ≤ k)
    (hn : k * (3 * k + 1) / 2 ≤ n) (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    0 < (-1 : ℤ) ^ k *
        (crankCount m n -
          ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
            (j.negOnePow : ℤ) *
              Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                ((n : ℤ) - j * (3 * j - 1) / 2)) ↔
      (m = 0 → k * (3 * k + 1) / 2 < n) ∧ (m = 2 → n ≠ k * (3 * k + 1) / 2 + 1) := by
  rw [truncated_crank_andrews_merca hk hm n]
  exact convCrankAM_pos_iff hk hn hm

/-- Boundary counterexamples showing that at $(m, n) = (0, k(3k+1)/2)$ and at
$(m, n) = (2, k(3k+1)/2 + 1)$ for every $k \ge 1$ (in particular $(m, k, n) = (0, 1, 2)$ and
$(m, k, n) = (2, 1, 3)$), the threshold hypothesis $n \ge k(3k+1)/2$ holds while the truncated
expression equals $0$ rather than being strictly positive. -/
theorem corollary_one_three_strict_boundary_counterexamples :
    (∀ {k : ℕ}, 1 ≤ k →
      let N := k * (3 * k + 1) / 2
      k * (3 * k + 1) / 2 ≤ N ∧
        (-1 : ℤ) ^ k *
          (crankCount 0 N -
            ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
              (j.negOnePow : ℤ) *
                Int.extendZero (fun r ↦ (unimodalCount 0 r : ℤ))
                  ((N : ℤ) - j * (3 * j - 1) / 2)) = 0) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      let N := k * (3 * k + 1) / 2 + 1
      k * (3 * k + 1) / 2 ≤ N ∧
        (-1 : ℤ) ^ k *
          (crankCount 2 N -
            ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
              (j.negOnePow : ℤ) *
                Int.extendZero (fun r ↦ (unimodalCount 2 r : ℤ))
                  ((N : ℤ) - j * (3 * j - 1) / 2)) = 0) := by
  refine ⟨fun {k} hk ↦ ⟨le_rfl, ?_⟩, fun {k} hk ↦ ⟨Nat.le_succ _, ?_⟩⟩
  · rw [truncated_crank_andrews_merca hk (by decide)]
    exact convCrankAM_zero_threshold hk
  · rw [truncated_crank_andrews_merca hk (by decide)]
    exact convCrankAM_two_threshold_add_one hk

/-- Special case $k = 1$: $u_m(n) - u_m(n - 1) \ge C_m(n)$ for all $n \ge 1$ and
$m \in \{0, 1, 2\}$. -/
theorem truncated_crank_inequality_k_one {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    crankCount m n ≤ (unimodalCount m n : ℤ) - (unimodalCount m (n - 1) : ℤ) := by
  have h := truncated_crank_andrews_merca_nonneg (k := 1) le_rfl hn hm
  push_cast at h
  have hIcc : Finset.Icc (0 : ℤ) 1 = ({0, 1} : Finset ℤ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at h
  have h0 : Int.extendZero (fun r ↦ (unimodalCount m r : ℤ)) ((n : ℤ) - 0 * (3 * 0 - 1) / 2) =
      (unimodalCount m n : ℤ) := by
    simp
  have h1 : Int.extendZero (fun r ↦ (unimodalCount m r : ℤ)) ((n : ℤ) - 1 * (3 * 1 - 1) / 2) =
      (unimodalCount m (n - 1) : ℤ) := by
    have hsub : (n : ℤ) - 1 * (3 * 1 - 1) / 2 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hsub, Int.extendZero_natCast]
  have hsgn0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
  have hsgn1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
  rw [h0, h1, hsgn0, hsgn1] at h
  linarith

/-- Special case $k = 2$: $u_m(n) - u_m(n - 1) - u_m(n - 2) + u_m(n - 5) \le C_m(n)$ for all
$n \ge 1$ and $m \in \{0, 1, 2\}$. -/
theorem truncated_crank_inequality_k_two {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    let uExt := Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
    uExt n - uExt ((n : ℤ) - 1) - uExt ((n : ℤ) - 2) + uExt ((n : ℤ) - 5) ≤
      crankCount m n := by
  intro uExt
  have h := truncated_crank_andrews_merca_nonneg (k := 2) (by decide) hn hm
  push_cast at h
  have hIcc : Finset.Icc (-1 : ℤ) 2 = ({-1, 0, 1, 2} : Finset ℤ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  dsimp only [uExt]
  norm_num [Int.negOnePow_def] at h ⊢
  linarith

/-- Special case $k = 3$: $u_m(n) - u_m(n - 1) - u_m(n - 2) + u_m(n - 5) + u_m(n - 7) -
u_m(n - 12) \ge C_m(n)$ for all $n \ge 1$ and $m \in \{0, 1, 2\}$. -/
theorem truncated_crank_inequality_k_three {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    let uExt := Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
    crankCount m n ≤ uExt n - uExt ((n : ℤ) - 1) - uExt ((n : ℤ) - 2) + uExt ((n : ℤ) - 5) +
      uExt ((n : ℤ) - 7) - uExt ((n : ℤ) - 12) := by
  intro uExt
  have h := truncated_crank_andrews_merca_nonneg (k := 3) (by decide) hn hm
  push_cast at h
  have hIcc : Finset.Icc (-2 : ℤ) 3 = ({-2, -1, 0, 1, 2, 3} : Finset ℤ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  dsimp only [uExt]
  norm_num [Int.negOnePow_def] at h ⊢
  linarith

/-! ### Truncated Xia–Zhao Crank–Unimodal Identity and Inequalities -/

/-- Formal power-series identity multiplying the Xia–Zhao truncated pentagonal series by
$\sum_{n=0}^\infty C_m(n) X^n$ for all $k \ge 0$ and $m \in \{0, 1, 2\}$. -/
theorem truncated_crank_xia_zhao_series (k : ℕ) {m : ℕ}
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    (-1 : ℤ⟦X⟧) ^ k *
        (unimodalSeries m *
          (∑ j ∈ Finset.Icc (-(k : ℤ)) k,
            (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) -
          crankSeries m) =
      crankSeries m * xiaZhaoSeries k := by
  have hmul := congrArg (· * crankSeries m) (xiaZhao_truncated_pentagonal_series k)
  have hbridge := unimodalSeries_eq_partitionSeries_mul_crankSeries hm
  have hsq : (-1 : ℤ⟦X⟧) ^ k * (-1 : ℤ⟦X⟧) ^ k = 1 := by
    rw [← mul_pow]; simp
  calc (-1 : ℤ⟦X⟧) ^ k *
          (unimodalSeries m *
            (∑ j ∈ Finset.Icc (-(k : ℤ)) k,
              (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) -
            crankSeries m)
      = (-1 : ℤ⟦X⟧) ^ k *
          ((Nat.Partition.partitionSeries ℤ *
            (∑ j ∈ Finset.Icc (-(k : ℤ)) k,
              (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j)) * crankSeries m -
            crankSeries m) := by
          rw [hbridge]; ring
    _ = (-1 : ℤ⟦X⟧) ^ k *
          ((1 + (-1 : ℤ⟦X⟧) ^ k * xiaZhaoSeries k) * crankSeries m - crankSeries m) := by
          rw [hmul]
    _ = ((-1 : ℤ⟦X⟧) ^ k * (-1 : ℤ⟦X⟧) ^ k) * (crankSeries m * xiaZhaoSeries k) := by ring
    _ = crankSeries m * xiaZhaoSeries k := by rw [hsq, one_mul]

/-- Truncated pentagonal identity relating Dyson's crank counts $C_m(n)$, unimodal composition
counts $u_m$, and Xia–Zhao's partition function $\widetilde{P}_k$ for all $k \ge 1$, $n \ge 0$, and
$m \in \{0, 1, 2\}$. -/
theorem truncated_crank_xia_zhao {k m : ℕ} (hk : 1 ≤ k)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) (n : ℕ) :
    (-1 : ℤ) ^ (k - 1) *
        (crankCount m n -
          ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
            (j.negOnePow : ℤ) *
              Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                ((n : ℤ) - j * (3 * j - 1) / 2)) =
      ∑ j ∈ Finset.range (n + 1), crankCount m j * (xiaZhaoCount k (n - j) : ℤ) := by
  have hc := congrArg (PowerSeries.coeff n) (truncated_crank_xia_zhao_series k hm)
  have hC : (PowerSeries.C ((-1 : ℤ) ^ k) : ℤ⟦X⟧) = (-1 : ℤ⟦X⟧) ^ k := by simp
  rw [← hC, PowerSeries.coeff_C_mul, map_sub, coeff_crankSeries, Finset.mul_sum, map_sum,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hsum :
      (∑ x ∈ Finset.Icc (-(k : ℤ)) k,
        PowerSeries.coeff n
          (unimodalSeries m * ((x.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal x))) =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
        (j.negOnePow : ℤ) *
          Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
            ((n : ℤ) - j * (3 * j - 1) / 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm :
        unimodalSeries m * ((j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) =
          PowerSeries.C (j.negOnePow : ℤ) *
            ((PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j * unimodalSeries m) := by
      rw [zsmul_eq_mul, show ((j.negOnePow : ℤ) : ℤ⟦X⟧) = PowerSeries.C (j.negOnePow : ℤ) by simp]
      ring
    rw [hterm, PowerSeries.coeff_C_mul, coeff_X_pow_mul_unimodalSeries, natCast_pentagonal]
  rw [hsum] at hc
  have hpow : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow] at hc
  calc (-1 : ℤ) ^ (k - 1) *
          (crankCount m n -
            ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
              (j.negOnePow : ℤ) *
                Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                  ((n : ℤ) - j * (3 * j - 1) / 2))
      = -((-1 : ℤ) ^ (k - 1)) *
          ((∑ j ∈ Finset.Icc (-(k : ℤ)) k,
              (j.negOnePow : ℤ) *
                Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                  ((n : ℤ) - j * (3 * j - 1) / 2)) -
            crankCount m n) := by ring
    _ = ∑ x ∈ Finset.range (n + 1),
          PowerSeries.coeff x (crankSeries m) * PowerSeries.coeff (n - x) (xiaZhaoSeries k) := hc
    _ = ∑ j ∈ Finset.range (n + 1), crankCount m j * (xiaZhaoCount k (n - j) : ℤ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_crankSeries, coeff_xiaZhaoSeries]

/-- Non-strict truncated Xia–Zhao linear inequalities for $C_m(n)$ and $u_m$ for all $k, n \ge 1$
and $m \in \{0, 1, 2\}$. -/
theorem truncated_crank_xia_zhao_nonneg {k n m : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    0 ≤ (-1 : ℤ) ^ (k - 1) *
        (crankCount m n -
          ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
            (j.negOnePow : ℤ) *
              Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                ((n : ℤ) - j * (3 * j - 1) / 2)) := by
  rw [truncated_crank_xia_zhao hk hm n]
  exact convCrankXZ_nonneg hk hn hm

/-! ### Analytic Stabilization ($k \to \infty$) and Series Decomposition of $u_m(n)$ -/

/-- Analytic stabilization of the truncated pentagonal sum: for every $n \ge 0$,
$m \in \{0, 1, 2\}$, and every $k \ge n + 1$, the finite pentagonal sum equals $C_m(n)$ identically
because $M_k(n - j) = 0$ for all $0 \le j \le n$. -/
theorem eventually_truncated_unimodal_eq_crankCount {k n m : ℕ} (hkn : n + 1 ≤ k)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
        (j.negOnePow : ℤ) *
          Int.extendZero (fun r ↦ (unimodalCount m r : ℤ)) ((n : ℤ) - j * (3 * j - 1) / 2) =
      crankCount m n := by
  have hk : 1 ≤ k := by omega
  have hid := truncated_crank_andrews_merca hk hm n
  have hzero : ∑ j ∈ Finset.range (n + 1), crankCount m j * (andrewsMercaCount k (n - j) : ℤ) =
      0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hlt : n - j < k * (3 * k + 1) / 2 := by
      have : 2 * k ≤ k * (3 * k + 1) := by nlinarith
      omega
    rw [andrewsMercaCount_eq_zero_of_lt hk hlt]
    simp
  rw [hzero] at hid
  rcases mul_eq_zero.mp hid with hpow | hsub
  · exfalso
    have hunit : IsUnit ((-1 : ℤ) ^ k) := IsUnit.pow k (by decide)
    exact hunit.ne_zero hpow
  · linarith

private theorem negOnePow_neg_natCast (k : ℕ) :
    ((-(k : ℤ)).negOnePow : ℤ) = (-1 : ℤ) ^ k := by
  rw [Int.negOnePow_neg]
  induction k with
  | zero => simp
  | succ r ih =>
    push_cast
    rw [Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, ih]
    simp [pow_succ]

/-- Convergent unilateral series decomposition of $u_m(n)$ in terms of $C_m$ and
$M_k + \widetilde{P}_k$ for all $k \ge 1$, $n \ge 0$, and $m \in \{0, 1, 2\}$. -/
theorem hasSum_unimodalCount_crank_mul_add {k m : ℕ} (hk : 1 ≤ k)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) (n : ℕ) :
    HasSum
      (fun j : ℕ ↦
        Int.extendZero (crankCount m)
            ((n : ℤ) + (k : ℤ) * (3 * (k : ℤ) + 1) / 2 - (j : ℤ)) *
          ((andrewsMercaCount k j : ℤ) + (xiaZhaoCount k j : ℤ)))
      (unimodalCount m n : ℤ) := by
  set Nk : ℕ := k * (3 * k + 1) / 2
  have hNk_cast : (Nk : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) / 2 := by
    have h2 : 2 * (pentagonal (-(k : ℤ)) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) :=
      two_mul_natCast_pentagonal_neg (k : ℤ)
    have hp : pentagonal (-(k : ℤ)) = Nk := by
      rw [pentagonal_neg]
      have hnn : 0 ≤ (k : ℤ) * (3 * (k : ℤ) + 1) / 2 := by positivity
      have hdiv : ((k : ℤ) * (3 * (k : ℤ) + 1) / 2).toNat = k * (3 * k + 1) / 2 := by
        zify
        rw [Int.toNat_of_nonneg hnn]
      exact hdiv
    rw [← hp]
    omega
  set N : ℕ := n + Nk
  have hAM := truncated_crank_andrews_merca hk hm N
  have hXZ := truncated_crank_xia_zhao hk hm N
  have hadd := congrArg₂ (· + ·) hAM hXZ
  have hIcc : Finset.Icc (-(k : ℤ)) k = insert (-(k : ℤ)) (Finset.Icc (1 - (k : ℤ)) k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (-(k : ℤ)) ∉ Finset.Icc (1 - (k : ℤ)) k := by simp only [Finset.mem_Icc]; omega
  have hpow : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hsq : (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (k - 1) = 1 := by
    rw [← mul_pow]; simp
  have hnegk_sgn : ((-(k : ℤ)).negOnePow : ℤ) = (-1 : ℤ) ^ k := negOnePow_neg_natCast k
  have hnegk_arg : (N : ℤ) - (-(k : ℤ)) * (3 * (-(k : ℤ)) - 1) / 2 = (n : ℤ) := by
    have hring : (-(k : ℤ)) * (3 * (-(k : ℤ)) - 1) = (k : ℤ) * (3 * (k : ℤ) + 1) := by ring
    rw [hring, ← hNk_cast]
    push_cast [N]
    ring
  have hLHS :
      (-1 : ℤ) ^ k *
          (crankCount m N -
            ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
              (j.negOnePow : ℤ) *
                Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                  ((N : ℤ) - j * (3 * j - 1) / 2)) +
        (-1 : ℤ) ^ (k - 1) *
          (crankCount m N -
            ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
              (j.negOnePow : ℤ) *
                Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                  ((N : ℤ) - j * (3 * j - 1) / 2)) =
        (unimodalCount m n : ℤ) := by
    rw [hIcc, Finset.sum_insert hnot, hnegk_sgn, hnegk_arg, Int.extendZero_natCast, hpow]
    calc -((-1 : ℤ) ^ (k - 1)) * _ + (-1 : ℤ) ^ (k - 1) * _
        = ((-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (k - 1)) * (unimodalCount m n : ℤ) := by ring
      _ = (unimodalCount m n : ℤ) := by rw [hsq, one_mul]
  rw [hLHS, ← Finset.sum_add_distrib] at hadd
  have hconv :
      (unimodalCount m n : ℤ) =
        ∑ j ∈ Finset.range (N + 1),
          Int.extendZero (crankCount m)
              ((n : ℤ) + (k : ℤ) * (3 * (k : ℤ) + 1) / 2 - (j : ℤ)) *
            ((andrewsMercaCount k j : ℤ) + (xiaZhaoCount k j : ℤ)) := by
    rw [hadd, ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have harg : (n : ℤ) + (k : ℤ) * (3 * (k : ℤ) + 1) / 2 - (j : ℤ) = ((N - j : ℕ) : ℤ) := by
      rw [← hNk_cast]
      omega
    rw [harg, Int.extendZero_natCast, Nat.sub_sub_self (by omega)]
    ring
  rw [hconv]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hneg : (n : ℤ) + (k : ℤ) * (3 * (k : ℤ) + 1) / 2 - (j : ℤ) < 0 := by
    rw [← hNk_cast]
    omega
  rw [Int.extendZero_of_neg _ hneg, zero_mul]

/-- Unilateral `tsum` decomposition $u_m(n) = \sum_{j=0}^\infty C_m(n + k(3k+1)/2 - j)
(M_k(j) + \widetilde{P}_k(j))$ for all $k \ge 1$, $n \ge 0$, and $m \in \{0, 1, 2\}$. -/
theorem unimodalCount_eq_tsum_crank_mul_add {k m : ℕ} (hk : 1 ≤ k)
    (hm : m ∈ ({0, 1, 2} : Finset ℕ)) (n : ℕ) :
    (unimodalCount m n : ℤ) =
      ∑' j : ℕ,
        Int.extendZero (crankCount m)
            ((n : ℤ) + (k : ℤ) * (3 * (k : ℤ) + 1) / 2 - (j : ℤ)) *
          ((andrewsMercaCount k j : ℤ) + (xiaZhaoCount k j : ℤ)) :=
  (hasSum_unimodalCount_crank_mul_add hk hm n).tsum_eq.symm

/-! ### Joint Intended-Domain Non-Vacuity -/

private theorem xiaZhaoCount_two_fourteen_pos : 1 ≤ xiaZhaoCount 2 14 := by
  let p : Nat.Partition 14 := ⟨{3, 3, 3, 2, 2, 1}, by decide, by decide⟩
  rw [xiaZhaoCount_def]
  refine Finset.card_pos.mpr ⟨p, ?_⟩
  rw [mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff]
  refine ⟨?_, 3, by decide, by omega, ?_, by decide⟩
  · intro i hi1 hi2
    interval_cases i <;> decide
  · intro z hz hk
    have hz' : z = 3 ∨ z = 2 ∨ z = 1 := by simpa [p] using hz
    omega

private theorem convCrankXZ_two_seventeen_pos {m : ℕ} (hm : m ∈ ({0, 1, 2} : Finset ℕ)) :
    0 < ∑ j ∈ Finset.range 18, crankCount m j * (xiaZhaoCount 2 (17 - j) : ℤ) := by
  have hp14 : 0 < (xiaZhaoCount 2 14 : ℤ) := Nat.cast_pos.mpr xiaZhaoCount_two_fourteen_pos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · refine Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (crankCount_zero_nonneg j) (Nat.cast_nonneg _))
      ⟨3, by decide, mul_pos (crankCount_zero_pos (by decide)) hp14⟩
  · refine Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (crankCount_one_nonneg j) (Nat.cast_nonneg _))
      ⟨3, by decide, mul_pos (crankCount_one_pos_of_ne_one (by decide)) hp14⟩
  · rw [show (18 : ℕ) = 16 + 1 + 1 by rfl, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_zero, crankCount_two_zero, one_mul, Nat.zero_add, crankCount_two_one,
      neg_one_mul, Nat.reduceSub]
    have hmono : xiaZhaoCount 2 16 ≤ xiaZhaoCount 2 17 :=
      xiaZhaoCount_mono (k := 2) (by decide) (n := 17) (by decide)
    have htail : 0 < ∑ j ∈ Finset.range 16,
        crankCount 2 (j + 1 + 1) * (xiaZhaoCount 2 (17 - (j + 1 + 1)) : ℤ) :=
      Finset.sum_pos'
        (fun j _ ↦ mul_nonneg (crankCount_two_nonneg_of_ne_one (by omega)) (Nat.cast_nonneg _))
        ⟨1, by decide, mul_pos (crankCount_two_pos (by decide)) hp14⟩
    omega

/-- Joint intended-domain non-vacuity check on $(k, n) = (2, 17)$ across all three statistics
$m \in \{0, 1, 2\}$: $2 \le M_2(17)$, $1 \le \widetilde{P}_2(17)$, both the Andrews–Merca and
Xia–Zhao truncated pentagonal expressions are strictly positive, and the unilateral `tsum`
decomposition of $u_m(17)$ holds simultaneously for every $m \in \{0, 1, 2\}$. -/
theorem joint_intended_domain_nonvacuity :
    2 ≤ andrewsMercaCount 2 17 ∧
    1 ≤ xiaZhaoCount 2 17 ∧
    (∀ m ∈ ({0, 1, 2} : Finset ℕ),
      0 < (-1 : ℤ) ^ 2 *
        (crankCount m 17 -
          ∑ j ∈ Finset.Icc (1 - ((2 : ℕ) : ℤ)) (2 : ℕ),
            (j.negOnePow : ℤ) *
              Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                (((17 : ℕ) : ℤ) - j * (3 * j - 1) / 2)) ∧
      0 < (-1 : ℤ) ^ (2 - 1) *
        (crankCount m 17 -
          ∑ j ∈ Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ),
            (j.negOnePow : ℤ) *
              Int.extendZero (fun r ↦ (unimodalCount m r : ℤ))
                (((17 : ℕ) : ℤ) - j * (3 * j - 1) / 2)) ∧
      (unimodalCount m 17 : ℤ) =
        ∑' j : ℕ,
          Int.extendZero (crankCount m)
              ((17 : ℤ) + (2 : ℤ) * (3 * (2 : ℤ) + 1) / 2 - (j : ℤ)) *
            ((andrewsMercaCount 2 j : ℤ) + (xiaZhaoCount 2 j : ℤ))) := by
  refine ⟨two_le_andrewsMercaCount_of_add_two_le (by decide) (by decide), ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, p, hp, _⟩ := section_one_concrete_witnesses
    rw [xiaZhaoCount_def]
    exact Finset.card_pos.mpr ⟨p, hp⟩
  · intro m hm
    refine ⟨?_, ?_, unimodalCount_eq_tsum_crank_mul_add (by decide) hm 17⟩
    · rw [truncated_crank_andrews_merca_pos_iff (k := 2) (n := 17) (by decide) (by decide) hm]
      omega
    · rw [truncated_crank_xia_zhao (k := 2) (by decide) hm 17]
      exact convCrankXZ_two_seventeen_pos hm

end Papers.arxiv_2203_02061
