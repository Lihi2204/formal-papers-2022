module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2210_07754.AuxiliaryLemmas
public import Papers.arxiv_2210_07754.TypesAndEntropy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamming/List-Recovery Ball Volumes, Random Covering Lemmas, and Simplex Nets

Formalization under standard Lean axioms of the non-asymptotic ball-volume bounds, probabilistic
covering lemmas, and simplex $\ell_\infty$-net construction for `arXiv:2210.07754`.

## Main declarations

* **Tight binomial and Hamming/list-recovery ball volume bounds**:
  `two_mul_choose_le_rpow_binEntropy`, `rpow_listRecEntropyBase_eq`,
  `listRecBallVolume_lower_bound`, `card_listRecBall_lower_bound`,
  `hammingBallVolume_lower_bound`, `listRecBallVolume_upper_bound`,
  `card_listRecBall_upper_bound`, `hammingBallVolume_upper_bound`,
  `vol_bound_counterexample_gt_threshold`.
* **Double-counting finite covering and Hamming/list-recovery coverings**:
  `exists_finset_covering_of_uniform_ball`, `card_listRecCenters_eq`,
  `exists_listRecCovering`, `exists_hammingCovering`,
  `exists_listRecCovering_real`, `exists_hammingCovering_real`,
  `cov_listRec_noninteger_counterexample`.
* **Probability simplex $\ell_\infty$-net (`sec-list-dec-qary-ub.tex:64-67`)**:
  `exists_stdSimplex_linf_net`.

## Source correspondence

* `app-aux-lem.tex`:
  * `\label{lem:vol-bound}`: `listRecBallVolume_lower_bound`, `hammingBallVolume_lower_bound`,
    `listRecBallVolume_upper_bound`, `hammingBallVolume_upper_bound`,
    `vol_bound_counterexample_gt_threshold`.
  * `\label{lem:cov}`: `exists_hammingCovering`, `exists_hammingCovering_real`.
  * `\label{lem:cov-list-rec}`: `exists_listRecCovering`, `exists_listRecCovering_real`,
    `cov_listRec_noninteger_counterexample`.
* `sec-list-dec-qary-ub.tex` (lines 64–67):
  * `exists_stdSimplex_linf_net`.

## Formalization Notes

1. In `\label{lem:vol-bound}` (`app-aux-lem.tex:50-65`), the stated upper bounds
   $|\bham(\mathbf{q}, nw)| \le nw \cdot q^{n H_q(w)}$ and
   $|\blr(\mathcal{Y}_\ell, nw)| \le nw \cdot q^{n H_{q,\ell}(w)}$ fail when $w > (q - \ell) / q$
   (`vol_bound_counterexample_gt_threshold` exhibits $(q, \ell, n, m) = (2, 1, 10, 9)$, where
   $1 \le nw \le n - 1$ holds yet $10 \cdot \frac{9}{10} \cdot 2^{10 H_2(9/10)} < 1023$).
2. In `\label{lem:cov}` and `\label{lem:cov-list-rec}` (`app-aux-lem.tex:67-140`), the statements
   omit the hypotheses $1 \le nw \le n - 1$ and $nw \in \mathbb{N}$ inherited from
   `\label{lem:binom-coeff-bound}` and `\label{lem:vol-bound}`
   (`cov_listRec_noninteger_counterexample` shows that at $n = 2, q = 2, \ell = 1, w = 49/100$,
   every covering requires $K \ge 4$ centers while the stated upper bound is $< 4$).
-/

public section

namespace Papers.arxiv_2210_07754

open Finset Function Real Set TauCeti

/-! ### 1. Tight Binomial Bound and Hamming/List-Recovery Volume Bounds -/

section VolumeBounds

private lemma rpow_binEntropy_eq_inv_pow_mul_pow {n m : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2)) =
      (((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m))⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hm0.trans hmn)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnm_pos : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
  let p : ℝ := (m : ℝ) / n
  have hp0 : 0 < p := div_pos hm_pos hn0
  have h1mp_eq : 1 - p = ((n - m : ℕ) : ℝ) / n := by
    dsimp [p]; rw [Nat.cast_sub hmn.le]; field_simp [hn0.ne']
  have hp1 : 0 < 1 - p := h1mp_eq ▸ div_pos hnm_pos hn0
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog_eq :
      Real.log ((2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2))) =
        Real.log ((((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m))⁻¹) := by
    rw [Real.log_rpow zero_lt_two, Real.log_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have hnp : (n : ℝ) * p = m := mul_div_cancel₀ _ hn0.ne'
    have hn1p : (n : ℝ) * (1 - p) = ((n - m : ℕ) : ℝ) := by
      rw [h1mp_eq, mul_div_cancel₀ _ hn0.ne']
    rw [mul_div_assoc', div_mul_cancel₀ _ hlog2]
    dsimp only [p] at hnp hn1p
    linear_combination -Real.log ((m : ℝ) / n) * hnp - Real.log (1 - (m : ℝ) / n) * hn1p
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    hlog_eq

/-- Tight binomial bound: for `1 ≤ m` and `m ≤ n - 1`,
`2 * n.choose m ≤ 2 ^ (n * (binEntropy (m / n) / log 2))`. -/
theorem two_mul_choose_le_rpow_binEntropy {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    2 * (n.choose m : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2)) := by
  have hn2 : 2 ≤ n := by omega
  have hmn_lt : m < n := by omega
  have hnm1 : 1 ≤ n - m := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  let p : ℝ := (m : ℝ) / n
  have hp0 : 0 < p := div_pos (by positivity) hn0
  have h1mp_eq : 1 - p = ((n - m : ℕ) : ℝ) / n := by
    dsimp [p]; rw [Nat.cast_sub hmn_lt.le]; field_simp [hn0.ne']
  have hp1 : 0 < 1 - p := h1mp_eq ▸ div_pos (by exact_mod_cast hnm1) hn0
  let T : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k))
  have hbinom : ∑ k ∈ Finset.range (n + 1), T k = 1 := by
    have h := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by dsimp [T]; ring).trans h.symm
  have hsub : ({m - 1, m, m + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    rcases hk with rfl | rfl | rfl <;> omega
  have hsum3 : T (m - 1) + T m + T (m + 1) ≤ 1 := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := T) hsub fun k _ _ ↦ by
      dsimp only [T]; positivity
    have h12 : m - 1 ≠ m := by omega
    have h13 : m - 1 ≠ m + 1 := by omega
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp),
      Finset.sum_singleton] at hsum
    linarith
  have hch_prev : m * n.choose m = (n - m + 1) * n.choose (m - 1) := by
    have h := Nat.choose_succ_right_eq n (m - 1)
    rw [Nat.sub_add_cancel hm1, show n - (m - 1) = n - m + 1 by omega] at h
    linarith [h]
  have hprev : ((n - m + 1 : ℕ) : ℝ) * T (m - 1) = ((n - m : ℕ) : ℝ) * T m := by
    dsimp [T]
    have hp_pow : p ^ m = p ^ (m - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hm1]
    have h1mp_pow : (1 - p) ^ (n - (m - 1)) = (1 - p) ^ (n - m) * (1 - p) := by
      rw [← pow_succ, show n - m + 1 = n - (m - 1) by omega]
    have hch_r :
        (m : ℝ) * (n.choose m : ℝ) = ((n - m + 1 : ℕ) : ℝ) * (n.choose (m - 1) : ℝ) := by
      exact_mod_cast hch_prev
    have hmp : (m : ℝ) * (1 - p) = ((n - m : ℕ) : ℝ) * p := by
      rw [h1mp_eq]; dsimp [p]; ring
    rw [hp_pow, h1mp_pow]
    calc ((n - m + 1 : ℕ) : ℝ) *
          ((n.choose (m - 1) : ℝ) * (p ^ (m - 1) * ((1 - p) ^ (n - m) * (1 - p))))
      _ = (((n - m + 1 : ℕ) : ℝ) * (n.choose (m - 1) : ℝ)) * (1 - p) *
            (p ^ (m - 1) * (1 - p) ^ (n - m)) := by ring
      _ = ((m : ℝ) * (1 - p)) *
            ((n.choose m : ℝ) * (p ^ (m - 1) * (1 - p) ^ (n - m))) := by rw [← hch_r]; ring
      _ = (((n - m : ℕ) : ℝ) * p) *
            ((n.choose m : ℝ) * (p ^ (m - 1) * (1 - p) ^ (n - m))) := by rw [hmp]
      _ = ((n - m : ℕ) : ℝ) *
            ((n.choose m : ℝ) * (p ^ (m - 1) * p * (1 - p) ^ (n - m))) := by ring
  have hch_next : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
    linarith [Nat.choose_succ_right_eq n m]
  have hnext : ((m + 1 : ℕ) : ℝ) * T (m + 1) = (m : ℝ) * T m := by
    dsimp [T]
    have hp_pow : p ^ (m + 1) = p ^ m * p := pow_succ p m
    have h1mp_pow : (1 - p) ^ (n - m) = (1 - p) ^ (n - (m + 1)) * (1 - p) := by
      rw [← pow_succ, show n - (m + 1) + 1 = n - m by omega]
    have hch_r :
        ((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) = ((n - m : ℕ) : ℝ) * (n.choose m : ℝ) := by
      exact_mod_cast hch_next
    have hmp : ((n - m : ℕ) : ℝ) * p = (m : ℝ) * (1 - p) := by
      rw [h1mp_eq]; dsimp [p]; ring
    rw [hp_pow, h1mp_pow]
    calc ((m + 1 : ℕ) : ℝ) * ((n.choose (m + 1) : ℝ) * (p ^ m * p * (1 - p) ^ (n - (m + 1))))
      _ = (((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ)) * p *
            (p ^ m * (1 - p) ^ (n - (m + 1))) := by ring
      _ = (((n - m : ℕ) : ℝ) * p) *
            ((n.choose m : ℝ) * (p ^ m * (1 - p) ^ (n - (m + 1)))) := by rw [hch_r]; ring
      _ = ((m : ℝ) * (1 - p)) *
            ((n.choose m : ℝ) * (p ^ m * (1 - p) ^ (n - (m + 1)))) := by rw [hmp]
      _ = (m : ℝ) *
            ((n.choose m : ℝ) * (p ^ m * ((1 - p) ^ (n - (m + 1)) * (1 - p)))) := by ring
  have hTm_le : T m ≤ T (m - 1) + T (m + 1) := by
    have hnm_pos : (0 : ℝ) < ((n - m + 1 : ℕ) : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hTm_nn : 0 ≤ T m := by dsimp [T]; positivity
    have hprev_div : T (m - 1) = (((n - m : ℕ) : ℝ) / ((n - m + 1 : ℕ) : ℝ)) * T m := by
      rw [div_mul_eq_mul_div, eq_div_iff hnm_pos.ne']; linarith [hprev]
    have hnext_div : T (m + 1) = ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * T m := by
      rw [div_mul_eq_mul_div, eq_div_iff hm1_pos.ne']; linarith [hnext]
    have hcoeff :
        1 ≤ ((n - m : ℕ) : ℝ) / ((n - m + 1 : ℕ) : ℝ) + (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h2 : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast hnm1
      rw [← sub_nonneg]
      have halg :
          ((n - m : ℕ) : ℝ) / ((n - m + 1 : ℕ) : ℝ) + (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 =
            (((n - m : ℕ) : ℝ) * (m : ℝ) - 1) /
              (((n - m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [halg]
      exact div_nonneg (by nlinarith) (by positivity)
    rw [hprev_div, hnext_div, ← add_mul]
    exact le_mul_of_one_le_left hTm_nn hcoeff
  have h2Tm : 2 * T m ≤ 1 := by linarith [hsum3, hTm_le]
  rw [rpow_binEntropy_eq_inv_pow_mul_pow hm1 hmn_lt]
  have hwt_pos : 0 < p ^ m * (1 - p) ^ (n - m) := by positivity
  change 2 * (n.choose m : ℝ) ≤ (p ^ m * (1 - p) ^ (n - m))⁻¹
  rw [← one_div, le_div_iff₀ hwt_pos]
  dsimp [T] at h2Tm
  linarith

/-- Exact algebraic decomposition of $q^{n H_{q, \ell}(m / n)}$ into the binary-entropy factor
and the alphabet weights $(q - \ell)^m \ell^{n - m}$. -/
theorem rpow_listRecEntropyBase_eq {q ℓ n m : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    (q : ℝ) ^ ((n : ℝ) * listRecEntropyBase q ℓ ((m : ℝ) / n)) =
      (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2)) *
        (((q - ℓ : ℕ) : ℝ) ^ m * (ℓ : ℝ) ^ (n - m)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqℓ : (0 : ℝ) < ((q - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - ℓ)
  have hℓ0 : (0 : ℝ) < ℓ := by positivity
  have hlogq : Real.log (q : ℝ) ≠ 0 := (Real.log_pos hq1).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hmn_lt : m < n := by omega
  have hnm_real : (n : ℝ) * (1 - (m : ℝ) / n) = ((n - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn_lt.le]; field_simp [hn0.ne']
  have hm_real : (n : ℝ) * ((m : ℝ) / n) = m := mul_div_cancel₀ _ hn0.ne'
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [Real.log_rpow hq0, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow zero_lt_two, Real.log_pow,
    Real.log_pow, listRecEntropyBase_def]
  simp only [Real.logb]
  have h1 :
      (n : ℝ) * ((m : ℝ) / n * (Real.log ((q - ℓ : ℕ) : ℝ) / Real.log q) +
          (1 - (m : ℝ) / n) * (Real.log (ℓ : ℝ) / Real.log q) +
          Real.binEntropy ((m : ℝ) / n) / Real.log q) * Real.log q =
        (n : ℝ) * ((m : ℝ) / n) * Real.log ((q - ℓ : ℕ) : ℝ) +
          (n : ℝ) * (1 - (m : ℝ) / n) * Real.log (ℓ : ℝ) +
          (n : ℝ) * Real.binEntropy ((m : ℝ) / n) := by
    field_simp [hlogq]
  have h2 :
      (n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2) * Real.log 2 =
        (n : ℝ) * Real.binEntropy ((m : ℝ) / n) := by
    field_simp [hlog2]
  rw [h1, h2, hm_real, hnm_real]
  ring

/-- Lower bound on the list-recovery ball volume: for `2 ≤ q`,
`1 ≤ ℓ < q`, `1 ≤ m ≤ n - 1`, and `w = m / n`,
`q ^ (n * H_{q, ℓ}(w)) / √(8 * n * w * (1 - w)) ≤ listRecBallVolume n q ℓ m`. -/
theorem listRecBallVolume_lower_bound {q ℓ n m : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    (1 / Real.sqrt (8 * (n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n))) *
        (q : ℝ) ^ ((n : ℝ) * listRecEntropyBase q ℓ ((m : ℝ) / n)) ≤
      (listRecBallVolume n q ℓ m : ℝ) := by
  rw [rpow_listRecEntropyBase_eq hq hℓ1 hℓq hm1 hmn, ← mul_assoc]
  have hch := rpow_binEntropy_div_sqrt_le_choose hm1 hmn
  have hmul := mul_le_mul_of_nonneg_right hch
    (by positivity : 0 ≤ ((q - ℓ : ℕ) : ℝ) ^ m * (ℓ : ℝ) ^ (n - m))
  refine hmul.trans ?_
  rw [listRecBallVolume_def, Nat.cast_sum]
  have hle := Finset.single_le_sum
    (f := fun i ↦ ((n.choose i * (q - ℓ) ^ i * ℓ ^ (n - i) : ℕ) : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  refine le_trans ?_ hle
  push_cast
  ring_nf
  rfl

/-- Lower bound on the cardinality of any list-recovery ball `listRecBall Y m`. -/
theorem card_listRecBall_lower_bound {q ℓ n m : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) :
    (1 / Real.sqrt (8 * (n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n))) *
        (q : ℝ) ^ ((n : ℝ) * listRecEntropyBase q ℓ ((m : ℝ) / n)) ≤
      ((listRecBall Y m).card : ℝ) := by
  rw [card_listRecBall hℓq.le (by omega) Y]
  exact listRecBallVolume_lower_bound hq hℓ1 hℓq hm1 hmn

/-- Lower bound on the Hamming ball volume: for `2 ≤ q` and
`1 ≤ m ≤ n - 1`, `q ^ (n * H_q(m / n)) / √(8 * n * (m / n) * (1 - m / n)) ≤ hammingBallVolume`.
-/
theorem hammingBallVolume_lower_bound {q n m : ℕ} (hq : 2 ≤ q) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    (1 / Real.sqrt (8 * (n : ℝ) * ((m : ℝ) / n) * (1 - (m : ℝ) / n))) *
        (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((m : ℝ) / n)) ≤
      (TauCeti.hammingBallVolume q n m : ℝ) := by
  rw [← listRecBallVolume_one_eq_hammingBallVolume (by omega) (by omega),
    ← listRecEntropyBase_one_list (by omega)]
  exact listRecBallVolume_lower_bound hq le_rfl (by omega) hm1 hmn

/-- Upper bound on the list-recovery ball volume (`\label{lem:vol-bound}`, repaired with
`m / n ≤ (q - ℓ) / q`): for `2 ≤ q`, `1 ≤ ℓ < q`, `1 ≤ m ≤ n - 1`, and `m / n ≤ (q - ℓ) / q`,
`listRecBallVolume n q ℓ m ≤ n * (m / n) * q ^ (n * H_{q, ℓ}(m / n))`. -/
theorem listRecBallVolume_upper_bound {q ℓ n m : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) (hmq : (m : ℝ) / n ≤ ((q - ℓ : ℕ) : ℝ) / q) :
    (listRecBallVolume n q ℓ m : ℝ) ≤
      (n : ℝ) * ((m : ℝ) / n) * (q : ℝ) ^ ((n : ℝ) * listRecEntropyBase q ℓ ((m : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq0 : (0 : ℝ) < q := by positivity
  have hmq_nat : m * q ≤ n * (q - ℓ) := by
    exact_mod_cast ((div_le_div_iff₀ hn0 hq0).mp hmq).trans_eq (mul_comm _ _)
  let T : ℕ → ℕ := fun i ↦ n.choose i * (q - ℓ) ^ i * ℓ ^ (n - i)
  have hstep : ∀ i < m, T i ≤ T (i + 1) := by
    intro i hi
    have hi1_pos : 0 < (i + 1) * ℓ := Nat.mul_pos (Nat.succ_pos i) hℓ1
    refine Nat.le_of_mul_le_mul_left ?_ hi1_pos
    have hch : (i + 1) * n.choose (i + 1) = (n - i) * n.choose i := by
      linarith [Nat.choose_succ_right_eq n i]
    have hni : n - i = (n - (i + 1)) + 1 := by omega
    have hℓ_pow : ℓ ^ (n - (i + 1)) * ℓ = ℓ ^ (n - i) := by rw [← pow_succ, hni]
    have hT_next : (i + 1) * ℓ * T (i + 1) = (n - i) * (q - ℓ) * T i := by
      dsimp [T]
      calc (i + 1) * ℓ * (n.choose (i + 1) * (q - ℓ) ^ (i + 1) * ℓ ^ (n - (i + 1)))
        _ = ((i + 1) * n.choose (i + 1)) * (q - ℓ) ^ (i + 1) *
              (ℓ ^ (n - (i + 1)) * ℓ) := by ring
        _ = ((n - i) * n.choose i) * ((q - ℓ) ^ i * (q - ℓ)) * ℓ ^ (n - i) := by
              rw [hch, pow_succ (q - ℓ), hℓ_pow]
        _ = (n - i) * (q - ℓ) * (n.choose i * (q - ℓ) ^ i * ℓ ^ (n - i)) := by ring
    rw [hT_next]
    refine Nat.mul_le_mul_right (T i) ?_
    have hiq : (i + 1) * q ≤ n * (q - ℓ) := le_trans (Nat.mul_le_mul_right q hi) hmq_nat
    have hiq' : (i + 1) * ℓ + (i + 1) * (q - ℓ) ≤ n * (q - ℓ) := by
      rw [← mul_add, show ℓ + (q - ℓ) = q by omega]
      exact hiq
    have hi_le : i * (q - ℓ) ≤ (i + 1) * (q - ℓ) := Nat.mul_le_mul_right _ (Nat.le_succ i)
    have hle1 : (i + 1) * ℓ + i * (q - ℓ) ≤ n * (q - ℓ) :=
      le_trans (Nat.add_le_add_left hi_le _) hiq'
    rw [Nat.sub_mul]
    exact Nat.le_sub_of_add_le hle1
  have hle_d : ∀ d i, i + d ≤ m → T i ≤ T (i + d) := by
    intro d
    induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hi
      have h1 : T i ≤ T (i + 1) := hstep i (by omega)
      have h2 : T (i + 1) ≤ T (i + 1 + d) := ih (i + 1) (by omega)
      rw [show i + (d + 1) = i + 1 + d by omega]
      exact h1.trans h2
  have hle_m : ∀ i ≤ m, T i ≤ T m := fun i hi ↦ by
    simpa [Nat.add_sub_of_le hi] using hle_d (m - i) i (by omega)
  have hvol_nat : listRecBallVolume n q ℓ m ≤ m * (2 * T m) := by
    rw [listRecBallVolume_def]
    have hsum : ∑ i ∈ Finset.range (m + 1), T i ≤ ∑ _i ∈ Finset.range (m + 1), T m :=
      Finset.sum_le_sum fun i hi ↦ hle_m i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hm_le : m + 1 ≤ 2 * m := by omega
    calc ∑ i ∈ Finset.range (m + 1), T i ≤ (m + 1) * T m := hsum
      _ ≤ (2 * m) * T m := Nat.mul_le_mul_right _ hm_le
      _ = m * (2 * T m) := by ring
  have hvol_real :
      (listRecBallVolume n q ℓ m : ℝ) ≤
        (m : ℝ) * (2 * (n.choose m : ℝ) * (((q - ℓ : ℕ) : ℝ) ^ m * (ℓ : ℝ) ^ (n - m))) := by
    have h := Nat.cast_le (α := ℝ).mpr hvol_nat
    refine h.trans_eq ?_
    dsimp [T]
    push_cast
    ring
  have h2 := mul_le_mul_of_nonneg_right (two_mul_choose_le_rpow_binEntropy hm1 hmn)
    (by positivity : 0 ≤ ((q - ℓ : ℕ) : ℝ) ^ m * (ℓ : ℝ) ^ (n - m))
  have h2' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
  rw [← mul_assoc, ← rpow_listRecEntropyBase_eq hq hℓ1 hℓq hm1 hmn] at h2'
  have hnw : (n : ℝ) * ((m : ℝ) / n) = m := mul_div_cancel₀ _ hn0.ne'
  rw [hnw]
  linarith

/-- Upper bound on the cardinality of any list-recovery ball `listRecBall Y m` when
`m / n ≤ (q - ℓ) / q`. -/
theorem card_listRecBall_upper_bound {q ℓ n m : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) (hmq : (m : ℝ) / n ≤ ((q - ℓ : ℕ) : ℝ) / q)
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) :
    ((listRecBall Y m).card : ℝ) ≤
      (n : ℝ) * ((m : ℝ) / n) * (q : ℝ) ^ ((n : ℝ) * listRecEntropyBase q ℓ ((m : ℝ) / n)) := by
  rw [card_listRecBall hℓq.le (by omega) Y]
  exact listRecBallVolume_upper_bound hq hℓ1 hℓq hm1 hmn hmq

/-- Upper bound on the Hamming ball volume (`\label{lem:vol-bound}`, repaired with
`m / n ≤ 1 - 1 / q`). -/
theorem hammingBallVolume_upper_bound {q n m : ℕ} (hq : 2 ≤ q) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1)
    (hmq : (m : ℝ) / n ≤ 1 - 1 / (q : ℝ)) :
    (TauCeti.hammingBallVolume q n m : ℝ) ≤
      (n : ℝ) * ((m : ℝ) / n) * (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((m : ℝ) / n)) := by
  rw [← listRecBallVolume_one_eq_hammingBallVolume (by omega) (by omega),
    ← listRecEntropyBase_one_list (by omega)]
  have hq0 : (0 : ℝ) < q := by positivity
  have hmq' : (m : ℝ) / n ≤ ((q - 1 : ℕ) : ℝ) / q := by
    refine hmq.trans_eq ?_
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    field_simp [hq0.ne']
  exact listRecBallVolume_upper_bound hq le_rfl (by omega) hm1 hmn hmq'

/-- **Counterexample to the unrestricted upper bound in `\label{lem:vol-bound}`**: at `q = 2`,
`ℓ = 1`, `n = 10`, `m = 9`, `1 ≤ 9 ∧ 9 ≤ 10 - 1` holds yet the stated upper bound
`n * w * q ^ (n * H_{q, ℓ}(w))` is strictly smaller than `hammingBallVolume 2 10 9 = 1023`. -/
theorem vol_bound_counterexample_gt_threshold :
    1 ≤ (9 : ℕ) ∧ (9 : ℕ) ≤ 10 - 1 ∧
      (10 : ℝ) * ((9 : ℝ) / 10) *
          (2 : ℝ) ^ ((10 : ℝ) * Real.qaryEntropyBase 2 ((9 : ℝ) / 10)) <
        (TauCeti.hammingBallVolume 2 10 9 : ℝ) ∧
      (10 : ℝ) * ((9 : ℝ) / 10) *
          (2 : ℝ) ^ ((10 : ℝ) * listRecEntropyBase 2 1 ((9 : ℝ) / 10)) <
        (listRecBallVolume 10 2 1 9 : ℝ) := by
  have hlist_ent :
      listRecEntropyBase 2 1 ((9 : ℝ) / 10) = Real.qaryEntropyBase 2 ((9 : ℝ) / 10) :=
    listRecEntropyBase_one_list (by omega) _
  have hlist_vol : listRecBallVolume 10 2 1 9 = TauCeti.hammingBallVolume 2 10 9 :=
    listRecBallVolume_one_eq_hammingBallVolume (by omega) (by omega)
  have hpow :
      (2 : ℝ) ^ ((10 : ℝ) * Real.qaryEntropyBase 2 ((9 : ℝ) / 10)) =
        (10 : ℝ) ^ 10 / (9 : ℝ) ^ 9 := by
    have h1 := rpow_listRecEntropyBase_eq (q := 2) (ℓ := 1) (n := 10) (m := 9)
      (by omega) le_rfl (by omega) (by omega) (by omega)
    have h2 := rpow_binEntropy_eq_inv_pow_mul_pow (n := 10) (m := 9) (by omega) (by omega)
    push_cast at h1 h2
    rw [← hlist_ent, h1, h2]
    norm_num
  have hvol : TauCeti.hammingBallVolume 2 10 9 = 1023 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  have hineq :
      (10 : ℝ) * ((9 : ℝ) / 10) *
          (2 : ℝ) ^ ((10 : ℝ) * Real.qaryEntropyBase 2 ((9 : ℝ) / 10)) <
        (TauCeti.hammingBallVolume 2 10 9 : ℝ) := by
    rw [hpow, hvol]
    norm_num
  refine ⟨by omega, by omega, hineq, ?_⟩
  rwa [hlist_ent, hlist_vol]

end VolumeBounds

/-! ### 2. Double-Counting Finite Covering and List-Recovery / Hamming Coverings -/

section Covering

/-- Generic bipartite double-counting covering lemma: if every element `x : U` lies in at least
`V_I` sets `Cov c` (`c : I`) and `|U| * exp(-K * V_I / |I|) < 1`, then there exist `K` centers
`centers : Fin K → I` whose balls `Cov (centers i)` cover `Finset.univ`. -/
theorem exists_finset_covering_of_uniform_ball {U I : Type*} [Fintype U] [DecidableEq U]
    [Fintype I] [Nonempty I] (Cov : I → Finset U) (V_I K : ℕ)
    (hV : ∀ x : U, V_I ≤ (Finset.univ.filter fun c ↦ x ∈ Cov c).card)
    (hlt : (Fintype.card U : ℝ) *
      Real.exp (-(K : ℝ) * (V_I : ℝ) / (Fintype.card I : ℝ)) < 1) :
    ∃ centers : Fin K → I, Finset.univ = Finset.univ.biUnion fun i ↦ Cov (centers i) := by
  classical
  by_cases hU : IsEmpty U
  · refine ⟨fun _ ↦ Classical.arbitrary I, ?_⟩
    ext x
    exact (hU.false x).elim
  rw [not_isEmpty_iff] at hU
  let x₀ : U := Classical.arbitrary U
  have hV_le : V_I ≤ Fintype.card I :=
    (hV x₀).trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_univ))
  let N : ℕ := Fintype.card I
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  let miss : U → Finset I := fun x ↦ Finset.univ.filter fun c ↦ x ∉ Cov c
  let bad : U → Finset (Fin K → I) := fun x ↦ Fintype.piFinset fun _ : Fin K ↦ miss x
  have hmiss_card : ∀ x : U, (miss x).card ≤ N - V_I := fun x ↦ by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset I)) (p := fun c ↦ x ∈ Cov c)
    rw [Finset.card_univ] at hsum
    have hx := hV x
    change (Finset.univ.filter fun c ↦ x ∈ Cov c).card + (miss x).card = N at hsum
    omega
  have hbad_bound :
      ∀ x : U, ((bad x).card : ℝ) ≤
        (N : ℝ) ^ K * Real.exp (-(K : ℝ) * (V_I : ℝ) / (N : ℝ)) := fun x ↦ by
    have hcard : (bad x).card = (miss x).card ^ K := by
      dsimp [bad]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmiss_real : ((miss x).card : ℝ) ≤ (N : ℝ) * (1 - (V_I : ℝ) / N) := by
      have h1 : ((miss x).card : ℝ) ≤ ((N - V_I : ℕ) : ℝ) := by exact_mod_cast hmiss_card x
      rw [Nat.cast_sub hV_le] at h1
      change ((miss x).card : ℝ) ≤ (N : ℝ) - V_I at h1
      refine h1.trans_eq ?_
      field_simp [hN_real.ne']
    have h1m_nn : 0 ≤ 1 - (V_I : ℝ) / N := by
      rw [sub_nonneg, div_le_one hN_real]
      exact_mod_cast hV_le
    have hexp_one : 1 - (V_I : ℝ) / N ≤ Real.exp (-(V_I : ℝ) / N) := by
      have h := Real.add_one_le_exp (-(V_I : ℝ) / N)
      rw [sub_eq_add_neg, ← neg_div]
      linarith
    have hmiss_exp : ((miss x).card : ℝ) ≤ (N : ℝ) * Real.exp (-(V_I : ℝ) / N) :=
      hmiss_real.trans (mul_le_mul_of_nonneg_left hexp_one hN_real.le)
    rw [hcard, Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hmiss_exp K).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hunion_lt : ((Finset.univ.biUnion bad).card : ℝ) < (N : ℝ) ^ K := by
    have hle1 : ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ x : U, ((bad x).card : ℝ) := by
      have h := Finset.card_biUnion_le (s := (Finset.univ : Finset U)) (t := bad)
      exact_mod_cast h
    have hle2 :
        ∑ x : U, ((bad x).card : ℝ) ≤
          (Fintype.card U : ℝ) * ((N : ℝ) ^ K * Real.exp (-(K : ℝ) * (V_I : ℝ) / N)) := by
      refine (Finset.sum_le_sum fun x _ ↦ hbad_bound x).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlt' :
        (N : ℝ) ^ K * ((Fintype.card U : ℝ) * Real.exp (-(K : ℝ) * (V_I : ℝ) / N)) <
          (N : ℝ) ^ K * 1 :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    linarith
  have hunion_nat : (Finset.univ.biUnion bad).card < Fintype.card (Fin K → I) := by
    have hlt_nat : (Finset.univ.biUnion bad).card < N ^ K := by
      exact_mod_cast hunion_lt
    simpa [N, Fintype.card_fun, Fintype.card_fin] using hlt_nat
  have hex : ∃ centers : Fin K → I, centers ∉ Finset.univ.biUnion bad := by
    by_contra! hall
    have hsub : (Finset.univ : Finset (Fin K → I)) ⊆ Finset.univ.biUnion bad := fun c _ ↦ hall c
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ] at hcard
    omega
  obtain ⟨centers, hcenters⟩ := hex
  refine ⟨centers, ?_⟩
  ext x
  simp only [Finset.mem_univ, true_iff]
  rw [Finset.mem_biUnion]
  by_contra! hnot
  apply hcenters
  refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩
  dsimp [bad, miss]
  rw [Fintype.mem_piFinset]
  intro i
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot i (Finset.mem_univ i)⟩

/-- Symmetry/double-counting center count for list-recovery balls: for `ℓ ≤ q`, `m ≤ n`, and
any `x : Fin n → Fin q`, the number of tuples `Y` with `x ∈ listRecBall Y m` satisfies
`|{Y : x ∈ listRecBall Y m}| * q ^ n = |I| * listRecBallVolume n q ℓ m`. -/
theorem card_listRecCenters_eq {n q ℓ m : ℕ} (hℓ : ℓ ≤ q) (hm : m ≤ n) (x : Fin n → Fin q) :
    (Finset.univ.filter fun Y : Fin n → {S : Finset (Fin q) // S.card = ℓ} ↦
        x ∈ listRecBall Y m).card * q ^ n =
      Fintype.card (Fin n → {S : Finset (Fin q) // S.card = ℓ}) * listRecBallVolume n q ℓ m := by
  let I := Fin n → {S : Finset (Fin q) // S.card = ℓ}
  have hconst : ∀ x' : Fin n → Fin q,
      (Finset.univ.filter fun Y : I ↦ x' ∈ listRecBall Y m).card =
        (Finset.univ.filter fun Y : I ↦ x ∈ listRecBall Y m).card := by
    intro x'
    let perm : Fin n → Equiv.Perm (Fin q) := fun i ↦ Equiv.swap (x' i) (x i)
    let eY : I ≃ I :=
      { toFun := fun Y i ↦ ⟨(Y i).1.map (perm i).toEmbedding, by rw [Finset.card_map, (Y i).2]⟩
        invFun := fun Y i ↦
          ⟨(Y i).1.map (perm i).symm.toEmbedding, by rw [Finset.card_map, (Y i).2]⟩
        left_inv := fun Y ↦ by
          ext i a
          simp
        right_inv := fun Y ↦ by
          ext i a
          simp }
    refine Finset.card_bij (fun Y _ ↦ eY Y) ?_ ?_ ?_
    · intro Y hY
      rw [Finset.mem_filter] at hY ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_listRecBall] at hY ⊢
      have hd : listRecDist x (eY Y) = listRecDist x' Y := by
        rw [listRecDist_def, listRecDist_def]
        congr 1
        ext i
        simp [eY, perm]
      omega
    · intro Y₁ _ Y₂ _ heq
      exact eY.injective heq
    · intro Z hZ
      rw [Finset.mem_filter] at hZ
      refine ⟨eY.symm Z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eY.apply_symm_apply Z⟩
      rw [mem_listRecBall] at hZ ⊢
      have hd : listRecDist x' (eY.symm Z) = listRecDist x Z := by
        rw [listRecDist_def, listRecDist_def]
        congr 1
        ext i
        simp [eY, perm]
      omega
  have hdouble :
      (∑ x' : Fin n → Fin q,
          (Finset.univ.filter fun Y : I ↦ x' ∈ listRecBall Y m).card) =
        ∑ Y : I, (listRecBall Y m).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hLHS :
      (∑ x' : Fin n → Fin q,
          (Finset.univ.filter fun Y : I ↦ x' ∈ listRecBall Y m).card) =
        (Finset.univ.filter fun Y : I ↦ x ∈ listRecBall Y m).card * q ^ n := by
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have hRHS :
      (∑ Y : I, (listRecBall Y m).card) = Fintype.card I * listRecBallVolume n q ℓ m := by
    simp_rw [card_listRecBall hℓ hm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hLHS, hdouble, hRHS]

/-- List-recovery covering lemma: for `2 ≤ q`, `1 ≤ ℓ < q`, `1 ≤ n`,
`1 ≤ m ≤ n - 1`, and `w = m / n`, `[q]^n` can be covered by `K` list-recovery balls of radius
`n * w` with `0 < K ≤ n * log q * √(8 * n * w * (1 - w)) * q ^ (n * (1 - H_{q, ℓ}(w))) + 1`. -/
theorem exists_listRecCovering {q ℓ n m : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) :
    let w : ℝ := (m : ℝ) / n
    ∃ K : ℕ, 0 < K ∧
      (K : ℝ) ≤ (n : ℝ) * Real.log q * Real.sqrt (8 * n * w * (1 - w)) *
        (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w)) + 1 ∧
      ∃ Y : Fin K → Fin n → {S : Finset (Fin q) // S.card = ℓ},
        Finset.univ = Finset.univ.biUnion fun i ↦ listRecBallReal (Y i) (n * w) := by
  dsimp only
  let w : ℝ := (m : ℝ) / n
  have hn0 : (0 : ℝ) < n := by positivity
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hw0 : 0 < w := div_pos (by positivity) hn0
  have hw1 : w < 1 := by
    dsimp [w]; rw [div_lt_one hn0]; exact_mod_cast (by omega : m < n)
  have h1mw : 0 < 1 - w := sub_pos.mpr hw1
  have hsqrt_pos : 0 < Real.sqrt (8 * n * w * (1 - w)) := by positivity
  let B : ℝ :=
    (n : ℝ) * Real.log q * Real.sqrt (8 * n * w * (1 - w)) *
      (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w))
  have hB_nn : 0 ≤ B := by positivity
  let K : ℕ := Nat.floor B + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_le : (K : ℝ) ≤ B + 1 := by
    dsimp [K]; push_cast; linarith [Nat.floor_le hB_nn]
  have hB_lt : B < (K : ℝ) := by
    dsimp [K]; push_cast; exact Nat.lt_floor_add_one B
  let I := Fin n → {S : Finset (Fin q) // S.card = ℓ}
  have : Nonempty I := ⟨stdListRecTuple n q ℓ hℓq.le⟩
  let x₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
  let V_I : ℕ := (Finset.univ.filter fun Y : I ↦ x₀ ∈ listRecBall Y m).card
  have hV :
      ∀ x : Fin n → Fin q, V_I ≤ (Finset.univ.filter fun Y : I ↦ x ∈ listRecBall Y m).card := by
    intro x
    have h1 := card_listRecCenters_eq hℓq.le (by omega : m ≤ n) x₀
    have h2 := card_listRecCenters_eq hℓq.le (by omega : m ≤ n) x
    have hqn_pos : 0 < q ^ n := pow_pos (by omega) n
    have heq : (Finset.univ.filter fun Y : I ↦ x ∈ listRecBall Y m).card = V_I := by
      exact Nat.eq_of_mul_eq_mul_right hqn_pos (h2.trans h1.symm)
    rw [heq]
  have hVI_ratio :
      (V_I : ℝ) / (Fintype.card I : ℝ) = (listRecBallVolume n q ℓ m : ℝ) / (q : ℝ) ^ n := by
    have h1 :
        (V_I : ℝ) * (q : ℝ) ^ n =
          (Fintype.card I : ℝ) * (listRecBallVolume n q ℓ m : ℝ) := by
      exact_mod_cast card_listRecCenters_eq hℓq.le (by omega : m ≤ n) x₀
    have hI_pos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    have hqn_ne : (q : ℝ) ^ n ≠ 0 := by positivity
    rw [div_eq_div_iff hI_pos.ne' hqn_ne]
    exact h1.trans (mul_comm _ _)
  have hratio_lb :
      (1 / Real.sqrt (8 * n * w * (1 - w))) *
          (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w))) ≤
        (V_I : ℝ) / (Fintype.card I : ℝ) := by
    rw [hVI_ratio]
    have hlb := listRecBallVolume_lower_bound (n := n) (m := m) hq hℓ1 hℓq hm1 hmn
    have hpow_eq :
        ((q : ℝ) ^ ((n : ℝ) * listRecEntropyBase q ℓ w)) / (q : ℝ) ^ n =
          (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w))) := by
      rw [← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_sub hq0]
      congr 1
      ring
    calc (1 / Real.sqrt (8 * n * w * (1 - w))) *
            (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w)))
      _ = ((1 / Real.sqrt (8 * n * w * (1 - w))) *
            (q : ℝ) ^ ((n : ℝ) * listRecEntropyBase q ℓ w)) / (q : ℝ) ^ n := by
          rw [← hpow_eq]; ring
      _ ≤ (listRecBallVolume n q ℓ m : ℝ) / (q : ℝ) ^ n :=
          div_le_div_of_nonneg_right hlb (by positivity)
  have hcoef_pos :
      0 < (1 / Real.sqrt (8 * n * w * (1 - w))) *
        (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w))) := by positivity
  have hexp_lt :
      (n : ℝ) * Real.log q < (K : ℝ) * ((V_I : ℝ) / (Fintype.card I : ℝ)) := by
    have h1 :
        B * ((1 / Real.sqrt (8 * n * w * (1 - w))) *
            (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w)))) = (n : ℝ) * Real.log q := by
      dsimp [B]
      have hr :
          (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w)) *
            (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w))) = 1 := by
        rw [← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero]
      calc ((n : ℝ) * Real.log q * Real.sqrt (8 * n * w * (1 - w)) *
              (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w))) *
            ((1 / Real.sqrt (8 * n * w * (1 - w))) *
              (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w))))
        _ = (n : ℝ) * Real.log q *
              (Real.sqrt (8 * n * w * (1 - w)) * (1 / Real.sqrt (8 * n * w * (1 - w)))) *
              ((q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w)) *
                (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w)))) := by ring
        _ = (n : ℝ) * Real.log q := by rw [mul_one_div_cancel hsqrt_pos.ne', hr, mul_one, mul_one]
    have h2 :
        B * ((1 / Real.sqrt (8 * n * w * (1 - w))) *
            (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w)))) <
          (K : ℝ) * ((1 / Real.sqrt (8 * n * w * (1 - w))) *
            (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w)))) :=
      mul_lt_mul_of_pos_right hB_lt hcoef_pos
    have h3 :
        (K : ℝ) * ((1 / Real.sqrt (8 * n * w * (1 - w))) *
            (q : ℝ) ^ (-((n : ℝ) * (1 - listRecEntropyBase q ℓ w)))) ≤
          (K : ℝ) * ((V_I : ℝ) / (Fintype.card I : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio_lb (Nat.cast_nonneg K)
    linarith
  have hcov_lt :
      (Fintype.card (Fin n → Fin q) : ℝ) *
        Real.exp (-(K : ℝ) * (V_I : ℝ) / (Fintype.card I : ℝ)) < 1 := by
    have hcard_eq : (Fintype.card (Fin n → Fin q) : ℝ) = Real.exp ((n : ℝ) * Real.log q) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
        ← Real.rpow_natCast q n, Real.rpow_def_of_pos hq0]
      congr 1
      ring
    have hexp_neg : -(K : ℝ) * (V_I : ℝ) / (Fintype.card I : ℝ) < -((n : ℝ) * Real.log q) := by
      rw [show -(K : ℝ) * (V_I : ℝ) / (Fintype.card I : ℝ) =
        -((K : ℝ) * ((V_I : ℝ) / (Fintype.card I : ℝ))) by ring]
      linarith
    rw [hcard_eq, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨Y, hY⟩ :=
    exists_finset_covering_of_uniform_ball (fun Y : I ↦ listRecBall Y m) V_I K hV hcov_lt
  refine ⟨K, hK_pos, hK_le, Y, ?_⟩
  have hnw : (n : ℝ) * ((m : ℝ) / n) = (m : ℝ) := mul_div_cancel₀ _ hn0.ne'
  simp_rw [hnw, listRecBallReal_natCast]
  exact hY

private lemma listRecBallReal_comp_finEquivCardOneFinset {n q : ℕ} (y : Fin n → Fin q) (r : ℝ) :
    listRecBallReal (fun i ↦ finEquivCardOneFinset q (y i)) r = hammingBallReal y r := by
  ext x
  rw [mem_listRecBallReal, mem_hammingBallReal]
  have hd : listRecDist x (fun i ↦ finEquivCardOneFinset q (y i)) = hammingDist x y := by
    rw [listRecDist_def, hammingDist]
    congr 1
    ext i
    simp
  rw [hd]

/-- Hamming covering lemma: for `2 ≤ q`, `1 ≤ n`, `1 ≤ m ≤ n - 1`, and
`w = m / n`, `[q]^n` can be covered by `K` Hamming balls of radius `n * w` with
`0 < K ≤ n * log q * √(8 * n * w * (1 - w)) * q ^ (n * (1 - H_q(w))) + 1`. -/
theorem exists_hammingCovering {q n m : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (hmn : m ≤ n - 1) :
    let w : ℝ := (m : ℝ) / n
    ∃ K : ℕ, 0 < K ∧
      (K : ℝ) ≤ (n : ℝ) * Real.log q * Real.sqrt (8 * n * w * (1 - w)) *
        (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q w)) + 1 ∧
      ∃ c : Fin K → Fin n → Fin q,
        Finset.univ = Finset.univ.biUnion fun i ↦ hammingBallReal (c i) (n * w) := by
  obtain ⟨K, hK_pos, hK_le, Y, hY⟩ :=
    exists_listRecCovering hq le_rfl (by omega : 1 < q) hn hm1 hmn
  rw [listRecEntropyBase_one_list (by omega)] at hK_le
  refine ⟨K, hK_pos, hK_le, fun i j ↦ (finEquivCardOneFinset q).symm (Y i j), ?_⟩
  rw [hY]
  refine Finset.biUnion_congr rfl fun i _ ↦ ?_
  have hYi : Y i = fun j ↦ finEquivCardOneFinset q ((finEquivCardOneFinset q).symm (Y i j)) :=
    funext fun j ↦ ((finEquivCardOneFinset q).apply_symm_apply (Y i j)).symm
  conv_lhs => rw [hYi]
  exact listRecBallReal_comp_finEquivCardOneFinset _ _

/-- Real-radius list-recovery covering lemma for general `w ∈ [0, 1]` (`1 ≤ n`, `2 ≤ q`,
`1 ≤ ℓ < q`): reduces to `⌊n * w⌋₊ = 0` (`K = q ^ n`), `⌊n * w⌋₊ = n` (`K = 1`), or
`1 ≤ ⌊n * w⌋₊ ≤ n - 1` (`exists_listRecCovering` at `w' = ⌊n * w⌋₊ / n`). -/
theorem exists_listRecCovering_real {q ℓ n : ℕ} {w : ℝ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ)
    (hℓq : ℓ < q) (hn : 1 ≤ n) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∃ K : ℕ, 0 < K ∧
      (⌊(n : ℝ) * w⌋₊ = 0 → K = q ^ n) ∧
      (⌊(n : ℝ) * w⌋₊ = n → K = 1) ∧
      (1 ≤ ⌊(n : ℝ) * w⌋₊ → ⌊(n : ℝ) * w⌋₊ ≤ n - 1 →
        let w' : ℝ := (⌊(n : ℝ) * w⌋₊ : ℝ) / n
        (K : ℝ) ≤ (n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
          (q : ℝ) ^ ((n : ℝ) * (1 - listRecEntropyBase q ℓ w')) + 1) ∧
      ∃ Y : Fin K → Fin n → {S : Finset (Fin q) // S.card = ℓ},
        Finset.univ = Finset.univ.biUnion fun i ↦ listRecBallReal (Y i) (n * w) := by
  let m : ℕ := ⌊(n : ℝ) * w⌋₊
  have hnw_nn : 0 ≤ (n : ℝ) * w := mul_nonneg (Nat.cast_nonneg n) hw0
  have hm_le_n : m ≤ n := by
    dsimp [m]
    exact Nat.floor_le_of_le (by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
  · have hm0' : m = 0 := hm0.symm
    have hqn_pos : 0 < q ^ n := pow_pos (by omega) n
    have hsupp : ∀ a : Fin q, ∃ S : Finset (Fin q), a ∈ S ∧ S.card = ℓ := by
      intro a
      obtain ⟨S, haS, hScard⟩ := Finset.exists_superset_card_eq
        (s := ({a} : Finset (Fin q))) (by simpa using hℓ1)
        (by simpa [Fintype.card_fin] using hℓq.le)
      exact ⟨S, haS (Finset.mem_singleton_self a), hScard⟩
    choose supS hsupS_mem hsupS_card using hsupp
    let eqv' : Fin (q ^ n) ≃ (Fin n → Fin q) :=
      (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).trans
        (Fintype.equivFin (Fin n → Fin q)).symm
    let Y : Fin (q ^ n) → Fin n → {S : Finset (Fin q) // S.card = ℓ} :=
      fun i j ↦ ⟨supS (eqv' i j), hsupS_card (eqv' i j)⟩
    refine ⟨q ^ n, hqn_pos, fun _ ↦ rfl, fun hmn ↦ by omega, fun h1 _ ↦ by omega, Y, ?_⟩
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff, mem_listRecBallReal]
    refine ⟨eqv'.symm x, ?_⟩
    have hd0 : listRecDist x (Y (eqv'.symm x)) = 0 := by
      rw [listRecDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      simp only [not_not, Y, eqv'.apply_symm_apply]
      exact hsupS_mem (x j)
    rw [hd0, Nat.cast_zero]
    exact hnw_nn
  · rcases eq_or_lt_of_le hm_le_n with hmn | hmn_lt
    · refine ⟨1, zero_lt_one, fun h0 ↦ by omega, fun _ ↦ rfl, fun _ hle ↦ by omega,
        fun _ ↦ stdListRecTuple n q ℓ hℓq.le, ?_⟩
      have hle_nw : (n : ℝ) ≤ (n : ℝ) * w := by
        have hm_floor := Nat.floor_le hnw_nn
        change (m : ℝ) ≤ (n : ℝ) * w at hm_floor
        rwa [hmn] at hm_floor
      have huniv := listRecBallReal_eq_univ_of_le (stdListRecTuple n q ℓ hℓq.le) hle_nw
      ext x
      simp [huniv]
    · have hm1 : 1 ≤ m := hm_pos
      have hmn1 : m ≤ n - 1 := by omega
      obtain ⟨K, hK_pos, hK_le, Y, hY⟩ := exists_listRecCovering hq hℓ1 hℓq hn hm1 hmn1
      refine ⟨K, hK_pos, fun h0 ↦ by omega, fun hmn ↦ by omega, fun _ _ ↦ hK_le, Y, ?_⟩
      have hnw : (n : ℝ) * ((m : ℝ) / n) ≤ (n : ℝ) * w := by
        have hn0 : (0 : ℝ) < n := by positivity
        rw [mul_div_cancel₀ _ hn0.ne']
        exact Nat.floor_le hnw_nn
      rw [hY]
      refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun i _ ↦ ?_) ?_
      · exact (listRecBallReal_mono (Y i) hnw).trans
          (Finset.subset_biUnion_of_mem
            (u := fun i ↦ listRecBallReal (Y i) ((n : ℝ) * w)) (Finset.mem_univ i))
      · rw [← hY]
        exact Finset.subset_univ _

/-- Real-radius Hamming covering lemma for general `w ∈ [0, 1]` (`1 ≤ n`, `2 ≤ q`). -/
theorem exists_hammingCovering_real {q n : ℕ} {w : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∃ K : ℕ, 0 < K ∧
      (⌊(n : ℝ) * w⌋₊ = 0 → K = q ^ n) ∧
      (⌊(n : ℝ) * w⌋₊ = n → K = 1) ∧
      (1 ≤ ⌊(n : ℝ) * w⌋₊ → ⌊(n : ℝ) * w⌋₊ ≤ n - 1 →
        let w' : ℝ := (⌊(n : ℝ) * w⌋₊ : ℝ) / n
        (K : ℝ) ≤ (n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
          (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q w')) + 1) ∧
      ∃ c : Fin K → Fin n → Fin q,
        Finset.univ = Finset.univ.biUnion fun i ↦ hammingBallReal (c i) (n * w) := by
  obtain ⟨K, hK_pos, hm0, hmn, hmid, Y, hY⟩ :=
    exists_listRecCovering_real hq le_rfl (by omega : 1 < q) hn hw0 hw1
  have hmid' :
      1 ≤ ⌊(n : ℝ) * w⌋₊ → ⌊(n : ℝ) * w⌋₊ ≤ n - 1 →
        let w' : ℝ := (⌊(n : ℝ) * w⌋₊ : ℝ) / n
        (K : ℝ) ≤ (n : ℝ) * Real.log q * Real.sqrt (8 * n * w' * (1 - w')) *
          (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q w')) + 1 := by
    intro h1 h2
    dsimp only
    have h := hmid h1 h2
    dsimp only at h
    rwa [listRecEntropyBase_one_list (by omega)] at h
  refine ⟨K, hK_pos, hm0, hmn, hmid', fun i j ↦ (finEquivCardOneFinset q).symm (Y i j), ?_⟩
  rw [hY]
  refine Finset.biUnion_congr rfl fun i _ ↦ ?_
  have hYi : Y i = fun j ↦ finEquivCardOneFinset q ((finEquivCardOneFinset q).symm (Y i j)) :=
    funext fun j ↦ ((finEquivCardOneFinset q).apply_symm_apply (Y i j)).symm
  conv_lhs => rw [hYi]
  exact listRecBallReal_comp_finEquivCardOneFinset _ _

/-- **Counterexample showing `\label{lem:cov}` and `\label{lem:cov-list-rec}` require
`nw ∈ ℕ` and `1 ≤ nw ≤ n - 1`**: at `n = 2`, `q = 2`, `ℓ = 1`, `w = 49 / 100`, every covering of
`Fin 2 → Fin 2` by Hamming (or list-recovery) balls of radius `2 * w = 0.98` requires at least
`4` centers, whereas the stated covering bound evaluates to strictly less than `4`. -/
theorem cov_listRec_noninteger_counterexample :
    (∀ (K : ℕ) (c : Fin K → Fin 2 → Fin 2),
      Finset.univ =
        (Finset.univ.biUnion fun i ↦ hammingBallReal (c i) (2 * ((49 : ℝ) / 100))) →
      4 ≤ K) ∧
    (∀ (K : ℕ) (Y : Fin K → Fin 2 → {S : Finset (Fin 2) // S.card = 1}),
      Finset.univ =
        (Finset.univ.biUnion fun i ↦ listRecBallReal (Y i) (2 * ((49 : ℝ) / 100))) →
      4 ≤ K) ∧
    (2 : ℝ) * Real.log 2 * Real.sqrt (8 * 2 * ((49 : ℝ) / 100) * (1 - (49 : ℝ) / 100)) *
      (2 : ℝ) ^ ((2 : ℝ) * (1 - listRecEntropyBase 2 1 ((49 : ℝ) / 100))) + 1 < 4 := by
  have hham :
      ∀ (K : ℕ) (c : Fin K → Fin 2 → Fin 2),
        Finset.univ =
          (Finset.univ.biUnion fun i ↦ hammingBallReal (c i) (2 * ((49 : ℝ) / 100))) →
        4 ≤ K := by
    intro K c hcov
    have hball_sub :
        (Finset.univ.biUnion fun i ↦ hammingBallReal (c i) (2 * ((49 : ℝ) / 100))) ⊆
          Finset.univ.image c := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨i, _, hxi⟩ := hx
      rw [mem_hammingBallReal] at hxi
      have hd_lt : (hammingDist x (c i) : ℝ) < 1 := by linarith
      have hd0 : hammingDist x (c i) = 0 := by
        have hd_nat : hammingDist x (c i) < 1 := by exact_mod_cast hd_lt
        omega
      rw [hammingDist_eq_zero] at hd0
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hd0.symm⟩
    have hcard : 4 ≤ (Finset.univ.image c).card := by
      have h1 : (Finset.univ : Finset (Fin 2 → Fin 2)).card = 4 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        norm_num
      rw [← h1, hcov]
      exact Finset.card_le_card hball_sub
    exact hcard.trans (Finset.card_image_le.trans (by simp))
  refine ⟨hham, ?_, ?_⟩
  · intro K Y hcov
    refine hham K (fun i j ↦ (finEquivCardOneFinset 2).symm (Y i j)) ?_
    rw [hcov]
    refine Finset.biUnion_congr rfl fun i _ ↦ ?_
    have hYi :
        Y i = fun j ↦ finEquivCardOneFinset 2 ((finEquivCardOneFinset 2).symm (Y i j)) :=
      funext fun j ↦ ((finEquivCardOneFinset 2).apply_symm_apply (Y i j)).symm
    have heq := listRecBallReal_comp_finEquivCardOneFinset
      (fun j ↦ (finEquivCardOneFinset 2).symm (Y i j)) (2 * ((49 : ℝ) / 100))
    rw [← hYi] at heq
    exact heq
  · let w : ℝ := (49 : ℝ) / 100
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_diff :
        Real.log 2 - Real.binEntropy w =
          w * Real.log (2 * w) + (1 - w) * Real.log (2 * (1 - w)) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [Real.negMulLog_def]
      rw [Real.log_mul two_ne_zero (by dsimp [w]; norm_num),
        Real.log_mul two_ne_zero (by dsimp [w]; norm_num)]
      ring
    have hlog_ub : Real.log 2 - Real.binEntropy w ≤ 1 / 2500 := by
      rw [hlog_diff]
      have hl1 : Real.log (2 * w) ≤ 2 * w - 1 :=
        Real.log_le_sub_one_of_pos (by dsimp [w]; norm_num)
      have hl2 : Real.log (2 * (1 - w)) ≤ 2 * (1 - w) - 1 :=
        Real.log_le_sub_one_of_pos (by dsimp [w]; norm_num)
      have h1 : w * Real.log (2 * w) ≤ w * (2 * w - 1) :=
        mul_le_mul_of_nonneg_left hl1 (by dsimp [w]; norm_num)
      have h2 : (1 - w) * Real.log (2 * (1 - w)) ≤ (1 - w) * (2 * (1 - w) - 1) :=
        mul_le_mul_of_nonneg_left hl2 (by dsimp [w]; norm_num)
      dsimp [w] at h1 h2
      linarith
    have hrpow_eq :
        (2 : ℝ) ^ ((2 : ℝ) * (1 - listRecEntropyBase 2 1 w)) =
          Real.exp (2 * (Real.log 2 - Real.binEntropy w)) := by
      have h2_cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [listRecEntropyBase_one_list (by omega), Real.qaryEntropyBase_def,
        Real.qaryEntropy_two, Real.rpow_def_of_pos zero_lt_two, h2_cast]
      congr 1
      field_simp [hlog2_pos.ne']
    have hexp_ub : Real.exp (2 * (Real.log 2 - Real.binEntropy w)) ≤ 1250 / 1249 := by
      have h1 : Real.exp (2 * (Real.log 2 - Real.binEntropy w)) ≤ Real.exp (1 / 1250) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1249 : ℝ) / 1250 ≤ Real.exp (-(1 / 1250 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 1250 : ℝ))]
      have h3 : Real.exp (1 / 1250 : ℝ) ≤ 1250 / 1249 := by
        rw [show (1 / 1250 : ℝ) = -(-(1 / 1250 : ℝ)) by ring, Real.exp_neg,
          inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        nlinarith
      exact h1.trans h3
    have hsqrt_ub : Real.sqrt (8 * 2 * w * (1 - w)) ≤ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      dsimp [w]
      norm_num
    have hlog2_ub : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hsqrt_nn : 0 ≤ Real.sqrt (8 * 2 * w * (1 - w)) := by positivity
    have hp1 :
        (2 : ℝ) * Real.log 2 * Real.sqrt (8 * 2 * w * (1 - w)) ≤
          2 * 0.6931471808 * 2 := by
      have h1 : (2 : ℝ) * Real.log 2 ≤ 2 * 0.6931471808 := by linarith
      exact mul_le_mul h1 hsqrt_ub hsqrt_nn (by norm_num)
    have hp2 :
        (2 : ℝ) * Real.log 2 * Real.sqrt (8 * 2 * w * (1 - w)) *
            (2 : ℝ) ^ ((2 : ℝ) * (1 - listRecEntropyBase 2 1 w)) ≤
          (2 * 0.6931471808 * 2) * (1250 / 1249) := by
      rw [hrpow_eq]
      exact mul_le_mul hp1 hexp_ub (Real.exp_pos _).le (by norm_num)
    dsimp [w] at hp2
    linarith

end Covering

/-! ### 3. $\ell_\infty$ Covering Net of the Standard Probability Simplex -/

section SimplexNet

/-- **Simplex $\ell_\infty$-net** (`sec-list-dec-qary-ub.tex:64-67`): for any nonempty finite type
`α` of cardinality `d = Fintype.card α` and `ε > 0`, there is a finite subset `N ⊆ stdSimplexSet α`
of size at most `(d / (2 * ε) + 1) ^ d` such that every `P ∈ stdSimplexSet α` lies within
`ℓ_∞`-distance `ε` of some `Q ∈ N`. -/
theorem exists_stdSimplex_linf_net {α : Type*} [Fintype α] [Nonempty α] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (α → ℝ),
      (∀ Q ∈ N, Q ∈ stdSimplexSet α) ∧
      (N.card : ℝ) ≤ ((Fintype.card α : ℝ) / (2 * ε) + 1) ^ Fintype.card α ∧
      ∀ P ∈ stdSimplexSet α, ∃ Q ∈ N, ∀ a : α, |P a - Q a| ≤ ε := by
  classical
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := α))) with hd1 | hd2
  · have hd1' : Fintype.card α = 1 := hd1.symm
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hd1'.le
    let Q₀ : α → ℝ := fun _ ↦ 1
    refine ⟨{Q₀}, ?_, ?_, ?_⟩
    · intro Q hQ
      rw [Finset.mem_singleton.mp hQ, mem_stdSimplexSet_iff]
      refine ⟨fun _ ↦ zero_le_one, ?_⟩
      simp [hd1', Q₀]
    · have hge : (1 : ℝ) ≤ (Fintype.card α : ℝ) / (2 * ε) + 1 := by
        have : 0 ≤ (Fintype.card α : ℝ) / (2 * ε) := by positivity
        linarith
      rw [hd1'] at hge
      rw [Finset.card_singleton, Nat.cast_one, hd1', pow_one]
      exact hge
    · intro P hP
      rw [mem_stdSimplexSet_iff] at hP
      refine ⟨Q₀, Finset.mem_singleton_self Q₀, fun a ↦ ?_⟩
      have huniq : Finset.univ = ({a} : Finset α) := by
        ext b
        simp [Subsingleton.elim b a]
      have hPa : P a = 1 := by
        simpa [huniq] using hP.2
      simp [Q₀, hPa, hε.le]
  · let m : ℕ := Nat.ceil (1 / ε)
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos one_pos hε)
    have hm_real_pos : (0 : ℝ) < m := by positivity
    let box : (α → Fin m) → Set (α → ℝ) := fun k ↦
      {P | P ∈ stdSimplexSet α ∧
        ∀ a : α, ((k a : ℕ) : ℝ) / m ≤ P a ∧ P a ≤ ((k a : ℕ) + 1 : ℝ) / m}
    let active : Finset (α → Fin m) := Finset.univ.filter fun k ↦ (box k).Nonempty
    let rep : (α → Fin m) → (α → ℝ) := fun k ↦
      if h : (box k).Nonempty then h.some else fun _ ↦ 0
    let N : Finset (α → ℝ) := active.image rep
    refine ⟨N, ?_, ?_, ?_⟩
    · intro Q hQ
      rw [Finset.mem_image] at hQ
      obtain ⟨k, hk, rfl⟩ := hQ
      rw [Finset.mem_filter] at hk
      have hne : (box k).Nonempty := hk.2
      dsimp [rep]
      split_ifs
      exact hne.some_mem.1
    · have hN_card : N.card ≤ m ^ Fintype.card α := by
        have h1 : N.card ≤ active.card := Finset.card_image_le
        have h2 : active.card ≤ (Finset.univ : Finset (α → Fin m)).card := Finset.card_filter_le _ _
        have h3 : (Finset.univ : Finset (α → Fin m)).card = m ^ Fintype.card α := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        omega
      have hm_ub : (m : ℝ) ≤ (Fintype.card α : ℝ) / (2 * ε) + 1 := by
        have hceil : (m : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
        have hd_real : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd2
        have hdiv : 1 / ε ≤ (Fintype.card α : ℝ) / (2 * ε) := by
          rw [div_le_div_iff₀ hε (by positivity)]
          nlinarith
        linarith
      have hcast : (N.card : ℝ) ≤ (m : ℝ) ^ Fintype.card α := by
        have h := Nat.cast_le (α := ℝ).mpr hN_card
        simpa using h
      exact hcast.trans (pow_le_pow_left₀ hm_real_pos.le hm_ub _)
    · intro P hP
      have hP' := mem_stdSimplexSet_iff.mp hP
      have hP_le_one : ∀ a : α, P a ≤ 1 := fun a ↦ by
        have hs := Finset.single_le_sum (fun b _ ↦ hP'.1 b) (Finset.mem_univ a)
        linarith [hP'.2]
      let k : α → Fin m := fun a ↦
        ⟨min ⌊(m : ℝ) * P a⌋₊ (m - 1),
          lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos one_pos)⟩
      have hPk : P ∈ box k := by
        refine ⟨hP, fun a ↦ ?_⟩
        have hmul_nn : 0 ≤ (m : ℝ) * P a := mul_nonneg hm_real_pos.le (hP'.1 a)
        constructor
        · rw [div_le_iff₀ hm_real_pos]
          have hmin : ((min ⌊(m : ℝ) * P a⌋₊ (m - 1) : ℕ) : ℝ) ≤ (⌊(m : ℝ) * P a⌋₊ : ℝ) := by
            exact_mod_cast min_le_left _ _
          exact hmin.trans (Nat.floor_le hmul_nn) |>.trans_eq (mul_comm _ _)
        · rw [le_div_iff₀ hm_real_pos]
          rcases le_or_gt ⌊(m : ℝ) * P a⌋₊ (m - 1) with hle | hlt
          · have hmin : min ⌊(m : ℝ) * P a⌋₊ (m - 1) = ⌊(m : ℝ) * P a⌋₊ := min_eq_left hle
            change P a * m ≤ ((min ⌊(m : ℝ) * P a⌋₊ (m - 1) : ℕ) : ℝ) + 1
            rw [hmin, mul_comm]
            exact (Nat.lt_floor_add_one ((m : ℝ) * P a)).le
          · have hmin : min ⌊(m : ℝ) * P a⌋₊ (m - 1) = m - 1 := min_eq_right hlt.le
            change P a * m ≤ ((min ⌊(m : ℝ) * P a⌋₊ (m - 1) : ℕ) : ℝ) + 1
            rw [hmin, Nat.cast_sub hm_pos, Nat.cast_one, sub_add_cancel]
            exact mul_le_of_le_one_left hm_real_pos.le (hP_le_one a)
      have hne : (box k).Nonempty := ⟨P, hPk⟩
      have hk_mem : k ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      refine ⟨rep k, Finset.mem_image_of_mem rep hk_mem, fun a ↦ ?_⟩
      have hQ : rep k ∈ box k := by
        dsimp [rep]
        split_ifs
        exact hne.some_mem
      have hPa := hPk.2 a
      have hQa := hQ.2 a
      have h1m : 1 / (m : ℝ) ≤ ε := by
        rw [div_le_iff₀ hm_real_pos]
        have hc : 1 / ε ≤ (m : ℝ) := Nat.le_ceil (1 / ε)
        have h1 : 1 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hc
        linarith
      have hwidth : (((k a : ℕ) + 1 : ℝ) / m) - ((k a : ℕ) : ℝ) / m = 1 / (m : ℝ) := by
        field_simp [hm_real_pos.ne']; ring
      rw [abs_le]
      constructor <;> linarith

end SimplexNet

end Papers.arxiv_2210_07754
