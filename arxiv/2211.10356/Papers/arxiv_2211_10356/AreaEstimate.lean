module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingliang Zhu and Antal Joós, "Packing 1.35·10^{11} rectangles into a unit square",
arXiv:2211.10356 (v1), https://arxiv.org/abs/2211.10356. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Geometry.Packing.RectanglePacking.Shelves
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_10356.SeriesAndBox

import PaperLib.Geometry.Packing.RectanglePacking.Regions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2211_10356.Witness

/-!
# Meir–Moser Area Estimate and Dyadic Tail Packing

Formalization of the dyadic strip decomposition, L-shaped area-estimation theorem, and final
corollaries for packing the Meir–Moser rectangles `P_i` (`1 / i × 1 / (i + 1)`, `i ∈ ℕ+`) given an
initial packing of `P_1, ..., P_{n - 1}` in `[0, 1]^2`.

## Main declarations

- Harmonic integral and block bounds: `integral_inv_ico_eq_log_two`,
  `sum_Ico_inv_lt_log_two_add`, `log_two_add_inv_lt_one`
- Strip length and packings: `rowOneLength`, `rowOneLength_def`, `rowOneLength_pos`,
  `rowOneLength_lt`, `rowOneLength_lt_one`, `hasMeirMoserRowOnePacking`,
  `hasMeirMoserTailRowsPacking`, `hasMeirMoserTail_rect_packing`, `meirMoserPartitionEquiv`
- Main area-estimation theorems and non-vacuity check:
  `pack_all_of_pack_prefix_lShaped_ge_two`, `pack_all_of_pack_prefix_ge_two`,
  `pack_all_of_pack_prefix_lShaped`, `pack_all_of_pack_prefix`, `pack_all_two_unconditional`
- Figure 1 1000-rectangle packing, 1360-rectangle grid witness, and Subsection 2.3 corollaries:
  `hasMeirMoserPrefixPacking_1000`, `hasMeirMoserPrefixPacking_1360`,
  `pack_all_1000_lShaped_unconditional`, `pack_all_1000_unconditional`,
  `pack_all_from_emptyBox_corollary`, `pack_all_from_emptyBox_epsilon_bound`,
  `pack_all_from_emptyBox_lShaped_epsilon_bound`

## Source correspondence

Corresponds to `packing_rectangles02.3.tex` (`arXiv:2211.10356v1`):
- Section 2 (Figure 1, 1000-rectangle `[0, 1]^2` packing): `hasMeirMoserPrefixPacking_1000`,
  `hasMeirMoserPrefixPacking_1360`.
- Subsection 2.3 (Theorem 2.1 at lines 182–185, dyadic strip packing proof at lines 187–223, and
  Corollary 2.2 at lines 227–229): `integral_inv_ico_eq_log_two`, `sum_Ico_inv_lt_log_two_add`,
  `log_two_add_inv_lt_one`, `hasMeirMoserRowOnePacking`, `hasMeirMoserTailRowsPacking`,
  `hasMeirMoserTail_rect_packing`, `pack_all_of_pack_prefix_lShaped`,
  `pack_all_of_pack_prefix`, `pack_all_1000_unconditional`, `pack_all_from_emptyBox_corollary`,
  `pack_all_from_emptyBox_epsilon_bound`, `pack_all_from_emptyBox_lShaped_epsilon_bound`.

## Formalization Notes

None in the main theorem or corollary statements; the line-211 proof-step index discrepancy is
documented and repaired in `Papers.arxiv_2211_10356.Errata`.
-/

public section

namespace Papers.arxiv_2211_10356

open PaperLib.EuclideanGeometry

/-! ### Harmonic integral and block bounds -/

section HarmonicBounds

/-- Exact integral of `1 / x` over `[m, 2m]` for `1 ≤ m`: `∫ x in m..2m, x⁻¹ = log 2`. -/
theorem integral_inv_ico_eq_log_two {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (m : ℝ)..(2 * m : ℝ), x⁻¹ = Real.log 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [integral_inv_of_pos hm_pos h2m_pos, mul_div_cancel_right₀ 2 hm_pos.ne']

/-- Strict logarithmic upper bound on a dyadic harmonic block: for `1 ≤ m`,
`∑ k ∈ Finset.Ico m (2 * m), 1 / k < Real.log 2 + 1 / (2 * m)`. -/
theorem sum_Ico_inv_lt_log_two_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico m (2 * m), (1 : ℝ) / (k : ℝ) < Real.log 2 + 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hterm : ∀ k ∈ Finset.Ico m (2 * m),
      (1 : ℝ) / ((k : ℝ) + 1) < Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := hm.trans (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have harg_ne : -((1 : ℝ) / ((k : ℝ) + 1)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    have hexp := Real.add_one_lt_exp harg_ne
    have hdiv_pos : 0 < (k : ℝ) / ((k : ℝ) + 1) := by positivity
    have hdiv_eq : -((1 : ℝ) / ((k : ℝ) + 1)) + 1 = (k : ℝ) / ((k : ℝ) + 1) := by
      field_simp
      ring
    rw [hdiv_eq] at hexp
    have hlog := (Real.log_lt_iff_lt_exp hdiv_pos).mpr hexp
    rw [Real.log_div hk_pos.ne' (by positivity)] at hlog
    linarith
  have hne : (Finset.Ico m (2 * m)).Nonempty := ⟨m, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hsum_log :
      ∑ k ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((k : ℝ) + 1) <
        ∑ k ∈ Finset.Ico m (2 * m), (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne hterm
  have htelesc_log :
      ∑ k ∈ Finset.Ico m (2 * m), (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) = Real.log 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hdiff : 2 * m - m = m := by omega
    rw [hdiff]
    have hcongr :
        ∑ i ∈ Finset.range m, (Real.log ((↑(m + i) : ℝ) + 1) - Real.log (↑(m + i) : ℝ)) =
          ∑ i ∈ Finset.range m,
            (Real.log ((↑(m + (i + 1)) : ℝ)) - Real.log ((↑(m + i) : ℝ))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring_nf
    rw [hcongr, Finset.sum_range_sub (fun i ↦ Real.log ((↑(m + i) : ℝ))) m, add_zero]
    push_cast
    rw [← two_mul, ← Real.log_div (by positivity) hm_pos.ne',
      mul_div_cancel_right₀ 2 hm_pos.ne']
  have hsplit :
      ∑ k ∈ Finset.Ico m (2 * m), (1 : ℝ) / (k : ℝ) =
        ∑ k ∈ Finset.Ico m (2 * m), ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) +
          ∑ k ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((k : ℝ) + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have htelesc_inv :
      ∑ k ∈ Finset.Ico m (2 * m), ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1)) =
        1 / (2 * (m : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hdiff : 2 * m - m = m := by omega
    rw [hdiff]
    have hcongr :
        ∑ i ∈ Finset.range m, ((1 : ℝ) / (↑(m + i) : ℝ) - (1 : ℝ) / ((↑(m + i) : ℝ) + 1)) =
          ∑ i ∈ Finset.range m,
            ((1 : ℝ) / (↑(m + i) : ℝ) - (1 : ℝ) / (↑(m + (i + 1)) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring_nf
    rw [hcongr, Finset.sum_range_sub' (fun i ↦ (1 : ℝ) / (↑(m + i) : ℝ)) m]
    push_cast
    field_simp
    ring
  linarith [hsplit, htelesc_inv, hsum_log, htelesc_log]

/-- For `2 ≤ n`, the row-length upper bound `Real.log 2 + 1 / (2 * n)` is strictly less than
`1`. -/
theorem log_two_add_inv_lt_one {n : ℕ} (hn : 2 ≤ n) :
    Real.log 2 + 1 / (2 * (n : ℝ)) < 1 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hinv : 1 / (2 * (n : ℝ)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith [Real.log_two_lt_d9]

end HarmonicBounds

/-! ### Row-one length and dyadic strip packings -/

section StripPackings

/-- Total length `∑ k ∈ Finset.Ico n (2 * n), 1 / k` of the first dyadic row `P_n, ..., P_{2n-1}`.
-/
noncomputable def rowOneLength (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico n (2 * n), (1 : ℝ) / (k : ℝ)

theorem rowOneLength_def (n : ℕ) :
    rowOneLength n = ∑ k ∈ Finset.Ico n (2 * n), (1 : ℝ) / (k : ℝ) := by
  rfl

/-- For `1 ≤ n`, `rowOneLength n` is strictly positive. -/
theorem rowOneLength_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rowOneLength n := by
  rw [rowOneLength_def]
  have hmem : n ∈ Finset.Ico n (2 * n) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hle : (1 : ℝ) / (n : ℝ) ≤ ∑ k ∈ Finset.Ico n (2 * n), (1 : ℝ) / (k : ℝ) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ))
      (fun k _ ↦ show (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ) by positivity) hmem
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  exact lt_of_lt_of_le hpos hle

/-- For `1 ≤ n`, `rowOneLength n < Real.log 2 + 1 / (2 * n)`. -/
theorem rowOneLength_lt {n : ℕ} (hn : 1 ≤ n) :
    rowOneLength n < Real.log 2 + 1 / (2 * (n : ℝ)) := by
  rw [rowOneLength_def]
  exact sum_Ico_inv_lt_log_two_add hn

/-- For `2 ≤ n`, `rowOneLength n < 1`. -/
theorem rowOneLength_lt_one {n : ℕ} (hn : 2 ≤ n) : rowOneLength n < 1 :=
  (rowOneLength_lt (by omega : 1 ≤ n)).trans (log_two_add_inv_lt_one hn)

private lemma sum_meirMoserWidth_fin_eq_Ico {m : ℕ} (hm : 1 ≤ m) :
    ∑ r : Fin m, max (meirMoserWidth ⟨m + r.1, by omega⟩) 0 =
      ∑ k ∈ Finset.Ico m (2 * m), (1 : ℝ) / (k : ℝ) := by
  have hmax : ∀ r : Fin m,
      max (meirMoserWidth ⟨m + r.1, by omega⟩) 0 = 1 / ((m + r.1 : ℕ) : ℝ) := fun r ↦ by
    have hnn := meirMoserWidth_nonneg (⟨m + r.1, by omega⟩ : ℕ+)
    have hdef := meirMoserWidth_def (⟨m + r.1, by omega⟩ : ℕ+)
    rw [max_eq_left hnn, hdef]
    rfl
  rw [Finset.sum_congr rfl fun r _ ↦ hmax r,
    Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) / ((m + k : ℕ) : ℝ)),
    Finset.sum_Ico_eq_sum_range]
  have hdiff : 2 * m - m = m := by omega
  rw [hdiff]

private lemma isAxisParallelRectPacking_meirMoserBlock {m : ℕ} (hm : 1 ≤ m) :
    IsAxisParallelRectPacking
      (fun r : Fin m ↦ meirMoserWidth ⟨m + r.1, by omega⟩)
      (fun r : Fin m ↦ meirMoserHeight ⟨m + r.1, by omega⟩)
      (∑ k ∈ Finset.Ico m (2 * m), (1 : ℝ) / (k : ℝ)) (1 / (m : ℝ))
      (fun r ↦ ∑ s ∈ Finset.Iio r, max (meirMoserWidth ⟨m + s.1, by omega⟩) 0)
      (fun _ ↦ 0) := by
  refine isAxisParallelRectPacking_shelf_fin (by positivity) (fun r ↦ ?_) ?_
  · have hdef := meirMoserHeight_def (⟨m + r.1, by omega⟩ : ℕ+)
    rw [hdef]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    refine one_div_le_one_div_of_le hm_pos ?_
    change (m : ℝ) ≤ ((m + r.1 : ℕ) : ℝ) + 1
    push_cast
    linarith
  · exact (sum_meirMoserWidth_fin_eq_Ico hm).le

/-- Row 1 packing: for `1 ≤ n`, the rectangles `P_n, ..., P_{2n-1}` pack rotatably inside
`[0, 1 / n] × [0, rowOneLength n]`. -/
theorem hasMeirMoserRowOnePacking {n : ℕ} (hn : 1 ≤ n) :
    HasAxisParallelRotatableRectPacking
      (fun r : Fin n ↦ meirMoserWidth ⟨n + r.1, by omega⟩)
      (fun r : Fin n ↦ meirMoserHeight ⟨n + r.1, by omega⟩)
      (1 / (n : ℝ)) (rowOneLength n) := by
  rw [rowOneLength_def]
  exact ⟨_, _, _, (isAxisParallelRectPacking_meirMoserBlock hn).of_nonrot.swap_axes⟩

/-- Tail rows packing: for `1 ≤ n`, the dyadic rows `P_{2^{j+1}n}, ..., P_{2^{j+2}n - 1}`
(`j : ℕ`) pack rotatably inside `[0, Real.log 2 + 1 / (4 * n)] × [0, 1 / n]`. -/
theorem hasMeirMoserTailRowsPacking {n : ℕ} (hn : 1 ≤ n) :
    HasAxisParallelRotatableRectPacking
      (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
        meirMoserWidth ⟨2 ^ (p.1 + 1) * n + p.2.1,
          by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩)
      (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
        meirMoserHeight ⟨2 ^ (p.1 + 1) * n + p.2.1,
          by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩)
      (Real.log 2 + 1 / (4 * (n : ℝ))) (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega : 0 < n)
  let Hk : ℕ → ℝ := fun j ↦ 1 / ((2 ^ (j + 1) * n : ℕ) : ℝ)
  have hHk_eq : ∀ j : ℕ, Hk j = (1 / (n : ℝ)) / 2 / (2 : ℝ) ^ j := fun j ↦ by
    dsimp only [Hk]
    push_cast
    rw [pow_succ']
    field_simp [hn_pos.ne']
  have hsum : Summable Hk := by
    rw [show Hk = fun j ↦ (1 / (n : ℝ)) / 2 / (2 : ℝ) ^ j from funext hHk_eq]
    exact summable_geometric_two' (1 / (n : ℝ))
  have htsum : ∑' j : ℕ, Hk j ≤ 1 / (n : ℝ) := by
    rw [show Hk = fun j ↦ (1 / (n : ℝ)) / 2 / (2 : ℝ) ^ j from funext hHk_eq]
    exact (tsum_geometric_two' (1 / (n : ℝ))).le
  have hrow : ∀ j : ℕ,
      HasAxisParallelRectPacking
        (fun r : Fin (2 ^ (j + 1) * n) ↦
          meirMoserWidth ⟨2 ^ (j + 1) * n + r.1,
            by have : 0 < 2 ^ (j + 1) := pow_pos (by decide) _; omega⟩)
        (fun r : Fin (2 ^ (j + 1) * n) ↦
          meirMoserHeight ⟨2 ^ (j + 1) * n + r.1,
            by have : 0 < 2 ^ (j + 1) := pow_pos (by decide) _; omega⟩)
        (Real.log 2 + 1 / (4 * (n : ℝ))) (Hk j) := fun j ↦ by
    have hm : 1 ≤ 2 ^ (j + 1) * n := by
      have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      nlinarith
    have hlt := sum_Ico_inv_lt_log_two_add hm
    have h2 : 4 * (n : ℝ) ≤ 2 * ((2 ^ (j + 1) * n : ℕ) : ℝ) := by
      have hpow : 2 ≤ 2 ^ (j + 1) := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hnat : 4 * n ≤ 2 * (2 ^ (j + 1) * n) := by nlinarith
      exact_mod_cast hnat
    have hinv : 1 / (2 * ((2 ^ (j + 1) * n : ℕ) : ℝ)) ≤ 1 / (4 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) h2
    have hW : ∑ k ∈ Finset.Ico (2 ^ (j + 1) * n) (2 * (2 ^ (j + 1) * n)), (1 : ℝ) / (k : ℝ) ≤
        Real.log 2 + 1 / (4 * (n : ℝ)) := by
      linarith [hlt, hinv]
    exact ⟨_, _, (isAxisParallelRectPacking_meirMoserBlock hm).mono_box hW le_rfl⟩
  exact (hasAxisParallelRectPacking_stack_rows_nat (fun _ ↦ le_rfl) hsum htsum hrow).of_nonrot

private lemma sigma_fin_eq {f : ℕ → ℕ} {a b : ℕ} {x : Fin (f a)} {y : Fin (f b)}
    (hab : a = b) (hval : x.1 = y.1) :
    (⟨a, x⟩ : Σ k, Fin (f k)) = ⟨b, y⟩ := by
  subst hab
  exact congrArg (Sigma.mk a) (Fin.ext hval)

private def tailFromPartitionEquiv {n : ℕ} (hn : 1 ≤ n) :
    {k : ℕ+ // n ≤ (k : ℕ)} ≃ Σ j : ℕ, Fin (2 ^ j * n) where
  toFun k :=
    let q := (k.1 : ℕ) / n
    let j := Nat.log2 q
    have hq_ge : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using k.2)
    have hq_ne : q ≠ 0 := by omega
    have hlo : 2 ^ j * n ≤ (k.1 : ℕ) :=
      (Nat.le_div_iff_mul_le (by omega)).mp (Nat.log2_self_le hq_ne)
    have hhi : (k.1 : ℕ) < 2 ^ (j + 1) * n :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp Nat.lt_log2_self
    have hhi' : (k.1 : ℕ) - 2 ^ j * n < 2 ^ j * n := by
      have hpow : 2 ^ (j + 1) * n = 2 * (2 ^ j * n) := by
        rw [pow_succ']
        ring
      omega
    ⟨j, ⟨(k.1 : ℕ) - 2 ^ j * n, hhi'⟩⟩
  invFun p :=
    ⟨⟨2 ^ p.1 * n + p.2.1, by have : 0 < 2 ^ p.1 := pow_pos (by decide) _; omega⟩,
      by
        have h1 : 1 ≤ 2 ^ p.1 := Nat.one_le_two_pow
        have hmul : n ≤ 2 ^ p.1 * n := Nat.le_mul_of_pos_left n h1
        simp only [PNat.mk_coe]
        omega⟩
  left_inv k := by
    dsimp only
    have hq_ge : 1 ≤ (k.1 : ℕ) / n :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using k.2)
    have hq_ne : (k.1 : ℕ) / n ≠ 0 := by omega
    have hlo : 2 ^ Nat.log2 ((k.1 : ℕ) / n) * n ≤ (k.1 : ℕ) :=
      (Nat.le_div_iff_mul_le (by omega)).mp (Nat.log2_self_le hq_ne)
    refine Subtype.ext (PNat.eq ?_)
    change 2 ^ Nat.log2 ((k.1 : ℕ) / n) * n +
      ((k.1 : ℕ) - 2 ^ Nat.log2 ((k.1 : ℕ) / n) * n) = (k.1 : ℕ)
    exact Nat.add_sub_cancel' hlo
  right_inv p := by
    rcases p with ⟨j, r⟩
    dsimp only
    have hq_lo : 2 ^ j ≤ (2 ^ j * n + r.1) / n :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_add_right _ _)
    have hq_hi : (2 ^ j * n + r.1) / n < 2 ^ (j + 1) := by
      refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
      have hpow2 : 2 ^ (j + 1) * n = 2 ^ j * n + 2 ^ j * n := by
        rw [pow_succ']
        ring
      omega
    have hq_ne : (2 ^ j * n + r.1) / n ≠ 0 := by
      have : 0 < 2 ^ j := pow_pos (by decide) _
      omega
    have hlog : Nat.log2 ((2 ^ j * n + r.1) / n) = j :=
      (Nat.log2_eq_iff hq_ne).mpr ⟨hq_lo, hq_hi⟩
    refine sigma_fin_eq (f := fun m : ℕ ↦ 2 ^ m * n) ?_ ?_
    · change Nat.log2 ((2 ^ j * n + r.1) / n) = j
      exact hlog
    · change (2 ^ j * n + r.1) - 2 ^ Nat.log2 ((2 ^ j * n + r.1) / n) * n = r.1
      rw [hlog, Nat.add_sub_cancel_left]

/-- Rectangular container packing for the tail (`packing_rectangles02.3.tex`, lines 192–196 &
214): for `1 ≤ n`, all rectangles `P_n, P_{n+1}, ...` pack without rotation into a rectangle of
dimensions `(Real.log 2 + 1 / (2 * n)) × (2 / n)`. -/
theorem hasMeirMoserTail_rect_packing {n : ℕ} (hn : 1 ≤ n) :
    HasAxisParallelRectPacking
      (fun i : {k : ℕ+ // n ≤ (k : ℕ)} ↦ meirMoserWidth i.1)
      (fun i ↦ meirMoserHeight i.1)
      (Real.log 2 + 1 / (2 * (n : ℝ))) (2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Hk : ℕ → ℝ := fun j ↦ 1 / ((2 ^ j * n : ℕ) : ℝ)
  have hHk_eq : ∀ j : ℕ, Hk j = (1 / (n : ℝ)) / (2 : ℝ) ^ j := fun j ↦ by
    dsimp only [Hk]
    push_cast
    ring
  have hsum : Summable Hk := by
    rw [show Hk = fun j ↦ (1 / (n : ℝ)) / (2 : ℝ) ^ j from funext hHk_eq]
    exact (summable_geometric_two' (2 * (1 / (n : ℝ)))).congr fun j ↦ by ring
  have htsum : ∑' j : ℕ, Hk j ≤ 2 / (n : ℝ) := by
    have hgeom := tsum_geometric_two' (2 * (1 / (n : ℝ)))
    have hcongr : ∑' j : ℕ, Hk j = ∑' j : ℕ, (2 * (1 / (n : ℝ))) / 2 / (2 : ℝ) ^ j := by
      refine tsum_congr fun j ↦ ?_
      rw [hHk_eq j]
      ring
    rw [hcongr, hgeom]
    ring_nf
    exact le_rfl
  have hrow : ∀ j : ℕ,
      HasAxisParallelRectPacking
        (fun r : Fin (2 ^ j * n) ↦
          meirMoserWidth ⟨2 ^ j * n + r.1,
            by have : 0 < 2 ^ j := pow_pos (by decide) _; omega⟩)
        (fun r : Fin (2 ^ j * n) ↦
          meirMoserHeight ⟨2 ^ j * n + r.1,
            by have : 0 < 2 ^ j := pow_pos (by decide) _; omega⟩)
        (Real.log 2 + 1 / (2 * (n : ℝ))) (Hk j) := fun j ↦ by
    have hm : 1 ≤ 2 ^ j * n := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      nlinarith
    have hlt := sum_Ico_inv_lt_log_two_add hm
    have h2 : 2 * (n : ℝ) ≤ 2 * ((2 ^ j * n : ℕ) : ℝ) := by
      have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hnat : 2 * n ≤ 2 * (2 ^ j * n) := by nlinarith
      exact_mod_cast hnat
    have hinv : 1 / (2 * ((2 ^ j * n : ℕ) : ℝ)) ≤ 1 / (2 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) h2
    have hW : ∑ k ∈ Finset.Ico (2 ^ j * n) (2 * (2 ^ j * n)), (1 : ℝ) / (k : ℝ) ≤
        Real.log 2 + 1 / (2 * (n : ℝ)) := by
      linarith [hlt, hinv]
    exact ⟨_, _, (isAxisParallelRectPacking_meirMoserBlock hm).mono_box hW le_rfl⟩
  have hsigma := hasAxisParallelRectPacking_stack_rows_nat (fun _ ↦ le_rfl) hsum htsum hrow
  let e := tailFromPartitionEquiv hn
  have hcomp := hsigma.comp_injective e.injective
  have hwe :
      (fun p : Σ j : ℕ, Fin (2 ^ j * n) ↦
        meirMoserWidth ⟨2 ^ p.1 * n + p.2.1,
          by have : 0 < 2 ^ p.1 := pow_pos (by decide) _; omega⟩) ∘ e =
        fun i : {k : ℕ+ // n ≤ (k : ℕ)} ↦ meirMoserWidth i.1 := by
    funext i
    simp only [Function.comp_apply]
    have hleft : e.symm (e i) = i := e.left_inv i
    exact congrArg (fun x : {k : ℕ+ // n ≤ (k : ℕ)} ↦ meirMoserWidth x.1) hleft
  have hhe :
      (fun p : Σ j : ℕ, Fin (2 ^ j * n) ↦
        meirMoserHeight ⟨2 ^ p.1 * n + p.2.1,
          by have : 0 < 2 ^ p.1 := pow_pos (by decide) _; omega⟩) ∘ e =
        fun i : {k : ℕ+ // n ≤ (k : ℕ)} ↦ meirMoserHeight i.1 := by
    funext i
    simp only [Function.comp_apply]
    have hleft : e.symm (e i) = i := e.left_inv i
    exact congrArg (fun x : {k : ℕ+ // n ≤ (k : ℕ)} ↦ meirMoserHeight x.1) hleft
  rwa [hwe, hhe] at hcomp

end StripPackings

/-! ### Dyadic partition equivalence -/

section PartitionEquiv

/-- Explicit dyadic partition equivalence splitting `ℕ+` into the prefix `1..n-1`, row 1
(`n..2n-1`), and the countable dyadic tail rows (`2^{j+1}n..2^{j+2}n-1`, `j : ℕ`). -/
def meirMoserPartitionEquiv {n : ℕ} (hn : 1 ≤ n) :
    ℕ+ ≃ {i : ℕ+ // (i : ℕ) ≤ n - 1} ⊕ Fin n ⊕ (Σ j : ℕ, Fin (2 ^ (j + 1) * n)) where
  toFun k :=
    if h1 : (k : ℕ) ≤ n - 1 then
      Sum.inl ⟨k, h1⟩
    else if h2 : (k : ℕ) < 2 * n then
      Sum.inr (Sum.inl ⟨(k : ℕ) - n, by omega⟩)
    else
      let q := (k : ℕ) / n
      let j := Nat.log2 q - 1
      have hq_ge : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hq_ne : q ≠ 0 := by omega
      have hlog_ge : 1 ≤ Nat.log2 q := (Nat.le_log2 hq_ne).mpr (by simpa using hq_ge)
      have hj_succ : j + 1 = Nat.log2 q := Nat.sub_add_cancel hlog_ge
      have hlo : 2 ^ (j + 1) * n ≤ (k : ℕ) := by
        rw [hj_succ]
        exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.log2_self_le hq_ne)
      have hhi : (k : ℕ) < 2 ^ (j + 2) * n := by
        rw [show j + 2 = Nat.log2 q + 1 by omega]
        exact (Nat.div_lt_iff_lt_mul (by omega)).mp Nat.lt_log2_self
      have hhi' : (k : ℕ) - 2 ^ (j + 1) * n < 2 ^ (j + 1) * n := by
        have hpow : 2 ^ (j + 2) * n = 2 * (2 ^ (j + 1) * n) := by
          rw [pow_succ']
          ring
        omega
      Sum.inr (Sum.inr ⟨j, ⟨(k : ℕ) - 2 ^ (j + 1) * n, hhi'⟩⟩)
  invFun
    | Sum.inl i => i.1
    | Sum.inr (Sum.inl r) => ⟨n + r.1, by omega⟩
    | Sum.inr (Sum.inr ⟨j, r⟩) =>
      ⟨2 ^ (j + 1) * n + r.1, by have : 0 < 2 ^ (j + 1) := pow_pos (by decide) _; omega⟩
  left_inv k := by
    dsimp only
    split_ifs with h1 h2
    · rfl
    · refine PNat.eq ?_
      change n + ((k : ℕ) - n) = (k : ℕ)
      omega
    · dsimp only
      have hq_ge : 2 ≤ (k : ℕ) / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hq_ne : (k : ℕ) / n ≠ 0 := by omega
      have hlog_ge : 1 ≤ Nat.log2 ((k : ℕ) / n) :=
        (Nat.le_log2 hq_ne).mpr (by simpa using hq_ge)
      have hlo : 2 ^ (Nat.log2 ((k : ℕ) / n) - 1 + 1) * n ≤ (k : ℕ) := by
        rw [Nat.sub_add_cancel hlog_ge]
        exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.log2_self_le hq_ne)
      refine PNat.eq ?_
      change 2 ^ (Nat.log2 ((k : ℕ) / n) - 1 + 1) * n +
        ((k : ℕ) - 2 ^ (Nat.log2 ((k : ℕ) / n) - 1 + 1) * n) = (k : ℕ)
      exact Nat.add_sub_cancel' hlo
  right_inv p := by
    rcases p with i | r | ⟨j, r⟩
    · dsimp only
      exact dite_eq_left i.2
    · dsimp only
      split_ifs with h1 h2
      · exfalso; change n + r.1 ≤ n - 1 at h1; omega
      · refine congrArg Sum.inr (congrArg Sum.inl (Fin.ext ?_))
        change (n + r.1) - n = r.1
        exact Nat.add_sub_cancel_left n r.1
      · exfalso; change ¬ n + r.1 < 2 * n at h2; omega
    · dsimp only
      have hpow_ge : 2 ≤ 2 ^ (j + 1) := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul_ge : 2 * n ≤ 2 ^ (j + 1) * n := Nat.mul_le_mul_right n hpow_ge
      split_ifs with h1 h2
      · exfalso; change 2 ^ (j + 1) * n + r.1 ≤ n - 1 at h1; omega
      · exfalso; change 2 ^ (j + 1) * n + r.1 < 2 * n at h2; omega
      · have hq_lo : 2 ^ (j + 1) ≤ (2 ^ (j + 1) * n + r.1) / n :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_add_right _ _)
        have hq_hi : (2 ^ (j + 1) * n + r.1) / n < 2 ^ (j + 1 + 1) := by
          refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
          have hpow2 : 2 ^ (j + 1 + 1) * n = 2 ^ (j + 1) * n + 2 ^ (j + 1) * n := by
            rw [pow_succ']
            ring
          omega
        have hq_ne : (2 ^ (j + 1) * n + r.1) / n ≠ 0 := by
          have : 0 < 2 ^ (j + 1) := pow_pos (by decide) _
          omega
        have hlog : Nat.log2 ((2 ^ (j + 1) * n + r.1) / n) = j + 1 :=
          (Nat.log2_eq_iff hq_ne).mpr ⟨hq_lo, hq_hi⟩
        have hj_eq : Nat.log2 ((2 ^ (j + 1) * n + r.1) / n) - 1 = j := by
          rw [hlog]
          exact Nat.add_sub_cancel j 1
        refine congrArg Sum.inr
          (congrArg Sum.inr (sigma_fin_eq (f := fun m : ℕ ↦ 2 ^ (m + 1) * n) ?_ ?_))
        · change Nat.log2 ((2 ^ (j + 1) * n + r.1) / n) - 1 = j
          exact hj_eq
        · change (2 ^ (j + 1) * n + r.1) -
            2 ^ (Nat.log2 ((2 ^ (j + 1) * n + r.1) / n) - 1 + 1) * n = r.1
          rw [hj_eq, Nat.add_sub_cancel_left]

@[simp, grind =]
theorem meirMoserPartitionEquiv_symm_inl {n : ℕ} (hn : 1 ≤ n)
    (i : {i : ℕ+ // (i : ℕ) ≤ n - 1}) :
    (meirMoserPartitionEquiv hn).symm (Sum.inl i) = i.1 := by
  rfl

@[simp, grind =]
theorem meirMoserPartitionEquiv_symm_inr_inl {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (meirMoserPartitionEquiv hn).symm (Sum.inr (Sum.inl r)) = ⟨n + r.1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem meirMoserPartitionEquiv_symm_inr_inr {n : ℕ} (hn : 1 ≤ n)
    (p : Σ j : ℕ, Fin (2 ^ (j + 1) * n)) :
    (meirMoserPartitionEquiv hn).symm (Sum.inr (Sum.inr p)) =
      ⟨2 ^ (p.1 + 1) * n + p.2.1,
        by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩ := by
  rfl

/-- `meirMoserPartitionEquiv` preserves `meirMoserWidth` across the three-way disjoint union. -/
theorem sum_elim_meirMoserWidth_partitionEquiv {n : ℕ} (hn : 1 ≤ n) (k : ℕ+) :
    Sum.elim (fun i : {i : ℕ+ // (i : ℕ) ≤ n - 1} ↦ meirMoserWidth i.1)
      (Sum.elim (fun r : Fin n ↦ meirMoserWidth ⟨n + r.1, by omega⟩)
        (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
          meirMoserWidth ⟨2 ^ (p.1 + 1) * n + p.2.1,
            by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩))
      (meirMoserPartitionEquiv hn k) = meirMoserWidth k := by
  have hsymm : ∀ q,
      Sum.elim (fun i : {i : ℕ+ // (i : ℕ) ≤ n - 1} ↦ meirMoserWidth i.1)
        (Sum.elim (fun r : Fin n ↦ meirMoserWidth ⟨n + r.1, by omega⟩)
          (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
            meirMoserWidth ⟨2 ^ (p.1 + 1) * n + p.2.1,
              by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩)) q =
        meirMoserWidth ((meirMoserPartitionEquiv hn).symm q) := by
    intro q
    rcases q with i | r | ⟨j, r⟩ <;> rfl
  rw [hsymm, (meirMoserPartitionEquiv hn).symm_apply_apply]

/-- `meirMoserPartitionEquiv` preserves `meirMoserHeight` across the three-way disjoint union. -/
theorem sum_elim_meirMoserHeight_partitionEquiv {n : ℕ} (hn : 1 ≤ n) (k : ℕ+) :
    Sum.elim (fun i : {i : ℕ+ // (i : ℕ) ≤ n - 1} ↦ meirMoserHeight i.1)
      (Sum.elim (fun r : Fin n ↦ meirMoserHeight ⟨n + r.1, by omega⟩)
        (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
          meirMoserHeight ⟨2 ^ (p.1 + 1) * n + p.2.1,
            by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩))
      (meirMoserPartitionEquiv hn k) = meirMoserHeight k := by
  have hsymm : ∀ q,
      Sum.elim (fun i : {i : ℕ+ // (i : ℕ) ≤ n - 1} ↦ meirMoserHeight i.1)
        (Sum.elim (fun r : Fin n ↦ meirMoserHeight ⟨n + r.1, by omega⟩)
          (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
            meirMoserHeight ⟨2 ^ (p.1 + 1) * n + p.2.1,
              by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩)) q =
        meirMoserHeight ((meirMoserPartitionEquiv hn).symm q) := by
    intro q
    rcases q with i | r | ⟨j, r⟩ <;> rfl
  rw [hsymm, (meirMoserPartitionEquiv hn).symm_apply_apply]

end PartitionEquiv

/-! ### Main area-estimation theorem -/

section AreaEstimation

/-- For `2 ≤ n`, any prefix packing of `P_1, ..., P_{n - 1}` in `[0, 1]^2` extends to a
rotatable packing of all `P_i` (`i ∈ ℕ+`) inside the explicit L-shaped container
`lShapedContainer (1 / n) L₁ L₂ ⊆ [0, 1 + 1 / n]^2`, with strip lengths
`0 ≤ L₁, L₂ < Real.log 2 + 1 / (2 * n)` (`≤ 1`) and Lebesgue measure strictly less than
`1 + 2 / n * (Real.log 2 + 1 / (2 * n))`. -/
theorem pack_all_of_pack_prefix_lShaped_ge_two {n : ℕ} (hn : 2 ≤ n)
    (hp : HasMeirMoserPrefixPacking (n - 1) 1 1) :
    ∃ (x y : ℕ+ → ℝ) (rot : ℕ+ → Bool) (L₁ L₂ : ℝ),
      0 ≤ L₁ ∧ L₁ < Real.log 2 + 1 / (2 * (n : ℝ)) ∧ L₁ ≤ 1 ∧
      0 ≤ L₂ ∧ L₂ < Real.log 2 + 1 / (2 * (n : ℝ)) ∧ L₂ ≤ 1 ∧
      let Ω := lShapedContainer (1 / (n : ℝ)) L₁ L₂
      IsAxisParallelRotatableRectPacking meirMoserWidth meirMoserHeight
        (1 + 1 / (n : ℝ)) (1 + 1 / (n : ℝ)) x y rot ∧
      MeasurableSet Ω ∧
      Ω ⊆ Set.Icc 0 (1 + 1 / (n : ℝ)) ×ˢ Set.Icc 0 (1 + 1 / (n : ℝ)) ∧
      (∀ i, rectClosedRegion (x i) (y i)
        (if rot i then meirMoserHeight i else meirMoserWidth i)
        (if rot i then meirMoserWidth i else meirMoserHeight i) ⊆ Ω) ∧
      MeasureTheory.volume Ω ≠ ⊤ ∧
      (MeasureTheory.volume Ω).toReal < 1 + 2 / (n : ℝ) * (Real.log 2 + 1 / (2 * (n : ℝ))) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let δ : ℝ := 1 / (n : ℝ)
  let L₁ : ℝ := rowOneLength n
  let L₂ : ℝ := Real.log 2 + 1 / (4 * (n : ℝ))
  have hδ : 0 ≤ δ := by positivity
  have hL₁₀ : 0 ≤ L₁ := (rowOneLength_pos hn1).le
  have hL₁_lt : L₁ < Real.log 2 + 1 / (2 * (n : ℝ)) := rowOneLength_lt hn1
  have hL₁ : L₁ ≤ 1 := (rowOneLength_lt_one hn).le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL₂₀ : 0 ≤ L₂ := by dsimp only [L₂]; positivity
  have hL₂_lt : L₂ < Real.log 2 + 1 / (2 * (n : ℝ)) := by
    dsimp only [L₂]
    have hinv : 1 / (4 * (n : ℝ)) < 1 / (2 * (n : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hL₂ : L₂ ≤ 1 := (hL₂_lt.trans (log_two_add_inv_lt_one hn)).le
  have hp₀ := hasMeirMoserPrefixPacking_iff.mp hp
  have hp₁ := hasMeirMoserRowOnePacking hn1
  have hp₂ := hasMeirMoserTailRowsPacking hn1
  obtain ⟨x', y', rot', hpack', hsub'⟩ :=
    exists_lShaped_rotatable_packing_of_three hL₁ hL₂ hp₀ hp₁ hp₂
  let e := meirMoserPartitionEquiv hn1
  have hw_eq :
      (Sum.elim (fun i : {i : ℕ+ // (i : ℕ) ≤ n - 1} ↦ meirMoserWidth i.1)
        (Sum.elim (fun r : Fin n ↦ meirMoserWidth ⟨n + r.1, by omega⟩)
          (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
            meirMoserWidth ⟨2 ^ (p.1 + 1) * n + p.2.1,
              by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩))) ∘ e =
        meirMoserWidth :=
    funext (sum_elim_meirMoserWidth_partitionEquiv hn1)
  have hh_eq :
      (Sum.elim (fun i : {i : ℕ+ // (i : ℕ) ≤ n - 1} ↦ meirMoserHeight i.1)
        (Sum.elim (fun r : Fin n ↦ meirMoserHeight ⟨n + r.1, by omega⟩)
          (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
            meirMoserHeight ⟨2 ^ (p.1 + 1) * n + p.2.1,
              by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩))) ∘ e =
        meirMoserHeight :=
    funext (sum_elim_meirMoserHeight_partitionEquiv hn1)
  have hpack := hpack'.comp_injective e.injective
  rw [hw_eq, hh_eq] at hpack
  refine ⟨x' ∘ e, y' ∘ e, rot' ∘ e, L₁, L₂, hL₁₀, hL₁_lt, hL₁, hL₂₀, hL₂_lt, hL₂, hpack,
    measurableSet_lShapedContainer δ L₁ L₂, lShapedContainer_subset_square hδ hL₁ hL₂,
    fun i ↦ ?_, (isCompact_lShapedContainer δ L₁ L₂).measure_lt_top.ne, ?_⟩
  · have hpos : 0 < (Sum.elim (fun i : {i : ℕ+ // (i : ℕ) ≤ n - 1} ↦ meirMoserWidth i.1)
        (Sum.elim (fun r : Fin n ↦ meirMoserWidth ⟨n + r.1, by omega⟩)
          (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
            meirMoserWidth ⟨2 ^ (p.1 + 1) * n + p.2.1,
              by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩))) (e i) ∧
        0 < (Sum.elim (fun i : {i : ℕ+ // (i : ℕ) ≤ n - 1} ↦ meirMoserHeight i.1)
          (Sum.elim (fun r : Fin n ↦ meirMoserHeight ⟨n + r.1, by omega⟩)
            (fun p : Σ j : ℕ, Fin (2 ^ (j + 1) * n) ↦
              meirMoserHeight ⟨2 ^ (p.1 + 1) * n + p.2.1,
                by have : 0 < 2 ^ (p.1 + 1) := pow_pos (by decide) _; omega⟩))) (e i) := by
      rw [sum_elim_meirMoserWidth_partitionEquiv, sum_elim_meirMoserHeight_partitionEquiv]
      exact ⟨meirMoserWidth_pos i, meirMoserHeight_pos i⟩
    have hsub_i := hsub' (e i) hpos
    dsimp only [e] at hsub_i
    rw [sum_elim_meirMoserWidth_partitionEquiv, sum_elim_meirMoserHeight_partitionEquiv] at hsub_i
    exact hsub_i
  · rw [volume_lShapedContainer hδ hL₁₀ hL₁ hL₂₀ hL₂,
      ENNReal.toReal_ofReal (add_nonneg zero_le_one (mul_nonneg hδ (add_nonneg hL₁₀ hL₂₀)))]
    have hsum_L : L₁ + L₂ < 2 * (Real.log 2 + 1 / (2 * (n : ℝ))) := by
      linarith [hL₁_lt, hL₂_lt]
    have hmul : δ * (L₁ + L₂) < δ * (2 * (Real.log 2 + 1 / (2 * (n : ℝ)))) :=
      mul_lt_mul_of_pos_left hsum_L (by dsimp only [δ]; positivity)
    have hmul_eq :
        δ * (2 * (Real.log 2 + 1 / (2 * (n : ℝ)))) =
          2 / (n : ℝ) * (Real.log 2 + 1 / (2 * (n : ℝ))) := by
      dsimp only [δ]
      ring
    linarith [hmul, hmul_eq]

/-- For `2 ≤ n`, any prefix packing of `P_1, ..., P_{n - 1}` in `[0, 1]^2` extends to a full
Meir–Moser packing in `[0, 1 + 1 / n]^2`. -/
theorem pack_all_of_pack_prefix_ge_two {n : ℕ} (hn : 2 ≤ n)
    (hp : HasMeirMoserPrefixPacking (n - 1) 1 1) :
    HasMeirMoserFullPacking (1 + 1 / (n : ℝ)) (1 + 1 / (n : ℝ)) := by
  obtain ⟨x, y, rot, _, _, _, _, _, _, _, _, hpack, _⟩ :=
    pack_all_of_pack_prefix_lShaped_ge_two hn hp
  exact hasMeirMoserFullPacking_iff.mpr ⟨x, y, rot, hpack⟩

/-- Theorem 2.1 (`packing_rectangles02.3.tex`, lines 182–185, L-shaped container bound): for
`1000 ≤ n`, any prefix packing of `P_1, ..., P_{n - 1}` in `[0, 1]^2` extends to a rotatable
packing of all `P_i` (`i ∈ ℕ+`) inside `lShapedContainer (1 / n) L₁ L₂ ⊆ [0, 1 + 1 / n]^2`,
with `0 ≤ L₁, L₂ < Real.log 2 + 1 / (2 * n)` (`≤ 1`) and Lebesgue measure strictly less than
`1 + 2 / n * (Real.log 2 + 1 / (2 * n))`. -/
theorem pack_all_of_pack_prefix_lShaped {n : ℕ} (hn : 1000 ≤ n)
    (hp : HasMeirMoserPrefixPacking (n - 1) 1 1) :
    ∃ (x y : ℕ+ → ℝ) (rot : ℕ+ → Bool) (L₁ L₂ : ℝ),
      0 ≤ L₁ ∧ L₁ < Real.log 2 + 1 / (2 * (n : ℝ)) ∧ L₁ ≤ 1 ∧
      0 ≤ L₂ ∧ L₂ < Real.log 2 + 1 / (2 * (n : ℝ)) ∧ L₂ ≤ 1 ∧
      let Ω := lShapedContainer (1 / (n : ℝ)) L₁ L₂
      IsAxisParallelRotatableRectPacking meirMoserWidth meirMoserHeight
        (1 + 1 / (n : ℝ)) (1 + 1 / (n : ℝ)) x y rot ∧
      MeasurableSet Ω ∧
      Ω ⊆ Set.Icc 0 (1 + 1 / (n : ℝ)) ×ˢ Set.Icc 0 (1 + 1 / (n : ℝ)) ∧
      (∀ i, rectClosedRegion (x i) (y i)
        (if rot i then meirMoserHeight i else meirMoserWidth i)
        (if rot i then meirMoserWidth i else meirMoserHeight i) ⊆ Ω) ∧
      MeasureTheory.volume Ω ≠ ⊤ ∧
      (MeasureTheory.volume Ω).toReal < 1 + 2 / (n : ℝ) * (Real.log 2 + 1 / (2 * (n : ℝ))) :=
  pack_all_of_pack_prefix_lShaped_ge_two (by omega : 2 ≤ n) hp

/-- Theorem 2.1 (`packing_rectangles02.3.tex`, lines 182–185, square container): for `1000 ≤ n`,
any prefix packing of `P_1, ..., P_{n - 1}` in `[0, 1]^2` extends to a full Meir–Moser packing in
`[0, 1 + 1 / n]^2`. -/
theorem pack_all_of_pack_prefix {n : ℕ} (hn : 1000 ≤ n)
    (hp : HasMeirMoserPrefixPacking (n - 1) 1 1) :
    HasMeirMoserFullPacking (1 + 1 / (n : ℝ)) (1 + 1 / (n : ℝ)) :=
  pack_all_of_pack_prefix_ge_two (by omega : 2 ≤ n) hp

/-- Concrete unconditional non-vacuity check: all Meir–Moser rectangles pack into
`[0, 1 + 1 / 2]^2` using the `[0, 1]^2` packing of `P_1`. -/
theorem pack_all_two_unconditional :
    HasMeirMoserFullPacking (1 + 1 / (2 : ℝ)) (1 + 1 / (2 : ℝ)) := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  exact pack_all_of_pack_prefix_ge_two le_rfl hasMeirMoserPrefixPacking_one

end AreaEstimation

/-! ### Figure 1 and Subsection 2.3 corollaries -/

section Corollaries

/-- Unconditional `[0, 1]^2` rotatable packing witness for the first `1000` Meir–Moser rectangles
`P_1, ..., P_1000`, obtained by placing `P_1000` (`1 / 1000 × 1 / 1001`) inside the
`(5 / 252) × (5 / 252)` empty box left by `hasMeirMoserPackingWithEmptyBox_999`. -/
theorem hasMeirMoserPrefixPacking_1000 : HasMeirMoserPrefixPacking 1000 1 1 := by
  obtain ⟨_, _, x₁, y₁, rot₁, xE, yE, hpack₁, hx0, hx1, hy0, hy1, hdisj⟩ :=
    hasMeirMoserPackingWithEmptyBox_iff.mp hasMeirMoserPackingWithEmptyBox_999
  have hE_sub :
      Set.Icc xE (xE + (5 / 252 : ℝ)) ×ˢ Set.Icc yE (yE + (5 / 252 : ℝ)) ⊆
        Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
    rintro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
    exact ⟨⟨hx0.trans hu0, hu1.trans hx1⟩, ⟨hy0.trans hv0, hv1.trans hy1⟩⟩
  let p1000 : ℕ+ := ⟨1000, by decide⟩
  have hp2 :
      IsAxisParallelRotatableRectPacking
        (fun _ : Unit ↦ meirMoserWidth p1000)
        (fun _ : Unit ↦ meirMoserHeight p1000)
        (5 / 252) (5 / 252) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ false) := by
    rw [isAxisParallelRotatableRectPacking_iff, isAxisParallelRectPacking_iff]
    refine ⟨by norm_num, by norm_num, fun _ _ ↦ ?_,
      fun a b hab _ _ ↦ (hab (Subsingleton.elim a b)).elim⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [meirMoserWidth_def, meirMoserHeight_def]
    simp only [p1000, PNat.mk_coe]
    norm_num
  have hrep := isAxisParallelRotatableRectPacking_emptyBox_replace hpack₁ hp2 hE_sub
    (fun i _ ↦ hdisj i)
  have hhas :
      HasAxisParallelRotatableRectPacking
        (Sum.elim (fun i : {k : ℕ+ // (k : ℕ) ≤ 999} ↦ meirMoserWidth i.1)
          (fun _ : Unit ↦ meirMoserWidth p1000))
        (Sum.elim (fun i : {k : ℕ+ // (k : ℕ) ≤ 999} ↦ meirMoserHeight i.1)
          (fun _ : Unit ↦ meirMoserHeight p1000))
        1 1 :=
    ⟨_, _, _, hrep⟩
  let f : {k : ℕ+ // (k : ℕ) ≤ 1000} → {k : ℕ+ // (k : ℕ) ≤ 999} ⊕ Unit := fun i ↦
    if h : (i.1 : ℕ) ≤ 999 then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
  have hf : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : (a.1 : ℕ) ≤ 999 <;> by_cases hb : (b.1 : ℕ) ≤ 999
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      exact Subtype.ext (Subtype.mk.inj (Sum.inl.inj hab))
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      exact absurd hab Sum.inl_ne_inr
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      exact absurd hab.symm Sum.inl_ne_inr
    · have ha1 : (a.1 : ℕ) = 1000 := by have := a.2; omega
      have hb1 : (b.1 : ℕ) = 1000 := by have := b.2; omega
      exact Subtype.ext (PNat.coe_injective (ha1.trans hb1.symm))
  have hcomp := hhas.comp_injective hf
  have hfw :
      (Sum.elim (fun i : {k : ℕ+ // (k : ℕ) ≤ 999} ↦ meirMoserWidth i.1)
          (fun _ : Unit ↦ meirMoserWidth p1000)) ∘ f =
        fun i : {k : ℕ+ // (k : ℕ) ≤ 1000} ↦ meirMoserWidth i.1 := by
    funext i
    dsimp only [Function.comp_apply, f]
    split_ifs with h
    · rfl
    · have hi : (i.1 : ℕ) = 1000 := by have := i.2; omega
      have : i.1 = p1000 := PNat.coe_injective hi
      rw [this]
      rfl
  have hfh :
      (Sum.elim (fun i : {k : ℕ+ // (k : ℕ) ≤ 999} ↦ meirMoserHeight i.1)
          (fun _ : Unit ↦ meirMoserHeight p1000)) ∘ f =
        fun i : {k : ℕ+ // (k : ℕ) ≤ 1000} ↦ meirMoserHeight i.1 := by
    funext i
    dsimp only [Function.comp_apply, f]
    split_ifs with h
    · rfl
    · have hi : (i.1 : ℕ) = 1000 := by have := i.2; omega
      have : i.1 = p1000 := PNat.coe_injective hi
      rw [this]
      rfl
  rw [hfw, hfh] at hcomp
  exact hasMeirMoserPrefixPacking_iff.mpr hcomp

/-- Unconditional `[0, 1]^2` rotatable packing witness for the first `1360` Meir–Moser rectangles
`P_1, ..., P_1360`, instantiating `hasMeirMoserPrefixPacking_add_grid` on
`hasMeirMoserPackingWithEmptyBox_999` with a `19 × 19` tail grid (`19 / 1000 ≤ 5 / 252`). -/
theorem hasMeirMoserPrefixPacking_1360 : HasMeirMoserPrefixPacking 1360 1 1 := by
  have hgrid := hasMeirMoserPrefixPacking_add_grid (N := 999) (M := 19) (K := 19)
    hasMeirMoserPackingWithEmptyBox_999 (by norm_num) (by norm_num)
  simpa only [Nat.reduceMul, Nat.reduceAdd] using hgrid

/-- Unconditional L-shaped area-estimate instantiation at `n = 1000`: all Meir–Moser rectangles
pack into the explicit L-shaped container `lShapedContainer (1 / 1000) L₁ L₂ ⊆ [0, 1 + 1 / 1000]^2`
with `0 ≤ L₁, L₂ < Real.log 2 + 1 / 2000` (`≤ 1`) and Lebesgue measure strictly less than
`1 + 2 / 1000 * (Real.log 2 + 1 / 2000)`. -/
theorem pack_all_1000_lShaped_unconditional :
    ∃ (x y : ℕ+ → ℝ) (rot : ℕ+ → Bool) (L₁ L₂ : ℝ),
      0 ≤ L₁ ∧ L₁ < Real.log 2 + 1 / (2 * ((1000 : ℕ) : ℝ)) ∧ L₁ ≤ 1 ∧
      0 ≤ L₂ ∧ L₂ < Real.log 2 + 1 / (2 * ((1000 : ℕ) : ℝ)) ∧ L₂ ≤ 1 ∧
      let Ω := lShapedContainer (1 / ((1000 : ℕ) : ℝ)) L₁ L₂
      IsAxisParallelRotatableRectPacking meirMoserWidth meirMoserHeight
        (1 + 1 / ((1000 : ℕ) : ℝ)) (1 + 1 / ((1000 : ℕ) : ℝ)) x y rot ∧
      MeasurableSet Ω ∧
      Ω ⊆ Set.Icc 0 (1 + 1 / ((1000 : ℕ) : ℝ)) ×ˢ Set.Icc 0 (1 + 1 / ((1000 : ℕ) : ℝ)) ∧
      (∀ i, rectClosedRegion (x i) (y i)
        (if rot i then meirMoserHeight i else meirMoserWidth i)
        (if rot i then meirMoserWidth i else meirMoserHeight i) ⊆ Ω) ∧
      MeasureTheory.volume Ω ≠ ⊤ ∧
      (MeasureTheory.volume Ω).toReal <
        1 + 2 / ((1000 : ℕ) : ℝ) * (Real.log 2 + 1 / (2 * ((1000 : ℕ) : ℝ))) :=
  pack_all_of_pack_prefix_lShaped (n := 1000) le_rfl hasMeirMoserPrefixPacking_999

/-- Unconditional full Meir–Moser packing instantiation at `n = 1000`: all rectangles `P_i`
(`i ∈ ℕ+`) pack inside `[0, 1 + 1 / 1000]^2`. -/
theorem pack_all_1000_unconditional :
    HasMeirMoserFullPacking (1 + 1 / (1000 : ℝ)) (1 + 1 / (1000 : ℝ)) := by
  have h1000 : (1000 : ℝ) = ((1000 : ℕ) : ℝ) := by norm_num
  rw [h1000]
  exact pack_all_of_pack_prefix (n := 1000) le_rfl hasMeirMoserPrefixPacking_999

/-- Corollary 2.2 (`packing_rectangles02.3.tex`, lines 227–229, square container): conditional on
the Subsection 2.1 computer packing of `10^11` rectangles leaving the empty box
`emptyBoxWidth × emptyBoxHeight`, all Meir–Moser rectangles pack into the square
`[0, corollarySide]^2` of side length `1 + 1 / (1.35 · 10^11 + 1)`. -/
theorem pack_all_from_emptyBox_corollary
    (hcomp : HasMeirMoserPackingWithEmptyBox juliaPackedCount emptyBoxWidth emptyBoxHeight) :
    HasMeirMoserFullPacking corollarySide corollarySide := by
  have hn : 1000 ≤ totalPackedTarget + 1 := by
    rw [totalPackedTarget_def]
    norm_num
  have hp := hasMeirMoserPrefixPacking_totalPackedTarget hcomp
  have hpack := pack_all_of_pack_prefix hn hp
  have hside : (1 : ℝ) + 1 / ((totalPackedTarget + 1 : ℕ) : ℝ) = corollarySide := by
    rw [corollarySide_def]
    push_cast
    rfl
  rwa [hside] at hpack

/-- Corollary 2.2 (`packing_rectangles02.3.tex`, lines 227–229, excess area `ϵ < 1.49 · 10^-11`):
conditional on the Subsection 2.1 empty-box packing, all Meir–Moser rectangles pack into a square
container `[0, corollarySide]^2` of area `1 + ε` with `0 < ε < corollaryEpsilonBound`. -/
theorem pack_all_from_emptyBox_epsilon_bound
    (hcomp : HasMeirMoserPackingWithEmptyBox juliaPackedCount emptyBoxWidth emptyBoxHeight) :
    ∃ ε : ℝ, 0 < ε ∧ ε < corollaryEpsilonBound ∧
      ∃ W H : ℝ, W * H = 1 + ε ∧ HasMeirMoserFullPacking W H :=
  ⟨corollarySide * corollarySide - 1, corollarySide_sq_sub_one_pos, corollarySide_sq_sub_one_lt,
    corollarySide, corollarySide, by ring, pack_all_from_emptyBox_corollary hcomp⟩

/-- Corollary 2.2 (`packing_rectangles02.3.tex`, lines 227–229, tighter L-shaped container area
bound): conditional on the Subsection 2.1 empty-box packing, all Meir–Moser rectangles pack inside
`lShapedContainer (1 / (totalPackedTarget + 1)) L₁ L₂ ⊆ [0, corollarySide]^2` with
`0 ≤ L₁, L₂ < Real.log 2 + 1 / (2 * (totalPackedTarget + 1))` (`≤ 1`) and Lebesgue measure
strictly less than the L-shaped bound and strictly less than `1 + corollaryEpsilonBound`. -/
theorem pack_all_from_emptyBox_lShaped_epsilon_bound
    (hcomp : HasMeirMoserPackingWithEmptyBox juliaPackedCount emptyBoxWidth emptyBoxHeight) :
    ∃ (x y : ℕ+ → ℝ) (rot : ℕ+ → Bool) (L₁ L₂ : ℝ),
      0 ≤ L₁ ∧ L₁ < Real.log 2 + 1 / (2 * ((totalPackedTarget : ℝ) + 1)) ∧ L₁ ≤ 1 ∧
      0 ≤ L₂ ∧ L₂ < Real.log 2 + 1 / (2 * ((totalPackedTarget : ℝ) + 1)) ∧ L₂ ≤ 1 ∧
      let Ω := lShapedContainer (1 / ((totalPackedTarget : ℝ) + 1)) L₁ L₂
      IsAxisParallelRotatableRectPacking meirMoserWidth meirMoserHeight
        corollarySide corollarySide x y rot ∧
      MeasurableSet Ω ∧
      Ω ⊆ Set.Icc 0 corollarySide ×ˢ Set.Icc 0 corollarySide ∧
      (∀ i, rectClosedRegion (x i) (y i)
        (if rot i then meirMoserHeight i else meirMoserWidth i)
        (if rot i then meirMoserWidth i else meirMoserHeight i) ⊆ Ω) ∧
      MeasureTheory.volume Ω ≠ ⊤ ∧
      (MeasureTheory.volume Ω).toReal <
        1 + 2 / ((totalPackedTarget : ℝ) + 1) *
          (Real.log 2 + 1 / (2 * ((totalPackedTarget : ℝ) + 1))) ∧
      1 + 2 / ((totalPackedTarget : ℝ) + 1) *
        (Real.log 2 + 1 / (2 * ((totalPackedTarget : ℝ) + 1))) <
        1 + corollaryEpsilonBound := by
  have hn : 1000 ≤ totalPackedTarget + 1 := by
    rw [totalPackedTarget_def]
    norm_num
  obtain ⟨x, y, rot, L₁, L₂, hL₁₀, hL₁_lt, hL₁, hL₂₀, hL₂_lt, hL₂,
      hpack, hmeas, hsub, hclosed, hfin, hvol⟩ :=
    pack_all_of_pack_prefix_lShaped hn (hasMeirMoserPrefixPacking_totalPackedTarget hcomp)
  have hside : (1 : ℝ) + 1 / ((totalPackedTarget + 1 : ℕ) : ℝ) = corollarySide := by
    rw [corollarySide_def]
    push_cast
    rfl
  have hcast : ((totalPackedTarget + 1 : ℕ) : ℝ) = (totalPackedTarget : ℝ) + 1 := by
    push_cast
    rfl
  rw [hside] at hpack hsub
  rw [hcast] at hL₁_lt hL₂_lt hmeas hsub hclosed hfin hvol
  have hbound :
      1 + 2 / ((totalPackedTarget : ℝ) + 1) *
          (Real.log 2 + 1 / (2 * ((totalPackedTarget : ℝ) + 1))) <
        1 + corollaryEpsilonBound := by
    have hlog : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hpos : (0 : ℝ) < 2 / ((totalPackedTarget : ℝ) + 1) := by positivity
    have h1 :
        1 + 2 / ((totalPackedTarget : ℝ) + 1) *
            (Real.log 2 + 1 / (2 * ((totalPackedTarget : ℝ) + 1))) <
          1 + 2 / ((totalPackedTarget : ℝ) + 1) *
            (1 + 1 / (2 * ((totalPackedTarget : ℝ) + 1))) := by
      gcongr
    have h2 :
        1 + 2 / ((totalPackedTarget : ℝ) + 1) *
            (1 + 1 / (2 * ((totalPackedTarget : ℝ) + 1))) <
          1 + corollaryEpsilonBound := by
      rw [totalPackedTarget_def, corollaryEpsilonBound_def]
      norm_num
    exact h1.trans h2
  exact ⟨x, y, rot, L₁, L₂, hL₁₀, hL₁_lt, hL₁, hL₂₀, hL₂_lt, hL₂,
    hpack, hmeas, hsub, hclosed, hfin, hvol, hbound⟩

end Corollaries

end Papers.arxiv_2211_10356
