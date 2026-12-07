module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Andres Rivero, Pierluigi Vellucci, "A
   Solution for the Greedy Approximation of a Step Function with a Waveform Dictionary",
   arXiv:2206.11158, https://arxiv.org/abs/2206.11158, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106890. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11158.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Piecewise Overlap Integrals and Nonzero Optimal Modulation for Alternating Sequences

This module formalizes the piecewise support-overlap simplifications of the cell-window integral
$\Phi(j, \gamma)$ and the alternating-sign counterexample demonstrating that, for step functions
whose coefficients change sign, the optimal modulation parameter in a rectangular waveform
dictionary need not vanish ($\xi^* \neq 0$), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11158.cellAtomIntegral_case_cell_subset`,
  `Papers.arxiv_2206_11158.cellAtomIntegral_case_window_subset`,
  `Papers.arxiv_2206_11158.cellAtomIntegral_case_left_overlap`,
  `Papers.arxiv_2206_11158.cellAtomIntegral_case_right_overlap`,
  `Papers.arxiv_2206_11158.cellAtomIntegral_eq_zero_of_outside`: piecewise support-overlap
  simplifications of `cellAtomIntegral j t ξ u` and their regime specializations for $0 < t \le 1$
  and $t \ge 1$.
* `Papers.arxiv_2206_11158.alternatingSeq`,
  `Papers.arxiv_2206_11158.norm_inner_alternatingSeq_eq`: alternating-sign scalar sequences
  $a_j = (-1)^j c$ and exact inner-product modulus reduction against rectangular waveform atoms.
* `Papers.arxiv_2206_11158.norm_inner_alternating_two_full_cover`,
  `Papers.arxiv_2206_11158.norm_inner_alternating_two_zero_freq_midpoint`,
  `Papers.arxiv_2206_11158.norm_inner_alternating_two_midpoint_le_two`: closed-form
  trigonometric evaluations for two-step alternating sequences.
* `Papers.arxiv_2206_11158.tendsto_norm_inner_waveformAtomLp_zero_scale`: small-scale vanishing
  $\lim_{t \to 0^+} \lvert\langle f, G_{(t,\xi,u)}\rangle\rvert = 0$ for arbitrary step functions.
* `Papers.arxiv_2206_11158.countable_zeroFreqSet_alternating_two_midpoint`,
  `Papers.arxiv_2206_11158.countable_zeroFreqSet_alternating_two_int_two`: countability of the
  zero-frequency locus in $\xi$ at scale $t = 2$ for $u = 3/2$ and $u = 2$.
* `Papers.arxiv_2206_11158.norm_inner_alternating_two_zero_freq_le`,
  `Papers.arxiv_2206_11158.alternating_two_wavelet_sup_lt_waveform_sup`,
  `Papers.arxiv_2206_11158.dictSupInner_waveletDictLpℂ_lt_waveformDictLp_alternating_two`:
  proof that $\xi = 0$ is strictly suboptimal for nonzero two-step alternating sequences.

## Source correspondence

* Formalized version: `arXiv:2206.11158v2` (`0templateArxiv.tex`).
* Alternating-sequence inner-product evaluation (Remark 3.1, lines 663–667):
  `alternatingSeq`, `norm_inner_alternatingSeq_eq`.
* Piecewise support-overlap simplifications of $\Phi(j, \gamma)$ (lines 670–714):
  `cellAtomIntegral_case_cell_subset`, `cellAtomIntegral_case_window_subset`,
  `cellAtomIntegral_case_left_overlap`, `cellAtomIntegral_case_left_overlap_le_one`,
  `cellAtomIntegral_case_left_overlap_one_le`, `cellAtomIntegral_case_right_overlap`,
  `cellAtomIntegral_case_right_overlap_le_one`, `cellAtomIntegral_case_right_overlap_one_le`,
  `cellAtomIntegral_eq_zero_of_outside`.
* Two-step alternating closed forms, vanishing as $t \to 0^+$, countable zero locus at $t = 2$,
  and strict suboptimality of $\xi = 0$ (lines 716–742): `norm_inner_alternating_two_full_cover`,
  `norm_inner_alternating_two_zero_freq_midpoint`, `norm_inner_alternating_two_midpoint_le_two`,
  `tendsto_norm_inner_waveformAtomLp_zero_scale`,
  `countable_zeroFreqSet_alternating_two_midpoint`,
  `countable_zeroFreqSet_alternating_two_int_two`, `norm_inner_alternating_two_zero_freq_le`,
  `alternating_two_wavelet_sup_lt_waveform_sup`.
-/

public section

namespace Papers.arxiv_2206_11158

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

/-! ### 1. Piecewise Support-Overlap Simplifications of $\Phi(j, \gamma)$ -/

/-- Case (i): when `1 ≤ t` and `[j - 1/2, j + 1/2] ⊆ [u - t/2, u + t/2]`, `cellAtomIntegral`
integrates `exp(2π i ξ x)` over the full unit cell `[j - 1/2, j + 1/2]`. -/
theorem cellAtomIntegral_case_cell_subset {j : ℤ} {t u : ℝ} (ht : 1 ≤ t)
    (hu₁ : (j : ℝ) + (1 - t) / 2 ≤ u) (hu₂ : u ≤ (j : ℝ) + (t - 1) / 2) (ξ : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x in Set.Icc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [cellAtomIntegral_eq_setIntegral_Icc ht0,
    max_eq_left (by linarith), min_eq_left (by linarith)]

/-- Case (ii): when `0 < t ≤ 1` and `[u - t/2, u + t/2] ⊆ [j - 1/2, j + 1/2]`, `cellAtomIntegral`
integrates `exp(2π i ξ x)` over the atom support `[u - t/2, u + t/2]`. -/
theorem cellAtomIntegral_case_window_subset {j : ℤ} {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hu₁ : (j : ℝ) + (t - 1) / 2 ≤ u) (hu₂ : u ≤ (j : ℝ) + (1 - t) / 2) (ξ : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x in Set.Icc (u - t / 2) (u + t / 2),
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  have hmid : (j : ℝ) + (t - 1) / 2 ≤ (j : ℝ) + (1 - t) / 2 := by linarith
  rw [cellAtomIntegral_eq_setIntegral_Icc ht0,
    max_eq_right (by linarith), min_eq_right (by linarith)]

/-- Case (iii): left-overlapping intersection `[j - 1/2, u + t/2]` when
`u - t/2 ≤ j - 1/2 ≤ u + t/2 ≤ j + 1/2`. -/
theorem cellAtomIntegral_case_left_overlap {j : ℤ} {t u : ℝ} (ht0 : 0 < t)
    (hu₁ : (j : ℝ) - (t + 1) / 2 ≤ u)
    (hu₂ : u ≤ (j : ℝ) + min ((1 - t) / 2) ((t - 1) / 2)) (ξ : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x in Set.Icc ((j : ℝ) - 1 / 2) (u + t / 2),
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  have hu_le1 : u ≤ (j : ℝ) + (1 - t) / 2 := by
    linarith [min_le_left ((1 - t) / 2) ((t - 1) / 2)]
  have hu_le2 : u ≤ (j : ℝ) + (t - 1) / 2 := by
    linarith [min_le_right ((1 - t) / 2) ((t - 1) / 2)]
  have hnonempty : (j : ℝ) - 1 / 2 ≤ u + t / 2 := by linarith
  rw [cellAtomIntegral_eq_setIntegral_Icc ht0,
    max_eq_left (by linarith), min_eq_right (by linarith)]

/-- Left-overlap specialization for `0 < t ≤ 1`, where `j - (t + 1)/2 ≤ u ≤ j + (t - 1)/2`. -/
theorem cellAtomIntegral_case_left_overlap_le_one {j : ℤ} {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hu₁ : (j : ℝ) - (t + 1) / 2 ≤ u) (hu₂ : u ≤ (j : ℝ) + (t - 1) / 2) (ξ : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x in Set.Icc ((j : ℝ) - 1 / 2) (u + t / 2),
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  refine cellAtomIntegral_case_left_overlap ht0 hu₁ ?_ ξ
  rw [min_eq_right (by linarith)]
  exact hu₂

/-- Left-overlap specialization for `1 ≤ t`, where `j - (t + 1)/2 ≤ u ≤ j + (1 - t)/2`. -/
theorem cellAtomIntegral_case_left_overlap_one_le {j : ℤ} {t u : ℝ} (ht : 1 ≤ t)
    (hu₁ : (j : ℝ) - (t + 1) / 2 ≤ u) (hu₂ : u ≤ (j : ℝ) + (1 - t) / 2) (ξ : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x in Set.Icc ((j : ℝ) - 1 / 2) (u + t / 2),
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  refine cellAtomIntegral_case_left_overlap (zero_lt_one.trans_le ht) hu₁ ?_ ξ
  rw [min_eq_left (by linarith)]
  exact hu₂

/-- Case (iv): right-overlapping intersection `[u - t/2, j + 1/2]` when
`j - 1/2 ≤ u - t/2 ≤ j + 1/2 ≤ u + t/2`. -/
theorem cellAtomIntegral_case_right_overlap {j : ℤ} {t u : ℝ} (ht0 : 0 < t)
    (hu₁ : (j : ℝ) + max ((1 - t) / 2) ((t - 1) / 2) ≤ u)
    (hu₂ : u ≤ (j : ℝ) + (t + 1) / 2) (ξ : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x in Set.Icc (u - t / 2) ((j : ℝ) + 1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  have hu_ge1 : (j : ℝ) + (1 - t) / 2 ≤ u := by
    linarith [le_max_left ((1 - t) / 2) ((t - 1) / 2)]
  have hu_ge2 : (j : ℝ) + (t - 1) / 2 ≤ u := by
    linarith [le_max_right ((1 - t) / 2) ((t - 1) / 2)]
  have hnonempty : u - t / 2 ≤ (j : ℝ) + 1 / 2 := by linarith
  rw [cellAtomIntegral_eq_setIntegral_Icc ht0,
    max_eq_right (by linarith), min_eq_left (by linarith)]

/-- Right-overlap specialization for `0 < t ≤ 1`, where `j + (1 - t)/2 ≤ u ≤ j + (t + 1)/2`. -/
theorem cellAtomIntegral_case_right_overlap_le_one {j : ℤ} {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hu₁ : (j : ℝ) + (1 - t) / 2 ≤ u) (hu₂ : u ≤ (j : ℝ) + (t + 1) / 2) (ξ : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x in Set.Icc (u - t / 2) ((j : ℝ) + 1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  refine cellAtomIntegral_case_right_overlap ht0 ?_ hu₂ ξ
  rw [max_eq_left (by linarith)]
  exact hu₁

/-- Right-overlap specialization for `1 ≤ t`, where `j + (t - 1)/2 ≤ u ≤ j + (t + 1)/2`. -/
theorem cellAtomIntegral_case_right_overlap_one_le {j : ℤ} {t u : ℝ} (ht : 1 ≤ t)
    (hu₁ : (j : ℝ) + (t - 1) / 2 ≤ u) (hu₂ : u ≤ (j : ℝ) + (t + 1) / 2) (ξ : ℝ) :
    cellAtomIntegral j t ξ u =
      ∫ x in Set.Icc (u - t / 2) ((j : ℝ) + 1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  refine cellAtomIntegral_case_right_overlap (zero_lt_one.trans_le ht) ?_ hu₂ ξ
  rw [max_eq_right (by linarith)]
  exact hu₁

/-- When `u ≤ j - (t + 1)/2` or `j + (t + 1)/2 ≤ u`, the `j`-th cell and `[u - t/2, u + t/2]` have
disjoint interiors and `cellAtomIntegral j t ξ u = 0`. -/
theorem cellAtomIntegral_eq_zero_of_outside {j : ℤ} {t u : ℝ} (ht0 : 0 < t)
    (hout : u ≤ (j : ℝ) - (t + 1) / 2 ∨ (j : ℝ) + (t + 1) / 2 ≤ u) (ξ : ℝ) :
    cellAtomIntegral j t ξ u = 0 := by
  refine cellAtomIntegral_eq_zero_of_disjoint ht0 ξ u ?_
  rcases hout with hleft | hright
  · exact le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_left _ _))
  · exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _))

/-! ### 2. Alternating Scalar Sequences -/

/-- Alternating scalar sequence `a_j = (-1)^j * c` for `1`-based cell index `j = i + 1`. -/
def alternatingSeq (N : ℕ) (c : ℝ) (i : Fin N) : ℝ :=
  (-1 : ℝ) ^ ((i : ℕ) + 1) * c

theorem alternatingSeq_def (N : ℕ) (c : ℝ) :
    alternatingSeq N c = fun i : Fin N ↦ (-1 : ℝ) ^ ((i : ℕ) + 1) * c := by
  rfl

@[simp, grind =]
theorem alternatingSeq_apply (N : ℕ) (c : ℝ) (i : Fin N) :
    alternatingSeq N c i = (-1 : ℝ) ^ ((i : ℕ) + 1) * c := by
  rfl

/-- Successive entries of `alternatingSeq N c` negate one another. -/
theorem alternatingSeq_succ_neg {N : ℕ} (c : ℝ) (i : ℕ) (hi : i + 1 < N) :
    alternatingSeq N c ⟨i + 1, hi⟩ = -alternatingSeq N c ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  simp [alternatingSeq_apply, pow_succ]

/-- First entry of the two-term alternating sequence `alternatingSeq 2 c` is `-c`. -/
theorem alternatingSeq_two_zero (c : ℝ) : alternatingSeq 2 c 0 = -c := by
  simp [alternatingSeq_apply]

/-- Second entry of the two-term alternating sequence `alternatingSeq 2 c` is `c`. -/
theorem alternatingSeq_two_one (c : ℝ) : alternatingSeq 2 c 1 = c := by
  simp [alternatingSeq_apply]

/-- Zero-extended lookup of `alternatingSeq N c` on `j ∈ [1, N]` equals `(-1)^j * c`. -/
theorem extCoeff_alternatingSeq_of_mem_Icc {N : ℕ} (c : ℝ) {j : ℤ} (hj1 : 1 ≤ j)
    (hjN : j ≤ (N : ℤ)) :
    extCoeff (alternatingSeq N c) j = (-1 : ℝ) ^ j * c := by
  have hj_nn : 0 ≤ j := by omega
  have hcast : (((j - 1).toNat + 1 : ℕ) : ℤ) = j := by omega
  rw [congr_fun (extCoeff_def (alternatingSeq N c)) j]
  split_ifs with h
  · rw [alternatingSeq_apply, ← zpow_natCast (-1 : ℝ), hcast]
  · exfalso; exact h ⟨hj1, hjN⟩

/-- Exact modulus reduction for `⟪stepFunLpℂ (alternatingSeq N c), waveformAtomLp t ht ξ u⟫_ℂ`
in terms of the alternating sum of cell-window integrals. -/
theorem norm_inner_alternatingSeq_eq {N : ℕ} (c : ℝ) {t : ℝ} (ht : 0 < t) (ξ u : ℝ) :
    ‖⟪stepFunLpℂ (alternatingSeq N c), waveformAtomLp t ht ξ u⟫_ℂ‖ =
      (|c| / Real.sqrt t) *
        ‖∑ j ∈ Finset.Icc (1 : ℤ) N, ((-1 : ℂ) ^ j) * cellAtomIntegral j t ξ u‖ := by
  rw [inner_stepFunLpℂ_eq_sum_Icc_cellAtomIntegral (alternatingSeq N c) le_rfl le_rfl ht ξ u]
  have hsum : (∑ j ∈ Finset.Icc (1 : ℤ) N,
      (extCoeff (alternatingSeq N c) j : ℂ) * cellAtomIntegral j t ξ u) =
        (c : ℂ) * ∑ j ∈ Finset.Icc (1 : ℤ) N, ((-1 : ℂ) ^ j) * cellAtomIntegral j t ξ u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [extCoeff_alternatingSeq_of_mem_Icc c hj.1 hj.2]
    push_cast
    ring
  rw [hsum, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt t)]
  ring

/-! ### 3. Two-Step Alternating Analysis, Vanishing Scale Limit & Nonzero Optimal Modulation -/

/-- Exact modulus formula for `N = 2` in terms of the difference of the two cell integrals. -/
theorem norm_inner_alternating_two_eq (c : ℝ) {t : ℝ} (ht : 0 < t) (ξ u : ℝ) :
    ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht ξ u⟫_ℂ‖ =
      (|c| / Real.sqrt t) * ‖cellAtomIntegral 2 t ξ u - cellAtomIntegral 1 t ξ u‖ := by
  rw [norm_inner_alternatingSeq_eq c ht ξ u]
  have hIcc : Finset.Icc (1 : ℤ) (2 : ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by norm_num)]
  congr 2
  norm_num
  ring

/-- Closed-form inner-product modulus when `2 ≤ t` and `(5 - t)/2 ≤ u ≤ (1 + t)/2` (so both unit
cells `[1/2, 3/2]` and `[3/2, 5/2]` lie inside `[u - t/2, u + t/2]`), for `ξ ≠ 0`. -/
theorem norm_inner_alternating_two_full_cover {c t u ξ : ℝ} (ht : 2 ≤ t)
    (hu₁ : (5 - t) / 2 ≤ u) (hu₂ : u ≤ (1 + t) / 2) (hξ : ξ ≠ 0) :
    ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t (by linarith) ξ u⟫_ℂ‖ =
      2 * (|c| / Real.sqrt t) * ((Real.sin (Real.pi * ξ)) ^ 2 / |Real.pi * ξ|) := by
  have ht1 : 1 ≤ t := by linarith
  have hc1 : cellAtomIntegral 1 t ξ u =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (ξ : ℂ) * 2) *
        ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ) := by
    rw [cellAtomIntegral_case_cell_subset ht1 (by push_cast; linarith) (by push_cast; linarith) ξ,
      setIntegral_Icc_exp_ne_zero (by norm_num) hξ]
    have hsum1 : ((1 : ℤ) : ℝ) - 1 / 2 + (((1 : ℤ) : ℝ) + 1 / 2) = 2 := by push_cast; ring
    have hdiff1 : ((1 : ℤ) : ℝ) + 1 / 2 - (((1 : ℤ) : ℝ) - 1 / 2) = 1 := by push_cast; ring
    rw [hsum1, hdiff1, mul_one]
    push_cast
    rfl
  have hc2 : cellAtomIntegral 2 t ξ u =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (ξ : ℂ) * 4) *
        ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ) := by
    rw [cellAtomIntegral_case_cell_subset ht1 (by push_cast; linarith) (by push_cast; linarith) ξ,
      setIntegral_Icc_exp_ne_zero (by norm_num) hξ]
    have hsum2 : ((2 : ℤ) : ℝ) - 1 / 2 + (((2 : ℤ) : ℝ) + 1 / 2) = 4 := by push_cast; ring
    have hdiff2 : ((2 : ℤ) : ℝ) + 1 / 2 - (((2 : ℤ) : ℝ) - 1 / 2) = 1 := by push_cast; ring
    rw [hsum2, hdiff2, mul_one]
    push_cast
    rfl
  rw [norm_inner_alternating_two_eq c (by linarith) ξ u, hc1, hc2]
  have hdiff_exp : Complex.exp ((Real.pi : ℂ) * Complex.I * (ξ : ℂ) * 4) *
        ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ) -
      Complex.exp ((Real.pi : ℂ) * Complex.I * (ξ : ℂ) * 2) *
        ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ) =
      Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * ((Real.sin (Real.pi * ξ) : ℝ) : ℂ) *
          ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ)) := by
    have he4 : (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * 4 =
        ((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I + ((Real.pi * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have he2 : (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * 2 =
        ((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I + ((-(Real.pi * ξ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hsin_diff : Complex.exp (((Real.pi * ξ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(Real.pi * ξ) : ℝ) : ℂ) * Complex.I) =
          2 * Complex.I * (Real.sin (Real.pi * ξ) : ℂ) := by
      push_cast
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [he4, he2, Complex.exp_add, Complex.exp_add]
    calc Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ) -
          Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(Real.pi * ξ) : ℝ) : ℂ) * Complex.I) *
            ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ)
        = Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((Real.pi * ξ : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(Real.pi * ξ) : ℝ) : ℂ) * Complex.I)) *
            ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ) := by ring
      _ = Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            (2 * Complex.I * ((Real.sin (Real.pi * ξ) : ℝ) : ℂ) *
              ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ)) := by
          rw [hsin_diff]; ring
  rw [hdiff_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
  have hsq : |Real.sin (Real.pi * ξ)| * (|Real.sin (Real.pi * ξ)| / |Real.pi * ξ|) =
      (Real.sin (Real.pi * ξ)) ^ 2 / |Real.pi * ξ| := by
    rw [← mul_div_assoc, ← sq, sq_abs]
  calc |c| / Real.sqrt t * (2 * |Real.sin (Real.pi * ξ)| *
          (|Real.sin (Real.pi * ξ)| / |Real.pi * ξ|))
      = 2 * (|c| / Real.sqrt t) *
          (|Real.sin (Real.pi * ξ)| * (|Real.sin (Real.pi * ξ)| / |Real.pi * ξ|)) := by ring
    _ = 2 * (|c| / Real.sqrt t) * ((Real.sin (Real.pi * ξ)) ^ 2 / |Real.pi * ξ|) := by rw [hsq]

/-- At zero modulation frequency `ξ = 0` and midpoint `u = 3 / 2`, the inner product with
`alternatingSeq 2 c` vanishes for every scale `0 < t`. -/
theorem norm_inner_alternating_two_zero_freq_midpoint (c : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht 0 (3 / 2)⟫_ℂ‖ = 0 := by
  rw [norm_inner_alternating_two_eq c ht 0 (3 / 2), cellAtomIntegral_zero_freq ht,
    cellAtomIntegral_zero_freq ht]
  have h1 : min (((1 : ℤ) : ℝ) + 1 / 2) (3 / 2 + t / 2) -
      max (((1 : ℤ) : ℝ) - 1 / 2) (3 / 2 - t / 2) =
        min (((2 : ℤ) : ℝ) + 1 / 2) (3 / 2 + t / 2) -
          max (((2 : ℤ) : ℝ) - 1 / 2) (3 / 2 - t / 2) := by
    push_cast
    norm_num
    have hmin1 : min ((3 : ℝ) / 2) (3 / 2 + t / 2) = 3 / 2 := min_eq_left (by linarith)
    have hmax2 : max ((3 : ℝ) / 2) (3 / 2 - t / 2) = 3 / 2 := max_eq_left (by linarith)
    rw [hmin1, hmax2]
    rcases le_total t 2 with ht2 | ht2
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
  rw [h1, sub_self, norm_zero, mul_zero]

/-- Closed-form inner-product modulus at the midpoint `u = 3 / 2` for `0 < t ≤ 2` and `ξ ≠ 0`. -/
theorem norm_inner_alternating_two_midpoint_le_two {c t ξ : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2)
    (hξ : ξ ≠ 0) :
    ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht0 ξ (3 / 2)⟫_ℂ‖ =
      2 * (|c| / Real.sqrt t) * ((Real.sin (Real.pi * ξ * t / 2)) ^ 2 / |Real.pi * ξ|) := by
  have hc1 : cellAtomIntegral 1 t ξ (3 / 2) =
      Complex.exp (((3 * Real.pi * ξ - Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I) *
        ((Real.sin (Real.pi * ξ * t / 2) / (Real.pi * ξ) : ℝ) : ℂ) := by
    have hmax1 : ((1 : ℤ) : ℝ) + max ((1 - t) / 2) ((t - 1) / 2) ≤ 3 / 2 := by
      push_cast
      rcases le_total t 1 with ht1 | ht1
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
    rw [cellAtomIntegral_case_right_overlap ht0 hmax1 (by push_cast; linarith) ξ,
      setIntegral_Icc_exp_ne_zero (by push_cast; linarith) hξ]
    congr 1
    · congr 1; push_cast; ring
    · congr 2; push_cast; ring
  have hc2 : cellAtomIntegral 2 t ξ (3 / 2) =
      Complex.exp (((3 * Real.pi * ξ + Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I) *
        ((Real.sin (Real.pi * ξ * t / 2) / (Real.pi * ξ) : ℝ) : ℂ) := by
    have hmin2 : (3 / 2 : ℝ) ≤ ((2 : ℤ) : ℝ) + min ((1 - t) / 2) ((t - 1) / 2) := by
      push_cast
      rcases le_total t 1 with ht1 | ht1
      · rw [min_eq_right (by linarith)]; linarith
      · rw [min_eq_left (by linarith)]; linarith
    rw [cellAtomIntegral_case_left_overlap ht0 (by push_cast; linarith) hmin2 ξ,
      setIntegral_Icc_exp_ne_zero (by push_cast; linarith) hξ]
    congr 1
    · congr 1; push_cast; ring
    · congr 2; push_cast; ring
  rw [norm_inner_alternating_two_eq c ht0 ξ (3 / 2), hc1, hc2]
  have hdiff_exp :
      Complex.exp (((3 * Real.pi * ξ + Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I) *
        ((Real.sin (Real.pi * ξ * t / 2) / (Real.pi * ξ) : ℝ) : ℂ) -
      Complex.exp (((3 * Real.pi * ξ - Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I) *
        ((Real.sin (Real.pi * ξ * t / 2) / (Real.pi * ξ) : ℝ) : ℂ) =
      Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * ((Real.sin (Real.pi * ξ * t / 2) : ℝ) : ℂ) *
          ((Real.sin (Real.pi * ξ * t / 2) / (Real.pi * ξ) : ℝ) : ℂ)) := by
    have hep : ((3 * Real.pi * ξ + Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I =
        ((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I +
          ((Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hem : ((3 * Real.pi * ξ - Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I =
        ((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I +
          ((-(Real.pi * ξ * t / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hsin_diff : Complex.exp (((Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(Real.pi * ξ * t / 2) : ℝ) : ℂ) * Complex.I) =
          2 * Complex.I * (Real.sin (Real.pi * ξ * t / 2) : ℂ) := by
      push_cast
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hep, hem, Complex.exp_add, Complex.exp_add]
    calc Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I) *
            ((Real.sin (Real.pi * ξ * t / 2) / (Real.pi * ξ) : ℝ) : ℂ) -
          Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(Real.pi * ξ * t / 2) : ℝ) : ℂ) * Complex.I) *
            ((Real.sin (Real.pi * ξ * t / 2) / (Real.pi * ξ) : ℝ) : ℂ)
        = Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((Real.pi * ξ * t / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(Real.pi * ξ * t / 2) : ℝ) : ℂ) * Complex.I)) *
            ((Real.sin (Real.pi * ξ * t / 2) / (Real.pi * ξ) : ℝ) : ℂ) := by ring
      _ = Complex.exp (((3 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            (2 * Complex.I * ((Real.sin (Real.pi * ξ * t / 2) : ℝ) : ℂ) *
              ((Real.sin (Real.pi * ξ * t / 2) / (Real.pi * ξ) : ℝ) : ℂ)) := by
          rw [hsin_diff]; ring
  rw [hdiff_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div]
  have hsq : |Real.sin (Real.pi * ξ * t / 2)| *
      (|Real.sin (Real.pi * ξ * t / 2)| / |Real.pi * ξ|) =
        (Real.sin (Real.pi * ξ * t / 2)) ^ 2 / |Real.pi * ξ| := by
    rw [← mul_div_assoc, ← sq, sq_abs]
  calc |c| / Real.sqrt t * (2 * |Real.sin (Real.pi * ξ * t / 2)| *
          (|Real.sin (Real.pi * ξ * t / 2)| / |Real.pi * ξ|))
      = 2 * (|c| / Real.sqrt t) *
          (|Real.sin (Real.pi * ξ * t / 2)| *
            (|Real.sin (Real.pi * ξ * t / 2)| / |Real.pi * ξ|)) := by ring
    _ = 2 * (|c| / Real.sqrt t) *
          ((Real.sin (Real.pi * ξ * t / 2)) ^ 2 / |Real.pi * ξ|) := by rw [hsq]

/-- Every cell-window overlap integral has modulus at most the atom scale `t`. -/
theorem norm_cellAtomIntegral_le_scale {j : ℤ} {t : ℝ} (ht : 0 < t) (ξ u : ℝ) :
    ‖cellAtomIntegral j t ξ u‖ ≤ t := by
  refine le_trans (norm_cellAtomIntegral_le ht ξ u) ?_
  refine max_le ht.le ?_
  have h1 : min ((j : ℝ) + 1 / 2) (u + t / 2) ≤ u + t / 2 := min_le_right _ _
  have h2 : u - t / 2 ≤ max ((j : ℝ) - 1 / 2) (u - t / 2) := le_max_right _ _
  linarith

/-- Uniform scale-root bound
`‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖ ≤ (∑ i, |a i|) * √t`. -/
theorem norm_inner_stepFunLpℂ_waveformAtomLp_le_sum_mul_sqrt {N : ℕ} (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) (ξ u : ℝ) :
    ‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖ ≤ (∑ i : Fin N, |a i|) * Real.sqrt t := by
  have hcast (i : Fin N) : ((i : ℕ) + 1 : ℝ) = (((i : ℕ) + 1 : ℤ) : ℝ) := by push_cast; rfl
  rw [inner_stepFunLpℂ_waveformAtomLp a ht ξ u]
  simp_rw [hcast, ← cellAtomIntegral_def]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt t)]
  have hsum : ‖∑ i : Fin N, (a i : ℂ) * cellAtomIntegral (((i : ℕ) + 1 : ℤ)) t ξ u‖ ≤
      (∑ i : Fin N, |a i|) * t := by
    calc ‖∑ i : Fin N, (a i : ℂ) * cellAtomIntegral (((i : ℕ) + 1 : ℤ)) t ξ u‖
        ≤ ∑ i : Fin N, ‖(a i : ℂ) * cellAtomIntegral (((i : ℕ) + 1 : ℤ)) t ξ u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin N, |a i| * t := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_cellAtomIntegral_le_scale ht ξ u) (abs_nonneg _)
      _ = (∑ i : Fin N, |a i|) * t := (Finset.sum_mul _ _ _).symm
  calc (1 / Real.sqrt t) *
        ‖∑ i : Fin N, (a i : ℂ) * cellAtomIntegral (((i : ℕ) + 1 : ℤ)) t ξ u‖
      ≤ (1 / Real.sqrt t) * ((∑ i : Fin N, |a i|) * t) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (∑ i : Fin N, |a i|) * (t / Real.sqrt t) := by ring
    _ = (∑ i : Fin N, |a i|) * Real.sqrt t := by rw [Real.div_sqrt]

/-- Small-scale vanishing limit: for any step function `stepFunLpℂ a` and parameters `(ξ, u)`,
`‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖ → 0` as `t → 0⁺`. -/
theorem tendsto_norm_inner_waveformAtomLp_zero_scale {N : ℕ} (a : Fin N → ℝ) (ξ u : ℝ) :
    Filter.Tendsto
      (fun t : ℝ ↦ if ht : 0 < t then ‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖ else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hupper : Filter.Tendsto (fun t : ℝ ↦ (∑ i : Fin N, |a i|) * Real.sqrt t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    convert (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul
      (∑ i : Fin N, |a i|) using 2
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht
    split_ifs with h
    · exact norm_nonneg _
    · exact absurd ht h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht
    split_ifs with h
    · exact norm_inner_stepFunLpℂ_waveformAtomLp_le_sum_mul_sqrt a h ξ u
    · exact absurd ht h

/-- Exact characterization of the frequency zeros at `(t, u) = (2, 3 / 2)` for `c ≠ 0` as `ℤ`. -/
theorem zeroFreqSet_alternating_two_midpoint_eq {c : ℝ} (hc : c ≠ 0) :
    {ξ : ℝ | ⟪stepFunLpℂ (alternatingSeq 2 c),
      waveformAtomLp 2 (by norm_num) ξ (3 / 2)⟫_ℂ = 0} =
      Set.range (fun k : ℤ ↦ (k : ℝ)) := by
  ext ξ
  rw [Set.mem_ofPred_eq, ← norm_eq_zero, Set.mem_range]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [norm_inner_alternating_two_zero_freq_midpoint c (by norm_num)]
    exact ⟨fun _ ↦ ⟨0, Int.cast_zero⟩, fun _ ↦ rfl⟩
  · rw [norm_inner_alternating_two_full_cover (by norm_num) (by norm_num) (by norm_num) hξ]
    have hfac : 2 * (|c| / Real.sqrt 2) ≠ 0 := by
      have hc_pos : 0 < |c| := abs_pos.mpr hc
      positivity
    have hden : |Real.pi * ξ| ≠ 0 :=
      abs_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hξ)
    rw [mul_eq_zero, or_iff_right hfac, div_eq_zero_iff, or_iff_left hden,
      sq_eq_zero_iff, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, mul_left_cancel₀ Real.pi_ne_zero ((mul_comm Real.pi (k : ℝ)).trans hk)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, mul_comm _ _⟩

/-- At `(t, u) = (2, 3 / 2)` with `c ≠ 0`, the set of frequencies `ξ` where the inner product
vanishes is countable. -/
theorem countable_zeroFreqSet_alternating_two_midpoint {c : ℝ} (hc : c ≠ 0) :
    {ξ : ℝ | ⟪stepFunLpℂ (alternatingSeq 2 c),
      waveformAtomLp 2 (by norm_num) ξ (3 / 2)⟫_ℂ = 0}.Countable := by
  rw [zeroFreqSet_alternating_two_midpoint_eq hc]
  exact Set.countable_range _

/-- At `(t, u) = (2, 2)` with `c ≠ 0`, the set of frequencies `ξ` where the inner product
vanishes is countable. -/
theorem countable_zeroFreqSet_alternating_two_int_two {c : ℝ} (hc : c ≠ 0) :
    {ξ : ℝ | ⟪stepFunLpℂ (alternatingSeq 2 c),
      waveformAtomLp 2 (by norm_num) ξ 2⟫_ℂ = 0}.Countable := by
  let S₀ : Set ℝ := Set.range (fun k : ℤ ↦ 2 * (k : ℝ))
  let S₁ : Set ℝ := Set.range (fun k : ℤ ↦ 4 * (k : ℝ) - 2 / 3)
  let S₂ : Set ℝ := Set.range (fun k : ℤ ↦ 4 * (k : ℝ) + 2 / 3)
  let S₃ : Set ℝ := Set.range (fun k : ℤ ↦ 4 * (k : ℝ) - 4 / 3)
  let S₄ : Set ℝ := Set.range (fun k : ℤ ↦ 4 * (k : ℝ) + 4 / 3)
  have hsub : {ξ : ℝ | ⟪stepFunLpℂ (alternatingSeq 2 c),
      waveformAtomLp 2 (by norm_num) ξ 2⟫_ℂ = 0} ⊆ S₀ ∪ (S₁ ∪ S₂ ∪ (S₃ ∪ S₄)) := by
    intro ξ hξ0
    rw [Set.mem_ofPred_eq, ← norm_eq_zero] at hξ0
    rw [norm_inner_alternating_two_eq c (by norm_num) ξ 2] at hξ0
    have hfac : |c| / Real.sqrt 2 ≠ 0 := by
      have hc_pos : 0 < |c| := abs_pos.mpr hc
      positivity
    have hcell_eq : cellAtomIntegral 2 2 ξ 2 = cellAtomIntegral 1 2 ξ 2 :=
      sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hξ0).resolve_left hfac))
    by_cases hξ : ξ = 0
    · subst hξ
      rw [cellAtomIntegral_zero_freq (by norm_num), cellAtomIntegral_zero_freq (by norm_num)]
        at hcell_eq
      norm_num at hcell_eq
    · have hc1 : cellAtomIntegral 1 2 ξ 2 =
          Complex.exp (((5 / 2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            ((Real.sin (Real.pi * ξ / 2) / (Real.pi * ξ) : ℝ) : ℂ) := by
        rw [cellAtomIntegral_case_right_overlap_one_le (by norm_num)
            (by push_cast; norm_num) (by push_cast; norm_num) ξ,
          setIntegral_Icc_exp_ne_zero (by push_cast; norm_num) hξ]
        congr 1
        · congr 1; push_cast; ring
        · congr 2; push_cast; ring
      have hc2 : cellAtomIntegral 2 2 ξ 2 =
          Complex.exp (((4 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            ((Real.sin (Real.pi * ξ) / (Real.pi * ξ) : ℝ) : ℂ) := by
        rw [cellAtomIntegral_case_cell_subset (by norm_num)
            (by push_cast; norm_num) (by push_cast; norm_num) ξ,
          setIntegral_Icc_exp_ne_zero (by push_cast; norm_num) hξ]
        congr 1
        · congr 1; push_cast; ring
        · congr 2; push_cast; ring
      rw [hc1, hc2] at hcell_eq
      have hpiξ : (Real.pi : ℂ) * (ξ : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
      have hsin_dbl : Real.sin (Real.pi * ξ) =
          2 * Real.sin (Real.pi * ξ / 2) * Real.cos (Real.pi * ξ / 2) := by
        simpa [two_mul, add_halves] using Real.sin_two_mul (Real.pi * ξ / 2)
      rw [hsin_dbl] at hcell_eq
      have hscaled : (Real.sin (Real.pi * ξ / 2) : ℂ) *
          (Complex.exp (((4 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            (2 * (Real.cos (Real.pi * ξ / 2) : ℂ)) -
          Complex.exp (((5 / 2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) = 0 := by
        have hmul := congr_arg (fun z : ℂ ↦ z * ((Real.pi : ℂ) * (ξ : ℂ))) hcell_eq
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div] at hmul
        have h1 : Complex.exp (4 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) *
              (2 * (Real.sin (Real.pi * ξ / 2) : ℂ) * (Real.cos (Real.pi * ξ / 2) : ℂ) /
                ((Real.pi : ℂ) * (ξ : ℂ))) * ((Real.pi : ℂ) * (ξ : ℂ)) =
            Complex.exp (4 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) *
              (2 * (Real.sin (Real.pi * ξ / 2) : ℂ) * (Real.cos (Real.pi * ξ / 2) : ℂ)) := by
          rw [mul_assoc, div_mul_cancel₀ _ hpiξ]
        have h2 : Complex.exp (5 / 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) *
              ((Real.sin (Real.pi * ξ / 2) : ℂ) / ((Real.pi : ℂ) * (ξ : ℂ))) *
                ((Real.pi : ℂ) * (ξ : ℂ)) =
            Complex.exp (5 / 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) *
              (Real.sin (Real.pi * ξ / 2) : ℂ) := by
          rw [mul_assoc, div_mul_cancel₀ _ hpiξ]
        rw [h1, h2] at hmul
        calc (Real.sin (Real.pi * ξ / 2) : ℂ) *
              (Complex.exp (((4 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
                (2 * (Real.cos (Real.pi * ξ / 2) : ℂ)) -
              Complex.exp (((5 / 2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
            = Complex.exp (4 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) *
                (2 * (Real.sin (Real.pi * ξ / 2) : ℂ) * (Real.cos (Real.pi * ξ / 2) : ℂ)) -
              Complex.exp (5 / 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) *
                (Real.sin (Real.pi * ξ / 2) : ℂ) := by push_cast; ring
          _ = 0 := sub_eq_zero.mpr hmul
      rcases mul_eq_zero.mp hscaled with hsin0 | hexp_eq
      · left
        have hsin0' : Real.sin (Real.pi * ξ / 2) = 0 := Complex.ofReal_eq_zero.mp hsin0
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0'
        refine ⟨k, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
        linarith
      · right
        have hnorm := congr_arg norm (sub_eq_zero.mp hexp_eq)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I] at hnorm
        have habs : Real.cos (Real.pi * ξ / 2) = 1 / 2 ∨
            Real.cos (Real.pi * ξ / 2) = -(1 / 2) := by
          rcases abs_cases (Real.cos (Real.pi * ξ / 2)) with ⟨h1, _⟩ | ⟨h1, _⟩
          · left; linarith
          · right; linarith
        rcases habs with hhalf | hnhalf
        · left
          rw [← Real.cos_pi_div_three, Real.cos_eq_cos_iff] at hhalf
          obtain ⟨k, hk | hk⟩ := hhalf
          · right
            refine ⟨-k, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
            push_cast
            linear_combination 2 * hk
          · left
            refine ⟨k, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
            push_cast
            linear_combination -2 * hk
        · right
          have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
            have hsub23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
            rw [hsub23, Real.cos_pi_sub, Real.cos_pi_div_three]
          rw [← hcos23, Real.cos_eq_cos_iff] at hnhalf
          obtain ⟨k, hk | hk⟩ := hnhalf
          · right
            refine ⟨-k, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
            push_cast
            linear_combination 2 * hk
          · left
            refine ⟨k, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
            push_cast
            linear_combination -2 * hk
  exact ((Set.countable_range _).union
    (((Set.countable_range _).union (Set.countable_range _)).union
      ((Set.countable_range _).union (Set.countable_range _)))).mono hsub

private theorem abs_sum_Icc_extCoeff_alternating_two_le (c : ℝ) (p q : ℤ) :
    |∑ j ∈ Finset.Icc p q, extCoeff (alternatingSeq 2 c) j| ≤ |c| := by
  have houtside : ∀ j ∈ Finset.Icc p q, j ∉ ({1, 2} : Finset ℤ) →
      extCoeff (alternatingSeq 2 c) j = 0 := by
    intro j _ hjnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
    by_cases hj1 : j < 1
    · exact extCoeff_of_lt_one _ hj1
    · exact extCoeff_of_gt _ (by omega)
  rw [← Finset.sum_subset (Finset.inter_subset_left : Finset.Icc p q ∩ {1, 2} ⊆ Finset.Icc p q)
    (fun j hj hjnot ↦ houtside j hj (fun h12 ↦ hjnot (Finset.mem_inter.mpr ⟨hj, h12⟩)))]
  by_cases h1 : (1 : ℤ) ∈ Finset.Icc p q <;> by_cases h2 : (2 : ℤ) ∈ Finset.Icc p q
  · have hinter : Finset.Icc p q ∩ ({1, 2} : Finset ℤ) = {1, 2} := by
      ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl) <;> exact ⟨‹_›, by simp⟩
    rw [hinter, Finset.sum_pair (by norm_num),
      extCoeff_alternatingSeq_of_mem_Icc c (by norm_num) (by norm_num),
      extCoeff_alternatingSeq_of_mem_Icc c (by norm_num) (by norm_num)]
    norm_num
  · have hinter : Finset.Icc p q ∩ ({1, 2} : Finset ℤ) = {1} := by
      ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, rfl | rfl⟩
        · rfl
        · exact absurd hj h2
      · rintro rfl; exact ⟨h1, Or.inl rfl⟩
    rw [hinter, Finset.sum_singleton,
      extCoeff_alternatingSeq_of_mem_Icc c (by norm_num) (by norm_num)]
    norm_num
  · have hinter : Finset.Icc p q ∩ ({1, 2} : Finset ℤ) = {2} := by
      ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, rfl | rfl⟩
        · exact absurd hj h1
        · rfl
      · rintro rfl; exact ⟨h2, Or.inr rfl⟩
    rw [hinter, Finset.sum_singleton,
      extCoeff_alternatingSeq_of_mem_Icc c (by norm_num) (by norm_num)]
    norm_num
  · have hinter : Finset.Icc p q ∩ ({1, 2} : Finset ℤ) = ∅ := by
      ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hj (rfl | rfl) <;> contradiction
    rw [hinter, Finset.sum_empty, abs_zero]
    exact abs_nonneg c

private theorem psi_alternating_two_corner_le (c : ℝ) (n : ℤ) (k : ℕ) :
    psi (alternatingSeq 2 c) n k 0 (k : ℝ) ≤ |c| ∧
      psi (alternatingSeq 2 c) n k 0 ((k : ℝ) + 1) ≤ |c| ∧
      psi (alternatingSeq 2 c) n k 1 ((k : ℝ) + 1) ≤ |c| := by
  refine ⟨?_, ?_, ?_⟩
  · rw [psi_vertex_zero_natCast]
    cases k with
    | zero => simp [abs_nonneg c]
    | succ k' =>
      have hIco : Finset.Ico n (n + ((k' + 1 : ℕ) : ℤ)) =
          Finset.Icc n (n + ((k' + 1 : ℕ) : ℤ) - 1) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco]
      have hsq : 1 ≤ Real.sqrt ((k' + 1 : ℕ) : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos k')
      exact le_trans (div_le_self (abs_nonneg _) hsq)
        (abs_sum_Icc_extCoeff_alternating_two_le c _ _)
  · rw [psi_vertex_zero_succ]
    have hsq : 1 ≤ Real.sqrt ((k : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact le_trans (div_le_self (abs_nonneg _) hsq)
      (abs_sum_Icc_extCoeff_alternating_two_le c _ _)
  · rw [psi_vertex_one_succ]
    have hsq : 1 ≤ Real.sqrt ((k : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact le_trans (div_le_self (abs_nonneg _) hsq)
      (abs_sum_Icc_extCoeff_alternating_two_le c _ _)

/-- Across all scales `t > 0` and shifts `u ∈ ℝ`, the zero-frequency (wavelet) inner-product
modulus with `alternatingSeq 2 c` never exceeds `|c|`. -/
theorem norm_inner_alternating_two_zero_freq_le (c : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht 0 u⟫_ℂ‖ ≤ |c| := by
  rcases le_total t 1 with ht1 | ht1
  · have hdom : ∀ j ∈ Finset.Icc (0 : ℤ) 2,
        |extCoeff (alternatingSeq 2 c) j| ≤ |extCoeff (alternatingSeq 2 c) 2| := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj0, hj2⟩
      interval_cases j
      · simp
      · rw [extCoeff_alternatingSeq_of_mem_Icc c (by norm_num) (by norm_num),
          extCoeff_alternatingSeq_of_mem_Icc c (by norm_num) (by norm_num)]
        norm_num
      · rfl
    have hle := lemma_model_case_le (alternatingSeq 2 c) hdom ht ht1 0 u
    rw [extCoeff_alternatingSeq_of_mem_Icc c (by norm_num) (by norm_num)] at hle
    norm_num at hle
    exact hle
  · set n : ℤ := ⌈u - t / 2 + 1 / 2⌉
    set s : ℝ := ((n : ℝ) - 1 / 2) - (u - t / 2)
    set m : ℕ := ⌊t - s⌋₊
    have hn_ge : u - t / 2 + 1 / 2 ≤ (n : ℝ) := Int.le_ceil _
    have hn_lt : (n : ℝ) < u - t / 2 + 1 / 2 + 1 := Int.ceil_lt_add_one _
    have hs0 : 0 ≤ s := by simp only [s]; linarith
    have hs1 : s ≤ 1 := by simp only [s]; linarith
    have hts_nn : 0 ≤ t - s := by linarith
    have hr0 : 0 ≤ t - s - (m : ℝ) := sub_nonneg.mpr (Nat.floor_le hts_nn)
    have hr1 : t - s - (m : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (t - s)]
    have ht_decomp : t = (m : ℝ) + s + (t - s - (m : ℝ)) := by ring
    have hpsi := norm_inner_zero_freq_eq_psi_of_one_le (alternatingSeq 2 c) ht1 u
    dsimp only at hpsi
    rw [hpsi]
    change psi (alternatingSeq 2 c) n m s t ≤ |c|
    rw [ht_decomp]
    have hcorners := psi_le_four_corners (alternatingSeq 2 c) n m hs0 hs1 hr0 hr1 (by linarith)
    obtain ⟨hc1, hc2, hc3⟩ := psi_alternating_two_corner_le c n m
    obtain ⟨_, _, hc4⟩ := psi_alternating_two_corner_le c n (m + 1)
    have hc4' : psi (alternatingSeq 2 c) n (m + 1) 1 ((m : ℝ) + 2) ≤ |c| := by
      convert hc4 using 2
      push_cast
      ring
    exact le_trans hcorners (max_le (max_le hc1 hc2) (max_le hc3 hc4'))

/-- Exact supremum of the wavelet inner-product modulus for `alternatingSeq 2 c` is `|c|`. -/
theorem sSup_norm_inner_alternating_two_zero_freq (c : ℝ) :
    sSup {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (u : ℝ),
      v = ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht 0 u⟫_ℂ‖} = |c| := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨1, one_pos, 2, ?_⟩
    have h := norm_inner_waveformAtomLp_unit_at_int (alternatingSeq 2 c) 2
    rw [extCoeff_alternatingSeq_of_mem_Icc c (by norm_num) (by norm_num)] at h
    norm_num at h
    exact h.symm
  · rintro v ⟨t, ht, u, rfl⟩
    exact norm_inner_alternating_two_zero_freq_le c ht u

/-- Explicit nonzero-modulation evaluation at `(t, ξ, u) = (2, 3 / 8, 3 / 2)` exceeding `|c|`. -/
theorem norm_inner_alternating_two_at_witness (c : ℝ) :
    ‖⟪stepFunLpℂ (alternatingSeq 2 c),
      waveformAtomLp 2 (by norm_num) (3 / 8) (3 / 2)⟫_ℂ‖ =
        |c| * ((4 * Real.sqrt 2 + 4) / (3 * Real.pi)) := by
  rw [norm_inner_alternating_two_full_cover (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have hsub : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin_sq : (Real.sin (Real.pi * (3 / 8))) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have harg : Real.pi * (3 / 8) = 3 * Real.pi / 8 := by ring
    have hdbl : 2 * (3 * Real.pi / 8) = 3 * Real.pi / 4 := by ring
    have hcos2 := Real.cos_two_mul (3 * Real.pi / 8)
    have hsc := Real.sin_sq_add_cos_sq (3 * Real.pi / 8)
    rw [harg]
    rw [hdbl, hcos] at hcos2
    linarith
  have habs_pi : |Real.pi * (3 / 8)| = 3 * Real.pi / 8 := by
    rw [abs_of_pos (by positivity)]
    ring
  rw [hsin_sq, habs_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  calc 2 * |c| * (2 + Real.sqrt 2) * 8
      = 16 * |c| * Real.sqrt 2 + 16 * |c| * (Real.sqrt 2 ^ 2) := by rw [hsq2]; ring
    _ = |c| * Real.sqrt 2 * 4 ^ 2 * (Real.sqrt 2 + 1) := by ring

/-- For every nonzero scalar `c`, the supremum over the unmodulated wavelet dictionary is strictly
less than the supremum over the full modulated waveform dictionary for `alternatingSeq 2 c`. -/
theorem alternating_two_wavelet_sup_lt_waveform_sup {c : ℝ} (hc : c ≠ 0) :
    sSup {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (u : ℝ),
      v = ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht 0 u⟫_ℂ‖} <
    sSup {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
      v = ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht ξ u⟫_ℂ‖} := by
  rw [sSup_norm_inner_alternating_two_zero_freq c]
  have hbdd : BddAbove {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
      v = ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht ξ u⟫_ℂ‖} := by
    refine ⟨‖stepFunLpℂ (alternatingSeq 2 c)‖, ?_⟩
    rintro v ⟨t, ht, ξ, u, rfl⟩
    calc ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht ξ u⟫_ℂ‖
        ≤ ‖stepFunLpℂ (alternatingSeq 2 c)‖ * ‖waveformAtomLp t ht ξ u‖ :=
          norm_inner_le_norm _ _
      _ = ‖stepFunLpℂ (alternatingSeq 2 c)‖ := by rw [norm_waveformAtomLp, mul_one]
  have hmem : |c| * ((4 * Real.sqrt 2 + 4) / (3 * Real.pi)) ∈
      {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
        v = ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht ξ u⟫_ℂ‖} :=
    ⟨2, by norm_num, 3 / 8, 3 / 2, (norm_inner_alternating_two_at_witness c).symm⟩
  have hratio : 1 < (4 * Real.sqrt 2 + 4) / (3 * Real.pi) := by
    rw [one_lt_div (by positivity)]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right hc_pos hratio) (le_csSup hbdd hmem)

/-- Dictionary-supremum formulation of strict suboptimality of zero modulation for
`alternatingSeq 2 c` (`c ≠ 0`). -/
theorem dictSupInner_waveletDictLpℂ_lt_waveformDictLp_alternating_two {c : ℝ} (hc : c ≠ 0) :
    dictSupInner waveletDictLpℂ (stepFunLpℂ (alternatingSeq 2 c)) <
      dictSupInner waveformDictLp (stepFunLpℂ (alternatingSeq 2 c)) := by
  have h1 : ((fun g ↦ ‖⟪g, stepFunLpℂ (alternatingSeq 2 c)⟫_ℂ‖) '' waveletDictLpℂ) =
      {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (u : ℝ),
        v = ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht 0 u⟫_ℂ‖} := by
    ext v
    simp only [Set.mem_image, mem_waveletDictLpℂ_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, ⟨t, ht, u, rfl⟩, rfl⟩
      exact ⟨t, ht, u, norm_inner_comm_waveformAtomLp _ ht 0 u⟩
    · rintro ⟨t, ht, u, rfl⟩
      exact ⟨waveformAtomLp t ht 0 u, ⟨t, ht, u, rfl⟩,
        norm_inner_comm_waveformAtomLp _ ht 0 u⟩
  have h2 : ((fun g ↦ ‖⟪g, stepFunLpℂ (alternatingSeq 2 c)⟫_ℂ‖) '' waveformDictLp) =
      {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
        v = ‖⟪stepFunLpℂ (alternatingSeq 2 c), waveformAtomLp t ht ξ u⟫_ℂ‖} := by
    ext v
    simp only [Set.mem_image, mem_waveformDictLp_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, ⟨t, ht, ξ, u, rfl⟩, rfl⟩
      exact ⟨t, ht, ξ, u, norm_inner_comm_waveformAtomLp _ ht ξ u⟩
    · rintro ⟨t, ht, ξ, u, rfl⟩
      exact ⟨waveformAtomLp t ht ξ u, ⟨t, ht, ξ, u, rfl⟩,
        norm_inner_comm_waveformAtomLp _ ht ξ u⟩
  rw [dictSupInner_def, dictSupInner_def, h1, h2]
  exact alternating_two_wavelet_sup_lt_waveform_sup hc

end Papers.arxiv_2206_11158
