module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Floor.Ring
import Papers.arxiv_2207_14152.Basic

/-!
# Harmonic Starting Sequence `a(n)` (Definition 4.7)

This module formalizes Definition 4.7 of `arXiv:2207.14152v2`: the sequence
`aSeq n = ⌊⌊n / 2⌋ / ∑_{k=1}^{⌊n/2⌋} 1/k^2⌋` (with `aSeq 1 = 0`), its general admissibility
bounds `1 ≤ aSeq n < n / 2` for $n \ge 4$, the exact first 50 terms `a(1)` through `a(50)` listed
in the paper, and `aSeq 1001 = 304` verified via telescoping harmonic bounds.

## Main declarations

- `harmonicSqSum`, `harmonicSqSumQ`: partial sum $\sum_{k=1}^N 1/k^2$ in $\mathbb{R}$ and
  $\mathbb{Q}$.
- `aSeq`, `aSeq_def`, `aSeq_eq_real`: Definition 4.7 and real-floor equality.
- `aSeq_bounds`: admissibility bounds $1 \le a(n) < \lfloor n / 2 \rfloor$ for every $n \ge 4$.
- `aSeq_values_one_to_fifty`: exact verification of all 50 values $a(1), \dots, a(50)$.
- `aSeq_1001`: proof that `aSeq 1001 = 304`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (Definition 4.7, lines 874–889): `harmonicSqSum`, `aSeq`,
    `aSeq_values_one_to_fifty`, `aSeq_1001`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Definition 4.7: Harmonic Partial Sums and Sequence `a(n)` -/

/-- Exact rational partial sum $\sum_{k=1}^N \frac{1}{k^2}$. -/
@[expose] def harmonicSqSumQ (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / (k : ℚ) ^ 2

/-- Definitional equation for `harmonicSqSumQ`. -/
theorem harmonicSqSumQ_def (N : ℕ) :
    harmonicSqSumQ N = ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / (k : ℚ) ^ 2 :=
  rfl

/-- Real partial sum $\sum_{k=1}^N \frac{1}{k^2}$. -/
@[expose] noncomputable def harmonicSqSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2

/-- Definitional equation for `harmonicSqSum`. -/
theorem harmonicSqSum_def (N : ℕ) :
    harmonicSqSum N = ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2 :=
  rfl

/-- Coercion of `harmonicSqSumQ N` to `ℝ` equals `harmonicSqSum N`. -/
theorem harmonicSqSumQ_cast (N : ℕ) : (harmonicSqSumQ N : ℝ) = harmonicSqSum N := by
  rw [harmonicSqSumQ_def, harmonicSqSum_def]
  push_cast
  rfl

/-- Definition 4.7: `a(n) = 0` for $n \le 1$, and
`a(n) = ⌊⌊n / 2⌋ / ∑_{k=1}^{⌊n / 2⌋} 1/k^2⌋` for $n \ge 2$. -/
@[expose] def aSeq (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else Nat.floor (((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2))

/-- Definitional equation for `aSeq`. -/
theorem aSeq_def (n : ℕ) :
    aSeq n = if n ≤ 1 then 0 else Nat.floor (((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2)) :=
  rfl

/-- Equivalence of `aSeq n` with the real floor formula of Definition 4.7. -/
theorem aSeq_eq_real (n : ℕ) :
    aSeq n = if n ≤ 1 then 0 else Nat.floor (((n / 2 : ℕ) : ℝ) / harmonicSqSum (n / 2)) := by
  rw [aSeq_def]
  split_ifs with hn
  · rfl
  · rw [← harmonicSqSumQ_cast]
    have hq0 : 0 ≤ (((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2)) := by
      refine div_nonneg (Nat.cast_nonneg _) ?_
      rw [harmonicSqSumQ_def]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have heq : (((n / 2 : ℕ) : ℝ) / (harmonicSqSumQ (n / 2) : ℝ)) =
        ((((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2) : ℚ) : ℝ) := by push_cast; rfl
    rw [heq]
    refine le_antisymm ?_ ?_
    · rw [Nat.le_floor_iff (Rat.cast_nonneg.mpr hq0)]
      have h : (Nat.floor (((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2)) : ℚ) ≤
          ((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2) := Nat.floor_le hq0
      exact_mod_cast h
    · rw [Nat.le_floor_iff hq0]
      have h : (Nat.floor (((n / 2 : ℕ) : ℝ) / (harmonicSqSumQ (n / 2) : ℝ)) : ℝ) ≤
          ((((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2) : ℚ) : ℝ) := by
        rw [← heq]; exact Nat.floor_le (heq ▸ Rat.cast_nonneg.mpr hq0)
      exact_mod_cast h

/-! ### Telescoping Bounds and General Admissibility (`1 ≤ aSeq n < n / 2`) -/

private lemma harmonicSqSumQ_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicSqSumQ N := by
  rw [harmonicSqSumQ_def]
  refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, by norm_num⟩

private lemma harmonicSqSumQ_succ (N : ℕ) :
    harmonicSqSumQ (N + 1) = harmonicSqSumQ N + 1 / ((N + 1 : ℕ) : ℚ) ^ 2 := by
  rw [harmonicSqSumQ_def, harmonicSqSumQ_def, Finset.sum_Icc_succ_top (by omega)]

private lemma harmonicSqSumQ_split {M N : ℕ} (_hM : 1 ≤ M) (hMN : M ≤ N) :
    harmonicSqSumQ N = harmonicSqSumQ M + ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℚ) / (k : ℚ) ^ 2 := by
  rw [harmonicSqSumQ_def, harmonicSqSumQ_def]
  have hu : Finset.Icc 1 M ∪ Finset.Icc (M + 1) N = Finset.Icc 1 N := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hd : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega
  rw [← hu, Finset.sum_union hd]

private lemma sum_Icc_telescope (a b : ℕ) (f : ℕ → ℚ) (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (f k - f (k + 1)) = f a - f (b + 1) := by
  induction b with
  | zero =>
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl <;> simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]; ring

private lemma harmonicSqSumQ_telescoping {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    harmonicSqSumQ M + (1 / ((M + 1 : ℕ) : ℚ) - 1 / ((N + 1 : ℕ) : ℚ)) ≤ harmonicSqSumQ N ∧
      harmonicSqSumQ N ≤ harmonicSqSumQ M + (1 / (M : ℚ) - 1 / (N : ℚ)) := by
  rw [harmonicSqSumQ_split hM hMN]
  have hlo : 1 / ((M + 1 : ℕ) : ℚ) - 1 / ((N + 1 : ℕ) : ℚ) ≤
      ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℚ) / (k : ℚ) ^ 2 := by
    have htel := sum_Icc_telescope (M + 1) N (fun k : ℕ ↦ (1 : ℚ) / (k : ℚ)) (by omega)
    rw [← htel]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by simp only [Finset.mem_Icc] at hk; omega
    have hkp : (0 : ℚ) < k := Nat.cast_pos.mpr hk1
    have hkp1 : (0 : ℚ) < (k + 1 : ℕ) := by positivity
    rw [show ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 by push_cast; ring]
    have hdiff : 1 / (k : ℚ) - 1 / ((k : ℚ) + 1) = 1 / ((k : ℚ) * ((k : ℚ) + 1)) := by
      field_simp [hkp.ne', hkp1.ne']; ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [show (0 : ℚ) ≤ (k : ℚ) by positivity]
  have hhi : ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℚ) / (k : ℚ) ^ 2 ≤
      1 / (M : ℚ) - 1 / (N : ℚ) := by
    have htel := sum_Icc_telescope M (N - 1) (fun k : ℕ ↦ (1 : ℚ) / (k : ℚ)) (by omega)
    have hbij : ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℚ) / (k : ℚ) ^ 2 =
        ∑ k ∈ Finset.Icc M (N - 1), (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
        (fun b hb ↦ ⟨b + 1, by simp only [Finset.mem_Icc] at hb ⊢; omega, by omega⟩)
        (fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          rw [Nat.sub_add_cancel (by omega)])
    have hN1 : N - 1 + 1 = N := by omega
    rw [hN1] at htel
    rw [hbij, ← htel]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by simp only [Finset.mem_Icc] at hk; linarith [hM]
    have hkp : (0 : ℚ) < k := Nat.cast_pos.mpr hk1
    have hkp1 : (0 : ℚ) < (k + 1 : ℕ) := by positivity
    rw [show ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 by push_cast; ring]
    have hdiff : 1 / (k : ℚ) - 1 / ((k : ℚ) + 1) = 1 / ((k : ℚ) * ((k : ℚ) + 1)) := by
      field_simp [hkp.ne', hkp1.ne']; ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [show (0 : ℚ) ≤ (k : ℚ) by positivity]
  exact ⟨by linarith, by linarith⟩

private lemma aSeq_eq_of_bounds {n k : ℕ} (hn : 2 ≤ n)
    (hlo : (k : ℚ) * harmonicSqSumQ (n / 2) ≤ ((n / 2 : ℕ) : ℚ))
    (hhi : ((n / 2 : ℕ) : ℚ) < ((k + 1 : ℕ) : ℚ) * harmonicSqSumQ (n / 2)) :
    aSeq n = k := by
  have hn1 : ¬ n ≤ 1 := by omega
  have hH : 0 < harmonicSqSumQ (n / 2) := harmonicSqSumQ_pos (by omega)
  rw [aSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
  refine Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hH.le) |>.mpr ⟨?_, ?_⟩
  · exact (le_div_iff₀ hH).mpr hlo
  · exact (div_lt_iff₀ hH).mpr (by simpa using hhi)

/-- For every $n \ge 4$, `aSeq n` satisfies $1 \le a(n) < \lfloor n / 2 \rfloor$. -/
theorem aSeq_bounds {n : ℕ} (hn : 4 ≤ n) : 1 ≤ aSeq n ∧ aSeq n < n / 2 := by
  have hn1 : ¬ n ≤ 1 := by omega
  have hN : 2 ≤ n / 2 := by omega
  have hH_pos : 0 < harmonicSqSumQ (n / 2) := harmonicSqSumQ_pos (by omega)
  have hH_ge : (5 / 4 : ℚ) ≤ harmonicSqSumQ (n / 2) := by
    have hsub : Finset.Icc 1 2 ⊆ Finset.Icc 1 (n / 2) := Finset.Icc_subset_Icc_right hN
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (k : ℕ) _ _ ↦ show (0 : ℚ) ≤ (1 : ℚ) / (k : ℚ) ^ 2 by positivity)
    have h2 : ∑ k ∈ Finset.Icc (1 : ℕ) 2, (1 : ℚ) / (k : ℚ) ^ 2 = 5 / 4 := by
      norm_num [Finset.sum_Icc_succ_top]
    rw [harmonicSqSumQ_def]; linarith
  have hH_lt2 : harmonicSqSumQ (n / 2) < 2 := by
    have htel := (harmonicSqSumQ_telescoping le_rfl (by omega : 1 ≤ n / 2)).2
    have h1 : harmonicSqSumQ 1 = 1 := by rw [harmonicSqSumQ_def]; norm_num
    have hN_pos : (0 : ℚ) < ((n / 2 : ℕ) : ℚ) := by positivity
    have hinv : (0 : ℚ) < 1 / ((n / 2 : ℕ) : ℚ) := one_div_pos.mpr hN_pos
    rw [h1] at htel; linarith
  rw [aSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
  have hN_r : (2 : ℚ) ≤ ((n / 2 : ℕ) : ℚ) := by exact_mod_cast hN
  refine ⟨Nat.floor_pos.mpr ((one_le_div hH_pos).mpr (by linarith)),
    Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) hH_pos.le) |>.mpr ?_⟩
  rw [div_lt_iff₀ hH_pos]
  nlinarith

/-! ### Integer-Scaled Harmonic Sum Certificates for `a(1)..a(50)` and `a(1001)` -/

private def natHarmonicLo (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => natHarmonicLo D n + D / (n + 1) ^ 2

private def natHarmonicHi (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => natHarmonicHi D n + (D + (n + 1) ^ 2 - 1) / (n + 1) ^ 2

private lemma natHarmonic_bounds {D : ℕ} (hD : 0 < D) (N : ℕ) :
    (natHarmonicLo D N : ℚ) / (D : ℚ) ≤ harmonicSqSumQ N ∧
      harmonicSqSumQ N ≤ (natHarmonicHi D N : ℚ) / (D : ℚ) := by
  have hDr : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  induction N with
  | zero => simp [natHarmonicLo, natHarmonicHi, harmonicSqSumQ_def]
  | succ N ih =>
    rw [natHarmonicLo, natHarmonicHi, harmonicSqSumQ_succ]
    have hm_pos : 0 < (N + 1) ^ 2 := by positivity
    have hm_r : (0 : ℚ) < ((N + 1 : ℕ) : ℚ) ^ 2 := by positivity
    have hlo_nat : (D / (N + 1) ^ 2) * (N + 1) ^ 2 ≤ D := Nat.div_mul_le_self D _
    have hlo_q : ((D / (N + 1) ^ 2 : ℕ) : ℚ) / (D : ℚ) ≤
        1 / ((N + 1 : ℕ) : ℚ) ^ 2 := by
      rw [div_le_div_iff₀ hDr hm_r]
      have : ((D / (N + 1) ^ 2 : ℕ) : ℚ) * ((N + 1 : ℕ) : ℚ) ^ 2 ≤ (D : ℚ) := by
        exact_mod_cast hlo_nat
      linarith
    have hlt_nat : D + (N + 1) ^ 2 - 1 <
        ((D + (N + 1) ^ 2 - 1) / (N + 1) ^ 2) * (N + 1) ^ 2 + (N + 1) ^ 2 :=
      Nat.lt_div_mul_add hm_pos
    have hhi_nat : D ≤ ((D + (N + 1) ^ 2 - 1) / (N + 1) ^ 2) * (N + 1) ^ 2 := by
      omega
    have hhi_q : 1 / ((N + 1 : ℕ) : ℚ) ^ 2 ≤
        (((D + (N + 1) ^ 2 - 1) / (N + 1) ^ 2 : ℕ) : ℚ) / (D : ℚ) := by
      rw [div_le_div_iff₀ hm_r hDr]
      have : (D : ℚ) ≤ (((D + (N + 1) ^ 2 - 1) / (N + 1) ^ 2 : ℕ) : ℚ) *
          ((N + 1 : ℕ) : ℚ) ^ 2 := by
        exact_mod_cast hhi_nat
      linarith
    push_cast at hlo_q hhi_q ⊢
    rw [add_div, add_div]
    exact ⟨by linarith [ih.1, hlo_q], by linarith [ih.2, hhi_q]⟩

private lemma aSeq_even_odd_eq {N : ℕ} (hN : 1 ≤ N) :
    aSeq (2 * N + 1) = aSeq (2 * N) := by
  have h1 : ¬ (2 * N + 1 ≤ 1) := by omega
  have h2 : ¬ (2 * N ≤ 1) := by omega
  have hd1 : (2 * N + 1) / 2 = N := by omega
  have hd2 : (2 * N) / 2 = N := by omega
  rw [aSeq_def, aSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, hd1, hd2]

private def checkHarmonicNat (D N lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | expected :: rest =>
      let lo' := lo + D / N ^ 2
      let hi' := hi + (D + N ^ 2 - 1) / N ^ 2
      (expected * hi' ≤ N * D) && (N * D < (expected + 1) * lo') &&
        checkHarmonicNat D (N + 1) lo' hi' rest

private lemma checkHarmonicNat_sound (D : ℕ) (hD : 0 < D) (N lo hi : ℕ) (hN : 1 ≤ N)
    (hlo : lo = natHarmonicLo D (N - 1)) (hhi : hi = natHarmonicHi D (N - 1))
    (L : List ℕ) (hchk : checkHarmonicNat D N lo hi L = true) :
    ∀ i (hiL : i < L.length),
      aSeq (2 * (N + i)) = L[i]'hiL ∧ aSeq (2 * (N + i) + 1) = L[i]'hiL := by
  induction L generalizing N lo hi with
  | nil => intro i hiL; simp at hiL
  | cons x xs ih =>
    simp only [checkHarmonicNat, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hle, hlt⟩, hrest⟩
    have hN1 : N - 1 + 1 = N := by omega
    have hlo' : lo + D / N ^ 2 = natHarmonicLo D N := by
      conv_rhs => rw [← hN1, natHarmonicLo]
      rw [hlo, hN1]
    have hhi' : hi + (D + N ^ 2 - 1) / N ^ 2 = natHarmonicHi D N := by
      conv_rhs => rw [← hN1, natHarmonicHi]
      rw [hhi, hN1]
    intro i hiL
    rcases i with _ | i
    · simp only [Nat.add_zero, List.getElem_cons_zero]
      have hbd := natHarmonic_bounds hD N
      have hDr : (0 : ℚ) < D := Nat.cast_pos.mpr hD
      have hlo_q : (N : ℚ) < ((x + 1 : ℕ) : ℚ) * harmonicSqSumQ N := by
        have hlt_q : (N : ℚ) * (D : ℚ) < ((x + 1 : ℕ) : ℚ) * (natHarmonicLo D N : ℚ) := by
          exact_mod_cast (hlo' ▸ hlt)
        have h1 : (N : ℚ) < ((x + 1 : ℕ) : ℚ) * ((natHarmonicLo D N : ℚ) / (D : ℚ)) := by
          rw [← mul_div_assoc, lt_div_iff₀ hDr]; exact hlt_q
        nlinarith [hbd.1, show (0 : ℚ) ≤ ((x + 1 : ℕ) : ℚ) by positivity]
      have hhi_q : (x : ℚ) * harmonicSqSumQ N ≤ (N : ℚ) := by
        have hle_q : (x : ℚ) * (natHarmonicHi D N : ℚ) ≤ (N : ℚ) * (D : ℚ) := by
          exact_mod_cast (hhi' ▸ hle)
        have h1 : (x : ℚ) * ((natHarmonicHi D N : ℚ) / (D : ℚ)) ≤ (N : ℚ) := by
          rw [← mul_div_assoc, div_le_iff₀ hDr]; exact hle_q
        nlinarith [hbd.2, show (0 : ℚ) ≤ (x : ℚ) by positivity]
      have hd : (2 * N) / 2 = N := by omega
      have he : aSeq (2 * N) = x :=
        aSeq_eq_of_bounds (by omega) (by simpa [hd] using hhi_q) (by simpa [hd] using hlo_q)
      exact ⟨he, (aSeq_even_odd_eq hN).trans he⟩
    · have hi' : i < xs.length := by simpa using hiL
      have ih' := ih (N + 1) (lo + D / N ^ 2) (hi + (D + N ^ 2 - 1) / N ^ 2) (by omega)
        (by simpa [Nat.add_sub_cancel] using hlo')
        (by simpa [Nat.add_sub_cancel] using hhi') hrest i hi'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih'

private lemma checkHarmonicNat_25 :
    checkHarmonicNat 100000000 1 0 0
      [1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15] =
      true := by
  decide

private lemma list_25_to_50_check :
    ∀ i : Fin 49,
      ([1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15] :
          List ℕ)[i.1 / 2]'(by simp; omega) =
        ([1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9,
          9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15] :
          List ℕ)[i.1] := by
  decide

/-- Verification of all 50 values $a(1), \dots, a(50)$ from Definition 4.7. -/
theorem aSeq_values_one_to_fifty :
    (List.range 50).map (fun i ↦ aSeq (i + 1)) =
      [0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7,
       8, 8, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13,
       14, 14, 14, 14, 15] := by
  have hp := checkHarmonicNat_sound 100000000 (by norm_num) 1 0 0 le_rfl rfl rfl
    [1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15]
    checkHarmonicNat_25
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rcases i with _ | j
  · rw [aSeq_def]; simp
  · have hj49 : j < 49 := by simp at hi; omega
    have hstep := hp (j / 2) (by simp; omega)
    have hm : aSeq (j + 2) =
        ([1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15] :
          List ℕ)[j / 2]'(by simp; omega) := by
      rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
      · have heq : j + 2 = 2 * (1 + (j / 2)) := by omega
        rw [heq]; exact hstep.1
      · have heq : j + 2 = 2 * (1 + (j / 2)) + 1 := by omega
        rw [heq]; exact hstep.2
    rw [show j + 1 + 1 = j + 2 by omega, hm]
    simpa using list_25_to_50_check ⟨j, hj49⟩

private lemma natHarmonic_40_lo : 161800000 ≤ natHarmonicLo 100000000 40 := by decide

private lemma natHarmonic_40_hi : natHarmonicHi 100000000 40 ≤ 162100000 := by decide

/-- Exact verification that `aSeq 1001 = 304` (Subsection 4.9 of `arXiv:2207.14152v2`). -/
theorem aSeq_1001 : aSeq 1001 = 304 := by
  have h40 := natHarmonic_bounds (D := 100000000) (by norm_num) 40
  have hlo40 : (16180 : ℚ) / 10000 ≤ harmonicSqSumQ 40 := by
    have : (161800000 : ℚ) ≤ (natHarmonicLo 100000000 40 : ℚ) := by
      exact_mod_cast natHarmonic_40_lo
    linarith [h40.1]
  have hhi40 : harmonicSqSumQ 40 ≤ 16210 / 10000 := by
    have : (natHarmonicHi 100000000 40 : ℚ) ≤ 162100000 := by
      exact_mod_cast natHarmonic_40_hi
    linarith [h40.2]
  have htel := harmonicSqSumQ_telescoping (M := 40) (N := 500) (by norm_num) (by norm_num)
  norm_num at htel
  have hlo : (304 : ℚ) * harmonicSqSumQ 500 ≤ 500 := by linarith
  have hhi : (500 : ℚ) < ((304 + 1 : ℕ) : ℚ) * harmonicSqSumQ 500 := by
    norm_num; linarith
  exact aSeq_eq_of_bounds (n := 1001) (k := 304) (by norm_num) (by simpa using hlo)
    (by simpa using hhi)

end Papers.arxiv_2207_14152
