module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Integrality and
   some evaluations of odd multiple harmonic sums", arXiv:2204.01347v1,
   https://arxiv.org/abs/2204.01347v1. Original paper copyright (c) 2022 Zhonghua Li, Zhenlu Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Interval.Finset.Nat
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Papers.arxiv_2204_01347.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Hypergeometric Evaluations for `arXiv:2204.01347v1`

Section 3 evaluations and binomial-inversion identities for odd multiple harmonic sums,
alternating odd multiple harmonic sums, the variant sum $G_{m,n}$, and depth-one harmonic sums,
following Zhonghua Li and Zhenlu Wang,
*Integrality and some evaluations of odd multiple harmonic sums* (`arXiv:2204.01347v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_01347.lemma_3_1`: Lemma 3.1 generating-function evaluation.
- `Papers.arxiv_2204_01347.cor_oddHarmonic_eval`: Corollary 3.2 evaluation of
  $\overline{H}_n(s)$.
- `Papers.arxiv_2204_01347.oddHarmonic_one_eval`: Chu–Vandermonde evaluation of
  $\overline{H}_n(1)$.
- `Papers.arxiv_2204_01347.lemma_3_2`: Lemma 3.3 alternating generating-function evaluation.
- `Papers.arxiv_2204_01347.cor_oddAltHarmonic_eval`: Corollary 3.4 evaluation of
  $\overline{H}_n(\overline{s})$.
- `Papers.arxiv_2204_01347.prop_oddRisingSum_eval`: Proposition 3.5 evaluation of $G_{m,n}$.
- `Papers.arxiv_2204_01347.binomial_inversion`,
  `Papers.arxiv_2204_01347.binomial_inversion_signed`: binomial inversion formulas.
- `Papers.arxiv_2204_01347.cor_hypergeom_one_eval`,
  `Papers.arxiv_2204_01347.cor_hypergeom_neg_one_eval`,
  `Papers.arxiv_2204_01347.cor_ordinaryHypergeom_neg_one_eval`: Corollary 3.6 summation
  formulas for generalized and ordinary hypergeometric functions.
- `Papers.arxiv_2204_01347.remark_harmonic_eval`,
  `Papers.arxiv_2204_01347.remark_altHarmonic_eval`,
  `Papers.arxiv_2204_01347.remark_hypergeom_harmonic_one`,
  `Papers.arxiv_2204_01347.remark_hypergeom_harmonic_neg_one`: Remark 3.7 depth-one
  harmonic and alternating harmonic identities.
-/

public section

namespace Papers.arxiv_2204_01347

open Finset BigOperators

/-! ### 1. Combinatorial, Pochhammer, and Polynomial-Beta Helpers -/

private lemma sum_Icc_choose_mul_choose_alternating (n l : ℕ) (hl : l ≤ n) :
    ∑ k ∈ Finset.Icc l n, (-1 : ℝ) ^ (k - l) * (n.choose k : ℝ) * (k.choose l : ℝ) =
      if l = n then 1 else 0 := by
  have hIcc : Finset.Icc l n = (Finset.range (n - l + 1)).image (fun j ↦ l + j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨k - l, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have hterm : ∀ j ∈ Finset.range (n - l + 1),
      (-1 : ℝ) ^ (l + j - l) * (n.choose (l + j) : ℝ) * ((l + j).choose l : ℝ) =
        (n.choose l : ℝ) * ((-1 : ℝ) ^ j * ((n - l).choose j : ℝ)) := by
    intro j _
    have hmul : n.choose (l + j) * (l + j).choose l = n.choose l * (n - l).choose j := by
      have h := Nat.choose_mul (n := n) (Nat.le_add_right l j)
      simpa [Nat.add_sub_cancel_left] using h
    have hmulR : (n.choose (l + j) : ℝ) * ((l + j).choose l : ℝ) =
        (n.choose l : ℝ) * ((n - l).choose j : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.add_sub_cancel_left, mul_assoc, hmulR]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin : ∑ j ∈ Finset.range (n - l + 1), (-1 : ℝ) ^ j * ((n - l).choose j : ℝ) =
      ((-1 : ℝ) + 1) ^ (n - l) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hbin, neg_add_cancel]
  by_cases hln : l = n
  · subst hln
    simp
  · have hpos : n - l ≠ 0 := by omega
    simp [hln, zero_pow hpos]

private lemma sum_Icc_choose_sum_range {n : ℕ} (hn : 1 ≤ n) (F : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        ∑ l ∈ Finset.range k, (-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * F l =
      ∑ l ∈ Finset.range n, F l := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ n _ ih =>
    have hsplit : ∀ k ∈ Finset.Icc 1 (n + 1),
        (-1 : ℝ) ^ (k - 1) * ((n + 1).choose k : ℝ) *
            ∑ l ∈ Finset.range k, (-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * F l =
          (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
              ∑ l ∈ Finset.range k, (-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * F l +
            (-1 : ℝ) ^ (k - 1) * (n.choose (k - 1) : ℝ) *
              ∑ l ∈ Finset.range k, (-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * F l := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hch : (n + 1).choose k = n.choose k + n.choose (k - 1) := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.choose_succ_succ, add_comm]
      have hchR : ((n + 1).choose k : ℝ) = (n.choose k : ℝ) + (n.choose (k - 1) : ℝ) := by
        exact_mod_cast hch
      rw [hchR]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hfirst :
        ∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
            ∑ l ∈ Finset.range k, (-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * F l =
          ∑ l ∈ Finset.range n, F l := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ n))]
      · exact ih
      · intro k hk hkn
        rw [Finset.mem_Icc] at hk hkn
        have hkeq : k = n + 1 := by omega
        subst hkeq
        simp
    have hsecond :
        ∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (k - 1) * (n.choose (k - 1) : ℝ) *
            ∑ l ∈ Finset.range k, (-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * F l = F n := by
      have hIcc : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (fun j ↦ j + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩
          omega
      rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      have hpad : ∀ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (j + 1 - 1) * (n.choose (j + 1 - 1) : ℝ) *
              ∑ l ∈ Finset.range (j + 1), (-1 : ℝ) ^ l * ((j + 1 - 1).choose l : ℝ) * F l =
            ∑ l ∈ Finset.range (n + 1),
              if l ≤ j then (-1 : ℝ) ^ (j + l) * (n.choose j : ℝ) * (j.choose l : ℝ) * F l
              else 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        simp only [Nat.add_sub_cancel]
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hj))]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_range] at hl
          have hle : l ≤ j := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), pow_add]
          ring
        · intro l _ hlj
          rw [Finset.mem_range] at hlj
          split_ifs with h
          · omega
          · rfl
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      have hinner : ∀ l ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (n + 1),
              if l ≤ j then (-1 : ℝ) ^ (j + l) * (n.choose j : ℝ) * (j.choose l : ℝ) * F l
              else 0) = if l = n then F n else 0 := by
        intro l hl
        rw [Finset.mem_range] at hl
        have hsub : Finset.Icc l n ⊆ Finset.range (n + 1) := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range]
          omega
        rw [← Finset.sum_subset hsub]
        · have hcongr : ∀ j ∈ Finset.Icc l n,
              (if l ≤ j then (-1 : ℝ) ^ (j + l) * (n.choose j : ℝ) * (j.choose l : ℝ) * F l
                else 0) =
                ((-1 : ℝ) ^ (j - l) * (n.choose j : ℝ) * (j.choose l : ℝ)) * F l := by
            intro j hj
            rw [Finset.mem_Icc] at hj
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj.1 h)]
            have hpow : (-1 : ℝ) ^ (j + l) = (-1 : ℝ) ^ (j - l) := by
              have heq : j + l = (j - l) + 2 * l := by omega
              rw [heq, pow_add, pow_mul]
              norm_num
            rw [hpow]
          rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
            sum_Icc_choose_mul_choose_alternating n l (by omega)]
          split_ifs with hln
          · subst hln
            simp
          · simp
        · intro j hj hjl
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc] at hjl
          split_ifs with h
          · exact absurd ⟨h, by omega⟩ hjl
          · rfl
      rw [Finset.sum_congr rfl hinner]
      simp
    rw [hfirst, hsecond, Finset.sum_range_succ]

private lemma mul_ascPochhammer_eval_add_one (a : ℝ) (l : ℕ) :
    a * (ascPochhammer ℝ l).eval (a + 1) = (ascPochhammer ℝ l).eval a * (a + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    calc
      a * ((ascPochhammer ℝ l).eval (a + 1) * (a + 1 + l))
          = (a * (ascPochhammer ℝ l).eval (a + 1)) * (a + 1 + l) := by ring
      _ = ((ascPochhammer ℝ l).eval a * (a + l)) * (a + 1 + l) := by rw [ih]
      _ = (ascPochhammer ℝ l).eval a * (a + l) * (a + (l + 1)) := by ring

private lemma ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (l : ℕ) :
    0 < (ascPochhammer ℝ l).eval a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private lemma ascPochhammer_eval_succ_ratio {a : ℝ} (ha : 0 < a) (l : ℕ) :
    (ascPochhammer ℝ l).eval a / (ascPochhammer ℝ l).eval (a + 1) = a / (a + l) := by
  have h1 : (ascPochhammer ℝ l).eval (a + 1) ≠ 0 :=
    ne_of_gt (ascPochhammer_eval_pos (by positivity) l)
  have h2 : a + (l : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  linarith [mul_ascPochhammer_eval_add_one a l]

private lemma ascPochhammer_eval_neg_natCast (m l : ℕ) (hl : l ≤ m) :
    (ascPochhammer ℝ l).eval (-(m : ℝ)) =
      (-1 : ℝ) ^ l * (m.choose l : ℝ) * (l.factorial : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval, ih (Nat.le_of_succ_le hl)]
    have hch : m.choose (l + 1) * (l + 1) = m.choose l * (m - l) :=
      Nat.choose_succ_right_eq m l
    have hchR : (m.choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) =
        (m.choose l : ℝ) * ((m - l : ℕ) : ℝ) := by
      exact_mod_cast hch
    have hsub : ((m - l : ℕ) : ℝ) = (m : ℝ) - (l : ℝ) := Nat.cast_sub (Nat.le_of_succ_le hl)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc
      (-1 : ℝ) ^ l * (m.choose l : ℝ) * (l.factorial : ℝ) * (-(m : ℝ) + l)
          = -((-1 : ℝ) ^ l * ((m.choose l : ℝ) * ((m : ℝ) - (l : ℝ))) * (l.factorial : ℝ)) := by
              ring
      _ = -((-1 : ℝ) ^ l * ((m.choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ)) *
            (l.factorial : ℝ)) := by
              rw [← hsub, ← hchR]
      _ = (-1 : ℝ) ^ l * -1 * (m.choose (l + 1) : ℝ) *
            (((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ)) := by ring

private lemma ascPochhammer_eval_one (l : ℕ) :
    (ascPochhammer ℝ l).eval 1 = (l.factorial : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_three_halves (m : ℕ) :
    (ascPochhammer ℝ m).eval (3 / 2 : ℝ) =
      ((2 * m + 1).doubleFactorial : ℝ) / (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih]
    have hdf : (2 * (m + 1) + 1).doubleFactorial =
        (2 * (m + 1) + 1) * (2 * m + 1).doubleFactorial := by
      have h : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h, Nat.doubleFactorial_add_two]
    rw [hdf, Nat.cast_mul, pow_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_natCast_succ (a l : ℕ) :
    (a.factorial : ℝ) * (ascPochhammer ℝ l).eval ((a + 1 : ℕ) : ℝ) =
      ((a + l).factorial : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih]
    have hadd : a + (l + 1) = (a + l) + 1 := by omega
    rw [hadd, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_range_add_eq_factorial_div (a m : ℕ) :
    (a.factorial : ℝ) * ∏ j ∈ Finset.range m, ((a + j + 1 : ℕ) : ℝ) =
      ((a + m).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hadd : a + (m + 1) = (a + m) + 1 := by omega
    rw [hadd, Nat.factorial_succ]
    push_cast
    ring

/-- Unified terminating-hypergeometric binomial summation identity for harmonic sums. -/
private lemma sum_choose_terminating_hypergeom {n : ℕ} (hn : 1 ≤ n) (s : ℕ)
    {a : ℝ} (ha : 0 < a) (z : ℝ) :
    ∑ k ∈ Finset.range n, (a / (a + (k : ℝ))) ^ s * z ^ k =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        Hypergeometric.generalized
          (Fin.snoc (fun _ : Fin s ↦ a) (1 - (k : ℝ)))
          (fun _ : Fin s ↦ a + 1) z := by
  symm
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      Hypergeometric.generalized
          (Fin.snoc (fun _ : Fin s ↦ a) (1 - (k : ℝ)))
          (fun _ : Fin s ↦ a + 1) z =
        ∑ l ∈ Finset.range k,
          (-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * ((a / (a + (l : ℝ))) ^ s * z ^ l) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_eq : (1 : ℝ) - (k : ℝ) = -((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk.1]
      ring
    have hlast :
        (Fin.snoc (fun _ : Fin s ↦ a) (1 - (k : ℝ)) : Fin (s + 1) → ℝ) (Fin.last s) =
          -((k - 1 : ℕ) : ℝ) := by
      rw [Fin.snoc_last, hk_eq]
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := k - 1)
      (b := fun _ : Fin s ↦ a + 1) (z := z) (i₀ := Fin.last s) hlast]
    rw [Hypergeometric.terminatingGeneralized_def]
    have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
    rw [hsucc]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    rw [Hypergeometric.generalizedCoeff_def]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hk_eq]
    rw [ascPochhammer_eval_neg_natCast (k - 1) l (by omega)]
    have hfac : (l.factorial : ℝ) ≠ 0 := by positivity
    have hpoch : (ascPochhammer ℝ l).eval (a + 1) ≠ 0 :=
      ne_of_gt (ascPochhammer_eval_pos (by positivity) l)
    have hrat :
        ((ascPochhammer ℝ l).eval a) ^ s / ((ascPochhammer ℝ l).eval (a + 1)) ^ s =
          (a / (a + (l : ℝ))) ^ s := by
      rw [← div_pow, ascPochhammer_eval_succ_ratio ha l]
    rw [← hrat]
    field_simp [hfac, hpoch]
  calc
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        Hypergeometric.generalized
          (Fin.snoc (fun _ : Fin s ↦ a) (1 - (k : ℝ)))
          (fun _ : Fin s ↦ a + 1) z
      = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
          ∑ l ∈ Finset.range k,
            (-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * ((a / (a + (l : ℝ))) ^ s * z ^ l) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [hterm k hk]
    _ = ∑ l ∈ Finset.range n, (a / (a + (l : ℝ))) ^ s * z ^ l :=
          sum_Icc_choose_sum_range hn (fun l ↦ (a / (a + (l : ℝ))) ^ s * z ^ l)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hboth :
      Continuous (fun x ↦ ∑ i ∈ s, f i x) ∧
        ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨continuous_const, by simp⟩
    | insert j s hj ih =>
      have hcont_j : Continuous (f j) := hf j (Finset.mem_insert_self j s)
      have ⟨hcont_s, hint_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert hj]
        exact hcont_j.add hcont_s
      · simp_rw [Finset.sum_insert hj]
        rw [intervalIntegral.integral_add (hcont_j.intervalIntegrable a b)
          (hcont_s.intervalIntegrable a b), hint_s]
  exact hboth.2

private lemma hasDerivAt_neg_one_sub_pow_div (b : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) ((1 - x) ^ b) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    simpa using h
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (b + 1))
      (((b + 1 : ℕ) : ℝ) * (1 - x) ^ b * (-1)) x := by
    simpa using h1.fun_pow (b + 1)
  have h3 := h2.fun_neg.div_const ((b + 1 : ℕ) : ℝ)
  convert h3 using 1
  have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hb1]

/-- Elementary polynomial Beta integral on `[0, 1]`:
$\int_0^1 x^a (1 - x)^b \, dx = \frac{a! b!}{(a + b + 1)!}$. -/
private lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction a generalizing b with
  | zero =>
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) ((1 - x) ^ b) x :=
      fun x _ ↦ hasDerivAt_neg_one_sub_pow_div b x
    have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ b) MeasureTheory.volume 0 1 :=
      ((continuous_const.sub continuous_id).pow b).intervalIntegrable 0 1
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add] at hval ⊢
    rw [hval, Nat.factorial_succ]
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hbf : (b.factorial : ℝ) ≠ 0 := by positivity
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), neg_zero, zero_div, sub_zero, one_pow,
      zero_sub, neg_div, neg_neg, Nat.cast_mul]
    field_simp [hb1, hbf]
  | succ a ih =>
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * x ^ a) x := fun x _ ↦ by
      simpa using hasDerivAt_pow (a + 1) x
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) ((1 - x) ^ b) x :=
      fun x _ ↦ hasDerivAt_neg_one_sub_pow_div b x
    have hu' : IntervalIntegrable (fun x : ℝ ↦ ((a + 1 : ℕ) : ℝ) * x ^ a)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (continuous_id.pow a)).intervalIntegrable 0 1
    have hv' : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ b) MeasureTheory.volume 0 1 :=
      ((continuous_const.sub continuous_id).pow b).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    rw [hibp]
    have hbdry : (1 : ℝ) ^ (a + 1) * (-(1 - 1) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) -
        (0 : ℝ) ^ (a + 1) * (-(1 - 0) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero _)]
    rw [hbdry, zero_sub]
    have hfun : (fun x : ℝ ↦ ((a + 1 : ℕ) : ℝ) * x ^ a *
          (-(1 - x) ^ (b + 1) / ((b + 1 : ℕ) : ℝ))) =
        (fun x : ℝ ↦ -(((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) *
          (x ^ a * (1 - x) ^ (b + 1))) := by
      ext x
      ring
    rw [hfun, intervalIntegral.integral_const_mul, ih (b + 1)]
    have hadd : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
    rw [hadd, Nat.factorial_succ a, Nat.factorial_succ b]
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hb1]

/-! ### 2. Odd Harmonic and Alternating Odd Harmonic Evaluations -/

/-- Generating-function evaluation for odd harmonic sums:
$\sum_{k=0}^{n-1} \frac{x^{2k}}{(2k+1)^s} =
\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} \, {}_{s+1}F_s(\{1/2\}^s, 1-k; \{3/2\}^s; x^2)$. -/
theorem lemma_3_1 {n s : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ Finset.range n, x ^ (2 * k) / ((2 * (k : ℝ) + 1) ^ s) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        Hypergeometric.generalized
          (Fin.snoc (fun _ : Fin s ↦ (1 / 2 : ℝ)) (1 - (k : ℝ)))
          (fun _ : Fin s ↦ (3 / 2 : ℝ)) (x ^ 2) := by
  have h := sum_choose_terminating_hypergeom hn s (a := (1 / 2 : ℝ)) (by norm_num) (x ^ 2)
  have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h32] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hden : (1 / 2 : ℝ) / ((1 / 2 : ℝ) + (k : ℝ)) = 1 / (2 * (k : ℝ) + 1) := by
    have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]
    ring
  rw [hden, one_div, inv_pow, ← pow_mul, div_eq_mul_inv, mul_comm]

/-- Hypergeometric evaluation of depth-one odd harmonic sums:
$\overline{H}_n(s) =
\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} \, {}_{s+1}F_s(\{1/2\}^s, 1-k; \{3/2\}^s; 1)$. -/
theorem cor_oddHarmonic_eval {n s : ℕ} (hn : 1 ≤ n) :
    (oddMHS n ![s] : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        Hypergeometric.generalized
          (Fin.snoc (fun _ : Fin s ↦ (1 / 2 : ℝ)) (1 - (k : ℝ)))
          (fun _ : Fin s ↦ (3 / 2 : ℝ)) 1 := by
  rw [oddMHS_singleton]
  push_cast
  have h := lemma_3_1 (s := s) hn 1
  simpa using h

/-- Chu–Vandermonde evaluation of $\overline{H}_n(1)$:
$\overline{H}_n(1) = \sum_{k=1}^n (-2)^{k-1} \binom{n}{k} \frac{(k-1)!}{(2k-1)!!}$. -/
theorem oddHarmonic_one_eval {n : ℕ} (hn : 1 ≤ n) :
    (oddMHS n ![1] : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (-2 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        (((k - 1).factorial : ℝ) / ((2 * k - 1).doubleFactorial : ℝ)) := by
  rw [cor_oddHarmonic_eval hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have ha : Fin.snoc (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (1 - (k : ℝ)) = ![1 / 2, 1 - (k : ℝ)] := by
    funext i
    fin_cases i
    · change (Fin.snoc (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (1 - (k : ℝ)) : Fin 2 → ℝ)
        (Fin.castSucc 0) = 1 / 2
      exact Fin.snoc_castSucc _ _ 0
    · change (Fin.snoc (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (1 - (k : ℝ)) : Fin 2 → ℝ)
        (Fin.last 1) = 1 - (k : ℝ)
      exact Fin.snoc_last _ _
  have hb : (fun _ : Fin 1 ↦ (3 / 2 : ℝ)) = ![3 / 2] := by
    funext i
    fin_cases i
    rfl
  rw [ha, hb, Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    ordinaryHypergeometric_symm]
  have hk_eq : (1 : ℝ) - (k : ℝ) = -((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk.1]
    ring
  rw [hk_eq, ordinaryHypergeometric_neg_natCast_one (k - 1) (1 / 2 : ℝ) (c := (3 / 2 : ℝ))
    (fun j _ ↦ by positivity)]
  have hsub : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
  rw [hsub, ascPochhammer_eval_one, ascPochhammer_eval_three_halves]
  have h2k : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  rw [h2k]
  have hpow : (-2 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) := by
    rw [← mul_pow]
    norm_num
  have hdf : ((2 * k - 1).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Nat.doubleFactorial_pos (2 * k - 1))
  have h2pow : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  rw [hpow]
  field_simp [hdf, h2pow]

/-- Alternating generating-function evaluation for odd harmonic sums:
$\sum_{k=0}^{n-1} \frac{(-1)^k x^{2k}}{(2k+1)^s} =
\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} \, {}_{s+1}F_s(\{1/2\}^s, 1-k; \{3/2\}^s; -x^2)$. -/
theorem lemma_3_2 {n s : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * (k : ℝ) + 1) ^ s) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        Hypergeometric.generalized
          (Fin.snoc (fun _ : Fin s ↦ (1 / 2 : ℝ)) (1 - (k : ℝ)))
          (fun _ : Fin s ↦ (3 / 2 : ℝ)) (-(x ^ 2)) := by
  have h := sum_choose_terminating_hypergeom hn s (a := (1 / 2 : ℝ)) (by norm_num) (-(x ^ 2))
  have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h32] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hden : (1 / 2 : ℝ) / ((1 / 2 : ℝ) + (k : ℝ)) = 1 / (2 * (k : ℝ) + 1) := by
    have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]
    ring
  have hneg : (-(x ^ 2)) ^ k = (-1 : ℝ) ^ k * x ^ (2 * k) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  rw [hden, hneg, one_div, inv_pow, div_eq_mul_inv, mul_comm]

/-- Hypergeometric evaluation of depth-one alternating odd harmonic sums:
$\overline{H}_n(\overline{s}) =
\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} \, {}_{s+1}F_s(\{1/2\}^s, 1-k; \{3/2\}^s; -1)$. -/
theorem cor_oddAltHarmonic_eval {n : ℕ} (hn : 1 ≤ n) (s : ℕ+) :
    (oddAltMHS n ![MultipleZeta.SignedIndex.neg s] : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        Hypergeometric.generalized
          (Fin.snoc (fun _ : Fin (s : ℕ) ↦ (1 / 2 : ℝ)) (1 - (k : ℝ)))
          (fun _ : Fin (s : ℕ) ↦ (3 / 2 : ℝ)) (-1) := by
  rw [oddAltMHS_singleton_neg]
  push_cast
  have h := lemma_3_2 (s := (s : ℕ)) hn 1
  simpa using h

/-! ### 3. Evaluation of the Variant Sum $G_{m,n}$ (Proposition 3.5) -/

/-- Hypergeometric evaluation of $G_{m,n}$ at $-1$:
$G_{m,n} = \sum_{k=1}^n \frac{(-1)^{k-1}}{(m-1)!(m+k-1)} \binom{n}{k}
\, {}_2F_1(1, 1-k; m+k; -1)$. -/
theorem prop_oddRisingSum_eval {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (oddRisingSum m n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℝ) ^ (k - 1) / (((m - 1).factorial : ℝ) * ((m + k - 1 : ℕ) : ℝ))) *
          (n.choose k : ℝ) *
          ordinaryHypergeometric (1 : ℝ) (1 - (k : ℝ)) ((m + k : ℕ) : ℝ) (-1) := by
  have hmfac : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
  -- Step 1: Express each summand of `oddRisingSum m n` via the Beta integral.
  have hterm : ∀ k ∈ Finset.range n,
      (1 : ℝ) / (∏ j ∈ Finset.range m, (2 * (k : ℝ) + (j : ℝ) + 1)) =
        (1 / ((m - 1).factorial : ℝ)) *
          ∫ x in (0 : ℝ)..1, x ^ (2 * k) * (1 - x) ^ (m - 1) := by
    intro k _
    rw [integral_pow_mul_one_sub_pow (2 * k) (m - 1)]
    have hadd : 2 * k + (m - 1) + 1 = 2 * k + m := by omega
    rw [hadd, ← prod_range_add_eq_factorial_div (2 * k) m]
    have hprod_eq :
        (∏ j ∈ Finset.range m, ((2 * k + j + 1 : ℕ) : ℝ)) =
          ∏ j ∈ Finset.range m, (2 * (k : ℝ) + (j : ℝ) + 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [hprod_eq]
    have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hprod : (∏ j ∈ Finset.range m, (2 * (k : ℝ) + (j : ℝ) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
    field_simp [hmfac, h2kf, hprod]
  -- Step 2: Pull the sum inside the integral and rewrite `∑ x^(2k)` via `1 - x^2`.
  have hpoly : ∀ x : ℝ,
      (∑ k ∈ Finset.range n, x ^ (2 * k)) * (1 - x) ^ (m - 1) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
            ((1 - x) ^ (m + k - 2) * (1 + x) ^ (k - 1)) := by
    intro x
    have hgeom : ∑ k ∈ Finset.range n, x ^ (2 * k) =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (1 - x ^ 2) ^ (k - 1) := by
      symm
      calc
        ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (1 - x ^ 2) ^ (k - 1)
          = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
              ∑ l ∈ Finset.range k,
                (-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * (x ^ (2 * l)) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_Icc] at hk
              congr 1
              have hexp : (1 - x ^ 2) ^ (k - 1) = (-(x ^ 2) + 1) ^ (k - 1) := by ring
              rw [hexp, add_pow, Nat.sub_add_cancel hk.1]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
              ring
        _ = ∑ l ∈ Finset.range n, x ^ (2 * l) :=
              sum_Icc_choose_sum_range hn (fun l ↦ x ^ (2 * l))
    rw [hgeom, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    have hexp : (k - 1) + (m - 1) = m + k - 2 := by omega
    rw [hfac, mul_pow, mul_assoc]
    congr 1
    rw [mul_right_comm, ← pow_add, hexp]
  -- Step 3: Evaluate each inner integral `∫_0^1 (1 - x)^(m+k-2) (1 + x)^(k-1) dx`.
  have hinner : ∀ k ∈ Finset.Icc 1 n,
      ∫ x in (0 : ℝ)..1, (1 - x) ^ (m + k - 2) * (1 + x) ^ (k - 1) =
        (1 / ((m + k - 1 : ℕ) : ℝ)) *
          ordinaryHypergeometric (1 : ℝ) (1 - (k : ℝ)) ((m + k : ℕ) : ℝ) (-1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hexp : ∀ x : ℝ,
        (1 - x) ^ (m + k - 2) * (1 + x) ^ (k - 1) =
          ∑ l ∈ Finset.range k,
            ((k - 1).choose l : ℝ) * (x ^ l * (1 - x) ^ (m + k - 2)) := by
      intro x
      have hbin : (1 + x) ^ (k - 1) = (x + 1) ^ (k - 1) := by ring
      rw [hbin, add_pow, Nat.sub_add_cancel hk.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [one_pow, mul_one]
      ring
    simp_rw [hexp]
    rw [intervalIntegral_finset_sum]
    · have hk_eq : (1 : ℝ) - (k : ℝ) = -((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk.1]
        ring
      have hlast :
          (![(1 : ℝ), 1 - (k : ℝ)] : Fin 2 → ℝ) (1 : Fin 2) = -((k - 1 : ℕ) : ℝ) := by
        simp [hk_eq]
      rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
        ← Hypergeometric.terminatingGeneralized_eq_generalized (m := k - 1)
          (b := ![((m + k : ℕ) : ℝ)]) (z := (-1 : ℝ)) (i₀ := (1 : Fin 2)) hlast,
        Hypergeometric.terminatingGeneralized_def, Nat.sub_add_cancel hk.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow l (m + k - 2),
        Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hk_eq]
      rw [ascPochhammer_eval_one, ascPochhammer_eval_neg_natCast (k - 1) l (by omega)]
      have hmk : (m + k - 1 : ℕ) + 1 = m + k := by omega
      have hpoch_fac :
          (((m + k - 1).factorial : ℝ) *
              (ascPochhammer ℝ l).eval ((m + k : ℕ) : ℝ)) =
            ((l + (m + k - 2) + 1).factorial : ℝ) := by
        have h := ascPochhammer_eval_natCast_succ (m + k - 1) l
        rw [hmk] at h
        have hidx : m + k - 1 + l = l + (m + k - 2) + 1 := by omega
        rwa [hidx] at h
      have hfac_step :
          ((m + k - 1).factorial : ℝ) =
            ((m + k - 1 : ℕ) : ℝ) * ((m + k - 2).factorial : ℝ) := by
        have hsucc : m + k - 1 = (m + k - 2) + 1 := by omega
        conv_lhs => rw [hsucc, Nat.factorial_succ]
        rw [Nat.cast_mul, ← hsucc]
      have hsign : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
        rw [← mul_pow]
        norm_num
      have hlf : (l.factorial : ℝ) ≠ 0 := by positivity
      have hmk1 : ((m + k - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < m + k - 1 := by omega
        positivity
      have hpoch_ne : (ascPochhammer ℝ l).eval ((m + k : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (ascPochhammer_eval_pos (by positivity) l)
      rw [← hpoch_fac, hfac_step]
      calc
        ((k - 1).choose l : ℝ) *
            ((l.factorial : ℝ) * ((m + k - 2).factorial : ℝ) /
              (((m + k - 1 : ℕ) : ℝ) * ((m + k - 2).factorial : ℝ) *
                (ascPochhammer ℝ l).eval ((m + k : ℕ) : ℝ)))
          = ((k - 1).choose l : ℝ) * (l.factorial : ℝ) /
              (((m + k - 1 : ℕ) : ℝ) * (ascPochhammer ℝ l).eval ((m + k : ℕ) : ℝ)) := by
              have hmk2 : ((m + k - 2).factorial : ℝ) ≠ 0 := by positivity
              field_simp [hmk2, hmk1, hpoch_ne]
        _ = 1 / ((m + k - 1 : ℕ) : ℝ) *
              ((l.factorial : ℝ) * ((-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * (l.factorial : ℝ)) *
                (-1 : ℝ) ^ l /
                ((l.factorial : ℝ) * (ascPochhammer ℝ l).eval ((m + k : ℕ) : ℝ))) := by
              have hnum :
                  (l.factorial : ℝ) *
                      ((-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * (l.factorial : ℝ)) *
                      (-1 : ℝ) ^ l =
                    ((k - 1).choose l : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) := by
                calc
                  (l.factorial : ℝ) *
                      ((-1 : ℝ) ^ l * ((k - 1).choose l : ℝ) * (l.factorial : ℝ)) *
                      (-1 : ℝ) ^ l
                    = ((k - 1).choose l : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) *
                        ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) := by ring
                  _ = ((k - 1).choose l : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) := by
                        rw [hsign, mul_one]
              rw [hnum]
              field_simp [hlf, hmk1, hpoch_ne]
    · intro l _
      exact continuous_const.mul ((continuous_id.pow l).mul
        ((continuous_const.sub continuous_id).pow (m + k - 2)))
  -- Step 4: Combine steps 1–3.
  rw [oddRisingSum_def]
  push_cast
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [← intervalIntegral_finset_sum]
  · simp_rw [← Finset.sum_mul, hpoly]
    rw [intervalIntegral_finset_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [intervalIntegral.integral_const_mul, hinner k hk]
      push_cast
      ring
    · intro k _
      exact continuous_const.mul (((continuous_const.sub continuous_id).pow (m + k - 2)).mul
        ((continuous_const.add continuous_id).pow (k - 1)))
  · intro k _
    exact (continuous_id.pow (2 * k)).mul ((continuous_const.sub continuous_id).pow (m - 1))

/-! ### 4. Binomial Inversion and Corollary 3.6 -/

/-- Sign-adjusted self-inverse form of binomial inversion:
$f(n) = \sum_{k=1}^n (-1)^{k-1} \binom{n}{k} g(k) \iff
g(n) = \sum_{k=1}^n (-1)^{k-1} \binom{n}{k} f(k)$. -/
theorem binomial_inversion_signed (f g : ℕ → ℝ) :
    (∀ n, 1 ≤ n →
        f n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * g k) ↔
      (∀ n, 1 ≤ n →
        g n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * f k) := by
  have himp : ∀ (a b : ℕ → ℝ),
      (∀ n, 1 ≤ n →
        a n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * b k) →
      (∀ n, 1 ≤ n →
        b n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * a k) := by
    intro a b hab n hn
    have hsub : ∀ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * a k =
          ∑ j ∈ Finset.Icc 1 n,
            if j ≤ k then
              (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (j - 1) * (n.choose k : ℝ) * (k.choose j : ℝ) * b j
            else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [hab k hk.1, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hk.2)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj.2 h)]
        ring
      · intro j hj hjk
        rw [Finset.mem_Icc] at hj hjk
        split_ifs with h
        · exact absurd ⟨hj.1, h⟩ hjk
        · rfl
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.Icc 1 n,
        (∑ k ∈ Finset.Icc 1 n,
            if j ≤ k then
              (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (j - 1) * (n.choose k : ℝ) * (k.choose j : ℝ) * b j
            else 0) = if j = n then b n else 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hsub' : Finset.Icc j n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_left hj.1
      rw [← Finset.sum_subset hsub']
      · have hcongr : ∀ k ∈ Finset.Icc j n,
            (if j ≤ k then
                (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (j - 1) *
                  (n.choose k : ℝ) * (k.choose j : ℝ) * b j
              else 0) =
              ((-1 : ℝ) ^ (k - j) * (n.choose k : ℝ) * (k.choose j : ℝ)) * b j := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk.1 h)]
          have hpow : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (j - 1) = (-1 : ℝ) ^ (k - j) := by
            rw [← pow_add]
            have heq : (k - 1) + (j - 1) = (k - j) + 2 * (j - 1) := by omega
            rw [heq, pow_add, pow_mul]
            norm_num
          rw [hpow]
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
          sum_Icc_choose_mul_choose_alternating n j hj.2]
        by_cases hjn : j = n
        · subst hjn
          simp
        · simp [hjn]
      · intro k hk hkj
        rw [Finset.mem_Icc] at hk hkj
        split_ifs with h
        · exact absurd ⟨h, hk.2⟩ hkj
        · rfl
    rw [Finset.sum_congr rfl hinner]
    simp [hn]
  exact ⟨himp f g, himp g f⟩

/-- Binomial inversion formula for sequences indexed by positive integers:
$f(n) = \sum_{k=1}^n \binom{n}{k} g(k) \iff
g(n) = \sum_{k=1}^n (-1)^{n-k} \binom{n}{k} f(k)$. -/
theorem binomial_inversion (f g : ℕ → ℝ) :
    (∀ n, 1 ≤ n → f n = ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * g k) ↔
      (∀ n, 1 ≤ n →
        g n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * f k) := by
  have h1 :
      (∀ n, 1 ≤ n → f n = ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * g k) ↔
        (∀ n, 1 ≤ n →
          f n = ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * ((-1 : ℝ) ^ (k - 1) * g k)) := by
    refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ Eq.congr_right ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (n.choose k : ℝ) * g k = ((n.choose k : ℝ) * g k) * 1 := (mul_one _).symm
      _ = ((n.choose k : ℝ) * g k) * ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1)) := by rw [hsq]
      _ = (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * ((-1 : ℝ) ^ (k - 1) * g k) := by ring
  have h2 :
      (∀ n, 1 ≤ n →
          (-1 : ℝ) ^ (n - 1) * g n =
            ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * f k) ↔
        (∀ n, 1 ≤ n →
          g n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * f k) := by
    refine forall_congr' fun n ↦ imp_congr_right fun hn ↦ ?_
    have hsq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    have hmul_sum :
        (-1 : ℝ) ^ (n - 1) *
            ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * f k =
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * f k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hpow : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ (n - k) := by
        rw [← pow_add]
        have heq : (n - 1) + (k - 1) = (n - k) + 2 * (k - 1) := by omega
        rw [heq, pow_add, pow_mul]
        norm_num
      rw [← mul_assoc, ← mul_assoc, hpow]
    constructor
    · intro h
      calc
        g n = (-1 : ℝ) ^ (n - 1) * ((-1 : ℝ) ^ (n - 1) * g n) := by
              rw [← mul_assoc, hsq, one_mul]
        _ = (-1 : ℝ) ^ (n - 1) *
              ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * f k := by rw [h]
        _ = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * f k := hmul_sum
    · intro h
      calc
        (-1 : ℝ) ^ (n - 1) * g n
          = (-1 : ℝ) ^ (n - 1) *
              ((-1 : ℝ) ^ (n - 1) *
                ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * f k) := by
                  rw [hmul_sum, h]
        _ = ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * f k := by
              rw [← mul_assoc, hsq, one_mul]
  exact h1.trans ((binomial_inversion_signed f (fun k ↦ (-1 : ℝ) ^ (k - 1) * g k)).trans h2)

/-- Hypergeometric summation at $1$ via binomial inversion:
${}_{s+1}F_s(\{1/2\}^s, 1-n; \{3/2\}^s; 1) =
\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} \overline{H}_k(s)$. -/
theorem cor_hypergeom_one_eval {n s : ℕ} (hn : 1 ≤ n) :
    Hypergeometric.generalized
        (Fin.snoc (fun _ : Fin s ↦ (1 / 2 : ℝ)) (1 - (n : ℝ)))
        (fun _ : Fin s ↦ (3 / 2 : ℝ)) 1 =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (oddMHS k ![s] : ℝ) := by
  exact (binomial_inversion_signed
    (fun k ↦ (oddMHS k ![s] : ℝ))
    (fun k ↦ Hypergeometric.generalized
      (Fin.snoc (fun _ : Fin s ↦ (1 / 2 : ℝ)) (1 - (k : ℝ)))
      (fun _ : Fin s ↦ (3 / 2 : ℝ)) 1)).mp
    (fun k hk ↦ cor_oddHarmonic_eval hk) n hn

/-- Hypergeometric summation at $-1$ via binomial inversion:
${}_{s+1}F_s(\{1/2\}^s, 1-n; \{3/2\}^s; -1) =
\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} \overline{H}_k(\overline{s})$. -/
theorem cor_hypergeom_neg_one_eval {n : ℕ} (hn : 1 ≤ n) (s : ℕ+) :
    Hypergeometric.generalized
        (Fin.snoc (fun _ : Fin (s : ℕ) ↦ (1 / 2 : ℝ)) (1 - (n : ℝ)))
        (fun _ : Fin (s : ℕ) ↦ (3 / 2 : ℝ)) (-1) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        (oddAltMHS k ![MultipleZeta.SignedIndex.neg s] : ℝ) := by
  exact (binomial_inversion_signed
    (fun k ↦ (oddAltMHS k ![MultipleZeta.SignedIndex.neg s] : ℝ))
    (fun k ↦ Hypergeometric.generalized
      (Fin.snoc (fun _ : Fin (s : ℕ) ↦ (1 / 2 : ℝ)) (1 - (k : ℝ)))
      (fun _ : Fin (s : ℕ) ↦ (3 / 2 : ℝ)) (-1))).mp
    (fun k hk ↦ cor_oddAltHarmonic_eval hk s) n hn

/-- Gauss hypergeometric summation at $-1$ via binomial inversion:
${}_2F_1(1, 1-n; m+n; -1) =
(m-1)!(m+n-1) \sum_{k=1}^n (-1)^{k-1} \binom{n}{k} G_{m,k}$. -/
theorem cor_ordinaryHypergeom_neg_one_eval {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ordinaryHypergeometric (1 : ℝ) (1 - (n : ℝ)) ((m + n : ℕ) : ℝ) (-1) =
      ((m - 1).factorial : ℝ) * ((m + n - 1 : ℕ) : ℝ) *
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (oddRisingSum m k : ℝ) := by
  have hinv := (binomial_inversion_signed
    (fun k ↦ (oddRisingSum m k : ℝ))
    (fun k ↦
      ordinaryHypergeometric (1 : ℝ) (1 - (k : ℝ)) ((m + k : ℕ) : ℝ) (-1) /
        (((m - 1).factorial : ℝ) * ((m + k - 1 : ℕ) : ℝ)))).mp
    (fun k hk ↦ by
      rw [prop_oddRisingSum_eval hm hk]
      refine Finset.sum_congr rfl fun j _ ↦ by ring) n hn
  have hden : ((m - 1).factorial : ℝ) * ((m + n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < m + n - 1 := by omega
    positivity
  calc
    ordinaryHypergeometric (1 : ℝ) (1 - (n : ℝ)) ((m + n : ℕ) : ℝ) (-1)
      = ((m - 1).factorial : ℝ) * ((m + n - 1 : ℕ) : ℝ) *
          (ordinaryHypergeometric (1 : ℝ) (1 - (n : ℝ)) ((m + n : ℕ) : ℝ) (-1) /
            (((m - 1).factorial : ℝ) * ((m + n - 1 : ℕ) : ℝ))) :=
              (mul_div_cancel₀ _ hden).symm
    _ = ((m - 1).factorial : ℝ) * ((m + n - 1 : ℕ) : ℝ) *
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
            (oddRisingSum m k : ℝ) := by rw [hinv]

/-! ### 5. Depth-One Harmonic and Alternating Harmonic Evaluations (Remark 3.7) -/

/-- Hypergeometric evaluation of depth-one harmonic sums:
$H_n(s) = \sum_{k=1}^n (-1)^{k-1} \binom{n}{k} \, {}_{s+1}F_s(\{1\}^s, 1-k; \{2\}^s; 1)$. -/
theorem remark_harmonic_eval {n s : ℕ} (hn : 1 ≤ n) :
    (mhs n ![s] : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        Hypergeometric.generalized
          (Fin.snoc (fun _ : Fin s ↦ (1 : ℝ)) (1 - (k : ℝ)))
          (fun _ : Fin s ↦ (2 : ℝ)) 1 := by
  rw [mhs_singleton]
  push_cast
  have h := sum_choose_terminating_hypergeom hn s (a := (1 : ℝ)) (by norm_num) 1
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [one_div, add_comm]

/-- Hypergeometric evaluation of depth-one alternating harmonic sums:
$H_n(\overline{s}) =
\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} \, {}_{s+1}F_s(\{1\}^s, 1-k; \{2\}^s; -1)$. -/
theorem remark_altHarmonic_eval {n s : ℕ} (hn : 1 ≤ n) :
    (altHarmonic n s : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) *
        Hypergeometric.generalized
          (Fin.snoc (fun _ : Fin s ↦ (1 : ℝ)) (1 - (k : ℝ)))
          (fun _ : Fin s ↦ (2 : ℝ)) (-1) := by
  rw [altHarmonic_def]
  push_cast
  have h := sum_choose_terminating_hypergeom hn s (a := (1 : ℝ)) (by norm_num) (-1)
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_div, inv_pow, div_eq_mul_inv, add_comm, mul_comm]

/-- Hypergeometric summation at $1$ for harmonic sums:
${}_{s+1}F_s(\{1\}^s, 1-n; \{2\}^s; 1) =
\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} H_k(s)$. -/
theorem remark_hypergeom_harmonic_one {n s : ℕ} (hn : 1 ≤ n) :
    Hypergeometric.generalized
        (Fin.snoc (fun _ : Fin s ↦ (1 : ℝ)) (1 - (n : ℝ)))
        (fun _ : Fin s ↦ (2 : ℝ)) 1 =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (mhs k ![s] : ℝ) := by
  exact (binomial_inversion_signed
    (fun k ↦ (mhs k ![s] : ℝ))
    (fun k ↦ Hypergeometric.generalized
      (Fin.snoc (fun _ : Fin s ↦ (1 : ℝ)) (1 - (k : ℝ)))
      (fun _ : Fin s ↦ (2 : ℝ)) 1)).mp
    (fun k hk ↦ remark_harmonic_eval hk) n hn

/-- Hypergeometric summation at $-1$ for alternating harmonic sums:
${}_{s+1}F_s(\{1\}^s, 1-n; \{2\}^s; -1) =
\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} H_k(\overline{s})$. -/
theorem remark_hypergeom_harmonic_neg_one {n s : ℕ} (hn : 1 ≤ n) :
    Hypergeometric.generalized
        (Fin.snoc (fun _ : Fin s ↦ (1 : ℝ)) (1 - (n : ℝ)))
        (fun _ : Fin s ↦ (2 : ℝ)) (-1) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (n.choose k : ℝ) * (altHarmonic k s : ℝ) := by
  exact (binomial_inversion_signed
    (fun k ↦ (altHarmonic k s : ℝ))
    (fun k ↦ Hypergeometric.generalized
      (Fin.snoc (fun _ : Fin s ↦ (1 : ℝ)) (1 - (k : ℝ)))
      (fun _ : Fin s ↦ (2 : ℝ)) (-1))).mp
    (fun k hk ↦ remark_altHarmonic_eval hk) n hn

end Papers.arxiv_2204_01347
