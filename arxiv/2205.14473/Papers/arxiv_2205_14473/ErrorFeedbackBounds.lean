module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Wei Liu, Zhi-Quan
   Luo, "Efficient-Adam: Communication-Efficient Distributed Adam", arXiv:2205.14473 (v1),
   https://arxiv.org/abs/2205.14473. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14473.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Efficient-Adam: Error-Feedback and Update Bounds (`arXiv:2205.14473v1`, Appendix A)

Pathwise and expectation bounds for the two-way error-feedback accumulators, first-moment to
second-moment ratios, and unquantized Adam update norms in Congliang Chen, Li Shen, Wei Liu, and
Zhi-Quan Luo, *"Efficient-Adam: Communication-Efficient Distributed Adam"* (`arXiv:2205.14473v1`).

## Main declarations

- **Lemma 1**: `adam_m_sq_le`, `adamDelta_coord_abs_le`,
  `adamDelta_norm_sq_le`.
- **Lemma 2**: `eWorker_norm_le_of_quant`, `sum_eWorker_mul_delta_le_of_quant`,
  `sum_eWorker_mul_delta_le`, `expected_sum_eWorker_mul_delta_le`.
- **Lemma 3**: `eServer_norm_le_of_quant`, `sum_eServer_mul_delta_le_of_quant`,
  `sum_eServer_mul_delta_le`, `expected_sum_eServer_mul_delta_le`.

Appendix A Lemmas 4--6 are
formalized in `Papers/arxiv_2205_14473/UpdateBounds.lean`.

## Source correspondence

- `texfiles/supplementary_proof.tex`: Appendix A Lemmas `\ref{Lemmamv}`, `\ref{esum}`, and
  `\ref{eesum}`.

## Formalization Notes

None for Appendix A Lemmas 1--3; see `README.md#formalization-notes` for errata in other
parts of the paper.
-/

@[expose] public section

namespace Papers.arxiv_2205_14473

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace

/-! ### Internal Summation, Recurrence, and Measurability Helpers -/

private lemma geom_sum_le_of_nonneg_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, r ^ m ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom := geom_sum_mul r n
  have hpow : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [le_div_iff₀ h1mr]
  nlinarith

private lemma sum_range_sub_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (n - k) ≤ r / (1 - r) := by
  have hrewrite :
      (∑ k ∈ Finset.range n, r ^ (n - k)) = r * ∑ m ∈ Finset.range n, r ^ m := by
    have h1 :
        (∑ k ∈ Finset.range n, r ^ (n - k)) =
          ∑ k ∈ Finset.range n, r * r ^ (n - 1 - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hexp : n - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ']
    rw [h1, ← Finset.mul_sum]
    congr 1
    simpa using Finset.sum_range_reflect (fun k ↦ r ^ k) n
  rw [hrewrite]
  calc
    r * ∑ m ∈ Finset.range n, r ^ m ≤ r * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left (geom_sum_le_of_nonneg_of_lt_one hr0 hr1 n) hr0
    _ = r / (1 - r) := by ring

private lemma sum_range_sum_range_eq (T : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, f t k) =
      ∑ k ∈ Finset.range T, ∑ t ∈ Finset.Ico (k + 1) T, f t k := by
  induction T with
  | zero => simp
  | succ T ih =>
    nth_rw 1 [Finset.sum_range_succ]
    rw [ih, Finset.sum_range_succ (fun k ↦ ∑ t ∈ Finset.Ico (k + 1) (T + 1), f t k) T]
    have hzero : (∑ t ∈ Finset.Ico (T + 1) (T + 1), f t T) = 0 := by simp
    have hsum :
        (∑ k ∈ Finset.range T, ∑ t ∈ Finset.Ico (k + 1) (T + 1), f t k) =
          (∑ k ∈ Finset.range T, ∑ t ∈ Finset.Ico (k + 1) T, f t k) +
            ∑ k ∈ Finset.range T, f T k :=
      (Finset.sum_congr rfl fun k hk ↦
        Finset.sum_Ico_succ_top (Finset.mem_range.mp hk) (fun t ↦ f t k)).trans
        Finset.sum_add_distrib
    rw [hzero, add_zero, hsum]

private lemma sum_Ico_succ_sub_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k T : ℕ) :
    ∑ t ∈ Finset.Ico (k + 1) T, r ^ (t - k) ≤ r / (1 - r) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 :
      (∑ m ∈ Finset.range (T - (k + 1)), r ^ (k + 1 + m - k)) =
        r * ∑ m ∈ Finset.range (T - (k + 1)), r ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : k + 1 + m - k = m + 1 := by omega
    rw [hexp, pow_succ']
  rw [h1]
  calc
    r * ∑ m ∈ Finset.range (T - (k + 1)), r ^ m ≤ r * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left (geom_sum_le_of_nonneg_of_lt_one hr0 hr1 _) hr0
    _ = r / (1 - r) := by ring

private lemma unroll_error_rec {a d : ℕ → ℝ} {δ c : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c)
    (ha0 : a 0 = 0) (t : ℕ) (hrec : ∀ k < t, a (k + 1) ≤ (1 - δ) * (a k + d k) + c) :
    a t ≤ ∑ k ∈ Finset.range t, (1 - δ) ^ (t - k) * d k + c / δ := by
  have hr0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  induction t with
  | zero =>
    simp only [ha0, Finset.range_zero, Finset.sum_empty, zero_add]
    exact div_nonneg hc hδ0.le
  | succ t ih =>
    have iht := ih fun k hk ↦ hrec k (Nat.lt_succ_of_lt hk)
    have hstep := hrec t (Nat.lt_succ_self t)
    have hmul : (1 - δ) * a t ≤
        (1 - δ) * (∑ k ∈ Finset.range t, (1 - δ) ^ (t - k) * d k + c / δ) :=
      mul_le_mul_of_nonneg_left iht hr0
    have hsum_eq :
        (∑ k ∈ Finset.range (t + 1), (1 - δ) ^ (t + 1 - k) * d k) =
          (1 - δ) * ∑ k ∈ Finset.range t, (1 - δ) ^ (t - k) * d k + (1 - δ) * d t := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < t := Finset.mem_range.mp hk
      have hexp : t + 1 - k = (t - k) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hc_eq : (1 - δ) * (c / δ) + c = c / δ := by
      field_simp [hδ0.ne']
      ring
    linarith

private lemma sum_pow_mul_norm_mul_norm_le (N T : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (a : ℕ → Fin N → ℝ) :
    (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range t,
        r ^ (t - k) * (a k i * a t j)) ≤
      (N : ℝ) * (r / (1 - r)) * ∑ t ∈ Finset.range T, ∑ i : Fin N, (a t i) ^ 2 := by
  have hpt :
      (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range t,
          r ^ (t - k) * (a k i * a t j)) ≤
        ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range t,
          (r ^ (t - k) * ((a k i) ^ 2 / 2) + r ^ (t - k) * ((a t j) ^ 2 / 2)) := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have hab : a k i * a t j ≤ ((a k i) ^ 2 + (a t j) ^ 2) / 2 := by
      linarith [two_mul_le_add_sq (a k i) (a t j)]
    linarith [mul_le_mul_of_nonneg_left hab (pow_nonneg hr0 (t - k))]
  simp_rw [Finset.sum_add_distrib] at hpt
  have hsum1 :
      (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ _j : Fin N, ∑ k ∈ Finset.range t,
          r ^ (t - k) * ((a k i) ^ 2 / 2)) ≤
        ((N : ℝ) / 2) * (r / (1 - r)) * ∑ k ∈ Finset.range T, ∑ i : Fin N, (a k i) ^ 2 := by
    have hrew :
        (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ _j : Fin N, ∑ k ∈ Finset.range t,
            r ^ (t - k) * ((a k i) ^ 2 / 2)) =
          ((N : ℝ) / 2) * ∑ k ∈ Finset.range T,
            (∑ t ∈ Finset.Ico (k + 1) T, r ^ (t - k)) * ∑ i : Fin N, (a k i) ^ 2 := by
      have h1 :
          (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ _j : Fin N, ∑ k ∈ Finset.range t,
              r ^ (t - k) * ((a k i) ^ 2 / 2)) =
            ((N : ℝ) / 2) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t,
              r ^ (t - k) * ∑ i : Fin N, (a k i) ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hswap : ∀ t : ℕ,
            (∑ i : Fin N, (N : ℝ) * ∑ k ∈ Finset.range t, r ^ (t - k) * ((a k i) ^ 2 / 2)) =
              ((N : ℝ) / 2) * ∑ k ∈ Finset.range t, r ^ (t - k) * ∑ i : Fin N, (a k i) ^ 2 := by
          intro t
          rw [← Finset.mul_sum (f := fun i : Fin N ↦
            ∑ k ∈ Finset.range t, r ^ (t - k) * ((a k i) ^ 2 / 2))]
          rw [Finset.sum_comm (f := fun (i : Fin N) (k : ℕ) ↦ r ^ (t - k) * ((a k i) ^ 2 / 2))]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        simp_rw [hswap, ← Finset.mul_sum]
      rw [h1, sum_range_sum_range_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hrew, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (sum_Ico_succ_sub_pow_le hr0 hr1 k T)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a k i))
  have hsum2 :
      (∑ t ∈ Finset.range T, ∑ _i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range t,
          r ^ (t - k) * ((a t j) ^ 2 / 2)) ≤
        ((N : ℝ) / 2) * (r / (1 - r)) * ∑ t ∈ Finset.range T, ∑ j : Fin N, (a t j) ^ 2 := by
    have hrew :
        (∑ t ∈ Finset.range T, ∑ _i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range t,
            r ^ (t - k) * ((a t j) ^ 2 / 2)) =
          ((N : ℝ) / 2) * ∑ t ∈ Finset.range T,
            (∑ k ∈ Finset.range t, r ^ (t - k)) * ∑ j : Fin N, (a t j) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hterm : ∀ j : Fin N,
          (∑ k ∈ Finset.range t, r ^ (t - k) * ((a t j) ^ 2 / 2)) =
            ((∑ k ∈ Finset.range t, r ^ (t - k)) * (a t j) ^ 2) / 2 := fun j ↦ by
        rw [← Finset.sum_mul]
        ring
      simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
      ring
    rw [hrew, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (sum_range_sub_pow_le hr0 hr1 t)
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a t j))
  linarith

private lemma sum_pow_mul_pow_mul_norm_le (N T : ℕ) {r₁ r₂ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1)
    (a : ℕ → Fin N → ℝ) :
    (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
        ∑ k ∈ Finset.range l, r₁ ^ (t - l) * r₂ ^ (l - k) * (a k j * a t i)) ≤
      (N : ℝ) * (r₁ / (1 - r₁)) * (r₂ / (1 - r₂)) *
        ∑ t ∈ Finset.range T, ∑ i : Fin N, (a t i) ^ 2 := by
  have hpt :
      (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
          ∑ k ∈ Finset.range l, r₁ ^ (t - l) * r₂ ^ (l - k) * (a k j * a t i)) ≤
        ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
          ∑ k ∈ Finset.range l,
            (r₁ ^ (t - l) * r₂ ^ (l - k) * ((a k j) ^ 2 / 2) +
              r₁ ^ (t - l) * r₂ ^ (l - k) * ((a t i) ^ 2 / 2)) := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun k _ ↦ ?_
    have hab : a k j * a t i ≤ ((a k j) ^ 2 + (a t i) ^ 2) / 2 := by
      linarith [two_mul_le_add_sq (a k j) (a t i)]
    have hwt : 0 ≤ r₁ ^ (t - l) * r₂ ^ (l - k) :=
      mul_nonneg (pow_nonneg hr₁0 _) (pow_nonneg hr₂0 _)
    linarith [mul_le_mul_of_nonneg_left hab hwt]
  simp_rw [Finset.sum_add_distrib] at hpt
  have hsum1 :
      (∑ t ∈ Finset.range T, ∑ _i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
          ∑ k ∈ Finset.range l, r₁ ^ (t - l) * r₂ ^ (l - k) * ((a k j) ^ 2 / 2)) ≤
        ((N : ℝ) / 2) * (r₁ / (1 - r₁)) * (r₂ / (1 - r₂)) *
          ∑ k ∈ Finset.range T, ∑ j : Fin N, (a k j) ^ 2 := by
    have hrew1 :
        (∑ t ∈ Finset.range T, ∑ _i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
            ∑ k ∈ Finset.range l, r₁ ^ (t - l) * r₂ ^ (l - k) * ((a k j) ^ 2 / 2)) =
          ((N : ℝ) / 2) * ∑ l ∈ Finset.range T,
            (∑ t ∈ Finset.Ico (l + 1) T, r₁ ^ (t - l)) *
              ∑ k ∈ Finset.range l, r₂ ^ (l - k) * ∑ j : Fin N, (a k j) ^ 2 := by
      have h1 :
          (∑ t ∈ Finset.range T, ∑ _i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
              ∑ k ∈ Finset.range l, r₁ ^ (t - l) * r₂ ^ (l - k) * ((a k j) ^ 2 / 2)) =
            ((N : ℝ) / 2) * ∑ t ∈ Finset.range T, ∑ l ∈ Finset.range t,
              r₁ ^ (t - l) * ∑ k ∈ Finset.range l, r₂ ^ (l - k) * ∑ j : Fin N, (a k j) ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hswap : ∀ x : ℕ,
            (N : ℝ) * ∑ l ∈ Finset.range x, ∑ j : Fin N, ∑ k ∈ Finset.range l,
                r₁ ^ (x - l) * r₂ ^ (l - k) * ((a k j) ^ 2 / 2) =
              ((N : ℝ) / 2) * ∑ l ∈ Finset.range x,
                r₁ ^ (x - l) * ∑ k ∈ Finset.range l, r₂ ^ (l - k) * ∑ j : Fin N, (a k j) ^ 2 := by
          intro x
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm (f := fun (j : Fin N) (k : ℕ) ↦
            r₁ ^ (x - l) * r₂ ^ (l - k) * ((a k j) ^ 2 / 2))]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        simp_rw [hswap, ← Finset.mul_sum]
      rw [h1, sum_range_sum_range_eq]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
    have hstep1 :
        (∑ l ∈ Finset.range T, (∑ t ∈ Finset.Ico (l + 1) T, r₁ ^ (t - l)) *
            ∑ k ∈ Finset.range l, r₂ ^ (l - k) * ∑ j : Fin N, (a k j) ^ 2) ≤
          (r₁ / (1 - r₁)) * ∑ l ∈ Finset.range T,
            ∑ k ∈ Finset.range l, r₂ ^ (l - k) * ∑ j : Fin N, (a k j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      refine mul_le_mul_of_nonneg_right (sum_Ico_succ_sub_pow_le hr₁0 hr₁1 l T) ?_
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (pow_nonneg hr₂0 _) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a k j))
    have hstep2 :
        (∑ l ∈ Finset.range T, ∑ k ∈ Finset.range l, r₂ ^ (l - k) * ∑ j : Fin N, (a k j) ^ 2) ≤
          (r₂ / (1 - r₂)) * ∑ k ∈ Finset.range T, ∑ j : Fin N, (a k j) ^ 2 := by
      rw [sum_range_sum_range_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_Ico_succ_sub_pow_le hr₂0 hr₂1 k T)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a k j))
    calc
      (∑ t ∈ Finset.range T, ∑ _i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
          ∑ k ∈ Finset.range l, r₁ ^ (t - l) * r₂ ^ (l - k) * ((a k j) ^ 2 / 2))
          = ((N : ℝ) / 2) * ∑ l ∈ Finset.range T,
              (∑ t ∈ Finset.Ico (l + 1) T, r₁ ^ (t - l)) *
                ∑ k ∈ Finset.range l, r₂ ^ (l - k) * ∑ j : Fin N, (a k j) ^ 2 := hrew1
      _ ≤ ((N : ℝ) / 2) * ((r₁ / (1 - r₁)) * ∑ l ∈ Finset.range T,
              ∑ k ∈ Finset.range l, r₂ ^ (l - k) * ∑ j : Fin N, (a k j) ^ 2) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ ≤ ((N : ℝ) / 2) * ((r₁ / (1 - r₁)) *
              ((r₂ / (1 - r₂)) * ∑ k ∈ Finset.range T, ∑ j : Fin N, (a k j) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hstep2 (div_nonneg hr₁0 (sub_pos.mpr hr₁1).le))
              (by positivity)
      _ = ((N : ℝ) / 2) * (r₁ / (1 - r₁)) * (r₂ / (1 - r₂)) *
              ∑ k ∈ Finset.range T, ∑ j : Fin N, (a k j) ^ 2 := by ring
  have hsum2 :
      (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ _j : Fin N,
          ∑ k ∈ Finset.range l, r₁ ^ (t - l) * r₂ ^ (l - k) * ((a t i) ^ 2 / 2)) ≤
        ((N : ℝ) / 2) * (r₁ / (1 - r₁)) * (r₂ / (1 - r₂)) *
          ∑ t ∈ Finset.range T, ∑ i : Fin N, (a t i) ^ 2 := by
    have hrew :
        (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ _j : Fin N,
            ∑ k ∈ Finset.range l, r₁ ^ (t - l) * r₂ ^ (l - k) * ((a t i) ^ 2 / 2)) =
          ((N : ℝ) / 2) * ∑ t ∈ Finset.range T,
            (∑ l ∈ Finset.range t, r₁ ^ (t - l) * ∑ k ∈ Finset.range l, r₂ ^ (l - k)) *
              ∑ i : Fin N, (a t i) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hterm : ∀ i : Fin N,
          (∑ l ∈ Finset.range t, (N : ℝ) * ∑ k ∈ Finset.range l,
              r₁ ^ (t - l) * r₂ ^ (l - k) * ((a t i) ^ 2 / 2)) =
            (N : ℝ) * ((∑ l ∈ Finset.range t, r₁ ^ (t - l) * ∑ k ∈ Finset.range l, r₂ ^ (l - k)) *
              (a t i) ^ 2) / 2 := fun i ↦ by
        have hpull :
            (∑ l ∈ Finset.range t, (N : ℝ) * ∑ k ∈ Finset.range l,
                r₁ ^ (t - l) * r₂ ^ (l - k) * ((a t i) ^ 2 / 2)) =
              (N : ℝ) * ∑ l ∈ Finset.range t, ∑ k ∈ Finset.range l,
                r₁ ^ (t - l) * r₂ ^ (l - k) * ((a t i) ^ 2 / 2) := by
          rw [Finset.mul_sum]
        have h1 :
            (∑ l ∈ Finset.range t, ∑ k ∈ Finset.range l,
                r₁ ^ (t - l) * r₂ ^ (l - k) * ((a t i) ^ 2 / 2)) =
              (∑ l ∈ Finset.range t, r₁ ^ (t - l) * ∑ k ∈ Finset.range l, r₂ ^ (l - k)) *
                ((a t i) ^ 2 / 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hpull, h1]
        ring
      simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
      ring
    have hinner : ∀ t : ℕ,
        (∑ l ∈ Finset.range t, r₁ ^ (t - l) * ∑ k ∈ Finset.range l, r₂ ^ (l - k)) ≤
          (r₁ / (1 - r₁)) * (r₂ / (1 - r₂)) := by
      intro t
      calc
        (∑ l ∈ Finset.range t, r₁ ^ (t - l) * ∑ k ∈ Finset.range l, r₂ ^ (l - k))
            ≤ ∑ l ∈ Finset.range t, r₁ ^ (t - l) * (r₂ / (1 - r₂)) :=
              Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_left (sum_range_sub_pow_le hr₂0 hr₂1 l) (pow_nonneg hr₁0 _)
        _ = (∑ l ∈ Finset.range t, r₁ ^ (t - l)) * (r₂ / (1 - r₂)) := by rw [← Finset.sum_mul]
        _ ≤ (r₁ / (1 - r₁)) * (r₂ / (1 - r₂)) :=
              mul_le_mul_of_nonneg_right (sum_range_sub_pow_le hr₁0 hr₁1 t)
                (div_nonneg hr₂0 (sub_pos.mpr hr₂1).le)
    rw [hrew]
    calc
      ((N : ℝ) / 2) * ∑ t ∈ Finset.range T,
          (∑ l ∈ Finset.range t, r₁ ^ (t - l) * ∑ k ∈ Finset.range l, r₂ ^ (l - k)) *
            ∑ i : Fin N, (a t i) ^ 2
          ≤ ((N : ℝ) / 2) * ∑ t ∈ Finset.range T,
              ((r₁ / (1 - r₁)) * (r₂ / (1 - r₂))) * ∑ i : Fin N, (a t i) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (hinner t)
              (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a t i))
      _ = ((N : ℝ) / 2) * (r₁ / (1 - r₁)) * (r₂ / (1 - r₂)) *
              ∑ t ∈ Finset.range T, ∑ i : Fin N, (a t i) ^ 2 := by
            rw [← Finset.mul_sum]
            ring
  linarith

private def constFiltration {Ω : Type*} (mΩ : MeasurableSpace Ω) : Filtration ℕ mΩ where
  seq _ := mΩ
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private lemma measurable_adamDelta {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQs : Measurable Q_s) (hQw : Measurable Q_w)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hg : ∀ t i, Measurable (g t i)) (t : ℕ) (i : Fin N) :
    Measurable fun ω ↦ adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i := by
  have hst := measurable_efficientAdamState (constFiltration inferInstance)
    x₁ α β θ eps T hQs hQw g (fun k i' ↦ (hg k i').stronglyMeasurable) (t + 1)
  simp_rw [adamDelta_def]
  exact measurable_vecOfFn fun j ↦
    (measurable_const.mul (hst.2.2.2.1 i j)).div (hst.2.2.2.2 i j).sqrt

/-! ### Lemma 1: First-Moment Squared Bound and Update Norm Bounds -/

/-- First-moment squared bound: for all iterations `t`, workers `i`, and coordinates `j`,
`(m_t^(i, j))^2 ≤ (1 / ((1 - γ) * (1 - θ_t))) * v_t^(i, j)`. -/
theorem adam_m_sq_le {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ)) (t : ℕ) (i : Fin N) (j : Fin d) :
    ((efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).m i j) ^ 2 ≤
      (1 / ((1 - adamGamma β θ T) * (1 - adamThetaStep θ T))) *
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ_pos : 0 < adamThetaStep θ T := by
    rw [adamThetaStep_def]
    linarith
  have h1mθ_eq : 1 - adamThetaStep θ T = θ / (T : ℝ) := by
    rw [adamThetaStep_def]
    ring
  have h1mθ_pos : 0 < 1 - adamThetaStep θ T := by
    rw [h1mθ_eq]
    exact div_pos hθ0 hT_pos
  have hγ_nonneg : 0 ≤ adamGamma β θ T := by
    rw [adamGamma_def, ← adamThetaStep_def]
    exact div_nonneg hβ0 hθ_pos.le
  have hγ_lt1 : adamGamma β θ T < 1 := by
    rw [adamGamma_def, ← adamThetaStep_def, div_lt_one hθ_pos]
    exact hγ
  have h1mγ_pos : 0 < 1 - adamGamma β θ T := sub_pos.mpr hγ_lt1
  rw [efficientAdamRun_m_eq_sum]
  let θ₁ := adamThetaStep θ T
  let γ := adamGamma β θ T
  let f : ℕ → ℝ := fun k ↦
    (β ^ (t - 1 - k) * (1 - β)) / Real.sqrt (θ₁ ^ (t - 1 - k) * (1 - θ₁))
  let h : ℕ → ℝ := fun k ↦
    Real.sqrt (θ₁ ^ (t - 1 - k) * (1 - θ₁)) * g k i j
  have hprod :
      (∑ k ∈ Finset.range t, β ^ (t - 1 - k) * (1 - β) * g k i j) =
        ∑ k ∈ Finset.range t, f k * h k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwt_pos : 0 < θ₁ ^ (t - 1 - k) * (1 - θ₁) :=
      mul_pos (pow_pos hθ_pos _) h1mθ_pos
    have hsqrt_ne : Real.sqrt (θ₁ ^ (t - 1 - k) * (1 - θ₁)) ≠ 0 :=
      (Real.sqrt_pos.mpr hwt_pos).ne'
    dsimp only [f, h]
    field_simp [hsqrt_ne]
  rw [hprod]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t) f h
  have hsum_h :
      (∑ k ∈ Finset.range t, (h k) ^ 2) ≤
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j := by
    have h1 :
        (∑ k ∈ Finset.range t, (h k) ^ 2) =
          ∑ k ∈ Finset.range t, θ₁ ^ (t - 1 - k) * (1 - θ₁) * (g k i j) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hwt_nonneg : 0 ≤ θ₁ ^ (t - 1 - k) * (1 - θ₁) :=
        mul_nonneg (pow_nonneg hθ_pos.le _) h1mθ_pos.le
      dsimp only [h]
      rw [mul_pow, Real.sq_sqrt hwt_nonneg]
    rw [h1]
    exact sum_theta_pow_mul_sq_le_v x₁ α β θ eps T Q_s Q_w g
      (hθ_nonneg := hθ_pos.le) (heps := heps) t i j
  have hsum_f : (∑ k ∈ Finset.range t, (f k) ^ 2) ≤ 1 / ((1 - γ) * (1 - θ₁)) := by
    have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ1
    have h1mβ_sq : (1 - β) ^ 2 ≤ 1 := by nlinarith
    have hratio : β ^ 2 / θ₁ ≤ γ := by
      have hγ_eq : γ = β / θ₁ := adamGamma_def β θ T
      rw [hγ_eq, div_le_div_iff_of_pos_right hθ_pos]
      nlinarith
    have hterm : ∀ k ∈ Finset.range t,
        (f k) ^ 2 ≤ (1 / (1 - θ₁)) * γ ^ (t - 1 - k) := by
      intro k _
      have hwt_pos : 0 < θ₁ ^ (t - 1 - k) * (1 - θ₁) :=
        mul_pos (pow_pos hθ_pos _) h1mθ_pos
      dsimp only [f]
      rw [div_pow, Real.sq_sqrt hwt_pos.le, mul_pow, ← pow_mul, mul_comm (t - 1 - k) 2, pow_mul]
      have hpow_le : (β ^ 2 / θ₁) ^ (t - 1 - k) ≤ γ ^ (t - 1 - k) :=
        pow_le_pow_left₀ (div_nonneg (sq_nonneg β) hθ_pos.le) hratio _
      rw [div_pow] at hpow_le
      calc
        ((β ^ 2) ^ (t - 1 - k) * (1 - β) ^ 2) / (θ₁ ^ (t - 1 - k) * (1 - θ₁))
            = ((1 - β) ^ 2 / (1 - θ₁)) * ((β ^ 2) ^ (t - 1 - k) / θ₁ ^ (t - 1 - k)) := by
              field_simp [hθ_pos.ne', h1mθ_pos.ne']
        _ ≤ (1 / (1 - θ₁)) * γ ^ (t - 1 - k) := by
            refine mul_le_mul ?_ hpow_le (div_nonneg (pow_nonneg (sq_nonneg β) _)
              (pow_nonneg hθ_pos.le _)) (div_nonneg zero_le_one h1mθ_pos.le)
            exact div_le_div_of_nonneg_right h1mβ_sq h1mθ_pos.le
    calc
      (∑ k ∈ Finset.range t, (f k) ^ 2)
          ≤ ∑ k ∈ Finset.range t, (1 / (1 - θ₁)) * γ ^ (t - 1 - k) :=
            Finset.sum_le_sum hterm
      _ = (1 / (1 - θ₁)) * ∑ k ∈ Finset.range t, γ ^ (t - 1 - k) := by
            rw [← Finset.mul_sum]
      _ = (1 / (1 - θ₁)) * ∑ m ∈ Finset.range t, γ ^ m := by
            congr 1
            simpa using Finset.sum_range_reflect (fun k ↦ γ ^ k) t
      _ ≤ (1 / (1 - θ₁)) * (1 / (1 - γ)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_of_nonneg_of_lt_one hγ_nonneg hγ_lt1 t)
              (div_nonneg zero_le_one h1mθ_pos.le)
      _ = 1 / ((1 - γ) * (1 - θ₁)) := by
            field_simp [h1mθ_pos.ne', h1mγ_pos.ne']
  have hv_nonneg : 0 ≤ (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j := by
    have h0 : 0 ≤ ∑ k ∈ Finset.range t, (h k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg (h k)
    linarith
  calc
    (∑ k ∈ Finset.range t, f k * h k) ^ 2
        ≤ (∑ k ∈ Finset.range t, (f k) ^ 2) * ∑ k ∈ Finset.range t, (h k) ^ 2 := hcs
    _ ≤ (1 / ((1 - γ) * (1 - θ₁))) *
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).v i j :=
        mul_le_mul hsum_f hsum_h (Finset.sum_nonneg fun k _ ↦ sq_nonneg (h k))
          (div_nonneg zero_le_one (mul_pos h1mγ_pos h1mθ_pos).le)

/-- Coordinatewise magnitude bound on `adamDelta`:
`|Δ_t^(i, j)| ≤ |α| / √((1 - γ) * θ)` for all `t`, `i`, `j`. -/
theorem adamDelta_coord_abs_le {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ)) (t : ℕ) (i : Fin N) (j : Fin d) :
    |adamDelta x₁ α β θ eps T Q_s Q_w g t i j| ≤
      |α| / Real.sqrt ((1 - adamGamma β θ T) * θ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ_pos : 0 < adamThetaStep θ T := by
    rw [adamThetaStep_def]
    linarith
  have h1mθ_eq : 1 - adamThetaStep θ T = θ / (T : ℝ) := by
    rw [adamThetaStep_def]
    ring
  have hγ_lt1 : adamGamma β θ T < 1 := by
    rw [adamGamma_def, ← adamThetaStep_def, div_lt_one hθ_pos]
    exact hγ
  have h1mγ_pos : 0 < 1 - adamGamma β θ T := sub_pos.mpr hγ_lt1
  have hdenom_pos : 0 < (1 - adamGamma β θ T) * θ := mul_pos h1mγ_pos hθ0
  set st' := efficientAdamRun x₁ α β θ eps T Q_s Q_w g (t + 1)
  have hm_sq := adam_m_sq_le x₁ α β θ eps T Q_s Q_w g hT hβ0 hβ1 hθ0 heps hγ (t + 1) i j
  rw [h1mθ_eq] at hm_sq
  have hv_nonneg : 0 ≤ st'.v i j := by
    rw [efficientAdamRun_v_eq_add_sum]
    refine add_nonneg (mul_nonneg (pow_nonneg hθ_pos.le _) heps)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hθ_pos.le _) ?_)
        (sq_nonneg _))
    rw [h1mθ_eq]
    exact div_nonneg hθ0.le hT_pos.le
  rw [adamDelta_apply, adamAlphaStep_def]
  have hsq_le :
      |-(α / Real.sqrt T) * st'.m i j / Real.sqrt (st'.v i j)| ^ 2 ≤
        (|α| / Real.sqrt ((1 - adamGamma β θ T) * θ)) ^ 2 := by
    rw [sq_abs]
    have hrhs :
        (|α| / Real.sqrt ((1 - adamGamma β θ T) * θ)) ^ 2 =
          α ^ 2 / ((1 - adamGamma β θ T) * θ) := by
      rw [div_pow, Real.sq_sqrt hdenom_pos.le, sq_abs]
    rw [hrhs]
    rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
    · rw [← hv0]
      simp only [Real.sqrt_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact div_nonneg (sq_nonneg α) hdenom_pos.le
    · rw [div_pow, Real.sq_sqrt hv_pos.le, mul_pow, neg_sq, div_pow, Real.sq_sqrt hT_pos.le]
      have h1 : (st'.m i j) ^ 2 / st'.v i j ≤ (T : ℝ) / ((1 - adamGamma β θ T) * θ) := by
        rw [div_le_div_iff₀ hv_pos hdenom_pos]
        have h2 : (st'.m i j) ^ 2 * ((1 - adamGamma β θ T) * θ) ≤ (T : ℝ) * st'.v i j := by
          have hmul : (1 / ((1 - adamGamma β θ T) * (θ / (T : ℝ)))) * st'.v i j =
              ((T : ℝ) * st'.v i j) / ((1 - adamGamma β θ T) * θ) := by
            field_simp [h1mγ_pos.ne', hθ0.ne', hT_pos.ne']
          rw [hmul, le_div_iff₀ hdenom_pos] at hm_sq
          exact hm_sq
        linarith
      calc
        (α ^ 2 / (T : ℝ)) * (st'.m i j) ^ 2 / st'.v i j
            = (α ^ 2 / (T : ℝ)) * ((st'.m i j) ^ 2 / st'.v i j) := by ring
        _ ≤ (α ^ 2 / (T : ℝ)) * ((T : ℝ) / ((1 - adamGamma β θ T) * θ)) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg α) hT_pos.le)
        _ = α ^ 2 / ((1 - adamGamma β θ T) * θ) := by
            field_simp [hT_pos.ne']
  exact le_of_sq_le_sq hsq_le (div_nonneg (abs_nonneg α) (Real.sqrt_nonneg _))

/-- Squared Euclidean norm bound on `adamDelta`:
`‖Δ_t^(i)‖^2 ≤ d * α^2 / ((1 - γ) * θ)` for all `t` and `i`. -/
theorem adamDelta_norm_sq_le {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ)) (t : ℕ) (i : Fin N) :
    ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 ≤
      (d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ) := by
  have hθ_pos : 0 < adamThetaStep θ T := by
    rw [adamThetaStep_def]
    linarith
  have hγ_lt1 : adamGamma β θ T < 1 := by
    rw [adamGamma_def, ← adamThetaStep_def, div_lt_one hθ_pos]
    exact hγ
  have hdenom_nonneg : 0 ≤ (1 - adamGamma β θ T) * θ :=
    mul_nonneg (sub_pos.mpr hγ_lt1).le hθ0.le
  rw [norm_sq_eq_sum_sq]
  calc
    (∑ j : Fin d, (adamDelta x₁ α β θ eps T Q_s Q_w g t i j) ^ 2)
        ≤ ∑ _j : Fin d, α ^ 2 / ((1 - adamGamma β θ T) * θ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have habs := adamDelta_coord_abs_le x₁ α β θ eps T Q_s Q_w g
            hT hβ0 hβ1 hθ0 heps hγ t i j
          have hsq : (adamDelta x₁ α β θ eps T Q_s Q_w g t i j) ^ 2 ≤
              (|α| / Real.sqrt ((1 - adamGamma β θ T) * θ)) ^ 2 := by
            rw [← sq_abs (adamDelta x₁ α β θ eps T Q_s Q_w g t i j)]
            have hneg : -(|α| / Real.sqrt ((1 - adamGamma β θ T) * θ)) ≤
                |adamDelta x₁ α β θ eps T Q_s Q_w g t i j| := by
              linarith [abs_nonneg (adamDelta x₁ α β θ eps T Q_s Q_w g t i j)]
            exact sq_le_sq' hneg habs
          rw [div_pow, Real.sq_sqrt hdenom_nonneg, sq_abs] at hsq
          exact hsq
    _ = (d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private lemma integrable_adamDelta_norm {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (hg_meas : ∀ t i, Measurable (g t i))
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ)) (t : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖) volume ∧
      Integrable
        (fun ω ↦ ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖ ^ 2) volume := by
  have hm := measurable_adamDelta x₁ α β θ eps T hQs_meas hQw_meas g hg_meas t i
  let C2 : ℝ := (d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)
  let C1 : ℝ := Real.sqrt C2
  have hsq : ∀ ω, ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖ ^ 2 ≤ C2 :=
    fun ω ↦ adamDelta_norm_sq_le x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω)
      hT hβ0 hβ1 hθ0 heps hγ t i
  refine ⟨?_, ?_⟩
  · refine Integrable.of_bound hm.norm.aestronglyMeasurable C1 ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact Real.le_sqrt_of_sq_le (hsq ω)
  · refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable C2 ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq ω

private lemma integral_comb_sum_le {Ω : Type*} [MeasureSpace Ω] {N T : ℕ}
    {L : Ω → ℝ} {f₁ f₂ : Ω → ℕ → Fin N → ℝ} (c₁ c₂ : ℝ)
    (hL : Integrable L volume)
    (hf₁ : ∀ t i, Integrable (fun ω ↦ f₁ ω t i) volume)
    (hf₂ : ∀ t i, Integrable (fun ω ↦ f₂ ω t i) volume)
    (hpt : ∀ ω, L ω ≤
      c₁ * ∑ t ∈ Finset.range T, ∑ i : Fin N, f₁ ω t i +
      c₂ * ∑ t ∈ Finset.range T, ∑ i : Fin N, f₂ ω t i) :
    ∫ ω, L ω ∂volume ≤
      c₁ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∫ ω, f₁ ω t i ∂volume +
      c₂ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∫ ω, f₂ ω t i ∂volume := by
  have hint1 : Integrable (fun ω ↦ c₁ * ∑ t ∈ Finset.range T, ∑ i : Fin N, f₁ ω t i) volume :=
    (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun i _ ↦ hf₁ t i).const_mul c₁
  have hint2 : Integrable (fun ω ↦ c₂ * ∑ t ∈ Finset.range T, ∑ i : Fin N, f₂ ω t i) volume :=
    (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun i _ ↦ hf₂ t i).const_mul c₂
  have hmono := integral_mono hL (hint1.add hint2) hpt
  have heq :
      (∫ ω, (c₁ * ∑ t ∈ Finset.range T, ∑ i : Fin N, f₁ ω t i +
        c₂ * ∑ t ∈ Finset.range T, ∑ i : Fin N, f₂ ω t i) ∂volume) =
      c₁ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∫ ω, f₁ ω t i ∂volume +
      c₂ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∫ ω, f₂ ω t i ∂volume := by
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
    rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun i _ ↦ hf₁ t i]
    rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun i _ ↦ hf₂ t i]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun t _ ↦ integral_finsetSum _ fun i _ ↦ hf₁ t i
    · congr 1
      exact Finset.sum_congr rfl fun t _ ↦ integral_finsetSum _ fun i _ ↦ hf₂ t i
  exact le_trans hmono heq.le

/-! ### Lemma 2: Worker Error-Feedback Accumulator Bounds -/

/-- Pathwise bound on worker error feedback `‖e_t^(i)‖` under `(δ_w, δ_w')`-quantization along the
trajectory up to step `t`. -/
theorem eWorker_norm_le_of_quant {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {δ_w δ_w' : ℝ}
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w') (t : ℕ) (i : Fin N)
    (hQw : ∀ k < t,
      ‖(-adamDelta x₁ α β θ eps T Q_s Q_w g k i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).eWorker i) -
        Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g k i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).eWorker i)‖ ≤
        (1 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w g k i +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).eWorker i‖ + δ_w') :
    ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ ≤
      ∑ k ∈ Finset.range t, (1 - δ_w) ^ (t - k) *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g k i‖ + δ_w' / δ_w := by
  have hr0 : 0 ≤ 1 - δ_w := sub_nonneg.mpr hδw1
  refine unroll_error_rec (a := fun l ↦ ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker i‖)
    hδw0 hδw1 hδw' (by rw [efficientAdamRun_eWorker_zero, norm_zero]) t fun k hk ↦ ?_
  rw [efficientAdamRun_eWorker_succ, adamWorkerDelta_def]
  have h1 := hQw k hk
  have h2 :
      ‖-adamDelta x₁ α β θ eps T Q_s Q_w g k i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).eWorker i‖ ≤
        ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).eWorker i‖ +
          ‖adamDelta x₁ α β θ eps T Q_s Q_w g k i‖ := by
    calc
      ‖-adamDelta x₁ α β θ eps T Q_s Q_w g k i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).eWorker i‖
          ≤ ‖-adamDelta x₁ α β θ eps T Q_s Q_w g k i‖ +
              ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).eWorker i‖ := norm_add_le _ _
      _ = ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g k).eWorker i‖ +
            ‖adamDelta x₁ α β θ eps T Q_s Q_w g k i‖ := by rw [norm_neg, add_comm]
  linarith [mul_le_mul_of_nonneg_left h2 hr0]

/-- Pathwise worker error-feedback cross-sum bound under trajectory-restricted quantization. -/
theorem sum_eWorker_mul_delta_le_of_quant {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {δ_w δ_w' : ℝ}
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQw : ∀ t < T, ∀ i : Fin N,
      ‖(-adamDelta x₁ α β θ eps T Q_s Q_w g t i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i) -
        Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g t i +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i)‖ ≤
        (1 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w g t i +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ + δ_w') :
    ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N,
      ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t j‖ ≤
      ((1 - δ_w) / (δ_w * (N : ℝ))) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 +
      (δ_w' / (δ_w * (N : ℝ))) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ := by
  by_cases hN : N = 0
  · subst hN
    simp [div_zero]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hr0 : 0 ≤ 1 - δ_w := sub_nonneg.mpr hδw1
  have hr1 : 1 - δ_w < 1 := by linarith
  have h1mr : 1 - (1 - δ_w) = δ_w := by ring
  let Δ : ℕ → Fin N → ℝ := fun t i ↦ ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖
  have hpt :
      (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N,
          ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ * Δ t j) ≤
        (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range t,
            (1 - δ_w) ^ (t - k) * (Δ k i * Δ t j)) +
          ∑ t ∈ Finset.range T, ∑ _i : Fin N, ∑ j : Fin N, (δ_w' / δ_w) * Δ t j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := Finset.mem_range.mp ht
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hew := eWorker_norm_le_of_quant x₁ α β θ eps T Q_s Q_w g hδw0 hδw1 hδw' t i
      (fun k hk ↦ hQw k (lt_trans hk ht_lt) i)
    have hmul := mul_le_mul_of_nonneg_right hew
      (norm_nonneg (adamDelta x₁ α β θ eps T Q_s Q_w g t j))
    rw [add_mul, Finset.sum_mul] at hmul
    refine le_trans hmul (add_le_add ?_ le_rfl)
    refine Finset.sum_le_sum fun k _ ↦ ?_
    dsimp only [Δ]
    rw [mul_assoc]
  have hdouble := sum_pow_mul_norm_mul_norm_le N T hr0 hr1 Δ
  rw [h1mr] at hdouble
  have hlin :
      (∑ t ∈ Finset.range T, ∑ _i : Fin N, ∑ j : Fin N, (δ_w' / δ_w) * Δ t j) =
        (N : ℝ) * (δ_w' / δ_w) * ∑ t ∈ Finset.range T, ∑ i : Fin N, Δ t i := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    ring
  have hcomb :
      (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N,
          ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ * Δ t j) ≤
        (N : ℝ) * ((1 - δ_w) / δ_w) * ∑ t ∈ Finset.range T, ∑ i : Fin N, (Δ t i) ^ 2 +
          (N : ℝ) * (δ_w' / δ_w) * ∑ t ∈ Finset.range T, ∑ i : Fin N, Δ t i := by
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
  have hc1 : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ((1 - δ_w) / δ_w)) =
      (1 - δ_w) / (δ_w * (N : ℝ)) := by
    field_simp [hN_pos.ne', hδw0.ne']
  have hc2 : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (δ_w' / δ_w)) =
      δ_w' / (δ_w * (N : ℝ)) := by
    field_simp [hN_pos.ne', hδw0.ne']
  rw [mul_add, ← mul_assoc, hc1, ← mul_assoc, hc2] at hscaled
  exact hscaled

/-- Global pathwise worker error-feedback cross-sum bound. -/
theorem sum_eWorker_mul_delta_le {d N : ℕ} [NeZero d]
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {δ_w δ_w' : ℝ}
    (hQw : IsQuantizationMap Q_w δ_w δ_w') :
    ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N,
      ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker i‖ *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t j‖ ≤
      ((1 - δ_w) / (δ_w * (N : ℝ))) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 +
      (δ_w' / (δ_w * (N : ℝ))) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ :=
  sum_eWorker_mul_delta_le_of_quant x₁ α β θ eps T Q_s Q_w g
    hQw.1 hQw.delta_le_one_euclidean hQw.2.1 fun _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _)

/-- Expectation bound for the worker error-feedback cross-sum. -/
theorem expected_sum_eWorker_mul_delta_le {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ} [NeZero d]
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {δ_w δ_w' : ℝ}
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t i, Measurable (g t i))
    (hQw : IsQuantizationMap Q_w δ_w δ_w') :
    ∫ ω, ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N,
      ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eWorker i‖ *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t j‖ ∂volume ≤
      ((1 - δ_w) / (δ_w * (N : ℝ))) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ∫ ω, ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖ ^ 2 ∂volume +
      (δ_w' / (δ_w * (N : ℝ))) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ∫ ω, ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖ ∂volume := by
  let st : Ω → ℕ → EfficientAdamState d N :=
    fun ω t ↦ efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t
  let Δ : Ω → ℕ → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun ω t i ↦ adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i
  have hst_meas : ∀ t i, Measurable fun ω ↦ (st ω t).eWorker i := fun t ↦
    (measurable_efficientAdamState (constFiltration inferInstance)
      x₁ α β θ eps T hQs_meas hQw_meas g
      (fun k i' ↦ (hg_meas k i').stronglyMeasurable) t).2.2.1
  have hΔ_meas : ∀ t i, Measurable fun ω ↦ Δ ω t i := fun t i ↦
    measurable_adamDelta x₁ α β θ eps T hQs_meas hQw_meas g hg_meas t i
  let C2 : ℝ := (d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)
  let C1 : ℝ := Real.sqrt C2
  have hΔ_bound : ∀ t i ω, ‖Δ ω t i‖ ≤ C1 := fun t i ω ↦
    Real.le_sqrt_of_sq_le (adamDelta_norm_sq_le x₁ α β θ eps T Q_s Q_w
      (fun k i' ↦ g k i' ω) hT hβ0 hβ1 hθ0 heps hγ t i)
  have hC1_nonneg : 0 ≤ C1 := Real.sqrt_nonneg _
  have hew_bound : ∀ t ≤ T, ∀ i ω, ‖(st ω t).eWorker i‖ ≤ (T : ℝ) * C1 + δ_w' / δ_w := by
    intro t ht i ω
    have hew := eWorker_norm_le_of_quant x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω)
      hQw.1 hQw.delta_le_one_euclidean hQw.2.1 t i fun _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _)
    have hsum_le :
        (∑ k ∈ Finset.range t, (1 - δ_w) ^ (t - k) * ‖Δ ω k i‖) ≤ (t : ℝ) * C1 := by
      calc
        (∑ k ∈ Finset.range t, (1 - δ_w) ^ (t - k) * ‖Δ ω k i‖)
            ≤ ∑ _k ∈ Finset.range t, 1 * C1 := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul ?_ (hΔ_bound k i ω) (norm_nonneg _)
                zero_le_one
              exact pow_le_one₀ (sub_nonneg.mpr hQw.delta_le_one_euclidean) (by linarith [hQw.1])
        _ = (t : ℝ) * C1 := by
              simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have ht_le : (t : ℝ) ≤ T := Nat.cast_le.mpr ht
    nlinarith
  have hint_lhs :
      Integrable (fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N,
        ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖) volume := by
    have hm : Measurable fun ω ↦
        ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N,
          ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖ := by
      refine Measurable.const_mul (Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _
        fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ (hst_meas t i).norm.mul (hΔ_meas t j).norm) _
    let B : ℝ := ((N : ℝ) ^ 2)⁻¹ * ((T : ℝ) * ((N : ℝ) * ((N : ℝ) *
      (((T : ℝ) * C1 + δ_w' / δ_w) * C1))))
    refine Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N,
        ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖ :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun t _ ↦
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [Real.norm_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
    have hbd_nn : 0 ≤ (T : ℝ) * C1 + δ_w' / δ_w :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg T) hC1_nonneg) (div_nonneg hQw.2.1 hQw.1.le)
    calc
      (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ j : Fin N, ‖(st ω t).eWorker i‖ * ‖Δ ω t j‖)
          ≤ ∑ _t ∈ Finset.range T, ∑ _i : Fin N, ∑ _j : Fin N,
              ((T : ℝ) * C1 + δ_w' / δ_w) * C1 :=
            Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ mul_le_mul
                (hew_bound t (Finset.mem_range.mp ht).le i ω) (hΔ_bound t j ω)
                (norm_nonneg _) hbd_nn
      _ = (T : ℝ) * ((N : ℝ) * ((N : ℝ) * (((T : ℝ) * C1 + δ_w' / δ_w) * C1))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
              nsmul_eq_mul]
  have hint := fun t i ↦ integrable_adamDelta_norm x₁ α β θ eps T hQs_meas hQw_meas g hg_meas
    hT hβ0 hβ1 hθ0 heps hγ t i
  exact integral_comb_sum_le ((1 - δ_w) / (δ_w * (N : ℝ))) (δ_w' / (δ_w * (N : ℝ))) hint_lhs
    (fun t i ↦ (hint t i).2) (fun t i ↦ (hint t i).1)
    (fun ω ↦ sum_eWorker_mul_delta_le x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) hQw)

/-! ### Lemma 3: Server Error-Feedback Accumulator Bounds -/

/-- Pathwise bound on server error feedback `‖e_t‖` under trajectory-restricted two-way
quantization. -/
theorem eServer_norm_le_of_quant {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {δ_s δ_s' δ_w δ_w' : ℝ}
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w') (t : ℕ)
    (hQs : ∀ l < t,
      ‖(adamServerAvg x₁ α β θ eps T Q_s Q_w g l +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eServer) -
        Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w g l +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eServer)‖ ≤
        (1 - δ_s) *
          ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g l +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eServer‖ + δ_s')
    (hQw_err : ∀ l < t, ∀ j : Fin N,
      ‖(-adamDelta x₁ α β θ eps T Q_s Q_w g l j +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker j) -
        Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g l j +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker j)‖ ≤
        (1 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w g l j +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker j‖ + δ_w')
    (hQw_norm : ∀ l < t, ∀ j : Fin N,
      ‖Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g l j +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker j)‖ ≤
        (2 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w g l j +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g l).eWorker j‖) :
    ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ ≤
      ((2 - δ_w) / (N : ℝ)) * ∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
        ∑ j : Fin N, ‖adamDelta x₁ α β θ eps T Q_s Q_w g l j‖ +
      ((2 - δ_w) / (N : ℝ)) * ∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
        ∑ j : Fin N, ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) *
          ‖adamDelta x₁ α β θ eps T Q_s Q_w g k j‖ +
      (δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w)) := by
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g
  let Δ := adamDelta x₁ α β θ eps T Q_s Q_w g
  have h1ms0 : 0 ≤ 1 - δ_s := sub_nonneg.mpr hδs1
  have h2mw0 : 0 ≤ 2 - δ_w := by linarith
  let d_fn : ℕ → ℝ := fun l ↦
    ((2 - δ_w) / (N : ℝ)) * ∑ j : Fin N,
      (‖Δ l j‖ + ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) * ‖Δ k j‖)
  let c : ℝ := δ_s' + (1 - δ_s) * (2 - δ_w) * (δ_w' / δ_w)
  have hc0 : 0 ≤ c := by positivity
  have hunroll := unroll_error_rec (a := fun l ↦ ‖(st l).eServer‖) (d := d_fn)
    hδs0 hδs1 hc0 (by simp [st]) t
    (fun l hl ↦ by
      rw [efficientAdamRun_eServer_succ, adamServerBroadcast_def]
      have hs1 := hQs l hl
      have hs2 :
          ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g l + (st l).eServer‖ ≤
            ‖(st l).eServer‖ + ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g l‖ := by
        rw [add_comm]
        exact norm_add_le _ _
      have havg : ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g l‖ ≤
          d_fn l + (2 - δ_w) * (δ_w' / δ_w) := by
        rw [adamServerAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        have hsum_w :
            ‖∑ j : Fin N, adamWorkerDelta x₁ α β θ eps T Q_s Q_w g l j‖ ≤
              (2 - δ_w) * ∑ j : Fin N,
                (‖Δ l j‖ + ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) * ‖Δ k j‖ + δ_w' / δ_w) := by
          calc
            ‖∑ j : Fin N, adamWorkerDelta x₁ α β θ eps T Q_s Q_w g l j‖
                ≤ ∑ j : Fin N, ‖adamWorkerDelta x₁ α β θ eps T Q_s Q_w g l j‖ :=
                  norm_sum_le _ _
            _ ≤ ∑ j : Fin N, (2 - δ_w) * ‖-Δ l j + (st l).eWorker j‖ := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  rw [adamWorkerDelta_def]
                  exact hQw_norm l hl j
            _ = (2 - δ_w) * ∑ j : Fin N, ‖-Δ l j + (st l).eWorker j‖ := by
                  rw [← Finset.mul_sum]
            _ ≤ (2 - δ_w) * ∑ j : Fin N,
                  (‖Δ l j‖ + ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) * ‖Δ k j‖ + δ_w' / δ_w) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) h2mw0
                  have htri : ‖-Δ l j + (st l).eWorker j‖ ≤ ‖Δ l j‖ + ‖(st l).eWorker j‖ := by
                    calc
                      ‖-Δ l j + (st l).eWorker j‖ ≤ ‖-Δ l j‖ + ‖(st l).eWorker j‖ :=
                        norm_add_le _ _
                      _ = ‖Δ l j‖ + ‖(st l).eWorker j‖ := by rw [norm_neg]
                  have hew := eWorker_norm_le_of_quant x₁ α β θ eps T Q_s Q_w g
                    hδw0 hδw1 hδw' l j (fun k hk ↦ hQw_err k (lt_trans hk hl) j)
                  linarith
        have hmul_inv := mul_le_mul_of_nonneg_left hsum_w (inv_nonneg.mpr (Nat.cast_nonneg N))
        have hsplit :
            (N : ℝ)⁻¹ * ((2 - δ_w) * ∑ j : Fin N,
              (‖Δ l j‖ + ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) * ‖Δ k j‖ + δ_w' / δ_w)) =
            d_fn l + ((N : ℝ)⁻¹ * (N : ℝ)) * ((2 - δ_w) * (δ_w' / δ_w)) := by
          dsimp only [d_fn]
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        have hinv_le : ((N : ℝ)⁻¹ * (N : ℝ)) * ((2 - δ_w) * (δ_w' / δ_w)) ≤
            (2 - δ_w) * (δ_w' / δ_w) := by
          rcases eq_or_ne N 0 with rfl | hN
          · simp only [CharP.cast_eq_zero, inv_zero, mul_zero, zero_mul]
            exact mul_nonneg h2mw0 (div_nonneg hδw' hδw0.le)
          · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
            rw [inv_mul_cancel₀ hN_ne, one_mul]
        linarith
      have hmul := mul_le_mul_of_nonneg_left (le_trans hs2 (add_le_add_right havg _)) h1ms0
      dsimp only [c]
      linarith)
  have hsum_split :
      (∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) * d_fn l) =
        ((2 - δ_w) / (N : ℝ)) * ∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
          ∑ j : Fin N, ‖Δ l j‖ +
        ((2 - δ_w) / (N : ℝ)) * ∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
          ∑ j : Fin N, ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) * ‖Δ k j‖ := by
    dsimp only [d_fn]
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  have hc_div : c / δ_s = δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w) := by
    dsimp only [c]
    field_simp [hδs0.ne', hδw0.ne']
  rw [hsum_split, hc_div] at hunroll
  exact hunroll

/-- Pathwise server error-feedback cross-sum bound under trajectory-restricted two-way
quantization. -/
theorem sum_eServer_mul_delta_le_of_quant {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d))
    (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {δ_s δ_s' δ_w δ_w' : ℝ}
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs : ∀ t < T,
      ‖(adamServerAvg x₁ α β θ eps T Q_s Q_w g t +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer) -
        Q_s (adamServerAvg x₁ α β θ eps T Q_s Q_w g t +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer)‖ ≤
        (1 - δ_s) *
          ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g t +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ + δ_s')
    (hQw_err : ∀ t < T, ∀ j : Fin N,
      ‖(-adamDelta x₁ α β θ eps T Q_s Q_w g t j +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker j) -
        Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g t j +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker j)‖ ≤
        (1 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w g t j +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker j‖ + δ_w')
    (hQw_norm : ∀ t < T, ∀ j : Fin N,
      ‖Q_w (-adamDelta x₁ α β θ eps T Q_s Q_w g t j +
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker j)‖ ≤
        (2 - δ_w) *
          ‖-adamDelta x₁ α β θ eps T Q_s Q_w g t j +
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eWorker j‖) :
    (N : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N,
      ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ≤
      ((2 - δ_w) * (1 - δ_s) / ((N : ℝ) * δ_s * δ_w)) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 +
      (N : ℝ)⁻¹ * (δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w)) *
        ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ := by
  by_cases hN : N = 0
  · subst hN
    simp [div_zero]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hrs0 : 0 ≤ 1 - δ_s := sub_nonneg.mpr hδs1
  have hrs1 : 1 - δ_s < 1 := by linarith
  have hrw0 : 0 ≤ 1 - δ_w := sub_nonneg.mpr hδw1
  have hrw1 : 1 - δ_w < 1 := by linarith
  have h1mrs : 1 - (1 - δ_s) = δ_s := by ring
  have h1mrw : 1 - (1 - δ_w) = δ_w := by ring
  have h2mw0 : 0 ≤ 2 - δ_w := by linarith
  let Δ : ℕ → Fin N → ℝ := fun t i ↦ ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖
  let K : ℝ := δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w)
  have hpt :
      (∑ t ∈ Finset.range T, ∑ i : Fin N,
          ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ * Δ t i) ≤
        ((2 - δ_w) / (N : ℝ)) *
          (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
            (1 - δ_s) ^ (t - l) * (Δ l j * Δ t i)) +
        ((2 - δ_w) / (N : ℝ)) *
          (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
            ∑ k ∈ Finset.range l,
              (1 - δ_s) ^ (t - l) * (1 - δ_w) ^ (l - k) * (Δ k j * Δ t i)) +
        K * ∑ t ∈ Finset.range T, ∑ i : Fin N, Δ t i := by
    have h1 :
        (∑ t ∈ Finset.range T, ∑ i : Fin N,
            ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ * Δ t i) ≤
          ∑ t ∈ Finset.range T, ∑ i : Fin N,
            (((2 - δ_w) / (N : ℝ)) *
              (∑ l ∈ Finset.range t, ∑ j : Fin N, (1 - δ_s) ^ (t - l) * (Δ l j * Δ t i)) +
            ((2 - δ_w) / (N : ℝ)) *
              (∑ l ∈ Finset.range t, ∑ j : Fin N, ∑ k ∈ Finset.range l,
                (1 - δ_s) ^ (t - l) * (1 - δ_w) ^ (l - k) * (Δ k j * Δ t i)) +
            K * Δ t i) := by
      refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦ ?_
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hes := eServer_norm_le_of_quant x₁ α β θ eps T Q_s Q_w g
        hδs0 hδs1 hδs' hδw0 hδw1 hδw' t
        (fun l hl ↦ hQs l (lt_trans hl ht_lt))
        (fun l hl j ↦ hQw_err l (lt_trans hl ht_lt) j)
        (fun l hl j ↦ hQw_norm l (lt_trans hl ht_lt) j)
      have hmul := mul_le_mul_of_nonneg_right hes
        (norm_nonneg (adamDelta x₁ α β θ eps T Q_s Q_w g t i))
      refine le_trans hmul ?_
      dsimp only [Δ, K]
      simp only [add_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact le_rfl
    have hpull2 : ∀ c (f : ℕ → Fin N → ℝ),
        (∑ t ∈ Finset.range T, ∑ i : Fin N, c * f t i) =
          c * ∑ t ∈ Finset.range T, ∑ i : Fin N, f t i := fun c f ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib] at h1
    rw [hpull2 ((2 - δ_w) / (N : ℝ)), hpull2 ((2 - δ_w) / (N : ℝ)), hpull2 K] at h1
    exact h1
  have ht1 :
      (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
          (1 - δ_s) ^ (t - l) * (Δ l j * Δ t i)) ≤
        (N : ℝ) * ((1 - δ_s) / δ_s) * ∑ t ∈ Finset.range T, ∑ i : Fin N, (Δ t i) ^ 2 := by
    have hswap :
        (∑ t ∈ Finset.range T, ∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
            (1 - δ_s) ^ (t - l) * (Δ l j * Δ t i)) =
          ∑ t ∈ Finset.range T, ∑ j : Fin N, ∑ i : Fin N, ∑ l ∈ Finset.range t,
            (1 - δ_s) ^ (t - l) * (Δ l j * Δ t i) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h1 :
          (∑ i : Fin N, ∑ l ∈ Finset.range t, ∑ j : Fin N,
              (1 - δ_s) ^ (t - l) * (Δ l j * Δ t i)) =
            ∑ i : Fin N, ∑ j : Fin N, ∑ l ∈ Finset.range t,
              (1 - δ_s) ^ (t - l) * (Δ l j * Δ t i) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [h1]
      exact Finset.sum_comm
    rw [hswap]
    have hle := sum_pow_mul_norm_mul_norm_le N T hrs0 hrs1 Δ
    rwa [h1mrs] at hle
  have ht2 := sum_pow_mul_pow_mul_norm_le N T hrs0 hrs1 hrw0 hrw1 Δ
  rw [h1mrs, h1mrw] at ht2
  have hcomb :
      (∑ t ∈ Finset.range T, ∑ i : Fin N,
          ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ * Δ t i) ≤
        ((2 - δ_w) / (N : ℝ)) *
          ((N : ℝ) * ((1 - δ_s) / δ_s) * ∑ t ∈ Finset.range T, ∑ i : Fin N, (Δ t i) ^ 2) +
        ((2 - δ_w) / (N : ℝ)) *
          ((N : ℝ) * ((1 - δ_s) / δ_s) * ((1 - δ_w) / δ_w) *
            ∑ t ∈ Finset.range T, ∑ i : Fin N, (Δ t i) ^ 2) +
        K * ∑ t ∈ Finset.range T, ∑ i : Fin N, Δ t i := by
    have ha := mul_le_mul_of_nonneg_left ht1 (div_nonneg h2mw0 hN_pos.le)
    have hb := mul_le_mul_of_nonneg_left ht2 (div_nonneg h2mw0 hN_pos.le)
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hN_pos.le)
  have hcoeff :
      (N : ℝ)⁻¹ * (((2 - δ_w) / (N : ℝ)) * ((N : ℝ) * ((1 - δ_s) / δ_s))) +
        (N : ℝ)⁻¹ * (((2 - δ_w) / (N : ℝ)) * ((N : ℝ) * ((1 - δ_s) / δ_s) * ((1 - δ_w) / δ_w))) =
      (2 - δ_w) * (1 - δ_s) / ((N : ℝ) * δ_s * δ_w) := by
    field_simp [hN_pos.ne', hδs0.ne', hδw0.ne']
    ring
  calc
    (N : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ * Δ t i
        ≤ (N : ℝ)⁻¹ *
            (((2 - δ_w) / (N : ℝ)) *
              ((N : ℝ) * ((1 - δ_s) / δ_s) * ∑ t ∈ Finset.range T, ∑ i : Fin N, (Δ t i) ^ 2) +
            ((2 - δ_w) / (N : ℝ)) *
              ((N : ℝ) * ((1 - δ_s) / δ_s) * ((1 - δ_w) / δ_w) *
                ∑ t ∈ Finset.range T, ∑ i : Fin N, (Δ t i) ^ 2) +
            K * ∑ t ∈ Finset.range T, ∑ i : Fin N, Δ t i) := hscaled
    _ = ((2 - δ_w) * (1 - δ_s) / ((N : ℝ) * δ_s * δ_w)) *
          ∑ t ∈ Finset.range T, ∑ i : Fin N, (Δ t i) ^ 2 +
        (N : ℝ)⁻¹ * K * ∑ t ∈ Finset.range T, ∑ i : Fin N, Δ t i := by
          rw [← hcoeff]
          ring

/-- Global pathwise server error-feedback cross-sum bound. -/
theorem sum_eServer_mul_delta_le {d N : ℕ} [NeZero d]
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {δ_s δ_s' δ_w δ_w' : ℝ}
    (hQs : IsQuantizationMap Q_s δ_s δ_s') (hQw : IsQuantizationMap Q_w δ_w δ_w') :
    (N : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N,
      ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w g t).eServer‖ *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ≤
      ((2 - δ_w) * (1 - δ_s) / ((N : ℝ) * δ_s * δ_w)) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ ^ 2 +
      (N : ℝ)⁻¹ * (δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w)) *
        ∑ t ∈ Finset.range T, ∑ i : Fin N, ‖adamDelta x₁ α β θ eps T Q_s Q_w g t i‖ :=
  sum_eServer_mul_delta_le_of_quant x₁ α β θ eps T Q_s Q_w g
    hQs.1 hQs.delta_le_one_euclidean hQs.2.1
    hQw.1 hQw.delta_le_one_euclidean hQw.2.1
    (fun _ _ ↦ hQs.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _))
    (fun _ _ _ ↦ hQw.2.2.2 _ (Set.mem_univ _))

/-- Expectation bound for the server error-feedback cross-sum. -/
theorem expected_sum_eServer_mul_delta_le {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {d N : ℕ} [NeZero d] [NeZero N]
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {δ_s δ_s' δ_w δ_w' : ℝ}
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 ≤ eps)
    (hγ : β < 1 - θ / (T : ℝ))
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ t i, Measurable (g t i))
    (hQs : IsQuantizationMap Q_s δ_s δ_s') (hQw : IsQuantizationMap Q_w δ_w δ_w') :
    ∫ ω, (N : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N,
      ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).eServer‖ *
        ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖ ∂volume ≤
      ((2 - δ_w) * (1 - δ_s) / ((N : ℝ) * δ_s * δ_w)) * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ∫ ω, ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖ ^ 2 ∂volume +
      (N : ℝ)⁻¹ * (δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w)) *
        ∑ t ∈ Finset.range T, ∑ i : Fin N,
          ∫ ω, ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i‖ ∂volume := by
  let st : Ω → ℕ → EfficientAdamState d N :=
    fun ω t ↦ efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t
  let Δ : Ω → ℕ → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun ω t i ↦ adamDelta x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t i
  have hst_meas : ∀ t, Measurable fun ω ↦ (st ω t).eServer := fun t ↦
    (measurable_efficientAdamState (constFiltration inferInstance)
      x₁ α β θ eps T hQs_meas hQw_meas g
      (fun k i' ↦ (hg_meas k i').stronglyMeasurable) t).2.1
  have hΔ_meas : ∀ t i, Measurable fun ω ↦ Δ ω t i := fun t i ↦
    measurable_adamDelta x₁ α β θ eps T hQs_meas hQw_meas g hg_meas t i
  let C2 : ℝ := (d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)
  let C1 : ℝ := Real.sqrt C2
  have hΔ_bound : ∀ t i ω, ‖Δ ω t i‖ ≤ C1 := fun t i ω ↦
    Real.le_sqrt_of_sq_le (adamDelta_norm_sq_le x₁ α β θ eps T Q_s Q_w
      (fun k i' ↦ g k i' ω) hT hβ0 hβ1 hθ0 heps hγ t i)
  have hC1_nonneg : 0 ≤ C1 := Real.sqrt_nonneg _
  have h2mw0 : 0 ≤ 2 - δ_w := by linarith [hQw.delta_le_one_euclidean]
  have h1ms0 : 0 ≤ 1 - δ_s := sub_nonneg.mpr hQs.delta_le_one_euclidean
  have hrw0 : 0 ≤ 1 - δ_w := sub_nonneg.mpr hQw.delta_le_one_euclidean
  let B_eS : ℝ :=
    (2 - δ_w) * (T : ℝ) * C1 + (2 - δ_w) * (T : ℝ) * ((T : ℝ) * C1) +
      (δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w))
  have hes_bound : ∀ t ≤ T, ∀ ω, ‖(st ω t).eServer‖ ≤ B_eS := by
    intro t ht ω
    have hes := eServer_norm_le_of_quant x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω)
      hQs.1 hQs.delta_le_one_euclidean hQs.2.1
      hQw.1 hQw.delta_le_one_euclidean hQw.2.1 t
      (fun _ _ ↦ hQs.2.2.1 _ (Set.mem_univ _))
      (fun _ _ _ ↦ hQw.2.2.1 _ (Set.mem_univ _))
      (fun _ _ _ ↦ hQw.2.2.2 _ (Set.mem_univ _))
    have ht_le : (t : ℝ) ≤ T := Nat.cast_le.mpr ht
    have hinvN : ((2 - δ_w) / (N : ℝ)) * (N : ℝ) ≤ 2 - δ_w := by
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
    have hsum1 :
        ((2 - δ_w) / (N : ℝ)) * ∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
          ∑ j : Fin N, ‖Δ ω l j‖ ≤ (2 - δ_w) * (T : ℝ) * C1 := by
      have hle1 :
          (∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) * ∑ j : Fin N, ‖Δ ω l j‖) ≤
            (t : ℝ) * ((N : ℝ) * C1) := by
        calc
          (∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) * ∑ j : Fin N, ‖Δ ω l j‖)
              ≤ ∑ _l ∈ Finset.range t, 1 * ∑ _j : Fin N, C1 :=
                Finset.sum_le_sum fun l _ ↦ mul_le_mul
                  (pow_le_one₀ h1ms0 (by linarith [hQs.1]))
                  (Finset.sum_le_sum fun j _ ↦ hΔ_bound l j ω)
                  (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) zero_le_one
          _ = (t : ℝ) * ((N : ℝ) * C1) := by
                simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  Finset.card_range, nsmul_eq_mul]
      calc
        ((2 - δ_w) / (N : ℝ)) * ∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
            ∑ j : Fin N, ‖Δ ω l j‖
            ≤ ((2 - δ_w) / (N : ℝ)) * ((t : ℝ) * ((N : ℝ) * C1)) :=
              mul_le_mul_of_nonneg_left hle1 (div_nonneg h2mw0 (Nat.cast_nonneg N))
        _ = (((2 - δ_w) / (N : ℝ)) * (N : ℝ)) * (t : ℝ) * C1 := by ring
        _ ≤ (2 - δ_w) * (t : ℝ) * C1 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hinvN (Nat.cast_nonneg t)) hC1_nonneg
        _ ≤ (2 - δ_w) * (T : ℝ) * C1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le h2mw0) hC1_nonneg
    have hsum2 :
        ((2 - δ_w) / (N : ℝ)) * ∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
          ∑ j : Fin N, ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) * ‖Δ ω k j‖ ≤
          (2 - δ_w) * (T : ℝ) * ((T : ℝ) * C1) := by
      have hle2 :
          (∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
              ∑ j : Fin N, ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) * ‖Δ ω k j‖) ≤
            (t : ℝ) * ((N : ℝ) * ((t : ℝ) * C1)) := by
        calc
          (∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
              ∑ j : Fin N, ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) * ‖Δ ω k j‖)
              ≤ ∑ l ∈ Finset.range t, 1 * ∑ _j : Fin N, ∑ _k ∈ Finset.range l, 1 * C1 :=
                Finset.sum_le_sum fun l _ ↦ mul_le_mul
                  (pow_le_one₀ h1ms0 (by linarith [hQs.1]))
                  (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
                    mul_le_mul (pow_le_one₀ hrw0 (by linarith [hQw.1])) (hΔ_bound k j ω)
                      (norm_nonneg _) zero_le_one)
                  (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
                    mul_nonneg (pow_nonneg hrw0 _) (norm_nonneg _)) zero_le_one
          _ ≤ (t : ℝ) * ((N : ℝ) * ((t : ℝ) * C1)) := by
                simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  Finset.card_range, nsmul_eq_mul]
                have hle_sum :
                    (∑ x ∈ Finset.range t, (N : ℝ) * ((x : ℝ) * C1)) ≤
                      (Finset.range t).card • ((N : ℝ) * ((t : ℝ) * C1)) :=
                  Finset.sum_le_card_nsmul _ _ _ fun l hl ↦
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                      (Nat.cast_le.mpr (Finset.mem_range.mp hl).le) hC1_nonneg)
                      (Nat.cast_nonneg N)
                simpa [Finset.card_range, nsmul_eq_mul] using hle_sum
      calc
        ((2 - δ_w) / (N : ℝ)) * ∑ l ∈ Finset.range t, (1 - δ_s) ^ (t - l) *
            ∑ j : Fin N, ∑ k ∈ Finset.range l, (1 - δ_w) ^ (l - k) * ‖Δ ω k j‖
            ≤ ((2 - δ_w) / (N : ℝ)) * ((t : ℝ) * ((N : ℝ) * ((t : ℝ) * C1))) :=
              mul_le_mul_of_nonneg_left hle2 (div_nonneg h2mw0 (Nat.cast_nonneg N))
        _ = (((2 - δ_w) / (N : ℝ)) * (N : ℝ)) * (t : ℝ) * ((t : ℝ) * C1) := by ring
        _ ≤ (2 - δ_w) * (t : ℝ) * ((t : ℝ) * C1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hinvN (Nat.cast_nonneg t))
                (mul_nonneg (Nat.cast_nonneg t) hC1_nonneg)
        _ ≤ (2 - δ_w) * (T : ℝ) * ((T : ℝ) * C1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht_le h2mw0)
                (mul_le_mul_of_nonneg_right ht_le hC1_nonneg)
                (mul_nonneg (Nat.cast_nonneg t) hC1_nonneg) (mul_nonneg h2mw0 (Nat.cast_nonneg T))
    linarith
  have hint_lhs :
      Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖(st ω t).eServer‖ * ‖Δ ω t i‖) volume := by
    have hm : Measurable fun ω ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖(st ω t).eServer‖ * ‖Δ ω t i‖ :=
      Measurable.const_mul (Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun i _ ↦
        (hst_meas t).norm.mul (hΔ_meas t i).norm) _
    let B : ℝ := (N : ℝ)⁻¹ * ((T : ℝ) * ((N : ℝ) * (B_eS * C1)))
    refine Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin N,
        ‖(st ω t).eServer‖ * ‖Δ ω t i‖ :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun t _ ↦
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [Real.norm_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    have hB_eS : 0 ≤ B_eS := by
      have h1 : 0 ≤ δ_s' / δ_s := div_nonneg hQs.2.1 hQs.1.le
      have h2 : 0 ≤ (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w) :=
        div_nonneg (mul_nonneg (mul_nonneg h2mw0 h1ms0) hQw.2.1) (mul_pos hQs.1 hQw.1).le
      dsimp only [B_eS]
      positivity
    calc
      (∑ t ∈ Finset.range T, ∑ i : Fin N, ‖(st ω t).eServer‖ * ‖Δ ω t i‖)
          ≤ ∑ _t ∈ Finset.range T, ∑ _i : Fin N, B_eS * C1 :=
            Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦
              mul_le_mul (hes_bound t (Finset.mem_range.mp ht).le ω) (hΔ_bound t i ω)
                (norm_nonneg _) hB_eS
      _ = (T : ℝ) * ((N : ℝ) * (B_eS * C1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
              nsmul_eq_mul]
  have hint := fun t i ↦ integrable_adamDelta_norm x₁ α β θ eps T hQs_meas hQw_meas g hg_meas
    hT hβ0 hβ1 hθ0 heps hγ t i
  exact integral_comb_sum_le ((2 - δ_w) * (1 - δ_s) / ((N : ℝ) * δ_s * δ_w))
    ((N : ℝ)⁻¹ * (δ_s' / δ_s + (2 - δ_w) * (1 - δ_s) * δ_w' / (δ_s * δ_w))) hint_lhs
    (fun t i ↦ (hint t i).2) (fun t i ↦ (hint t i).1)
    (fun ω ↦ sum_eServer_mul_delta_le x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) hQs hQw)

end Papers.arxiv_2205_14473

