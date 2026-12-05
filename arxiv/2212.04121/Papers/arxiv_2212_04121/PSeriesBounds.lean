module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antal Joós, "Perfect packing of squares",
   arXiv:2212.04121, https://arxiv.org/abs/2212.04121. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic p-Series, Zeta, and Numerical Bounds

Analytic bounds on `p`-series, the real Riemann zeta function, integral-comparison inequalities
from the Mean Value Theorem, and explicit numerical estimates used in square packing for
`t ∈ [Real.logb 3 2, 2 / 3]`.

## Main declarations

* `Papers.arxiv_2212_04121.squareSide`: side length `n ^ (-t)` of the `n`-th square, with
  `squareSide_def`, `squareSide_apply`, `squareSide_pos`, `squareSide_antitoneOn`, `squareSide_sq`.
* `Papers.arxiv_2212_04121.realZeta`: real-argument Riemann zeta `(riemannZeta (s : ℂ)).re`,
  with `realZeta_def`, `realZeta_eq_tsum`, `realZeta_eq_tsum_succ`, `summable_nat_rpow_neg`,
  `realZeta_antitoneOn`, `realZeta_two_mul_pos`, `tsum_sq_squareSide_eq`,
  `summable_tail_rpow_neg`, `sum_Icc_add_tail_eq_realZeta`.
* `Papers.arxiv_2212_04121.lemma3_eq1`, `Papers.arxiv_2212_04121.lemma3_eq2`,
  `Papers.arxiv_2212_04121.lemma3_eq2_lower`,
  `Papers.arxiv_2212_04121.lemma3_eq2_upper_ennreal`:
  Mean Value Theorem sum-comparison bounds.
* `Papers.arxiv_2212_04121.tail_rpow_ge_of_one_le`,
  `Papers.arxiv_2212_04121.tail_rpow_lt_of_two_le`: infinite tail estimates.
* `Papers.arxiv_2212_04121.logb_three_two_gt`, `Papers.arxiv_2212_04121.logb_three_two_gt_half`,
  `Papers.arxiv_2212_04121.logb_three_two_lt_two_thirds`,
  `Papers.arxiv_2212_04121.two_pow_neg_gt_one_sub`,
  `Papers.arxiv_2212_04121.three_pow_neg_le_one_sub`,
  `Papers.arxiv_2212_04121.realZeta_two_mul_upper`,
  `Papers.arxiv_2212_04121.realZeta_sub_three_gt_one`,
  `Papers.arxiv_2212_04121.height_bound_interval`: numerical estimates on `[log_3 2, 2/3]`.
-/

public section

namespace Papers.arxiv_2212_04121

open scoped ENNReal

/-! ### Square side lengths -/

/-- The side length `n ^ (-t)` of the `n`-th square. -/
@[expose] noncomputable def squareSide (t : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-t)

/-- Unfolding lemma for `squareSide`. -/
theorem squareSide_def (t : ℝ) (n : ℕ) : squareSide t n = (n : ℝ) ^ (-t) := rfl

/-- Simplification lemma for `squareSide`. -/
@[simp]
theorem squareSide_apply (t : ℝ) (n : ℕ) : squareSide t n = (n : ℝ) ^ (-t) := rfl

/-- For `n > 0`, the square side length `n ^ (-t)` is positive. -/
theorem squareSide_pos (t : ℝ) (n : ℕ) (hn : 0 < n) : 0 < squareSide t n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-t)

/-- For `0 ≤ t`, `squareSide t` is antitone on `{n : ℕ | 1 ≤ n}`. -/
theorem squareSide_antitoneOn (t : ℝ) (ht : 0 ≤ t) : AntitoneOn (squareSide t) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr (zero_lt_one.trans_le ha)
  exact Real.rpow_le_rpow_of_nonpos ha0 (Nat.cast_le.mpr hab) (neg_nonpos.mpr ht)

/-- The area `(squareSide t n) ^ 2` equals `(n : ℝ) ^ (-2 * t)`. -/
theorem squareSide_sq (t : ℝ) (n : ℕ) : (squareSide t n) ^ 2 = (n : ℝ) ^ (-2 * t) := by
  rw [squareSide_apply, ← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg n)]
  ring_nf

/-! ### Real Riemann zeta function and tail sums -/

/-- The Riemann zeta function restricted to real arguments. -/
@[expose] noncomputable def realZeta (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

/-- Unfolding lemma for `realZeta`. -/
theorem realZeta_def (s : ℝ) : realZeta s = (riemannZeta (s : ℂ)).re := rfl

/-- Summability of `n ↦ (n : ℝ) ^ (-s)` for `1 < s`. -/
theorem summable_nat_rpow_neg (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s)) :=
  Real.summable_nat_rpow.mpr (neg_lt_neg hs)

/-- Series representation of `realZeta s` over `ℕ` for `1 < s`. -/
theorem realZeta_eq_tsum (s : ℝ) (hs : 1 < s) : realZeta s = ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hz := zeta_eq_tsum_one_div_nat_cpow hs'
  have hterm (n : ℕ) : 1 / (n : ℂ) ^ (s : ℂ) = (((n : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [realZeta_def, hz]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Series representation of `realZeta s` starting at `n = 1` for `1 < s`. -/
theorem realZeta_eq_tsum_succ (s : ℝ) (hs : 1 < s) :
    realZeta s = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  rw [realZeta_eq_tsum s hs, (summable_nat_rpow_neg s hs).tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  rw [h0, zero_add]

/-- `realZeta` is antitone on `(1, ∞)`. -/
theorem realZeta_antitoneOn : AntitoneOn realZeta (Set.Ioi 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [realZeta_eq_tsum_succ s₁ hs₁, realZeta_eq_tsum_succ s₂ hs₂]
  have hs1' : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-s₁)) := by
    simpa [add_comm] using (summable_nat_add_iff 1).mpr (summable_nat_rpow_neg s₁ hs₁)
  have hs2' : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-s₂)) := by
    simpa [add_comm] using (summable_nat_add_iff 1).mpr (summable_nat_rpow_neg s₂ hs₂)
  refine hs2'.tsum_le_tsum (fun n ↦ ?_) hs1'
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) (neg_le_neg hle)

/-- `realZeta (2 * t)` is positive for `1 / 2 < t`. -/
theorem realZeta_two_mul_pos (t : ℝ) (ht : 1 / 2 < t) : 0 < realZeta (2 * t) := by
  have hs : 1 < 2 * t := by linarith
  rw [realZeta_eq_tsum_succ (2 * t) hs]
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(2 * t))) := by
    simpa [add_comm] using (summable_nat_add_iff 1).mpr (summable_nat_rpow_neg (2 * t) hs)
  refine hsum.tsum_pos (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) 0 ?_
  simp

/-- The total area of all squares equals `realZeta (2 * t)` for `1 / 2 < t`. -/
theorem tsum_sq_squareSide_eq (t : ℝ) (ht : 1 / 2 < t) :
    ∑' n : ℕ, (squareSide t (n + 1)) ^ 2 = realZeta (2 * t) := by
  have hs : 1 < 2 * t := by linarith
  rw [realZeta_eq_tsum_succ (2 * t) hs]
  refine tsum_congr fun n ↦ ?_
  rw [squareSide_sq, neg_mul]

/-- Summability of the shifted `p`-series tail `k ↦ (n + k) ^ (-s)` for `1 < s`. -/
theorem summable_tail_rpow_neg (s : ℝ) (hs : 1 < s) (n : ℕ) :
    Summable (fun k : ℕ ↦ ((n + k : ℕ) : ℝ) ^ (-s)) := by
  simpa [add_comm] using (summable_nat_add_iff n).mpr (summable_nat_rpow_neg s hs)

/-- Splitting `realZeta s` into the finite sum over `Finset.Icc 1 n` and the tail starting at
`n + 1`. -/
theorem sum_Icc_add_tail_eq_realZeta (s : ℝ) (hs : 1 < s) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-s)) +
      ∑' k : ℕ, ((n + 1 + k : ℕ) : ℝ) ^ (-s) = realZeta s := by
  rw [realZeta_eq_tsum s hs]
  have hsplit := (summable_nat_rpow_neg s hs).sum_add_tsum_nat_add (n + 1)
  have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext x
    simp
  have hfin : ∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ (-s) =
      ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-s) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), h0, zero_add, hIco]
  rw [← hfin]
  simpa [add_comm, add_assoc] using hsplit

/-! ### Mean Value Theorem sum-comparison bounds -/

private lemma sum_Icc_sub_succ {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a b, (g (j + 1) - g j) = g (b + 1) - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), ih]
    ring

private lemma sum_Icc_sub_pred {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a b, (g j - g (j - 1)) = g b - g (a - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), ih, Nat.add_sub_cancel]
    ring

private lemma mvt_rpow_step_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (j : ℕ) (hj : 1 ≤ j) :
    ((j + 1 : ℕ) : ℝ) ^ (1 - p) - (j : ℝ) ^ (1 - p) < (1 - p) * (j : ℝ) ^ (-p) := by
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hj_lt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - p)) (Set.Icc (j : ℝ) ((j + 1 : ℕ) : ℝ)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (hj0.trans_le hx.1).ne'
  have hderiv : ∀ x ∈ Set.Ioo (j : ℝ) ((j + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - p)) ((1 - p) * x ^ (-p)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (hj0.trans hx.1).ne'
    simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (Or.inl hx0) (p := 1 - p)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hj_lt hcont hderiv
  have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
  rw [hdiff, div_one] at hslope
  rw [← hslope]
  have hpow : c ^ (-p) < (j : ℝ) ^ (-p) :=
    Real.rpow_lt_rpow_of_neg hj0 hc.1 (neg_lt_zero.mpr hp)
  exact mul_lt_mul_of_pos_left hpow (sub_pos.mpr hp1)

private lemma mvt_rpow_step_pos_upper {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (j : ℕ) (hj : 1 ≤ j) :
    (1 - p) * (j : ℝ) ^ (-p) < (j : ℝ) ^ (1 - p) - ((j - 1 : ℕ) : ℝ) ^ (1 - p) := by
  have hj_lt : ((j - 1 : ℕ) : ℝ) < (j : ℝ) := by exact_mod_cast Nat.sub_lt hj zero_lt_one
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - p))
      (Set.Icc ((j - 1 : ℕ) : ℝ) (j : ℝ)) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (sub_nonneg.mpr hp1.le)
  have hderiv : ∀ x ∈ Set.Ioo ((j - 1 : ℕ) : ℝ) (j : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - p)) ((1 - p) * x ^ (-p)) x := by
    intro x hx
    have hx0 : 0 < x := (Nat.cast_nonneg _).trans_lt hx.1
    simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := 1 - p)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hj_lt hcont hderiv
  have hdiff : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
    have : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj, Nat.cast_one]
    linarith
  rw [hdiff, div_one] at hslope
  rw [← hslope]
  have hc0 : 0 < c := (Nat.cast_nonneg _).trans_lt hc.1
  have hpow : (j : ℝ) ^ (-p) < c ^ (-p) :=
    Real.rpow_lt_rpow_of_neg hc0 hc.2 (neg_lt_zero.mpr hp)
  exact mul_lt_mul_of_pos_left hpow (sub_pos.mpr hp1)

private lemma mvt_rpow_step_gt_one_lower {p : ℝ} (hp : 1 < p) (j : ℕ) (hj : 1 ≤ j) :
    (j : ℝ) ^ (1 - p) - ((j + 1 : ℕ) : ℝ) ^ (1 - p) < (p - 1) * (j : ℝ) ^ (-p) := by
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hj_lt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - p)) (Set.Icc (j : ℝ) ((j + 1 : ℕ) : ℝ)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (hj0.trans_le hx.1).ne'
  have hderiv : ∀ x ∈ Set.Ioo (j : ℝ) ((j + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - p)) ((1 - p) * x ^ (-p)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (hj0.trans hx.1).ne'
    simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (Or.inl hx0) (p := 1 - p)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hj_lt hcont hderiv
  have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
  rw [hdiff, div_one] at hslope
  have heq : (j : ℝ) ^ (1 - p) - ((j + 1 : ℕ) : ℝ) ^ (1 - p) = (p - 1) * c ^ (-p) := by
    linarith
  rw [heq]
  have hpow : c ^ (-p) < (j : ℝ) ^ (-p) :=
    Real.rpow_lt_rpow_of_neg hj0 hc.1 (neg_lt_zero.mpr (zero_lt_one.trans hp))
  exact mul_lt_mul_of_pos_left hpow (sub_pos.mpr hp)

private lemma mvt_rpow_step_gt_one_upper {p : ℝ} (hp : 1 < p) (j : ℕ) (hj : 2 ≤ j) :
    (p - 1) * (j : ℝ) ^ (-p) < ((j - 1 : ℕ) : ℝ) ^ (1 - p) - (j : ℝ) ^ (1 - p) := by
  have hj1 : 1 ≤ j - 1 := Nat.le_sub_of_add_le hj
  have hj0 : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hj1
  have hj_lt : ((j - 1 : ℕ) : ℝ) < (j : ℝ) := by
    exact_mod_cast Nat.sub_lt (one_le_two.trans hj) zero_lt_one
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - p))
      (Set.Icc ((j - 1 : ℕ) : ℝ) (j : ℝ)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (hj0.trans_le hx.1).ne'
  have hderiv : ∀ x ∈ Set.Ioo ((j - 1 : ℕ) : ℝ) (j : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - p)) ((1 - p) * x ^ (-p)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (hj0.trans hx.1).ne'
    simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (Or.inl hx0) (p := 1 - p)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hj_lt hcont hderiv
  have hdiff : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (one_le_two.trans hj), Nat.cast_one]; ring
  rw [hdiff, div_one] at hslope
  have heq : ((j - 1 : ℕ) : ℝ) ^ (1 - p) - (j : ℝ) ^ (1 - p) = (p - 1) * c ^ (-p) := by
    linarith
  rw [heq]
  have hc0 : 0 < c := hj0.trans hc.1
  have hpow : (j : ℝ) ^ (-p) < c ^ (-p) :=
    Real.rpow_lt_rpow_of_neg hc0 hc.2 (neg_lt_zero.mpr (zero_lt_one.trans hp))
  exact mul_lt_mul_of_pos_left hpow (sub_pos.mpr hp)

/-- Mean Value Theorem sum-comparison bounds for `0 < t < 1` and `1 ≤ a ≤ b`. -/
theorem lemma3_eq1 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b + 1 : ℕ) : ℝ) ^ (1 - t) - (a : ℝ) ^ (1 - t) <
        (1 - t) * ∑ j ∈ Finset.Icc a b, (j : ℝ) ^ (-t) ∧
      (1 - t) * ∑ j ∈ Finset.Icc a b, (j : ℝ) ^ (-t) <
        (b : ℝ) ^ (1 - t) - ((a - 1 : ℕ) : ℝ) ^ (1 - t) := by
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  rw [Finset.mul_sum]
  constructor
  · have hsum : ∑ j ∈ Finset.Icc a b,
        (((j + 1 : ℕ) : ℝ) ^ (1 - t) - (j : ℝ) ^ (1 - t)) <
        ∑ j ∈ Finset.Icc a b, (1 - t) * (j : ℝ) ^ (-t) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
      exact mvt_rpow_step_pos ht0 ht1 j (ha.trans (Finset.mem_Icc.mp hj).1)
    rwa [sum_Icc_sub_succ hab (fun j ↦ (j : ℝ) ^ (1 - t))] at hsum
  · have hsum : ∑ j ∈ Finset.Icc a b, (1 - t) * (j : ℝ) ^ (-t) <
        ∑ j ∈ Finset.Icc a b,
          ((j : ℝ) ^ (1 - t) - ((j - 1 : ℕ) : ℝ) ^ (1 - t)) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
      exact mvt_rpow_step_pos_upper ht0 ht1 j (ha.trans (Finset.mem_Icc.mp hj).1)
    rwa [sum_Icc_sub_pred hab (fun j ↦ (j : ℝ) ^ (1 - t))] at hsum

/-- Lower Mean Value Theorem sum-comparison bound for `1 / 2 < t` and `1 ≤ a ≤ b`. -/
theorem lemma3_eq2_lower (t : ℝ) (ht : 1 / 2 < t) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a : ℝ) ^ (1 - 2 * t) - ((b + 1 : ℕ) : ℝ) ^ (1 - 2 * t) <
      (2 * t - 1) * ∑ j ∈ Finset.Icc a b, (j : ℝ) ^ (-2 * t) := by
  have ht2 : 1 < 2 * t := by linarith
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  rw [Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.Icc a b,
      ((j : ℝ) ^ (1 - 2 * t) - ((j + 1 : ℕ) : ℝ) ^ (1 - 2 * t)) <
      ∑ j ∈ Finset.Icc a b, (2 * t - 1) * (j : ℝ) ^ (-2 * t) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
    simpa [neg_mul] using
      mvt_rpow_step_gt_one_lower ht2 j (ha.trans (Finset.mem_Icc.mp hj).1)
  have htel : ∑ j ∈ Finset.Icc a b,
      ((j : ℝ) ^ (1 - 2 * t) - ((j + 1 : ℕ) : ℝ) ^ (1 - 2 * t)) =
      (a : ℝ) ^ (1 - 2 * t) - ((b + 1 : ℕ) : ℝ) ^ (1 - 2 * t) := by
    have h := sum_Icc_sub_succ hab (fun j ↦ -((j : ℝ) ^ (1 - 2 * t)))
    simp only [sub_neg_eq_add, neg_add_eq_sub] at h ⊢
    linarith [h]
  rwa [htel] at hsum

/-- Mean Value Theorem sum-comparison bounds for `1 / 2 < t` and `2 ≤ a ≤ b`. -/
theorem lemma3_eq2 (t : ℝ) (ht : 1 / 2 < t) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (a : ℝ) ^ (1 - 2 * t) - ((b + 1 : ℕ) : ℝ) ^ (1 - 2 * t) <
        (2 * t - 1) * ∑ j ∈ Finset.Icc a b, (j : ℝ) ^ (-2 * t) ∧
      (2 * t - 1) * ∑ j ∈ Finset.Icc a b, (j : ℝ) ^ (-2 * t) <
        ((a - 1 : ℕ) : ℝ) ^ (1 - 2 * t) - (b : ℝ) ^ (1 - 2 * t) := by
  refine ⟨lemma3_eq2_lower t ht (one_le_two.trans ha) hab, ?_⟩
  have ht2 : 1 < 2 * t := by linarith
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  rw [Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.Icc a b, (2 * t - 1) * (j : ℝ) ^ (-2 * t) <
      ∑ j ∈ Finset.Icc a b,
        (((j - 1 : ℕ) : ℝ) ^ (1 - 2 * t) - (j : ℝ) ^ (1 - 2 * t)) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
    simpa [neg_mul] using
      mvt_rpow_step_gt_one_upper ht2 j (ha.trans (Finset.mem_Icc.mp hj).1)
  have htel : ∑ j ∈ Finset.Icc a b,
      (((j - 1 : ℕ) : ℝ) ^ (1 - 2 * t) - (j : ℝ) ^ (1 - 2 * t)) =
      ((a - 1 : ℕ) : ℝ) ^ (1 - 2 * t) - (b : ℝ) ^ (1 - 2 * t) := by
    have h := sum_Icc_sub_pred hab (fun j ↦ -((j : ℝ) ^ (1 - 2 * t)))
    simp only [sub_neg_eq_add, neg_add_eq_sub] at h ⊢
    linarith [h]
  rwa [htel] at hsum

/-- Extended-nonnegative-real upper Mean Value Theorem sum-comparison bound for `1 / 2 < t`
and `1 ≤ a ≤ b` (including `a = 1`, where the right-hand side is `⊤`). -/
theorem lemma3_eq2_upper_ennreal (t : ℝ) (ht : 1 / 2 < t) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal ((2 * t - 1) * ∑ j ∈ Finset.Icc a b, (j : ℝ) ^ (-2 * t)) +
        ((b : ℝ≥0∞) ^ (1 - 2 * t)) <
      ((a - 1 : ℕ) : ℝ≥0∞) ^ (1 - 2 * t) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans hab)
  have hb_rpow : (b : ℝ≥0∞) ^ (1 - 2 * t) = ENNReal.ofReal ((b : ℝ) ^ (1 - 2 * t)) := by
    rw [← ENNReal.ofReal_natCast b, ENNReal.ofReal_rpow_of_pos hb_pos]
  rcases Nat.eq_or_lt_of_le ha with rfl | ha2
  · rw [hb_rpow, Nat.sub_self, Nat.cast_zero, ENNReal.zero_rpow_of_neg (by linarith)]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  · have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha1_rpow : ((a - 1 : ℕ) : ℝ≥0∞) ^ (1 - 2 * t) =
        ENNReal.ofReal (((a - 1 : ℕ) : ℝ) ^ (1 - 2 * t)) := by
      rw [← ENNReal.ofReal_natCast (a - 1), ENNReal.ofReal_rpow_of_pos ha1_pos]
    have hsum_nonneg : 0 ≤ (2 * t - 1) * ∑ j ∈ Finset.Icc a b, (j : ℝ) ^ (-2 * t) := by
      refine mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ ↦ ?_)
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hb_nonneg : 0 ≤ (b : ℝ) ^ (1 - 2 * t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [hb_rpow, ha1_rpow, ← ENNReal.ofReal_add hsum_nonneg hb_nonneg,
      ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos ha1_pos _)]
    have h2 := (lemma3_eq2 t ht (by omega) hab).2
    linarith

private lemma tendsto_nat_add_rpow_neg_zero {n : ℕ} {q : ℝ} (hq : q < 0) :
    Filter.Tendsto (fun M : ℕ ↦ ((n + M : ℕ) : ℝ) ^ q) Filter.atTop (nhds 0) := by
  have hnat : Filter.Tendsto (fun M : ℕ ↦ ((n + M : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    exact Filter.tendsto_atTop_mono (fun M ↦ Nat.le_add_left M n) Filter.tendsto_id
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hq)).comp hnat |>.congr fun M ↦ by simp

private lemma sum_range_succ_eq_sum_Icc (n M : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (M + 1), g (n + k) = ∑ j ∈ Finset.Icc n (n + M), g j := by
  have hIco : Finset.Icc n (n + M) = Finset.Ico n (n + (M + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIco, Finset.sum_Ico_eq_sum_range]
  simp

/-- Lower bound on the `p`-series tail starting at `n ≥ 1` for `1 / 2 < t`. -/
theorem tail_rpow_ge_of_one_le (t : ℝ) (ht : 1 / 2 < t) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 - 2 * t) / (2 * t - 1) ≤ ∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-2 * t) := by
  have hs : 1 < 2 * t := by linarith
  have hsum : Summable (fun k : ℕ ↦ ((n + k : ℕ) : ℝ) ^ (-2 * t)) := by
    simpa [neg_mul] using summable_tail_rpow_neg (2 * t) hs n
  have htend_rhs : Filter.Tendsto
      (fun M : ℕ ↦ (2 * t - 1) * ∑ k ∈ Finset.range (M + 1), ((n + k : ℕ) : ℝ) ^ (-2 * t))
      Filter.atTop (nhds ((2 * t - 1) * ∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-2 * t))) := by
    refine Filter.Tendsto.const_mul _ ?_
    exact hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have htend_lhs : Filter.Tendsto
      (fun M : ℕ ↦ (n : ℝ) ^ (1 - 2 * t) - ((n + M + 1 : ℕ) : ℝ) ^ (1 - 2 * t))
      Filter.atTop (nhds ((n : ℝ) ^ (1 - 2 * t))) := by
    have h0 := tendsto_nat_add_rpow_neg_zero (n := n + 1) (q := 1 - 2 * t) (by linarith)
    have hsub := Filter.Tendsto.sub (tendsto_const_nhds (x := (n : ℝ) ^ (1 - 2 * t))) h0
    rw [sub_zero] at hsub
    refine hsub.congr fun M ↦ ?_
    have : n + 1 + M = n + M + 1 := by omega
    rw [this]
  have hle : (n : ℝ) ^ (1 - 2 * t) ≤
      (2 * t - 1) * ∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-2 * t) := by
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall fun M ↦ ?_)
    have hsum_eq : ∑ k ∈ Finset.range (M + 1), ((n + k : ℕ) : ℝ) ^ (-2 * t) =
        ∑ j ∈ Finset.Icc n (n + M), (j : ℝ) ^ (-2 * t) :=
      sum_range_succ_eq_sum_Icc n M (fun j ↦ (j : ℝ) ^ (-2 * t))
    dsimp only
    rw [hsum_eq]
    exact (lemma3_eq2_lower t ht hn (Nat.le_add_right n M)).le
  exact (div_le_iff₀' (by linarith)).mpr hle

/-- Upper bound on the `p`-series tail starting at `n ≥ 2` for `1 / 2 < t`. -/
theorem tail_rpow_lt_of_two_le (t : ℝ) (ht : 1 / 2 < t) {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-2 * t) ≤ ((n - 1 : ℕ) : ℝ) ^ (1 - 2 * t) / (2 * t - 1) := by
  have hs : 1 < 2 * t := by linarith
  have hsum : Summable (fun k : ℕ ↦ ((n + k : ℕ) : ℝ) ^ (-2 * t)) := by
    simpa [neg_mul] using summable_tail_rpow_neg (2 * t) hs n
  have htend : Filter.Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 1), ((n + k : ℕ) : ℝ) ^ (-2 * t))
      Filter.atTop (nhds (∑' k : ℕ, ((n + k : ℕ) : ℝ) ^ (-2 * t))) :=
    hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun M ↦ ?_)
  have hsum_eq : ∑ k ∈ Finset.range (M + 1), ((n + k : ℕ) : ℝ) ^ (-2 * t) =
      ∑ j ∈ Finset.Icc n (n + M), (j : ℝ) ^ (-2 * t) :=
    sum_range_succ_eq_sum_Icc n M (fun j ↦ (j : ℝ) ^ (-2 * t))
  rw [hsum_eq, le_div_iff₀' (by linarith)]
  have h2 := (lemma3_eq2 t ht hn (Nat.le_add_right n M)).2
  have hnonneg : 0 ≤ ((n + M : ℕ) : ℝ) ^ (1 - 2 * t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith

/-! ### Numerical bounds for `t ∈ [Real.logb 3 2, 2 / 3]` -/

private lemma rpow_div_lt_of_pow_lt {a b r : ℝ} (p q : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (hr : r = (p : ℝ) / q) (h : a ^ p < b ^ q) : a ^ r < b := by
  subst hr
  refine lt_of_pow_lt_pow_left₀ q hb ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'),
    Real.rpow_natCast]
  exact h

private lemma lt_rpow_div_of_pow_lt {a b r : ℝ} (p q : ℕ) (hb : 0 ≤ b) (hq : 0 < q)
    (hr : r = (p : ℝ) / q) (h : a ^ q < b ^ p) : a < b ^ r := by
  subst hr
  refine lt_of_pow_lt_pow_left₀ q (Real.rpow_nonneg hb _) ?_
  conv_rhs =>
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'),
      Real.rpow_natCast]
  exact h

private lemma rpow_neg_div_lt_of_one_lt {a b r : ℝ} (p q : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hr : r = (p : ℝ) / q) (h : 1 < a ^ p * b ^ q) : a ^ (-r) < b := by
  subst hr
  rw [Real.rpow_neg ha.le, inv_lt_comm₀ (Real.rpow_pos_of_pos ha _) hb]
  refine lt_rpow_div_of_pow_lt p q ha.le hq rfl ?_
  rw [inv_pow, inv_lt_iff_one_lt_mul₀ (pow_pos hb q)]
  exact h

private lemma lt_rpow_neg_div_of_lt {a b r : ℝ} (p q : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hr : r = (p : ℝ) / q) (h : a ^ p * b ^ q < 1) : b < a ^ (-r) := by
  subst hr
  rw [Real.rpow_neg ha.le, lt_inv_comm₀ hb (Real.rpow_pos_of_pos ha _)]
  refine rpow_div_lt_of_pow_lt p q ha.le (inv_nonneg.mpr hb.le) hq rfl ?_
  rw [inv_pow, ← one_div, lt_div_iff₀ (pow_pos hb q)]
  exact h

/-- Lower bound `17 / 27 < Real.logb 3 2`. -/
theorem logb_three_two_gt : (17 : ℝ) / 27 < Real.logb 3 2 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  refine rpow_div_lt_of_pow_lt 17 27 ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- Lower bound `1 / 2 < Real.logb 3 2`. -/
theorem logb_three_two_gt_half : (1 : ℝ) / 2 < Real.logb 3 2 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  refine rpow_div_lt_of_pow_lt 1 2 ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- Upper bound `Real.logb 3 2 < 2 / 3`. -/
theorem logb_three_two_lt_two_thirds : Real.logb 3 2 < 2 / 3 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  refine lt_rpow_div_of_pow_lt 2 3 ?_ ?_ ?_ ?_ <;> norm_num

/-- For `t < 1`, we have `1 - 2 ^ (-t) < 2 ^ (-t)`. -/
theorem two_pow_neg_gt_one_sub (t : ℝ) (ht : t < 1) : 1 - (2 : ℝ) ^ (-t) < (2 : ℝ) ^ (-t) := by
  have h1 : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-t) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg ht)
  rw [Real.rpow_neg_one] at h1
  linarith

/-- For `Real.logb 3 2 ≤ t`, we have `3 ^ (-t) ≤ 1 - 3 ^ (-t)`. -/
theorem three_pow_neg_le_one_sub (t : ℝ) (ht : Real.logb 3 2 ≤ t) :
    (3 : ℝ) ^ (-t) ≤ 1 - (3 : ℝ) ^ (-t) := by
  have h1 : (3 : ℝ) ^ (-t) ≤ (3 : ℝ) ^ (-Real.logb 3 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ht)
  have hhalf : (3 : ℝ) ^ (-Real.logb 3 2) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma realZeta_two_mul_lt_466 (t : ℝ) (ht : Real.logb 3 2 ≤ t) :
    realZeta (2 * t) < 466 / 100 := by
  have ht0 : (17 : ℝ) / 27 < t := logb_three_two_gt.trans_le ht
  have hs0 : (34 : ℝ) / 27 ≤ 2 * t := by linarith
  have hmono : realZeta (2 * t) ≤ realZeta (34 / 27) :=
    realZeta_antitoneOn (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith)) hs0
  have hsplit := sum_Icc_add_tail_eq_realZeta (34 / 27) (by norm_num) 2
  have hfin : ∑ j ∈ Finset.Icc (1 : ℕ) 2, (j : ℝ) ^ (-(34 / 27 : ℝ)) =
      1 + (2 : ℝ) ^ (-(34 / 27 : ℝ)) := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
    norm_num
  have htail := tail_rpow_lt_of_two_le (17 / 27) (by norm_num) (n := 3) (by decide)
  rw [show (-2 * (17 / 27 : ℝ)) = -(34 / 27 : ℝ) by norm_num,
    show (1 - 2 * (17 / 27 : ℝ)) = -(7 / 27 : ℝ) by norm_num,
    show (2 * (17 / 27 : ℝ) - 1) = 7 / 27 by norm_num,
    show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num] at htail
  have hpow_eq : (2 : ℝ) ^ (-(34 / 27 : ℝ)) = (1 / 2) * (2 : ℝ) ^ (-(7 / 27 : ℝ)) := by
    have hsplit_exp : (-(34 / 27 : ℝ)) = -1 + (-(7 / 27 : ℝ)) := by norm_num
    rw [hsplit_exp, Real.rpow_add (by norm_num)]
    norm_num
  have hpow_lt : (2 : ℝ) ^ (-(7 / 27 : ℝ)) < 21 / 25 := by
    refine rpow_neg_div_lt_of_one_lt 7 27 ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have htail' : ∑' k : ℕ, ((3 + k : ℕ) : ℝ) ^ (-(34 / 27 : ℝ)) ≤
      (27 / 7) * (2 : ℝ) ^ (-(7 / 27 : ℝ)) := by
    rw [show (2 : ℝ) ^ (-(7 / 27 : ℝ)) / (7 / 27) =
      (27 / 7) * (2 : ℝ) ^ (-(7 / 27 : ℝ)) by ring] at htail
    exact htail
  have hzeta_lt : realZeta (34 / 27) < 466 / 100 := by
    rw [← hsplit, hfin]
    linarith
  exact hmono.trans_lt hzeta_lt

/-- Upper bound `realZeta (2 * t) < 485 / 100` for `Real.logb 3 2 ≤ t`. -/
theorem realZeta_two_mul_upper (t : ℝ) (ht : Real.logb 3 2 ≤ t) :
    realZeta (2 * t) < 485 / 100 :=
  (realZeta_two_mul_lt_466 t ht).trans (by norm_num)

/-- Lower bound `1 < realZeta (2 * t) - 1 - 2 ^ (-t) - 3 ^ (-t)` for `1 / 2 < t ≤ 2 / 3`. -/
theorem realZeta_sub_three_gt_one (t : ℝ) (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    1 < realZeta (2 * t) - 1 - (2 : ℝ) ^ (-t) - (3 : ℝ) ^ (-t) := by
  have hmono : realZeta (4 / 3) ≤ realZeta (2 * t) :=
    realZeta_antitoneOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by norm_num))
      (by linarith)
  have hsplit := sum_Icc_add_tail_eq_realZeta (4 / 3) (by norm_num) 1
  have hfin : ∑ j ∈ Finset.Icc (1 : ℕ) 1, (j : ℝ) ^ (-(4 / 3 : ℝ)) = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  have htail := tail_rpow_ge_of_one_le (2 / 3) (by norm_num) (n := 2) (by decide)
  rw [show (-2 * (2 / 3 : ℝ)) = -(4 / 3 : ℝ) by norm_num,
    show (1 - 2 * (2 / 3 : ℝ)) = -(1 / 3 : ℝ) by norm_num,
    show (2 * (2 / 3 : ℝ) - 1) = 1 / 3 by norm_num] at htail
  have htail' : 3 * (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      ∑' k : ℕ, ((2 + k : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [div_eq_mul_inv, show (1 / 3 : ℝ)⁻¹ = 3 by norm_num, mul_comm] at htail
    exact htail
  have h2_3 : 7 / 9 < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    refine lt_rpow_neg_div_of_lt 1 3 ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have h2t : (2 : ℝ) ^ (-t) < 5 / 7 := by
    have hlt : (2 : ℝ) ^ (-t) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg ht0)
    have hbound : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 5 / 7 := by
      refine rpow_neg_div_lt_of_one_lt 1 2 ?_ ?_ ?_ ?_ ?_ <;> norm_num
    exact hlt.trans hbound
  have h3t : (3 : ℝ) ^ (-t) < 3 / 5 := by
    have hlt : (3 : ℝ) ^ (-t) < (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg ht0)
    have hbound : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 3 / 5 := by
      refine rpow_neg_div_lt_of_one_lt 1 2 ?_ ?_ ?_ ?_ ?_ <;> norm_num
    exact hlt.trans hbound
  have hzeta_gt : 10 / 3 < realZeta (2 * t) := by
    have h43 : 10 / 3 < realZeta (4 / 3) := by
      rw [← hsplit, hfin]
      linarith
    exact h43.trans_le hmono
  linarith

/-- Height comparison `realZeta (2 * t) - 2 * 3 ^ (-t) ≤ (1 / (1 - t)) * 3 ^ (1 - t)` on
`[Real.logb 3 2, 2 / 3]`. -/
theorem height_bound_interval (t : ℝ) (ht0 : Real.logb 3 2 ≤ t) (ht1 : t ≤ 2 / 3) :
    realZeta (2 * t) - 2 * (3 : ℝ) ^ (-t) ≤ (1 / (1 - t)) * (3 : ℝ) ^ (1 - t) := by
  have hzeta : realZeta (2 * t) < 466 / 100 := realZeta_two_mul_lt_466 t ht0
  have h3neg : 12 / 25 < (3 : ℝ) ^ (-t) := by
    have hle : (3 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (3 : ℝ) ^ (-t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ht1)
    have hlt : 12 / 25 < (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by
      refine lt_rpow_neg_div_of_lt 2 3 ?_ ?_ ?_ ?_ ?_ <;> norm_num
    exact hlt.trans_le hle
  have hlhs : realZeta (2 * t) - 2 * (3 : ℝ) ^ (-t) < 370 / 100 := by linarith
  have ht_gt : (17 : ℝ) / 27 < t := logb_three_two_gt.trans_le ht0
  have h1mt_pos : 0 < 1 - t := by linarith
  have hinv : (27 : ℝ) / 10 ≤ 1 / (1 - t) := by
    rw [le_div_iff₀ h1mt_pos]
    linarith
  have h3pos : 14 / 10 < (3 : ℝ) ^ (1 - t) := by
    have hlt : 14 / 10 < (3 : ℝ) ^ ((1 : ℝ) / 3) := by
      refine lt_rpow_div_of_pow_lt 1 3 ?_ ?_ ?_ ?_ <;> norm_num
    have hle : (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 - t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact hlt.trans_le hle
  have hprod : (27 / 10 : ℝ) * (14 / 10) ≤ (1 / (1 - t)) * (3 : ℝ) ^ (1 - t) :=
    mul_le_mul hinv h3pos.le (by norm_num) (by positivity)
  linarith

end Papers.arxiv_2212_04121
