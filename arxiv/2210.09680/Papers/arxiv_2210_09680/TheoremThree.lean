module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
   "On function SX of additive complements", arXiv:2210.09680 (2022-10-18),
   https://arxiv.org/abs/2210.09680. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.PerfectComplement
public import Papers.arxiv_2210_09680.Defs

/-!
# The Exact Value of $SX(A, B)$ for Mixed-Radix Perfect Additive Complements

Formalization of the peak ratio sequences, step-wise monotonicity upper bounds, and exact
$SX(A, B)$ formula for mixed-radix perfect additive complements $(A, B)$ in Fang–Sándor,
*On function $SX$ of additive complements* (`main.tex`).

## Main declarations

- **Peak ratio sequences**:
  - `Papers.arxiv_2210_09680.evenPeakRatio`, `Papers.arxiv_2210_09680.evenPeakRatio_def`,
    `Papers.arxiv_2210_09680.evenPeakRatio_pos`,
    `Papers.arxiv_2210_09680.evenPeakRatio_eq_natCount_div_sqrt`,
    `Papers.arxiv_2210_09680.inv_evenPeakRatio_sq`.
  - `Papers.arxiv_2210_09680.oddPeakRatio`, `Papers.arxiv_2210_09680.oddPeakRatio_def`,
    `Papers.arxiv_2210_09680.oddPeakRatio_pos`,
    `Papers.arxiv_2210_09680.oddPeakRatio_eq_natCount_div_sqrt`,
    `Papers.arxiv_2210_09680.inv_oddPeakRatio_sq`.
- **Upper-bound monotonicity and `limsup` reductions**:
  - `Papers.arxiv_2210_09680.natCount_mixedRadixEvenSet_div_sqrt_step_le`,
    `Papers.arxiv_2210_09680.natCount_mixedRadixEvenSet_div_sqrt_le_evenPeakRatio`,
    `Papers.arxiv_2210_09680.limsup_even_div_sqrt_eq`.
  - `Papers.arxiv_2210_09680.natCount_mixedRadixOddSet_div_sqrt_step_le`,
    `Papers.arxiv_2210_09680.natCount_mixedRadixOddSet_div_sqrt_le_oddPeakRatio`,
    `Papers.arxiv_2210_09680.limsup_odd_div_sqrt_eq`.
- **Exact `sxValue` formula for mixed-radix complements**:
  - `Papers.arxiv_2210_09680.sxValue_mixedRadix`,
    `Papers.arxiv_2210_09680.sxValue_mixedRadix_succ`,
    `Papers.arxiv_2210_09680.sxValue_mixedRadix_symm`,
    `Papers.arxiv_2210_09680.sxValue_mixedRadix_real`,
    `Papers.arxiv_2210_09680.sxValue_mixedRadix_lt_top_iff_isBoundedUnder`.

## Source correspondence

- `main.tex` (lines 283–296, 398–439):
  - Peak ratios at mixed-radix prefix maxima (lines 398–412): `evenPeakRatio`, `oddPeakRatio`,
    `evenPeakRatio_eq_natCount_div_sqrt`, `oddPeakRatio_eq_natCount_div_sqrt`,
    `inv_evenPeakRatio_sq`, `inv_oddPeakRatio_sq`.
  - Step-wise monotonicity on non-maximal digits (lines 415–437, , ):
    `natCount_mixedRadixEvenSet_div_sqrt_step_le`,
    `natCount_mixedRadixEvenSet_div_sqrt_le_evenPeakRatio`, `limsup_even_div_sqrt_eq`,
    `natCount_mixedRadixOddSet_div_sqrt_step_le`,
    `natCount_mixedRadixOddSet_div_sqrt_le_oddPeakRatio`, `limsup_odd_div_sqrt_eq`.
  -  (lines 289–296): `sxValue_mixedRadix`, `sxValue_mixedRadix_succ`,
    `sxValue_mixedRadix_symm`, `sxValue_mixedRadix_real`,
    `sxValue_mixedRadix_lt_top_iff_isBoundedUnder`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09680

/-! ### 1. Peak ratio sequences `evenPeakRatio` and `oddPeakRatio` -/

section PeakRatios

/-- Even-prefix peak ratio
`(∏ i < s, m (2 * i)) / √(∑ i < s, (m (2 * i) - 1) * Nat.mixedRadixProd m (2 * i))`
evaluating `A(X_s) / √X_s` at the `s`-th even mixed-radix prefix maximum. -/
noncomputable def evenPeakRatio (m : ℕ → ℕ) (s : ℕ) : ℝ :=
  (∏ i ∈ Finset.range s, (m (2 * i) : ℝ)) /
    Real.sqrt
      (∑ i ∈ Finset.range s, ((m (2 * i) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i) : ℝ))

/-- Definitional unfolding of `evenPeakRatio`. -/
theorem evenPeakRatio_def (m : ℕ → ℕ) (s : ℕ) :
    evenPeakRatio m s =
      (∏ i ∈ Finset.range s, (m (2 * i) : ℝ)) /
        Real.sqrt
          (∑ i ∈ Finset.range s, ((m (2 * i) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i) : ℝ)) :=
  rfl

/-- Odd-prefix peak ratio
`(∏ i < s, m (2 * i + 1)) / √(∑ i < s, (m (2 * i + 1) - 1) * Nat.mixedRadixProd m (2 * i + 1))`
evaluating `B(Y_s) / √Y_s` at the `s`-th odd mixed-radix prefix maximum. -/
noncomputable def oddPeakRatio (m : ℕ → ℕ) (s : ℕ) : ℝ :=
  (∏ i ∈ Finset.range s, (m (2 * i + 1) : ℝ)) /
    Real.sqrt
      (∑ i ∈ Finset.range s,
        ((m (2 * i + 1) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i + 1) : ℝ))

/-- Definitional unfolding of `oddPeakRatio`. -/
theorem oddPeakRatio_def (m : ℕ → ℕ) (s : ℕ) :
    oddPeakRatio m s =
      (∏ i ∈ Finset.range s, (m (2 * i + 1) : ℝ)) /
        Real.sqrt
          (∑ i ∈ Finset.range s,
            ((m (2 * i + 1) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i + 1) : ℝ)) :=
  rfl

private lemma cast_mixedRadixEvenPrefixMax {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    (Nat.mixedRadixEvenPrefixMax m s : ℝ) =
      ∑ i ∈ Finset.range s, ((m (2 * i) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i) : ℝ) := by
  rw [Nat.mixedRadixEvenPrefixMax_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_sub (by have := hm (2 * i); omega), Nat.cast_one]

private lemma cast_mixedRadixOddPrefixMax {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    (Nat.mixedRadixOddPrefixMax m s : ℝ) =
      ∑ i ∈ Finset.range s,
        ((m (2 * i + 1) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i + 1) : ℝ) := by
  rw [Nat.mixedRadixOddPrefixMax_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_sub (by have := hm (2 * i + 1); omega), Nat.cast_one]

/-- Positivity of `evenPeakRatio m s` when `∀ i, 2 ≤ m i` and `1 ≤ s`. -/
theorem evenPeakRatio_pos {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {s : ℕ} (hs : 1 ≤ s) :
    0 < evenPeakRatio m s := by
  rw [evenPeakRatio_def, ← cast_mixedRadixEvenPrefixMax hm s]
  refine div_pos (Finset.prod_pos fun i _ ↦ ?_) (Real.sqrt_pos.mpr ?_)
  · exact_mod_cast (by have := hm (2 * i); omega : 0 < m (2 * i))
  · exact_mod_cast Nat.mixedRadixEvenPrefixMax_pos hm hs

/-- Positivity of `oddPeakRatio m s` when `∀ i, 2 ≤ m i` and `1 ≤ s`. -/
theorem oddPeakRatio_pos {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {s : ℕ} (hs : 1 ≤ s) :
    0 < oddPeakRatio m s := by
  rw [oddPeakRatio_def, ← cast_mixedRadixOddPrefixMax hm s]
  refine div_pos (Finset.prod_pos fun i _ ↦ ?_) (Real.sqrt_pos.mpr ?_)
  · exact_mod_cast (by have := hm (2 * i + 1); omega : 0 < m (2 * i + 1))
  · exact_mod_cast Nat.mixedRadixOddPrefixMax_pos hm hs

/-- Exact evaluation of `evenPeakRatio m s` as `A.natCount X_s / √X_s` at the `s`-th even
mixed-radix prefix maximum `X_s = Nat.mixedRadixEvenPrefixMax m s`. -/
theorem evenPeakRatio_eq_natCount_div_sqrt {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {s : ℕ}
    (hs : 1 ≤ s) :
    evenPeakRatio m s =
      ((Set.mixedRadixEvenSet m).natCount (Nat.mixedRadixEvenPrefixMax m s) : ℝ) /
        Real.sqrt (Nat.mixedRadixEvenPrefixMax m s) := by
  have hden : Real.sqrt (Nat.mixedRadixEvenPrefixMax m s) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mixedRadixEvenPrefixMax_pos hm hs)).ne'
  rw [evenPeakRatio_def, ← cast_mixedRadixEvenPrefixMax hm s, div_eq_div_iff hden hden,
    Set.natCount_mixedRadixEvenSet_prefixMax hm, Nat.cast_prod]

/-- Exact evaluation of `oddPeakRatio m s` as `B.natCount Y_s / √Y_s` at the `s`-th odd
mixed-radix prefix maximum `Y_s = Nat.mixedRadixOddPrefixMax m s`. -/
theorem oddPeakRatio_eq_natCount_div_sqrt {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {s : ℕ}
    (hs : 1 ≤ s) :
    oddPeakRatio m s =
      ((Set.mixedRadixOddSet m).natCount (Nat.mixedRadixOddPrefixMax m s) : ℝ) /
        Real.sqrt (Nat.mixedRadixOddPrefixMax m s) := by
  have hden : Real.sqrt (Nat.mixedRadixOddPrefixMax m s) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mixedRadixOddPrefixMax_pos hm hs)).ne'
  rw [oddPeakRatio_def, ← cast_mixedRadixOddPrefixMax hm s, div_eq_div_iff hden hden,
    Set.natCount_mixedRadixOddSet_prefixMax hm, Nat.cast_prod]

/-- Squared reciprocal identity for `evenPeakRatio m s` when `∀ i, 2 ≤ m i` and `1 ≤ s`. -/
theorem inv_evenPeakRatio_sq {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {s : ℕ} (hs : 1 ≤ s) :
    1 / (evenPeakRatio m s) ^ 2 =
      (∑ i ∈ Finset.range s, ((m (2 * i) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i) : ℝ)) /
        (∏ i ∈ Finset.range s, (m (2 * i) : ℝ)) ^ 2 := by
  have hrad_pos :
      (0 : ℝ) <
        ∑ i ∈ Finset.range s, ((m (2 * i) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i) : ℝ) := by
    rw [← cast_mixedRadixEvenPrefixMax hm s]
    exact_mod_cast Nat.mixedRadixEvenPrefixMax_pos hm hs
  rw [evenPeakRatio_def, div_pow, Real.sq_sqrt hrad_pos.le, one_div_div]

/-- Squared reciprocal identity for `oddPeakRatio m s` when `∀ i, 2 ≤ m i` and `1 ≤ s`. -/
theorem inv_oddPeakRatio_sq {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {s : ℕ} (hs : 1 ≤ s) :
    1 / (oddPeakRatio m s) ^ 2 =
      (∑ i ∈ Finset.range s,
          ((m (2 * i + 1) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i + 1) : ℝ)) /
        (∏ i ∈ Finset.range s, (m (2 * i + 1) : ℝ)) ^ 2 := by
  have hrad_pos :
      (0 : ℝ) <
        ∑ i ∈ Finset.range s,
          ((m (2 * i + 1) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i + 1) : ℝ) := by
    rw [← cast_mixedRadixOddPrefixMax hm s]
    exact_mod_cast Nat.mixedRadixOddPrefixMax_pos hm hs
  rw [oddPeakRatio_def, div_pow, Real.sq_sqrt hrad_pos.le, one_div_div]

end PeakRatios

/-! ### 2. Upper-bound monotonicity and `limsup` reductions -/

section MonotonicityAndLimsup

private lemma mixedRadixEval_add (m : ℕ → ℕ) (d₁ d₂ : ℕ →₀ ℕ) :
    Nat.mixedRadixEval m (d₁ + d₂) = Nat.mixedRadixEval m d₁ + Nat.mixedRadixEval m d₂ := by
  rw [Nat.mixedRadixEval_def, Nat.mixedRadixEval_def, Nat.mixedRadixEval_def]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

private lemma mixedRadixProd_two_mul (m : ℕ → ℕ) (j : ℕ) :
    Nat.mixedRadixProd m (2 * j) =
      (∏ i ∈ Finset.range j, m (2 * i)) * (∏ i ∈ Finset.range j, m (2 * i + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.mixedRadixProd_succ,
      Nat.mixedRadixProd_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

private lemma mixedRadixProd_two_mul_add_one (m : ℕ → ℕ) (j : ℕ) :
    Nat.mixedRadixProd m (2 * j + 1) =
      (∏ i ∈ Finset.range (j + 1), m (2 * i)) * (∏ i ∈ Finset.range j, m (2 * i + 1)) := by
  rw [Nat.mixedRadixProd_succ, mixedRadixProd_two_mul, Finset.prod_range_succ]
  ring

private lemma prod_range_le_of_le {f : ℕ → ℕ} (hf : ∀ i, 1 ≤ f i) {j k : ℕ} (hjk : j ≤ k) :
    ∏ i ∈ Finset.range j, f i ≤ ∏ i ∈ Finset.range k, f i := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · rw [Finset.prod_range_succ]
      exact (ih (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_mul_of_pos_right _ (hf k))

private lemma sum_range_two_mul (g : ℕ → ℕ) (s : ℕ) :
    ∑ j ∈ Finset.range (2 * s), g j = ∑ i ∈ Finset.range s, (g (2 * i) + g (2 * i + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma nat_div_sqrt_le_add_of_mul_le {a da y dy : ℕ} (ha : 0 < a) (hy : 0 < y)
    (h : a * dy ≤ 2 * y * da) :
    (a : ℝ) / Real.sqrt y ≤ ((a + da : ℕ) : ℝ) / Real.sqrt ((y : ℝ) + (dy : ℝ)) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hydy_pos : (0 : ℝ) < (y : ℝ) + (dy : ℝ) := by positivity
  have hsq :
      ((a : ℝ) / Real.sqrt (y : ℝ)) ^ 2 ≤
        (((a + da : ℕ) : ℝ) / Real.sqrt ((y : ℝ) + (dy : ℝ))) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hy_pos.le, Real.sq_sqrt hydy_pos.le,
      div_le_div_iff₀ hy_pos hydy_pos]
    have hR : (a : ℝ) * (dy : ℝ) ≤ 2 * (y : ℝ) * (da : ℝ) := by exact_mod_cast h
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hmul : (a : ℝ) * ((a : ℝ) * (dy : ℝ)) ≤ (a : ℝ) * (2 * (y : ℝ) * (da : ℝ)) :=
      mul_le_mul_of_nonneg_left hR ha_nn
    have hda2y : (0 : ℝ) ≤ (da : ℝ) ^ 2 * (y : ℝ) := by positivity
    push_cast
    linarith
  have hR_nn : 0 ≤ ((a + da : ℕ) : ℝ) / Real.sqrt ((y : ℝ) + (dy : ℝ)) := by positivity
  by_contra hlt
  have hlt' :
      ((a + da : ℕ) : ℝ) / Real.sqrt ((y : ℝ) + (dy : ℝ)) < (a : ℝ) / Real.sqrt (y : ℝ) :=
    not_le.mp hlt
  nlinarith

/-- Single-step monotonicity for `Set.mixedRadixEvenSet`: incrementing the smallest non-maximal
even digit `2 * j` (`j ≤ k`) below the top nonzero even digit `2 * k` does not decrease
`natCount / √`. -/
theorem natCount_mixedRadixEvenSet_div_sqrt_step_le {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {d : ℕ →₀ ℕ} (hd_lt : ∀ i, d i < m i) (hd_odd : ∀ i, d (2 * i + 1) = 0)
    {j k : ℕ} (hjk : j ≤ k) (hk_pos : 1 ≤ d (2 * k)) (hk_top : ∀ i > k, d (2 * i) = 0)
    (hprefix : ∀ i < j, d (2 * i) = m (2 * i) - 1) (hj : d (2 * j) < m (2 * j) - 1) :
    ((Set.mixedRadixEvenSet m).natCount (Nat.mixedRadixEval m d) : ℝ) /
        Real.sqrt (Nat.mixedRadixEval m d) ≤
      ((Set.mixedRadixEvenSet m).natCount
          (Nat.mixedRadixEval m d + Nat.mixedRadixProd m (2 * j)) : ℝ) /
        Real.sqrt (Nat.mixedRadixEval m d + Nat.mixedRadixProd m (2 * j)) := by
  let y := Nat.mixedRadixEval m d
  let a := (Set.mixedRadixEvenSet m).natCount y
  let da := ∏ i ∈ Finset.range j, m (2 * i)
  let dy := Nat.mixedRadixProd m (2 * j)
  have hy_pos : 0 < y := by
    have hge := Nat.mixedRadixEval_even_ge m d k
    have hP_pos : 0 < Nat.mixedRadixProd m (2 * k) :=
      Nat.mixedRadixProd_pos fun i _ ↦ by have := hm i; omega
    exact (Nat.mul_pos hk_pos hP_pos).trans_le hge
  have ha_pos : 0 < a :=
    Set.natCount_pos_of_mem_le (Set.mem_mixedRadixEvenSet_iff.mpr ⟨d, hd_lt, hd_odd, rfl⟩) le_rfl
  have hmul : a * dy ≤ 2 * y * da := by
    have ha_le : a ≤ (d (2 * k) + 1) * ∏ i ∈ Finset.range k, m (2 * i) :=
      Set.natCount_mixedRadixEvenSet_le hm hd_lt hd_odd hk_top
    have hodd_le : ∏ i ∈ Finset.range j, m (2 * i + 1) ≤
        ∏ i ∈ Finset.range k, m (2 * i + 1) :=
      prod_range_le_of_le (fun i ↦ by have := hm (2 * i + 1); omega) hjk
    have hprod_le :
        a * ∏ i ∈ Finset.range j, m (2 * i + 1) ≤
          (d (2 * k) + 1) * Nat.mixedRadixProd m (2 * k) := by
      calc a * ∏ i ∈ Finset.range j, m (2 * i + 1)
          ≤ ((d (2 * k) + 1) * ∏ i ∈ Finset.range k, m (2 * i)) *
              ∏ i ∈ Finset.range k, m (2 * i + 1) := Nat.mul_le_mul ha_le hodd_le
        _ = (d (2 * k) + 1) *
              ((∏ i ∈ Finset.range k, m (2 * i)) * ∏ i ∈ Finset.range k, m (2 * i + 1)) := by
            ring
        _ = (d (2 * k) + 1) * Nat.mixedRadixProd m (2 * k) := by
            rw [mixedRadixProd_two_mul]
    have htwo : (d (2 * k) + 1) * Nat.mixedRadixProd m (2 * k) ≤ 2 * y := by
      calc (d (2 * k) + 1) * Nat.mixedRadixProd m (2 * k)
          ≤ (2 * d (2 * k)) * Nat.mixedRadixProd m (2 * k) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (d (2 * k) * Nat.mixedRadixProd m (2 * k)) := by ring
        _ ≤ 2 * y := Nat.mul_le_mul_left 2 (Nat.mixedRadixEval_even_ge m d k)
    calc a * dy = a * (da * ∏ i ∈ Finset.range j, m (2 * i + 1)) := by
          dsimp [dy, da]; rw [mixedRadixProd_two_mul]
      _ = (a * ∏ i ∈ Finset.range j, m (2 * i + 1)) * da := by ring
      _ ≤ 2 * y * da := Nat.mul_le_mul_right da (hprod_le.trans htwo)
  rw [Set.natCount_mixedRadixEvenSet_add_step hm hd_lt hd_odd hprefix hj]
  exact nat_div_sqrt_le_add_of_mul_le ha_pos hy_pos hmul

/-- Single-step monotonicity for `Set.mixedRadixOddSet`: incrementing the smallest non-maximal
odd digit `2 * j + 1` (`j ≤ k`) below the top nonzero odd digit `2 * k + 1` does not decrease
`natCount / √`. -/
theorem natCount_mixedRadixOddSet_div_sqrt_step_le {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {d : ℕ →₀ ℕ} (hd_lt : ∀ i, d i < m i) (hd_even : ∀ i, d (2 * i) = 0)
    {j k : ℕ} (hjk : j ≤ k) (hk_pos : 1 ≤ d (2 * k + 1)) (hk_top : ∀ i > k, d (2 * i + 1) = 0)
    (hprefix : ∀ i < j, d (2 * i + 1) = m (2 * i + 1) - 1)
    (hj : d (2 * j + 1) < m (2 * j + 1) - 1) :
    ((Set.mixedRadixOddSet m).natCount (Nat.mixedRadixEval m d) : ℝ) /
        Real.sqrt (Nat.mixedRadixEval m d) ≤
      ((Set.mixedRadixOddSet m).natCount
          (Nat.mixedRadixEval m d + Nat.mixedRadixProd m (2 * j + 1)) : ℝ) /
        Real.sqrt (Nat.mixedRadixEval m d + Nat.mixedRadixProd m (2 * j + 1)) := by
  let y := Nat.mixedRadixEval m d
  let a := (Set.mixedRadixOddSet m).natCount y
  let da := ∏ i ∈ Finset.range j, m (2 * i + 1)
  let dy := Nat.mixedRadixProd m (2 * j + 1)
  have hy_pos : 0 < y := by
    have hge := Nat.mixedRadixEval_odd_ge m d k
    have hP_pos : 0 < Nat.mixedRadixProd m (2 * k + 1) :=
      Nat.mixedRadixProd_pos fun i _ ↦ by have := hm i; omega
    exact (Nat.mul_pos hk_pos hP_pos).trans_le hge
  have ha_pos : 0 < a :=
    Set.natCount_pos_of_mem_le (Set.mem_mixedRadixOddSet_iff.mpr ⟨d, hd_lt, hd_even, rfl⟩) le_rfl
  have hmul : a * dy ≤ 2 * y * da := by
    have ha_le : a ≤ (d (2 * k + 1) + 1) * ∏ i ∈ Finset.range k, m (2 * i + 1) :=
      Set.natCount_mixedRadixOddSet_le hm hd_lt hd_even hk_top
    have heven_le : ∏ i ∈ Finset.range (j + 1), m (2 * i) ≤
        ∏ i ∈ Finset.range (k + 1), m (2 * i) :=
      prod_range_le_of_le (fun i ↦ by have := hm (2 * i); omega) (Nat.succ_le_succ hjk)
    have hprod_le :
        a * ∏ i ∈ Finset.range (j + 1), m (2 * i) ≤
          (d (2 * k + 1) + 1) * Nat.mixedRadixProd m (2 * k + 1) := by
      calc a * ∏ i ∈ Finset.range (j + 1), m (2 * i)
          ≤ ((d (2 * k + 1) + 1) * ∏ i ∈ Finset.range k, m (2 * i + 1)) *
              ∏ i ∈ Finset.range (k + 1), m (2 * i) := Nat.mul_le_mul ha_le heven_le
        _ = (d (2 * k + 1) + 1) *
              ((∏ i ∈ Finset.range (k + 1), m (2 * i)) *
                ∏ i ∈ Finset.range k, m (2 * i + 1)) := by ring
        _ = (d (2 * k + 1) + 1) * Nat.mixedRadixProd m (2 * k + 1) := by
            rw [mixedRadixProd_two_mul_add_one]
    have htwo : (d (2 * k + 1) + 1) * Nat.mixedRadixProd m (2 * k + 1) ≤ 2 * y := by
      calc (d (2 * k + 1) + 1) * Nat.mixedRadixProd m (2 * k + 1)
          ≤ (2 * d (2 * k + 1)) * Nat.mixedRadixProd m (2 * k + 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (d (2 * k + 1) * Nat.mixedRadixProd m (2 * k + 1)) := by ring
        _ ≤ 2 * y := Nat.mul_le_mul_left 2 (Nat.mixedRadixEval_odd_ge m d k)
    calc a * dy = a * ((∏ i ∈ Finset.range (j + 1), m (2 * i)) * da) := by
          dsimp [dy, da]; rw [mixedRadixProd_two_mul_add_one]
      _ = (a * ∏ i ∈ Finset.range (j + 1), m (2 * i)) * da := by ring
      _ ≤ 2 * y * da := Nat.mul_le_mul_right da (hprod_le.trans htwo)
  rw [Set.natCount_mixedRadixOddSet_add_step hm hd_lt hd_even hprefix hj]
  exact nat_div_sqrt_le_add_of_mul_le ha_pos hy_pos hmul

/-- Peak upper bound for `Set.mixedRadixEvenSet`: every positive element `Nat.mixedRadixEval m d`
with top nonzero even digit at index `2 * k` satisfies `A(a) / √a ≤ evenPeakRatio m (k + 1)`. -/
theorem natCount_mixedRadixEvenSet_div_sqrt_le_evenPeakRatio {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {d : ℕ →₀ ℕ} (hd_lt : ∀ i, d i < m i) (hd_odd : ∀ i, d (2 * i + 1) = 0)
    {k : ℕ} (hk_pos : 1 ≤ d (2 * k)) (hk_top : ∀ i > k, d (2 * i) = 0) :
    ((Set.mixedRadixEvenSet m).natCount (Nat.mixedRadixEval m d) : ℝ) /
        Real.sqrt (Nat.mixedRadixEval m d) ≤
      evenPeakRatio m (k + 1) := by
  let deficit : (ℕ →₀ ℕ) → ℕ :=
    fun e ↦ ∑ i ∈ Finset.range (k + 1), (m (2 * i) - 1 - e (2 * i))
  have h : ∀ n : ℕ, ∀ e : ℕ →₀ ℕ,
      (∀ i, e i < m i) → (∀ i, e (2 * i + 1) = 0) → 1 ≤ e (2 * k) → (∀ i > k, e (2 * i) = 0) →
      deficit e = n →
      ((Set.mixedRadixEvenSet m).natCount (Nat.mixedRadixEval m e) : ℝ) /
          Real.sqrt (Nat.mixedRadixEval m e) ≤
        evenPeakRatio m (k + 1) := by
    intro n
    induction n with
    | zero =>
      intro e he_lt he_odd _ he_top hdef
      have hsat : ∀ i ∈ Finset.range (k + 1), e (2 * i) = m (2 * i) - 1 := fun i hi ↦ by
        have hterm : m (2 * i) - 1 - e (2 * i) = 0 :=
          (Finset.sum_eq_zero_iff.mp hdef) i hi
        have hle : e (2 * i) ≤ m (2 * i) - 1 := Nat.le_pred_of_lt (he_lt (2 * i))
        omega
      have hsupp : e.support ⊆ Finset.range (2 * (k + 1)) := fun r hr ↦ by
        rw [Finset.mem_range]
        by_contra hge
        have hge' : 2 * (k + 1) ≤ r := Nat.not_lt.mp hge
        rcases Nat.even_or_odd r with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [← two_mul] at hr
          exact (Finsupp.mem_support_iff.mp hr) (he_top i (by omega))
        · exact (Finsupp.mem_support_iff.mp hr) (he_odd i)
      have heval : Nat.mixedRadixEval m e = Nat.mixedRadixEvenPrefixMax m (k + 1) := by
        rw [Nat.mixedRadixEval_def,
          Finsupp.sum_of_support_subset e hsupp
            (fun i c ↦ c * Nat.mixedRadixProd m i) (fun _ _ ↦ zero_mul _),
          sum_range_two_mul, Nat.mixedRadixEvenPrefixMax_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [he_odd i, zero_mul, add_zero, hsat i hi]
      rw [heval, ← evenPeakRatio_eq_natCount_div_sqrt hm (Nat.succ_pos k)]
    | succ n ih =>
      intro e he_lt he_odd hke_pos he_top hdef
      let S : Finset ℕ := (Finset.range (k + 1)).filter fun i ↦ e (2 * i) < m (2 * i) - 1
      have hS_ne : S.Nonempty := by
        by_contra hS_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        have hzero : deficit e = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have hnot : i ∉ S := hS_empty ▸ Finset.notMem_empty i
          simp only [S, Finset.mem_filter, hi, true_and, not_lt] at hnot
          omega
        omega
      let j := S.min' hS_ne
      have hj_mem : j ∈ S := S.min'_mem hS_ne
      have hj_lt_k : j < k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
      have hj_lt : e (2 * j) < m (2 * j) - 1 := (Finset.mem_filter.mp hj_mem).2
      have hjk : j ≤ k := Nat.lt_succ_iff.mp hj_lt_k
      have hprefix : ∀ i < j, e (2 * i) = m (2 * i) - 1 := fun i hij ↦ by
        have hi_mem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (lt_trans hij hj_lt_k)
        have hi_not : i ∉ S := fun hiS ↦ (Nat.not_le.mpr hij) (S.min'_le i hiS)
        simp only [S, Finset.mem_filter, hi_mem, true_and, not_lt] at hi_not
        have hle : e (2 * i) ≤ m (2 * i) - 1 := Nat.le_pred_of_lt (he_lt (2 * i))
        omega
      let e' : ℕ →₀ ℕ := e + Finsupp.single (2 * j) 1
      have he'_lt : ∀ i, e' i < m i := fun i ↦ by
        dsimp only [e']; rw [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · rw [add_zero]; exact he_lt i
      have he'_odd : ∀ i, e' (2 * i + 1) = 0 := fun i ↦ by
        dsimp only [e']; rw [Finsupp.add_apply, Finsupp.single_apply]
        simp [show 2 * j ≠ 2 * i + 1 by omega, he_odd i]
      have hke'_pos : 1 ≤ e' (2 * k) := by
        dsimp only [e']; rw [Finsupp.add_apply]; omega
      have he'_top : ∀ i > k, e' (2 * i) = 0 := fun i hi ↦ by
        dsimp only [e']; rw [Finsupp.add_apply, Finsupp.single_apply]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero, he_top i hi]
      have hdef' : deficit e' = n := by
        have h1 := Finset.add_sum_erase (Finset.range (k + 1))
          (fun i ↦ m (2 * i) - 1 - e (2 * i)) (Finset.mem_range.mpr hj_lt_k)
        have h2 := Finset.add_sum_erase (Finset.range (k + 1))
          (fun i ↦ m (2 * i) - 1 - e' (2 * i)) (Finset.mem_range.mpr hj_lt_k)
        have herase :
            ∑ i ∈ (Finset.range (k + 1)).erase j, (m (2 * i) - 1 - e' (2 * i)) =
              ∑ i ∈ (Finset.range (k + 1)).erase j, (m (2 * i) - 1 - e (2 * i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          dsimp only [e']
          rw [Finsupp.add_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
        have hj_eq : e' (2 * j) = e (2 * j) + 1 := by
          dsimp only [e']; rw [Finsupp.add_apply, Finsupp.single_apply]; simp
        dsimp only [deficit] at hdef ⊢
        omega
      have hstep :=
        natCount_mixedRadixEvenSet_div_sqrt_step_le hm he_lt he_odd hjk hke_pos he_top hprefix hj_lt
      have heval' :
          Nat.mixedRadixEval m e' = Nat.mixedRadixEval m e + Nat.mixedRadixProd m (2 * j) := by
        dsimp only [e']; rw [mixedRadixEval_add, Nat.mixedRadixEval_single, one_mul]
      have hih := ih e' he'_lt he'_odd hke'_pos he'_top hdef'
      rw [heval', Nat.cast_add] at hih
      exact hstep.trans hih
  exact h (deficit d) d hd_lt hd_odd hk_pos hk_top rfl

/-- Peak upper bound for `Set.mixedRadixOddSet`: every positive element `Nat.mixedRadixEval m d`
with top nonzero odd digit at index `2 * k + 1` satisfies
`B(a) / √a ≤ oddPeakRatio m (k + 1)`. -/
theorem natCount_mixedRadixOddSet_div_sqrt_le_oddPeakRatio {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {d : ℕ →₀ ℕ} (hd_lt : ∀ i, d i < m i) (hd_even : ∀ i, d (2 * i) = 0)
    {k : ℕ} (hk_pos : 1 ≤ d (2 * k + 1)) (hk_top : ∀ i > k, d (2 * i + 1) = 0) :
    ((Set.mixedRadixOddSet m).natCount (Nat.mixedRadixEval m d) : ℝ) /
        Real.sqrt (Nat.mixedRadixEval m d) ≤
      oddPeakRatio m (k + 1) := by
  let deficit : (ℕ →₀ ℕ) → ℕ :=
    fun e ↦ ∑ i ∈ Finset.range (k + 1), (m (2 * i + 1) - 1 - e (2 * i + 1))
  have h : ∀ n : ℕ, ∀ e : ℕ →₀ ℕ,
      (∀ i, e i < m i) → (∀ i, e (2 * i) = 0) → 1 ≤ e (2 * k + 1) →
      (∀ i > k, e (2 * i + 1) = 0) → deficit e = n →
      ((Set.mixedRadixOddSet m).natCount (Nat.mixedRadixEval m e) : ℝ) /
          Real.sqrt (Nat.mixedRadixEval m e) ≤
        oddPeakRatio m (k + 1) := by
    intro n
    induction n with
    | zero =>
      intro e he_lt he_even _ he_top hdef
      have hsat : ∀ i ∈ Finset.range (k + 1), e (2 * i + 1) = m (2 * i + 1) - 1 := fun i hi ↦ by
        have hterm : m (2 * i + 1) - 1 - e (2 * i + 1) = 0 :=
          (Finset.sum_eq_zero_iff.mp hdef) i hi
        have hle : e (2 * i + 1) ≤ m (2 * i + 1) - 1 := Nat.le_pred_of_lt (he_lt (2 * i + 1))
        omega
      have hsupp : e.support ⊆ Finset.range (2 * (k + 1)) := fun r hr ↦ by
        rw [Finset.mem_range]
        by_contra hge
        have hge' : 2 * (k + 1) ≤ r := Nat.not_lt.mp hge
        rcases Nat.even_or_odd r with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [← two_mul] at hr
          exact (Finsupp.mem_support_iff.mp hr) (he_even i)
        · exact (Finsupp.mem_support_iff.mp hr) (he_top i (by omega))
      have heval : Nat.mixedRadixEval m e = Nat.mixedRadixOddPrefixMax m (k + 1) := by
        rw [Nat.mixedRadixEval_def,
          Finsupp.sum_of_support_subset e hsupp
            (fun i c ↦ c * Nat.mixedRadixProd m i) (fun _ _ ↦ zero_mul _),
          sum_range_two_mul, Nat.mixedRadixOddPrefixMax_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [he_even i, zero_mul, zero_add, hsat i hi]
      rw [heval, ← oddPeakRatio_eq_natCount_div_sqrt hm (Nat.succ_pos k)]
    | succ n ih =>
      intro e he_lt he_even hke_pos he_top hdef
      let S : Finset ℕ := (Finset.range (k + 1)).filter fun i ↦ e (2 * i + 1) < m (2 * i + 1) - 1
      have hS_ne : S.Nonempty := by
        by_contra hS_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        have hzero : deficit e = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have hnot : i ∉ S := hS_empty ▸ Finset.notMem_empty i
          simp only [S, Finset.mem_filter, hi, true_and, not_lt] at hnot
          omega
        omega
      let j := S.min' hS_ne
      have hj_mem : j ∈ S := S.min'_mem hS_ne
      have hj_lt_k : j < k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
      have hj_lt : e (2 * j + 1) < m (2 * j + 1) - 1 := (Finset.mem_filter.mp hj_mem).2
      have hjk : j ≤ k := Nat.lt_succ_iff.mp hj_lt_k
      have hprefix : ∀ i < j, e (2 * i + 1) = m (2 * i + 1) - 1 := fun i hij ↦ by
        have hi_mem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (lt_trans hij hj_lt_k)
        have hi_not : i ∉ S := fun hiS ↦ (Nat.not_le.mpr hij) (S.min'_le i hiS)
        simp only [S, Finset.mem_filter, hi_mem, true_and, not_lt] at hi_not
        have hle : e (2 * i + 1) ≤ m (2 * i + 1) - 1 := Nat.le_pred_of_lt (he_lt (2 * i + 1))
        omega
      let e' : ℕ →₀ ℕ := e + Finsupp.single (2 * j + 1) 1
      have he'_lt : ∀ i, e' i < m i := fun i ↦ by
        dsimp only [e']; rw [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · rw [add_zero]; exact he_lt i
      have he'_even : ∀ i, e' (2 * i) = 0 := fun i ↦ by
        dsimp only [e']; rw [Finsupp.add_apply, Finsupp.single_apply]
        simp [show 2 * j + 1 ≠ 2 * i by omega, he_even i]
      have hke'_pos : 1 ≤ e' (2 * k + 1) := by
        dsimp only [e']; rw [Finsupp.add_apply]; omega
      have he'_top : ∀ i > k, e' (2 * i + 1) = 0 := fun i hi ↦ by
        dsimp only [e']; rw [Finsupp.add_apply, Finsupp.single_apply]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero, he_top i hi]
      have hdef' : deficit e' = n := by
        have h1 := Finset.add_sum_erase (Finset.range (k + 1))
          (fun i ↦ m (2 * i + 1) - 1 - e (2 * i + 1)) (Finset.mem_range.mpr hj_lt_k)
        have h2 := Finset.add_sum_erase (Finset.range (k + 1))
          (fun i ↦ m (2 * i + 1) - 1 - e' (2 * i + 1)) (Finset.mem_range.mpr hj_lt_k)
        have herase :
            ∑ i ∈ (Finset.range (k + 1)).erase j, (m (2 * i + 1) - 1 - e' (2 * i + 1)) =
              ∑ i ∈ (Finset.range (k + 1)).erase j, (m (2 * i + 1) - 1 - e (2 * i + 1)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          dsimp only [e']
          rw [Finsupp.add_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
        have hj_eq : e' (2 * j + 1) = e (2 * j + 1) + 1 := by
          dsimp only [e']; rw [Finsupp.add_apply, Finsupp.single_apply]; simp
        dsimp only [deficit] at hdef ⊢
        omega
      have hstep :=
        natCount_mixedRadixOddSet_div_sqrt_step_le hm he_lt he_even hjk hke_pos he_top hprefix hj_lt
      have heval' :
          Nat.mixedRadixEval m e' = Nat.mixedRadixEval m e + Nat.mixedRadixProd m (2 * j + 1) := by
        dsimp only [e']; rw [mixedRadixEval_add, Nat.mixedRadixEval_single, one_mul]
      have hih := ih e' he'_lt he'_even hke'_pos he'_top hdef'
      rw [heval', Nat.cast_add] at hih
      exact hstep.trans hih
  exact h (deficit d) d hd_lt hd_even hk_pos hk_top rfl

private lemma limsup_ereal_eq_peak {u : ℝ → ℝ} {v : ℕ → ℝ} {p : ℕ → ℝ}
    (hp : Filter.Tendsto p Filter.atTop Filter.atTop)
    (huv_eq : ∀ s ≥ 1, v s = u (p s))
    (hub : ∀ K : ℕ, ∃ X : ℝ, ∀ x ≥ X, ∃ s ≥ K, u x ≤ v s) :
    Filter.limsup (fun x : ℝ ↦ ((u x : ℝ) : EReal)) Filter.atTop =
      Filter.limsup (fun s : ℕ ↦ ((v s : ℝ) : EReal)) Filter.atTop := by
  apply le_antisymm
  · rw [Filter.limsup_le_iff]
    intro y hy
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hy)
    obtain ⟨X, hX⟩ := hub K
    refine Filter.eventually_atTop.mpr ⟨X, fun x hx ↦ ?_⟩
    obtain ⟨s, hsK, hle⟩ := hX x hx
    exact lt_of_le_of_lt (EReal.coe_le_coe hle) (hK s hsK)
  · rw [Filter.limsup_le_iff]
    intro y hy
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hy)
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hp (Filter.Ici_mem_atTop X))
    refine Filter.eventually_atTop.mpr ⟨max S 1, fun s hs ↦ ?_⟩
    rw [huv_eq s (le_trans (le_max_right _ _) hs)]
    exact hX (p s) (hS s (le_trans (le_max_left _ _) hs))

private lemma realCount_eq_natCount_max_of_mem_le {A : Set ℕ} {a₀ : ℕ} (ha₀ : a₀ ∈ A)
    {x : ℝ} (hx : (a₀ : ℝ) ≤ x) :
    ∃ a ∈ A, a₀ ≤ a ∧ (a : ℝ) ≤ x ∧ A.realCount x = A.natCount a ∧
      (∀ z ∈ A, (z : ℝ) ≤ x → z ≤ a) := by
  classical
  have hx0 : 0 ≤ x := (Nat.cast_nonneg a₀).trans hx
  have ha₀_fl : a₀ ≤ ⌊x⌋₊ := Nat.le_floor hx
  let S : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter (· ∈ A)
  have hS_ne : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha₀_fl, ha₀⟩⟩
  let a := S.max' hS_ne
  have ha_mem : a ∈ S := S.max'_mem hS_ne
  have ha_fl : a ≤ ⌊x⌋₊ := Finset.mem_Iic.mp (Finset.mem_filter.mp ha_mem).1
  have ha_A : a ∈ A := (Finset.mem_filter.mp ha_mem).2
  have ha₀_le : a₀ ≤ a := S.le_max' a₀ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha₀_fl, ha₀⟩)
  have ha_x : (a : ℝ) ≤ x := (Nat.cast_le.mpr ha_fl).trans (Nat.floor_le hx0)
  have hdisj : Disjoint A (Set.Ioc a ⌊x⌋₊) := Set.disjoint_left.mpr fun z hzA ⟨haz, hzfl⟩ ↦
    (Nat.not_le.mpr haz) (S.le_max' z (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hzfl, hzA⟩))
  refine ⟨a, ha_A, ha₀_le, ha_x, ?_, fun z hzA hzx ↦ ?_⟩
  · rw [Set.realCount_eq_natCount_floor A hx0]
    exact Set.natCount_eq_of_disjoint_Ioc ha_fl hdisj
  · exact S.le_max' z (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor hzx), hzA⟩)

/-- Equality of `EReal` upper limits between `(Set.mixedRadixEvenSet m).realCount x / √x` and
`evenPeakRatio m s`. -/
theorem limsup_even_div_sqrt_eq {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    Filter.limsup
        (fun x : ℝ ↦
          ((((Set.mixedRadixEvenSet m).realCount x : ℝ) / Real.sqrt x : ℝ) : EReal))
        Filter.atTop =
      Filter.limsup (fun s : ℕ ↦ ((evenPeakRatio m s : ℝ) : EReal)) Filter.atTop := by
  refine limsup_ereal_eq_peak
    (p := fun s ↦ (Nat.mixedRadixEvenPrefixMax m s : ℝ))
    (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_mixedRadixEvenPrefixMax_atTop hm))
    (fun s hs ↦ ?_) (fun K ↦ ?_)
  · rw [evenPeakRatio_eq_natCount_div_sqrt hm hs, Set.realCount_natCast]
  · refine ⟨max 1 (Nat.mixedRadixProd m (2 * K) : ℝ), fun x hx ↦ ?_⟩
    have hx1 : (1 : ℝ) ≤ x := (le_max_left _ _).trans hx
    have hxP : (Nat.mixedRadixProd m (2 * K) : ℝ) ≤ x := (le_max_right _ _).trans hx
    have h1_mem : 1 ∈ Set.mixedRadixEvenSet m := by
      refine Set.mem_mixedRadixEvenSet_iff.mpr ⟨Finsupp.single 0 1, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · rw [Finsupp.single_apply]; split_ifs with h
        · subst h; have := hm 0; omega
        · have := hm i; omega
      · rw [Finsupp.single_apply]; simp
      · rw [Nat.mixedRadixEval_single, Nat.mixedRadixProd_zero, mul_one]
    have hP_mem : Nat.mixedRadixProd m (2 * K) ∈ Set.mixedRadixEvenSet m := by
      refine Set.mem_mixedRadixEvenSet_iff.mpr
        ⟨Finsupp.single (2 * K) 1, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · rw [Finsupp.single_apply]; split_ifs with h
        · have := hm i; omega
        · have := hm i; omega
      · rw [Finsupp.single_apply]; simp [show 2 * K ≠ 2 * i + 1 by omega]
      · rw [Nat.mixedRadixEval_single, one_mul]
    obtain ⟨a, ha_mem, ha_ge1, ha_le_x, hrc, hmax⟩ :=
      realCount_eq_natCount_max_of_mem_le h1_mem (by exact_mod_cast hx1)
    obtain ⟨d, hd_lt, hd_odd, hd_eval⟩ := Set.mem_mixedRadixEvenSet_iff.mp ha_mem
    have hd_ne : d ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.mixedRadixEval_zero] at hd_eval; omega
    have hsupp_ne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd_ne
    let jMax := d.support.max' hsupp_ne
    have hjMax_mem : jMax ∈ d.support := d.support.max'_mem hsupp_ne
    have hjMax_even : Even jMax := by
      rcases Nat.even_or_odd jMax with hev | ⟨i, hodd⟩
      · exact hev
      · exfalso; exact (Finsupp.mem_support_iff.mp hjMax_mem) (hodd ▸ hd_odd i)
    obtain ⟨k, hk_eq⟩ := hjMax_even
    have hk_2 : jMax = 2 * k := by omega
    have hk_pos : 1 ≤ d (2 * k) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hk_2 ▸ hjMax_mem))
    have hk_top : ∀ i > k, d (2 * i) = 0 := fun i hi ↦ by
      by_contra hne
      have hle := d.support.le_max' (2 * i) (Finsupp.mem_support_iff.mpr hne)
      change 2 * i ≤ jMax at hle
      omega
    have hk_ge_K : K ≤ k + 1 := by
      by_contra hlt
      have hk_lt : k < K := by omega
      have ha_lt_P : a < Nat.mixedRadixProd m (2 * K) := by
        have hsupp_bound : ∀ r ≥ 2 * k + 1, d r = 0 := fun r hr ↦ by
          rcases Nat.even_or_odd r with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [← two_mul]; exact hk_top i (by omega)
          · exact hd_odd i
        have hlt_prod := Nat.mixedRadixEval_lt_mixedRadixProd hd_lt hsupp_bound
          fun i _ ↦ by have := hm i; omega
        have hmono := Nat.mixedRadixProd_mono (m := m) (fun i ↦ by have := hm i; omega)
          (show 2 * k + 1 ≤ 2 * K by omega)
        exact hd_eval ▸ lt_of_lt_of_le hlt_prod hmono
      have hP_le_a : Nat.mixedRadixProd m (2 * K) ≤ a := hmax _ hP_mem hxP
      omega
    refine ⟨k + 1, hk_ge_K, ?_⟩
    have ha_pos_R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_ge1
    have hsqrt_le : Real.sqrt (a : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt ha_le_x
    have hdiv_le :
        ((Set.mixedRadixEvenSet m).realCount x : ℝ) / Real.sqrt x ≤
          ((Set.mixedRadixEvenSet m).natCount a : ℝ) / Real.sqrt (a : ℝ) := by
      rw [hrc]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr ha_pos_R) hsqrt_le
    have hpeak := natCount_mixedRadixEvenSet_div_sqrt_le_evenPeakRatio hm hd_lt hd_odd hk_pos hk_top
    rw [hd_eval] at hpeak
    exact hdiv_le.trans hpeak

/-- Equality of `EReal` upper limits between `(Set.mixedRadixOddSet m).realCount x / √x` and
`oddPeakRatio m s`. -/
theorem limsup_odd_div_sqrt_eq {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    Filter.limsup
        (fun x : ℝ ↦
          ((((Set.mixedRadixOddSet m).realCount x : ℝ) / Real.sqrt x : ℝ) : EReal))
        Filter.atTop =
      Filter.limsup (fun s : ℕ ↦ ((oddPeakRatio m s : ℝ) : EReal)) Filter.atTop := by
  refine limsup_ereal_eq_peak
    (p := fun s ↦ (Nat.mixedRadixOddPrefixMax m s : ℝ))
    (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_mixedRadixOddPrefixMax_atTop hm))
    (fun s hs ↦ ?_) (fun K ↦ ?_)
  · rw [oddPeakRatio_eq_natCount_div_sqrt hm hs, Set.realCount_natCast]
  · refine ⟨(Nat.mixedRadixProd m (2 * K + 1) : ℝ), fun x hxP ↦ ?_⟩
    have hm0_mem : m 0 ∈ Set.mixedRadixOddSet m := by
      refine Set.mem_mixedRadixOddSet_iff.mpr ⟨Finsupp.single 1 1, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · rw [Finsupp.single_apply]; split_ifs with h
        · subst h; have := hm 1; omega
        · have := hm i; omega
      · rw [Finsupp.single_apply]; simp [show 1 ≠ 2 * i by omega]
      · rw [Nat.mixedRadixEval_single, Nat.mixedRadixProd_succ, Nat.mixedRadixProd_zero,
          one_mul, one_mul]
    have hm0_le_P : m 0 ≤ Nat.mixedRadixProd m (2 * K + 1) := by
      have h1 : m 0 = Nat.mixedRadixProd m 1 := by
        rw [Nat.mixedRadixProd_succ, Nat.mixedRadixProd_zero, one_mul]
      rw [h1]
      exact Nat.mixedRadixProd_mono (m := m) (fun i ↦ by have := hm i; omega) (by omega)
    have hxm0 : (m 0 : ℝ) ≤ x := (Nat.cast_le.mpr hm0_le_P).trans hxP
    have hP_mem : Nat.mixedRadixProd m (2 * K + 1) ∈ Set.mixedRadixOddSet m := by
      refine Set.mem_mixedRadixOddSet_iff.mpr
        ⟨Finsupp.single (2 * K + 1) 1, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · rw [Finsupp.single_apply]; split_ifs with h
        · have := hm i; omega
        · have := hm i; omega
      · rw [Finsupp.single_apply]; simp [show 2 * K + 1 ≠ 2 * i by omega]
      · rw [Nat.mixedRadixEval_single, one_mul]
    obtain ⟨a, ha_mem, ha_ge_m0, ha_le_x, hrc, hmax⟩ :=
      realCount_eq_natCount_max_of_mem_le hm0_mem hxm0
    have ha_pos : 0 < a := lt_of_lt_of_le (by have := hm 0; omega) ha_ge_m0
    obtain ⟨d, hd_lt, hd_even, hd_eval⟩ := Set.mem_mixedRadixOddSet_iff.mp ha_mem
    have hd_ne : d ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.mixedRadixEval_zero] at hd_eval; omega
    have hsupp_ne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd_ne
    let jMax := d.support.max' hsupp_ne
    have hjMax_mem : jMax ∈ d.support := d.support.max'_mem hsupp_ne
    have hjMax_odd : Odd jMax := by
      rcases Nat.even_or_odd jMax with ⟨i, hev⟩ | hodd
      · exfalso
        have h2 : jMax = 2 * i := by omega
        exact (Finsupp.mem_support_iff.mp hjMax_mem) (h2 ▸ hd_even i)
      · exact hodd
    obtain ⟨k, hk_eq⟩ := hjMax_odd
    have hk_pos : 1 ≤ d (2 * k + 1) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hk_eq ▸ hjMax_mem))
    have hk_top : ∀ i > k, d (2 * i + 1) = 0 := fun i hi ↦ by
      by_contra hne
      have hle := d.support.le_max' (2 * i + 1) (Finsupp.mem_support_iff.mpr hne)
      change 2 * i + 1 ≤ jMax at hle
      omega
    have hk_ge_K : K ≤ k + 1 := by
      by_contra hlt
      have hk_lt : k < K := by omega
      have ha_lt_P : a < Nat.mixedRadixProd m (2 * K + 1) := by
        have hsupp_bound : ∀ r ≥ 2 * k + 2, d r = 0 := fun r hr ↦ by
          rcases Nat.even_or_odd r with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [← two_mul]; exact hd_even i
          · exact hk_top i (by omega)
        have hlt_prod := Nat.mixedRadixEval_lt_mixedRadixProd hd_lt hsupp_bound
          fun i _ ↦ by have := hm i; omega
        have hmono := Nat.mixedRadixProd_mono (m := m) (fun i ↦ by have := hm i; omega)
          (show 2 * k + 2 ≤ 2 * K + 1 by omega)
        exact hd_eval ▸ lt_of_lt_of_le hlt_prod hmono
      have hP_le_a : Nat.mixedRadixProd m (2 * K + 1) ≤ a := hmax _ hP_mem hxP
      omega
    refine ⟨k + 1, hk_ge_K, ?_⟩
    have ha_pos_R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have hsqrt_le : Real.sqrt (a : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt ha_le_x
    have hdiv_le :
        ((Set.mixedRadixOddSet m).realCount x : ℝ) / Real.sqrt x ≤
          ((Set.mixedRadixOddSet m).natCount a : ℝ) / Real.sqrt (a : ℝ) := by
      rw [hrc]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr ha_pos_R) hsqrt_le
    have hpeak := natCount_mixedRadixOddSet_div_sqrt_le_oddPeakRatio hm hd_lt hd_even hk_pos hk_top
    rw [hd_eval] at hpeak
    exact hdiv_le.trans hpeak

end MonotonicityAndLimsup

/-! ### 3. Exact `sxValue` formula for mixed-radix perfect additive complements -/

section TheoremThree

/-- Exact `EReal` formula for `sxValue (Set.mixedRadixEvenSet m) (Set.mixedRadixOddSet m)` when
`∀ i, 2 ≤ m i`, as `limsup_{s → ∞} max (evenPeakRatio m s) (oddPeakRatio m s)`. -/
theorem sxValue_mixedRadix {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    sxValue (Set.mixedRadixEvenSet m) (Set.mixedRadixOddSet m) =
      Filter.limsup (fun s : ℕ ↦ ((max (evenPeakRatio m s) (oddPeakRatio m s) : ℝ) : EReal))
        Filter.atTop := by
  rw [sxValue_eq_max_limsup, limsup_even_div_sqrt_eq hm, limsup_odd_div_sqrt_eq hm]
  have hfun :
      (fun s : ℕ ↦ ((max (evenPeakRatio m s) (oddPeakRatio m s) : ℝ) : EReal)) =
        fun s : ℕ ↦ max ((evenPeakRatio m s : ℝ) : EReal) ((oddPeakRatio m s : ℝ) : EReal) := by
    funext s
    exact EReal.coe_strictMono.monotone.map_max
  rw [hfun, limsup_max]

/-- Shifted-index (`s + 1`) form of `sxValue_mixedRadix`, where every peak ratio is strictly
positive. -/
theorem sxValue_mixedRadix_succ {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    sxValue (Set.mixedRadixEvenSet m) (Set.mixedRadixOddSet m) =
      Filter.limsup
        (fun s : ℕ ↦ ((max (evenPeakRatio m (s + 1)) (oddPeakRatio m (s + 1)) : ℝ) : EReal))
        Filter.atTop := by
  rw [sxValue_mixedRadix hm]
  change Filter.limsup (fun s : ℕ ↦ ((max (evenPeakRatio m s) (oddPeakRatio m s) : ℝ) : EReal))
      Filter.atTop =
    Filter.limsup
      ((fun s : ℕ ↦ ((max (evenPeakRatio m s) (oddPeakRatio m s) : ℝ) : EReal)) ∘ (· + 1))
      Filter.atTop
  rw [Filter.limsup_comp, Filter.map_add_atTop_eq_nat 1]

/-- Swapped-order form of `sxValue_mixedRadix` for `(mixedRadixOddSet m, mixedRadixEvenSet m)`. -/
theorem sxValue_mixedRadix_symm {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    sxValue (Set.mixedRadixOddSet m) (Set.mixedRadixEvenSet m) =
      Filter.limsup (fun s : ℕ ↦ ((max (evenPeakRatio m s) (oddPeakRatio m s) : ℝ) : EReal))
        Filter.atTop := by
  rw [sxValue_comm, sxValue_mixedRadix hm]

private lemma peakRatio_nonneg (m : ℕ → ℕ) (s : ℕ) :
    0 ≤ max (evenPeakRatio m s) (oddPeakRatio m s) :=
  le_max_of_le_left (by
    rw [evenPeakRatio_def]
    exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Real.sqrt_nonneg _))

/-- Guarded `ℝ` version of `sxValue_mixedRadix` when `max (evenPeakRatio m s) (oddPeakRatio m s)`
is eventually bounded above as `s → ∞`. -/
theorem sxValue_mixedRadix_real {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun s : ℕ ↦ max (evenPeakRatio m s) (oddPeakRatio m s))) :
    sxValue (Set.mixedRadixEvenSet m) (Set.mixedRadixOddSet m) =
      ((Filter.limsup (fun s : ℕ ↦ max (evenPeakRatio m s) (oddPeakRatio m s))
        Filter.atTop : ℝ) : EReal) := by
  let g : ℕ → ℝ := fun s ↦ max (evenPeakRatio m s) (oddPeakRatio m s)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop g :=
    Filter.IsCoboundedUnder.of_frequently_ge
      (Filter.Frequently.of_forall (peakRatio_nonneg m))
  rw [sxValue_mixedRadix hm]
  apply le_antisymm
  · rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact (not_lt_of_ge (EReal.bot_lt_coe _).le hy).elim
    | coe r =>
      have hlt : Filter.limsup g Filter.atTop < r := EReal.coe_lt_coe_iff.mp hy
      exact (Filter.eventually_lt_of_limsup_lt hlt hb).mono fun _ hx ↦
        EReal.coe_lt_coe_iff.mpr hx
    | top => exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  · rw [Filter.le_limsup_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact Filter.Frequently.of_forall fun _ ↦ EReal.bot_lt_coe _
    | coe r =>
      have hlt : r < Filter.limsup g Filter.atTop := EReal.coe_lt_coe_iff.mp hy
      exact (Filter.frequently_lt_of_lt_limsup hcob hlt).mono fun _ hx ↦
        EReal.coe_lt_coe_iff.mpr hx
    | top => exact (not_lt_of_ge (EReal.coe_lt_top _).le hy).elim

/-- Finiteness of `sxValue` on mixed-radix complements holds if and only if the peak ratio
sequence is eventually bounded above. -/
theorem sxValue_mixedRadix_lt_top_iff_isBoundedUnder {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    sxValue (Set.mixedRadixEvenSet m) (Set.mixedRadixOddSet m) < ⊤ ↔
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun s : ℕ ↦ max (evenPeakRatio m s) (oddPeakRatio m s)) := by
  constructor
  · intro hlt
    rw [sxValue_mixedRadix hm] at hlt
    set L :=
      Filter.limsup (fun s : ℕ ↦ ((max (evenPeakRatio m s) (oddPeakRatio m s) : ℝ) : EReal))
        Filter.atTop
    have hex : ∃ M : ℝ, L < (M : EReal) := by
      have hne : L ≠ ⊤ := hlt.ne
      rcases eq_or_ne L ⊥ with hbot | hbot
      · exact ⟨0, hbot ▸ EReal.bot_lt_coe 0⟩
      · refine ⟨L.toReal + 1, ?_⟩
        conv_lhs => rw [← EReal.coe_toReal hne hbot]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨M, hM⟩ := hex
    refine ⟨M, (Filter.eventually_lt_of_limsup_lt hM).mono fun s hs ↦ ?_⟩
    exact (EReal.coe_lt_coe_iff.mp hs).le
  · intro hb
    rw [sxValue_mixedRadix_real hm hb]
    exact EReal.coe_lt_top _

end TheoremThree

end Papers.arxiv_2210_09680
