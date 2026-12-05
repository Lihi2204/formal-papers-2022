module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang-Yu Ma, "A Note on Additive
   Complements", arXiv:2205.04128, https://arxiv.org/abs/2205.04128. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04128.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Alternating Sums, Quotients, and Limit Bridges for `arxiv-2205.04128`

This module establishes bounds on finite alternating sums of antitone nonnegative sequences,
bounds and asymptotic equivalence for `D_k` and `D_k^*`, exact quotient formulas for `y_k / a_{2k}`
and `z_k / a_{2k+1}`, and real/`EReal` `limsup` and excess-count bridges.

## Main declarations

- `Papers.arxiv_2205_04128.alternating_antitone_sum_bounds`,
  `Papers.arxiv_2205_04128.alternating_antitone_sum_ge_two`: bounds on finite alternating sums.
- `Papers.arxiv_2205_04128.IsAdmissibleRadix.termD_bounds`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.termD_ge_two_terms`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.termDStar_bounds`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.tendsto_termD_sub_termDStar`: bounds and convergence
  for `D_k` and `D_k^*`.
- `Papers.arxiv_2205_04128.IsAdmissibleRadix.seqY_div_seqA`,
  `Papers.arxiv_2205_04128.IsAdmissibleRadix.seqZ_div_seqA`: exact identities
  `y_k / a_{2k} = 1 + D_{2k}^*` and `z_k / a_{2k+1} = 1 + D_{2k+1}^*`.
- `Papers.arxiv_2205_04128.infinite_real_excess_eq_one_iff_nat`,
  `Papers.arxiv_2205_04128.limsup_coe_ereal_eq`,
  `Papers.arxiv_2205_04128.limsup_real_of_ereal_eq`,
  `Papers.arxiv_2205_04128.limsup_two_div_one_add_of_ge_and_subseq`: counting-excess equivalence
  and `EReal`/`ℝ` `limsup` evaluation tools.

## Source correspondence

Supports the `D_k` bounds and `D_k^*` identities used throughout Sections 2 and 3 of
`main.tex` (`arXiv:2205.04128`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_04128

open Filter

/-! ### 1. Finite alternating sums and bounds for `D_k` and `D_k^*` -/

section AlternatingBounds

private lemma alt_sum_add_two (u : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 2), (-1 : ℝ) ^ i * u i =
      (u 0 - u 1) + ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * u (i + 2) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul]
  have hpow : ∀ i : ℕ, (-1 : ℝ) ^ (i + 1 + 1) = (-1 : ℝ) ^ i := fun i ↦ by
    rw [pow_succ, pow_succ]; ring
  have h1 : (-1 : ℝ) ^ (0 + 1) = -1 := by norm_num
  simp_rw [hpow]
  rw [h1]
  ring

/-- General nonnegativity and upper bound for finite alternating sums of antitone nonnegative
sequences: `0 ≤ ∑_{i < n} (-1)^i u_i ≤ u_0` (or `0` if `n = 0`). -/
theorem alternating_antitone_sum_bounds {u : ℕ → ℝ} (hu_nonneg : ∀ i, 0 ≤ u i)
    (hu_anti : ∀ i, u (i + 1) ≤ u i) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * u i ∧
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * u i ≤ if n = 0 then 0 else u 0 := by
  induction n using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rcases n with _ | _ | m
    · simp
    · simp [hu_nonneg 0]
    · have htail := ih m (by omega) (fun i ↦ hu_nonneg (i + 2)) (fun i ↦ hu_anti (i + 2))
      have hsplit := alt_sum_add_two u m
      have h01 : 0 ≤ u 0 - u 1 := sub_nonneg.mpr (hu_anti 0)
      have hpair : ∑ i ∈ Finset.range (m + 2), (-1 : ℝ) ^ i * u i ≤ u 0 := by
        rw [hsplit]
        by_cases hm : m = 0
        · subst hm; simp; linarith [hu_nonneg 1]
        · have hle : ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * u (i + 2) ≤ u 2 := by
            simpa [hm] using htail.2
          have h21 : u 2 ≤ u 1 := hu_anti 1
          linarith
      refine ⟨?_, ?_⟩
      · rw [hsplit]; linarith [htail.1]
      · simpa using hpair

/-- Two-term lower bound `u_0 - u_1 ≤ ∑_{i < n} (-1)^i u_i` for `n ≥ 2`. -/
theorem alternating_antitone_sum_ge_two {u : ℕ → ℝ} (hu_nonneg : ∀ i, 0 ≤ u i)
    (hu_anti : ∀ i, u (i + 1) ≤ u i) {n : ℕ} (hn : 2 ≤ n) :
    u 0 - u 1 ≤ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * u i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have htail := (alternating_antitone_sum_bounds (fun i ↦ hu_nonneg (i + 2))
    (fun i ↦ hu_anti (i + 2)) m).1
  rw [alt_sum_add_two u m]
  linarith

private lemma termD_summand_anti {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k i : ℕ}
    (hik : i + 1 < k) :
    (1 : ℝ) / ∏ j ∈ Finset.range (i + 2), (b (k - j) : ℝ) ≤
      1 / ∏ j ∈ Finset.range (i + 1), (b (k - j) : ℝ) := by
  have hprod_pos : 0 < ∏ j ∈ Finset.range (i + 1), (b (k - j) : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hb.pos _)
  have hb_ge : (1 : ℝ) ≤ (b (k - (i + 1)) : ℝ) := by
    have : 2 ≤ b (k - (i + 1)) := hb.two_le (by omega)
    exact_mod_cast (by omega : 1 ≤ b (k - (i + 1)))
  rw [Finset.prod_range_succ]
  exact div_le_div_of_nonneg_left zero_le_one hprod_pos (le_mul_of_one_le_right hprod_pos.le hb_ge)

private lemma termD_eq_alt_sum {b : ℕ → ℕ} (k : ℕ) :
    termD b k = ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i *
      (if i < k then 1 / ∏ j ∈ Finset.range (i + 1), (b (k - j) : ℝ) else 0) := by
  rw [termD_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp [hi, div_eq_mul_inv]

/-- Universal bounds `0 < D_k ≤ 1 / b_k` for `k ≥ 1`. -/
theorem IsAdmissibleRadix.termD_bounds {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k : ℕ}
    (hk : 1 ≤ k) :
    0 < termD b k ∧ termD b k ≤ 1 / (b k : ℝ) := by
  let u : ℕ → ℝ := fun i ↦ if i < k then 1 / ∏ j ∈ Finset.range (i + 1), (b (k - j) : ℝ) else 0
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by dsimp only [u]; split_ifs <;> positivity
  have hu_anti : ∀ i, u (i + 1) ≤ u i := fun i ↦ by
    dsimp only [u]; split_ifs with h1 h2 h3
    · exact termD_summand_anti hb h1
    · exfalso; omega
    · positivity
    · exact le_rfl
  have hbd := alternating_antitone_sum_bounds hu_nn hu_anti k
  have heq : termD b k = ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * u i := termD_eq_alt_sum k
  have hk0 : 0 < k := hk
  have hu0 : u 0 = 1 / (b k : ℝ) := by simp [u, hk0]
  have hle : termD b k ≤ 1 / (b k : ℝ) := by
    rw [heq]; have hne : k ≠ 0 := by omega
    simpa [hne, hu0] using hbd.2
  refine ⟨?_, hle⟩
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · rw [termD_one]; exact div_pos zero_lt_one (Nat.cast_pos.mpr (hb.pos 1))
  · have h2 := alternating_antitone_sum_ge_two hu_nn hu_anti hk2
    have hu1 : u 1 = 1 / ((b k : ℝ) * (b (k - 1) : ℝ)) := by
      simp [u, hk2, Finset.prod_range_succ]
    rw [← heq] at h2
    have hbk_pos : (0 : ℝ) < (b k : ℝ) := Nat.cast_pos.mpr (hb.pos k)
    have hbk1_ge : (2 : ℝ) ≤ (b (k - 1) : ℝ) := by exact_mod_cast hb.two_le (by omega)
    have hdiff_pos : 0 < u 0 - u 1 := by
      rw [hu0, hu1, sub_pos]
      refine div_lt_div_of_pos_left zero_lt_one hbk_pos ?_
      exact lt_mul_of_one_lt_right hbk_pos (by linarith)
    exact lt_of_lt_of_le hdiff_pos h2

/-- Two-term lower bound `1 / b_k - 1 / (b_k * b_{k-1}) ≤ D_k` for `k ≥ 2`. -/
theorem IsAdmissibleRadix.termD_ge_two_terms {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k : ℕ}
    (hk : 2 ≤ k) :
    1 / (b k : ℝ) - 1 / ((b k : ℝ) * (b (k - 1) : ℝ)) ≤ termD b k := by
  let u : ℕ → ℝ := fun i ↦ if i < k then 1 / ∏ j ∈ Finset.range (i + 1), (b (k - j) : ℝ) else 0
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by dsimp only [u]; split_ifs <;> positivity
  have hu_anti : ∀ i, u (i + 1) ≤ u i := fun i ↦ by
    dsimp only [u]; split_ifs with h1 h2 h3
    · exact termD_summand_anti hb h1
    · exfalso; omega
    · positivity
    · exact le_rfl
  have h2 := alternating_antitone_sum_ge_two hu_nn hu_anti hk
  rw [← termD_eq_alt_sum k] at h2
  have hk0 : 0 < k := by omega
  have hk1 : 1 < k := hk
  have hu0 : u 0 = 1 / (b k : ℝ) := by simp [u, hk0]
  have hu1 : u 1 = 1 / ((b k : ℝ) * (b (k - 1) : ℝ)) := by
    simp [u, hk1, Finset.prod_range_succ]
  rwa [hu0, hu1] at h2

/-- Nonnegativity and upper bound `0 ≤ D_k^* ≤ D_k` for `k ≥ 1`. -/
theorem IsAdmissibleRadix.termDStar_bounds {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k : ℕ}
    (hk : 1 ≤ k) :
    0 ≤ termDStar b k ∧ termDStar b k ≤ termD b k := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, rfl⟩
  · have hkeven : Even k := ⟨m, hm⟩
    simp only [termDStar_def, hkeven, ↓reduceIte]
    exact ⟨(hb.termD_bounds hk).1.le, le_rfl⟩
  · have hodd_le : termDStar b (2 * m + 1) ≤ termD b (2 * m + 1) := by
      rw [termDStar_def, ite_eq_right (Nat.not_even_two_mul_add_one m)]
      have hpos : 0 < (1 : ℝ) / ∏ j ∈ Finset.range (2 * m + 1), (b (j + 1) : ℝ) :=
        div_pos zero_lt_one (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hb.pos _))
      linarith
    have hnonneg : 0 ≤ termDStar b (2 * m + 1) := by
      rw [termDStar_odd_eq_sum]
      let u : ℕ → ℝ := fun i ↦
        if i < 2 * m then 1 / ∏ j ∈ Finset.range (i + 1), (b (2 * m + 1 - j) : ℝ) else 0
      have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by dsimp only [u]; split_ifs <;> positivity
      have hu_anti : ∀ i, u (i + 1) ≤ u i := fun i ↦ by
        dsimp only [u]; split_ifs with h1 h2 h3
        · exact termD_summand_anti hb (by omega)
        · exfalso; omega
        · positivity
        · exact le_rfl
      have hbd := alternating_antitone_sum_bounds hu_nn hu_anti (2 * m)
      have heq : ∑ i ∈ Finset.range (2 * m),
            (-1 : ℝ) ^ i / ∏ j ∈ Finset.range (i + 1), (b (2 * m + 1 - j) : ℝ) =
          ∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i * u i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi; simp [u, hi, div_eq_mul_inv]
      rw [heq]; exact hbd.1
    exact ⟨hnonneg, hodd_le⟩

/-- Difference `D_k - D_k^*` tends to `0` as `k → ∞` for admissible `b`. -/
theorem IsAdmissibleRadix.tendsto_termD_sub_termDStar {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) :
    Tendsto (fun k ↦ termD b k - termDStar b k) atTop (nhds 0) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ termD b k - termDStar b k := fun k ↦ by
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp [termDStar_def]
    · exact sub_nonneg.mpr (hb.termDStar_bounds hk).2
  have hle : ∀ k : ℕ, termD b k - termDStar b k ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, termDStar_even, sub_self]
      positivity
    · rw [termDStar_odd hb.zero_eq, sub_sub_cancel]
      have hpow : (2 : ℝ) ^ (2 * m + 1) ≤ (seqA b (2 * m + 1) : ℝ) := by
        exact_mod_cast hb.two_pow_le_seqA (2 * m + 1)
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hpow
  exact squeeze_zero hnonneg hle
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end AlternatingBounds

/-! ### 2. Exact quotient identities `y_k / a_{2k}` and `z_k / a_{2k+1}` -/

section QuotientIdentities

private lemma sum_range_two_mul (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), f i = ∑ r ∈ Finset.range k, (f (2 * r) + f (2 * r + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

private lemma seqA_mul_rev_prod {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {r k : ℕ} (hr : r ≤ k) :
    (seqA b r : ℝ) * ∏ j ∈ Finset.range (k - r), (b (k - j) : ℝ) = (seqA b k : ℝ) := by
  rw [seqA_eq_mixedRadixProd hb.zero_eq r, seqA_eq_mixedRadixProd hb.zero_eq k,
    Nat.mixedRadixProd_def, Nat.mixedRadixProd_def]
  push_cast
  have hsplit : ∏ j ∈ Finset.range k, (shiftRadix b j : ℝ) =
      (∏ j ∈ Finset.range r, (shiftRadix b j : ℝ)) *
        ∏ j ∈ Finset.Ico r k, (shiftRadix b j : ℝ) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hr]
  rw [hsplit]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ k - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro m hm; rw [Finset.mem_Ico] at hm
    exact ⟨k - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj; rw [Finset.mem_range] at hj; rw [shiftRadix_apply]; congr 2; omega

private lemma consecutive_seqA_sub_quotient {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {r k : ℕ}
    (hrk : r + 1 < k) :
    ((b (r + 1) - 1 : ℕ) : ℝ) * (seqA b r : ℝ) / (seqA b k : ℝ) =
      1 / ∏ j ∈ Finset.range (k - (r + 1)), (b (k - j) : ℝ) -
        1 / ∏ j ∈ Finset.range (k - r), (b (k - j) : ℝ) := by
  have hAk_pos : (0 : ℝ) < (seqA b k : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos k)
  have hb1 : 1 ≤ b (r + 1) := Nat.one_le_of_lt (hb.two_le (by omega))
  have h1 := seqA_mul_rev_prod hb (show r ≤ k by omega)
  have h2 := seqA_mul_rev_prod hb (show r + 1 ≤ k by omega)
  have hp1_pos : (0 : ℝ) < ∏ j ∈ Finset.range (k - (r + 1)), (b (k - j) : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hb.pos _)
  have hp2_pos : (0 : ℝ) < ∏ j ∈ Finset.range (k - r), (b (k - j) : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hb.pos _)
  have hAr1 : (seqA b (r + 1) : ℝ) = (seqA b r : ℝ) * (b (r + 1) : ℝ) := by
    exact_mod_cast seqA_succ b r
  have hcast : ((b (r + 1) - 1 : ℕ) : ℝ) = (b (r + 1) : ℝ) - 1 := by
    rw [Nat.cast_sub hb1, Nat.cast_one]
  have hf1 : 1 / ∏ j ∈ Finset.range (k - (r + 1)), (b (k - j) : ℝ) =
      (seqA b (r + 1) : ℝ) / (seqA b k : ℝ) := by
    rw [div_eq_div_iff hp1_pos.ne' hAk_pos.ne', one_mul, h2]
  have hf2 : 1 / ∏ j ∈ Finset.range (k - r), (b (k - j) : ℝ) =
      (seqA b r : ℝ) / (seqA b k : ℝ) := by
    rw [div_eq_div_iff hp2_pos.ne' hAk_pos.ne', one_mul, h1]
  rw [hf1, hf2, hcast, hAr1]
  field_simp [hAk_pos.ne']

/-- Exact identity `(seqY b k : ℝ) / (seqA b (2 * k) : ℝ) = 1 + termDStar b (2 * k)`. -/
theorem IsAdmissibleRadix.seqY_div_seqA {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    (seqY b k : ℝ) / (seqA b (2 * k) : ℝ) = 1 + termDStar b (2 * k) := by
  rw [termDStar_even, seqY_def]
  have hAk_pos : (0 : ℝ) < (seqA b (2 * k) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos (2 * k))
  push_cast
  rw [add_div, div_self hAk_pos.ne', add_comm _ (1 : ℝ)]
  congr 1
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  have hpair : ∀ i ∈ Finset.range k,
      ((b (2 * i + 1) - 1 : ℕ) : ℝ) * (seqA b (2 * i) : ℝ) * (seqA b (2 * k) : ℝ)⁻¹ =
        1 / ∏ j ∈ Finset.range (2 * (k - 1 - i) + 1), (b (2 * k - j) : ℝ) -
          1 / ∏ j ∈ Finset.range (2 * (k - 1 - i) + 2), (b (2 * k - j) : ℝ) := by
    intro i hi; rw [Finset.mem_range] at hi
    have h1 := consecutive_seqA_sub_quotient hb (r := 2 * i) (k := 2 * k) (by omega)
    rw [div_eq_mul_inv] at h1
    rwa [show 2 * k - (2 * i + 1) = 2 * (k - 1 - i) + 1 by omega,
      show 2 * k - 2 * i = 2 * (k - 1 - i) + 2 by omega] at h1
  rw [Finset.sum_congr rfl hpair]
  have hrev : ∑ i ∈ Finset.range k,
        (1 / ∏ j ∈ Finset.range (2 * (k - 1 - i) + 1), (b (2 * k - j) : ℝ) -
          1 / ∏ j ∈ Finset.range (2 * (k - 1 - i) + 2), (b (2 * k - j) : ℝ)) =
      ∑ r ∈ Finset.range k,
        (1 / ∏ j ∈ Finset.range (2 * r + 1), (b (2 * k - j) : ℝ) -
          1 / ∏ j ∈ Finset.range (2 * r + 2), (b (2 * k - j) : ℝ)) := by
    refine Finset.sum_bij (fun i _ ↦ k - 1 - i) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨k - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hrev, termD_def, sum_range_two_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hev : (-1 : ℝ) ^ (2 * r) = 1 := by simp [pow_mul]
  have hod : (-1 : ℝ) ^ (2 * r + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hev, hod, one_div, one_div]
  ring

/-- Exact identity `(seqZ b k : ℝ) / (seqA b (2 * k + 1) : ℝ) = 1 + termDStar b (2 * k + 1)`. -/
theorem IsAdmissibleRadix.seqZ_div_seqA {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k : ℕ) :
    (seqZ b k : ℝ) / (seqA b (2 * k + 1) : ℝ) = 1 + termDStar b (2 * k + 1) := by
  rw [termDStar_odd_eq_sum, seqZ_def]
  have hAk_pos : (0 : ℝ) < (seqA b (2 * k + 1) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos (2 * k + 1))
  push_cast
  rw [add_div, div_self hAk_pos.ne', add_comm _ (1 : ℝ)]
  congr 1
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  have hpair : ∀ i ∈ Finset.range k,
      ((b (2 * i + 2) - 1 : ℕ) : ℝ) * (seqA b (2 * i + 1) : ℝ) * (seqA b (2 * k + 1) : ℝ)⁻¹ =
        1 / ∏ j ∈ Finset.range (2 * (k - 1 - i) + 1), (b (2 * k + 1 - j) : ℝ) -
          1 / ∏ j ∈ Finset.range (2 * (k - 1 - i) + 2), (b (2 * k + 1 - j) : ℝ) := by
    intro i hi; rw [Finset.mem_range] at hi
    have h1 := consecutive_seqA_sub_quotient hb (r := 2 * i + 1) (k := 2 * k + 1) (by omega)
    rw [div_eq_mul_inv] at h1
    rwa [show 2 * k + 1 - (2 * i + 2) = 2 * (k - 1 - i) + 1 by omega,
      show 2 * k + 1 - (2 * i + 1) = 2 * (k - 1 - i) + 2 by omega] at h1
  rw [Finset.sum_congr rfl hpair]
  have hrev : ∑ i ∈ Finset.range k,
        (1 / ∏ j ∈ Finset.range (2 * (k - 1 - i) + 1), (b (2 * k + 1 - j) : ℝ) -
          1 / ∏ j ∈ Finset.range (2 * (k - 1 - i) + 2), (b (2 * k + 1 - j) : ℝ)) =
      ∑ r ∈ Finset.range k,
        (1 / ∏ j ∈ Finset.range (2 * r + 1), (b (2 * k + 1 - j) : ℝ) -
          1 / ∏ j ∈ Finset.range (2 * r + 2), (b (2 * k + 1 - j) : ℝ)) := by
    refine Finset.sum_bij (fun i _ ↦ k - 1 - i) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨k - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hrev, sum_range_two_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hev : (-1 : ℝ) ^ (2 * r) = 1 := by simp [pow_mul]
  have hod : (-1 : ℝ) ^ (2 * r + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hev, hod, one_div, one_div]
  ring

end QuotientIdentities

/-! ### 3. Counting-excess equivalence and `EReal` / `ℝ` `limsup` bridges -/

section LimitBridges

/-- Equivalence between infinitely many real `x` satisfying `A(x)B(x) - x = 1` and infinitely many
positive integers `n` satisfying `A(n)B(n) - n = 1`. -/
theorem infinite_real_excess_eq_one_iff_nat (A B : Set ℕ) :
    {x : ℝ | (A.realCount x : ℝ) * (B.realCount x : ℝ) - x = 1}.Infinite ↔
      {n : ℕ | 0 < n ∧ (A.natCount n : ℤ) * (B.natCount n : ℤ) - (n : ℤ) = 1}.Infinite := by
  let S_R : Set ℝ := {x : ℝ | (A.realCount x : ℝ) * (B.realCount x : ℝ) - x = 1}
  let S_N : Set ℕ := {n : ℕ | 0 < n ∧ (A.natCount n : ℤ) * (B.natCount n : ℤ) - (n : ℤ) = 1}
  constructor
  · intro hinf
    let S_pos : Set ℝ := S_R ∩ Set.Ici (1 : ℝ)
    have hsub_pos : S_R \ {(-1 : ℝ), 0} ⊆ S_pos := by
      rintro x ⟨hxR, hxne⟩
      refine ⟨hxR, Set.mem_Ici.mpr ?_⟩
      by_contra hlt
      push Not at hlt
      have hx_eq : (A.realCount x : ℝ) * (B.realCount x : ℝ) - x = 1 := hxR
      by_cases hx0 : x < 0
      · have hA0 : A.realCount x = 0 := A.realCount_of_neg hx0
        rw [hA0] at hx_eq
        simp only [Nat.cast_zero, zero_mul, zero_sub] at hx_eq
        apply hxne
        left
        linarith
      · have hx_nn : 0 ≤ x := not_lt.mp hx0
        have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
        rw [A.realCount_eq_natCount_floor hx_nn, B.realCount_eq_natCount_floor hx_nn, hfl0] at hx_eq
        let k : ℕ := A.natCount 0 * B.natCount 0
        have hk_eq : (k : ℝ) - x = 1 := by simpa [k] using hx_eq
        have hk_lt : (k : ℝ) < 2 := by linarith
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by linarith
        have hk1 : k = 1 := by
          have : k < 2 := by exact_mod_cast hk_lt
          have : 1 ≤ k := by exact_mod_cast hk_ge
          omega
        rw [hk1, Nat.cast_one] at hk_eq
        apply hxne
        right
        rw [Set.mem_singleton_iff]
        linarith
    have hfin : ({(-1 : ℝ), 0} : Set ℝ).Finite :=
      Set.Finite.insert _ (Set.finite_singleton _)
    have hS_pos_inf : S_pos.Infinite := (hinf.sdiff hfin).mono hsub_pos
    have hmap : Set.InjOn (fun x : ℝ ↦ ⌊x⌋₊) S_pos := by
      rintro x ⟨hxR, hx1⟩ y ⟨hyR, hy1⟩ hfl
      have hx1' : (1 : ℝ) ≤ x := hx1
      have hy1' : (1 : ℝ) ≤ y := hy1
      have hx0 : 0 ≤ x := by linarith
      have hy0 : 0 ≤ y := by linarith
      change ⌊x⌋₊ = ⌊y⌋₊ at hfl
      have hx_eq : x = (A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ : ℕ) - 1 := by
        have h1 : (A.realCount x : ℝ) * (B.realCount x : ℝ) - x = 1 := hxR
        rw [A.realCount_eq_natCount_floor hx0, B.realCount_eq_natCount_floor hx0] at h1
        push_cast; linarith
      have hy_eq : y = (A.natCount ⌊y⌋₊ * B.natCount ⌊y⌋₊ : ℕ) - 1 := by
        have h1 : (A.realCount y : ℝ) * (B.realCount y : ℝ) - y = 1 := hyR
        rw [A.realCount_eq_natCount_floor hy0, B.realCount_eq_natCount_floor hy0] at h1
        push_cast; linarith
      rw [hx_eq, hy_eq, hfl]
    have hsub : (fun x : ℝ ↦ ⌊x⌋₊) '' S_pos ⊆ S_N := by
      rintro n ⟨x, ⟨hxR, hx1⟩, rfl⟩
      have hx1' : (1 : ℝ) ≤ x := hx1
      have hx0 : 0 ≤ x := by linarith
      have hfl_pos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx1'
      have h1 : (A.realCount x : ℝ) * (B.realCount x : ℝ) - x = 1 := hxR
      rw [A.realCount_eq_natCount_floor hx0, B.realCount_eq_natCount_floor hx0] at h1
      let k : ℕ := A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊
      have hk_eq : (k : ℝ) - x = 1 := by simpa [k] using h1
      have hk2 : 2 ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (k : ℝ))
      have hx_nat : x = ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
      have hx_fl : ⌊x⌋₊ = k - 1 := by
        rw [hx_nat, Nat.floor_natCast]
      refine ⟨hfl_pos, ?_⟩
      change (A.natCount ⌊x⌋₊ : ℤ) * (B.natCount ⌊x⌋₊ : ℤ) - (⌊x⌋₊ : ℤ) = 1
      have hk_int : (k : ℤ) = (A.natCount ⌊x⌋₊ : ℤ) * (B.natCount ⌊x⌋₊ : ℤ) := by
        exact_mod_cast rfl
      omega
    exact (hS_pos_inf.image hmap).mono hsub
  · intro hinf
    refine (hinf.image (fun n _ _ _ h ↦ Nat.cast_injective h)).mono ?_
    rintro x ⟨n, ⟨_, hn⟩, rfl⟩
    change (A.realCount (n : ℝ) : ℝ) * (B.realCount (n : ℝ) : ℝ) - (n : ℝ) = 1
    rw [Set.realCount_natCast, Set.realCount_natCast]
    exact_mod_cast hn

/-- Bridge showing that `limsup u f = r` implies `limsup (fun x ↦ (u x : EReal)) f = (r : EReal)`
when `u` is eventually bounded below and above. -/
theorem limsup_coe_ereal_eq {ι : Type*} {f : Filter ι} [NeBot f] {u : ι → ℝ} {r : ℝ}
    (hbdd_le : f.IsBoundedUnder (· ≤ ·) u) (hbdd_ge : f.IsBoundedUnder (· ≥ ·) u)
    (hreal : limsup u f = r) :
    limsup (fun x ↦ (u x : EReal)) f = (r : EReal) := by
  have h1 : limsup (fun x ↦ (u x : EReal)) f ≤ (r : EReal) := by
    rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact (not_lt_bot (hy.trans_le' bot_le)).elim
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe q =>
      have hrq : r < q := EReal.coe_lt_coe_iff.mp hy
      have hev := eventually_lt_of_limsup_lt (hreal.symm ▸ hrq) hbdd_le
      exact hev.mono fun x hx ↦ EReal.coe_lt_coe_iff.mpr hx
  have h2 : (r : EReal) ≤ limsup (fun x ↦ (u x : EReal)) f := by
    rw [Filter.le_limsup_iff]
    intro y hy
    induction y using EReal.rec with
    | top => exact (not_top_lt hy).elim
    | bot => exact Frequently.of_forall fun _ ↦ EReal.bot_lt_coe _
    | coe q =>
      have hqr : q < r := EReal.coe_lt_coe_iff.mp hy
      have hfreq := frequently_lt_of_lt_limsup hbdd_ge.isCobounded_flip (hreal.symm ▸ hqr)
      exact hfreq.mono fun x hx ↦ EReal.coe_lt_coe_iff.mpr hx
  exact le_antisymm h1 h2

/-- Reverse bridge from `EReal` `limsup` to real `Filter.limsup` when bounded. -/
theorem limsup_real_of_ereal_eq {ι : Type*} {f : Filter ι} [NeBot f] {u : ι → ℝ} {r : ℝ}
    (hbdd_le : f.IsBoundedUnder (· ≤ ·) u) (hbdd_ge : f.IsBoundedUnder (· ≥ ·) u)
    (hereal : limsup (fun x ↦ (u x : EReal)) f = (r : EReal)) :
    limsup u f = r := by
  have hcob_le : f.IsCoboundedUnder (· ≤ ·) u := hbdd_ge.isCobounded_flip
  have h1 : limsup u f ≤ r := by
    rw [Filter.limsup_le_iff hcob_le hbdd_le]
    intro y hy
    have hlt : limsup (fun x ↦ (u x : EReal)) f < (y : EReal) := by
      rw [hereal]; exact EReal.coe_lt_coe_iff.mpr hy
    have hev := eventually_lt_of_limsup_lt hlt
    exact hev.mono fun x hx ↦ EReal.coe_lt_coe_iff.mp hx
  have h2 : r ≤ limsup u f := by
    rw [Filter.le_limsup_iff hcob_le hbdd_le]
    intro y hy
    have hlt : (y : EReal) < limsup (fun x ↦ (u x : EReal)) f := by
      rw [hereal]; exact EReal.coe_lt_coe_iff.mpr hy
    have hfreq := frequently_lt_of_lt_limsup (f := f) (u := fun x ↦ (u x : EReal))
      (by isBoundedDefault) hlt
    exact hfreq.mono fun x hx ↦ EReal.coe_lt_coe_iff.mp hx
  exact le_antisymm h1 h2

/-- Evaluation of `limsup (fun k ↦ 2 / (1 + D k)) atTop` from `D k ≥ L` eventually and a
convergent subsequence `D (φ j) → L` with `0 ≤ L`. -/
theorem limsup_two_div_one_add_of_ge_and_subseq {D : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hge : ∀ᶠ k in atTop, L ≤ D k) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (htend : Tendsto (fun j ↦ D (φ j)) atTop (nhds L)) :
    limsup (fun k ↦ ((2 / (1 + D k) : ℝ) : EReal)) atTop = ((2 / (1 + L) : ℝ) : EReal) := by
  have hL1 : 0 < 1 + L := by linarith
  have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ 2 / (1 + D k)) := by
    refine ⟨2 / (1 + L), hge.mono fun k hk ↦ ?_⟩
    exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hL1 (by linarith)
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun k ↦ 2 / (1 + D k)) := by
    refine ⟨0, hge.mono fun k hk ↦ ?_⟩
    exact div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
  refine limsup_coe_ereal_eq hbdd_le hbdd_ge (le_antisymm ?_ ?_)
  · exact limsup_le_of_le hbdd_ge.isCobounded_flip (hge.mono fun k hk ↦
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hL1 (by linarith))
  · rw [Filter.le_limsup_iff hbdd_ge.isCobounded_flip hbdd_le]
    intro y hy
    have htend2 : Tendsto (fun j ↦ 2 / (1 + D (φ j))) atTop (nhds (2 / (1 + L))) :=
      Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add htend) (by linarith)
    have hev : ∀ᶠ j in atTop, y < 2 / (1 + D (φ j)) := htend2.eventually (Ioi_mem_nhds hy)
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j₁, hj₁⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨j₂, hj₂⟩ := Filter.eventually_atTop.mp (hφ (Filter.Ici_mem_atTop N))
    exact ⟨φ (max j₁ j₂), hj₂ _ (le_max_right _ _), hj₁ _ (le_max_left _ _)⟩

end LimitBridges

end Papers.arxiv_2205_04128
