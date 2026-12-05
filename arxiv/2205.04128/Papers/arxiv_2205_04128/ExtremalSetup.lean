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

public import Papers.arxiv_2205_04128.CountingLemmas

/-!
# Shared Parity-Sum and Alternating-Sum Bounds (Section 3 of `arxiv-2205.04128`)

This module establishes the shared mixed-radix parity-sum upper bound, three-term alternating-sum
bounds for `D_{2k}^*` and `D_{2k+1}^*`, and rational inequalities used across the proofs of
Lemmas 3.4 and 3.5 in Fang-Yu Ma's *A Note on Additive Complements* (`arXiv:2205.04128`).

## Main declarations

- `Papers.arxiv_2205_04128.parity_sum_lt_seqA`: strict upper bound
  `∑_{j ≤ k} ε j * a_{2j+p} < a_{2k+1+p}`.
- `Papers.arxiv_2205_04128.alternating_antitone_sum_three_terms`: three-term upper bound for
  finite alternating sums of nonnegative antitone sequences.
- `Papers.arxiv_2205_04128.termD_even_le_three_terms`,
  `Papers.arxiv_2205_04128.termDStar_odd_le_three_terms`: three-term upper bounds for
  `D_{2k}^*` and `D_{2k+1}^*`.
- `Papers.arxiv_2205_04128.three_div_two_add_le_two_div_one_add`,
  `Papers.arxiv_2205_04128.four_thirds_le_two_div_one_add`,
  `Papers.arxiv_2205_04128.four_le_prod_two_le`: rational and product bounds for Lemmas 3.4–3.5.

## Source correspondence

Supports Lemmas 3.4 and 3.5 (`main.tex:310-449`) in `main.tex`
(`arXiv:2205.04128`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_04128

/-- Strict upper bound `∑_{j ≤ k} ε j * a_{2j+p} < a_{2k+1+p}` for mixed-radix parity sums. -/
theorem parity_sum_lt_seqA {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (p : ℕ) (hp : p < 2)
    (k : ℕ) {ε : ℕ → ℕ} (hε : ∀ j ≤ k, ε j ≤ b (2 * j + 1 + p) - 1) :
    ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + p) < seqA b (2 * k + 1 + p) := by
  let d : ℕ →₀ ℕ := ∑ j ∈ Finset.range (k + 1), Finsupp.single (2 * j + p) (ε j)
  have hd_apply : ∀ i, d i = ∑ j ∈ Finset.range (k + 1),
      (Finsupp.single (2 * j + p) (ε j)) i := fun i ↦ by
    dsimp only [d]
    induction (Finset.range (k + 1)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  have hd_lt : ∀ i, d i < shiftRadix b i := fun i ↦ by
    rw [hd_apply]
    by_cases hi : i % 2 = p ∧ p ≤ i ∧ (i - p) / 2 ≤ k
    · have hsub : ∑ j ∈ Finset.range (k + 1), (Finsupp.single (2 * j + p) (ε j)) i =
          ε ((i - p) / 2) := by
        refine (Finset.sum_eq_single ((i - p) / 2) (fun j _ hne ↦ ?_) (fun hm ↦ ?_)).trans ?_
        · simp [show 2 * j + p ≠ i by omega]
        · exact (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2.2))).elim
        · simp [show 2 * ((i - p) / 2) + p = i by omega]
      rw [hsub, shiftRadix_apply]
      have hle := hε ((i - p) / 2) hi.2.2
      have h2 := hb.two_le (show 1 ≤ i + 1 by omega)
      rw [show 2 * ((i - p) / 2) + 1 + p = i + 1 by omega] at hle
      omega
    · have hz : ∑ j ∈ Finset.range (k + 1), (Finsupp.single (2 * j + p) (ε j)) i = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj
          simp only [Finsupp.single_apply, ite_eq_right_iff]
          intro heq; exfalso; apply hi; exact ⟨by omega, by omega, by omega⟩
      rw [hz]; exact Nat.zero_lt_of_lt (hb.two_le_shiftRadix i)
  have hsupp : ∀ i ≥ 2 * k + 1 + p, d i = 0 := fun i hi ↦ by
    rw [hd_apply]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp [show 2 * j + p ≠ i by omega]
  have heval : Nat.mixedRadixEval (shiftRadix b) d =
      ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + p) := by
    dsimp only [d]
    induction (Finset.range (k + 1)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Nat.mixedRadixEval_def,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      have h1 : Nat.mixedRadixEval (shiftRadix b) (Finsupp.single (2 * a + p) (ε a)) =
          ε a * seqA b (2 * a + p) := by
        rw [Nat.mixedRadixEval_single, seqA_eq_mixedRadixProd hb.zero_eq]
      rw [← Nat.mixedRadixEval_def, ← Nat.mixedRadixEval_def, h1, ih, Finset.sum_insert ha]
  rw [← heval, seqA_eq_mixedRadixProd hb.zero_eq]
  exact Nat.mixedRadixEval_lt_mixedRadixProd hd_lt hsupp
    fun i _ ↦ Nat.zero_lt_of_lt (hb.two_le_shiftRadix i)

/-- Three-term upper bound for finite alternating sums of antitone nonnegative sequences. -/
theorem alternating_antitone_sum_three_terms {u : ℕ → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_anti : ∀ i, u (i + 1) ≤ u i) {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * u i ≤
      u 0 - u 1 + (if n = 2 then 0 else u 2) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hm_ne : m + 3 ≠ 2 := by omega
    rw [ite_eq_right hm_ne]
    rw [show m + 3 = (m + 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    have h1 : (-1 : ℝ) ^ (0 + 1) = -1 := by norm_num
    have hpow : ∀ i : ℕ, (-1 : ℝ) ^ (i + 1 + 1) = (-1 : ℝ) ^ i := fun i ↦ by
      rw [pow_succ, pow_succ]; ring
    simp only [pow_zero, one_mul, h1, hpow]
    have htail := (alternating_antitone_sum_bounds (fun i ↦ hu_nn (i + 2))
      (fun i ↦ hu_anti (i + 2)) (m + 1)).2
    have hne0 : m + 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at htail
    linarith

/-- Three-term upper bound `D_{2k}^* ≤ 1/b_{2k} - 1/(b_{2k} b_{2k-1}) + 1/8` for `k ≥ 1`. -/
theorem termD_even_le_three_terms {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k : ℕ} (hk : 1 ≤ k) :
    termDStar b (2 * k) ≤
      1 / (b (2 * k) : ℝ) - 1 / ((b (2 * k) : ℝ) * (b (2 * k - 1) : ℝ)) + 1 / 8 := by
  rw [termDStar_even]
  let u : ℕ → ℝ := fun i ↦
    if i < 2 * k then 1 / ∏ j ∈ Finset.range (i + 1), (b (2 * k - j) : ℝ) else 0
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by dsimp only [u]; split_ifs <;> positivity
  have hu_anti : ∀ i, u (i + 1) ≤ u i := fun i ↦ by
    dsimp only [u]; split_ifs with h1 h2 h3
    · have hprod_pos : 0 < ∏ j ∈ Finset.range (i + 1), (b (2 * k - j) : ℝ) :=
        Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hb.pos _)
      have hb_ge : (1 : ℝ) ≤ (b (2 * k - (i + 1)) : ℝ) := by
        have := hb.two_le (show 1 ≤ 2 * k - (i + 1) by omega)
        exact_mod_cast (by omega : 1 ≤ b (2 * k - (i + 1)))
      rw [Finset.prod_range_succ]
      exact div_le_div_of_nonneg_left zero_le_one hprod_pos
        (le_mul_of_one_le_right hprod_pos.le hb_ge)
    · exfalso; omega
    · positivity
    · exact le_rfl
  have hsum : termD b (2 * k) = ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * u i := by
    rw [termD_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; simp [u, hi, div_eq_mul_inv]
  have h3 := alternating_antitone_sum_three_terms hu_nn hu_anti (show 2 ≤ 2 * k by omega)
  rw [← hsum] at h3
  have hu0 : u 0 = 1 / (b (2 * k) : ℝ) := by simp [u, show 0 < 2 * k by omega]
  have hu1 : u 1 = 1 / ((b (2 * k) : ℝ) * (b (2 * k - 1) : ℝ)) := by
    simp [u, show 1 < 2 * k by omega, Finset.prod_range_succ]
  rw [hu0, hu1] at h3
  have htail : (if 2 * k = 2 then (0 : ℝ) else u 2) ≤ 1 / 8 := by
    split_ifs with h2k
    · norm_num
    · have hk2 : 2 ≤ k := by omega
      have hu2 : u 2 = 1 / ((b (2 * k) : ℝ) * (b (2 * k - 1) : ℝ) * (b (2 * k - 2) : ℝ)) := by
        simp [u, show 2 < 2 * k by omega, Finset.prod_range_succ, mul_assoc]
      rw [hu2]
      have ha : (2 : ℝ) ≤ (b (2 * k) : ℝ) := by exact_mod_cast hb.two_le (by omega)
      have hc : (2 : ℝ) ≤ (b (2 * k - 1) : ℝ) := by exact_mod_cast hb.two_le (by omega)
      have hd : (2 : ℝ) ≤ (b (2 * k - 2) : ℝ) := by exact_mod_cast hb.two_le (by omega)
      have h8 : (8 : ℝ) ≤ (b (2 * k) : ℝ) * (b (2 * k - 1) : ℝ) * (b (2 * k - 2) : ℝ) := by
        calc (8 : ℝ) = 2 * 2 * 2 := by norm_num
          _ ≤ (b (2 * k) : ℝ) * (b (2 * k - 1) : ℝ) * (b (2 * k - 2) : ℝ) := by gcongr
      exact one_div_le_one_div_of_le (by positivity) h8
  linarith

/-- Three-term upper bound `D_{2k+1}^* ≤ 1/b_{2k+1} - 1/(b_{2k+1} b_{2k}) + 1/8` for `k ≥ 1`. -/
theorem termDStar_odd_le_three_terms {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k : ℕ}
    (hk : 1 ≤ k) :
    termDStar b (2 * k + 1) ≤
      1 / (b (2 * k + 1) : ℝ) - 1 / ((b (2 * k + 1) : ℝ) * (b (2 * k) : ℝ)) + 1 / 8 := by
  rw [termDStar_odd_eq_sum]
  let u : ℕ → ℝ := fun i ↦
    if i < 2 * k then 1 / ∏ j ∈ Finset.range (i + 1), (b (2 * k + 1 - j) : ℝ) else 0
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by dsimp only [u]; split_ifs <;> positivity
  have hu_anti : ∀ i, u (i + 1) ≤ u i := fun i ↦ by
    dsimp only [u]; split_ifs with h1 h2 h3
    · have hprod_pos : 0 < ∏ j ∈ Finset.range (i + 1), (b (2 * k + 1 - j) : ℝ) :=
        Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hb.pos _)
      have hb_ge : (1 : ℝ) ≤ (b (2 * k + 1 - (i + 1)) : ℝ) := by
        have := hb.two_le (show 1 ≤ 2 * k + 1 - (i + 1) by omega)
        exact_mod_cast (by omega : 1 ≤ b (2 * k + 1 - (i + 1)))
      rw [Finset.prod_range_succ]
      exact div_le_div_of_nonneg_left zero_le_one hprod_pos
        (le_mul_of_one_le_right hprod_pos.le hb_ge)
    · exfalso; omega
    · positivity
    · exact le_rfl
  have hsum : ∑ i ∈ Finset.range (2 * k),
        (-1 : ℝ) ^ i / ∏ j ∈ Finset.range (i + 1), (b (2 * k + 1 - j) : ℝ) =
      ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * u i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; simp [u, hi, div_eq_mul_inv]
  have h3 := alternating_antitone_sum_three_terms hu_nn hu_anti (show 2 ≤ 2 * k by omega)
  rw [← hsum] at h3
  have hu0 : u 0 = 1 / (b (2 * k + 1) : ℝ) := by simp [u, show 0 < 2 * k by omega]
  have hu1 : u 1 = 1 / ((b (2 * k + 1) : ℝ) * (b (2 * k) : ℝ)) := by
    simp [u, show 1 < 2 * k by omega, Finset.prod_range_succ]
  rw [hu0, hu1] at h3
  have htail : (if 2 * k = 2 then (0 : ℝ) else u 2) ≤ 1 / 8 := by
    split_ifs with h2k
    · norm_num
    · have hk2 : 2 ≤ k := by omega
      have hu2 : u 2 = 1 / ((b (2 * k + 1) : ℝ) * (b (2 * k) : ℝ) * (b (2 * k - 1) : ℝ)) := by
        simp [u, show 2 < 2 * k by omega, Finset.prod_range_succ, mul_assoc]
      rw [hu2]
      have ha : (2 : ℝ) ≤ (b (2 * k + 1) : ℝ) := by exact_mod_cast hb.two_le (by omega)
      have hc : (2 : ℝ) ≤ (b (2 * k) : ℝ) := by exact_mod_cast hb.two_le (by omega)
      have hd : (2 : ℝ) ≤ (b (2 * k - 1) : ℝ) := by exact_mod_cast hb.two_le (by omega)
      have h8 : (8 : ℝ) ≤ (b (2 * k + 1) : ℝ) * (b (2 * k) : ℝ) * (b (2 * k - 1) : ℝ) := by
        calc (8 : ℝ) = 2 * 2 * 2 := by norm_num
          _ ≤ (b (2 * k + 1) : ℝ) * (b (2 * k) : ℝ) * (b (2 * k - 1) : ℝ) := by gcongr
      exact one_div_le_one_div_of_le (by positivity) h8
  linarith

/-- Rational inequality `3 / (2 + 1/p - 1/(pq)) ≤ 2 / (1 + D)` for `p, q ≥ 2` and
`0 ≤ D ≤ 1/p - 1/(pq) + 1/8`. -/
theorem three_div_two_add_le_two_div_one_add {p q D : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hD_nn : 0 ≤ D) (hD_le : D ≤ 1 / p - 1 / (p * q) + 1 / 8) :
    3 / (2 + 1 / p - 1 / (p * q)) ≤ 2 / (1 + D) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hp_le : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  have hpq_nn : 0 ≤ 1 / (p * q) := div_nonneg zero_le_one (by positivity)
  have hdiff_nn : 0 ≤ 1 / p - 1 / (p * q) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hp_pos (le_mul_of_one_le_right hp_pos.le (by linarith))
  have hden1 : 0 < 2 + 1 / p - 1 / (p * q) := by linarith
  have hden2 : 0 < 1 + D := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  linarith

/-- Comparison `4/3 ≤ 2 / (1 + D)` when `0 ≤ D ≤ 1/p` with `p ≥ 2`. -/
theorem four_thirds_le_two_div_one_add {p D : ℝ} (hp : 2 ≤ p) (hD_nn : 0 ≤ D)
    (hD_le : D ≤ 1 / p) :
    (4 : ℝ) / 3 ≤ 2 / (1 + D) := by
  have hp_le : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  have hden2 : 0 < 1 + D := by linarith
  rw [div_le_div_iff₀ (by norm_num) hden2]
  linarith

/-- Lower bound `4 ≤ ∏ i ∈ I, f i` when `I` has at least two elements and `2 ≤ f i` on `I`. -/
theorem four_le_prod_two_le {I : Finset ℕ} (hcard : 2 ≤ I.card) (f : ℕ → ℕ)
    (hf : ∀ i ∈ I, 2 ≤ f i) :
    4 ≤ ∏ i ∈ I, f i := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ I.card := Nat.pow_le_pow_right (by norm_num) hcard
    _ = ∏ _i ∈ I, 2 := (Finset.prod_const 2).symm
    _ ≤ ∏ i ∈ I, f i := Finset.prod_le_prod (f := fun _ ↦ 2) (g := f) fun i hi ↦ hf i hi

end Papers.arxiv_2205_04128
