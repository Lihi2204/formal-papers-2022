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

public import Papers.arxiv_2205_04128.ExtremalSetup

/-!
# Even Extremal Bounds, Counterexample, and Repair (Lemma 3.4 of `arxiv-2205.04128`)

This module disproves the unguarded literal statement of Lemma 3.4 (`main.tex:310-315`) when
`ε_{2k} = 0` is permitted, and proves the sharp repaired Lemma 3.4 under the intended positive
leading-digit hypothesis `1 ≤ ε k` (`1 ≤ ε_{2k}` in `main.tex`).

## Main declarations

- `Papers.arxiv_2205_04128.lemma_3_4_counterexample`: disproof of the literal Lemma 3.4
  statement when `ε_{2k} = 0` is allowed.
- `Papers.arxiv_2205_04128.IsAdmissibleRadix.ratioAB_le_seqY`: sharp repair of Lemma 3.4 under
  `1 ≤ ε k`.

## Source correspondence

Corresponds to Lemma 3.4 in `main.tex` (`arXiv:2205.04128`).

## Formalization Notes

Lemma 3.4 (`main.tex:310-315`) omits `1 ≤ ε_{2k}` (`1 ≤ ε k` in our `k`-indexed notation):
taking `b 0 = 1`, `b (j + 1) = 2`, `k = 1`, `ε 0 = 1`, and `ε 2 = 0` gives `x = 1 ∈ A` with
`A(1) B(1) / 1 = 2 > 8 / 5 = A(y_1) B(y_1) / y_1`.
-/

public section

namespace Papers.arxiv_2205_04128

/-- Counterexample showing the literal unguarded mixed-radix extremal bound fails when `ε_{2k} = 0`
is permitted: with `b 0 = 1`, `b (j + 1) = 2`, `k = 1`, `ε 0 = 1`, and `ε 2 = 0`, we have
`x = 1 ∈ A` (`x > 0`), `A(1) B(1) / 1 = 2 > 8 / 5 = A(y_1) B(y_1) / y_1`. -/
theorem lemma_3_4_counterexample :
    ¬ ∀ {b : ℕ → ℕ}, IsAdmissibleRadix b → ∀ {k : ℕ} {ε : ℕ → ℕ},
      (∀ j ≤ 2 * k, ε j ≤ b (j + 1) - 1) →
      let x := ∑ j ∈ Finset.range (k + 1), ε (2 * j) * seqA b (2 * j)
      0 < x → x ∈ compA b →
      ratioAB (compA b) (compB b) (x : ℝ) ≤ ratioAB (compA b) (compB b) (seqY b k : ℝ) := by
  intro h
  let b : ℕ → ℕ := fun j ↦ if j = 0 then 1 else 2
  have hb : IsAdmissibleRadix b := isAdmissibleRadix_iff.mpr
    ⟨rfl, fun j hj ↦ by dsimp only [b]; split_ifs <;> omega⟩
  let ε : ℕ → ℕ := fun j ↦ if j = 0 then 1 else 0
  have hε : ∀ j ≤ 2 * 1, ε j ≤ b (j + 1) - 1 := fun j _ ↦ by
    simp only [ε, b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs <;> omega
  have hA0 : seqA b 0 = 1 := by simp [seqA_zero, b]
  have hA1_eq : seqA b 1 = 2 := by rw [seqA_succ, hA0]; simp [b]
  have hx_eq : ∑ j ∈ Finset.range (1 + 1), ε (2 * j) * seqA b (2 * j) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [ε, hA0]
  have hx_mem : (1 : ℕ) ∈ compA b := by
    rw [hb.mem_compA_iff]
    refine ⟨0, fun _ ↦ 1, fun j _ ↦ ?_, ?_⟩
    · dsimp only [b]; simp
    · simp [hA0]
  have hx_mem' : (∑ j ∈ Finset.range (1 + 1), ε (2 * j) * seqA b (2 * j)) ∈ compA b := by
    rw [hx_eq]; exact hx_mem
  have hle := h hb hε (by omega) hx_mem'
  rw [hx_eq] at hle
  have hA1 : (compA b).natCount 1 = 2 := by
    have h1 : (1 : ℕ) = ∑ j ∈ Finset.range (0 + 1), (fun _ ↦ 1) j * seqA b (2 * j) := by
      simp [hA0]
    rw [h1, hb.compA_natCount_eq (fun j _ ↦ by dsimp only [b]; simp)]
    simp
  have hB1 : (compB b).natCount 1 = 1 := by
    have hlo : seqA b (2 * 0) ≤ 1 := by rw [Nat.mul_zero, hA0]
    have hhi : 1 < seqA b (2 * 0 + 1) := by rw [Nat.mul_zero, Nat.zero_add, hA1_eq]; omega
    simpa using hb.compB_natCount_of_between hlo hhi
  have hD2 : termDStar b (2 * 1) = 1 / 4 := by
    rw [termDStar_even, termD_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp only [zero_add, pow_zero, pow_one, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul]
    norm_num [b]
  have hratio1 : ratioAB (compA b) (compB b) (1 : ℝ) = 2 := by
    have hr := ratioAB_natCast (compA b) (compB b) 1
    rw [hA1, hB1] at hr
    norm_num at hr ⊢
    exact hr
  have hratioY : ratioAB (compA b) (compB b) (seqY b 1 : ℝ) = 8 / 5 := by
    rw [hb.ratioAB_seqY 1, hD2]
    norm_num
  rw [Nat.cast_one, hratio1, hratioY] at hle
  norm_num at hle

private lemma ratioAB_le_seqY_case_r_lt_pred {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k r : ℕ}
    (hr : r + 1 < k) {ε : ℕ → ℕ} (hε : ∀ j ≤ k, ε j ≤ b (2 * j + 1) - 1)
    (hk1 : ε k = 1) (hr_lt : ε r ≤ b (2 * r + 1) - 2)
    (hr_tail : ∀ i, r < i → i < k → ε i = b (2 * i + 1) - 1) :
    ratioAB (compA b) (compB b) ((∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j) : ℕ) : ℝ) ≤
      ratioAB (compA b) (compB b) (seqY b k : ℝ) := by
  let x := ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j)
  let P := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 1)
  let Q := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 2)
  have hx_lo : seqA b (2 * k) ≤ x := by
    dsimp only [x]; rw [Finset.sum_range_succ, hk1, one_mul]; exact Nat.le_add_left _ _
  have hx_hi : x < seqA b (2 * k + 1) := by
    simpa [add_zero] using parity_sum_lt_seqA hb 0 (by decide) k hε
  have hAx : (compA b).natCount x = 1 + ∑ j ∈ Finset.range (k + 1), ε j * P j :=
    hb.compA_natCount_eq hε
  have hBx : (compB b).natCount x = Q k := hb.compB_natCount_of_between hx_lo hx_hi
  have hsplitA : (compA b).natCount x ≤ 2 * P k - P (r + 1) + (ε r + 1) * P r := by
    rw [hAx, Finset.sum_range_succ, hk1, one_mul]
    have hrk : r + 1 ≤ k := hr.le
    rw [← Finset.sum_range_add_sum_Ico _ hrk, Finset.sum_range_succ]
    have hlow : 1 + ∑ j ∈ Finset.range r, ε j * P j ≤ P r := by
      calc 1 + ∑ j ∈ Finset.range r, ε j * P j
          ≤ 1 + ∑ j ∈ Finset.range r, (b (2 * j + 1) - 1) * P j :=
            Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _
              (hε j (by rw [Finset.mem_range] at hj; omega))) 1
        _ = P r := one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 1)) (fun i ↦ hb.pos _) r
    have hmid : ∑ j ∈ Finset.Ico (r + 1) k, ε j * P j = P k - P (r + 1) := by
      have hsub : ∑ j ∈ Finset.Ico (r + 1) k, ε j * P j =
          ∑ j ∈ Finset.Ico (r + 1) k, (b (2 * j + 1) - 1) * P j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_Ico] at hj; rw [hr_tail j (by omega) hj.2]
      have htel_k : 1 + ∑ j ∈ Finset.range k, (b (2 * j + 1) - 1) * P j = P k :=
        one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 1)) (fun i ↦ hb.pos _) k
      have htel_r : 1 + ∑ j ∈ Finset.range (r + 1), (b (2 * j + 1) - 1) * P j = P (r + 1) :=
        one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 1)) (fun i ↦ hb.pos _) (r + 1)
      rw [← Finset.sum_range_add_sum_Ico _ hrk] at htel_k
      dsimp only [P] at hsub htel_k htel_r ⊢
      omega
    have hPr1_le : P (r + 1) ≤ P k := by
      dsimp only [P]
      rw [← Finset.prod_range_mul_prod_Ico _ hrk]
      exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ ↦ hb.pos _)
    rw [hmid, add_mul, one_mul]
    omega
  have hx_split : x ≥ (∑ j ∈ Finset.Ico (r + 1) k, (b (2 * j + 1) - 1) * seqA b (2 * j)) +
      seqA b (2 * k) + ε r * seqA b (2 * r) := by
    dsimp only [x]
    rw [Finset.sum_range_succ, hk1, one_mul, ← Finset.sum_range_add_sum_Ico _ hr.le,
      Finset.sum_range_succ]
    have hmid : ∑ j ∈ Finset.Ico (r + 1) k, ε j * seqA b (2 * j) =
        ∑ j ∈ Finset.Ico (r + 1) k, (b (2 * j + 1) - 1) * seqA b (2 * j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; rw [hr_tail j (by omega) hj.2]
    omega
  let C : ℕ := ∏ i ∈ Finset.Ico r k, b (2 * i + 2)
  let Rprod : ℕ := ∏ i ∈ Finset.Ico r k, b (2 * i + 1)
  have hQ_split : Q k = Q r * C := by
    dsimp only [Q, C]; exact (Finset.prod_range_mul_prod_Ico _ (by omega : r ≤ k)).symm
  have hP_split : P k = P r * Rprod := by
    dsimp only [P, Rprod]; exact (Finset.prod_range_mul_prod_Ico _ (by omega : r ≤ k)).symm
  have hPr_Qk : P r * Q k = seqA b (2 * r) * C := by
    rw [hQ_split, ← mul_assoc, prod_even_odd_shift hb.zero_eq r]
  have hPk_Qk : P k * Q k = seqA b (2 * k) := prod_even_odd_shift hb.zero_eq k
  have hPr1_Qk : P (r + 1) * Q k = b (2 * r + 1) * (seqA b (2 * r) * C) := by
    have hPr1 : P (r + 1) = P r * b (2 * r + 1) := Finset.prod_range_succ _ r
    calc P (r + 1) * Q k = P r * b (2 * r + 1) * Q k := by rw [hPr1]
      _ = b (2 * r + 1) * (P r * Q k) := by ring
      _ = b (2 * r + 1) * (seqA b (2 * r) * C) := by rw [hPr_Qk]
  have hC_ge4 : 4 ≤ C :=
    four_le_prod_two_le (by rw [Nat.card_Ico]; omega) _ fun i _ ↦ hb.two_le (by omega)
  have hPk_ge_Pr1 : P (r + 1) ≤ P k := by
    dsimp only [P]; rw [← Finset.prod_range_mul_prod_Ico _ hr.le]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ ↦ hb.pos _)
  have hnum_le : (compA b).natCount x * (compB b).natCount x ≤
      (2 * seqA b (2 * k) - (b (2 * r + 1) - 1) * (seqA b (2 * r) * C)) +
        ε r * (seqA b (2 * r) * C) := by
    rw [hBx]
    have h1 := Nat.mul_le_mul_right (Q k) hsplitA
    have hb1 : 1 ≤ b (2 * r + 1) := Nat.one_le_of_lt (hb.two_le (by omega))
    have hPr1_le_2Pk : P (r + 1) ≤ 2 * P k := hPk_ge_Pr1.trans (by omega)
    rw [Nat.add_mul, Nat.sub_mul, mul_assoc (ε r + 1), add_mul (ε r) 1, one_mul,
      mul_assoc 2, hPk_Qk, hPr1_Qk, hPr_Qk] at h1
    have hsub0 : b (2 * r + 1) * (seqA b (2 * r) * C) ≤ 2 * seqA b (2 * k) := by
      have h1' : P (r + 1) * Q k ≤ P k * Q k := Nat.mul_le_mul_right _ hPk_ge_Pr1
      rw [hPr1_Qk, hPk_Qk] at h1'
      omega
    have hsub_le : (b (2 * r + 1) - 1) * (seqA b (2 * r) * C) ≤ 2 * seqA b (2 * k) := by
      rw [Nat.sub_mul, one_mul]; omega
    zify [hPr1_le_2Pk, hsub0, hsub_le, hb1] at h1 ⊢
    linarith only [h1]
  let tailSum : ℕ := ∑ j ∈ Finset.Ico (r + 1) k, (b (2 * j + 1) - 1) * seqA b (2 * j)
  let a₁ : ℤ := (seqA b (2 * r) * C : ℕ)
  let b₁ : ℤ :=
    2 * (seqA b (2 * k) : ℤ) - ((b (2 * r + 1) - 1 : ℕ) : ℤ) * (seqA b (2 * r) * C : ℕ)
  let a₂ : ℤ := (seqA b (2 * r) : ℕ)
  let b₂ : ℤ := (seqA b (2 * k) + tailSum : ℕ)
  let u : ℤ := ((b (2 * r + 1) - 2 : ℕ) : ℤ)
  have hb_ge2 : 2 ≤ b (2 * r + 1) := hb.two_le (by omega)
  have hu_ge0 : (0 : ℤ) ≤ ((ε r : ℕ) : ℤ) := Int.natCast_nonneg _
  have hx_le_u : ((ε r : ℕ) : ℤ) ≤ u := by dsimp only [u]; exact_mod_cast hr_lt
  have hratio_le1 : ratioAB (compA b) (compB b) (x : ℝ) ≤
      ((a₁ * (ε r : ℤ) + b₁ : ℤ) : ℝ) / ((a₂ * (ε r : ℤ) + b₂ : ℤ) : ℝ) := by
    rw [ratioAB_natCast]
    have hden_pos : (0 : ℝ) < ((a₂ * (ε r : ℤ) + b₂ : ℤ) : ℝ) := by
      have hpos : (0 : ℝ) < (seqA b (2 * k) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos (2 * k))
      dsimp only [a₂, b₂]; push_cast; positivity
    have hsub_le : (b (2 * r + 1) - 1) * (seqA b (2 * r) * C) ≤ 2 * seqA b (2 * k) := by
      have h1' : b (2 * r + 1) * (seqA b (2 * r) * C) ≤ seqA b (2 * k) := by
        rw [← hPr1_Qk, ← hPk_Qk]; exact Nat.mul_le_mul_right _ hPk_ge_Pr1
      have h2' : (b (2 * r + 1) - 1) * (seqA b (2 * r) * C) ≤
          b (2 * r + 1) * (seqA b (2 * r) * C) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    have hnum_r : ((compA b).natCount x * (compB b).natCount x : ℝ) ≤
        ((a₁ * (ε r : ℤ) + b₁ : ℤ) : ℝ) := by
      have hz : ((compA b).natCount x * (compB b).natCount x : ℝ) ≤
          ((2 * seqA b (2 * k) - (b (2 * r + 1) - 1) * (seqA b (2 * r) * C)) : ℕ) +
            (ε r : ℝ) * (seqA b (2 * r) * C : ℕ) := by
        exact_mod_cast hnum_le
      rw [Nat.cast_sub hsub_le] at hz
      dsimp only [a₁, b₁]
      push_cast at hz ⊢
      linarith only [hz]
    have hden_r : ((a₂ * (ε r : ℤ) + b₂ : ℤ) : ℝ) ≤ (x : ℝ) := by
      have hx' : seqA b (2 * r) * ε r + (seqA b (2 * k) + tailSum) ≤ x := by
        dsimp only [tailSum]; rw [mul_comm (seqA b (2 * r))]; omega
      dsimp only [a₂, b₂]; exact_mod_cast hx'
    have hnum_rhs_nn : 0 ≤ ((a₁ * (ε r : ℤ) + b₁ : ℤ) : ℝ) := le_trans (by positivity) hnum_r
    exact div_le_div₀ hnum_rhs_nn hnum_r hden_pos hden_r
  have hdet : 0 ≤ a₁ * b₂ - a₂ * b₁ := by
    dsimp only [a₁, b₁, a₂, b₂]
    have h1 : 2 * (seqA b (2 * k) : ℤ) ≤
        (C : ℤ) * ((seqA b (2 * k) + tailSum : ℕ) : ℤ) := by
      have hC2 : (2 : ℤ) ≤ (C : ℤ) := by exact_mod_cast (by omega : 2 ≤ C)
      have hA0 : (0 : ℤ) ≤ (seqA b (2 * k) : ℤ) := Int.natCast_nonneg _
      have ht0 : (0 : ℤ) ≤ (tailSum : ℤ) := Int.natCast_nonneg _
      push_cast
      calc (2 : ℤ) * (seqA b (2 * k) : ℤ)
          ≤ (C : ℤ) * (seqA b (2 * k) : ℤ) := mul_le_mul_of_nonneg_right hC2 hA0
        _ ≤ (C : ℤ) * ((seqA b (2 * k) : ℤ) + (tailSum : ℤ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht0]) (by linarith only [hC2])
    have hAr : (0 : ℤ) ≤ (seqA b (2 * r) : ℤ) := Int.natCast_nonneg _
    have hprod_nn : (0 : ℤ) ≤ ((b (2 * r + 1) - 1 : ℕ) : ℤ) *
        ((seqA b (2 * r) : ℤ) * (C : ℤ)) := by positivity
    push_cast at h1 ⊢
    calc (0 : ℤ) ≤ (seqA b (2 * r) : ℤ) *
          ((C : ℤ) * ((seqA b (2 * k) : ℤ) + (tailSum : ℤ)) -
            (2 * (seqA b (2 * k) : ℤ) - ((b (2 * r + 1) - 1 : ℕ) : ℤ) *
              ((seqA b (2 * r) : ℤ) * (C : ℤ)))) := mul_nonneg hAr (by linarith)
      _ = _ := by ring
  have hden : ∀ t : ℤ, 0 ≤ t → t ≤ u → 0 < a₂ * t + b₂ := fun t ht _ ↦ by
    dsimp only [a₂, b₂]
    have hAr_nn : (0 : ℤ) ≤ (seqA b (2 * r) : ℤ) := Int.natCast_nonneg _
    have hAk_pos : (0 : ℤ) < (seqA b (2 * k) : ℤ) := Int.natCast_pos.mpr (hb.seqA_pos (2 * k))
    have htail_nn : (0 : ℤ) ≤ (tailSum : ℤ) := Int.natCast_nonneg _
    push_cast
    linarith [mul_nonneg hAr_nn ht]
  have hfrac := linear_frac_int_le hdet hden hu_ge0 hx_le_u
  have hAk_pos : (0 : ℝ) < (seqA b (2 * k) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos (2 * k))
  have hseqA_rel : (seqA b (2 * k) : ℝ) = (seqA b (2 * r) : ℝ) * (Rprod : ℝ) * (C : ℝ) := by
    have hnat : seqA b (2 * k) = seqA b (2 * r) * Rprod * C := by
      rw [← hPk_Qk, hP_split, hQ_split]
      calc (P r * Rprod) * (Q r * C) = (P r * Q r) * Rprod * C := by ring
        _ = seqA b (2 * r) * Rprod * C := by rw [prod_even_odd_shift hb.zero_eq r]
    exact_mod_cast hnat
  let Qv : ℝ := 1 / (Rprod : ℝ)
  let Rv : ℝ := ((tailSum : ℝ) + ((b (2 * r + 1) - 2 : ℕ) : ℝ) * (seqA b (2 * r) : ℝ)) /
      (seqA b (2 * k) : ℝ)
  have hu_eval : ((a₁ * u + b₁ : ℤ) : ℝ) / ((a₂ * u + b₂ : ℤ) : ℝ) = (2 - Qv) / (1 + Rv) := by
    dsimp only [a₁, b₁, a₂, b₂, u, Qv, Rv]
    push_cast
    have hsub1 : ((b (2 * r + 1) - 1 : ℕ) : ℝ) = (b (2 * r + 1) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub2 : ((b (2 * r + 1) - 2 : ℕ) : ℝ) = (b (2 * r + 1) : ℝ) - 2 := by
      rw [Nat.cast_sub hb_ge2]; norm_num
    have hRprod_pos : (0 : ℝ) < (Rprod : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ hb.pos _)
    have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
    have hAr_pos : (0 : ℝ) < (seqA b (2 * r) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos (2 * r))
    rw [hsub1, hsub2, hseqA_rel]
    have hRv_nn : 0 ≤ (tailSum : ℝ) + ((b (2 * r + 1) : ℝ) - 2) * (seqA b (2 * r) : ℝ) := by
      have : (2 : ℝ) ≤ (b (2 * r + 1) : ℝ) := by exact_mod_cast hb_ge2
      positivity
    have hden_pos : (0 : ℝ) < 1 + ((tailSum : ℝ) + ((b (2 * r + 1) : ℝ) - 2) *
        (seqA b (2 * r) : ℝ)) / ((seqA b (2 * r) : ℝ) * (Rprod : ℝ) * (C : ℝ)) := by positivity
    field_simp [hRprod_pos.ne', hC_pos.ne', hAr_pos.ne']
    ring
  have hD_sub_R : termDStar b (2 * k) - Rv = (seqY b r : ℝ) / (seqA b (2 * k) : ℝ) := by
    have hD : termDStar b (2 * k) = (seqY b k : ℝ) / (seqA b (2 * k) : ℝ) - 1 := by
      linarith [hb.seqY_div_seqA k]
    rw [hD]
    dsimp only [Rv]
    have hsub2 : ((b (2 * r + 1) - 2 : ℕ) : ℝ) = (b (2 * r + 1) : ℝ) - 2 := by
      rw [Nat.cast_sub hb_ge2]; norm_num
    have hnat_y : seqY b k = seqY b r + ((b (2 * r + 1) - 2) * seqA b (2 * r) + tailSum) +
        seqA b (2 * k) := by
      rw [seqY_def, seqY_def]; dsimp only [tailSum]
      have hsub_r : ∑ i ∈ Finset.range k, (b (2 * i + 1) - 1) * seqA b (2 * i) =
          (∑ i ∈ Finset.range r, (b (2 * i + 1) - 1) * seqA b (2 * i)) +
            ((b (2 * r + 1) - 1) * seqA b (2 * r) +
              ∑ i ∈ Finset.Ico (r + 1) k, (b (2 * i + 1) - 1) * seqA b (2 * i)) := by
        rw [← Finset.sum_range_add_sum_Ico _ (show r ≤ k by omega),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : r < k)]
      rw [hsub_r]
      have hmul : (b (2 * r + 1) - 1) * seqA b (2 * r) =
          seqA b (2 * r) + (b (2 * r + 1) - 2) * seqA b (2 * r) := by
        calc (b (2 * r + 1) - 1) * seqA b (2 * r)
            = (1 + (b (2 * r + 1) - 2)) * seqA b (2 * r) := by congr 1; omega
          _ = seqA b (2 * r) + (b (2 * r + 1) - 2) * seqA b (2 * r) := by rw [add_mul, one_mul]
      omega
    have hreal_y : (seqY b k : ℝ) = (seqY b r : ℝ) +
        (((b (2 * r + 1) : ℝ) - 2) * (seqA b (2 * r) : ℝ) + (tailSum : ℝ)) +
        (seqA b (2 * k) : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hnat_y
      push_cast at this
      rwa [hsub2] at this
    rw [hreal_y, hsub2]
    field_simp [hAk_pos.ne']
    ring
  have hfinal : (2 - Qv) / (1 + Rv) ≤ 2 / (1 + termDStar b (2 * k)) := by
    have hD_nn : 0 ≤ termDStar b (2 * k) := (hb.termDStar_bounds (by omega)).1
    have hRv_nn : 0 ≤ Rv := by
      dsimp only [Rv]
      have : (0 : ℝ) ≤ ((b (2 * r + 1) - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      positivity
    rw [div_le_div_iff₀ (by linarith only [hRv_nn]) (by linarith only [hD_nn])]
    have hyr_lt : (seqY b r : ℝ) < 2 * (seqA b (2 * r) : ℝ) := by exact_mod_cast (hb.seqY_lt r).1
    have hRprod_pos : (0 : ℝ) < (Rprod : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ hb.pos _)
    have hC_ge4_r : (4 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_ge4
    have hAr_pos : (0 : ℝ) < (seqA b (2 * r) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos (2 * r))
    have hbound1 : 2 * (termDStar b (2 * k) - Rv) ≤ Qv := by
      rw [hD_sub_R, hseqA_rel]
      dsimp only [Qv]
      have h1 : 2 * ((seqY b r : ℝ) / ((seqA b (2 * r) : ℝ) * (Rprod : ℝ) * (C : ℝ))) ≤
          (4 * (seqA b (2 * r) : ℝ)) / ((seqA b (2 * r) : ℝ) * (Rprod : ℝ) * (C : ℝ)) := by
        have : 2 * (seqY b r : ℝ) ≤ 4 * (seqA b (2 * r) : ℝ) := by linarith only [hyr_lt]
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right this (by positivity)
      have h2 : (4 * (seqA b (2 * r) : ℝ)) / ((seqA b (2 * r) : ℝ) * (Rprod : ℝ) * (C : ℝ)) =
          4 / ((Rprod : ℝ) * (C : ℝ)) := by
        field_simp [hAr_pos.ne']
      have h3 : 4 / ((Rprod : ℝ) * (C : ℝ)) ≤ 1 / (Rprod : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hRprod_pos]
        calc 4 * (Rprod : ℝ) = (Rprod : ℝ) * 4 := mul_comm _ _
          _ ≤ (Rprod : ℝ) * (C : ℝ) := mul_le_mul_of_nonneg_left hC_ge4_r hRprod_pos.le
          _ = 1 * ((Rprod : ℝ) * (C : ℝ)) := (one_mul _).symm
      exact h1.trans (h2.trans_le h3)
    have hbound2 : Qv ≤ Qv * (1 + termDStar b (2 * k)) := by
      have hQv_nn : 0 ≤ Qv := by dsimp only [Qv]; positivity
      exact le_mul_of_one_le_right hQv_nn (by linarith only [hD_nn])
    have hle : 2 * (termDStar b (2 * k) - Rv) ≤ Qv * (1 + termDStar b (2 * k)) :=
      hbound1.trans hbound2
    linarith only [hle]
  rw [hb.ratioAB_seqY k]
  exact hratio_le1.trans (hfrac.trans (hu_eval.le.trans hfinal))

private lemma ratioAB_le_seqY_case_eps1_pred {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k0 : ℕ)
    {ε : ℕ → ℕ} (hε : ∀ j ≤ k0 + 1, ε j ≤ b (2 * j + 1) - 1) (hk1 : ε (k0 + 1) = 1) :
    ratioAB (compA b) (compB b)
        ((∑ j ∈ Finset.range (k0 + 2), ε j * seqA b (2 * j) : ℕ) : ℝ) ≤
      ratioAB (compA b) (compB b)
        ((∑ j ∈ Finset.range (k0 + 2),
          (if j = k0 then b (2 * k0 + 1) - 1 else ε j) * seqA b (2 * j) : ℕ) : ℝ) := by
  let ε' : ℕ → ℕ := fun j ↦ if j = k0 then b (2 * k0 + 1) - 1 else ε j
  let x := ∑ j ∈ Finset.range (k0 + 2), ε j * seqA b (2 * j)
  let x' := ∑ j ∈ Finset.range (k0 + 2), ε' j * seqA b (2 * j)
  let P := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 1)
  let Q := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 2)
  have hε'k : ε' (k0 + 1) = 1 := by dsimp only [ε']; rw [ite_eq_right (by omega), hk1]
  have hε'k0 : ε' k0 = b (2 * k0 + 1) - 1 := by dsimp only [ε']; simp
  have hε' : ∀ j ≤ k0 + 1, ε' j ≤ b (2 * j + 1) - 1 := fun j hj ↦ by
    dsimp only [ε']; split_ifs with hjk
    · subst hjk; exact le_rfl
    · exact hε j hj
  have hx_lo : seqA b (2 * (k0 + 1)) ≤ x := by
    dsimp only [x]; rw [Finset.sum_range_succ, hk1, one_mul]; exact Nat.le_add_left _ _
  have hx_hi : x < seqA b (2 * (k0 + 1) + 1) := by
    simpa [add_zero] using parity_sum_lt_seqA hb 0 (by decide) (k0 + 1) hε
  have hx'_lo : seqA b (2 * (k0 + 1)) ≤ x' := by
    dsimp only [x']; rw [Finset.sum_range_succ, hε'k, one_mul]; exact Nat.le_add_left _ _
  have hx'_hi : x' < seqA b (2 * (k0 + 1) + 1) := by
    simpa [add_zero] using parity_sum_lt_seqA hb 0 (by decide) (k0 + 1) hε'
  have hBx : (compB b).natCount x = Q (k0 + 1) := hb.compB_natCount_of_between hx_lo hx_hi
  have hBx' : (compB b).natCount x' = Q (k0 + 1) := hb.compB_natCount_of_between hx'_lo hx'_hi
  let c0 : ℕ := 1 + ∑ j ∈ Finset.range k0, ε j * P j
  have hc0_le : c0 ≤ P k0 := by
    calc c0 ≤ 1 + ∑ j ∈ Finset.range k0, (b (2 * j + 1) - 1) * P j :=
          Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _
            (hε j (by rw [Finset.mem_range] at hj; omega))) 1
      _ = P k0 := one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 1)) (fun i ↦ hb.pos _) k0
  have hAx : (compA b).natCount x = c0 + ε k0 * P k0 + P (k0 + 1) := by
    rw [hb.compA_natCount_eq hε, Finset.sum_range_succ, hk1, one_mul, Finset.sum_range_succ]
    dsimp only [c0, P]; omega
  have hAx' : (compA b).natCount x' = c0 + (b (2 * k0 + 1) - 1) * P k0 + P (k0 + 1) := by
    rw [hb.compA_natCount_eq hε']
    have heq0 : ∑ j ∈ Finset.range k0, ε' j * P j = ∑ j ∈ Finset.range k0, ε j * P j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; dsimp only [ε']; rw [ite_eq_right (by omega)]
    rw [Finset.sum_range_succ, hε'k, one_mul, Finset.sum_range_succ]
    dsimp only [c0, P] at heq0 ⊢
    rw [heq0, hε'k0]; omega
  let d0 : ℕ := ∑ j ∈ Finset.range k0, ε j * seqA b (2 * j)
  have hx_eq : x = d0 + ε k0 * seqA b (2 * k0) + seqA b (2 * (k0 + 1)) := by
    dsimp only [x, d0]; rw [Finset.sum_range_succ, hk1, one_mul, Finset.sum_range_succ]
  have hx'_eq : x' = d0 + (b (2 * k0 + 1) - 1) * seqA b (2 * k0) + seqA b (2 * (k0 + 1)) := by
    dsimp only [x', d0]
    have heq0 : ∑ j ∈ Finset.range k0, ε' j * seqA b (2 * j) =
        ∑ j ∈ Finset.range k0, ε j * seqA b (2 * j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; dsimp only [ε']; rw [ite_eq_right (by omega)]
    rw [Finset.sum_range_succ, hε'k, one_mul, Finset.sum_range_succ, heq0, hε'k0]
  have hPk0_Qk : P k0 * Q (k0 + 1) = b (2 * (k0 + 1)) * seqA b (2 * k0) := by
    have hQk : Q (k0 + 1) = Q k0 * b (2 * (k0 + 1)) := Finset.prod_range_succ _ k0
    rw [hQk, ← mul_assoc, prod_even_odd_shift hb.zero_eq k0, mul_comm]
  have hPk_Qk : P (k0 + 1) * Q (k0 + 1) = seqA b (2 * (k0 + 1)) :=
    prod_even_odd_shift hb.zero_eq (k0 + 1)
  let a₁ : ℤ := (b (2 * (k0 + 1)) * seqA b (2 * k0) : ℕ)
  let b₁ : ℤ := ((c0 + P (k0 + 1)) * Q (k0 + 1) : ℕ)
  let a₂ : ℤ := (seqA b (2 * k0) : ℕ)
  let b₂ : ℤ := (d0 + seqA b (2 * (k0 + 1)) : ℕ)
  have hdet : 0 ≤ a₁ * b₂ - a₂ * b₁ := by
    dsimp only [a₁, b₁, a₂, b₂]
    have hc0_Qk : ((c0 + P (k0 + 1)) * Q (k0 + 1) : ℕ) ≤
        b (2 * (k0 + 1)) * seqA b (2 * k0) + seqA b (2 * (k0 + 1)) := by
      rw [add_mul, hPk_Qk, ← hPk0_Qk]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc0_le) _
    have hAk_eq : seqA b (2 * (k0 + 1)) =
        seqA b (2 * k0) * b (2 * k0 + 1) * b (2 * (k0 + 1)) := by
      rw [show 2 * (k0 + 1) = 2 * k0 + 2 by omega, seqA_succ, seqA_succ]
    have h1 : ((c0 + P (k0 + 1)) * Q (k0 + 1) : ℤ) ≤
        (b (2 * (k0 + 1)) : ℤ) * (seqA b (2 * k0) : ℤ) + (seqA b (2 * (k0 + 1)) : ℤ) := by
      exact_mod_cast hc0_Qk
    have h2 : (b (2 * (k0 + 1)) : ℤ) * (seqA b (2 * k0) : ℤ) ≤ (seqA b (2 * (k0 + 1)) : ℤ) := by
      exact_mod_cast (by
        rw [hAk_eq]
        calc b (2 * (k0 + 1)) * seqA b (2 * k0) = seqA b (2 * k0) * 1 * b (2 * (k0 + 1)) := by ring
          _ ≤ seqA b (2 * k0) * b (2 * k0 + 1) * b (2 * (k0 + 1)) := by
              gcongr; have := hb.two_le (show 1 ≤ 2 * k0 + 1 by omega); omega)
    have h3 : (2 : ℤ) ≤ (b (2 * (k0 + 1)) : ℤ) := by exact_mod_cast hb.two_le (by omega)
    have hAk0_ge0 : (0 : ℤ) ≤ (seqA b (2 * k0) : ℤ) := Int.natCast_nonneg _
    have hd0_ge0 : (0 : ℤ) ≤ (d0 : ℤ) := Int.natCast_nonneg _
    have hCb : (b (2 * (k0 + 1)) : ℤ) * ((d0 : ℤ) + (seqA b (2 * (k0 + 1)) : ℤ)) ≥
        ((c0 + P (k0 + 1)) * Q (k0 + 1) : ℤ) := by nlinarith
    push_cast at hCb ⊢
    calc (0 : ℤ) ≤ (seqA b (2 * k0) : ℤ) *
          ((b (2 * (k0 + 1)) : ℤ) * ((d0 : ℤ) + (seqA b (2 * (k0 + 1)) : ℤ)) -
            (((c0 : ℤ) + (P (k0 + 1) : ℤ)) * (Q (k0 + 1) : ℤ))) := mul_nonneg hAk0_ge0 (by linarith)
      _ = _ := by ring
  have hden : ∀ t : ℤ, 0 ≤ t → t ≤ ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) → 0 < a₂ * t + b₂ :=
    fun t ht _ ↦ by
      dsimp only [a₂, b₂]
      have hAr_nn : (0 : ℤ) ≤ (seqA b (2 * k0) : ℤ) := Int.natCast_nonneg _
      have hAk_pos : (0 : ℤ) < (seqA b (2 * (k0 + 1)) : ℤ) :=
        Int.natCast_pos.mpr (hb.seqA_pos (2 * (k0 + 1)))
      have hd0_nn : (0 : ℤ) ≤ (d0 : ℤ) := Int.natCast_nonneg _
      push_cast
      linarith [mul_nonneg hAr_nn ht]
  have hle_u : ((ε k0 : ℕ) : ℤ) ≤ ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) := by
    exact_mod_cast hε k0 (by omega)
  have hfrac := linear_frac_int_le hdet hden (Int.natCast_nonneg _) hle_u
  have hx_lhs : ratioAB (compA b) (compB b) (x : ℝ) =
      ((a₁ * (ε k0 : ℤ) + b₁ : ℤ) : ℝ) / ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) := by
    rw [ratioAB_natCast, hAx, hBx]
    have hnum : (((c0 + ε k0 * P k0 + P (k0 + 1)) * Q (k0 + 1) : ℕ) : ℝ) =
        ((a₁ * (ε k0 : ℤ) + b₁ : ℤ) : ℝ) := by
      have hnat : (c0 + ε k0 * P k0 + P (k0 + 1)) * Q (k0 + 1) =
          b (2 * (k0 + 1)) * seqA b (2 * k0) * ε k0 + (c0 + P (k0 + 1)) * Q (k0 + 1) := by
        calc (c0 + ε k0 * P k0 + P (k0 + 1)) * Q (k0 + 1)
            = ε k0 * (P k0 * Q (k0 + 1)) + (c0 + P (k0 + 1)) * Q (k0 + 1) := by ring
          _ = b (2 * (k0 + 1)) * seqA b (2 * k0) * ε k0 +
              (c0 + P (k0 + 1)) * Q (k0 + 1) := by rw [hPk0_Qk]; ring
      dsimp only [a₁, b₁]
      have hz := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hz ⊢; exact hz
    have hden' : (x : ℝ) = ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) := by
      have hnat : x = seqA b (2 * k0) * ε k0 + (d0 + seqA b (2 * (k0 + 1))) := by
        rw [hx_eq]; ring
      dsimp only [a₂, b₂]
      have hz := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hz ⊢; exact hz
    rw [← Nat.cast_mul, hnum, hden']
  have hx_rhs : ratioAB (compA b) (compB b) (x' : ℝ) =
      ((a₁ * ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) + b₁ : ℤ) : ℝ) /
        ((a₂ * ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) + b₂ : ℤ) : ℝ) := by
    rw [ratioAB_natCast, hAx', hBx']
    have hnum : (((c0 + (b (2 * k0 + 1) - 1) * P k0 + P (k0 + 1)) * Q (k0 + 1) : ℕ) : ℝ) =
        ((a₁ * ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) + b₁ : ℤ) : ℝ) := by
      have hnat : (c0 + (b (2 * k0 + 1) - 1) * P k0 + P (k0 + 1)) * Q (k0 + 1) =
          b (2 * (k0 + 1)) * seqA b (2 * k0) * (b (2 * k0 + 1) - 1) +
            (c0 + P (k0 + 1)) * Q (k0 + 1) := by
        calc (c0 + (b (2 * k0 + 1) - 1) * P k0 + P (k0 + 1)) * Q (k0 + 1)
            = (b (2 * k0 + 1) - 1) * (P k0 * Q (k0 + 1)) +
              (c0 + P (k0 + 1)) * Q (k0 + 1) := by ring
          _ = b (2 * (k0 + 1)) * seqA b (2 * k0) * (b (2 * k0 + 1) - 1) +
              (c0 + P (k0 + 1)) * Q (k0 + 1) := by rw [hPk0_Qk]; ring
      dsimp only [a₁, b₁]
      have hz := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hz ⊢; exact hz
    have hden' : (x' : ℝ) = ((a₂ * ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) + b₂ : ℤ) : ℝ) := by
      have hnat : x' = seqA b (2 * k0) * (b (2 * k0 + 1) - 1) + (d0 + seqA b (2 * (k0 + 1))) := by
        rw [hx'_eq]; ring
      dsimp only [a₂, b₂]
      have hz := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hz ⊢; exact hz
    rw [← Nat.cast_mul, hnum, hden']
  rw [hx_lhs, hx_rhs]
  exact hfrac

/-- Sharp even mixed-radix extremal bound: for `x = ∑ j ≤ k, ε j * a_{2j} ∈ A` with
`0 ≤ ε j ≤ b_{2j+1} - 1` and positive leading digit `1 ≤ ε k`,
`A(x) B(x) / x ≤ A(y_k) B(y_k) / y_k`. -/
theorem IsAdmissibleRadix.ratioAB_le_seqY {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k : ℕ}
    {ε : ℕ → ℕ} (hε : ∀ j ≤ k, ε j ≤ b (2 * j + 1) - 1) (hk_pos : 1 ≤ ε k) :
    ratioAB (compA b) (compB b) ((∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j) : ℕ) : ℝ) ≤
      ratioAB (compA b) (compB b) (seqY b k : ℝ) := by
  let x := ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j)
  change ratioAB (compA b) (compB b) (x : ℝ) ≤ ratioAB (compA b) (compB b) (seqY b k : ℝ)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hx_eq : x = ε 0 := by simp [x, seqA_zero, hb.zero_eq]
    have hAx : (compA b).natCount x = 1 + ε 0 := by
      simpa [x, seqA_zero, hb.zero_eq] using hb.compA_natCount_eq hε
    have hBx : (compB b).natCount x = 1 := by
      have hlo : seqA b (2 * 0) ≤ x := by rw [hx_eq, seqA_zero, hb.zero_eq]; exact hk_pos
      have hhi : x < seqA b (2 * 0 + 1) := by
        simpa [x] using parity_sum_lt_seqA hb 0 (by decide) 0 hε
      simpa using hb.compB_natCount_of_between hlo hhi
    have hy0 : termDStar b (2 * 0) = 0 := by rw [termDStar_even, Nat.mul_zero, termD_zero]
    rw [hb.ratioAB_seqY 0, hy0, ratioAB_natCast, hAx, hBx, hx_eq]
    have hε0_pos : (0 : ℝ) < (ε 0 : ℝ) := Nat.cast_pos.mpr hk_pos
    have hε0_ge1 : (1 : ℝ) ≤ (ε 0 : ℝ) := by exact_mod_cast hk_pos
    rw [add_zero, div_one, Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_one,
      div_le_iff₀ hε0_pos]
    linarith
  · have hx_lo : seqA b (2 * k) ≤ x := by
      dsimp only [x]; rw [Finset.sum_range_succ]
      exact le_trans (Nat.le_mul_of_pos_left _ hk_pos) (Nat.le_add_left _ _)
    have hx_hi : x < seqA b (2 * k + 1) := by
      simpa [add_zero] using parity_sum_lt_seqA hb 0 (by decide) k hε
    have hAx := hb.compA_natCount_eq hε
    have hBx := hb.compB_natCount_of_between hx_lo hx_hi
    by_cases hεk3 : 3 ≤ ε k
    · have hAx_le : (compA b).natCount x ≤ (ε k + 1) * ∏ i ∈ Finset.range k, b (2 * i + 1) := by
        rw [hAx, Finset.sum_range_succ, ← add_assoc]
        have hlow : 1 + ∑ j ∈ Finset.range k, ε j * ∏ i ∈ Finset.range j, b (2 * i + 1) ≤
            ∏ i ∈ Finset.range k, b (2 * i + 1) := by
          calc 1 + ∑ j ∈ Finset.range k, ε j * ∏ i ∈ Finset.range j, b (2 * i + 1)
              ≤ 1 + ∑ j ∈ Finset.range k,
                  (b (2 * j + 1) - 1) * ∏ i ∈ Finset.range j, b (2 * i + 1) :=
                Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _
                  (hε j (by rw [Finset.mem_range] at hj; omega))) 1
            _ = ∏ i ∈ Finset.range k, b (2 * i + 1) :=
                one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 1)) (fun i ↦ hb.pos _) k
        rw [add_mul, one_mul]
        omega
      have hprod_le : (compA b).natCount x * (compB b).natCount x ≤ (ε k + 1) * seqA b (2 * k) := by
        rw [hBx]
        calc (compA b).natCount x * ∏ i ∈ Finset.range k, b (2 * i + 2)
            ≤ (ε k + 1) * (∏ i ∈ Finset.range k, b (2 * i + 1)) *
                ∏ i ∈ Finset.range k, b (2 * i + 2) := Nat.mul_le_mul_right _ hAx_le
          _ = (ε k + 1) * seqA b (2 * k) := by
              rw [mul_assoc, prod_even_odd_shift hb.zero_eq k]
      have hx_ge : ε k * seqA b (2 * k) ≤ x := by
        dsimp only [x]; rw [Finset.sum_range_succ]; exact Nat.le_add_left _ _
      have hratio1 : ratioAB (compA b) (compB b) (x : ℝ) ≤ 4 / 3 := by
        rw [ratioAB_natCast]
        have hAk_pos : (0 : ℝ) < (seqA b (2 * k) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos (2 * k))
        have hnum_r : ((compA b).natCount x * (compB b).natCount x : ℝ) ≤
            ((ε k : ℝ) + 1) * (seqA b (2 * k) : ℝ) := by exact_mod_cast hprod_le
        have hden_r : (ε k : ℝ) * (seqA b (2 * k) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge
        have hεk_r : (3 : ℝ) ≤ (ε k : ℝ) := by exact_mod_cast hεk3
        calc ((compA b).natCount x * (compB b).natCount x : ℝ) / (x : ℝ)
            ≤ ((ε k : ℝ) + 1) * (seqA b (2 * k) : ℝ) / ((ε k : ℝ) * (seqA b (2 * k) : ℝ)) :=
              div_le_div₀ (by positivity) hnum_r (by positivity) hden_r
          _ = ((ε k : ℝ) + 1) / (ε k : ℝ) := by field_simp [hAk_pos.ne']
          _ ≤ 4 / 3 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]
              linarith
      rw [hb.ratioAB_seqY k]
      have hD_bd := hb.termDStar_bounds (show 1 ≤ 2 * k by omega)
      have hD_le := (hb.termD_bounds (show 1 ≤ 2 * k by omega)).2
      exact hratio1.trans (four_thirds_le_two_div_one_add
        (by exact_mod_cast hb.two_le (by omega)) hD_bd.1 (hD_bd.2.trans hD_le))
    · by_cases hεk2 : ε k = 2
      · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
        let P := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 1)
        let Q := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 2)
        have hc0_le : 1 + ∑ j ∈ Finset.range k0, ε j * P j ≤ P k0 := by
          calc 1 + ∑ j ∈ Finset.range k0, ε j * P j
              ≤ 1 + ∑ j ∈ Finset.range k0, (b (2 * j + 1) - 1) * P j :=
                Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _
                  (hε j (by rw [Finset.mem_range] at hj; omega))) 1
            _ = P k0 := one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 1)) (fun i ↦ hb.pos _) k0
        have hAx_le : (compA b).natCount x ≤ 2 * P (k0 + 1) + (ε k0 + 1) * P k0 := by
          rw [hAx, Finset.sum_range_succ, hεk2, Finset.sum_range_succ]
          dsimp only [P] at hc0_le ⊢
          rw [add_mul (ε k0) 1, one_mul]
          omega
        have hPk0_Qk : P k0 * Q (k0 + 1) = b (2 * (k0 + 1)) * seqA b (2 * k0) := by
          have hQk : Q (k0 + 1) = Q k0 * b (2 * (k0 + 1)) := Finset.prod_range_succ _ k0
          rw [hQk, ← mul_assoc, prod_even_odd_shift hb.zero_eq k0, mul_comm]
        have hPk1_Qk : P (k0 + 1) * Q (k0 + 1) = seqA b (2 * (k0 + 1)) :=
          prod_even_odd_shift hb.zero_eq (k0 + 1)
        let a₁ : ℤ := (b (2 * (k0 + 1)) * seqA b (2 * k0) : ℕ)
        let b₁ : ℤ := (2 * seqA b (2 * (k0 + 1)) + b (2 * (k0 + 1)) * seqA b (2 * k0) : ℕ)
        let a₂ : ℤ := (seqA b (2 * k0) : ℕ)
        let b₂ : ℤ := (2 * seqA b (2 * (k0 + 1)) : ℕ)
        have hratio_le1 : ratioAB (compA b) (compB b) (x : ℝ) ≤
            ((a₁ * (ε k0 : ℤ) + b₁ : ℤ) : ℝ) / ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) := by
          rw [ratioAB_natCast, hBx]
          have hnum : (compA b).natCount x * Q (k0 + 1) ≤
              b (2 * (k0 + 1)) * seqA b (2 * k0) * ε k0 +
                (2 * seqA b (2 * (k0 + 1)) + b (2 * (k0 + 1)) * seqA b (2 * k0)) := by
            have h1 := Nat.mul_le_mul_right (Q (k0 + 1)) hAx_le
            rw [add_mul, mul_assoc 2, hPk1_Qk, mul_assoc (ε k0 + 1), add_mul (ε k0) 1, one_mul,
              hPk0_Qk] at h1
            linarith
          have hden' : seqA b (2 * k0) * ε k0 + 2 * seqA b (2 * (k0 + 1)) ≤ x := by
            dsimp only [x]
            rw [Finset.sum_range_succ, hεk2, Finset.sum_range_succ, mul_comm (ε k0)]
            omega
          have hden_pos : (0 : ℝ) < ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) := by
            have hpos : (0 : ℝ) < (seqA b (2 * (k0 + 1)) : ℝ) :=
              Nat.cast_pos.mpr (hb.seqA_pos (2 * (k0 + 1)))
            dsimp only [a₂, b₂]; push_cast; positivity
          have hnum_r : ((compA b).natCount x * Q (k0 + 1) : ℝ) ≤
              ((a₁ * (ε k0 : ℤ) + b₁ : ℤ) : ℝ) := by
            have hnum_r' : ((compA b).natCount x * Q (k0 + 1) : ℝ) ≤
                ((b (2 * (k0 + 1)) * seqA b (2 * k0) * ε k0 +
                  (2 * seqA b (2 * (k0 + 1)) + b (2 * (k0 + 1)) * seqA b (2 * k0)) : ℕ) : ℝ) :=
              by exact_mod_cast hnum
            dsimp only [a₁, b₁]; push_cast at hnum_r' ⊢; linarith
          have hden_r : ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) ≤ (x : ℝ) := by
            dsimp only [a₂, b₂]; exact_mod_cast hden'
          exact div_le_div₀ (by positivity) hnum_r hden_pos hden_r
        have hdet : 0 ≤ a₁ * b₂ - a₂ * b₁ := by
          dsimp only [a₁, b₁, a₂, b₂]; push_cast
          have hAk_eq : (seqA b (2 * (k0 + 1)) : ℤ) =
              (seqA b (2 * k0) : ℤ) * (b (2 * k0 + 1) : ℤ) * (b (2 * (k0 + 1)) : ℤ) := by
            exact_mod_cast (by rw [show 2 * (k0 + 1) = 2 * k0 + 2 by omega, seqA_succ, seqA_succ])
          have h1 : (2 : ℤ) ≤ (b (2 * (k0 + 1)) : ℤ) := by exact_mod_cast hb.two_le (by omega)
          have h2 : (2 : ℤ) ≤ (b (2 * k0 + 1) : ℤ) := by exact_mod_cast hb.two_le (by omega)
          have hA_nn : (0 : ℤ) ≤ (seqA b (2 * k0) : ℤ) := Int.natCast_nonneg _
          have hsub : (b (2 * (k0 + 1)) : ℤ) * (seqA b (2 * k0) : ℤ) ≤
              (seqA b (2 * (k0 + 1)) : ℤ) := by
            rw [hAk_eq]; nlinarith
          have hmid : (0 : ℤ) ≤ (b (2 * (k0 + 1)) : ℤ) * 2 * (seqA b (2 * (k0 + 1)) : ℤ) -
              (2 * (seqA b (2 * (k0 + 1)) : ℤ) +
                (b (2 * (k0 + 1)) : ℤ) * (seqA b (2 * k0) : ℤ)) := by nlinarith
          calc (0 : ℤ) ≤ (seqA b (2 * k0) : ℤ) *
                ((b (2 * (k0 + 1)) : ℤ) * 2 * (seqA b (2 * (k0 + 1)) : ℤ) -
                  (2 * (seqA b (2 * (k0 + 1)) : ℤ) +
                    (b (2 * (k0 + 1)) : ℤ) * (seqA b (2 * k0) : ℤ))) := mul_nonneg hA_nn hmid
            _ = _ := by ring
        have hden : ∀ t : ℤ, 0 ≤ t → t ≤ ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) → 0 < a₂ * t + b₂ :=
          fun t ht _ ↦ by
            dsimp only [a₂, b₂]
            have h1 : (0 : ℤ) ≤ (seqA b (2 * k0) : ℤ) := Int.natCast_nonneg _
            have h2 : (0 : ℤ) < (seqA b (2 * (k0 + 1)) : ℤ) :=
              Int.natCast_pos.mpr (hb.seqA_pos _)
            push_cast
            linarith [mul_nonneg h1 ht]
        have hle_u : ((ε k0 : ℕ) : ℤ) ≤ ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) := by
          exact_mod_cast hε k0 (by omega)
        have hfrac := linear_frac_int_le hdet hden (Int.natCast_nonneg _) hle_u
        have hu_eval : ((a₁ * ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) + b₁ : ℤ) : ℝ) /
              ((a₂ * ((b (2 * k0 + 1) - 1 : ℕ) : ℤ) + b₂ : ℤ) : ℝ) =
            3 / (2 + 1 / (b (2 * (k0 + 1)) : ℝ) -
              1 / ((b (2 * (k0 + 1)) : ℝ) * (b (2 * (k0 + 1) - 1) : ℝ))) := by
          dsimp only [a₁, b₁, a₂, b₂]; push_cast
          have hsub : ((b (2 * k0 + 1) - 1 : ℕ) : ℝ) = (b (2 * k0 + 1) : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.one_le_of_lt (hb.two_le (by omega))), Nat.cast_one]
          have hAk_eq : (seqA b (2 * (k0 + 1)) : ℝ) =
              (seqA b (2 * k0) : ℝ) * (b (2 * k0 + 1) : ℝ) * (b (2 * (k0 + 1)) : ℝ) := by
            exact_mod_cast (by rw [show 2 * (k0 + 1) = 2 * k0 + 2 by omega, seqA_succ, seqA_succ])
          have hidx : 2 * (k0 + 1) - 1 = 2 * k0 + 1 := by omega
          have hAr_pos : (0 : ℝ) < (seqA b (2 * k0) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos _)
          have hp_pos : (0 : ℝ) < (b (2 * (k0 + 1)) : ℝ) := Nat.cast_pos.mpr (hb.pos _)
          have hq_pos : (0 : ℝ) < (b (2 * k0 + 1) : ℝ) := Nat.cast_pos.mpr (hb.pos _)
          rw [hsub, hidx, hAk_eq]
          field_simp [hAr_pos.ne', hp_pos.ne', hq_pos.ne']
          ring
        rw [hb.ratioAB_seqY (k0 + 1)]
        have hD_nn := (hb.termDStar_bounds (show 1 ≤ 2 * (k0 + 1) by omega)).1
        have hD_le := termD_even_le_three_terms hb hk
        have h32 := three_div_two_add_le_two_div_one_add
          (by exact_mod_cast hb.two_le (by omega))
          (by exact_mod_cast hb.two_le (show 1 ≤ 2 * (k0 + 1) - 1 by omega))
          hD_nn hD_le
        exact hratio_le1.trans (hfrac.trans (hu_eval.le.trans h32))
      · have hk1 : ε k = 1 := by omega
        let S := (Finset.range k).filter fun i ↦ ε i < b (2 * i + 1) - 1
        by_cases hS : S.Nonempty
        · let r := S.max' hS
          have hr_mem : r ∈ S := Finset.max'_mem S hS
          rw [Finset.mem_filter, Finset.mem_range] at hr_mem
          have hr_tail : ∀ i, r < i → i < k → ε i = b (2 * i + 1) - 1 := fun i hri hik ↦ by
            have hnot : i ∉ S := fun him ↦ by have := Finset.le_max' S i him; omega
            rw [Finset.mem_filter, Finset.mem_range] at hnot
            have hle := hε i (by omega)
            omega
          by_cases hr1 : r + 1 < k
          · exact ratioAB_le_seqY_case_r_lt_pred hb hr1 hε hk1 (by omega) hr_tail
          · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
            let ε' : ℕ → ℕ := fun j ↦ if j = k0 then b (2 * k0 + 1) - 1 else ε j
            have hε' : ∀ j ≤ k0 + 1, ε' j ≤ b (2 * j + 1) - 1 := fun j hj ↦ by
              dsimp only [ε']; split_ifs with hjk
              · subst hjk; exact le_rfl
              · exact hε j hj
            have hstep1 := ratioAB_le_seqY_case_eps1_pred hb k0 hε hk1
            let S' := (Finset.range k0).filter fun i ↦ ε i < b (2 * i + 1) - 1
            by_cases hS' : S'.Nonempty
            · let r' := S'.max' hS'
              have hr'_mem : r' ∈ S' := Finset.max'_mem S' hS'
              rw [Finset.mem_filter, Finset.mem_range] at hr'_mem
              have hr'_lt : r' + 1 < k0 + 1 := by omega
              have hr'_tail : ∀ i, r' < i → i < k0 + 1 → ε' i = b (2 * i + 1) - 1 := by
                intro i hri hik
                dsimp only [ε']; split_ifs with hjk
                · rw [hjk]
                · have hnot : i ∉ S' := fun him ↦ by have := Finset.le_max' S' i him; omega
                  rw [Finset.mem_filter, Finset.mem_range] at hnot
                  have hle := hε i (by omega)
                  omega
              have hε'_r' : ε' r' ≤ b (2 * r' + 1) - 2 := by
                dsimp only [ε']; rw [ite_eq_right (by omega)]; omega
              have hε'_k : ε' (k0 + 1) = 1 := by
                dsimp only [ε']; rw [ite_eq_right (by omega), hk1]
              exact hstep1.trans
                (ratioAB_le_seqY_case_r_lt_pred hb hr'_lt hε' hε'_k hε'_r' hr'_tail)
            · have hx'_eq_y : ∑ j ∈ Finset.range (k0 + 2), ε' j * seqA b (2 * j) =
                  seqY b (k0 + 1) := by
                rw [Finset.sum_range_succ, show ε' (k0 + 1) = 1 by
                  dsimp only [ε']; rw [ite_eq_right (by omega), hk1], one_mul, seqY_def]
                congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [Finset.mem_range] at hj
                dsimp only [ε']; split_ifs with hjk
                · rw [hjk]
                · have hnot : j ∉ S' := fun him ↦ hS' ⟨j, him⟩
                  rw [Finset.mem_filter, Finset.mem_range] at hnot
                  have hle := hε j (by omega)
                  rw [show ε j = b (2 * j + 1) - 1 by omega]
              rw [hx'_eq_y] at hstep1
              exact hstep1
        · have hx_eq_y : x = seqY b k := by
            dsimp only [x]; rw [Finset.sum_range_succ, hk1, one_mul, seqY_def]
            congr 1
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hnot : j ∉ S := fun him ↦ hS ⟨j, him⟩
            rw [Finset.mem_filter, Finset.mem_range] at hnot
            have hle := hε j (by omega)
            rw [show ε j = b (2 * j + 1) - 1 by omega]
          rw [hx_eq_y]

end Papers.arxiv_2205_04128
