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
# Odd Extremal Bounds, Counterexample, and Repair (Lemma 3.5 of `arxiv-2205.04128`)

This module disproves the unguarded literal statement of Lemma 3.5 (`main.tex:382-387`) when
`ε_{2k+1} = 0` is permitted, and proves the sharp repaired Lemma 3.5 under the intended positive
leading-digit hypothesis `1 ≤ ε k` (`1 ≤ ε_{2k+1}` in `main.tex`).

## Main declarations

- `Papers.arxiv_2205_04128.lemma_3_5_counterexample`: disproof of the literal Lemma 3.5
  statement when `ε_{2k+1} = 0` is allowed.
- `Papers.arxiv_2205_04128.IsAdmissibleRadix.ratioAB_le_seqZ`: sharp repair of Lemma 3.5 under
  `1 ≤ ε k`.

## Source correspondence

Corresponds to Lemma 3.5 in `main.tex` (`arXiv:2205.04128`).

## Formalization Notes

Lemma 3.5 (`main.tex:382-387`) omits `1 ≤ ε_{2k+1}` (`1 ≤ ε k` in our `k`-indexed notation):
taking `b 0 = 1`, `b (j + 1) = 2`, `k = 1`, `ε 1 = 1`, and `ε 3 = 0` gives `x = 2 ∈ B` with
`A(2) B(2) / 2 = 2 > 8 / 5 = A(z_1) B(z_1) / z_1`.
-/

public section

namespace Papers.arxiv_2205_04128

/-- Counterexample showing the literal unguarded odd mixed-radix extremal bound fails when
`ε_{2k+1} = 0` is permitted: with `b 0 = 1`, `b (j + 1) = 2`, `k = 1`, `ε 1 = 1`, and `ε 3 = 0`,
we have `x = 2 ∈ B` (`x > 0`), `A(2) B(2) / 2 = 2 > 8 / 5 = A(z_1) B(z_1) / z_1`. -/
theorem lemma_3_5_counterexample :
    ¬ ∀ {b : ℕ → ℕ}, IsAdmissibleRadix b → ∀ {k : ℕ} {ε : ℕ → ℕ},
      (∀ j ≤ 2 * k + 1, ε j ≤ b (j + 1) - 1) →
      let x := ∑ j ∈ Finset.range (k + 1), ε (2 * j + 1) * seqA b (2 * j + 1)
      0 < x → x ∈ compB b →
      ratioAB (compA b) (compB b) (x : ℝ) ≤ ratioAB (compA b) (compB b) (seqZ b k : ℝ) := by
  intro h
  let b : ℕ → ℕ := fun j ↦ if j = 0 then 1 else 2
  have hb : IsAdmissibleRadix b := isAdmissibleRadix_iff.mpr
    ⟨rfl, fun j hj ↦ by dsimp only [b]; split_ifs <;> omega⟩
  let ε : ℕ → ℕ := fun j ↦ if j = 1 then 1 else 0
  have hε : ∀ j ≤ 2 * 1 + 1, ε j ≤ b (j + 1) - 1 := fun j _ ↦ by
    simp only [ε, b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs <;> omega
  have hA0 : seqA b 0 = 1 := by simp [seqA_zero, b]
  have hA1_eq : seqA b 1 = 2 := by rw [seqA_succ, hA0]; simp [b]
  have hA2_eq : seqA b 2 = 4 := by rw [seqA_succ, hA1_eq]; simp [b]
  have hx_eq : ∑ j ∈ Finset.range (1 + 1), ε (2 * j + 1) * seqA b (2 * j + 1) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [ε, hA1_eq]
  have hx_mem : (2 : ℕ) ∈ compB b := by
    rw [hb.mem_compB_iff]
    refine ⟨0, fun _ ↦ 1, fun j _ ↦ ?_, ?_⟩
    · dsimp only [b]; simp
    · simp [hA1_eq]
  have hx_mem' :
      (∑ j ∈ Finset.range (1 + 1), ε (2 * j + 1) * seqA b (2 * j + 1)) ∈ compB b := by
    rw [hx_eq]; exact hx_mem
  have hle := h hb hε (by omega) hx_mem'
  rw [hx_eq] at hle
  have hA2 : (compA b).natCount 2 = 2 := by
    have hlo : seqA b (2 * 0 + 1) ≤ 2 := by rw [Nat.mul_zero, zero_add, hA1_eq]
    have hhi : 2 < seqA b (2 * 0 + 2) := by rw [Nat.mul_zero, zero_add, hA2_eq]; omega
    simpa [b] using hb.compA_natCount_of_between hlo hhi
  have hB2 : (compB b).natCount 2 = 2 := by
    have h2 : (2 : ℕ) = ∑ j ∈ Finset.range (0 + 1), (fun _ ↦ 1) j * seqA b (2 * j + 1) := by
      rw [Finset.sum_range_one, one_mul, Nat.mul_zero, zero_add, hA1_eq]
    nth_rw 1 [h2]
    rw [hb.compB_natCount_eq (fun j _ ↦ by dsimp only [b]; simp)]
    simp
  have hD3 : termDStar b (2 * 1 + 1) = 1 / 4 := by
    rw [termDStar_odd_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp only [zero_add, pow_zero, pow_one, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul]
    norm_num [b]
  have hratio2 : ratioAB (compA b) (compB b) (2 : ℝ) = 2 := by
    have hr := ratioAB_natCast (compA b) (compB b) 2
    rw [hA2, hB2] at hr
    norm_num at hr ⊢
    exact hr
  have hratioZ : ratioAB (compA b) (compB b) (seqZ b 1 : ℝ) = 8 / 5 := by
    rw [hb.ratioAB_seqZ 1, hD3]
    norm_num
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) from Nat.cast_ofNat, hratio2, hratioZ] at hle
  norm_num at hle

private lemma ratioAB_le_seqZ_case_r_lt_pred {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k r : ℕ}
    (hr : r + 1 < k) {ε : ℕ → ℕ} (hε : ∀ j ≤ k, ε j ≤ b (2 * j + 2) - 1)
    (hk1 : ε k = 1) (hr_lt : ε r ≤ b (2 * r + 2) - 2)
    (hr_tail : ∀ i, r < i → i < k → ε i = b (2 * i + 2) - 1) :
    ratioAB (compA b) (compB b)
        ((∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + 1) : ℕ) : ℝ) ≤
      ratioAB (compA b) (compB b) (seqZ b k : ℝ) := by
  let x := ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + 1)
  let P := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 1)
  let Q := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 2)
  have hx_lo : seqA b (2 * k + 1) ≤ x := by
    dsimp only [x]; rw [Finset.sum_range_succ, hk1, one_mul]; exact Nat.le_add_left _ _
  have hx_hi : x < seqA b (2 * k + 2) := by
    have hε' : ∀ j ≤ k, ε j ≤ b (2 * j + 1 + 1) - 1 := fun j hj ↦ by
      simpa [show 2 * j + 1 + 1 = 2 * j + 2 by omega] using hε j hj
    simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using parity_sum_lt_seqA hb 1 (by decide) k hε'
  have hAx : (compA b).natCount x = P (k + 1) := hb.compA_natCount_of_between hx_lo hx_hi
  have hBx : (compB b).natCount x = 1 + ∑ j ∈ Finset.range (k + 1), ε j * Q j :=
    hb.compB_natCount_eq hε
  have hsplitB : (compB b).natCount x ≤ 2 * Q k - Q (r + 1) + (ε r + 1) * Q r := by
    rw [hBx, Finset.sum_range_succ, hk1, one_mul]
    have hrk : r + 1 ≤ k := hr.le
    rw [← Finset.sum_range_add_sum_Ico _ hrk, Finset.sum_range_succ]
    have hlow : 1 + ∑ j ∈ Finset.range r, ε j * Q j ≤ Q r := by
      calc 1 + ∑ j ∈ Finset.range r, ε j * Q j
          ≤ 1 + ∑ j ∈ Finset.range r, (b (2 * j + 2) - 1) * Q j :=
            Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _
              (hε j (by rw [Finset.mem_range] at hj; omega))) 1
        _ = Q r := one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 2)) (fun i ↦ hb.pos _) r
    have hmid : ∑ j ∈ Finset.Ico (r + 1) k, ε j * Q j = Q k - Q (r + 1) := by
      have hsub : ∑ j ∈ Finset.Ico (r + 1) k, ε j * Q j =
          ∑ j ∈ Finset.Ico (r + 1) k, (b (2 * j + 2) - 1) * Q j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_Ico] at hj; rw [hr_tail j (by omega) hj.2]
      have htel_k : 1 + ∑ j ∈ Finset.range k, (b (2 * j + 2) - 1) * Q j = Q k :=
        one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 2)) (fun i ↦ hb.pos _) k
      have htel_r : 1 + ∑ j ∈ Finset.range (r + 1), (b (2 * j + 2) - 1) * Q j = Q (r + 1) :=
        one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 2)) (fun i ↦ hb.pos _) (r + 1)
      rw [← Finset.sum_range_add_sum_Ico _ hrk] at htel_k
      dsimp only [Q] at hsub htel_k htel_r ⊢
      omega
    have hQr1_le : Q (r + 1) ≤ Q k := by
      dsimp only [Q]
      rw [← Finset.prod_range_mul_prod_Ico _ hrk]
      exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ ↦ hb.pos _)
    rw [hmid, add_mul, one_mul]
    omega
  have hx_split : x ≥ (∑ j ∈ Finset.Ico (r + 1) k, (b (2 * j + 2) - 1) * seqA b (2 * j + 1)) +
      seqA b (2 * k + 1) + ε r * seqA b (2 * r + 1) := by
    dsimp only [x]
    rw [Finset.sum_range_succ, hk1, one_mul, ← Finset.sum_range_add_sum_Ico _ hr.le,
      Finset.sum_range_succ]
    have hmid : ∑ j ∈ Finset.Ico (r + 1) k, ε j * seqA b (2 * j + 1) =
        ∑ j ∈ Finset.Ico (r + 1) k, (b (2 * j + 2) - 1) * seqA b (2 * j + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; rw [hr_tail j (by omega) hj.2]
    omega
  let C : ℕ := ∏ i ∈ Finset.Ico (r + 1) (k + 1), b (2 * i + 1)
  let Rprod : ℕ := ∏ i ∈ Finset.Ico r k, b (2 * i + 2)
  have hQ_split : Q k = Q r * Rprod := by
    dsimp only [Q, Rprod]; exact (Finset.prod_range_mul_prod_Ico _ (by omega : r ≤ k)).symm
  have hP_split : P (k + 1) = P (r + 1) * C := by
    dsimp only [P, C]; exact (Finset.prod_range_mul_prod_Ico _ (by omega : r + 1 ≤ k + 1)).symm
  have hPk1_Qr : P (k + 1) * Q r = seqA b (2 * r + 1) * C := by
    rw [hP_split, mul_right_comm, prod_even_succ_odd_shift hb.zero_eq r]
  have hPk1_Qk : P (k + 1) * Q k = seqA b (2 * k + 1) := prod_even_succ_odd_shift hb.zero_eq k
  have hPk1_Qr1 : P (k + 1) * Q (r + 1) = b (2 * r + 2) * (seqA b (2 * r + 1) * C) := by
    have hQr1 : Q (r + 1) = Q r * b (2 * r + 2) := Finset.prod_range_succ _ r
    calc P (k + 1) * Q (r + 1) = b (2 * r + 2) * (P (k + 1) * Q r) := by rw [hQr1]; ring
      _ = b (2 * r + 2) * (seqA b (2 * r + 1) * C) := by rw [hPk1_Qr]
  have hC_ge4 : 4 ≤ C :=
    four_le_prod_two_le (by rw [Nat.card_Ico]; omega) _ fun i _ ↦ hb.two_le (by omega)
  have hQk_ge_Qr1 : Q (r + 1) ≤ Q k := by
    dsimp only [Q]; rw [← Finset.prod_range_mul_prod_Ico _ hr.le]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ ↦ hb.pos _)
  have hnum_le : (compA b).natCount x * (compB b).natCount x ≤
      (2 * seqA b (2 * k + 1) - (b (2 * r + 2) - 1) * (seqA b (2 * r + 1) * C)) +
        ε r * (seqA b (2 * r + 1) * C) := by
    rw [hAx, mul_comm (P (k + 1))]
    have h1 := Nat.mul_le_mul_right (P (k + 1)) hsplitB
    have hb1 : 1 ≤ b (2 * r + 2) := Nat.one_le_of_lt (hb.two_le (by omega))
    have hQr1_le_2Qk : Q (r + 1) ≤ 2 * Q k := hQk_ge_Qr1.trans (by omega)
    rw [Nat.add_mul, Nat.sub_mul, mul_assoc 2 (Q k), mul_comm (Q k) (P (k + 1)),
      mul_comm (Q (r + 1)) (P (k + 1)), mul_assoc (ε r + 1) (Q r), mul_comm (Q r) (P (k + 1)),
      add_mul (ε r) 1, one_mul, hPk1_Qk, hPk1_Qr1, hPk1_Qr] at h1
    have hsub0 : b (2 * r + 2) * (seqA b (2 * r + 1) * C) ≤ 2 * seqA b (2 * k + 1) := by
      have h1' : P (k + 1) * Q (r + 1) ≤ P (k + 1) * Q k := Nat.mul_le_mul_left _ hQk_ge_Qr1
      rw [hPk1_Qr1, hPk1_Qk] at h1'
      omega
    have hsub_le : (b (2 * r + 2) - 1) * (seqA b (2 * r + 1) * C) ≤ 2 * seqA b (2 * k + 1) := by
      rw [Nat.sub_mul, one_mul]; omega
    zify [hQr1_le_2Qk, hsub0, hsub_le, hb1] at h1 ⊢
    linarith only [h1]
  let tailSum : ℕ := ∑ j ∈ Finset.Ico (r + 1) k, (b (2 * j + 2) - 1) * seqA b (2 * j + 1)
  let a₁ : ℤ := (seqA b (2 * r + 1) * C : ℕ)
  let b₁ : ℤ := 2 * (seqA b (2 * k + 1) : ℤ) -
    ((b (2 * r + 2) - 1 : ℕ) : ℤ) * (seqA b (2 * r + 1) * C : ℕ)
  let a₂ : ℤ := (seqA b (2 * r + 1) : ℕ)
  let b₂ : ℤ := (seqA b (2 * k + 1) + tailSum : ℕ)
  let u : ℤ := ((b (2 * r + 2) - 2 : ℕ) : ℤ)
  have hb_ge2 : 2 ≤ b (2 * r + 2) := hb.two_le (by omega)
  have hu_ge0 : (0 : ℤ) ≤ ((ε r : ℕ) : ℤ) := Int.natCast_nonneg _
  have hx_le_u : ((ε r : ℕ) : ℤ) ≤ u := by dsimp only [u]; exact_mod_cast hr_lt
  have hratio_le1 : ratioAB (compA b) (compB b) (x : ℝ) ≤
      ((a₁ * (ε r : ℤ) + b₁ : ℤ) : ℝ) / ((a₂ * (ε r : ℤ) + b₂ : ℤ) : ℝ) := by
    rw [ratioAB_natCast]
    have hden_pos : (0 : ℝ) < ((a₂ * (ε r : ℤ) + b₂ : ℤ) : ℝ) := by
      have hpos : (0 : ℝ) < (seqA b (2 * k + 1) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos _)
      dsimp only [a₂, b₂]; push_cast; positivity
    have hsub_le : (b (2 * r + 2) - 1) * (seqA b (2 * r + 1) * C) ≤ 2 * seqA b (2 * k + 1) := by
      have h1' : b (2 * r + 2) * (seqA b (2 * r + 1) * C) ≤ seqA b (2 * k + 1) := by
        rw [← hPk1_Qr1, ← hPk1_Qk]; exact Nat.mul_le_mul_left _ hQk_ge_Qr1
      have h2' : (b (2 * r + 2) - 1) * (seqA b (2 * r + 1) * C) ≤
          b (2 * r + 2) * (seqA b (2 * r + 1) * C) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    have hnum_r : ((compA b).natCount x * (compB b).natCount x : ℝ) ≤
        ((a₁ * (ε r : ℤ) + b₁ : ℤ) : ℝ) := by
      have hz : ((compA b).natCount x * (compB b).natCount x : ℝ) ≤
          ((2 * seqA b (2 * k + 1) - (b (2 * r + 2) - 1) * (seqA b (2 * r + 1) * C)) : ℕ) +
            (ε r : ℝ) * (seqA b (2 * r + 1) * C : ℕ) := by
        exact_mod_cast hnum_le
      rw [Nat.cast_sub hsub_le] at hz
      dsimp only [a₁, b₁]
      push_cast at hz ⊢
      linarith only [hz]
    have hden_r : ((a₂ * (ε r : ℤ) + b₂ : ℤ) : ℝ) ≤ (x : ℝ) := by
      have hx' : seqA b (2 * r + 1) * ε r + (seqA b (2 * k + 1) + tailSum) ≤ x := by
        dsimp only [tailSum]; rw [mul_comm (seqA b (2 * r + 1))]; omega
      dsimp only [a₂, b₂]; exact_mod_cast hx'
    have hnum_rhs_nn : 0 ≤ ((a₁ * (ε r : ℤ) + b₁ : ℤ) : ℝ) := le_trans (by positivity) hnum_r
    exact div_le_div₀ hnum_rhs_nn hnum_r hden_pos hden_r
  have hdet : 0 ≤ a₁ * b₂ - a₂ * b₁ := by
    dsimp only [a₁, b₁, a₂, b₂]
    have h1 : 2 * (seqA b (2 * k + 1) : ℤ) ≤
        (C : ℤ) * ((seqA b (2 * k + 1) + tailSum : ℕ) : ℤ) := by
      have hC2 : (2 : ℤ) ≤ (C : ℤ) := by exact_mod_cast (by omega : 2 ≤ C)
      have hA0 : (0 : ℤ) ≤ (seqA b (2 * k + 1) : ℤ) := Int.natCast_nonneg _
      have ht0 : (0 : ℤ) ≤ (tailSum : ℤ) := Int.natCast_nonneg _
      push_cast
      calc (2 : ℤ) * (seqA b (2 * k + 1) : ℤ)
          ≤ (C : ℤ) * (seqA b (2 * k + 1) : ℤ) := mul_le_mul_of_nonneg_right hC2 hA0
        _ ≤ (C : ℤ) * ((seqA b (2 * k + 1) : ℤ) + (tailSum : ℤ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht0]) (by linarith only [hC2])
    have hAr : (0 : ℤ) ≤ (seqA b (2 * r + 1) : ℤ) := Int.natCast_nonneg _
    have hprod_nn : (0 : ℤ) ≤ ((b (2 * r + 2) - 1 : ℕ) : ℤ) *
        ((seqA b (2 * r + 1) : ℤ) * (C : ℤ)) := by positivity
    push_cast at h1 ⊢
    calc (0 : ℤ) ≤ (seqA b (2 * r + 1) : ℤ) *
          ((C : ℤ) * ((seqA b (2 * k + 1) : ℤ) + (tailSum : ℤ)) -
            (2 * (seqA b (2 * k + 1) : ℤ) - ((b (2 * r + 2) - 1 : ℕ) : ℤ) *
              ((seqA b (2 * r + 1) : ℤ) * (C : ℤ)))) := mul_nonneg hAr (by linarith)
      _ = _ := by ring
  have hden : ∀ t : ℤ, 0 ≤ t → t ≤ u → 0 < a₂ * t + b₂ := fun t ht _ ↦ by
    dsimp only [a₂, b₂]
    have hAr_nn : (0 : ℤ) ≤ (seqA b (2 * r + 1) : ℤ) := Int.natCast_nonneg _
    have hAk_pos : (0 : ℤ) < (seqA b (2 * k + 1) : ℤ) := Int.natCast_pos.mpr (hb.seqA_pos _)
    have htail_nn : (0 : ℤ) ≤ (tailSum : ℤ) := Int.natCast_nonneg _
    push_cast
    linarith [mul_nonneg hAr_nn ht]
  have hfrac := linear_frac_int_le hdet hden hu_ge0 hx_le_u
  have hAk_pos : (0 : ℝ) < (seqA b (2 * k + 1) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos _)
  have hseqA_rel : (seqA b (2 * k + 1) : ℝ) = (seqA b (2 * r + 1) : ℝ) * (Rprod : ℝ) * (C : ℝ) := by
    have hnat : seqA b (2 * k + 1) = seqA b (2 * r + 1) * Rprod * C := by
      rw [← hPk1_Qk, hP_split, hQ_split]
      calc (P (r + 1) * C) * (Q r * Rprod) = (P (r + 1) * Q r) * Rprod * C := by ring
        _ = seqA b (2 * r + 1) * Rprod * C := by rw [prod_even_succ_odd_shift hb.zero_eq r]
    exact_mod_cast hnat
  let Qv : ℝ := 1 / (Rprod : ℝ)
  let Rv : ℝ :=
    ((tailSum : ℝ) + ((b (2 * r + 2) - 2 : ℕ) : ℝ) * (seqA b (2 * r + 1) : ℝ)) /
      (seqA b (2 * k + 1) : ℝ)
  have hu_eval : ((a₁ * u + b₁ : ℤ) : ℝ) / ((a₂ * u + b₂ : ℤ) : ℝ) = (2 - Qv) / (1 + Rv) := by
    dsimp only [a₁, b₁, a₂, b₂, u, Qv, Rv]
    push_cast
    have hsub1 : ((b (2 * r + 2) - 1 : ℕ) : ℝ) = (b (2 * r + 2) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub2 : ((b (2 * r + 2) - 2 : ℕ) : ℝ) = (b (2 * r + 2) : ℝ) - 2 := by
      rw [Nat.cast_sub hb_ge2]; norm_num
    have hRprod_pos : (0 : ℝ) < (Rprod : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ hb.pos _)
    have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
    have hAr_pos : (0 : ℝ) < (seqA b (2 * r + 1) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos _)
    rw [hsub1, hsub2, hseqA_rel]
    have hRv_nn : 0 ≤ (tailSum : ℝ) + ((b (2 * r + 2) : ℝ) - 2) * (seqA b (2 * r + 1) : ℝ) := by
      have : (2 : ℝ) ≤ (b (2 * r + 2) : ℝ) := by exact_mod_cast hb_ge2
      positivity
    have hden_pos : (0 : ℝ) < 1 + ((tailSum : ℝ) + ((b (2 * r + 2) : ℝ) - 2) *
        (seqA b (2 * r + 1) : ℝ)) / ((seqA b (2 * r + 1) : ℝ) * (Rprod : ℝ) * (C : ℝ)) := by
      positivity
    field_simp [hRprod_pos.ne', hC_pos.ne', hAr_pos.ne']
    ring
  have hD_sub_R : termDStar b (2 * k + 1) - Rv = (seqZ b r : ℝ) / (seqA b (2 * k + 1) : ℝ) := by
    have hD : termDStar b (2 * k + 1) = (seqZ b k : ℝ) / (seqA b (2 * k + 1) : ℝ) - 1 := by
      linarith [hb.seqZ_div_seqA k]
    rw [hD]
    dsimp only [Rv]
    have hsub2 : ((b (2 * r + 2) - 2 : ℕ) : ℝ) = (b (2 * r + 2) : ℝ) - 2 := by
      rw [Nat.cast_sub hb_ge2]; norm_num
    have hnat_z : seqZ b k = seqZ b r + ((b (2 * r + 2) - 2) * seqA b (2 * r + 1) + tailSum) +
        seqA b (2 * k + 1) := by
      rw [seqZ_def, seqZ_def]; dsimp only [tailSum]
      have hsub_r : ∑ i ∈ Finset.range k, (b (2 * i + 2) - 1) * seqA b (2 * i + 1) =
          (∑ i ∈ Finset.range r, (b (2 * i + 2) - 1) * seqA b (2 * i + 1)) +
            ((b (2 * r + 2) - 1) * seqA b (2 * r + 1) +
              ∑ i ∈ Finset.Ico (r + 1) k, (b (2 * i + 2) - 1) * seqA b (2 * i + 1)) := by
        rw [← Finset.sum_range_add_sum_Ico _ (show r ≤ k by omega),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : r < k)]
      rw [hsub_r]
      have hmul : (b (2 * r + 2) - 1) * seqA b (2 * r + 1) =
          seqA b (2 * r + 1) + (b (2 * r + 2) - 2) * seqA b (2 * r + 1) := by
        calc (b (2 * r + 2) - 1) * seqA b (2 * r + 1)
            = (1 + (b (2 * r + 2) - 2)) * seqA b (2 * r + 1) := by congr 1; omega
          _ = seqA b (2 * r + 1) + (b (2 * r + 2) - 2) * seqA b (2 * r + 1) := by
              rw [add_mul, one_mul]
      omega
    have hreal_z : (seqZ b k : ℝ) = (seqZ b r : ℝ) +
        (((b (2 * r + 2) : ℝ) - 2) * (seqA b (2 * r + 1) : ℝ) + (tailSum : ℝ)) +
        (seqA b (2 * k + 1) : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hnat_z
      push_cast at this
      rwa [hsub2] at this
    rw [hreal_z, hsub2]
    field_simp [hAk_pos.ne']
    ring
  have hfinal : (2 - Qv) / (1 + Rv) ≤ 2 / (1 + termDStar b (2 * k + 1)) := by
    have hD_nn : 0 ≤ termDStar b (2 * k + 1) := (hb.termDStar_bounds (by omega)).1
    have hRv_nn : 0 ≤ Rv := by
      dsimp only [Rv]
      have : (0 : ℝ) ≤ ((b (2 * r + 2) - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      positivity
    rw [div_le_div_iff₀ (by linarith only [hRv_nn]) (by linarith only [hD_nn])]
    have hzr_lt : (seqZ b r : ℝ) < 2 * (seqA b (2 * r + 1) : ℝ) := by
      exact_mod_cast (hb.seqZ_lt r).1
    have hRprod_pos : (0 : ℝ) < (Rprod : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun _ _ ↦ hb.pos _)
    have hC_ge4_r : (4 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_ge4
    have hAr_pos : (0 : ℝ) < (seqA b (2 * r + 1) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos _)
    have hbound1 : 2 * (termDStar b (2 * k + 1) - Rv) ≤ Qv := by
      rw [hD_sub_R, hseqA_rel]
      dsimp only [Qv]
      have h1 : 2 * ((seqZ b r : ℝ) / ((seqA b (2 * r + 1) : ℝ) * (Rprod : ℝ) * (C : ℝ))) ≤
          (4 * (seqA b (2 * r + 1) : ℝ)) / ((seqA b (2 * r + 1) : ℝ) * (Rprod : ℝ) * (C : ℝ)) := by
        have : 2 * (seqZ b r : ℝ) ≤ 4 * (seqA b (2 * r + 1) : ℝ) := by linarith only [hzr_lt]
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right this (by positivity)
      have h2 : (4 * (seqA b (2 * r + 1) : ℝ)) /
            ((seqA b (2 * r + 1) : ℝ) * (Rprod : ℝ) * (C : ℝ)) =
          4 / ((Rprod : ℝ) * (C : ℝ)) := by
        field_simp [hAr_pos.ne']
      have h3 : 4 / ((Rprod : ℝ) * (C : ℝ)) ≤ 1 / (Rprod : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hRprod_pos]
        calc 4 * (Rprod : ℝ) = (Rprod : ℝ) * 4 := mul_comm _ _
          _ ≤ (Rprod : ℝ) * (C : ℝ) := mul_le_mul_of_nonneg_left hC_ge4_r hRprod_pos.le
          _ = 1 * ((Rprod : ℝ) * (C : ℝ)) := (one_mul _).symm
      exact h1.trans (h2.trans_le h3)
    have hbound2 : Qv ≤ Qv * (1 + termDStar b (2 * k + 1)) := by
      have hQv_nn : 0 ≤ Qv := by dsimp only [Qv]; positivity
      exact le_mul_of_one_le_right hQv_nn (by linarith only [hD_nn])
    have hle : 2 * (termDStar b (2 * k + 1) - Rv) ≤ Qv * (1 + termDStar b (2 * k + 1)) :=
      hbound1.trans hbound2
    linarith only [hle]
  rw [hb.ratioAB_seqZ k]
  exact hratio_le1.trans (hfrac.trans (hu_eval.le.trans hfinal))

private lemma ratioAB_le_seqZ_case_eps1_pred {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) (k0 : ℕ)
    {ε : ℕ → ℕ} (hε : ∀ j ≤ k0 + 1, ε j ≤ b (2 * j + 2) - 1) (hk1 : ε (k0 + 1) = 1) :
    ratioAB (compA b) (compB b)
        ((∑ j ∈ Finset.range (k0 + 2), ε j * seqA b (2 * j + 1) : ℕ) : ℝ) ≤
      ratioAB (compA b) (compB b)
        ((∑ j ∈ Finset.range (k0 + 2),
          (if j = k0 then b (2 * k0 + 2) - 1 else ε j) * seqA b (2 * j + 1) : ℕ) : ℝ) := by
  let ε' : ℕ → ℕ := fun j ↦ if j = k0 then b (2 * k0 + 2) - 1 else ε j
  let x := ∑ j ∈ Finset.range (k0 + 2), ε j * seqA b (2 * j + 1)
  let x' := ∑ j ∈ Finset.range (k0 + 2), ε' j * seqA b (2 * j + 1)
  let P := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 1)
  let Q := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 2)
  have hε'k : ε' (k0 + 1) = 1 := by dsimp only [ε']; rw [ite_eq_right (by omega), hk1]
  have hε'k0 : ε' k0 = b (2 * k0 + 2) - 1 := by dsimp only [ε']; simp
  have hε' : ∀ j ≤ k0 + 1, ε' j ≤ b (2 * j + 2) - 1 := fun j hj ↦ by
    dsimp only [ε']; split_ifs with hjk
    · subst hjk; exact le_rfl
    · exact hε j hj
  have hε_sh : ∀ j ≤ k0 + 1, ε j ≤ b (2 * j + 1 + 1) - 1 := fun j hj ↦ by
    simpa [show 2 * j + 1 + 1 = 2 * j + 2 by omega] using hε j hj
  have hε'_sh : ∀ j ≤ k0 + 1, ε' j ≤ b (2 * j + 1 + 1) - 1 := fun j hj ↦ by
    simpa [show 2 * j + 1 + 1 = 2 * j + 2 by omega] using hε' j hj
  have hx_lo : seqA b (2 * (k0 + 1) + 1) ≤ x := by
    dsimp only [x]; rw [Finset.sum_range_succ, hk1, one_mul]; exact Nat.le_add_left _ _
  have hx_hi : x < seqA b (2 * (k0 + 1) + 2) := by
    simpa [show 2 * (k0 + 1) + 1 + 1 = 2 * (k0 + 1) + 2 by omega] using
      parity_sum_lt_seqA hb 1 (by decide) (k0 + 1) hε_sh
  have hx'_lo : seqA b (2 * (k0 + 1) + 1) ≤ x' := by
    dsimp only [x']; rw [Finset.sum_range_succ, hε'k, one_mul]; exact Nat.le_add_left _ _
  have hx'_hi : x' < seqA b (2 * (k0 + 1) + 2) := by
    simpa [show 2 * (k0 + 1) + 1 + 1 = 2 * (k0 + 1) + 2 by omega] using
      parity_sum_lt_seqA hb 1 (by decide) (k0 + 1) hε'_sh
  have hAx : (compA b).natCount x = P (k0 + 2) := hb.compA_natCount_of_between hx_lo hx_hi
  have hAx' : (compA b).natCount x' = P (k0 + 2) := hb.compA_natCount_of_between hx'_lo hx'_hi
  let c0 : ℕ := 1 + ∑ j ∈ Finset.range k0, ε j * Q j
  have hc0_le : c0 ≤ Q k0 := by
    calc c0 ≤ 1 + ∑ j ∈ Finset.range k0, (b (2 * j + 2) - 1) * Q j :=
          Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _
            (hε j (by rw [Finset.mem_range] at hj; omega))) 1
      _ = Q k0 := one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 2)) (fun i ↦ hb.pos _) k0
  have hBx : (compB b).natCount x = c0 + ε k0 * Q k0 + Q (k0 + 1) := by
    rw [hb.compB_natCount_eq hε, Finset.sum_range_succ, hk1, one_mul, Finset.sum_range_succ]
    dsimp only [c0, Q]; omega
  have hBx' : (compB b).natCount x' = c0 + (b (2 * k0 + 2) - 1) * Q k0 + Q (k0 + 1) := by
    rw [hb.compB_natCount_eq hε']
    have heq0 : ∑ j ∈ Finset.range k0, ε' j * Q j = ∑ j ∈ Finset.range k0, ε j * Q j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; dsimp only [ε']; rw [ite_eq_right (by omega)]
    rw [Finset.sum_range_succ, hε'k, one_mul, Finset.sum_range_succ]
    dsimp only [c0, Q] at heq0 ⊢
    rw [heq0, hε'k0]; omega
  let d0 : ℕ := ∑ j ∈ Finset.range k0, ε j * seqA b (2 * j + 1)
  have hx_eq : x = d0 + ε k0 * seqA b (2 * k0 + 1) + seqA b (2 * (k0 + 1) + 1) := by
    dsimp only [x, d0]; rw [Finset.sum_range_succ, hk1, one_mul, Finset.sum_range_succ]
  have hx'_eq :
      x' = d0 + (b (2 * k0 + 2) - 1) * seqA b (2 * k0 + 1) + seqA b (2 * (k0 + 1) + 1) := by
    dsimp only [x', d0]
    have heq0 : ∑ j ∈ Finset.range k0, ε' j * seqA b (2 * j + 1) =
        ∑ j ∈ Finset.range k0, ε j * seqA b (2 * j + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; dsimp only [ε']; rw [ite_eq_right (by omega)]
    rw [Finset.sum_range_succ, hε'k, one_mul, Finset.sum_range_succ, heq0, hε'k0]
  have hPk_Qk0 : P (k0 + 2) * Q k0 = b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) := by
    have hPk : P (k0 + 2) = P (k0 + 1) * b (2 * (k0 + 1) + 1) := Finset.prod_range_succ _ (k0 + 1)
    rw [hPk, mul_right_comm, prod_even_succ_odd_shift hb.zero_eq k0, mul_comm]
  have hPk_Qk : P (k0 + 2) * Q (k0 + 1) = seqA b (2 * (k0 + 1) + 1) :=
    prod_even_succ_odd_shift hb.zero_eq (k0 + 1)
  let a₁ : ℤ := (b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) : ℕ)
  let b₁ : ℤ := (P (k0 + 2) * (c0 + Q (k0 + 1)) : ℕ)
  let a₂ : ℤ := (seqA b (2 * k0 + 1) : ℕ)
  let b₂ : ℤ := (d0 + seqA b (2 * (k0 + 1) + 1) : ℕ)
  have hdet : 0 ≤ a₁ * b₂ - a₂ * b₁ := by
    dsimp only [a₁, b₁, a₂, b₂]
    have hc0_Pk : P (k0 + 2) * (c0 + Q (k0 + 1)) ≤
        b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) + seqA b (2 * (k0 + 1) + 1) := by
      rw [mul_add, hPk_Qk, ← hPk_Qk0]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hc0_le) _
    have hAk_eq : seqA b (2 * (k0 + 1) + 1) =
        seqA b (2 * k0 + 1) * b (2 * k0 + 2) * b (2 * (k0 + 1) + 1) := by
      rw [show 2 * (k0 + 1) + 1 = (2 * k0 + 1) + 2 by omega, seqA_succ, seqA_succ]
    have h1 : (P (k0 + 2) * (c0 + Q (k0 + 1)) : ℤ) ≤
        (b (2 * (k0 + 1) + 1) : ℤ) * (seqA b (2 * k0 + 1) : ℤ) +
          (seqA b (2 * (k0 + 1) + 1) : ℤ) := by
      exact_mod_cast hc0_Pk
    have h2 : (b (2 * (k0 + 1) + 1) : ℤ) * (seqA b (2 * k0 + 1) : ℤ) ≤
        (seqA b (2 * (k0 + 1) + 1) : ℤ) := by
      exact_mod_cast (by
        rw [hAk_eq]
        calc b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1)
            = seqA b (2 * k0 + 1) * 1 * b (2 * (k0 + 1) + 1) := by ring
          _ ≤ seqA b (2 * k0 + 1) * b (2 * k0 + 2) * b (2 * (k0 + 1) + 1) := by
              gcongr; have := hb.two_le (show 1 ≤ 2 * k0 + 2 by omega); omega)
    have h3 : (2 : ℤ) ≤ (b (2 * (k0 + 1) + 1) : ℤ) := by exact_mod_cast hb.two_le (by omega)
    have hAk0_ge0 : (0 : ℤ) ≤ (seqA b (2 * k0 + 1) : ℤ) := Int.natCast_nonneg _
    have hd0_ge0 : (0 : ℤ) ≤ (d0 : ℤ) := Int.natCast_nonneg _
    have hCb : (b (2 * (k0 + 1) + 1) : ℤ) * ((d0 : ℤ) + (seqA b (2 * (k0 + 1) + 1) : ℤ)) ≥
        (P (k0 + 2) * (c0 + Q (k0 + 1)) : ℤ) := by nlinarith
    push_cast at hCb ⊢
    calc (0 : ℤ) ≤ (seqA b (2 * k0 + 1) : ℤ) *
          ((b (2 * (k0 + 1) + 1) : ℤ) * ((d0 : ℤ) + (seqA b (2 * (k0 + 1) + 1) : ℤ)) -
            ((P (k0 + 2) : ℤ) * ((c0 : ℤ) + (Q (k0 + 1) : ℤ)))) := mul_nonneg hAk0_ge0 (by linarith)
      _ = _ := by ring
  have hden : ∀ t : ℤ, 0 ≤ t → t ≤ ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) → 0 < a₂ * t + b₂ :=
    fun t ht _ ↦ by
      dsimp only [a₂, b₂]
      have hAr_nn : (0 : ℤ) ≤ (seqA b (2 * k0 + 1) : ℤ) := Int.natCast_nonneg _
      have hAk_pos : (0 : ℤ) < (seqA b (2 * (k0 + 1) + 1) : ℤ) :=
        Int.natCast_pos.mpr (hb.seqA_pos _)
      have hd0_nn : (0 : ℤ) ≤ (d0 : ℤ) := Int.natCast_nonneg _
      push_cast
      linarith [mul_nonneg hAr_nn ht]
  have hle_u : ((ε k0 : ℕ) : ℤ) ≤ ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) := by
    exact_mod_cast hε k0 (by omega)
  have hfrac := linear_frac_int_le hdet hden (Int.natCast_nonneg _) hle_u
  have hx_lhs : ratioAB (compA b) (compB b) (x : ℝ) =
      ((a₁ * (ε k0 : ℤ) + b₁ : ℤ) : ℝ) / ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) := by
    rw [ratioAB_natCast, hAx, hBx]
    have hnum : ((P (k0 + 2) * (c0 + ε k0 * Q k0 + Q (k0 + 1)) : ℕ) : ℝ) =
        ((a₁ * (ε k0 : ℤ) + b₁ : ℤ) : ℝ) := by
      have hnat : P (k0 + 2) * (c0 + ε k0 * Q k0 + Q (k0 + 1)) =
          b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) * ε k0 + P (k0 + 2) * (c0 + Q (k0 + 1)) := by
        calc P (k0 + 2) * (c0 + ε k0 * Q k0 + Q (k0 + 1))
            = ε k0 * (P (k0 + 2) * Q k0) + P (k0 + 2) * (c0 + Q (k0 + 1)) := by ring
          _ = b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) * ε k0 +
              P (k0 + 2) * (c0 + Q (k0 + 1)) := by rw [hPk_Qk0]; ring
      dsimp only [a₁, b₁]
      have hz := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hz ⊢; exact hz
    have hden' : (x : ℝ) = ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) := by
      have hnat : x = seqA b (2 * k0 + 1) * ε k0 + (d0 + seqA b (2 * (k0 + 1) + 1)) := by
        rw [hx_eq]; ring
      dsimp only [a₂, b₂]
      have hz := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hz ⊢; exact hz
    rw [← Nat.cast_mul, hnum, hden']
  have hx_rhs : ratioAB (compA b) (compB b) (x' : ℝ) =
      ((a₁ * ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) + b₁ : ℤ) : ℝ) /
        ((a₂ * ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) + b₂ : ℤ) : ℝ) := by
    rw [ratioAB_natCast, hAx', hBx']
    have hnum : ((P (k0 + 2) * (c0 + (b (2 * k0 + 2) - 1) * Q k0 + Q (k0 + 1)) : ℕ) : ℝ) =
        ((a₁ * ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) + b₁ : ℤ) : ℝ) := by
      have hnat : P (k0 + 2) * (c0 + (b (2 * k0 + 2) - 1) * Q k0 + Q (k0 + 1)) =
          b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) * (b (2 * k0 + 2) - 1) +
            P (k0 + 2) * (c0 + Q (k0 + 1)) := by
        calc P (k0 + 2) * (c0 + (b (2 * k0 + 2) - 1) * Q k0 + Q (k0 + 1))
            = (b (2 * k0 + 2) - 1) * (P (k0 + 2) * Q k0) +
              P (k0 + 2) * (c0 + Q (k0 + 1)) := by ring
          _ = b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) * (b (2 * k0 + 2) - 1) +
              P (k0 + 2) * (c0 + Q (k0 + 1)) := by rw [hPk_Qk0]; ring
      dsimp only [a₁, b₁]
      have hz := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hz ⊢; exact hz
    have hden' : (x' : ℝ) = ((a₂ * ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) + b₂ : ℤ) : ℝ) := by
      have hnat :
          x' = seqA b (2 * k0 + 1) * (b (2 * k0 + 2) - 1) + (d0 + seqA b (2 * (k0 + 1) + 1)) := by
        rw [hx'_eq]; ring
      dsimp only [a₂, b₂]
      have hz := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hz ⊢; exact hz
    rw [← Nat.cast_mul, hnum, hden']
  rw [hx_lhs, hx_rhs]
  exact hfrac

/-- Sharp odd mixed-radix extremal bound: for `x = ∑ j ≤ k, ε j * a_{2j+1} ∈ B` with
`0 ≤ ε j ≤ b_{2j+2} - 1` and positive leading digit `1 ≤ ε k`,
`A(x) B(x) / x ≤ A(z_k) B(z_k) / z_k`. -/
theorem IsAdmissibleRadix.ratioAB_le_seqZ {b : ℕ → ℕ} (hb : IsAdmissibleRadix b) {k : ℕ}
    {ε : ℕ → ℕ} (hε : ∀ j ≤ k, ε j ≤ b (2 * j + 2) - 1) (hk_pos : 1 ≤ ε k) :
    ratioAB (compA b) (compB b)
        ((∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + 1) : ℕ) : ℝ) ≤
      ratioAB (compA b) (compB b) (seqZ b k : ℝ) := by
  let x := ∑ j ∈ Finset.range (k + 1), ε j * seqA b (2 * j + 1)
  change ratioAB (compA b) (compB b) (x : ℝ) ≤ ratioAB (compA b) (compB b) (seqZ b k : ℝ)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hx_eq : x = ε 0 * b 1 := by simp [x, seqA_succ, seqA_zero, hb.zero_eq]
    have hAx : (compA b).natCount x = b 1 := by
      have hlo : seqA b (2 * 0 + 1) ≤ x := by
        rw [hx_eq, Nat.mul_zero, zero_add, seqA_succ, seqA_zero, hb.zero_eq, one_mul]
        exact Nat.le_mul_of_pos_left _ hk_pos
      have hhi : x < seqA b (2 * 0 + 2) := by
        have hε' : ∀ j ≤ 0, ε j ≤ b (2 * j + 1 + 1) - 1 := fun j hj ↦ by
          simpa [show 2 * j + 1 + 1 = 2 * j + 2 by omega] using hε j hj
        simpa [x] using parity_sum_lt_seqA hb 1 (by decide) 0 hε'
      simpa using hb.compA_natCount_of_between hlo hhi
    have hBx : (compB b).natCount x = 1 + ε 0 := by
      simpa [x] using hb.compB_natCount_eq hε
    have hz0 : termDStar b (2 * 0 + 1) = 0 := by rw [termDStar_odd_eq_sum 0]; simp
    rw [hb.ratioAB_seqZ 0, hz0, ratioAB_natCast, hAx, hBx, hx_eq]
    have hb1_pos : (0 : ℝ) < (b 1 : ℝ) := Nat.cast_pos.mpr (hb.pos 1)
    have hε0_pos : (0 : ℝ) < (ε 0 : ℝ) := Nat.cast_pos.mpr hk_pos
    have hε0_ge1 : (1 : ℝ) ≤ (ε 0 : ℝ) := by exact_mod_cast hk_pos
    push_cast
    rw [add_zero, div_one, div_le_iff₀ (mul_pos hε0_pos hb1_pos)]
    nlinarith
  · have hx_lo : seqA b (2 * k + 1) ≤ x := by
      dsimp only [x]; rw [Finset.sum_range_succ]
      exact le_trans (Nat.le_mul_of_pos_left _ hk_pos) (Nat.le_add_left _ _)
    have hx_hi : x < seqA b (2 * k + 2) := by
      have hε' : ∀ j ≤ k, ε j ≤ b (2 * j + 1 + 1) - 1 := fun j hj ↦ by
        simpa [show 2 * j + 1 + 1 = 2 * j + 2 by omega] using hε j hj
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using
        parity_sum_lt_seqA hb 1 (by decide) k hε'
    have hAx := hb.compA_natCount_of_between hx_lo hx_hi
    have hBx := hb.compB_natCount_eq hε
    by_cases hεk3 : 3 ≤ ε k
    · have hBx_le : (compB b).natCount x ≤ (ε k + 1) * ∏ i ∈ Finset.range k, b (2 * i + 2) := by
        rw [hBx, Finset.sum_range_succ, ← add_assoc]
        have hlow : 1 + ∑ j ∈ Finset.range k, ε j * ∏ i ∈ Finset.range j, b (2 * i + 2) ≤
            ∏ i ∈ Finset.range k, b (2 * i + 2) := by
          calc 1 + ∑ j ∈ Finset.range k, ε j * ∏ i ∈ Finset.range j, b (2 * i + 2)
              ≤ 1 + ∑ j ∈ Finset.range k,
                  (b (2 * j + 2) - 1) * ∏ i ∈ Finset.range j, b (2 * i + 2) :=
                Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _
                  (hε j (by rw [Finset.mem_range] at hj; omega))) 1
            _ = ∏ i ∈ Finset.range k, b (2 * i + 2) :=
                one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 2)) (fun i ↦ hb.pos _) k
        rw [add_mul, one_mul]
        omega
      have hprod_le :
          (compA b).natCount x * (compB b).natCount x ≤ (ε k + 1) * seqA b (2 * k + 1) := by
        rw [hAx]
        calc (∏ i ∈ Finset.range (k + 1), b (2 * i + 1)) * (compB b).natCount x
            ≤ (∏ i ∈ Finset.range (k + 1), b (2 * i + 1)) *
                ((ε k + 1) * ∏ i ∈ Finset.range k, b (2 * i + 2)) :=
              Nat.mul_le_mul_left _ hBx_le
          _ = (ε k + 1) *
                ((∏ i ∈ Finset.range (k + 1), b (2 * i + 1)) *
                  ∏ i ∈ Finset.range k, b (2 * i + 2)) := by ring
          _ = (ε k + 1) * seqA b (2 * k + 1) := by rw [prod_even_succ_odd_shift hb.zero_eq k]
      have hx_ge : ε k * seqA b (2 * k + 1) ≤ x := by
        dsimp only [x]; rw [Finset.sum_range_succ]; exact Nat.le_add_left _ _
      have hratio1 : ratioAB (compA b) (compB b) (x : ℝ) ≤ 4 / 3 := by
        rw [ratioAB_natCast]
        have hAk_pos : (0 : ℝ) < (seqA b (2 * k + 1) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos _)
        have hnum_r : ((compA b).natCount x * (compB b).natCount x : ℝ) ≤
            ((ε k : ℝ) + 1) * (seqA b (2 * k + 1) : ℝ) := by exact_mod_cast hprod_le
        have hden_r : (ε k : ℝ) * (seqA b (2 * k + 1) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge
        have hεk_r : (3 : ℝ) ≤ (ε k : ℝ) := by exact_mod_cast hεk3
        calc ((compA b).natCount x * (compB b).natCount x : ℝ) / (x : ℝ)
            ≤ ((ε k : ℝ) + 1) * (seqA b (2 * k + 1) : ℝ) /
                ((ε k : ℝ) * (seqA b (2 * k + 1) : ℝ)) :=
              div_le_div₀ (by positivity) hnum_r (by positivity) hden_r
          _ = ((ε k : ℝ) + 1) / (ε k : ℝ) := by field_simp [hAk_pos.ne']
          _ ≤ 4 / 3 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]
              linarith
      rw [hb.ratioAB_seqZ k]
      have hD_bd := hb.termDStar_bounds (show 1 ≤ 2 * k + 1 by omega)
      have hD_le := (hb.termD_bounds (show 1 ≤ 2 * k + 1 by omega)).2
      exact hratio1.trans (four_thirds_le_two_div_one_add
        (by exact_mod_cast hb.two_le (by omega)) hD_bd.1 (hD_bd.2.trans hD_le))
    · by_cases hεk2 : ε k = 2
      · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
        let P := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 1)
        let Q := fun m ↦ ∏ i ∈ Finset.range m, b (2 * i + 2)
        have hc0_le : 1 + ∑ j ∈ Finset.range k0, ε j * Q j ≤ Q k0 := by
          calc 1 + ∑ j ∈ Finset.range k0, ε j * Q j
              ≤ 1 + ∑ j ∈ Finset.range k0, (b (2 * j + 2) - 1) * Q j :=
                Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _
                  (hε j (by rw [Finset.mem_range] at hj; omega))) 1
            _ = Q k0 := one_add_sum_pred_mul_prod (fun i ↦ b (2 * i + 2)) (fun i ↦ hb.pos _) k0
        have hBx_le : (compB b).natCount x ≤ 2 * Q (k0 + 1) + (ε k0 + 1) * Q k0 := by
          rw [hBx, Finset.sum_range_succ, hεk2, Finset.sum_range_succ]
          dsimp only [Q] at hc0_le ⊢
          rw [add_mul (ε k0) 1, one_mul]
          omega
        have hPk_Qk0 : P (k0 + 2) * Q k0 = b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) := by
          have hPk : P (k0 + 2) = P (k0 + 1) * b (2 * (k0 + 1) + 1) :=
            Finset.prod_range_succ _ (k0 + 1)
          rw [hPk, mul_right_comm, prod_even_succ_odd_shift hb.zero_eq k0, mul_comm]
        have hPk_Qk1 : P (k0 + 2) * Q (k0 + 1) = seqA b (2 * (k0 + 1) + 1) :=
          prod_even_succ_odd_shift hb.zero_eq (k0 + 1)
        let a₁ : ℤ := (b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) : ℕ)
        let b₁ : ℤ :=
          (2 * seqA b (2 * (k0 + 1) + 1) + b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) : ℕ)
        let a₂ : ℤ := (seqA b (2 * k0 + 1) : ℕ)
        let b₂ : ℤ := (2 * seqA b (2 * (k0 + 1) + 1) : ℕ)
        have hratio_le1 : ratioAB (compA b) (compB b) (x : ℝ) ≤
            ((a₁ * (ε k0 : ℤ) + b₁ : ℤ) : ℝ) / ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) := by
          rw [ratioAB_natCast, hAx]
          have hnum : P (k0 + 2) * (compB b).natCount x ≤
              b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) * ε k0 +
                (2 * seqA b (2 * (k0 + 1) + 1) + b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1)) := by
            have h1 := Nat.mul_le_mul_left (P (k0 + 2)) hBx_le
            rw [mul_add, mul_left_comm _ 2, hPk_Qk1, mul_left_comm _ (ε k0 + 1), hPk_Qk0,
              add_mul (ε k0) 1, one_mul] at h1
            linarith
          have hden' : seqA b (2 * k0 + 1) * ε k0 + 2 * seqA b (2 * (k0 + 1) + 1) ≤ x := by
            dsimp only [x]
            rw [Finset.sum_range_succ, hεk2, Finset.sum_range_succ, mul_comm (ε k0)]
            omega
          have hden_pos : (0 : ℝ) < ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) := by
            have hpos : (0 : ℝ) < (seqA b (2 * (k0 + 1) + 1) : ℝ) :=
              Nat.cast_pos.mpr (hb.seqA_pos _)
            dsimp only [a₂, b₂]; push_cast; positivity
          have hnum_r : ((P (k0 + 2) : ℝ) * ((compB b).natCount x : ℝ)) ≤
              ((a₁ * (ε k0 : ℤ) + b₁ : ℤ) : ℝ) := by
            have hnum_r' : ((P (k0 + 2) * (compB b).natCount x : ℕ) : ℝ) ≤
                ((b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1) * ε k0 +
                  (2 * seqA b (2 * (k0 + 1) + 1) +
                    b (2 * (k0 + 1) + 1) * seqA b (2 * k0 + 1)) : ℕ) : ℝ) := by
              exact_mod_cast hnum
            dsimp only [a₁, b₁]; push_cast at hnum_r' ⊢; linarith only [hnum_r']
          have hden_r : ((a₂ * (ε k0 : ℤ) + b₂ : ℤ) : ℝ) ≤ (x : ℝ) := by
            dsimp only [a₂, b₂]; exact_mod_cast hden'
          exact div_le_div₀ (by positivity) hnum_r hden_pos hden_r
        have hdet : 0 ≤ a₁ * b₂ - a₂ * b₁ := by
          dsimp only [a₁, b₁, a₂, b₂]; push_cast
          have hAk_eq : (seqA b (2 * (k0 + 1) + 1) : ℤ) =
              (seqA b (2 * k0 + 1) : ℤ) * (b (2 * k0 + 2) : ℤ) * (b (2 * (k0 + 1) + 1) : ℤ) := by
            exact_mod_cast
              (by rw [show 2 * (k0 + 1) + 1 = (2 * k0 + 1) + 2 by omega, seqA_succ, seqA_succ])
          have h1 : (2 : ℤ) ≤ (b (2 * (k0 + 1) + 1) : ℤ) := by exact_mod_cast hb.two_le (by omega)
          have h2 : (2 : ℤ) ≤ (b (2 * k0 + 2) : ℤ) := by exact_mod_cast hb.two_le (by omega)
          have hA_nn : (0 : ℤ) ≤ (seqA b (2 * k0 + 1) : ℤ) := Int.natCast_nonneg _
          have hsub : (b (2 * (k0 + 1) + 1) : ℤ) * (seqA b (2 * k0 + 1) : ℤ) ≤
              (seqA b (2 * (k0 + 1) + 1) : ℤ) := by
            rw [hAk_eq]; nlinarith
          have hmid : (0 : ℤ) ≤ (b (2 * (k0 + 1) + 1) : ℤ) * 2 * (seqA b (2 * (k0 + 1) + 1) : ℤ) -
              (2 * (seqA b (2 * (k0 + 1) + 1) : ℤ) +
                (b (2 * (k0 + 1) + 1) : ℤ) * (seqA b (2 * k0 + 1) : ℤ)) := by nlinarith
          calc (0 : ℤ) ≤ (seqA b (2 * k0 + 1) : ℤ) *
                ((b (2 * (k0 + 1) + 1) : ℤ) * 2 * (seqA b (2 * (k0 + 1) + 1) : ℤ) -
                  (2 * (seqA b (2 * (k0 + 1) + 1) : ℤ) +
                    (b (2 * (k0 + 1) + 1) : ℤ) * (seqA b (2 * k0 + 1) : ℤ))) :=
                mul_nonneg hA_nn hmid
            _ = _ := by ring
        have hden : ∀ t : ℤ, 0 ≤ t → t ≤ ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) → 0 < a₂ * t + b₂ :=
          fun t ht _ ↦ by
            dsimp only [a₂, b₂]
            have h1 : (0 : ℤ) ≤ (seqA b (2 * k0 + 1) : ℤ) := Int.natCast_nonneg _
            have h2 : (0 : ℤ) < (seqA b (2 * (k0 + 1) + 1) : ℤ) :=
              Int.natCast_pos.mpr (hb.seqA_pos _)
            push_cast
            linarith [mul_nonneg h1 ht]
        have hle_u : ((ε k0 : ℕ) : ℤ) ≤ ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) := by
          exact_mod_cast hε k0 (by omega)
        have hfrac := linear_frac_int_le hdet hden (Int.natCast_nonneg _) hle_u
        have hu_eval : ((a₁ * ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) + b₁ : ℤ) : ℝ) /
              ((a₂ * ((b (2 * k0 + 2) - 1 : ℕ) : ℤ) + b₂ : ℤ) : ℝ) =
            3 / (2 + 1 / (b (2 * (k0 + 1) + 1) : ℝ) -
              1 / ((b (2 * (k0 + 1) + 1) : ℝ) * (b (2 * (k0 + 1)) : ℝ))) := by
          dsimp only [a₁, b₁, a₂, b₂]; push_cast
          have hsub : ((b (2 * k0 + 2) - 1 : ℕ) : ℝ) = (b (2 * k0 + 2) : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.one_le_of_lt (hb.two_le (by omega))), Nat.cast_one]
          have hAk_eq : (seqA b (2 * (k0 + 1) + 1) : ℝ) =
              (seqA b (2 * k0 + 1) : ℝ) * (b (2 * k0 + 2) : ℝ) * (b (2 * (k0 + 1) + 1) : ℝ) := by
            exact_mod_cast
              (by rw [show 2 * (k0 + 1) + 1 = (2 * k0 + 1) + 2 by omega, seqA_succ, seqA_succ])
          have hb_idx : b (2 * (k0 + 1)) = b (2 * k0 + 2) := congrArg b (by omega)
          have hAr_pos : (0 : ℝ) < (seqA b (2 * k0 + 1) : ℝ) := Nat.cast_pos.mpr (hb.seqA_pos _)
          have hp_pos : (0 : ℝ) < (b (2 * (k0 + 1) + 1) : ℝ) := Nat.cast_pos.mpr (hb.pos _)
          have hq_pos : (0 : ℝ) < (b (2 * k0 + 2) : ℝ) := Nat.cast_pos.mpr (hb.pos _)
          rw [hsub, hAk_eq, hb_idx]
          field_simp [hAr_pos.ne', hp_pos.ne', hq_pos.ne']
          ring
        rw [hb.ratioAB_seqZ (k0 + 1)]
        have hD_nn := (hb.termDStar_bounds (show 1 ≤ 2 * (k0 + 1) + 1 by omega)).1
        have hD_le := termDStar_odd_le_three_terms hb hk
        have h32 := three_div_two_add_le_two_div_one_add
          (by exact_mod_cast hb.two_le (by omega))
          (by exact_mod_cast hb.two_le (show 1 ≤ 2 * (k0 + 1) by omega))
          hD_nn hD_le
        exact hratio_le1.trans (hfrac.trans (hu_eval.le.trans h32))
      · have hk1 : ε k = 1 := by omega
        let S := (Finset.range k).filter fun i ↦ ε i < b (2 * i + 2) - 1
        by_cases hS : S.Nonempty
        · let r := S.max' hS
          have hr_mem : r ∈ S := Finset.max'_mem S hS
          rw [Finset.mem_filter, Finset.mem_range] at hr_mem
          have hr_tail : ∀ i, r < i → i < k → ε i = b (2 * i + 2) - 1 := fun i hri hik ↦ by
            have hnot : i ∉ S := fun him ↦ by have := Finset.le_max' S i him; omega
            rw [Finset.mem_filter, Finset.mem_range] at hnot
            have hle := hε i (by omega)
            omega
          by_cases hr1 : r + 1 < k
          · exact ratioAB_le_seqZ_case_r_lt_pred hb hr1 hε hk1 (by omega) hr_tail
          · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
            let ε' : ℕ → ℕ := fun j ↦ if j = k0 then b (2 * k0 + 2) - 1 else ε j
            have hε' : ∀ j ≤ k0 + 1, ε' j ≤ b (2 * j + 2) - 1 := fun j hj ↦ by
              dsimp only [ε']; split_ifs with hjk
              · subst hjk; exact le_rfl
              · exact hε j hj
            have hstep1 := ratioAB_le_seqZ_case_eps1_pred hb k0 hε hk1
            let S' := (Finset.range k0).filter fun i ↦ ε i < b (2 * i + 2) - 1
            by_cases hS' : S'.Nonempty
            · let r' := S'.max' hS'
              have hr'_mem : r' ∈ S' := Finset.max'_mem S' hS'
              rw [Finset.mem_filter, Finset.mem_range] at hr'_mem
              have hr'_lt : r' + 1 < k0 + 1 := by omega
              have hr'_tail : ∀ i, r' < i → i < k0 + 1 → ε' i = b (2 * i + 2) - 1 := by
                intro i hri hik
                dsimp only [ε']; split_ifs with hjk
                · rw [hjk]
                · have hnot : i ∉ S' := fun him ↦ by have := Finset.le_max' S' i him; omega
                  rw [Finset.mem_filter, Finset.mem_range] at hnot
                  have hle := hε i (by omega)
                  omega
              have hε'_r' : ε' r' ≤ b (2 * r' + 2) - 2 := by
                dsimp only [ε']; rw [ite_eq_right (by omega)]; omega
              have hε'_k : ε' (k0 + 1) = 1 := by
                dsimp only [ε']; rw [ite_eq_right (by omega), hk1]
              exact hstep1.trans
                (ratioAB_le_seqZ_case_r_lt_pred hb hr'_lt hε' hε'_k hε'_r' hr'_tail)
            · have hx'_eq_z : ∑ j ∈ Finset.range (k0 + 2), ε' j * seqA b (2 * j + 1) =
                  seqZ b (k0 + 1) := by
                rw [Finset.sum_range_succ, show ε' (k0 + 1) = 1 by
                  dsimp only [ε']; rw [ite_eq_right (by omega), hk1], one_mul, seqZ_def]
                congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [Finset.mem_range] at hj
                dsimp only [ε']; split_ifs with hjk
                · rw [hjk]
                · have hnot : j ∉ S' := fun him ↦ hS' ⟨j, him⟩
                  rw [Finset.mem_filter, Finset.mem_range] at hnot
                  have hle := hε j (by omega)
                  rw [show ε j = b (2 * j + 2) - 1 by omega]
              rw [hx'_eq_z] at hstep1
              exact hstep1
        · have hx_eq_z : x = seqZ b k := by
            dsimp only [x]; rw [Finset.sum_range_succ, hk1, one_mul, seqZ_def]
            congr 1
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hnot : j ∉ S := fun him ↦ hS ⟨j, him⟩
            rw [Finset.mem_filter, Finset.mem_range] at hnot
            have hle := hε j (by omega)
            rw [show ε j = b (2 * j + 2) - 1 by omega]
          rw [hx_eq_z]

end Papers.arxiv_2205_04128
