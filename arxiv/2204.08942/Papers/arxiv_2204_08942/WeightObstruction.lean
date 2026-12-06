/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Michal Parnas, "The Binary
   Rank of Circulant Block Matrices", arXiv:2204.08942 (v2), https://arxiv.org/abs/2204.08942v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08942.BlockBalance

import Mathlib.Tactic.LinearCombination

/-!
# Rational Block-Weight Divisibility Obstructions

Rational block-weight divisibility obstructions separating binary rank from linear rank for
complements of `(k₁, ..., kₘ ; n₁, ..., nₘ)` circulant block diagonal matrices
(`Papers.arxiv_2204_08942.circulantBlockDiag`), together with their specializations to the
divisibility case `k_i ∣ n_i` and uniform block regularity `k`.

## Main declarations

- `Papers.arxiv_2204_08942.rank_add_one_le_of_rect_weight_ne`.
- `Papers.arxiv_2204_08942.exists_weight_comb_iff_exists_int_of_dvd`,
  `Papers.arxiv_2204_08942.rank_add_one_le_of_rect_weight_not_int_mul`,
  `Papers.arxiv_2204_08942.exists_weight_comb_const_iff_ncard_mul_eq`,
  `Papers.arxiv_2204_08942.rank_add_one_le_of_ncard_mul_ne`.

## Source correspondence

- `circulant_block.tex` (Section 4, `circulant_block.tex:710-800`, `arXiv:2204.08942v2`):
  - Lemma 4.4 (`circulant_block.tex:710-790`):
    `Papers.arxiv_2204_08942.rank_add_one_le_of_rect_weight_ne`.
  - Remark 4.5 (`circulant_block.tex:792-800`):
    `Papers.arxiv_2204_08942.exists_weight_comb_iff_exists_int_of_dvd`,
    `Papers.arxiv_2204_08942.rank_add_one_le_of_rect_weight_not_int_mul`,
    `Papers.arxiv_2204_08942.exists_weight_comb_const_iff_ncard_mul_eq`,
    `Papers.arxiv_2204_08942.rank_add_one_le_of_ncard_mul_ne`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08942

open Matrix
open scoped BigOperators Fin.NatCast

/-! ### Rational block-weight divisibility obstruction and specializations -/

section WeightObstruction

private lemma fin_nsmul_one {N : ℕ} [NeZero N] (a : ℕ) : a • (1 : Fin N) = (a : Fin N) := by
  induction a with
  | zero => simp
  | succ a ih => rw [add_nsmul, one_nsmul, ih]; ext; simp [Fin.val_add, Fin.val_natCast]

private lemma exists_int_mul_shift_of_step {K : Type*} [CommRing K] {N : ℕ} [NeZero N]
    (f : Fin N → K) (y : K) (κ : Fin N)
    (hstep : ∀ j : Fin N, ∃ z : ℤ, f j - f (j + κ) = (z : K) * y) :
    ∀ (z₀ : ℤ) (j : Fin N), ∃ z : ℤ, f j - f (j + z₀ • κ) = (z : K) * y := by
  have hnat : ∀ (a : ℕ) (j : Fin N), ∃ z : ℤ, f j - f (j + a • κ) = (z : K) * y := by
    intro a; induction a with
    | zero => exact fun j ↦ ⟨0, by simp⟩
    | succ a ih =>
      intro j; obtain ⟨z₁, hz₁⟩ := ih j; obtain ⟨z₂, hz₂⟩ := hstep (j + a • κ)
      refine ⟨z₁ + z₂, ?_⟩
      rw [add_nsmul, one_nsmul, ← add_assoc]; push_cast; linear_combination hz₁ + hz₂
  intro z₀ j; cases z₀ with
  | ofNat a => simpa using hnat a j
  | negSucc a =>
    obtain ⟨z₁, hz₁⟩ := hnat (a + 1) (j - (a + 1) • κ); rw [sub_add_cancel] at hz₁
    exact ⟨-z₁, by rw [negSucc_zsmul, ← sub_eq_add_neg]; push_cast; linear_combination -hz₁⟩

private lemma exists_shift_rep_and_row_sum {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {k n : Fin m → ℕ} (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i)
    (z_ind : (Σ i : Fin m, Fin (n i)) → ℤ) (x : (Σ i : Fin m, Fin (n i)) → K) (y : K)
    (hMx_pt : ∀ q, ((circulantBlockDiag K k n).zoComplement *ᵥ x) q = (z_ind q : K) * y)
    (i : Fin m) :
    let d := Nat.gcd (n i) (k i)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (n i) (hk0 i)
    have hd_le_n : d ≤ n i :=
      Nat.le_of_dvd ((hk0 i).trans_le (hkn i)) (Nat.gcd_dvd_left (n i) (k i))
    ∃ e_i : ℤ, ∃ c_ij : Fin (n i) → ℤ,
      (∀ j : Fin (n i), x ⟨i, j⟩ =
        x ⟨i, Fin.castLE hd_le_n ⟨(j : ℕ) % d, Nat.mod_lt _ hd_pos⟩⟩ + (c_ij j : K) * y) ∧
      ((∑ t : Fin d, x ⟨i, Fin.castLE hd_le_n t⟩) / (d : K) =
        ((∑ q, x q) - (e_i : K) * y) / (k i : K)) := by
  intro d hd_pos hd_le_n
  have : NeZero (n i) := ⟨((hk0 i).trans_le (hkn i)).ne'⟩
  set X : K := ∑ q : Σ h, Fin (n h), x q
  have hstep : ∀ j : Fin (n i),
      ∃ z : ℤ, x ⟨i, j⟩ - x ⟨i, j + (k i : Fin (n i))⟩ = (z : K) * y := fun j ↦ by
    have hj0 := zoComplement_circulantBlockDiag_mulVec_apply hkn x i j
    have hj1 := zoComplement_circulantBlockDiag_mulVec_apply hkn x i (j + 1)
    have htele := (Finset.sum_range_succ (fun s ↦ x ⟨i, j + (s : Fin (n i))⟩) (k i)).symm.trans
      (by have h2 := Finset.sum_range_succ' (fun s ↦ x ⟨i, j + (s : Fin (n i))⟩) (k i)
          simp_rw [show ∀ s : ℕ, j + ((s + 1 : ℕ) : Fin (n i)) = (j + 1) + (s : Fin (n i)) from
            fun s ↦ by push_cast; abel, Nat.cast_zero, add_zero] at h2; exact h2)
    refine ⟨z_ind ⟨i, j + 1⟩ - z_ind ⟨i, j⟩, ?_⟩
    have hdiff : (((circulantBlockDiag K k n).zoComplement *ᵥ x) ⟨i, j + 1⟩) -
        (((circulantBlockDiag K k n).zoComplement *ᵥ x) ⟨i, j⟩) =
        ((z_ind ⟨i, j + 1⟩ - z_ind ⟨i, j⟩ : ℤ) : K) * y := by
      rw [hMx_pt ⟨i, j + 1⟩, hMx_pt ⟨i, j⟩]; push_cast; ring
    rw [hj0, hj1] at hdiff
    change X - (∑ s ∈ Finset.range (k i), x ⟨i, (j + 1) + (s : Fin (n i))⟩) -
      (X - ∑ s ∈ Finset.range (k i), x ⟨i, j + (s : Fin (n i))⟩) = _ at hdiff
    linear_combination hdiff - htele
  have hd_zsmul : ((d : ℕ) : Fin (n i)) = Nat.gcdB (n i) (k i) • ((k i : ℕ) : Fin (n i)) := by
    have hbez := congrArg (fun z : ℤ ↦ z • (1 : Fin (n i))) (Nat.gcd_eq_gcd_ab (n i) (k i))
    change ((d : ℤ) • (1 : Fin (n i))) =
      ((n i : ℤ) * Nat.gcdA (n i) (k i) + (k i : ℤ) * Nat.gcdB (n i) (k i)) •
        (1 : Fin (n i)) at hbez
    rwa [natCast_zsmul, fin_nsmul_one, add_zsmul, mul_comm (n i : ℤ), mul_zsmul, natCast_zsmul,
      fin_nsmul_one, Fin.natCast_self, smul_zero, zero_add, mul_comm (k i : ℤ), mul_zsmul,
      natCast_zsmul, fin_nsmul_one] at hbez
  have hd_step : ∀ (q : ℕ) (j : Fin (n i)),
      ∃ z : ℤ, x ⟨i, j⟩ - x ⟨i, j + q • ((d : ℕ) : Fin (n i))⟩ = (z : K) * y := fun q j ↦ by
    rw [hd_zsmul, ← natCast_zsmul, ← mul_zsmul]
    exact exists_int_mul_shift_of_step (fun u ↦ x ⟨i, u⟩) y ((k i : ℕ) : Fin (n i)) hstep _ j
  have hrep : ∀ j : Fin (n i), ∃ z : ℤ,
      x ⟨i, j⟩ = x ⟨i, Fin.castLE hd_le_n ⟨(j : ℕ) % d, Nat.mod_lt _ hd_pos⟩⟩ + (z : K) * y := by
    intro j; let r_j : Fin (n i) := Fin.castLE hd_le_n ⟨(j : ℕ) % d, Nat.mod_lt _ hd_pos⟩
    have hj_eq : r_j + ((j : ℕ) / d) • ((d : ℕ) : Fin (n i)) = j := by
      rw [show r_j = ((j : ℕ) % d) • (1 : Fin (n i)) by
        rw [fin_nsmul_one]; apply Fin.ext; simp only [r_j, Fin.val_castLE, Fin.val_natCast]
        exact (Nat.mod_eq_of_lt ((Nat.mod_lt _ hd_pos).trans_le hd_le_n)).symm,
        ← fin_nsmul_one d, ← mul_nsmul', ← add_nsmul, mul_comm _ d, Nat.mod_add_div,
        fin_nsmul_one, Fin.cast_val_eq_self]
    obtain ⟨z, hz⟩ := hd_step ((j : ℕ) / d) r_j; rw [hj_eq] at hz
    exact ⟨-z, by push_cast; linear_combination -hz⟩
  choose c_ij hc_ij using hrep
  have hrow0 := zoComplement_circulantBlockDiag_mulVec_apply hkn x i 0
  simp_rw [zero_add] at hrow0
  have hsum_s : ∑ s ∈ Finset.range (k i), x ⟨i, (s : Fin (n i))⟩ =
      ((k i / d : ℕ) : K) * (∑ t : Fin d, x ⟨i, Fin.castLE hd_le_n t⟩) +
        ((∑ s ∈ Finset.range (k i), c_ij (s : Fin (n i)) : ℤ) : K) * y := by
    have hterm_s : ∀ s ∈ Finset.range (k i), x ⟨i, (s : Fin (n i))⟩ =
        x ⟨i, Fin.castLE hd_le_n ⟨s % d, Nat.mod_lt _ hd_pos⟩⟩ + (c_ij (s : Fin (n i)) : K) * y :=
      fun s hs ↦ by
        have hv : (((s : Fin (n i)) : ℕ)) = s := by
          rw [Fin.val_natCast]; exact Nat.mod_eq_of_lt ((Finset.mem_range.mp hs).trans_le (hkn i))
        simpa [hv] using hc_ij (s : Fin (n i))
    rw [Finset.sum_congr rfl hterm_s, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_fiberwise_mod hd_pos (Finset.range (k i)) (fun s : ℕ ↦ s)
        (fun t ↦ x ⟨i, Fin.castLE hd_le_n t⟩)]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [card_range_filter_mod_eq hd_pos (Nat.gcd_dvd_right _ _) t, nsmul_eq_mul]
    · push_cast; rfl
  let e_i : ℤ := z_ind ⟨i, 0⟩ + ∑ s ∈ Finset.range (k i), c_ij (s : Fin (n i))
  refine ⟨e_i, c_ij, hc_ij, ?_⟩
  have hcomb : (z_ind ⟨i, 0⟩ : K) * y = X - (((k i / d : ℕ) : K) *
      (∑ t : Fin d, x ⟨i, Fin.castLE hd_le_n t⟩) +
        ((∑ s ∈ Finset.range (k i), c_ij (s : Fin (n i)) : ℤ) : K) * y) := by
    rw [← hMx_pt ⟨i, 0⟩, ← hsum_s]; exact hrow0
  have hei_cast : (e_i : K) =
      (z_ind ⟨i, 0⟩ : K) + ((∑ s ∈ Finset.range (k i), c_ij (s : Fin (n i)) : ℤ) : K) := by
    dsimp only [e_i]; push_cast; rfl
  have hkd : ((k i / d : ℕ) : K) * (d : K) = (k i : K) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right (n i) (k i))
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hd_pos.ne') (Nat.cast_ne_zero.mpr (hk0 i).ne'),
    ← hkd, ← mul_assoc, mul_comm _ ((k i / d : ℕ) : K),
    show ((k i / d : ℕ) : K) * (∑ t : Fin d, x ⟨i, Fin.castLE hd_le_n t⟩) = X - (e_i : K) * y by
      linear_combination hcomb + y * hei_cast]

/-- If a `p`-rectangle partition of `(circulantBlockDiag K k n).zoComplement` (`0 < k i ≤ n i`)
contains a rectangle `A l ×ˢ B l` whose normalized block-weight product
`(∑ i, |A_i| / k_i) * (∑ i, |B_i| / k_i)` is not of the form
`(∑ i, e_i * (gcd(n_i, k_i) / k_i)) * (∑ i, n_i / k_i - 1)` for `e : Fin m → ℤ`, then
`rank + 1 ≤ p`. -/
theorem rank_add_one_le_of_rect_weight_ne
    {K : Type*} [Field K] [CharZero K] {m p : ℕ} {k n : Fin m → ℕ}
    (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i) {A B : Fin p → Set (Σ i : Fin m, Fin (n i))}
    (hP : (circulantBlockDiag K k n).zoComplement.IsOnesRectPartition p A B) (l : Fin p)
    (hnot : ¬ ∃ e : Fin m → ℤ,
      (∑ i : Fin m, (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A l}.ncard : ℚ) / (k i : ℚ))) *
        (∑ i : Fin m, (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B l}.ncard : ℚ) / (k i : ℚ))) =
      (∑ i : Fin m, (e i : ℚ) * ((Nat.gcd (n i) (k i) : ℚ) / (k i : ℚ))) *
        ((∑ i : Fin m, ((n i : ℚ) / (k i : ℚ))) - 1)) :
    (circulantBlockDiag K k n).zoComplement.rank + 1 ≤ p := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm; · exact False.elim (hnot ⟨Fin.elim0, by simp⟩)
  by_cases hbal_ex :
      ∃ i : Fin m, ¬ IsRowBalancedInBlock k n (A l) i ∨ ¬ IsColBalancedInBlock k n (B l) i
  · obtain ⟨i, hi⟩ := hbal_ex; exact rank_add_one_le_of_not_balancedInBlock hkn hP hi
  push Not at hbal_ex
  have hrow_bal : ∀ i : Fin m, IsRowBalancedInBlock k n (A l) i := fun i ↦ (hbal_ex i).1
  have hcol_bal : ∀ i : Fin m, IsColBalancedInBlock k n (B l) i := fun i ↦ (hbal_ex i).2
  set d : Fin m → ℕ := fun i ↦ Nat.gcd (n i) (k i)
  have hd_pos : ∀ i : Fin m, 0 < d i := fun i ↦ Nat.gcd_pos_of_pos_right (n i) (hk0 i)
  have hd_le_n : ∀ i : Fin m, d i ≤ n i :=
    fun i ↦ Nat.le_of_dvd ((hk0 i).trans_le (hkn i)) (Nat.gcd_dvd_left (n i) (k i))
  let a_card : Fin m → ℕ := fun i ↦ {j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A l}.ncard
  let b_card : Fin m → ℕ := fun i ↦ {j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B l}.ncard
  let emb1 : Fin 1 ↪ Fin p := ⟨fun _ ↦ l, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  refine rank_add_le_of_peel (isZeroOne_circulantBlockDiag K k n).zoComplement hP emb1 fun x hx ↦ ?_
  rw [Fin.sum_univ_one] at hx
  change (circulantBlockDiag K k n).zoComplement *ᵥ x = rectMatrix (A l) (B l) *ᵥ x at hx
  set y : K := ∑ q ∈ (Set.toFinite (B l)).toFinset, x q
  set X : K := ∑ q : Σ i, Fin (n i), x q
  let z_ind : (Σ i : Fin m, Fin (n i)) → ℤ := fun q ↦ if q ∈ A l then 1 else 0
  have hMx_pt : ∀ q : Σ i, Fin (n i),
      ((circulantBlockDiag K k n).zoComplement *ᵥ x) q = (z_ind q : K) * y := fun q ↦ by
    rw [congrFun hx q]; dsimp only [z_ind]
    by_cases hmem : q ∈ A l <;>
      [rw [ite_eq_left hmem, Int.cast_one, one_mul, rectMatrix_mulVec_apply_of_mem hmem];
       rw [ite_eq_right hmem, Int.cast_zero, zero_mul, rectMatrix_mulVec_apply_of_not_mem hmem]]
  suffices hy0 : y = 0 by ext q; rw [hMx_pt q, hy0, mul_zero, Pi.zero_apply]
  have heq1_block : ∀ i : Fin m, ((n i : K) / (k i : K)) * X - (∑ c : Fin (n i), x ⟨i, c⟩) =
      ((a_card i : K) / (k i : K)) * y := fun i ↦ by
    let t₀ : Fin (d i) := ⟨0, hd_pos i⟩
    have hmod_lhs := sum_zoComplement_circulantBlockDiag_mulVec_mod_eq hkn x i (hd_pos i) t₀
    have hmod_rhs : ∑ r ∈ Finset.univ.filter (fun r : Fin (n i) ↦ (r : ℕ) % d i = (t₀ : ℕ)),
        ((circulantBlockDiag K k n).zoComplement *ᵥ x) ⟨i, r⟩ =
        (rectRowSeq k n (A l) i t₀ : K) * y := by
      rw [hx]; exact sum_rectMatrix_mulVec_mod_eq (A l) (B l) x i t₀
    have hcomb := hmod_lhs.symm.trans hmod_rhs
    change ((n i / d i : ℕ) : K) * X - ((k i / d i : ℕ) : K) * ∑ c : Fin (n i), x ⟨i, c⟩ =
      (rectRowSeq k n (A l) i t₀ : K) * y at hcomb
    have hnd : ((n i / d i : ℕ) : K) * (d i : K) = (n i : K) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (n i) (k i))
    have hkd : ((k i / d i : ℕ) : K) * (d i : K) = (k i : K) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right (n i) (k i))
    have had : (rectRowSeq k n (A l) i t₀ : K) * (d i : K) = (a_card i : K) := by
      exact_mod_cast (hrow_bal i).rectRowSeq_mul_gcd t₀
    rw [← mul_div_cancel_left₀ (∑ c : Fin (n i), x ⟨i, c⟩) (Nat.cast_ne_zero.mpr (hk0 i).ne'),
      ← mul_div_right_comm, ← sub_div, show (n i : K) * X - (k i : K) * ∑ c, x ⟨i, c⟩ =
        (a_card i : K) * y by
        linear_combination (d i : K) * hcomb - X * hnd + (∑ c, x ⟨i, c⟩) * hkd + y * had,
      mul_div_right_comm]
  have heq1 : ((∑ i : Fin m, (n i : K) / (k i : K)) - 1) * X =
      (∑ i : Fin m, (a_card i : K) / (k i : K)) * y := by
    have hsum_blk := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ heq1_block i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Fintype.sum_sigma] at hsum_blk
    change (∑ i : Fin m, (n i : K) / (k i : K)) * X - X =
      (∑ i : Fin m, (a_card i : K) / (k i : K)) * y at hsum_blk
    linear_combination hsum_blk
  choose e_raw c_ij hc_ij heq_t using exists_shift_rep_and_row_sum hk0 hkn z_ind x y hMx_pt
  let B_fin : ∀ i : Fin m, Finset (Fin (n i)) :=
    fun i ↦ Finset.univ.filter fun j : Fin (n i) ↦ (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B l
  have hy_decomp : y = ∑ i : Fin m, ∑ j ∈ B_fin i, x ⟨i, j⟩ := by
    change ∑ q ∈ (Set.toFinite (B l)).toFinset, x q = _
    rw [show (Set.toFinite (B l)).toFinset = Finset.univ.sigma B_fin by ext ⟨i, j⟩; simp [B_fin],
      Finset.sum_sigma]
  let c_tilde : ℤ := ∑ i : Fin m, ∑ j ∈ B_fin i, c_ij i j
  have hy_sub : ∀ i : Fin m, ∑ j ∈ B_fin i, x ⟨i, j⟩ =
      ((b_card i : K) / (k i : K)) * (X - (e_raw i : K) * y) +
        ((∑ j ∈ B_fin i, c_ij i j : ℤ) : K) * y := fun i ↦ by
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ B_fin i) ↦ hc_ij i j), Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_fiberwise_mod (hd_pos i) (B_fin i) Fin.val
        (fun t ↦ x ⟨i, Fin.castLE (hd_le_n i) t⟩)]
    congr 1
    · have hcard_t : ∀ t : Fin (d i),
          (((B_fin i).filter (fun j : Fin (n i) ↦ (j : ℕ) % d i = (t : ℕ))).card : K) =
            (b_card i : K) / (d i : K) := fun t ↦ by
        have hcol_eq : (((B_fin i).filter
            (fun j : Fin (n i) ↦ (j : ℕ) % d i = (t : ℕ))).card : ℤ) =
            rectColSeq k n (B l) i t := by
          rw [rectColSeq_apply, Set.ncard_eq_toFinset_card _]; congr 1; congr 1; ext j
          simp [B_fin, d]
        have h := (hcol_bal i).rectColSeq_mul_gcd t; rw [← hcol_eq] at h
        exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (hd_pos i).ne') (by exact_mod_cast h)
      simp_rw [nsmul_eq_mul, hcard_t]; rw [← Finset.mul_sum]
      calc ((b_card i : K) / (d i : K)) * ∑ t : Fin (d i), x ⟨i, Fin.castLE (hd_le_n i) t⟩
          = (b_card i : K) * ((X - (e_raw i : K) * y) / (k i : K)) := by rw [← heq_t i]; ring
        _ = ((b_card i : K) / (k i : K)) * (X - (e_raw i : K) * y) := by ring
    · push_cast; rfl
  have heq2 : (∑ i : Fin m, (b_card i : K) / (k i : K)) * X =
      (1 - (c_tilde : K) + ∑ i : Fin m, (e_raw i : K) * ((b_card i : K) / (k i : K))) * y := by
    have hsum_b := hy_decomp
    rw [Finset.sum_congr rfl fun i _ ↦ hy_sub i, Finset.sum_add_distrib, ← Finset.sum_mul,
      show ∑ i : Fin m, ((b_card i : K) / (k i : K)) * (X - (e_raw i : K) * y) =
        (∑ i : Fin m, (b_card i : K) / (k i : K)) * X -
          (∑ i : Fin m, (e_raw i : K) * ((b_card i : K) / (k i : K))) * y by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← Int.cast_sum] at hsum_b
    linear_combination -hsum_b
  let A_Q : ℚ := ∑ i : Fin m, (a_card i : ℚ) / (k i : ℚ)
  let B_Q : ℚ := ∑ i : Fin m, (b_card i : ℚ) / (k i : ℚ)
  let N_Q : ℚ := (∑ i : Fin m, (n i : ℚ) / (k i : ℚ)) - 1
  let E_Q : ℚ := 1 - (c_tilde : ℚ) + ∑ i : Fin m, (e_raw i : ℚ) * ((b_card i : ℚ) / (k i : ℚ))
  have heq1' : (N_Q : K) * X = (A_Q : K) * y := by dsimp only [N_Q, A_Q]; push_cast; exact heq1
  have heq2' : (B_Q : K) * X = (E_Q : K) * y := by dsimp only [B_Q, E_Q]; push_cast; exact heq2
  have hdet_mul : (((A_Q * B_Q - E_Q * N_Q : ℚ) : K)) * y = 0 := by
    push_cast; linear_combination -(B_Q : K) * heq1' + (N_Q : K) * heq2'
  refine (mul_eq_zero.mp hdet_mul).resolve_left (Rat.cast_ne_zero.mpr fun h0 ↦ ?_)
  let i₀ : Fin m := ⟨0, hm⟩; let q_b : Fin m → ℕ := fun i ↦ b_card i / d i
  let q_k0 : ℕ := k i₀ / d i₀
  let e_fin : Fin m → ℤ := fun i ↦
    e_raw i * (q_b i : ℤ) + if i = i₀ then (1 - c_tilde) * (q_k0 : ℤ) else 0
  refine hnot ⟨e_fin, ?_⟩
  change A_Q * B_Q = (∑ i : Fin m, (e_fin i : ℚ) * ((d i : ℚ) / (k i : ℚ))) * N_Q
  rw [sub_eq_zero.mp h0]; congr 1
  have hqb : ∀ i : Fin m, (q_b i : ℚ) * (d i : ℚ) = (b_card i : ℚ) := fun i ↦ by
    exact_mod_cast Nat.div_mul_cancel (hcol_bal i).gcd_dvd_ncard
  have hqk0 : (q_k0 : ℚ) * ((d i₀ : ℚ) / (k i₀ : ℚ)) = 1 := by
    have hkd : (q_k0 : ℚ) * (d i₀ : ℚ) = (k i₀ : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right (n i₀) (k i₀))
    rw [← mul_div_assoc, hkd, div_self (Nat.cast_ne_zero.mpr (hk0 i₀).ne')]
  have hterm_e : ∀ i : Fin m, (e_fin i : ℚ) * ((d i : ℚ) / (k i : ℚ)) =
      (e_raw i : ℚ) * ((b_card i : ℚ) / (k i : ℚ)) +
        if i = i₀ then 1 - (c_tilde : ℚ) else 0 := fun i ↦ by
    dsimp only [e_fin]; push_cast; rw [add_mul]; congr 1
    · rw [mul_assoc, ← mul_div_assoc, hqb i]
    · split_ifs with hi; · subst hi; rw [mul_assoc, hqk0, mul_one]
      · rw [zero_mul]
  symm; simp_rw [hterm_e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp only [E_Q]; ring

/-- When `0 < m`, `0 < k i`, and `k i ∣ n i` for all `i`, `S` is a `ℤ`-linear combination of
`gcd(n_i, k_i) / k_i` times `N` iff `S` is an integer multiple of `N`. -/
theorem exists_weight_comb_iff_exists_int_of_dvd {m : ℕ} (hm : 0 < m)
    {k n : Fin m → ℕ} (hk0 : ∀ i, 0 < k i) (hdvd : ∀ i, k i ∣ n i) (S N : ℚ) :
    (∃ e : Fin m → ℤ,
      S = (∑ i : Fin m, (e i : ℚ) * ((Nat.gcd (n i) (k i) : ℚ) / (k i : ℚ))) * N) ↔
    ∃ z : ℤ, S = (z : ℚ) * N := by
  simp_rw [fun i ↦ show (Nat.gcd (n i) (k i) : ℚ) / (k i : ℚ) = 1 by
    rw [Nat.gcd_eq_right (hdvd i)]; exact div_self (Nat.cast_ne_zero.mpr (hk0 i).ne'), mul_one]
  refine ⟨fun ⟨e, h⟩ ↦ ⟨∑ i : Fin m, e i, by rw [h]; push_cast; rfl⟩, fun ⟨z, h⟩ ↦ ?_⟩
  let i₀ : Fin m := ⟨0, hm⟩
  exact ⟨fun i ↦ if i = i₀ then z else 0, by
    rw [h]; congr 1; symm; simp_rw [Int.cast_ite, Int.cast_zero]; simp [i₀]⟩

/-- When `0 < k i ≤ n i` and `k i ∣ n i` for all `i`, if a rectangle `A l ×ˢ B l` of a `p`-rectangle
partition of `(circulantBlockDiag K k n).zoComplement` has normalized weight product not equal to an
integer multiple of `(∑ i, n_i / k_i) - 1`, then `rank + 1 ≤ p`. -/
theorem rank_add_one_le_of_rect_weight_not_int_mul
    {K : Type*} [Field K] [CharZero K] {m p : ℕ} {k n : Fin m → ℕ}
    (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i) (hdvd : ∀ i, k i ∣ n i)
    {A B : Fin p → Set (Σ i : Fin m, Fin (n i))}
    (hP : (circulantBlockDiag K k n).zoComplement.IsOnesRectPartition p A B) (l : Fin p)
    (hnot : ¬ ∃ z : ℤ,
      (∑ i : Fin m, (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A l}.ncard : ℚ) / (k i : ℚ))) *
        (∑ i : Fin m, (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B l}.ncard : ℚ) / (k i : ℚ))) =
      (z : ℚ) * ((∑ i : Fin m, ((n i : ℚ) / (k i : ℚ))) - 1)) :
    (circulantBlockDiag K k n).zoComplement.rank + 1 ≤ p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · exact False.elim (hnot ⟨0, by simp⟩)
  exact rank_add_one_le_of_rect_weight_ne hk0 hkn hP l
    (by rwa [exists_weight_comb_iff_exists_int_of_dvd hm hk0 hdvd])

/-- For a uniform block regularity `0 < k`, the rational block-weight combination condition on
`A ×ˢ B` is equivalent to `|A| * |B| = (∑ i, e_i * gcd(n_i, k)) * ((∑ i, n_i) - k)`. -/
theorem exists_weight_comb_const_iff_ncard_mul_eq {m k : ℕ} (hk0 : 0 < k)
    (n : Fin m → ℕ) (A B : Set (Σ i : Fin m, Fin (n i))) :
    (∃ e : Fin m → ℤ,
      (∑ i : Fin m, (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ A}.ncard : ℚ) / (k : ℚ))) *
        (∑ i : Fin m, (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ B}.ncard : ℚ) / (k : ℚ))) =
      (∑ i : Fin m, (e i : ℚ) * ((Nat.gcd (n i) k : ℚ) / (k : ℚ))) *
        ((∑ i : Fin m, ((n i : ℚ) / (k : ℚ))) - 1)) ↔
    ∃ e : Fin m → ℤ, ((A.ncard * B.ncard : ℕ) : ℤ) =
      (∑ i : Fin m, e i * (Nat.gcd (n i) k : ℤ)) * (((∑ i : Fin m, n i : ℕ) : ℤ) - (k : ℤ)) := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hk2_ne : (k : ℚ) * (k : ℚ) ≠ 0 := mul_ne_zero hk_ne hk_ne
  have hS : ∀ S : Set (Σ i : Fin m, Fin (n i)),
      ∑ i : Fin m, (({j : Fin (n i) | (⟨i, j⟩ : Σ h, Fin (n h)) ∈ S}.ncard : ℚ) / (k : ℚ)) =
        (S.ncard : ℚ) / (k : ℚ) := fun S ↦ by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ncard_sigma_eq_sum S, Nat.cast_sum]
  rw [hS A, hS B, show (∑ i : Fin m, ((n i : ℚ) / (k : ℚ))) - 1 =
      (((∑ i : Fin m, n i : ℕ) : ℚ) - (k : ℚ)) / (k : ℚ) by
    simp_rw [div_eq_mul_inv (n _ : ℚ), ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [Nat.cast_sum, sub_div, div_self hk_ne]]
  refine exists_congr fun e ↦ ?_
  rw [show ∑ i : Fin m, (e i : ℚ) * ((Nat.gcd (n i) k : ℚ) / (k : ℚ)) =
      (∑ i : Fin m, (e i : ℚ) * (Nat.gcd (n i) k : ℚ)) / (k : ℚ) by
    simp_rw [← mul_div_assoc, div_eq_mul_inv, ← Finset.sum_mul],
    div_mul_div_comm, div_mul_div_comm, div_eq_div_iff hk2_ne hk2_ne]
  refine ⟨fun hq ↦ by exact_mod_cast mul_right_cancel₀ hk2_ne hq, fun hz ↦ ?_⟩
  have hq' : ((A.ncard : ℚ) * (B.ncard : ℚ)) = (∑ i : Fin m, (e i : ℚ) * (Nat.gcd (n i) k : ℚ)) *
      (((∑ i : Fin m, n i : ℕ) : ℚ) - (k : ℚ)) := by exact_mod_cast hz
  rw [hq']

/-- For a `(k ; n₁, ..., nₘ)` circulant block diagonal matrix (`0 < k ≤ n i`), if a rectangle
`A l ×ˢ B l` of a `p`-rectangle partition of its complement satisfies
`|A l| * |B l| ≠ (∑ i, e_i * gcd(n_i, k)) * ((∑ i, n_i) - k)` for all `e : Fin m → ℤ`, then
`rank + 1 ≤ p`. -/
theorem rank_add_one_le_of_ncard_mul_ne
    {K : Type*} [Field K] [CharZero K] {m p k : ℕ} {n : Fin m → ℕ} (hk0 : 0 < k)
    (hkn : ∀ i, k ≤ n i) {A B : Fin p → Set (Σ i : Fin m, Fin (n i))}
    (hP : (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.IsOnesRectPartition p A B) (l : Fin p)
    (hnot : ¬ ∃ e : Fin m → ℤ, (((A l).ncard * (B l).ncard : ℕ) : ℤ) =
      (∑ i : Fin m, e i * (Nat.gcd (n i) k : ℤ)) * (((∑ i : Fin m, n i : ℕ) : ℤ) - (k : ℤ))) :
    (circulantBlockDiag K (fun _ ↦ k) n).zoComplement.rank + 1 ≤ p :=
  rank_add_one_le_of_rect_weight_ne (fun _ ↦ hk0) hkn hP l
    (by rwa [exists_weight_comb_const_iff_ncard_mul_eq hk0 n (A l) (B l)])

end WeightObstruction

end Papers.arxiv_2204_08942
