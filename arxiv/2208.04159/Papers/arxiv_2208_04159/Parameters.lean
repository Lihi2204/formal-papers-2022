module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v2), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Parameters, Bit Indexing, and Vandermonde Columns for MSR Array Codes

This module develops the foundational indexing, linear-algebraic, and field-parameter
infrastructure for the explicit $(n, k)$-MSR array code construction with subpacketization
$\ell = 2^{n/3}$ (`arXiv:2208.04159v2`).

## Main declarations

* **Binary coordinate indexing and bit-insertion/splitting (`ℓ = 2 ^ w`)**:
  `Papers.arxiv_2208_04159.msrBitAt`, `Papers.arxiv_2208_04159.msrBitAt_ext`,
  `Papers.arxiv_2208_04159.msrBitsEquiv`, `Papers.arxiv_2208_04159.msrInsertBitAt`,
  `Papers.arxiv_2208_04159.msrInsertBitAt_comm`,
  `Papers.arxiv_2208_04159.msrInsertBitAt_comm_dropBitAt`,
  `Papers.arxiv_2208_04159.msrDropBitAt`, `Papers.arxiv_2208_04159.msrSplitEquiv`,
  `Papers.arxiv_2208_04159.msrLsbSplitEquiv`, `Papers.arxiv_2208_04159.msrMsbSplitEquiv`,
  `Papers.arxiv_2208_04159.msrBitPermEquiv`, and
  `Papers.arxiv_2208_04159.msrBitPermEquiv_swap`.
* **Vandermonde column vectors**:
  `Papers.arxiv_2208_04159.vandermondeCol`, `Papers.arxiv_2208_04159.vandermondeCol_inj`,
  `Papers.arxiv_2208_04159.det_of_vandermondeCol`,
  `Papers.arxiv_2208_04159.det_of_vandermondeCol_ne_zero`,
  `Papers.arxiv_2208_04159.linearIndependent_vandermondeCol`, and
  `Papers.arxiv_2208_04159.linearIndependent_vandermondeCol_of_card_le`.
* **Auxiliary field parameters and existence of valid $\lambda_i$**:
  `Papers.arxiv_2208_04159.msrGamma`,
  `Papers.arxiv_2208_04159.msrGamma_denominator_ne_zero`,
  `Papers.arxiv_2208_04159.msrGamma_ne_iff_cross`,
  `Papers.arxiv_2208_04159.exists_injective_msrGamma_ne_of_card_le`,
  `Papers.arxiv_2208_04159.exists_injective_msrGamma_ne`,
  `Papers.arxiv_2208_04159.exists_injective_msrGamma_ne_of_three_dvd`, and
  `Papers.arxiv_2208_04159.exists_injective_msrGamma_ne_of_infinite`.

## Source correspondence

* `main.tex`:
  - , , :
    `Papers.arxiv_2208_04159.msrGamma`, `Papers.arxiv_2208_04159.msrGamma_ne_iff_cross`.
  - : `Papers.arxiv_2208_04159.vandermondeCol`,
    `Papers.arxiv_2208_04159.det_of_vandermondeCol`,
    `Papers.arxiv_2208_04159.linearIndependent_vandermondeCol`.
  - : `Papers.arxiv_2208_04159.exists_injective_msrGamma_ne_of_card_le`,
    `Papers.arxiv_2208_04159.exists_injective_msrGamma_ne`,
    `Papers.arxiv_2208_04159.exists_injective_msrGamma_ne_of_three_dvd`,
    `Papers.arxiv_2208_04159.exists_injective_msrGamma_ne_of_infinite`.
  - `Appendix \ref{permutation}`: `Papers.arxiv_2208_04159.msrBitPermEquiv`,
    `Papers.arxiv_2208_04159.msrBitPermEquiv_swap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open scoped Matrix

/-! ### Bit-indexing and index-splitting infrastructure for `ℓ = 2 ^ w` -/

section BitIndexing

/-- The `i`-th bit in the `w`-bit binary expansion of `a : Fin (2 ^ w)`. -/
def msrBitAt (w : ℕ) (a : Fin (2 ^ w)) (i : Fin w) : Bool :=
  Nat.testBit a.1 i.1

/-- Unfolding identity for `msrBitAt`. -/
theorem msrBitAt_def (w : ℕ) (a : Fin (2 ^ w)) (i : Fin w) :
    msrBitAt w a i = Nat.testBit a.1 i.1 := rfl

/-- Two indices in `Fin (2 ^ w)` coincide if all of their `w` bits agree. -/
theorem msrBitAt_ext {w : ℕ} {a b : Fin (2 ^ w)}
    (h : ∀ i : Fin w, msrBitAt w a i = msrBitAt w b i) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < w
  · exact h ⟨k, hk⟩
  · have hle : w ≤ k := Nat.le_of_not_lt hk
    have ha : a.1 < 2 ^ k := lt_of_lt_of_le a.2 (Nat.pow_le_pow_right (by omega) hle)
    have hb : b.1 < 2 ^ k := lt_of_lt_of_le b.2 (Nat.pow_le_pow_right (by omega) hle)
    rw [Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb]

/-- The binary-weighted sum of `w` Boolean bits is strictly less than `2 ^ w`. -/
theorem msrBitsSum_lt {w : ℕ} (f : Fin w → Bool) :
    ∑ k : Fin w, (f k).toNat * 2 ^ (k : ℕ) < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have hmul : ∑ x : Fin w, (f x.succ).toNat * (2 * 2 ^ (x : ℕ)) =
        2 * ∑ x : Fin w, (f x.succ).toNat * 2 ^ (x : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hmul]
    have h0 : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
    have h1 := ih (fun k ↦ f k.succ)
    omega

/-- Testing bit `i` of a binary-weighted sum of `w` bits recovers `f i`. -/
theorem testBit_msrBitsSum {w : ℕ} (f : Fin w → Bool) (i : Fin w) :
    Nat.testBit (∑ k : Fin w, (f k).toNat * 2 ^ (k : ℕ)) i.1 = f i := by
  induction w with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have hmul : ∑ x : Fin w, (f x.succ).toNat * (2 * 2 ^ (x : ℕ)) =
        2 * ∑ x : Fin w, (f x.succ).toNat * 2 ^ (x : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hmul, Nat.add_comm, ← Nat.bit_val]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Nat.testBit_bit_succ, ih]

/-- Binary representation equivalence between `Fin (2 ^ w)` and `Fin w → Bool`. -/
def msrBitsEquiv (w : ℕ) : Fin (2 ^ w) ≃ (Fin w → Bool) where
  toFun a := msrBitAt w a
  invFun f := ⟨∑ k : Fin w, (f k).toNat * 2 ^ (k : ℕ), msrBitsSum_lt f⟩
  left_inv a := msrBitAt_ext fun i ↦ testBit_msrBitsSum (msrBitAt w a) i
  right_inv f := funext fun i ↦ testBit_msrBitsSum f i

/-- Unfolding identity for `msrBitsEquiv`. -/
theorem msrBitsEquiv_def (w : ℕ) :
    msrBitsEquiv w =
      { toFun := fun a ↦ msrBitAt w a
        invFun := fun f ↦ ⟨∑ k : Fin w, (f k).toNat * 2 ^ (k : ℕ), msrBitsSum_lt f⟩
        left_inv := fun a ↦ msrBitAt_ext fun i ↦ testBit_msrBitsSum (msrBitAt w a) i
        right_inv := fun f ↦ funext fun i ↦ testBit_msrBitsSum f i } := rfl

@[simp, grind =]
theorem msrBitsEquiv_apply (w : ℕ) (a : Fin (2 ^ w)) (i : Fin w) :
    msrBitsEquiv w a i = msrBitAt w a i := rfl

@[simp, grind =]
theorem msrBitsEquiv_symm_apply (w : ℕ) (f : Fin w → Bool) :
    ((msrBitsEquiv w).symm f).1 = ∑ k : Fin w, (f k).toNat * 2 ^ (k : ℕ) := rfl

@[simp, grind =]
theorem msrBitAt_msrBitsEquiv_symm (w : ℕ) (f : Fin w → Bool) (i : Fin w) :
    msrBitAt w ((msrBitsEquiv w).symm f) i = f i :=
  testBit_msrBitsSum f i

/-- Insert bit `v` at position `i : Fin (w + 1)` into the `w`-bit index `b : Fin (2 ^ w)`. -/
def msrInsertBitAt (w : ℕ) (i : Fin (w + 1)) (v : Bool) (b : Fin (2 ^ w)) :
    Fin (2 ^ (w + 1)) :=
  (msrBitsEquiv (w + 1)).symm (Fin.insertNth i v (msrBitsEquiv w b))

/-- Unfolding identity for `msrInsertBitAt`. -/
theorem msrInsertBitAt_def (w : ℕ) (i : Fin (w + 1)) (v : Bool) (b : Fin (2 ^ w)) :
    msrInsertBitAt w i v b =
      (msrBitsEquiv (w + 1)).symm (Fin.insertNth i v (msrBitsEquiv w b)) := rfl

@[simp, grind =]
theorem msrBitAt_msrInsertBitAt_self (w : ℕ) (i : Fin (w + 1)) (v : Bool) (b : Fin (2 ^ w)) :
    msrBitAt (w + 1) (msrInsertBitAt w i v b) i = v := by
  simp [msrInsertBitAt]

@[simp]
theorem msrBitAt_msrInsertBitAt_succAbove (w : ℕ) (i : Fin (w + 1)) (v : Bool)
    (b : Fin (2 ^ w)) (j : Fin w) :
    msrBitAt (w + 1) (msrInsertBitAt w i v b) (i.succAbove j) = msrBitAt w b j := by
  simp [msrInsertBitAt]

/-- For `j < i`, bit `j` of `msrInsertBitAt w i v b` equals bit `j` of `b`. -/
theorem msrBitAt_msrInsertBitAt_of_lt {w : ℕ} {i j : Fin (w + 1)} (h : j < i) (v : Bool)
    (b : Fin (2 ^ w)) :
    msrBitAt (w + 1) (msrInsertBitAt w i v b) j =
      msrBitAt w b (j.castPred (Fin.ne_last_of_lt h)) := by
  have hj : i.succAbove (j.castPred (Fin.ne_last_of_lt h)) = j :=
    Fin.succAbove_castPred_of_lt i j h
  conv_lhs => rw [← hj]
  exact msrBitAt_msrInsertBitAt_succAbove w i v b (j.castPred (Fin.ne_last_of_lt h))

/-- For `i < j`, bit `j` of `msrInsertBitAt w i v b` equals bit `j - 1` of `b`. -/
theorem msrBitAt_msrInsertBitAt_of_gt {w : ℕ} {i j : Fin (w + 1)} (h : i < j) (v : Bool)
    (b : Fin (2 ^ w)) :
    msrBitAt (w + 1) (msrInsertBitAt w i v b) j =
      msrBitAt w b (j.pred (Fin.ne_zero_of_lt h)) := by
  have hj : i.succAbove (j.pred (Fin.ne_zero_of_lt h)) = j :=
    Fin.succAbove_pred_of_lt i j h
  conv_lhs => rw [← hj]
  exact msrBitAt_msrInsertBitAt_succAbove w i v b (j.pred (Fin.ne_zero_of_lt h))

@[simp]
theorem msrInsertBitAt_inj (w : ℕ) (i : Fin (w + 1)) {v₁ v₂ : Bool} {b₁ b₂ : Fin (2 ^ w)} :
    msrInsertBitAt w i v₁ b₁ = msrInsertBitAt w i v₂ b₂ ↔ v₁ = v₂ ∧ b₁ = b₂ := by
  simp [msrInsertBitAt]

/-- `msrInsertBitAt w i` is jointly injective in the inserted bit and the `w`-bit index. -/
theorem msrInsertBitAt_injective2 (w : ℕ) (i : Fin (w + 1)) :
    Function.Injective2 (msrInsertBitAt w i) :=
  fun _ _ _ _ h ↦ (msrInsertBitAt_inj w i).mp h

/-- For fixed position `i` and bit `v`, `msrInsertBitAt w i v` is injective. -/
theorem msrInsertBitAt_injective (w : ℕ) (i : Fin (w + 1)) (v : Bool) :
    Function.Injective (msrInsertBitAt w i v) :=
  (msrInsertBitAt_injective2 w i).right v

/-- Arithmetic value of inserting bit `v` at position `i`: setting `v` adds `v.toNat * 2 ^ i`. -/
theorem val_msrInsertBitAt_eq_false_add (w : ℕ) (i : Fin (w + 1)) (v : Bool) (b : Fin (2 ^ w)) :
    (msrInsertBitAt w i v b).1 = (msrInsertBitAt w i false b).1 + v.toNat * 2 ^ (i : ℕ) := by
  simp only [msrInsertBitAt, msrBitsEquiv_symm_apply]
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Bool.toNat_false, zero_mul,
    zero_add]
  omega

/-- Inserting bit `v` at the least significant position `0` gives `2 * b + v.toNat`. -/
theorem msrInsertBitAt_zero (w : ℕ) (v : Bool) (b : Fin (2 ^ w)) :
    (msrInsertBitAt w 0 v b).1 = 2 * b.1 + v.toNat := by
  simp only [msrInsertBitAt, msrBitsEquiv_symm_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.insertNth_apply_same, Fin.val_zero, pow_zero, mul_one, ← Fin.succAbove_zero,
    Fin.insertNth_apply_succAbove]
  simp only [Fin.succAbove_zero, Fin.val_succ, pow_succ']
  have hmul : ∑ x : Fin w, (msrBitsEquiv w b x).toNat * (2 * 2 ^ (x : ℕ)) =
      2 * ∑ x : Fin w, (msrBitsEquiv w b x).toNat * 2 ^ (x : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hsum : ∑ x : Fin w, (msrBitsEquiv w b x).toNat * 2 ^ (x : ℕ) = b.1 :=
    congrArg Fin.val ((msrBitsEquiv w).symm_apply_apply b)
  rw [hmul, hsum, Nat.add_comm]

/-- Inserting bit `v` at the most significant position `Fin.last w` gives `b + v.toNat * 2 ^ w`. -/
theorem msrInsertBitAt_last (w : ℕ) (v : Bool) (b : Fin (2 ^ w)) :
    (msrInsertBitAt w (Fin.last w) v b).1 = b.1 + v.toNat * 2 ^ w := by
  simp only [msrInsertBitAt, msrBitsEquiv_symm_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.insertNth_apply_same, Fin.val_last]
  have hcast : ∑ x : Fin w,
      (Fin.insertNth (α := fun _ ↦ Bool) (Fin.last w) v (msrBitsEquiv w b) x.castSucc).toNat *
        2 ^ (x.castSucc : ℕ) =
      ∑ x : Fin w, (msrBitsEquiv w b x).toNat * 2 ^ (x : ℕ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Fin.val_castSucc]
    rw [← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]
  have hsum : ∑ x : Fin w, (msrBitsEquiv w b x).toNat * 2 ^ (x : ℕ) = b.1 :=
    congrArg Fin.val ((msrBitsEquiv w).symm_apply_apply b)
  rw [hcast, hsum]

/-- Unconditional commutation of two consecutive bit insertions. -/
theorem msrInsertBitAt_succAbove_predAbove {w : ℕ} (i : Fin (w + 2)) (j : Fin (w + 1))
    (v u : Bool) (c : Fin (2 ^ w)) :
    msrInsertBitAt (w + 1) i v (msrInsertBitAt w j u c) =
      msrInsertBitAt (w + 1) (i.succAbove j) u
        (msrInsertBitAt w (j.predAbove i) v c) := by
  apply msrBitAt_ext
  intro k
  refine Fin.succAboveCases i ?_ (fun k' ↦ ?_) k
  · rw [msrBitAt_msrInsertBitAt_self]
    have hstep := Fin.succAbove_succAbove_predAbove i j
    nth_rw 3 [← hstep]
    rw [msrBitAt_msrInsertBitAt_succAbove, msrBitAt_msrInsertBitAt_self]
  · rw [msrBitAt_msrInsertBitAt_succAbove]
    refine Fin.succAboveCases j ?_ (fun m ↦ ?_) k'
    · rw [msrBitAt_msrInsertBitAt_self, msrBitAt_msrInsertBitAt_self]
    · rw [msrBitAt_msrInsertBitAt_succAbove, ← Fin.succAbove_succAbove_succAbove_predAbove i j m,
        msrBitAt_msrInsertBitAt_succAbove, msrBitAt_msrInsertBitAt_succAbove]

/-- Commutation of two bit insertions at indices `i < j`. -/
theorem msrInsertBitAt_comm {w : ℕ} {i j : Fin (w + 2)} (hij : i < j) (v u : Bool)
    (c : Fin (2 ^ w)) :
    msrInsertBitAt (w + 1) i v (msrInsertBitAt w (j.pred (Fin.ne_zero_of_lt hij)) u c) =
      msrInsertBitAt (w + 1) j u
        (msrInsertBitAt w (i.castPred (Fin.ne_last_of_lt hij)) v c) := by
  have hj_eq : i.succAbove (j.pred (Fin.ne_zero_of_lt hij)) = j :=
    Fin.succAbove_pred_of_lt i j hij
  have hi_eq : (j.pred (Fin.ne_zero_of_lt hij)).predAbove i =
      i.castPred (Fin.ne_last_of_lt hij) :=
    Fin.predAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp [Fin.val_pred]; omega))
  simpa [hj_eq, hi_eq] using
    msrInsertBitAt_succAbove_predAbove i (j.pred (Fin.ne_zero_of_lt hij)) v u c

/-- Drop bit `i` from a `(w + 1)`-bit index `a : Fin (2 ^ (w + 1))`. -/
def msrDropBitAt (w : ℕ) (i : Fin (w + 1)) (a : Fin (2 ^ (w + 1))) : Fin (2 ^ w) :=
  (msrBitsEquiv w).symm (Fin.removeNth i (msrBitsEquiv (w + 1) a))

/-- Unfolding identity for `msrDropBitAt`. -/
theorem msrDropBitAt_def (w : ℕ) (i : Fin (w + 1)) (a : Fin (2 ^ (w + 1))) :
    msrDropBitAt w i a = (msrBitsEquiv w).symm (Fin.removeNth i (msrBitsEquiv (w + 1) a)) := rfl

@[simp, grind =]
theorem msrBitAt_msrDropBitAt (w : ℕ) (i : Fin (w + 1)) (a : Fin (2 ^ (w + 1))) (j : Fin w) :
    msrBitAt w (msrDropBitAt w i a) j = msrBitAt (w + 1) a (i.succAbove j) := by
  simp [msrDropBitAt, Fin.removeNth_apply]

@[simp, grind =]
theorem msrDropBitAt_msrInsertBitAt (w : ℕ) (i : Fin (w + 1)) (v : Bool) (b : Fin (2 ^ w)) :
    msrDropBitAt w i (msrInsertBitAt w i v b) = b := by
  apply msrBitAt_ext
  intro j
  simp

/-- Reinserting the dropped `i`-th bit of `a` at position `i` recovers `a`. -/
theorem msrInsertBitAt_msrDropBitAt (w : ℕ) (i : Fin (w + 1)) (a : Fin (2 ^ (w + 1))) :
    msrInsertBitAt w i (msrBitAt (w + 1) a i) (msrDropBitAt w i a) = a := by
  apply msrBitAt_ext
  intro k
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · simp
  · simp

/-- If bit `i` of `a` equals `v`, reinserting `v` after dropping bit `i` recovers `a`. -/
theorem msrInsertBitAt_msrDropBitAt_of_eq {w : ℕ} {i : Fin (w + 1)} {a : Fin (2 ^ (w + 1))}
    {v : Bool} (h : msrBitAt (w + 1) a i = v) :
    msrInsertBitAt w i v (msrDropBitAt w i a) = a := by
  simpa [h] using msrInsertBitAt_msrDropBitAt w i a

/-- If bit `i` of `a` is `false`, inserting `v` at `i` into `msrDropBitAt w i a` has numeric
value `a.1 + v.toNat * 2 ^ (i : ℕ)`. -/
theorem val_msrInsertBitAt_msrDropBitAt_of_false {w : ℕ} {i : Fin (w + 1)} {a : Fin (2 ^ (w + 1))}
    (h : msrBitAt (w + 1) a i = false) (v : Bool) :
    (msrInsertBitAt w i v (msrDropBitAt w i a)).1 = a.1 + v.toNat * 2 ^ (i : ℕ) := by
  rw [val_msrInsertBitAt_eq_false_add, msrInsertBitAt_msrDropBitAt_of_eq h]

/-- If bit `i` of `a` is `false`, then `a.1 + v.toNat * 2 ^ (i : ℕ) < 2 ^ (w + 1)`. -/
theorem add_two_pow_lt_of_msrBitAt_false {w : ℕ} {i : Fin (w + 1)} {a : Fin (2 ^ (w + 1))}
    (h : msrBitAt (w + 1) a i = false) (v : Bool) :
    a.1 + v.toNat * 2 ^ (i : ℕ) < 2 ^ (w + 1) := by
  rw [← val_msrInsertBitAt_msrDropBitAt_of_false h v]
  exact (msrInsertBitAt w i v (msrDropBitAt w i a)).2

/-- Commutation of bit insertions phrased directly via bit-clearing/dropping for `i < j` and
`b : Fin (2 ^ (w + 1))` with bit `j - 1` equal to `false`. -/
theorem msrInsertBitAt_comm_dropBitAt {w : ℕ} {i j : Fin (w + 2)} (hij : i < j) (v u : Bool)
    (b : Fin (2 ^ (w + 1))) (hb : msrBitAt (w + 1) b (j.pred (Fin.ne_zero_of_lt hij)) = false)
    {h1 : b.1 + u.toNat * 2 ^ (j.1 - 1) < 2 ^ (w + 1)}
    {h2 : (msrInsertBitAt w (i.castPred (Fin.ne_last_of_lt hij)) false
        (msrDropBitAt w (j.pred (Fin.ne_zero_of_lt hij)) b)).1 + v.toNat * 2 ^ i.1 <
      2 ^ (w + 1)} :
    msrInsertBitAt (w + 1) i v ⟨b.1 + u.toNat * 2 ^ (j.1 - 1), h1⟩ =
      msrInsertBitAt (w + 1) j u
        ⟨(msrInsertBitAt w (i.castPred (Fin.ne_last_of_lt hij)) false
            (msrDropBitAt w (j.pred (Fin.ne_zero_of_lt hij)) b)).1 + v.toNat * 2 ^ i.1, h2⟩ := by
  have hL : (⟨b.1 + u.toNat * 2 ^ (j.1 - 1), h1⟩ : Fin (2 ^ (w + 1))) =
      msrInsertBitAt w (j.pred (Fin.ne_zero_of_lt hij)) u
        (msrDropBitAt w (j.pred (Fin.ne_zero_of_lt hij)) b) := by
    apply Fin.ext
    simpa [Fin.val_pred] using (val_msrInsertBitAt_msrDropBitAt_of_false hb u).symm
  have hR : (⟨(msrInsertBitAt w (i.castPred (Fin.ne_last_of_lt hij)) false
        (msrDropBitAt w (j.pred (Fin.ne_zero_of_lt hij)) b)).1 + v.toNat * 2 ^ i.1, h2⟩ :
        Fin (2 ^ (w + 1))) =
      msrInsertBitAt w (i.castPred (Fin.ne_last_of_lt hij)) v
        (msrDropBitAt w (j.pred (Fin.ne_zero_of_lt hij)) b) := by
    apply Fin.ext
    simpa [Fin.coe_castPred] using
      (val_msrInsertBitAt_eq_false_add w (i.castPred (Fin.ne_last_of_lt hij)) v
        (msrDropBitAt w (j.pred (Fin.ne_zero_of_lt hij)) b)).symm
  rw [hL, hR]
  exact msrInsertBitAt_comm hij v u (msrDropBitAt w (j.pred (Fin.ne_zero_of_lt hij)) b)

/-- Dropping bit `0` halves the numeric value of `a`. -/
theorem msrDropBitAt_zero (w : ℕ) (a : Fin (2 ^ (w + 1))) :
    (msrDropBitAt w 0 a).1 = a.1 / 2 := by
  have ha : a.1 = 2 * (msrDropBitAt w 0 a).1 + (msrBitAt (w + 1) a 0).toNat := by
    have h := congrArg Fin.val (msrInsertBitAt_msrDropBitAt w 0 a)
    rw [msrInsertBitAt_zero] at h
    exact h.symm
  have hbit : (msrBitAt (w + 1) a 0).toNat < 2 := by
    cases msrBitAt (w + 1) a 0 <;> decide
  omega

/-- Dropping the most significant bit `Fin.last w` reduces `a` modulo `2 ^ w`. -/
theorem msrDropBitAt_last (w : ℕ) (a : Fin (2 ^ (w + 1))) :
    (msrDropBitAt w (Fin.last w) a).1 = a.1 % 2 ^ w := by
  have ha : a.1 = (msrDropBitAt w (Fin.last w) a).1 +
      (msrBitAt (w + 1) a (Fin.last w)).toNat * 2 ^ w := by
    have h := congrArg Fin.val (msrInsertBitAt_msrDropBitAt w (Fin.last w) a)
    rw [msrInsertBitAt_last] at h
    exact h.symm
  have hlt : (msrDropBitAt w (Fin.last w) a).1 < 2 ^ w := (msrDropBitAt w (Fin.last w) a).2
  rw [ha, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Bit `0` of `a` as a parity decision `decide (a.1 % 2 = 1)`. -/
theorem msrBitAt_zero_eq_decide (w : ℕ) (a : Fin (2 ^ (w + 1))) :
    msrBitAt (w + 1) a 0 = decide (a.1 % 2 = 1) := by
  have ha : a.1 = 2 * (msrDropBitAt w 0 a).1 + (msrBitAt (w + 1) a 0).toNat := by
    have h := congrArg Fin.val (msrInsertBitAt_msrDropBitAt w 0 a)
    rw [msrInsertBitAt_zero] at h
    exact h.symm
  cases h : msrBitAt (w + 1) a 0 <;> simp [ha, h, Nat.add_mod]

/-- Most significant bit `Fin.last w` of `a` as the threshold decision `decide (2 ^ w ≤ a.1)`. -/
theorem msrBitAt_last_eq_decide (w : ℕ) (a : Fin (2 ^ (w + 1))) :
    msrBitAt (w + 1) a (Fin.last w) = decide (2 ^ w ≤ a.1) := by
  have ha : a.1 = (msrDropBitAt w (Fin.last w) a).1 +
      (msrBitAt (w + 1) a (Fin.last w)).toNat * 2 ^ w := by
    have h := congrArg Fin.val (msrInsertBitAt_msrDropBitAt w (Fin.last w) a)
    rw [msrInsertBitAt_last] at h
    exact h.symm
  have hlt : (msrDropBitAt w (Fin.last w) a).1 < 2 ^ w := (msrDropBitAt w (Fin.last w) a).2
  cases h : msrBitAt (w + 1) a (Fin.last w)
  · simp only [h, Bool.toNat_false, zero_mul, add_zero] at ha
    have hnot : ¬ (2 ^ w ≤ a.1) := by omega
    simp [hnot]
  · simp only [h, Bool.toNat_true, one_mul] at ha
    have hle : 2 ^ w ≤ a.1 := by omega
    simp [hle]

/-- Equivalence splitting `Fin (2 ^ (w + 1))` at bit `i` into `Fin (2 ^ w) × Bool`. -/
def msrSplitEquiv (w : ℕ) (i : Fin (w + 1)) : Fin (2 ^ (w + 1)) ≃ Fin (2 ^ w) × Bool where
  toFun a := (msrDropBitAt w i a, msrBitAt (w + 1) a i)
  invFun p := msrInsertBitAt w i p.2 p.1
  left_inv a := msrInsertBitAt_msrDropBitAt w i a
  right_inv p := Prod.ext (msrDropBitAt_msrInsertBitAt w i p.2 p.1)
    (msrBitAt_msrInsertBitAt_self w i p.2 p.1)

/-- Unfolding identity for `msrSplitEquiv`. -/
theorem msrSplitEquiv_def (w : ℕ) (i : Fin (w + 1)) :
    msrSplitEquiv w i =
      { toFun := fun a ↦ (msrDropBitAt w i a, msrBitAt (w + 1) a i)
        invFun := fun p ↦ msrInsertBitAt w i p.2 p.1
        left_inv := fun a ↦ msrInsertBitAt_msrDropBitAt w i a
        right_inv := fun p ↦ Prod.ext (msrDropBitAt_msrInsertBitAt w i p.2 p.1)
          (msrBitAt_msrInsertBitAt_self w i p.2 p.1) } := rfl

@[simp, grind =]
theorem msrSplitEquiv_apply (w : ℕ) (i : Fin (w + 1)) (a : Fin (2 ^ (w + 1))) :
    msrSplitEquiv w i a = (msrDropBitAt w i a, msrBitAt (w + 1) a i) := rfl

@[simp, grind =]
theorem msrSplitEquiv_symm_apply (w : ℕ) (i : Fin (w + 1)) (p : Fin (2 ^ w) × Bool) :
    (msrSplitEquiv w i).symm p = msrInsertBitAt w i p.2 p.1 := rfl

/-- Splitting `Fin (2 ^ (w + 1))` at the least significant bit `0`. -/
def msrLsbSplitEquiv (w : ℕ) : Fin (2 ^ (w + 1)) ≃ Fin (2 ^ w) × Bool :=
  msrSplitEquiv w 0

/-- Unfolding identity for `msrLsbSplitEquiv`. -/
theorem msrLsbSplitEquiv_def (w : ℕ) :
    msrLsbSplitEquiv w = msrSplitEquiv w 0 := rfl

@[simp, grind =]
theorem msrLsbSplitEquiv_apply (w : ℕ) (x : Fin (2 ^ (w + 1))) :
    msrLsbSplitEquiv w x =
      (⟨x.1 / 2, Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ'] using x.2)⟩,
        decide (x.1 % 2 = 1)) := by
  ext
  · simp [msrLsbSplitEquiv, msrDropBitAt_zero]
  · simp [msrLsbSplitEquiv, msrBitAt_zero_eq_decide]

@[simp, grind =]
theorem msrLsbSplitEquiv_symm_apply (w : ℕ) (p : Fin (2 ^ w) × Bool) :
    ((msrLsbSplitEquiv w).symm p).1 = 2 * p.1.1 + p.2.toNat := by
  simpa [msrLsbSplitEquiv] using msrInsertBitAt_zero w p.2 p.1

/-- Inverse of `msrLsbSplitEquiv` expressed directly via `msrInsertBitAt`. -/
theorem msrLsbSplitEquiv_symm_eq (w : ℕ) (a : Fin (2 ^ w)) (v : Bool) :
    (msrLsbSplitEquiv w).symm (a, v) = msrInsertBitAt w 0 v a := rfl

/-- Splitting `Fin (2 ^ (w + 1))` at the most significant bit `Fin.last w`. -/
def msrMsbSplitEquiv (w : ℕ) : Fin (2 ^ (w + 1)) ≃ Fin (2 ^ w) × Bool :=
  msrSplitEquiv w (Fin.last w)

/-- Unfolding identity for `msrMsbSplitEquiv`. -/
theorem msrMsbSplitEquiv_def (w : ℕ) :
    msrMsbSplitEquiv w = msrSplitEquiv w (Fin.last w) := rfl

@[simp, grind =]
theorem msrMsbSplitEquiv_apply (w : ℕ) (x : Fin (2 ^ (w + 1))) :
    msrMsbSplitEquiv w x =
      (⟨x.1 % 2 ^ w, Nat.mod_lt x.1 (Nat.two_pow_pos w)⟩, decide (2 ^ w ≤ x.1)) := by
  ext
  · simp [msrMsbSplitEquiv, msrDropBitAt_last]
  · simp [msrMsbSplitEquiv, msrBitAt_last_eq_decide]

@[simp, grind =]
theorem msrMsbSplitEquiv_symm_apply (w : ℕ) (p : Fin (2 ^ w) × Bool) :
    ((msrMsbSplitEquiv w).symm p).1 = p.1.1 + p.2.toNat * 2 ^ w := by
  simpa [msrMsbSplitEquiv] using msrInsertBitAt_last w p.2 p.1

/-- Inverse of `msrMsbSplitEquiv` expressed directly via `msrInsertBitAt`. -/
theorem msrMsbSplitEquiv_symm_eq (w : ℕ) (a : Fin (2 ^ w)) (v : Bool) :
    (msrMsbSplitEquiv w).symm (a, v) = msrInsertBitAt w (Fin.last w) v a := rfl

/-- Bit-coordinate permutation equivalence on `Fin (2 ^ w)` induced by `σ : Equiv.Perm (Fin w)`. -/
def msrBitPermEquiv {w : ℕ} (σ : Equiv.Perm (Fin w)) : Fin (2 ^ w) ≃ Fin (2 ^ w) where
  toFun a := (msrBitsEquiv w).symm (fun i ↦ msrBitAt w a (σ i))
  invFun a := (msrBitsEquiv w).symm (fun i ↦ msrBitAt w a (σ.symm i))
  left_inv a := msrBitAt_ext fun i ↦ by simp
  right_inv a := msrBitAt_ext fun i ↦ by simp

/-- Unfolding identity for `msrBitPermEquiv`. -/
theorem msrBitPermEquiv_def {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    msrBitPermEquiv σ =
      { toFun := fun a ↦ (msrBitsEquiv w).symm (fun i ↦ msrBitAt w a (σ i))
        invFun := fun a ↦ (msrBitsEquiv w).symm (fun i ↦ msrBitAt w a (σ.symm i))
        left_inv := fun a ↦ msrBitAt_ext fun i ↦ by simp
        right_inv := fun a ↦ msrBitAt_ext fun i ↦ by simp } := rfl

@[simp, grind =]
theorem msrBitAt_msrBitPermEquiv {w : ℕ} (σ : Equiv.Perm (Fin w)) (a : Fin (2 ^ w)) (i : Fin w) :
    msrBitAt w (msrBitPermEquiv σ a) i = msrBitAt w a (σ i) := by
  simp [msrBitPermEquiv]

@[simp]
theorem msrBitPermEquiv_symm {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    (msrBitPermEquiv σ).symm = msrBitPermEquiv σ.symm := rfl

@[simp]
theorem msrBitPermEquiv_refl (w : ℕ) :
    msrBitPermEquiv (Equiv.refl (Fin w)) = Equiv.refl (Fin (2 ^ w)) := by
  refine Equiv.ext fun a ↦ msrBitAt_ext fun i ↦ by simp

/-- Composition of bit permutations corresponds to permutation multiplication. -/
theorem msrBitPermEquiv_trans {w : ℕ} (σ τ : Equiv.Perm (Fin w)) :
    (msrBitPermEquiv σ).trans (msrBitPermEquiv τ) = msrBitPermEquiv (σ * τ) := by
  refine Equiv.ext fun a ↦ msrBitAt_ext fun i ↦ by simp [Equiv.Perm.mul_apply]

/-- Bit action of the swap permutation `msrBitPermEquiv (Equiv.swap i j)`. -/
theorem msrBitPermEquiv_swap {w : ℕ} (i j : Fin w) (a : Fin (2 ^ w)) (s : Fin w) :
    msrBitAt w (msrBitPermEquiv (Equiv.swap i j) a) s =
      if s = i then msrBitAt w a j else if s = j then msrBitAt w a i else msrBitAt w a s := by
  rw [msrBitAt_msrBitPermEquiv, Equiv.swap_apply_def]
  split_ifs <;> rfl

/-- Bit `i` of `msrBitPermEquiv (Equiv.swap i j) a` equals bit `j` of `a`. -/
theorem msrBitAt_msrBitPermEquiv_swap_left {w : ℕ} (i j : Fin w) (a : Fin (2 ^ w)) :
    msrBitAt w (msrBitPermEquiv (Equiv.swap i j) a) i = msrBitAt w a j := by
  simp

/-- Bit `j` of `msrBitPermEquiv (Equiv.swap i j) a` equals bit `i` of `a`. -/
theorem msrBitAt_msrBitPermEquiv_swap_right {w : ℕ} (i j : Fin w) (a : Fin (2 ^ w)) :
    msrBitAt w (msrBitPermEquiv (Equiv.swap i j) a) j = msrBitAt w a i := by
  simp

/-- Bits away from `i` and `j` are fixed by `msrBitPermEquiv (Equiv.swap i j)`. -/
theorem msrBitAt_msrBitPermEquiv_swap_of_ne {w : ℕ} {i j s : Fin w} (hsi : s ≠ i) (hsj : s ≠ j)
    (a : Fin (2 ^ w)) :
    msrBitAt w (msrBitPermEquiv (Equiv.swap i j) a) s = msrBitAt w a s := by
  simp [Equiv.swap_apply_of_ne_of_ne hsi hsj]

/-- Swapping two bit positions twice returns the original index. -/
theorem msrBitPermEquiv_swap_involutive {w : ℕ} (i j : Fin w) (a : Fin (2 ^ w)) :
    msrBitPermEquiv (Equiv.swap i j) (msrBitPermEquiv (Equiv.swap i j) a) = a := by
  apply msrBitAt_ext
  intro s
  simp

end BitIndexing

/-! ### Vandermonde column vectors -/

section VandermondeColumns

/-- Length-`r` Vandermonde column vector `(1, x, x^2, ..., x^{r-1})` over a semiring `F`. -/
def vandermondeCol {F : Type*} [Semiring F] (r : ℕ) (x : F) : Fin r → F :=
  fun k ↦ x ^ (k : ℕ)

/-- Unfolding identity for `vandermondeCol`. -/
theorem vandermondeCol_def {F : Type*} [Semiring F] (r : ℕ) (x : F) :
    vandermondeCol r x = fun k : Fin r ↦ x ^ (k : ℕ) := rfl

@[simp, grind =]
theorem vandermondeCol_apply {F : Type*} [Semiring F] (r : ℕ) (x : F) (k : Fin r) :
    vandermondeCol r x k = x ^ (k : ℕ) := rfl

/-- The `0`-th coordinate of a nonempty Vandermonde column vector is `1`. -/
theorem vandermondeCol_zero {F : Type*} [Semiring F] (r : ℕ) (x : F) :
    vandermondeCol (r + 1) x 0 = 1 := by
  simp

/-- Truncating the top coordinate of `vandermondeCol (r + 1) x` yields `vandermondeCol r x`. -/
theorem vandermondeCol_castSucc {F : Type*} [Semiring F] (r : ℕ) (x : F) (k : Fin r) :
    vandermondeCol (r + 1) x k.castSucc = vandermondeCol r x k := by
  simp

/-- Shifting `vandermondeCol (r + 1) x` by one index multiplies `vandermondeCol r x` by `x`. -/
theorem vandermondeCol_succ {F : Type*} [Semiring F] (r : ℕ) (x : F) (k : Fin r) :
    vandermondeCol (r + 1) x k.succ = x * vandermondeCol r x k := by
  simp [pow_succ']

/-- For `2 ≤ r`, `vandermondeCol r` is injective via coordinate `1`. -/
theorem vandermondeCol_inj {F : Type*} [Semiring F] {r : ℕ} (hr : 2 ≤ r) :
    Function.Injective (vandermondeCol (F := F) r) := by
  intro x y hxy
  simpa using congrFun hxy ⟨1, by omega⟩

/-- Assembling `k` Vandermonde columns gives the transpose of `Matrix.vandermonde x`. -/
theorem of_vandermondeCol_eq_vandermonde_transpose {R : Type*} [CommRing R] {k : ℕ}
    (x : Fin k → R) :
    Matrix.of (fun r j ↦ vandermondeCol k (x j) r) = (Matrix.vandermonde x)ᵀ := by
  ext r j
  simp

/-- Determinant of a square matrix of Vandermonde column vectors. -/
theorem det_of_vandermondeCol {R : Type*} [CommRing R] {k : ℕ} (x : Fin k → R) :
    (Matrix.of (fun r j ↦ vandermondeCol k (x j) r)).det =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [of_vandermondeCol_eq_vandermonde_transpose, Matrix.det_transpose, Matrix.det_vandermonde]

/-- A square matrix of Vandermonde columns over an integral domain has nonzero determinant
if and only if the evaluation points are injective. -/
theorem det_of_vandermondeCol_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    {x : Fin k → R} :
    (Matrix.of (fun r j ↦ vandermondeCol k (x j) r)).det ≠ 0 ↔ Function.Injective x := by
  rw [of_vandermondeCol_eq_vandermonde_transpose, Matrix.det_transpose,
    Matrix.det_vandermonde_ne_zero_iff]

/-- A square matrix of Vandermonde columns at injective points over an integral domain has
nonzero determinant. -/
theorem det_of_vandermondeCol_ne_zero {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    {x : Fin k → R} (hx : Function.Injective x) :
    (Matrix.of (fun r j ↦ vandermondeCol k (x j) r)).det ≠ 0 :=
  det_of_vandermondeCol_ne_zero_iff.mpr hx

/-- Any `m ≤ r` Vandermonde column vectors of length `r` at injective evaluation points over an
integral domain are linearly independent. -/
theorem linearIndependent_vandermondeCol {R : Type*} [CommRing R] [IsDomain R] {m r : ℕ}
    (hmr : m ≤ r) {α : Fin m → R} (hα : Function.Injective α) :
    LinearIndependent R (fun j : Fin m ↦ vandermondeCol r (α j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (Matrix.of (fun i j : Fin m ↦ vandermondeCol m (α j) i)) *ᵥ c = 0 := by
    ext i
    have hi := congrFun hc (Fin.castLE hmr i)
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      hi
  have hdet := det_of_vandermondeCol_ne_zero hα
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)

/-- Finite-index form of `linearIndependent_vandermondeCol` when `Fintype.card ι ≤ r`. -/
theorem linearIndependent_vandermondeCol_of_card_le {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] {r : ℕ} (hι : Fintype.card ι ≤ r) {α : ι → R} (hα : Function.Injective α) :
    LinearIndependent R (fun j : ι ↦ vandermondeCol r (α j)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hli := linearIndependent_vandermondeCol hι (hα.comp e.injective)
  exact (linearIndependent_equiv e).mp hli

end VandermondeColumns

/-! ### Auxiliary parameters `γ` and existence of valid field elements -/

section Parameters

/-- Auxiliary scalar parameter `γ_{6i+1+b}` associated to `lam : Fin (6 * m) → F`, group
`i : Fin m`, and choice `b : Bool`. -/
def msrGamma {F : Type*} [Field F] {m : ℕ} (lam : Fin (6 * m) → F) (i : Fin m) (b : Bool) : F :=
  -((lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
        lam ⟨6 * i.1 + 3, by omega⟩) *
      (lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
        lam ⟨6 * i.1 + 5, by omega⟩)) /
    ((lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
        lam ⟨6 * i.1, by omega⟩) *
      (lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
        lam ⟨6 * i.1 + 4, by omega⟩))

/-- Unfolding identity for `msrGamma`. -/
theorem msrGamma_def {F : Type*} [Field F] {m : ℕ} (lam : Fin (6 * m) → F) (i : Fin m)
    (b : Bool) :
    msrGamma lam i b =
      -((lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
            lam ⟨6 * i.1 + 3, by omega⟩) *
          (lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
            lam ⟨6 * i.1 + 5, by omega⟩)) /
        ((lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
            lam ⟨6 * i.1, by omega⟩) *
          (lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
            lam ⟨6 * i.1 + 4, by omega⟩)) := rfl

/-- Explicit formula for `msrGamma lam i false` (`γ_{6i+1}`). -/
theorem msrGamma_false {F : Type*} [Field F] {m : ℕ} (lam : Fin (6 * m) → F) (i : Fin m) :
    msrGamma lam i false =
      -((lam ⟨6 * i.1 + 1, by omega⟩ - lam ⟨6 * i.1 + 3, by omega⟩) *
          (lam ⟨6 * i.1 + 1, by omega⟩ - lam ⟨6 * i.1 + 5, by omega⟩)) /
        ((lam ⟨6 * i.1 + 1, by omega⟩ - lam ⟨6 * i.1, by omega⟩) *
          (lam ⟨6 * i.1 + 1, by omega⟩ - lam ⟨6 * i.1 + 4, by omega⟩)) := rfl

/-- Explicit formula for `msrGamma lam i true` (`γ_{6i+2}`). -/
theorem msrGamma_true {F : Type*} [Field F] {m : ℕ} (lam : Fin (6 * m) → F) (i : Fin m) :
    msrGamma lam i true =
      -((lam ⟨6 * i.1 + 2, by omega⟩ - lam ⟨6 * i.1 + 3, by omega⟩) *
          (lam ⟨6 * i.1 + 2, by omega⟩ - lam ⟨6 * i.1 + 5, by omega⟩)) /
        ((lam ⟨6 * i.1 + 2, by omega⟩ - lam ⟨6 * i.1, by omega⟩) *
          (lam ⟨6 * i.1 + 2, by omega⟩ - lam ⟨6 * i.1 + 4, by omega⟩)) := rfl

/-- When `lam` is injective, the denominator defining `msrGamma lam i b` is nonzero. -/
theorem msrGamma_denominator_ne_zero {F : Type*} [Field F] {m : ℕ} {lam : Fin (6 * m) → F}
    (hlam : Function.Injective lam) (i : Fin m) (b : Bool) :
    (lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ - lam ⟨6 * i.1, by omega⟩) *
      (lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
        lam ⟨6 * i.1 + 4, by omega⟩) ≠
      0 := by
  have h0 : (⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ : Fin (6 * m)) ≠
      ⟨6 * i.1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    cases b <;> simp only [Bool.toNat_false, add_zero, Bool.toNat_true] at hv <;> omega
  have h4 : (⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ : Fin (6 * m)) ≠
      ⟨6 * i.1 + 4, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    cases b <;> simp only [Bool.toNat_false, add_zero, Bool.toNat_true] at hv <;> omega
  exact mul_ne_zero (sub_ne_zero.mpr (hlam.ne h0)) (sub_ne_zero.mpr (hlam.ne h4))

/-- When `lam` is injective, `msrGamma lam i b` is nonzero. -/
theorem msrGamma_ne_zero {F : Type*} [Field F] {m : ℕ} {lam : Fin (6 * m) → F}
    (hlam : Function.Injective lam) (i : Fin m) (b : Bool) :
    msrGamma lam i b ≠ 0 := by
  have h3 : (⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ : Fin (6 * m)) ≠
      ⟨6 * i.1 + 3, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    cases b <;> simp only [Bool.toNat_false, add_zero, Bool.toNat_true] at hv <;> omega
  have h5 : (⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ : Fin (6 * m)) ≠
      ⟨6 * i.1 + 5, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    cases b <;> simp only [Bool.toNat_false, add_zero, Bool.toNat_true] at hv <;> omega
  have hnum : -((lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
      lam ⟨6 * i.1 + 3, by omega⟩) *
      (lam ⟨6 * i.1 + 1 + b.toNat, by cases b <;> simp <;> omega⟩ -
        lam ⟨6 * i.1 + 5, by omega⟩)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr (hlam.ne h3)) (sub_ne_zero.mpr (hlam.ne h5)))
  rw [msrGamma_def]
  exact div_ne_zero hnum (msrGamma_denominator_ne_zero hlam i b)

/-- Cleared-denominator characterization of `msrGamma lam i false ≠ msrGamma lam i true` when
`lam` is injective. -/
theorem msrGamma_ne_iff_cross {F : Type*} [Field F] {m : ℕ} {lam : Fin (6 * m) → F}
    (hlam : Function.Injective lam) (i : Fin m) :
    msrGamma lam i false ≠ msrGamma lam i true ↔
      (lam ⟨6 * i.1 + 1, by omega⟩ - lam ⟨6 * i.1 + 3, by omega⟩) *
          (lam ⟨6 * i.1 + 1, by omega⟩ - lam ⟨6 * i.1 + 5, by omega⟩) *
          ((lam ⟨6 * i.1 + 2, by omega⟩ - lam ⟨6 * i.1, by omega⟩) *
            (lam ⟨6 * i.1 + 2, by omega⟩ - lam ⟨6 * i.1 + 4, by omega⟩)) ≠
        (lam ⟨6 * i.1 + 2, by omega⟩ - lam ⟨6 * i.1 + 3, by omega⟩) *
          (lam ⟨6 * i.1 + 2, by omega⟩ - lam ⟨6 * i.1 + 5, by omega⟩) *
          ((lam ⟨6 * i.1 + 1, by omega⟩ - lam ⟨6 * i.1, by omega⟩) *
            (lam ⟨6 * i.1 + 1, by omega⟩ - lam ⟨6 * i.1 + 4, by omega⟩)) := by
  have hd1 := msrGamma_denominator_ne_zero hlam i false
  have hd2 := msrGamma_denominator_ne_zero hlam i true
  simp only [Bool.toNat_false, add_zero, Bool.toNat_true] at hd1 hd2
  rw [msrGamma_false, msrGamma_true, ne_eq, neg_div, neg_div, neg_inj, div_eq_div_iff hd1 hd2,
    ← ne_eq]

private lemma exists_six_tuple_in_finset {F : Type*} [Field F] {T : Finset F} (hT : 7 ≤ T.card) :
    ∃ a : Fin 6 → F,
      (∀ k, a k ∈ T) ∧ Function.Injective a ∧
        (a 1 - a 3) * (a 1 - a 5) * ((a 2 - a 0) * (a 2 - a 4)) ≠
          (a 2 - a 3) * (a 2 - a 5) * ((a 1 - a 0) * (a 1 - a 4)) := by
  classical
  have hT0 : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0⟩ := hT0
  let T1 := T.erase a0
  have hT1c : 6 ≤ T1.card := by
    have := Finset.card_erase_add_one ha0
    dsimp [T1]
    omega
  obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
  let T2 := T1.erase a1
  have hT2c : 5 ≤ T2.card := by
    have := Finset.card_erase_add_one ha1
    dsimp [T2]
    omega
  obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (by omega : 0 < T2.card)
  let T3 := T2.erase a2
  have hT3c : 4 ≤ T3.card := by
    have := Finset.card_erase_add_one ha2
    dsimp [T3]
    omega
  obtain ⟨a3, ha3⟩ := Finset.card_pos.mp (by omega : 0 < T3.card)
  let T4 := T3.erase a3
  have hT4c : 3 ≤ T4.card := by
    have := Finset.card_erase_add_one ha3
    dsimp [T4]
    omega
  obtain ⟨a4, ha4⟩ := Finset.card_pos.mp (by omega : 0 < T4.card)
  let T5 := T4.erase a4
  have hT5c : 1 < T5.card := by
    have := Finset.card_erase_add_one ha4
    dsimp [T5]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hT5c
  have hmem1 : a1 ≠ a0 ∧ a1 ∈ T := Finset.mem_erase.mp ha1
  have hmem2 : a2 ≠ a1 ∧ a2 ∈ T1 := Finset.mem_erase.mp ha2
  have hmem3 : a3 ≠ a2 ∧ a3 ∈ T2 := Finset.mem_erase.mp ha3
  have hmem4 : a4 ≠ a3 ∧ a4 ∈ T3 := Finset.mem_erase.mp ha4
  have ha2_T : a2 ≠ a0 ∧ a2 ∈ T := Finset.mem_erase.mp hmem2.2
  have ha3_T1 : a3 ≠ a1 ∧ a3 ∈ T1 := Finset.mem_erase.mp hmem3.2
  have ha3_T : a3 ≠ a0 ∧ a3 ∈ T := Finset.mem_erase.mp ha3_T1.2
  have ha4_T2 : a4 ≠ a2 ∧ a4 ∈ T2 := Finset.mem_erase.mp hmem4.2
  have ha4_T1 : a4 ≠ a1 ∧ a4 ∈ T1 := Finset.mem_erase.mp ha4_T2.2
  have ha4_T : a4 ≠ a0 ∧ a4 ∈ T := Finset.mem_erase.mp ha4_T1.2
  have hmem5x : ∀ z ∈ T5, z ∈ T ∧ z ≠ a0 ∧ z ≠ a1 ∧ z ≠ a2 ∧ z ≠ a3 ∧ z ≠ a4 := by
    intro z hz
    obtain ⟨hza4, hz4⟩ := Finset.mem_erase.mp hz
    obtain ⟨hza3, hz3⟩ := Finset.mem_erase.mp hz4
    obtain ⟨hza2, hz2⟩ := Finset.mem_erase.mp hz3
    obtain ⟨hza1, hz1⟩ := Finset.mem_erase.mp hz2
    obtain ⟨hza0, hz0⟩ := Finset.mem_erase.mp hz1
    exact ⟨hz0, hza0, hza1, hza2, hza3, hza4⟩
  let A : F := (a1 - a3) * (a2 - a0) * (a2 - a4)
  let B : F := (a2 - a3) * (a1 - a0) * (a1 - a4)
  have hA_ne : A ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact sub_ne_zero.mpr ha3_T1.1.symm
    · exact sub_ne_zero.mpr ha2_T.1
    · exact sub_ne_zero.mpr ha4_T2.1.symm
  have hcross_eq : ∀ z : F,
      (a1 - a3) * (a1 - z) * ((a2 - a0) * (a2 - a4)) =
        (a2 - a3) * (a2 - z) * ((a1 - a0) * (a1 - a4)) ↔
      (B - A) * z = B * a2 - A * a1 := by
    intro z
    have hdiff : (a1 - a3) * (a1 - z) * ((a2 - a0) * (a2 - a4)) -
        (a2 - a3) * (a2 - z) * ((a1 - a0) * (a1 - a4)) =
        (B - A) * z - (B * a2 - A * a1) := by
      dsimp [A, B]
      ring
    rw [← sub_eq_zero, hdiff, sub_eq_zero]
  have ha5 : ∃ a5 ∈ T5,
      (a1 - a3) * (a1 - a5) * ((a2 - a0) * (a2 - a4)) ≠
        (a2 - a3) * (a2 - a5) * ((a1 - a0) * (a1 - a4)) := by
    by_cases hBA : B = A
    · refine ⟨x, hx, ?_⟩
      rw [ne_eq, hcross_eq x, hBA, sub_self, zero_mul]
      have hne : A * a2 - A * a1 ≠ 0 := by
        rw [← mul_sub]
        exact mul_ne_zero hA_ne (sub_ne_zero.mpr hmem2.1)
      exact hne.symm
    · have hBA' : B - A ≠ 0 := sub_ne_zero.mpr hBA
      by_cases hx_bad : (B - A) * x = B * a2 - A * a1
      · refine ⟨y, hy, ?_⟩
        rw [ne_eq, hcross_eq y]
        intro hy_bad
        exact hxy (mul_left_cancel₀ hBA' (hx_bad.trans hy_bad.symm))
      · refine ⟨x, hx, ?_⟩
        rw [ne_eq, hcross_eq x]
        exact hx_bad
  obtain ⟨a5, ha5_mem, ha5_cross⟩ := ha5
  obtain ⟨ha5_T, ha5_0, ha5_1, ha5_2, ha5_3, ha5_4⟩ := hmem5x a5 ha5_mem
  have hnd : ([a0, a1, a2, a3, a4, a5] : List F).Nodup := by
    simp [hmem1.1.symm, hmem2.1.symm, hmem3.1.symm, hmem4.1.symm, ha2_T.1.symm, ha3_T1.1.symm,
      ha3_T.1.symm, ha4_T2.1.symm, ha4_T1.1.symm, ha4_T.1.symm, ha5_0.symm, ha5_1.symm,
      ha5_2.symm, ha5_3.symm, ha5_4.symm]
  have ha_eq : ∀ k : Fin 6,
      ![a0, a1, a2, a3, a4, a5] k = ([a0, a1, a2, a3, a4, a5] : List F)[k.1] := fun k ↦ by
    fin_cases k <;> rfl
  refine ⟨![a0, a1, a2, a3, a4, a5], ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [ha0, hmem1.2, ha2_T.2, ha3_T.2, ha4_T.2, ha5_T]
  · intro j₁ j₂ hj
    rw [ha_eq j₁, ha_eq j₂, List.Nodup.getElem_inj_iff hnd] at hj
    exact Fin.ext hj
  · simpa using ha5_cross

/-- From any finset `S` of cardinality at least `6 * m + 1` in a field `F`, there exists an
injective family `lam : Fin (6 * m) → F` landing in `S` such that `γ_{6i+1} ≠ γ_{6i+2}` for all
`i : Fin m`. -/
theorem exists_injective_msrGamma_ne_of_card_le {F : Type*} [Field F] {m : ℕ} {S : Finset F}
    (hS : 6 * m + 1 ≤ S.card) :
    ∃ lam : Fin (6 * m) → F,
      (∀ j, lam j ∈ S) ∧ Function.Injective lam ∧
        ∀ i : Fin m, msrGamma lam i false ≠ msrGamma lam i true := by
  classical
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨lam, hlam_mem, hlam_inj, hlam_gamma⟩ := ih (by omega)
    let img := Finset.univ.image lam
    have himg_sub : img ⊆ S := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact hlam_mem j
    have himg_card : img.card = 6 * m := by
      rw [Finset.card_image_of_injective Finset.univ hlam_inj, Finset.card_univ, Fintype.card_fin]
    let T := S \ img
    have hT_card : 7 ≤ T.card := by
      rw [Finset.card_sdiff_of_subset himg_sub, himg_card]
      omega
    obtain ⟨a, ha_mem, ha_inj, ha_cross⟩ := exists_six_tuple_in_finset hT_card
    let lam' : Fin (6 * (m + 1)) → F := fun j ↦
      if h : j.1 < 6 * m then lam ⟨j.1, h⟩ else a ⟨j.1 - 6 * m, by omega⟩
    have hlam'_mem : ∀ j, lam' j ∈ S := by
      intro j
      dsimp [lam']
      split_ifs with h
      · exact hlam_mem ⟨j.1, h⟩
      · exact (Finset.mem_sdiff.mp (ha_mem ⟨j.1 - 6 * m, by omega⟩)).1
    have hlam'_inj : Function.Injective lam' := by
      intro j₁ j₂ hj
      dsimp [lam'] at hj
      by_cases h1 : j₁.1 < 6 * m <;> by_cases h2 : j₂.1 < 6 * m
      · simp only [h1, ↓reduceDIte, h2] at hj
        exact Fin.ext (congrArg (Fin.val (n := 6 * m)) (hlam_inj hj))
      · simp only [h1, ↓reduceDIte, h2] at hj
        exfalso
        have ha_sdiff := Finset.mem_sdiff.mp (ha_mem ⟨j₂.1 - 6 * m, by omega⟩)
        exact ha_sdiff.2
          (hj ▸ Finset.mem_image_of_mem lam (Finset.mem_univ (⟨j₁.1, h1⟩ : Fin (6 * m))))
      · simp only [h1, ↓reduceDIte, h2] at hj
        exfalso
        have ha_sdiff := Finset.mem_sdiff.mp (ha_mem ⟨j₁.1 - 6 * m, by omega⟩)
        exact ha_sdiff.2
          (hj.symm ▸ Finset.mem_image_of_mem lam (Finset.mem_univ (⟨j₂.1, h2⟩ : Fin (6 * m))))
      · simp only [h1, ↓reduceDIte, h2] at hj
        have hv := congrArg (Fin.val (n := 6)) (ha_inj hj)
        exact Fin.ext (by simp at hv; omega)
    refine ⟨lam', hlam'_mem, hlam'_inj, ?_⟩
    intro i
    rw [msrGamma_ne_iff_cross hlam'_inj i]
    by_cases hi : i.1 < m
    · have h0 : lam' ⟨6 * i.1, by omega⟩ = lam ⟨6 * i.1, by omega⟩ := by
        simp [lam', show 6 * i.1 < 6 * m by omega]
      have h1 : lam' ⟨6 * i.1 + 1, by omega⟩ = lam ⟨6 * i.1 + 1, by omega⟩ := by
        simp [lam', show 6 * i.1 + 1 < 6 * m by omega]
      have h2 : lam' ⟨6 * i.1 + 2, by omega⟩ = lam ⟨6 * i.1 + 2, by omega⟩ := by
        simp [lam', show 6 * i.1 + 2 < 6 * m by omega]
      have h3 : lam' ⟨6 * i.1 + 3, by omega⟩ = lam ⟨6 * i.1 + 3, by omega⟩ := by
        simp [lam', show 6 * i.1 + 3 < 6 * m by omega]
      have h4 : lam' ⟨6 * i.1 + 4, by omega⟩ = lam ⟨6 * i.1 + 4, by omega⟩ := by
        simp [lam', show 6 * i.1 + 4 < 6 * m by omega]
      have h5 : lam' ⟨6 * i.1 + 5, by omega⟩ = lam ⟨6 * i.1 + 5, by omega⟩ := by
        simp [lam', show 6 * i.1 + 5 < 6 * m by omega]
      rw [h0, h1, h2, h3, h4, h5]
      exact (msrGamma_ne_iff_cross hlam_inj ⟨i.1, hi⟩).mp (hlam_gamma ⟨i.1, hi⟩)
    · have him : i.1 = m := by omega
      have h0 : lam' ⟨6 * i.1, by omega⟩ = a 0 := by
        simp [lam', him]
      have h1 : lam' ⟨6 * i.1 + 1, by omega⟩ = a 1 := by
        simp [lam', him]
      have h2 : lam' ⟨6 * i.1 + 2, by omega⟩ = a 2 := by
        simp [lam', him]
      have h3 : lam' ⟨6 * i.1 + 3, by omega⟩ = a 3 := by
        simp [lam', him]
      have h4 : lam' ⟨6 * i.1 + 4, by omega⟩ = a 4 := by
        simp [lam', him]
      have h5 : lam' ⟨6 * i.1 + 5, by omega⟩ = a 5 := by
        simp [lam', him]
      rw [h0, h1, h2, h3, h4, h5]
      exact ha_cross

/-- In any finite field `F` of cardinality at least `6 * m + 1`, there exist `6 * m` distinct
elements `lam : Fin (6 * m) → F` satisfying `msrGamma lam i false ≠ msrGamma lam i true` for all
`i : Fin m`. -/
theorem exists_injective_msrGamma_ne {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hF : 6 * m + 1 ≤ Fintype.card F) :
    ∃ lam : Fin (6 * m) → F,
      Function.Injective lam ∧ ∀ i : Fin m, msrGamma lam i false ≠ msrGamma lam i true := by
  obtain ⟨lam, _, hlam_inj, hlam_gamma⟩ :=
    exists_injective_msrGamma_ne_of_card_le (S := (Finset.univ : Finset F)) (by simpa using hF)
  exact ⟨lam, hlam_inj, hlam_gamma⟩

/-- `Lemma \ref{lm:1q}` indexed by code length `n` with `3 ∣ n`: over any finite field `F` with
`2 * n + 1 ≤ Fintype.card F`, there exist `2 * n` distinct elements `lam : Fin (2 * n) → F`
satisfying `γ_{6i+1} ≠ γ_{6i+2}` for all `i : Fin (n / 3)`. -/
theorem exists_injective_msrGamma_ne_of_three_dvd {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 3 ∣ n) (hF : 2 * n + 1 ≤ Fintype.card F) :
    ∃ lam : Fin (2 * n) → F,
      Function.Injective lam ∧
        ∀ i : Fin (n / 3),
          msrGamma (lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega)) i false ≠
            msrGamma (lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega)) i true := by
  have h_eq : 6 * (n / 3) = 2 * n := by
    have := Nat.mul_div_cancel' hn
    omega
  obtain ⟨lam0, hlam0_inj, hlam0_gamma⟩ :=
    exists_injective_msrGamma_ne (F := F) (m := n / 3) (by omega)
  let e : Fin (6 * (n / 3)) ≃ Fin (2 * n) := finCongr h_eq
  refine ⟨lam0 ∘ e.symm, hlam0_inj.comp e.symm.injective, fun i ↦ ?_⟩
  have hcomp :
      (lam0 ∘ e.symm) ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega) = lam0 := by
    ext j
    simp [e]
  rw [hcomp]
  exact hlam0_gamma i

/-- In any infinite field `F`, for every `m : ℕ`, there exist `6 * m` distinct elements
`lam : Fin (6 * m) → F` satisfying `msrGamma lam i false ≠ msrGamma lam i true` for all
`i : Fin m`. -/
theorem exists_injective_msrGamma_ne_of_infinite {F : Type*} [Field F] [Infinite F] (m : ℕ) :
    ∃ lam : Fin (6 * m) → F,
      Function.Injective lam ∧ ∀ i : Fin m, msrGamma lam i false ≠ msrGamma lam i true := by
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq F (6 * m + 1)
  obtain ⟨lam, _, hlam_inj, hlam_gamma⟩ := exists_injective_msrGamma_ne_of_card_le hS.ge
  exact ⟨lam, hlam_inj, hlam_gamma⟩

end Parameters

end Papers.arxiv_2208_04159
