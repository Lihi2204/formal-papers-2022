module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Jing, Aixian Zhang, Keqin Feng,
   "Arithmetic autocorrelation distribution of binary $m$-sequences", arXiv:2211.16766 (v1),
   https://arxiv.org/abs/2211.16766v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16766.BinarySeq

/-!
# Shift Invariance and the Block-Type Arithmetic Correlation Formula

Cyclic shift invariance of pairwise arithmetic correlation and arithmetic autocorrelation,
vanishing of long interior-equal window counts, and Theorem 1 of Xiaoyan Jing, Aixian Zhang,
and Keqin Feng, *Arithmetic autocorrelation distribution of binary $m$-sequences*
(`main.tex`, Section 2, `L221–L542`).

## Main declarations

* `Papers.arxiv_2211_16766.pairArithCorr_seqShift_one`: single-step cyclic shift invariance of
  pairwise arithmetic correlation.
* `Papers.arxiv_2211_16766.pairArithCorr_seqShift`: cyclic shift invariance of pairwise
  arithmetic correlation for arbitrary shift offsets `t : ℕ`.
* `Papers.arxiv_2211_16766.arithAutocorr_seqShift`: cyclic shift invariance of arithmetic
  autocorrelation `arithAutocorr (seqShift a t) τ = arithAutocorr a τ`.
* `Papers.arxiv_2211_16766.blockTypeCount_eq_zero_of_ge`: vanishing of
  `blockTypeCount a b α β l` for `n ≤ l` when `a ≠ b`.
* `Papers.arxiv_2211_16766.popcount_sub_binaryEval_eq_pairG`: `2`-adic Hamming-weight identity
  `(binaryEval a - binaryEval b).popcount = pairG a b` when the top bit is `(1, 0)`.
* `Papers.arxiv_2211_16766.pairArithCorr_eq_sub_two_mul_pairG`: Theorem 1 formula
  `pairArithCorr a b = (n : ℤ) - 2 * (pairG a b : ℤ)` for distinct sequences having a `(1, 0)`
  column.
* `Papers.arxiv_2211_16766.exists_col_one_zero_seqShift_of_ne`: existence of a `(1, 0)` column
  between distinct shifts `a` and `seqShift a τ`.
* `Papers.arxiv_2211_16766.arithAutocorr_eq_sub_two_mul_pairG`,
  `Papers.arxiv_2211_16766.arithAutocorr_eq_sub_two_mul_pairG_of_hasMinimalPeriod`:
  specialization of Theorem 1 to arithmetic autocorrelation `arithAutocorr a τ`.

## Source correspondence

* `main.tex` (Section 2, `L221–L542`):
  * Eq. `(2)` and `\label{le2.1}` (`L250–L324`):
    `Papers.arxiv_2211_16766.pairArithCorr_seqShift_one`,
    `Papers.arxiv_2211_16766.pairArithCorr_seqShift`.
  * `\label{le2.2}` (`L326–L331`): `Papers.arxiv_2211_16766.arithAutocorr_seqShift`.
  * `\label{th1}` (`L363–L535`, Figures 1–2):
    `Papers.arxiv_2211_16766.blockTypeCount_eq_zero_of_ge`,
    `Papers.arxiv_2211_16766.popcount_sub_binaryEval_eq_pairG`,
    `Papers.arxiv_2211_16766.pairArithCorr_eq_sub_two_mul_pairG`.
  * Autocorrelation specialization (`L537–L541`):
    `Papers.arxiv_2211_16766.exists_col_one_zero_seqShift_of_ne`,
    `Papers.arxiv_2211_16766.arithAutocorr_eq_sub_two_mul_pairG`,
    `Papers.arxiv_2211_16766.arithAutocorr_eq_sub_two_mul_pairG_of_hasMinimalPeriod`.

## Formalization Notes

None. (See `Papers/arxiv_2211_16766/BinarySeq.lean` for the sign-convention note comparing
Definition 1 with Eq. `(1)` and Theorem 1.)
-/

public section

namespace Papers.arxiv_2211_16766

open Finset

/-! ### Shift invariance of pairwise arithmetic correlation and autocorrelation -/

section ShiftInvariance

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hcases : x.val = 0 ∨ x.val = 1 := by omega
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  rcases hcases with h0 | h1
  · left
    exact ZMod.val_injective 2 (by rw [h0, hval0])
  · right
    exact ZMod.val_injective 2 (by rw [h1, hval1])

private lemma zmod_two_ne_of_eq {x y : ZMod 2} (h : x ≠ y) : y = 1 - x := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl
  · exact absurd rfl h
  · decide
  · decide
  · exact absurd rfl h

private lemma pairArithCorr_seqShift_one_of_eq {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ZMod 2)
    (h0 : a ⟨0, hn⟩ = b ⟨0, hn⟩) :
    pairArithCorr (seqShift a 1) (seqShift b 1) = pairArithCorr a b := by
  let a' : Fin (n - 1) → ZMod 2 := fun j ↦ a ⟨(j : ℕ) + 1, by omega⟩
  let b' : Fin (n - 1) → ZMod 2 := fun j ↦ b ⟨(j : ℕ) + 1, by omega⟩
  let u := binaryEval a'
  let v := binaryEval b'
  have ha := binaryEval_eq_add_two_mul hn a
  have hb := binaryEval_eq_add_two_mul hn b
  have hsa := binaryEval_seqShift_one hn a
  have hsb := binaryEval_seqShift_one hn b
  change binaryEval a = (a ⟨0, hn⟩).val + 2 * u at ha
  change binaryEval b = (b ⟨0, hn⟩).val + 2 * v at hb
  change binaryEval (seqShift a 1) = u + (a ⟨0, hn⟩).val * 2 ^ (n - 1) at hsa
  change binaryEval (seqShift b 1) = v + (b ⟨0, hn⟩).val * 2 ^ (n - 1) at hsb
  rw [h0] at ha hsa
  rcases lt_trichotomy u v with huv | heq | hvu
  · have hab : binaryEval a < binaryEval b := by omega
    have hsab : binaryEval (seqShift a 1) < binaryEval (seqShift b 1) := by omega
    rw [pairArithCorr_of_lt hab, pairArithCorr_of_lt hsab]
    have hsub1 : binaryEval b - binaryEval a = 2 * (v - u) := by omega
    have hsub2 : binaryEval (seqShift b 1) - binaryEval (seqShift a 1) = v - u := by omega
    rw [hsub1, hsub2, Nat.popcount_two_mul]
  · have hab : binaryEval a = binaryEval b := by rw [ha, hb, heq]
    have hsab : binaryEval (seqShift a 1) = binaryEval (seqShift b 1) := by rw [hsa, hsb, heq]
    rw [pairArithCorr_of_ge hsab.ge, pairArithCorr_of_ge hab.ge, hsab, hab]
    simp only [Nat.sub_self, Nat.popcount_zero]
  · have hba : binaryEval b < binaryEval a := by omega
    have hsba : binaryEval (seqShift b 1) < binaryEval (seqShift a 1) := by omega
    rw [pairArithCorr_of_gt hba, pairArithCorr_of_gt hsba]
    have hsub1 : binaryEval a - binaryEval b = 2 * (u - v) := by omega
    have hsub2 : binaryEval (seqShift a 1) - binaryEval (seqShift b 1) = u - v := by omega
    rw [hsub1, hsub2, Nat.popcount_two_mul]

private lemma pairArithCorr_seqShift_one_of_one_zero {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ZMod 2)
    (ha0 : a ⟨0, hn⟩ = 1) (hb0 : b ⟨0, hn⟩ = 0) :
    pairArithCorr (seqShift a 1) (seqShift b 1) = pairArithCorr a b := by
  let a' : Fin (n - 1) → ZMod 2 := fun j ↦ a ⟨(j : ℕ) + 1, by omega⟩
  let b' : Fin (n - 1) → ZMod 2 := fun j ↦ b ⟨(j : ℕ) + 1, by omega⟩
  let u := binaryEval a'
  let v := binaryEval b'
  have hu : u < 2 ^ (n - 1) := binaryEval_lt_two_pow a'
  have hv : v < 2 ^ (n - 1) := binaryEval_lt_two_pow b'
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have ha : binaryEval a = 1 + 2 * u := by
    simpa [ha0, hval1] using binaryEval_eq_add_two_mul hn a
  have hb : binaryEval b = 2 * v := by
    simpa [hb0, hval0] using binaryEval_eq_add_two_mul hn b
  have hsa : binaryEval (seqShift a 1) = u + 2 ^ (n - 1) := by
    simpa [ha0, hval1] using binaryEval_seqShift_one hn a
  have hsb : binaryEval (seqShift b 1) = v := by
    simpa [hb0, hval0] using binaryEval_seqShift_one hn b
  have hsba : binaryEval (seqShift b 1) < binaryEval (seqShift a 1) := by omega
  rw [pairArithCorr_of_gt hsba]
  by_cases hvu : v ≤ u
  · have hba : binaryEval b < binaryEval a := by omega
    rw [pairArithCorr_of_gt hba]
    have hsub1 : binaryEval a - binaryEval b = 2 * (u - v) + 1 := by omega
    have hsub2 : binaryEval (seqShift a 1) - binaryEval (seqShift b 1) =
        (u - v) + 2 ^ (n - 1) := by omega
    have hdisj : (u - v) &&& 2 ^ (n - 1) = 0 := by
      rw [Nat.and_two_pow, Nat.testBit_eq_false_of_lt (by omega : u - v < 2 ^ (n - 1))]
      simp
    have hpop1 : (binaryEval a - binaryEval b).popcount = (u - v).popcount + 1 := by
      rw [hsub1, Nat.popcount_two_mul_add_one]
    have hpop2 : (binaryEval (seqShift a 1) - binaryEval (seqShift b 1)).popcount =
        (u - v).popcount + 1 := by
      rw [hsub2, Nat.popcount_add_eq_iff_land_eq_zero.mpr hdisj, Nat.popcount_two_pow]
    rw [hpop1, hpop2]
  · have huv : u < v := by omega
    have hab : binaryEval a < binaryEval b := by omega
    rw [pairArithCorr_of_lt hab]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp [pow_succ']
    have hsub1 : binaryEval b - binaryEval a = 2 * (v - u) - 1 := by omega
    have hsub2 : binaryEval (seqShift a 1) - binaryEval (seqShift b 1) =
        2 ^ (n - 1) - (v - u) := by omega
    have hcomp : 2 ^ n - 1 - (2 * (v - u) - 1) = 2 * (2 ^ (n - 1) - (v - u)) := by omega
    have hlt : 2 * (v - u) - 1 < 2 ^ n := by omega
    have hdual := Nat.popcount_two_pow_sub_one_sub hlt
    rw [hcomp, Nat.popcount_two_mul] at hdual
    rw [hsub1, hsub2]
    omega

/-- Cyclic left shift by one position preserves pairwise arithmetic correlation. -/
theorem pairArithCorr_seqShift_one {n : ℕ} (a b : Fin n → ZMod 2) :
    pairArithCorr (seqShift a 1) (seqShift b 1) = pairArithCorr a b := by
  cases n with
  | zero =>
    have ha : seqShift a 1 = a := Subsingleton.elim _ _
    have hb : seqShift b 1 = b := Subsingleton.elim _ _
    rw [ha, hb]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    rcases zmod_two_eq_zero_or_one (a ⟨0, hn⟩) with ha0 | ha1 <;>
      rcases zmod_two_eq_zero_or_one (b ⟨0, hn⟩) with hb0 | hb1
    · exact pairArithCorr_seqShift_one_of_eq hn a b (ha0.trans hb0.symm)
    · have hab : a ≠ b := by
        intro h
        have h0 : a ⟨0, hn⟩ = b ⟨0, hn⟩ := congrFun h _
        rw [ha0, hb1] at h0
        exact absurd h0 (by decide)
      have hsab : seqShift a 1 ≠ seqShift b 1 := by
        simpa [seqShift_eq_iff] using hab
      rw [pairArithCorr_symm_neg hsab, pairArithCorr_symm_neg hab,
        pairArithCorr_seqShift_one_of_one_zero hn b a hb1 ha0]
    · exact pairArithCorr_seqShift_one_of_one_zero hn a b ha1 hb0
    · exact pairArithCorr_seqShift_one_of_eq hn a b (ha1.trans hb1.symm)

/-- Cyclic left shift by any offset `t : ℕ` preserves pairwise arithmetic correlation. -/
@[simp]
theorem pairArithCorr_seqShift {n : ℕ} (a b : Fin n → ZMod 2) (t : ℕ) :
    pairArithCorr (seqShift a t) (seqShift b t) = pairArithCorr a b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← seqShift_add, ← seqShift_add, pairArithCorr_seqShift_one, ih]

/-- Arithmetic autocorrelation `arithAutocorr a τ` is invariant under cyclic left shifts of `a`.
-/
@[simp]
theorem arithAutocorr_seqShift {n : ℕ} (a : Fin n → ZMod 2) (τ t : ℕ) :
    arithAutocorr (seqShift a t) τ = arithAutocorr a τ := by
  rw [arithAutocorr_def, arithAutocorr_def, seqShift_add, Nat.add_comm t τ, ← seqShift_add,
    pairArithCorr_seqShift]

end ShiftInvariance

/-! ### Block-type vanishing and the 2-adic subtraction formula (Theorem 1) -/

section TheoremOne

private lemma fin_eq_of_val_eq {n : ℕ} {x : ℕ} (hx : x < n) (j : Fin n) (h : x = (j : ℕ)) :
    (⟨x, hx⟩ : Fin n) = j := Fin.ext h

private lemma isTypeBlock_seqPairWindow_iff {n : ℕ} {a b : Fin n → ZMod 2} {α β : ZMod 2}
    {l : ℕ} {t : Fin n} :
    IsTypeBlock α β l (seqPairWindow a b l t) ↔
      a t = α ∧ b t = 1 - α ∧
        a ⟨((t : ℕ) + (l + 1)) % n, Nat.mod_lt _ t.pos⟩ = β ∧
        b ⟨((t : ℕ) + (l + 1)) % n, Nat.mod_lt _ t.pos⟩ = 1 - β ∧
        ∀ c : Fin l,
          a ⟨((t : ℕ) + ((c : ℕ) + 1)) % n, Nat.mod_lt _ t.pos⟩ =
            b ⟨((t : ℕ) + ((c : ℕ) + 1)) % n, Nat.mod_lt _ t.pos⟩ := by
  have ht0 : (⟨(t : ℕ) % n, Nat.mod_lt _ t.pos⟩ : Fin n) = t :=
    Fin.ext (Nat.mod_eq_of_lt t.isLt)
  rw [isTypeBlock_iff]
  simp only [seqPairWindow_apply_zero, seqPairWindow_apply_one, Fin.val_zero, Fin.val_last,
    Fin.val_succ, Fin.val_castSucc, seqShift_apply, add_zero, ht0]

private lemma not_isTypeBlock_of_ge {n : ℕ} {a b : Fin n → ZMod 2} (hab : a ≠ b)
    (α β : ZMod 2) {l : ℕ} (hl : n ≤ l) (t : Fin n) :
    ¬ IsTypeBlock α β l (seqPairWindow a b l t) := by
  intro h
  rw [isTypeBlock_seqPairWindow_iff] at h
  rcases h with ⟨_, _, _, _, hmid⟩
  apply hab
  ext i
  have hn : 0 < n := i.pos
  have ht : (t : ℕ) + 1 ≤ (i : ℕ) + n := by
    have := t.isLt
    omega
  let cVal : ℕ := ((i : ℕ) + n - ((t : ℕ) + 1)) % n
  have hcLt : cVal < l := Nat.lt_of_lt_of_le (Nat.mod_lt _ hn) hl
  have hc := hmid ⟨cVal, hcLt⟩
  have hmod : ((t : ℕ) + (cVal + 1)) % n = (i : ℕ) := by
    calc
      ((t : ℕ) + (cVal + 1)) % n
        = (((t : ℕ) + 1) + ((i : ℕ) + n - ((t : ℕ) + 1)) % n) % n := by
          congr 1; omega
      _ = (((t : ℕ) + 1) + ((i : ℕ) + n - ((t : ℕ) + 1))) % n := Nat.add_mod_mod _ _ _
      _ = ((i : ℕ) + n) % n := by congr 1; omega
      _ = (i : ℕ) := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) i hmod] at hc
  exact hc

/-- For distinct length-`n` sequences `a` and `b`, no window of interior length `l ≥ n` has
type `[α, β; l]`, so `blockTypeCount a b α β l = 0`. -/
theorem blockTypeCount_eq_zero_of_ge {n : ℕ} {a b : Fin n → ZMod 2} (hab : a ≠ b)
    (α β : ZMod 2) {l : ℕ} (hl : n ≤ l) : blockTypeCount a b α β l = 0 := by
  rw [blockTypeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _
  exact not_isTypeBlock_of_ge hab α β hl t

private def prefixEval {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) : ℕ :=
  ∑ j : Fin n, if (j : ℕ) < k then (x j).val * 2 ^ (j : ℕ) else 0

private def suffixEval {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) : ℕ :=
  ∑ j : Fin n, if k ≤ (j : ℕ) then (x j).val * 2 ^ ((j : ℕ) - k) else 0

private lemma prefixEval_zero {n : ℕ} (x : Fin n → ZMod 2) : prefixEval x 0 = 0 := by
  simp [prefixEval]

private lemma prefixEval_succ_of_lt {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n) :
    prefixEval x (k + 1) = prefixEval x k + (x ⟨k, hk⟩).val * 2 ^ k := by
  rw [prefixEval, prefixEval]
  have hpt : ∀ j : Fin n,
      (if (j : ℕ) < k + 1 then (x j).val * 2 ^ (j : ℕ) else 0) =
        (if (j : ℕ) < k then (x j).val * 2 ^ (j : ℕ) else 0) +
          (if j = ⟨k, hk⟩ then (x j).val * 2 ^ (j : ℕ) else 0) := by
    intro j
    by_cases hjk : (j : ℕ) < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hjk
      simp [hjk, Nat.lt_succ_of_lt hjk, hne]
    · by_cases heq : j = ⟨k, hk⟩
      · subst heq
        simp
      · have hjne : (j : ℕ) ≠ k := fun h ↦ heq (Fin.ext h)
        have hnot : ¬ (j : ℕ) < k + 1 := by omega
        simp [hjk, heq, hnot]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp

private lemma prefixEval_succ_of_ge {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : n ≤ k) :
    prefixEval x (k + 1) = prefixEval x k := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ) < k := lt_of_lt_of_le j.isLt hk
  simp [hj, Nat.lt_succ_of_lt hj]

private lemma prefixEval_eq_binaryEval {n : ℕ} (x : Fin n → ZMod 2) :
    prefixEval x n = binaryEval x := by
  rw [prefixEval, binaryEval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.isLt]

private lemma prefixEval_lt_two_pow {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) :
    prefixEval x k < 2 ^ k := by
  induction k with
  | zero =>
    rw [prefixEval_zero]
    exact zero_lt_one
  | succ k ih =>
    by_cases hk : k < n
    · rw [prefixEval_succ_of_lt x hk]
      have hx : (x ⟨k, hk⟩).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
      have hmul : (x ⟨k, hk⟩).val * 2 ^ k ≤ 2 ^ k := by simpa using Nat.mul_le_mul_right (2 ^ k) hx
      rw [pow_succ']
      omega
    · rw [prefixEval_succ_of_ge x (by omega), pow_succ']
      omega

private lemma binaryEval_eq_prefixEval_add_suffixEval {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) :
    binaryEval x = prefixEval x k + 2 ^ k * suffixEval x k := by
  rw [binaryEval_def, prefixEval, suffixEval, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : (j : ℕ) < k
  · have hnot : ¬ k ≤ (j : ℕ) := by omega
    simp [hjk, hnot]
  · have hkj : k ≤ (j : ℕ) := by omega
    simp only [hjk, ↓reduceIte, hkj, zero_add]
    have hpow : 2 ^ (j : ℕ) = 2 ^ k * 2 ^ ((j : ℕ) - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkj]
    rw [hpow]
    ring

private lemma binaryEval_lt_of_last {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ZMod 2}
    (ha : a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hb : b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) :
    binaryEval b < binaryEval a := by
  have hlt : n - 1 < n := Nat.sub_lt hn zero_lt_one
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have ha' : binaryEval a = prefixEval a (n - 1) + 2 ^ (n - 1) := by
    have h := prefixEval_succ_of_lt a hlt
    rw [hn', prefixEval_eq_binaryEval, ha, hval1, one_mul] at h
    exact h
  have hb' : binaryEval b = prefixEval b (n - 1) := by
    have h := prefixEval_succ_of_lt b hlt
    rw [hn', prefixEval_eq_binaryEval, hb, hval0, zero_mul, add_zero] at h
    exact h
  have hpb := prefixEval_lt_two_pow b (n - 1)
  omega

private lemma testBit_eq_decide_le_mod {d k : ℕ} :
    d.testBit k = true ↔ 2 ^ k ≤ d % 2 ^ (k + 1) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have hmod : d.testBit k = (d % 2 ^ (k + 1)).testBit k := by
    rw [Nat.testBit_mod_two_pow]
    simp
  rw [hmod]
  set r := d % 2 ^ (k + 1)
  have hr : r < 2 ^ k * 2 := by
    rw [mul_comm, ← hpow]
    exact Nat.mod_lt d (pow_pos (by decide) _)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have hkpos : 0 < 2 ^ k := pow_pos (by decide) _
  have hdiv : r / 2 ^ k < 2 := Nat.div_lt_of_lt_mul hr
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv) with h0 | h1
  · have hlt : r < 1 * 2 ^ k := (Nat.div_lt_iff_lt_mul hkpos).mp (by rw [h0]; exact Nat.zero_lt_one)
    rw [one_mul] at hlt
    simp [h0]
    omega
  · have hge : 1 * 2 ^ k ≤ r := (Nat.le_div_iff_mul_le hkpos).mp (by rw [h1])
    rw [one_mul] at hge
    simp [h1, hge]

private lemma testBit_sub_binaryEval_iff {n : ℕ} {a b : Fin n → ZMod 2}
    (hab : binaryEval b < binaryEval a) (k : Fin n) :
    (binaryEval a - binaryEval b).testBit (k : ℕ) = true ↔
      if a k ≠ b k then ¬ prefixEval a (k : ℕ) < prefixEval b (k : ℕ)
      else prefixEval a (k : ℕ) < prefixEval b (k : ℕ) := by
  set d := binaryEval a - binaryEval b
  rw [testBit_eq_decide_le_mod]
  have hda := binaryEval_eq_prefixEval_add_suffixEval a ((k : ℕ) + 1)
  have hdb := binaryEval_eq_prefixEval_add_suffixEval b ((k : ℕ) + 1)
  set pa := prefixEval a ((k : ℕ) + 1)
  set pb := prefixEval b ((k : ℕ) + 1)
  set sa := suffixEval a ((k : ℕ) + 1)
  set sb := suffixEval b ((k : ℕ) + 1)
  have hpa_lt : pa < 2 ^ ((k : ℕ) + 1) := prefixEval_lt_two_pow a ((k : ℕ) + 1)
  have hpb_lt : pb < 2 ^ ((k : ℕ) + 1) := prefixEval_lt_two_pow b ((k : ℕ) + 1)
  have hd_mod : d % 2 ^ ((k : ℕ) + 1) =
      if pb ≤ pa then pa - pb else 2 ^ ((k : ℕ) + 1) + pa - pb := by
    by_cases hpbpa : pb ≤ pa
    · have hsa_ge : sb ≤ sa := by
        by_contra hlt
        have hlt' : sa + 1 ≤ sb := by omega
        have hmul : 2 ^ ((k : ℕ) + 1) * (sa + 1) ≤ 2 ^ ((k : ℕ) + 1) * sb :=
          Nat.mul_le_mul_left _ hlt'
        rw [mul_add, mul_one] at hmul
        omega
      have hd_eq : d = (pa - pb) + 2 ^ ((k : ℕ) + 1) * (sa - sb) := by
        have hmul : 2 ^ ((k : ℕ) + 1) * (sa - sb) + 2 ^ ((k : ℕ) + 1) * sb =
            2 ^ ((k : ℕ) + 1) * sa := by
          rw [← mul_add, Nat.sub_add_cancel hsa_ge]
        omega
      rw [ite_eq_left hpbpa, hd_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hpa_lt_pb : pa < pb := by omega
      have hsa_gt : sb + 1 ≤ sa := by
        by_contra hle
        have hle' : sa ≤ sb := by omega
        have hmul : 2 ^ ((k : ℕ) + 1) * sa ≤ 2 ^ ((k : ℕ) + 1) * sb :=
          Nat.mul_le_mul_left _ hle'
        omega
      have hd_eq : d = (2 ^ ((k : ℕ) + 1) + pa - pb) +
          2 ^ ((k : ℕ) + 1) * (sa - sb - 1) := by
        have hmul : 2 ^ ((k : ℕ) + 1) * (sa - sb - 1) + 2 ^ ((k : ℕ) + 1) +
            2 ^ ((k : ℕ) + 1) * sb = 2 ^ ((k : ℕ) + 1) * sa := by
          have hs1 : sa - sb - 1 + 1 + sb = sa := by omega
          calc
            2 ^ ((k : ℕ) + 1) * (sa - sb - 1) + 2 ^ ((k : ℕ) + 1) + 2 ^ ((k : ℕ) + 1) * sb
              = 2 ^ ((k : ℕ) + 1) * (sa - sb - 1 + 1 + sb) := by ring
            _ = 2 ^ ((k : ℕ) + 1) * sa := by rw [hs1]
        omega
      rw [ite_eq_right hpbpa, hd_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hpa_split : pa = prefixEval a (k : ℕ) + (a k).val * 2 ^ (k : ℕ) := by
    simpa [Fin.eta] using prefixEval_succ_of_lt a k.isLt
  have hpb_split : pb = prefixEval b (k : ℕ) + (b k).val * 2 ^ (k : ℕ) := by
    simpa [Fin.eta] using prefixEval_succ_of_lt b k.isLt
  have hpk_a : prefixEval a (k : ℕ) < 2 ^ (k : ℕ) := prefixEval_lt_two_pow a (k : ℕ)
  have hpk_b : prefixEval b (k : ℕ) < 2 ^ (k : ℕ) := prefixEval_lt_two_pow b (k : ℕ)
  have hpow : 2 ^ ((k : ℕ) + 1) = 2 * 2 ^ (k : ℕ) := by rw [pow_succ']
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  rw [hd_mod]
  rcases zmod_two_eq_zero_or_one (a k) with hak | hak <;>
    rcases zmod_two_eq_zero_or_one (b k) with hbk | hbk
  · have hne : ¬ a k ≠ b k := by simp [hak, hbk]
    rw [ite_eq_right hne, hpa_split, hpb_split, hak, hbk, hval0, zero_mul, add_zero]
    split_ifs <;> omega
  · have hne : a k ≠ b k := by simp [hak, hbk]
    rw [ite_eq_left hne, hpa_split, hpb_split, hak, hbk, hval0, hval1, zero_mul, one_mul, add_zero]
    split_ifs <;> omega
  · have hne : a k ≠ b k := by simp [hak, hbk]
    rw [ite_eq_left hne, hpa_split, hpb_split, hak, hbk, hval0, hval1, zero_mul, one_mul, add_zero]
    split_ifs <;> omega
  · have hne : ¬ a k ≠ b k := by simp [hak, hbk]
    rw [ite_eq_right hne, hpa_split, hpb_split, hak, hbk, hval1, one_mul]
    split_ifs <;> omega

private lemma prefixEval_eq_of_forall_lt {n : ℕ} {a b : Fin n → ZMod 2} {k : ℕ}
    (h : ∀ j : Fin n, (j : ℕ) < k → a j = b j) : prefixEval a k = prefixEval b k := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (j : ℕ) < k
  · simp [hj, h j hj]
  · simp [hj]

private lemma prefixEval_lt_of_one_zero {n : ℕ} {a b : Fin n → ZMod 2} {m k : ℕ}
    (hm : m < n) (hmk : m < k) (ha : a ⟨m, hm⟩ = 1) (hb : b ⟨m, hm⟩ = 0)
    (hmid : ∀ j : Fin n, m < (j : ℕ) → (j : ℕ) < k → a j = b j) :
    prefixEval b k < prefixEval a k := by
  have hsplit : ∀ x : Fin n → ZMod 2,
      prefixEval x k = prefixEval x m + (x ⟨m, hm⟩).val * 2 ^ m +
        ∑ j : Fin n, if m < (j : ℕ) ∧ (j : ℕ) < k then (x j).val * 2 ^ (j : ℕ) else 0 := by
    intro x
    rw [← prefixEval_succ_of_lt x hm, prefixEval, prefixEval, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : (j : ℕ) < m + 1
    · rw [ite_eq_left (by omega : (j : ℕ) < k), ite_eq_left h1,
        ite_eq_right (by omega : ¬ (m < (j : ℕ) ∧ (j : ℕ) < k)), add_zero]
    · by_cases h2 : (j : ℕ) < k
      · rw [ite_eq_left h2, ite_eq_right h1,
          ite_eq_left (⟨by omega, h2⟩ : m < (j : ℕ) ∧ (j : ℕ) < k), zero_add]
      · rw [ite_eq_right h2, ite_eq_right h1,
          ite_eq_right (by omega : ¬ (m < (j : ℕ) ∧ (j : ℕ) < k)), add_zero]
  have hmid_eq : (∑ j : Fin n,
      if m < (j : ℕ) ∧ (j : ℕ) < k then (a j).val * 2 ^ (j : ℕ) else 0) =
      ∑ j : Fin n,
        if m < (j : ℕ) ∧ (j : ℕ) < k then (b j).val * 2 ^ (j : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : m < (j : ℕ) ∧ (j : ℕ) < k
    · simp [hj, hmid j hj.1 hj.2]
    · simp [hj]
  rw [hsplit a, hsplit b, ha, hb, hmid_eq]
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hpa := prefixEval_lt_two_pow a m
  have hpb := prefixEval_lt_two_pow b m
  simp only [hval0, hval1, zero_mul, one_mul, add_zero]
  omega

private lemma isTypeBlock_disjoint_last {α : ZMod 2} {l : ℕ}
    {M : Matrix (Fin 2) (Fin (l + 2)) (ZMod 2)} :
    ¬ (IsTypeBlock α 0 l M ∧ IsTypeBlock α 1 l M) := by
  rintro ⟨h0, h1⟩
  rw [isTypeBlock_iff] at h0 h1
  have heq : (0 : ZMod 2) = 1 := h0.2.2.1.symm.trans h1.2.2.1
  exact absurd heq (by decide)

private lemma exists_isTypeBlock_iff_or {α : ZMod 2} {l : ℕ}
    {M : Matrix (Fin 2) (Fin (l + 2)) (ZMod 2)} :
    (∃ β : ZMod 2, IsTypeBlock α β l M) ↔ IsTypeBlock α 0 l M ∨ IsTypeBlock α 1 l M := by
  constructor
  · rintro ⟨β, hβ⟩
    rcases zmod_two_eq_zero_or_one β with rfl | rfl
    · exact Or.inl hβ
    · exact Or.inr hβ
  · rintro (h0 | h1)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩

private lemma card_subtype_exists_isTypeBlock {n : ℕ} (a b : Fin n → ZMod 2) (α : ZMod 2)
    (l : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter
      fun t ↦ IsTypeBlock α 0 l (seqPairWindow a b l t) ∨
        IsTypeBlock α 1 l (seqPairWindow a b l t)).card =
      blockTypeCount a b α 0 l + blockTypeCount a b α 1 l := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter fun t : Fin n ↦ IsTypeBlock α 0 l (seqPairWindow a b l t))
      (Finset.univ.filter fun t : Fin n ↦ IsTypeBlock α 1 l (seqPairWindow a b l t)) := by
    rw [Finset.disjoint_filter]
    intro t _ h0 h1
    exact isTypeBlock_disjoint_last ⟨h0, h1⟩
  have hunion :
      (Finset.univ.filter fun t : Fin n ↦ IsTypeBlock α 0 l (seqPairWindow a b l t) ∨
        IsTypeBlock α 1 l (seqPairWindow a b l t)) =
      (Finset.univ.filter fun t : Fin n ↦ IsTypeBlock α 0 l (seqPairWindow a b l t)) ∪
        (Finset.univ.filter fun t : Fin n ↦ IsTypeBlock α 1 l (seqPairWindow a b l t)) := by
    ext t
    simp
  rw [hunion, Finset.card_union_of_disjoint hdisj, blockTypeCount_def, blockTypeCount_def]

private lemma isTypeBlock_window_bounds {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ZMod 2}
    (ha : a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hb : b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0)
    {α β : ZMod 2} {l : Fin n} {t : Fin n}
    (ht : IsTypeBlock α β (l : ℕ) (seqPairWindow a b (l : ℕ) t))
    (hneLast : (t : ℕ) ≠ n - 1) :
    (t : ℕ) + (l : ℕ) + 1 < n := by
  rw [isTypeBlock_seqPairWindow_iff] at ht
  rcases ht with ⟨_, _, _, _, hmid⟩
  by_contra hge
  have hlt_n : (t : ℕ) < n - 1 := by
    have := t.isLt
    omega
  have hc := hmid ⟨n - 1 - (t : ℕ) - 1, by omega⟩
  have hmod : ((t : ℕ) + (n - 1 - (t : ℕ) - 1 + 1)) % n = n - 1 := by
    rw [show (t : ℕ) + (n - 1 - (t : ℕ) - 1 + 1) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ hmod, ha, hb] at hc
  exact absurd hc (by decide)

private lemma eq_of_isTypeBlock_mid {n : ℕ} {a b : Fin n → ZMod 2} {l : ℕ} {t : Fin n}
    (hmid : ∀ c : Fin l,
      a ⟨((t : ℕ) + ((c : ℕ) + 1)) % n, Nat.mod_lt _ t.pos⟩ =
        b ⟨((t : ℕ) + ((c : ℕ) + 1)) % n, Nat.mod_lt _ t.pos⟩)
    {j : Fin n} (hj1 : (t : ℕ) < (j : ℕ)) (hj2 : (j : ℕ) ≤ (t : ℕ) + l) : a j = b j := by
  have hc := hmid ⟨(j : ℕ) - (t : ℕ) - 1, by omega⟩
  have hmod : ((t : ℕ) + ((j : ℕ) - (t : ℕ) - 1 + 1)) % n = (j : ℕ) := by
    rw [show (t : ℕ) + ((j : ℕ) - (t : ℕ) - 1 + 1) = (j : ℕ) by omega,
      Nat.mod_eq_of_lt j.isLt]
  rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) j hmod] at hc
  exact hc

private lemma isTypeBlock_one_testBit {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ZMod 2}
    (ha : a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hb : b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0)
    {l : Fin n} {t : Fin n}
    (ht : ∃ β : ZMod 2, IsTypeBlock 1 β (l : ℕ) (seqPairWindow a b (l : ℕ) t)) :
    let k : Fin n := ⟨((t : ℕ) + (l : ℕ) + 1) % n, Nat.mod_lt _ hn⟩
    (binaryEval a - binaryEval b).testBit (k : ℕ) = true := by
  rcases ht with ⟨β, hβ⟩
  have hspec := isTypeBlock_seqPairWindow_iff.mp hβ
  rcases hspec with ⟨ht0, ht1, hlast0, hlast1, hmid⟩
  have hlt := binaryEval_lt_of_last hn ha hb
  let k : Fin n := ⟨((t : ℕ) + (l : ℕ) + 1) % n, Nat.mod_lt _ hn⟩
  change (binaryEval a - binaryEval b).testBit (k : ℕ) = true
  rw [testBit_sub_binaryEval_iff hlt k]
  have hk_ne : a k ≠ b k := by
    rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) k (by simp [k, Nat.add_assoc])] at hlast0 hlast1
    rw [hlast0, hlast1]
    intro heq
    rcases zmod_two_eq_zero_or_one β with rfl | rfl <;> exact absurd heq (by decide)
  rw [ite_eq_left hk_ne]
  by_cases htLast : (t : ℕ) = n - 1
  · have hk_val : (k : ℕ) = (l : ℕ) := by
      simp only [k, htLast]
      rw [show n - 1 + (l : ℕ) + 1 = (l : ℕ) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt l.isLt]
    have hall : ∀ j : Fin n, (j : ℕ) < (k : ℕ) → a j = b j := by
      intro j hj
      have hc := hmid ⟨(j : ℕ), by omega⟩
      have hmod : ((t : ℕ) + ((j : ℕ) + 1)) % n = (j : ℕ) := by
        rw [htLast, show n - 1 + ((j : ℕ) + 1) = (j : ℕ) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
      rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) j hmod] at hc
      exact hc
    rw [prefixEval_eq_of_forall_lt hall]
    exact lt_irrefl _
  · have hbound : (t : ℕ) + (l : ℕ) + 1 < n := isTypeBlock_window_bounds hn ha hb hβ htLast
    have hk_val : (k : ℕ) = (t : ℕ) + (l : ℕ) + 1 := by simp [k, Nat.mod_eq_of_lt hbound]
    have ht_lt_k : (t : ℕ) < (k : ℕ) := by omega
    have hpb_lt := prefixEval_lt_of_one_zero t.isLt ht_lt_k (by simpa [Fin.eta] using ht0)
      (by simpa [Fin.eta] using ht1)
      (fun j hj1 hj2 ↦ eq_of_isTypeBlock_mid hmid hj1 (by omega))
    exact not_lt_of_gt hpb_lt

private lemma isTypeBlock_zero_testBit {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ZMod 2}
    (ha : a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hb : b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0)
    {l : Fin n} {t : Fin n}
    (ht : ∃ β : ZMod 2, IsTypeBlock 0 β (l : ℕ) (seqPairWindow a b (l : ℕ) t))
    (i : Fin (l : ℕ)) :
    let k : Fin n := ⟨((t : ℕ) + (i : ℕ) + 1) % n, Nat.mod_lt _ hn⟩
    (binaryEval a - binaryEval b).testBit (k : ℕ) = true := by
  rcases ht with ⟨β, hβ⟩
  have hspec := isTypeBlock_seqPairWindow_iff.mp hβ
  rcases hspec with ⟨ht0, ht1, _, _, hmid⟩
  have hlt := binaryEval_lt_of_last hn ha hb
  have hneLast : (t : ℕ) ≠ n - 1 := by
    intro hEq
    have htfin : t = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hEq
    rw [htfin, ha] at ht0
    exact absurd ht0 (by decide)
  have hbound : (t : ℕ) + (l : ℕ) + 1 < n := isTypeBlock_window_bounds hn ha hb hβ hneLast
  have hki_lt : (t : ℕ) + (i : ℕ) + 1 < n := by
    have := i.isLt
    omega
  let k : Fin n := ⟨((t : ℕ) + (i : ℕ) + 1) % n, Nat.mod_lt _ hn⟩
  change (binaryEval a - binaryEval b).testBit (k : ℕ) = true
  rw [testBit_sub_binaryEval_iff hlt k]
  have hk_val : (k : ℕ) = (t : ℕ) + (i : ℕ) + 1 := by simp [k, Nat.mod_eq_of_lt hki_lt]
  have hk_eq : a k = b k := by
    have hc := hmid i
    rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) k (by simp [k, Nat.add_assoc])] at hc
    exact hc
  rw [ite_eq_right (not_not.mpr hk_eq)]
  have ht_lt_k : (t : ℕ) < (k : ℕ) := by omega
  exact prefixEval_lt_of_one_zero t.isLt ht_lt_k (by simpa [Fin.eta] using ht1)
    (by simpa [Fin.eta] using ht0)
    (fun j hj1 hj2 ↦ (eq_of_isTypeBlock_mid hmid hj1 (by omega)).symm)

private abbrev BlockLhs {n : ℕ} (a b : Fin n → ZMod 2) : Type :=
  (Σ (l : Fin n), { t : Fin n //
      ∃ β : ZMod 2, IsTypeBlock 1 β (l : ℕ) (seqPairWindow a b (l : ℕ) t) }) ⊕
    (Σ (l : Fin n), { t : Fin n //
        ∃ β : ZMod 2, IsTypeBlock 0 β (l : ℕ) (seqPairWindow a b (l : ℕ) t) } ×
      Fin (l : ℕ))

private def leftDiffFinset {n : ℕ} (a b : Fin n → ZMod 2) (k : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (k : ℕ) ∧ a j ≠ b j

private def rightDiffFinset {n : ℕ} (a b : Fin n → ZMod 2) (k : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ (k : ℕ) < (j : ℕ) ∧ a j ≠ b j

private lemma mem_leftDiffFinset {n : ℕ} {a b : Fin n → ZMod 2} {k j : Fin n} :
    j ∈ leftDiffFinset a b k ↔ (j : ℕ) < (k : ℕ) ∧ a j ≠ b j := by
  classical
  simp [leftDiffFinset]

private lemma mem_rightDiffFinset {n : ℕ} {a b : Fin n → ZMod 2} {k j : Fin n} :
    j ∈ rightDiffFinset a b k ↔ (k : ℕ) < (j : ℕ) ∧ a j ≠ b j := by
  classical
  simp [rightDiffFinset]

private lemma leftDiffFinset_mid_eq {n : ℕ} {a b : Fin n → ZMod 2} {k : Fin n}
    (hS : (leftDiffFinset a b k).Nonempty) :
    let m := (leftDiffFinset a b k).max' hS
    ∀ j : Fin n, (m : ℕ) < (j : ℕ) → (j : ℕ) < (k : ℕ) → a j = b j := by
  intro m j hj1 hj2
  by_contra hjne
  have hj_mem : j ∈ leftDiffFinset a b k := mem_leftDiffFinset.mpr ⟨hj2, hjne⟩
  have hj_le : j ≤ m := Finset.le_max' _ j hj_mem
  exact absurd hj1 (not_lt_of_ge hj_le)

private lemma leftDiffFinset_max'_eq {n : ℕ} {a b : Fin n → ZMod 2} {k t : Fin n}
    (ht_lt : (t : ℕ) < (k : ℕ)) (ht_ne : a t ≠ b t)
    (hmid : ∀ j : Fin n, (t : ℕ) < (j : ℕ) → (j : ℕ) < (k : ℕ) → a j = b j)
    (hS : (leftDiffFinset a b k).Nonempty) :
    (leftDiffFinset a b k).max' hS = t := by
  have ht_mem : t ∈ leftDiffFinset a b k := mem_leftDiffFinset.mpr ⟨ht_lt, ht_ne⟩
  refine le_antisymm ?_ (Finset.le_max' _ t ht_mem)
  refine Finset.max'_le _ _ _ fun j hj ↦ ?_
  rcases mem_leftDiffFinset.mp hj with ⟨hjk, hjne⟩
  by_contra hjt
  exact hjne (hmid j (by omega) hjk)

private lemma rightDiffFinset_mid_eq {n : ℕ} {a b : Fin n → ZMod 2} {k : Fin n}
    (hR : (rightDiffFinset a b k).Nonempty) :
    let r := (rightDiffFinset a b k).min' hR
    ∀ j : Fin n, (k : ℕ) < (j : ℕ) → (j : ℕ) < (r : ℕ) → a j = b j := by
  intro r j hj1 hj2
  by_contra hjne
  have hj_mem : j ∈ rightDiffFinset a b k := mem_rightDiffFinset.mpr ⟨hj1, hjne⟩
  have hj_ge : r ≤ j := Finset.min'_le _ j hj_mem
  exact absurd hj2 (not_lt_of_ge hj_ge)

private lemma rightDiffFinset_min'_eq {n : ℕ} {a b : Fin n → ZMod 2} {k r0 : Fin n}
    (hr_gt : (k : ℕ) < (r0 : ℕ)) (hr_ne : a r0 ≠ b r0)
    (hmid : ∀ j : Fin n, (k : ℕ) < (j : ℕ) → (j : ℕ) < (r0 : ℕ) → a j = b j)
    (hR : (rightDiffFinset a b k).Nonempty) :
    (rightDiffFinset a b k).min' hR = r0 := by
  have hr_mem : r0 ∈ rightDiffFinset a b k := mem_rightDiffFinset.mpr ⟨hr_gt, hr_ne⟩
  refine le_antisymm (Finset.min'_le _ r0 hr_mem) ?_
  refine Finset.le_min' _ _ _ fun j hj ↦ ?_
  rcases mem_rightDiffFinset.mp hj with ⟨hkj, hjne⟩
  by_contra hjr
  exact hjne (hmid j hkj (by omega))

private lemma isTypeBlock_of_interval {n : ℕ} {a b : Fin n → ZMod 2} {α : ZMod 2}
    {m r : Fin n} (hmr : (m : ℕ) < (r : ℕ)) (hma : a m = α) (hmb : b m = 1 - α)
    (hrne : a r ≠ b r)
    (hmid : ∀ j : Fin n, (m : ℕ) < (j : ℕ) → (j : ℕ) < (r : ℕ) → a j = b j) :
    IsTypeBlock α (a r) ((r : ℕ) - (m : ℕ) - 1)
      (seqPairWindow a b ((r : ℕ) - (m : ℕ) - 1) m) := by
  rw [isTypeBlock_seqPairWindow_iff]
  refine ⟨hma, hmb, ?_, ?_, ?_⟩
  · rw [fin_eq_of_val_eq (Nat.mod_lt _ m.pos) r (by
      rw [show (m : ℕ) + ((r : ℕ) - (m : ℕ) - 1 + 1) = (r : ℕ) by omega,
        Nat.mod_eq_of_lt r.isLt])]
  · rw [fin_eq_of_val_eq (Nat.mod_lt _ m.pos) r (by
      rw [show (m : ℕ) + ((r : ℕ) - (m : ℕ) - 1 + 1) = (r : ℕ) by omega,
        Nat.mod_eq_of_lt r.isLt])]
    exact zmod_two_ne_of_eq hrne
  · intro c
    have hlt_n : (m : ℕ) + ((c : ℕ) + 1) < n := by
      have := c.isLt
      have := r.isLt
      omega
    let j : Fin n := ⟨(m : ℕ) + ((c : ℕ) + 1), hlt_n⟩
    rw [fin_eq_of_val_eq (Nat.mod_lt _ m.pos) j (Nat.mod_eq_of_lt hlt_n)]
    exact hmid j (by dsimp [j]; omega) (by have := c.isLt; dsimp [j]; omega)

private noncomputable def shiftDiffInvFun {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ZMod 2}
    (ha : a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hb : b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) :
    { k : Fin n // (binaryEval a - binaryEval b).testBit (k : ℕ) = true } → BlockLhs a b :=
  fun ⟨k, hk⟩ ↦
    let hlt := binaryEval_lt_of_last hn ha hb
    let S := leftDiffFinset a b k
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    if hne : a k ≠ b k then
      if hS : S.Nonempty then
        let m := S.max' hS
        have hm_lt : (m : ℕ) < (k : ℕ) := (mem_leftDiffFinset.mp (Finset.max'_mem S hS)).1
        have hm_ne : a m ≠ b m := (mem_leftDiffFinset.mp (Finset.max'_mem S hS)).2
        have hmid := leftDiffFinset_mid_eq hS
        have hm_10 : a m = 1 ∧ b m = 0 := by
          have hkbit : ¬ prefixEval a (k : ℕ) < prefixEval b (k : ℕ) := by
            have htb := (testBit_sub_binaryEval_iff hlt k).mp hk
            simpa [hne] using htb
          rcases zmod_two_eq_zero_or_one (a m) with ham | ham <;>
            rcases zmod_two_eq_zero_or_one (b m) with hbm | hbm
          · exact absurd (ham.trans hbm.symm) hm_ne
          · have hlt_ab := prefixEval_lt_of_one_zero m.isLt hm_lt (by simpa [Fin.eta] using hbm)
              (by simpa [Fin.eta] using ham) (fun j hj1 hj2 ↦ (hmid j hj1 hj2).symm)
            exact absurd hlt_ab hkbit
          · exact ⟨ham, hbm⟩
          · exact absurd (ham.trans hbm.symm) hm_ne
        let l : Fin n := ⟨(k : ℕ) - (m : ℕ) - 1, by omega⟩
        have hwin : IsTypeBlock 1 (a k) (l : ℕ) (seqPairWindow a b (l : ℕ) m) :=
          isTypeBlock_of_interval hm_lt hm_10.1 (by simp [hm_10.2]) hne hmid
        Sum.inl ⟨l, ⟨m, ⟨a k, hwin⟩⟩⟩
      else
        have hall : ∀ j : Fin n, (j : ℕ) < (k : ℕ) → a j = b j := by
          intro j hj
          by_contra hjne
          exact hS ⟨j, mem_leftDiffFinset.mpr ⟨hj, hjne⟩⟩
        have hwin : IsTypeBlock 1 (a k) (k : ℕ) (seqPairWindow a b (k : ℕ) last) := by
          rw [isTypeBlock_seqPairWindow_iff]
          refine ⟨ha, by dsimp [last]; rw [hb]; decide, ?_, ?_, ?_⟩
          · rw [fin_eq_of_val_eq (Nat.mod_lt _ last.pos) k (by
              rw [show (last : ℕ) + ((k : ℕ) + 1) = (k : ℕ) + n by simp [last]; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])]
          · rw [fin_eq_of_val_eq (Nat.mod_lt _ last.pos) k (by
              rw [show (last : ℕ) + ((k : ℕ) + 1) = (k : ℕ) + n by simp [last]; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])]
            exact zmod_two_ne_of_eq hne
          · intro c
            let j : Fin n := ⟨(c : ℕ), lt_trans c.isLt k.isLt⟩
            rw [fin_eq_of_val_eq (Nat.mod_lt _ last.pos) j (by
              rw [show (last : ℕ) + ((c : ℕ) + 1) = (c : ℕ) + n by simp [last]; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])]
            exact hall j c.isLt
        Sum.inl ⟨k, ⟨last, ⟨a k, hwin⟩⟩⟩
    else
      have hkeq : a k = b k := not_not.mp hne
      have hkbit : prefixEval a (k : ℕ) < prefixEval b (k : ℕ) := by
        have htb := (testBit_sub_binaryEval_iff hlt k).mp hk
        simpa [hne] using htb
      have hS : S.Nonempty := by
        by_contra hEmp
        have hall : ∀ j : Fin n, (j : ℕ) < (k : ℕ) → a j = b j := by
          intro j hj
          by_contra hjne
          exact hEmp ⟨j, mem_leftDiffFinset.mpr ⟨hj, hjne⟩⟩
        rw [prefixEval_eq_of_forall_lt hall] at hkbit
        exact lt_irrefl _ hkbit
      let m := S.max' hS
      have hm_lt : (m : ℕ) < (k : ℕ) := (mem_leftDiffFinset.mp (Finset.max'_mem S hS)).1
      have hm_ne : a m ≠ b m := (mem_leftDiffFinset.mp (Finset.max'_mem S hS)).2
      have hmid_l := leftDiffFinset_mid_eq hS
      have hm_01 : a m = 0 ∧ b m = 1 := by
        rcases zmod_two_eq_zero_or_one (a m) with ham | ham <;>
          rcases zmod_two_eq_zero_or_one (b m) with hbm | hbm
        · exact absurd (ham.trans hbm.symm) hm_ne
        · exact ⟨ham, hbm⟩
        · have hlt_ba := prefixEval_lt_of_one_zero m.isLt hm_lt (by simpa [Fin.eta] using ham)
            (by simpa [Fin.eta] using hbm) hmid_l
          exact absurd (lt_trans hlt_ba hkbit) (lt_irrefl _)
        · exact absurd (ham.trans hbm.symm) hm_ne
      let R := rightDiffFinset a b k
      have hlast_ne : a last ≠ b last := by rw [ha, hb]; decide
      have hk_lt_last : (k : ℕ) < (last : ℕ) := by
        have hk_ne_last : k ≠ last := fun h ↦ by subst h; exact hne hlast_ne
        have := k.isLt
        have : (k : ℕ) ≠ n - 1 := fun h ↦ hk_ne_last (Fin.ext h)
        simp only [last]
        omega
      have hR : R.Nonempty := ⟨last, mem_rightDiffFinset.mpr ⟨hk_lt_last, hlast_ne⟩⟩
      let r := R.min' hR
      have hr_gt : (k : ℕ) < (r : ℕ) := (mem_rightDiffFinset.mp (Finset.min'_mem R hR)).1
      have hr_ne : a r ≠ b r := (mem_rightDiffFinset.mp (Finset.min'_mem R hR)).2
      have hmid_r := rightDiffFinset_mid_eq hR
      have hmid_full : ∀ j : Fin n, (m : ℕ) < (j : ℕ) → (j : ℕ) < (r : ℕ) → a j = b j := by
        intro j hj1 hj2
        rcases lt_trichotomy (j : ℕ) (k : ℕ) with hjk | hjk | hjk
        · exact hmid_l j hj1 hjk
        · have : j = k := Fin.ext hjk
          subst this
          exact hkeq
        · exact hmid_r j hjk hj2
      let l : Fin n := ⟨(r : ℕ) - (m : ℕ) - 1, by omega⟩
      let i : Fin (l : ℕ) := ⟨(k : ℕ) - (m : ℕ) - 1, by simp [l]; omega⟩
      have hwin : IsTypeBlock 0 (a r) (l : ℕ) (seqPairWindow a b (l : ℕ) m) :=
        isTypeBlock_of_interval (by omega) hm_01.1 (by simp [hm_01.2]) hr_ne hmid_full
      Sum.inr ⟨l, ⟨m, ⟨a r, hwin⟩⟩, i⟩

private lemma heq_blockSubtype {n : ℕ} (a b : Fin n → ZMod 2) (α : ZMod 2)
    {l₁ l₂ : Fin n} (hl : l₁ = l₂)
    {t₁ : { t : Fin n //
        ∃ β : ZMod 2, IsTypeBlock α β (l₁ : ℕ) (seqPairWindow a b (l₁ : ℕ) t) }}
    {t₂ : { t : Fin n //
        ∃ β : ZMod 2, IsTypeBlock α β (l₂ : ℕ) (seqPairWindow a b (l₂ : ℕ) t) }}
    (ht : (t₁ : Fin n) = (t₂ : Fin n)) : HEq t₁ t₂ := by
  subst hl
  exact heq_of_eq (Subtype.ext ht)

private lemma heq_fin_of_val_eq {l₁ l₂ : ℕ} (hl : l₁ = l₂) {i₁ : Fin l₁} {i₂ : Fin l₂}
    (hi : (i₁ : ℕ) = (i₂ : ℕ)) : HEq i₁ i₂ := by
  subst hl
  exact heq_of_eq (Fin.ext hi)

private lemma shiftDiff_left_inv {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ZMod 2}
    (ha : a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hb : b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0)
    (x : BlockLhs a b) :
    let toFun : BlockLhs a b →
        { k : Fin n // (binaryEval a - binaryEval b).testBit (k : ℕ) = true }
      | Sum.inl ⟨l, ⟨t, ht⟩⟩ =>
        ⟨⟨((t : ℕ) + (l : ℕ) + 1) % n, Nat.mod_lt _ hn⟩, isTypeBlock_one_testBit hn ha hb ht⟩
      | Sum.inr ⟨_, ⟨t, ht⟩, i⟩ =>
        ⟨⟨((t : ℕ) + (i : ℕ) + 1) % n, Nat.mod_lt _ hn⟩, isTypeBlock_zero_testBit hn ha hb ht i⟩
    shiftDiffInvFun hn ha hb (toFun x) = x := by
  intro toFun
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  rcases x with ⟨l, ⟨t, β, hβ⟩⟩ | ⟨l, ⟨t, β, hβ⟩, i⟩
  · dsimp only [toFun, shiftDiffInvFun]
    have hspec := isTypeBlock_seqPairWindow_iff.mp hβ
    rcases hspec with ⟨ht0, ht1, hlast0, hlast1, hmid⟩
    let k : Fin n := ⟨((t : ℕ) + (l : ℕ) + 1) % n, Nat.mod_lt _ hn⟩
    have hk_ne : a k ≠ b k := by
      rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) k (by simp [k, Nat.add_assoc])] at hlast0 hlast1
      rw [hlast0, hlast1]
      rcases zmod_two_eq_zero_or_one β with rfl | rfl <;> decide
    rw [dite_eq_left hk_ne]
    by_cases htLast : (t : ℕ) = n - 1
    · have hk_val : (k : ℕ) = (l : ℕ) := by
        simp only [k, htLast]
        rw [show n - 1 + (l : ℕ) + 1 = (l : ℕ) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt l.isLt]
      have hS_emp : ¬ (leftDiffFinset a b k).Nonempty := by
        rintro ⟨j, hj⟩
        rcases mem_leftDiffFinset.mp hj with ⟨hjk, hjne⟩
        have hc := hmid ⟨(j : ℕ), by omega⟩
        have hmod : ((t : ℕ) + ((j : ℕ) + 1)) % n = (j : ℕ) := by
          rw [htLast, show n - 1 + ((j : ℕ) + 1) = (j : ℕ) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.isLt]
        rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) j hmod] at hc
        exact hjne hc
      rw [dite_eq_right hS_emp]
      congr 1
      have hl_eq : k = l := Fin.ext hk_val
      have ht_eq : last = t := Fin.ext htLast.symm
      exact Sigma.ext hl_eq (heq_blockSubtype a b 1 hl_eq ht_eq)
    · have hbound : (t : ℕ) + (l : ℕ) + 1 < n := isTypeBlock_window_bounds hn ha hb hβ htLast
      have hk_val : (k : ℕ) = (t : ℕ) + (l : ℕ) + 1 := by simp [k, Nat.mod_eq_of_lt hbound]
      have ht_ne : a t ≠ b t := by rw [ht0, ht1]; decide
      have hmid_t : ∀ j : Fin n, (t : ℕ) < (j : ℕ) → (j : ℕ) < (k : ℕ) → a j = b j :=
        fun j hj1 hj2 ↦ eq_of_isTypeBlock_mid hmid hj1 (by omega)
      have hS_ne : (leftDiffFinset a b k).Nonempty := ⟨t, mem_leftDiffFinset.mpr ⟨by omega, ht_ne⟩⟩
      rw [dite_eq_left hS_ne]
      have hm_eq : (leftDiffFinset a b k).max' hS_ne = t :=
        leftDiffFinset_max'_eq (by omega) ht_ne hmid_t hS_ne
      have hl_eq : (⟨(k : ℕ) - ((leftDiffFinset a b k).max' hS_ne : ℕ) - 1, by omega⟩ : Fin n) =
          l := by
        refine Fin.ext ?_
        simp only [hm_eq, hk_val]
        omega
      congr 1
      exact Sigma.ext hl_eq (heq_blockSubtype a b 1 hl_eq hm_eq)
  · dsimp only [toFun, shiftDiffInvFun]
    have hspec := isTypeBlock_seqPairWindow_iff.mp hβ
    rcases hspec with ⟨ht0, ht1, hlast0, hlast1, hmid⟩
    have hneLast : (t : ℕ) ≠ n - 1 := by
      intro hEq
      have htfin : t = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hEq
      rw [htfin, ha] at ht0
      exact absurd ht0 (by decide)
    have hbound : (t : ℕ) + (l : ℕ) + 1 < n := isTypeBlock_window_bounds hn ha hb hβ hneLast
    have hki_lt : (t : ℕ) + (i : ℕ) + 1 < n := by
      have := i.isLt
      omega
    let k : Fin n := ⟨((t : ℕ) + (i : ℕ) + 1) % n, Nat.mod_lt _ hn⟩
    have hk_val : (k : ℕ) = (t : ℕ) + (i : ℕ) + 1 := by simp [k, Nat.mod_eq_of_lt hki_lt]
    have hk_eq : a k = b k := by
      have hc := hmid i
      rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) k (by simp [k, Nat.add_assoc])] at hc
      exact hc
    rw [dite_eq_right (not_not.mpr hk_eq)]
    have ht_ne : a t ≠ b t := by rw [ht0, ht1]; decide
    have hmid_l : ∀ j : Fin n, (t : ℕ) < (j : ℕ) → (j : ℕ) < (k : ℕ) → a j = b j :=
      fun j hj1 hj2 ↦ eq_of_isTypeBlock_mid hmid hj1 (by omega)
    have hm_eq : ∀ hS : (leftDiffFinset a b k).Nonempty,
        (leftDiffFinset a b k).max' hS = t := fun hS ↦
      leftDiffFinset_max'_eq (by omega) ht_ne hmid_l hS
    let r0 : Fin n := ⟨(t : ℕ) + (l : ℕ) + 1, hbound⟩
    have hr0_gt : (k : ℕ) < (r0 : ℕ) := by
      have := i.isLt
      simp only [r0, hk_val]
      omega
    have hr0_ne : a r0 ≠ b r0 := by
      rw [fin_eq_of_val_eq (Nat.mod_lt _ t.pos) r0 (by
        dsimp [r0]; rw [← Nat.add_assoc, Nat.mod_eq_of_lt hbound])] at hlast0 hlast1
      rw [hlast0, hlast1]
      rcases zmod_two_eq_zero_or_one β with rfl | rfl <;> decide
    have hmid_r : ∀ j : Fin n, (k : ℕ) < (j : ℕ) → (j : ℕ) < (r0 : ℕ) → a j = b j :=
      fun j hj1 hj2 ↦ eq_of_isTypeBlock_mid hmid (by omega) (by simp [r0] at hj2; omega)
    have hr_eq : ∀ hR : (rightDiffFinset a b k).Nonempty,
        (rightDiffFinset a b k).min' hR = r0 := fun hR ↦
      rightDiffFinset_min'_eq hr0_gt hr0_ne hmid_r hR
    have hl_eq : ∀ hR hS,
        (⟨((rightDiffFinset a b k).min' hR : ℕ) -
          ((leftDiffFinset a b k).max' hS : ℕ) - 1, by omega⟩ : Fin n) = l := by
      intro hR hS
      refine Fin.ext ?_
      simp only [hr_eq hR, hm_eq hS, r0]
      omega
    congr 1
    refine Sigma.ext (hl_eq _ _) ?_
    have hprod_eq : ∀ {A₁ A₂ B₁ B₂ : Type} {a₁ : A₁} {a₂ : A₂} {b₁ : B₁} {b₂ : B₂},
        A₁ = A₂ → B₁ = B₂ → HEq a₁ a₂ → HEq b₁ b₂ → HEq (a₁, b₁) (a₂, b₂) := by
      rintro A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂ rfl rfl ha_heq hb_heq
      rw [eq_of_heq ha_heq, eq_of_heq hb_heq]
    refine hprod_eq
      (congrArg (fun l' : Fin n ↦ { t : Fin n //
        ∃ β : ZMod 2, IsTypeBlock 0 β (l' : ℕ) (seqPairWindow a b (l' : ℕ) t) }) (hl_eq _ _))
      (congrArg (fun l' : Fin n ↦ Fin (l' : ℕ)) (hl_eq _ _))
      (heq_blockSubtype a b 0 (hl_eq _ _) (by simpa using hm_eq _))
      (heq_fin_of_val_eq (congrArg Fin.val (hl_eq _ _)) (by
        change (k : ℕ) - ((leftDiffFinset a b k).max' _ : ℕ) - 1 = (i : ℕ)
        rw [hm_eq _, hk_val]
        omega))

private lemma shiftDiff_right_inv {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ZMod 2}
    (ha : a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hb : b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0)
    (y : { k : Fin n // (binaryEval a - binaryEval b).testBit (k : ℕ) = true }) :
    let toFun : BlockLhs a b →
        { k : Fin n // (binaryEval a - binaryEval b).testBit (k : ℕ) = true }
      | Sum.inl ⟨l, ⟨t, ht⟩⟩ =>
        ⟨⟨((t : ℕ) + (l : ℕ) + 1) % n, Nat.mod_lt _ hn⟩, isTypeBlock_one_testBit hn ha hb ht⟩
      | Sum.inr ⟨_, ⟨t, ht⟩, i⟩ =>
        ⟨⟨((t : ℕ) + (i : ℕ) + 1) % n, Nat.mod_lt _ hn⟩, isTypeBlock_zero_testBit hn ha hb ht i⟩
    toFun (shiftDiffInvFun hn ha hb y) = y := by
  intro toFun
  rcases y with ⟨k, hk⟩
  dsimp only [shiftDiffInvFun]
  split_ifs with hne hS
  · dsimp only [toFun]
    refine Subtype.ext (Fin.ext ?_)
    have hm_lt : ((leftDiffFinset a b k).max' hS : ℕ) < (k : ℕ) :=
      (mem_leftDiffFinset.mp (Finset.max'_mem _ hS)).1
    simp only
    rw [show ((leftDiffFinset a b k).max' hS : ℕ) + ((k : ℕ) -
        ((leftDiffFinset a b k).max' hS : ℕ) - 1) + 1 = (k : ℕ) by omega,
      Nat.mod_eq_of_lt k.isLt]
  · dsimp only [toFun]
    refine Subtype.ext (Fin.ext ?_)
    simp only
    rw [show n - 1 + (k : ℕ) + 1 = (k : ℕ) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.isLt]
  · dsimp only [toFun]
    refine Subtype.ext (Fin.ext ?_)
    simp only
    have hsub : ∀ hs : (leftDiffFinset a b k).Nonempty,
        (((leftDiffFinset a b k).max' hs : ℕ) + ((k : ℕ) -
          ((leftDiffFinset a b k).max' hs : ℕ) - 1) + 1) % n = (k : ℕ) := by
      intro hs
      have hm_lt := (mem_leftDiffFinset.mp (Finset.max'_mem _ hs)).1
      rw [show ((leftDiffFinset a b k).max' hs : ℕ) + ((k : ℕ) -
          ((leftDiffFinset a b k).max' hs : ℕ) - 1) + 1 = (k : ℕ) by omega,
        Nat.mod_eq_of_lt k.isLt]
    exact hsub _

/-- When the highest-order column of `(a, b)` is `(1, 0)`, the `2`-adic Hamming weight of
`binaryEval a - binaryEval b` equals `pairG a b`. -/
theorem popcount_sub_binaryEval_eq_pairG {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ZMod 2}
    (ha : a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hb : b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) :
    (binaryEval a - binaryEval b).popcount = pairG a b := by
  classical
  set d := binaryEval a - binaryEval b
  have hd_lt : d < 2 ^ n := lt_of_le_of_lt (Nat.sub_le _ _) (binaryEval_lt_two_pow a)
  let eBits : { k : Fin n // d.testBit (k : ℕ) = true } ≃ Finset.equivBitIndices d :=
    { toFun := fun k ↦ ⟨(k : ℕ), by simp [Finset.equivBitIndices_apply, k.2]⟩
      invFun := fun j ↦
        ⟨⟨(j : ℕ), by
          have hj : d.testBit (j : ℕ) = true := by
            simpa [Finset.equivBitIndices_apply] using j.2
          have hpow : 2 ^ (j : ℕ) ≤ d := Nat.ge_two_pow_of_testBit hj
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hpow hd_lt)⟩,
        by simpa [Finset.equivBitIndices_apply] using j.2⟩
      left_inv := fun k ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun j ↦ Subtype.ext rfl }
  have hcard_bits : d.popcount = Fintype.card { k : Fin n // d.testBit (k : ℕ) = true } := by
    rw [Nat.popcount_def, ← Fintype.card_coe (Finset.equivBitIndices d)]
    exact (Fintype.card_congr eBits).symm
  let toFun : BlockLhs a b → { k : Fin n // d.testBit (k : ℕ) = true }
    | Sum.inl ⟨l, ⟨t, ht⟩⟩ =>
      ⟨⟨((t : ℕ) + (l : ℕ) + 1) % n, Nat.mod_lt _ hn⟩, isTypeBlock_one_testBit hn ha hb ht⟩
    | Sum.inr ⟨l, ⟨t, ht⟩, i⟩ =>
      ⟨⟨((t : ℕ) + (i : ℕ) + 1) % n, Nat.mod_lt _ hn⟩, isTypeBlock_zero_testBit hn ha hb ht i⟩
  let equiv : BlockLhs a b ≃ { k : Fin n // d.testBit (k : ℕ) = true } :=
    { toFun := toFun
      invFun := shiftDiffInvFun hn ha hb
      left_inv := shiftDiff_left_inv hn ha hb
      right_inv := shiftDiff_right_inv hn ha hb }
  rw [hcard_bits, ← Fintype.card_congr equiv]
  simp only [BlockLhs, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  have hleft_sum : (∑ l : Fin n, Fintype.card { t : Fin n // ∃ β : ZMod 2,
      IsTypeBlock 1 β (l : ℕ) (seqPairWindow a b (l : ℕ) t) }) =
      ∑ l ∈ Finset.range n, (blockTypeCount a b 1 0 l + blockTypeCount a b 1 1 l) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun t : Fin n ↦
        ∃ β : ZMod 2, IsTypeBlock 1 β (l : ℕ) (seqPairWindow a b (l : ℕ) t)) =
        (Finset.univ.filter fun t : Fin n ↦
          IsTypeBlock 1 0 (l : ℕ) (seqPairWindow a b (l : ℕ) t) ∨
            IsTypeBlock 1 1 (l : ℕ) (seqPairWindow a b (l : ℕ) t)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_isTypeBlock_iff_or]
    rw [hfilt, card_subtype_exists_isTypeBlock]
  have hright_sum : (∑ l : Fin n, Fintype.card { t : Fin n // ∃ β : ZMod 2,
      IsTypeBlock 0 β (l : ℕ) (seqPairWindow a b (l : ℕ) t) } * (l : ℕ)) =
      ∑ l ∈ Finset.range n, l * (blockTypeCount a b 0 0 l + blockTypeCount a b 0 1 l) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun t : Fin n ↦
        ∃ β : ZMod 2, IsTypeBlock 0 β (l : ℕ) (seqPairWindow a b (l : ℕ) t)) =
        (Finset.univ.filter fun t : Fin n ↦
          IsTypeBlock 0 0 (l : ℕ) (seqPairWindow a b (l : ℕ) t) ∨
            IsTypeBlock 0 1 (l : ℕ) (seqPairWindow a b (l : ℕ) t)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_isTypeBlock_iff_or]
    rw [hfilt, card_subtype_exists_isTypeBlock]
  rw [hleft_sum, hright_sum, pairG_def, add_comm]

/-- For distinct length-`n` binary sequences `a` and `b` (`2 ≤ n`) sharing at least one `(1, 0)`
column, `pairArithCorr a b = n - 2 * pairG a b`. -/
theorem pairArithCorr_eq_sub_two_mul_pairG {n : ℕ} (hn : 2 ≤ n) {a b : Fin n → ZMod 2}
    (hab : a ≠ b) (h10 : ∃ j : Fin n, a j = 1 ∧ b j = 0) :
    pairArithCorr a b = (n : ℤ) - 2 * (pairG a b : ℤ) := by
  obtain ⟨j, hj1, hj0⟩ := h10
  have hn1 : 1 ≤ n := by omega
  let s := (j : ℕ) + 1
  let a' := seqShift a s
  let b' := seqShift b s
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩
  have hmod : ((last : ℕ) + s) % n = (j : ℕ) := by
    rw [show (last : ℕ) + s = (j : ℕ) + n by simp [last, s]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have ha' : a' last = 1 := by
    simpa [a', seqShift_apply, fin_eq_of_val_eq (Nat.mod_lt _ last.pos) j hmod] using hj1
  have hb' : b' last = 0 := by
    simpa [b', seqShift_apply, fin_eq_of_val_eq (Nat.mod_lt _ last.pos) j hmod] using hj0
  have hne : binaryEval b' ≠ binaryEval a' :=
    fun h ↦ hab (seqShift_injective s (binaryEval_injective h.symm))
  have hlt : binaryEval b' < binaryEval a' :=
    lt_of_le_of_ne (binaryEval_lt_of_last hn1 ha' hb').le hne
  rw [← pairArithCorr_seqShift a b s, pairArithCorr_of_gt hlt,
    popcount_sub_binaryEval_eq_pairG hn1 ha' hb', pairG_seqShift]

end TheoremOne

/-! ### Autocorrelation specialization -/

section AutocorrelationFormula

/-- If a binary sequence `a` differs from its cyclic shift `seqShift a τ`, then there exists an
index `j : Fin n` with `(a j, seqShift a τ j) = (1, 0)`. -/
theorem exists_col_one_zero_seqShift_of_ne {n : ℕ} {a : Fin n → ZMod 2} {τ : ℕ}
    (h : a ≠ seqShift a τ) : ∃ j : Fin n, a j = 1 ∧ seqShift a τ j = 0 := by
  classical
  by_contra hnone
  push Not at hnone
  let sA := Finset.univ.filter fun j : Fin n ↦ a j = 1
  let sB := Finset.univ.filter fun j : Fin n ↦ seqShift a τ j = 1
  have hcard : sB.card = sA.card := by
    simp only [sA, sB, Finset.card_filter]
    refine Fintype.sum_equiv (finShiftPerm n τ) _ _ fun j ↦ ?_
    rw [seqShift_apply_finShiftPerm]
  have hsub : sA ⊆ sB := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases zmod_two_eq_zero_or_one (seqShift a τ j) with h0 | h1
    · exact absurd h0 (hnone j hj.2)
    · exact h1
  have heq : sA = sB := Finset.eq_of_subset_of_card_le hsub hcard.le
  apply h
  ext j
  have hj_iff : a j = 1 ↔ seqShift a τ j = 1 := by
    have hj := Finset.ext_iff.mp heq j
    simpa only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] using hj
  rcases zmod_two_eq_zero_or_one (a j) with ha0 | ha1 <;>
    rcases zmod_two_eq_zero_or_one (seqShift a τ j) with hb0 | hb1
  · exact ha0.trans hb0.symm
  · exact absurd (hj_iff.mpr hb1) (by rw [ha0]; decide)
  · exact absurd (hj_iff.mp ha1) (by rw [hb0]; decide)
  · exact ha1.trans hb1.symm

/-- For `2 ≤ n` and any length-`n` binary sequence `a` with `a ≠ seqShift a τ`,
`arithAutocorr a τ = n - 2 * pairG a (seqShift a τ)`. -/
theorem arithAutocorr_eq_sub_two_mul_pairG {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ZMod 2} {τ : ℕ}
    (h : a ≠ seqShift a τ) :
    arithAutocorr a τ = (n : ℤ) - 2 * (pairG a (seqShift a τ) : ℤ) := by
  rw [arithAutocorr_def]
  exact pairArithCorr_eq_sub_two_mul_pairG hn h (exists_col_one_zero_seqShift_of_ne h)

/-- For `2 ≤ n` and a minimal-period length-`n` binary sequence `a`, at any shift `1 ≤ τ < n`,
`arithAutocorr a τ = n - 2 * pairG a (seqShift a τ)`. -/
theorem arithAutocorr_eq_sub_two_mul_pairG_of_hasMinimalPeriod {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ZMod 2} (ha : HasMinimalPeriod a) {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < n) :
    arithAutocorr a τ = (n : ℤ) - 2 * (pairG a (seqShift a τ) : ℤ) :=
  arithAutocorr_eq_sub_two_mul_pairG hn (hasMinimalPeriod_iff.mp ha τ hτ₁ hτ₂).symm

end AutocorrelationFormula

end Papers.arxiv_2211_16766
