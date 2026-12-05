module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas and Arne Winterhof,
   "Quaternary Legendre Pairs", arXiv:2212.10953 (dated 2022-12-21),
   https://arxiv.org/abs/2212.10953. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10953.Defs

/-!
# Computable Gaussian-Integer List Checker and Small Witnesses

Computable kernel-reducible Gaussian-integer pair checker (`isQuatPair`, `checkQuatSeqList`,
`pafList`, `pafPairAtList`, `checkQuatLPList`, `listPairSum`) for verifying explicit quaternary
sequences and quaternary Legendre pairs via `rfl`, together with soundness theorems linking
list-level checks to `IsQuaternarySeq`, `IsLegendrePair`, and entry sums on `ZMod ℓ → ℂ`, plus
kernel-verified witnesses for the length-`2` example `(exTwoA, exTwoB)` (`main.tex`, lines 100–102)
and the non-binary odd-length `ℓ = 3` witness `(oddExThreeA, oddExThreeB)`.
-/

public section

namespace Papers.arxiv_2212_10953

open ZMod
open scoped BigOperators

section ComputableChecker

private def pairToComplex (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma pairToComplex_add (p q : ℤ × ℤ) :
    pairToComplex (p.1 + q.1, p.2 + q.2) = pairToComplex p + pairToComplex q := by
  simp only [pairToComplex]
  push_cast
  ring

private lemma pairToComplex_add_vals (a b c d : ℤ) :
    pairToComplex (a + c, b + d) = pairToComplex (a, b) + pairToComplex (c, d) := by
  simp only [pairToComplex]
  push_cast
  ring

private lemma pairToComplex_mul_conj (a b : ℤ × ℤ) :
    pairToComplex (a.1 * b.1 + a.2 * b.2, a.2 * b.1 - a.1 * b.2) =
      pairToComplex a * star (pairToComplex b) := by
  simp only [pairToComplex, star_add, star_mul', Complex.star_def, Complex.conj_I, map_intCast]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- Boolean predicate checking whether an integer pair `(a, b) : ℤ × ℤ` represents a quaternary
unit in `{(1, 0), (-1, 0), (0, 1), (0, -1)}`. -/
@[expose] def isQuatPair (p : ℤ × ℤ) : Bool :=
  (p == (1, 0)) || (p == (-1, 0)) || (p == (0, 1)) || (p == (0, -1))

/-- Definitional unfolding of `isQuatPair`. -/
theorem isQuatPair_def (p : ℤ × ℤ) :
    isQuatPair p = ((p == (1, 0)) || (p == (-1, 0)) || (p == (0, 1)) || (p == (0, -1))) := rfl

private lemma isQuatPair_eq_true_iff (p : ℤ × ℤ) :
    isQuatPair p = true ↔ p = (1, 0) ∨ p = (-1, 0) ∨ p = (0, 1) ∨ p = (0, -1) := by
  simp [isQuatPair, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- Check whether `xs : List (ℤ × ℤ)` has length `ℓ` and consists solely of quaternary unit
Gaussian-integer pairs `(1, 0)`, `(-1, 0)`, `(0, 1)`, `(0, -1)`. -/
@[expose] def checkQuatSeqList (ℓ : ℕ) (xs : List (ℤ × ℤ)) : Bool :=
  (xs.length == ℓ) && xs.all isQuatPair

/-- Definitional unfolding of `checkQuatSeqList`. -/
theorem checkQuatSeqList_def (ℓ : ℕ) (xs : List (ℤ × ℤ)) :
    checkQuatSeqList ℓ xs = ((xs.length == ℓ) && xs.all isQuatPair) := rfl

/-- Single-argument structurally recursive pairwise addition helper. -/
@[expose] def pairAddRoundAux : Option (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | none, [] => []
  | some a, [] => [a]
  | none, a :: xs => pairAddRoundAux (some a) xs
  | some a, b :: xs => (a.1 + b.1, a.2 + b.2) :: pairAddRoundAux none xs

/-- Definitional unfolding of `pairAddRoundAux`. -/
theorem pairAddRoundAux_def (carry : Option (ℤ × ℤ)) (xs : List (ℤ × ℤ)) :
    pairAddRoundAux carry xs =
      match carry, xs with
      | none, [] => []
      | some a, [] => [a]
      | none, a :: xs => pairAddRoundAux (some a) xs
      | some a, b :: xs => (a.1 + b.1, a.2 + b.2) :: pairAddRoundAux none xs := by
  cases carry <;> cases xs <;> rfl

/-- Pairwise addition pass reducing a list of Gaussian-integer pairs by half in length. -/
@[expose] def pairAddRound (xs : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  pairAddRoundAux none xs

/-- Definitional unfolding of `pairAddRound`. -/
theorem pairAddRound_def (xs : List (ℤ × ℤ)) :
    pairAddRound xs = pairAddRoundAux none xs := rfl

/-- Sequential fallback sum of a list of Gaussian-integer pairs (used only at fuel `0`). -/
@[expose] def listPairSumSeq : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | p :: ps =>
    let q := listPairSumSeq ps
    (p.1 + q.1, p.2 + q.2)

/-- Definitional unfolding of `listPairSumSeq`. -/
theorem listPairSumSeq_def (xs : List (ℤ × ℤ)) :
    listPairSumSeq xs =
      match xs with
      | [] => (0, 0)
      | p :: ps =>
        let q := listPairSumSeq ps
        (p.1 + q.1, p.2 + q.2) := by
  cases xs <;> rfl

/-- Fuelled pairwise tree-reduction sum of a list of Gaussian-integer pairs (`O(log n)`
expression depth, purely structurally recursive on fuel `k`). -/
@[expose] def pairTreeSumAux : ℕ → List (ℤ × ℤ) → ℤ × ℤ
  | 0, xs => listPairSumSeq xs
  | k + 1, xs =>
    match xs with
    | [] => (0, 0)
    | [p] => p
    | _ :: _ :: _ => pairTreeSumAux k (pairAddRound xs)

/-- Definitional unfolding of `pairTreeSumAux`. -/
theorem pairTreeSumAux_def (k : ℕ) (xs : List (ℤ × ℤ)) :
    pairTreeSumAux k xs =
      match k with
      | 0 => listPairSumSeq xs
      | k + 1 =>
        match xs with
        | [] => (0, 0)
        | [p] => p
        | _ :: _ :: _ => pairTreeSumAux k (pairAddRound xs) := by
  cases k with
  | zero => rfl
  | succ k =>
    cases xs with
    | nil => rfl
    | cons _ rest =>
      cases rest <;> rfl

/-- Elementwise conjugate product list `[a_0 * conj(b_0), a_1 * conj(b_1), ...]`. -/
@[expose] def pairConjMulList : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | a :: as, b :: bs =>
    (a.1 * b.1 + a.2 * b.2, a.2 * b.1 - a.1 * b.2) :: pairConjMulList as bs
  | _, _ => []

/-- Definitional unfolding of `pairConjMulList`. -/
theorem pairConjMulList_def (as bs : List (ℤ × ℤ)) :
    pairConjMulList as bs =
      match as, bs with
      | a :: as, b :: bs =>
        (a.1 * b.1 + a.2 * b.2, a.2 * b.1 - a.1 * b.2) :: pairConjMulList as bs
      | _, _ => [] := by
  cases as <;> cases bs <;> rfl

/-- Computable conjugate inner product `∑ j, a_j * conj(b_j)` over aligned Gaussian-integer
pair lists. -/
@[expose] def pairConjDot (as bs : List (ℤ × ℤ)) : ℤ × ℤ :=
  pairTreeSumAux as.length (pairConjMulList as bs)

/-- Definitional unfolding of `pairConjDot`. -/
theorem pairConjDot_def (as bs : List (ℤ × ℤ)) :
    pairConjDot as bs = pairTreeSumAux as.length (pairConjMulList as bs) := rfl

/-- Computable Gaussian-integer periodic autocorrelation `PAF(xs, s)` of a list `xs` at lag
`s : ℕ`, computed via list rotation and logarithmic-depth tree summation. -/
@[expose] def pafList (xs : List (ℤ × ℤ)) (s : ℕ) : ℤ × ℤ :=
  let s' := s % xs.length
  pairConjDot xs (xs.drop s' ++ xs.take s')

/-- Definitional unfolding of `pafList`. -/
theorem pafList_def (xs : List (ℤ × ℤ)) (s : ℕ) :
    pafList xs s =
      let s' := s % xs.length
      pairConjDot xs (xs.drop s' ++ xs.take s') := rfl

/-- Computable Gaussian-integer periodic autocorrelation sum `PAF(xs, s) + PAF(ys, s)` at lag
`s : ℕ` for sequences represented as lists of pairs `(re, im) : ℤ × ℤ`. -/
@[expose] def pafPairAtList (xs ys : List (ℤ × ℤ)) (s : ℕ) : ℤ × ℤ :=
  let p := pafList xs s
  let q := pafList ys s
  (p.1 + q.1, p.2 + q.2)

/-- Definitional unfolding of `pafPairAtList`. -/
theorem pafPairAtList_def (xs ys : List (ℤ × ℤ)) (s : ℕ) :
    pafPairAtList xs ys s =
      let p := pafList xs s
      let q := pafList ys s
      (p.1 + q.1, p.2 + q.2) := rfl

/-- Structural recursion checking a boolean predicate `f` on the half-open interval
`[lo, lo + k)`. -/
@[expose] def checkRange (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => f lo && checkRange f (lo + 1) k

/-- Definitional unfolding of `checkRange`. -/
theorem checkRange_def (f : ℕ → Bool) (lo k : ℕ) :
    checkRange f lo k =
      match k with
      | 0 => true
      | k + 1 => f lo && checkRange f (lo + 1) k := by
  cases k <;> rfl

private lemma checkRange_eq_true (f : ℕ → Bool) (lo k : ℕ) :
    checkRange f lo k = true ↔ ∀ s, lo ≤ s → s < lo + k → f s = true := by
  induction k generalizing lo with
  | zero =>
    simp only [checkRange, Nat.add_zero, true_iff]
    intro s hs1 hs2
    omega
  | succ k ih =>
    rw [checkRange, Bool.and_eq_true, ih (lo + 1)]
    constructor
    · rintro ⟨hlo, hrest⟩ s hs1 hs2
      rcases eq_or_lt_of_le hs1 with rfl | hlt
      · exact hlo
      · exact hrest s hlt (by omega)
    · intro h
      exact ⟨h lo le_rfl (by omega), fun s hs1 hs2 ↦ h s (by omega) (by omega)⟩

/-- Computable checker verifying that `xs` and `ys` represent valid quaternary sequences of
length `ℓ` forming a Legendre pair (`PAF(xs, s) + PAF(ys, s) = -2` for `1 ≤ s ≤ ℓ / 2`). -/
@[expose] def checkQuatLPList (ℓ : ℕ) (xs ys : List (ℤ × ℤ)) : Bool :=
  checkQuatSeqList ℓ xs && checkQuatSeqList ℓ ys &&
    checkRange (fun s ↦ pafPairAtList xs ys s == (-2, 0)) 1 (ℓ / 2)

/-- Definitional unfolding of `checkQuatLPList`. -/
theorem checkQuatLPList_def (ℓ : ℕ) (xs ys : List (ℤ × ℤ)) :
    checkQuatLPList ℓ xs ys =
      (checkQuatSeqList ℓ xs && checkQuatSeqList ℓ ys &&
        checkRange (fun s ↦ pafPairAtList xs ys s == (-2, 0)) 1 (ℓ / 2)) := rfl

/-- Sum of a list of Gaussian-integer pairs `(re, im) : ℤ × ℤ`. -/
@[expose] def listPairSum (xs : List (ℤ × ℤ)) : ℤ × ℤ :=
  pairTreeSumAux xs.length xs

/-- Definitional unfolding of `listPairSum`. -/
theorem listPairSum_def (xs : List (ℤ × ℤ)) :
    listPairSum xs = pairTreeSumAux xs.length xs := rfl

private lemma pairToComplex_sum_pairAddRoundAux (carry : Option (ℤ × ℤ)) (xs : List (ℤ × ℤ)) :
    (∑ j ∈ Finset.range (pairAddRoundAux carry xs).length,
        pairToComplex ((pairAddRoundAux carry xs)[j]?.getD (0, 0))) =
      (carry.elim 0 pairToComplex) +
        ∑ j ∈ Finset.range xs.length, pairToComplex (xs[j]?.getD (0, 0)) := by
  induction xs generalizing carry with
  | nil =>
    cases carry with
    | none => simp [pairAddRoundAux]
    | some a => simp [pairAddRoundAux]
  | cons x xs ih =>
    cases carry with
    | none =>
      rw [pairAddRoundAux, ih (some x), List.length_cons, Finset.sum_range_succ']
      simp [add_comm]
    | some a =>
      rw [pairAddRoundAux, List.length_cons, Finset.sum_range_succ', List.length_cons,
        Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ,
        Option.elim_some]
      rw [ih none]
      simp only [Option.elim_none, zero_add, pairToComplex_add_vals]
      ring

private lemma pairToComplex_sum_pairAddRound (xs : List (ℤ × ℤ)) :
    (∑ j ∈ Finset.range (pairAddRound xs).length,
        pairToComplex ((pairAddRound xs)[j]?.getD (0, 0))) =
      ∑ j ∈ Finset.range xs.length, pairToComplex (xs[j]?.getD (0, 0)) := by
  simpa [pairAddRound] using pairToComplex_sum_pairAddRoundAux none xs

private lemma pairToComplex_listPairSumSeq (xs : List (ℤ × ℤ)) :
    pairToComplex (listPairSumSeq xs) =
      ∑ j ∈ Finset.range xs.length, pairToComplex (xs[j]?.getD (0, 0)) := by
  induction xs with
  | nil => simp [listPairSumSeq, pairToComplex]
  | cons p ps ih =>
    rw [listPairSumSeq, pairToComplex_add_vals, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

private lemma pairToComplex_pairTreeSumAux (k : ℕ) (xs : List (ℤ × ℤ)) :
    pairToComplex (pairTreeSumAux k xs) =
      ∑ j ∈ Finset.range xs.length, pairToComplex (xs[j]?.getD (0, 0)) := by
  induction k generalizing xs with
  | zero => exact pairToComplex_listPairSumSeq xs
  | succ k ih =>
    cases xs with
    | nil => simp [pairTreeSumAux, pairToComplex]
    | cons a rest =>
      cases rest with
      | nil => simp [pairTreeSumAux]
      | cons b rest' =>
        rw [pairTreeSumAux, ih (pairAddRound (a :: b :: rest')), pairToComplex_sum_pairAddRound]

private lemma pairToComplex_pairConjMulList (as bs : List (ℤ × ℤ)) (hlen : as.length = bs.length) :
    (∑ j ∈ Finset.range (pairConjMulList as bs).length,
        pairToComplex ((pairConjMulList as bs)[j]?.getD (0, 0))) =
      ∑ j ∈ Finset.range as.length,
        pairToComplex (as[j]?.getD (0, 0)) * star (pairToComplex (bs[j]?.getD (0, 0))) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [pairConjMulList] at hlen ⊢
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      rw [pairConjMulList, List.length_cons, Finset.sum_range_succ', List.length_cons,
        Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
      rw [ih bs hlen', pairToComplex_mul_conj]

private lemma pairToComplex_pairConjDot (as bs : List (ℤ × ℤ)) (hlen : as.length = bs.length) :
    pairToComplex (pairConjDot as bs) =
      ∑ j ∈ Finset.range as.length,
        pairToComplex (as[j]?.getD (0, 0)) * star (pairToComplex (bs[j]?.getD (0, 0))) := by
  rw [pairConjDot, pairToComplex_pairTreeSumAux, pairToComplex_pairConjMulList as bs hlen]

private lemma getElem?_drop_append_take (xs : List (ℤ × ℤ)) {s j : ℕ} (hj : j < xs.length) :
    (xs.drop (s % xs.length) ++ xs.take (s % xs.length))[j]? = xs[(j + s) % xs.length]? := by
  have hlen_pos : 0 < xs.length := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  set r := s % xs.length
  have hr : r < xs.length := Nat.mod_lt s hlen_pos
  have hdrop_len : (xs.drop r).length = xs.length - r := List.length_drop
  have hmod : (j + s) % xs.length = (j + r) % xs.length := by
    rw [Nat.add_mod, Nat.add_mod j r, Nat.mod_mod]
  rw [hmod]
  by_cases hlt : j < xs.length - r
  · rw [List.getElem?_append_left (by omega), List.getElem?_drop]
    have hidx : r + j = (j + r) % xs.length := by
      rw [Nat.mod_eq_of_lt (by omega), add_comm]
    rw [hidx]
  · rw [List.getElem?_append_right (by omega), hdrop_len, List.getElem?_take_of_lt (by omega)]
    have hidx : j - (xs.length - r) = (j + r) % xs.length := by
      have heq : j + r = xs.length + (j - (xs.length - r)) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hidx]

private lemma paf_ofListSeq_eq {ℓ : ℕ} [NeZero ℓ] (xs : List (ℤ × ℤ)) (hxs : xs.length = ℓ)
    (s : ℕ) : paf (ofListSeq ℓ xs) (s : ZMod ℓ) = pairToComplex (pafList xs s) := by
  have hpos : 0 < xs.length := hxs ▸ NeZero.pos ℓ
  have hr : s % xs.length ≤ xs.length := (Nat.mod_lt s hpos).le
  rw [pafList, pairToComplex_pairConjDot]
  · rw [paf_def, sum_zmod_eq_sum_range, hxs]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < ℓ := Finset.mem_range.mp hj
    have h1 : ofListSeq ℓ xs (j : ZMod ℓ) = pairToComplex (xs[j]?.getD (0, 0)) := by
      rw [ofListSeq_natCast_of_lt ℓ xs hj_lt]
      rfl
    have h2 : ofListSeq ℓ xs ((j : ZMod ℓ) + (s : ZMod ℓ)) =
        pairToComplex ((xs.drop (s % xs.length) ++ xs.take (s % xs.length))[j]?.getD (0, 0)) := by
      have hcast : (j : ZMod ℓ) + (s : ZMod ℓ) = ((j + s : ℕ) : ZMod ℓ) := by push_cast; rfl
      rw [hcast, ofListSeq_natCast, getElem?_drop_append_take xs (hxs ▸ hj_lt), hxs]
      rfl
    simp only [h1, h2, hxs]
  · simp only [List.length_append, List.length_drop, List.length_take]
    omega

/-- Extract `xs.length = ℓ` from `checkQuatSeqList ℓ xs = true`. -/
theorem length_of_checkQuatSeqList {ℓ : ℕ} {xs : List (ℤ × ℤ)}
    (h : checkQuatSeqList ℓ xs = true) : xs.length = ℓ := by
  rw [checkQuatSeqList_def, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- Soundness of `checkQuatSeqList`: any list accepted by `checkQuatSeqList ℓ xs` yields a
valid quaternary sequence `ofListSeq ℓ xs`. -/
theorem isQuaternarySeq_ofListSeq_of_check {ℓ : ℕ} [NeZero ℓ] {xs : List (ℤ × ℤ)}
    (h : checkQuatSeqList ℓ xs = true) : IsQuaternarySeq (ofListSeq ℓ xs) := by
  rw [checkQuatSeqList_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  intro j
  have hj : j.val < xs.length := hlen ▸ j.val_lt
  have hmem := hall xs[j.val] (List.getElem_mem hj)
  rw [isQuatPair_eq_true_iff] at hmem
  rw [ofListSeq_apply, List.getElem?_eq_getElem hj, Option.getD_some]
  rcases hmem with hp | hp | hp | hp <;> simp [hp]

/-- Extract `IsQuaternarySeq (ofListSeq ℓ xs)` from `checkQuatLPList ℓ xs ys = true`. -/
theorem isQuaternarySeq_left_of_checkQuatLPList {ℓ : ℕ} [NeZero ℓ] {xs ys : List (ℤ × ℤ)}
    (h : checkQuatLPList ℓ xs ys = true) : IsQuaternarySeq (ofListSeq ℓ xs) := by
  rw [checkQuatLPList_def, Bool.and_eq_true, Bool.and_eq_true] at h
  exact isQuaternarySeq_ofListSeq_of_check h.1.1

/-- Extract `IsQuaternarySeq (ofListSeq ℓ ys)` from `checkQuatLPList ℓ xs ys = true`. -/
theorem isQuaternarySeq_right_of_checkQuatLPList {ℓ : ℕ} [NeZero ℓ] {xs ys : List (ℤ × ℤ)}
    (h : checkQuatLPList ℓ xs ys = true) : IsQuaternarySeq (ofListSeq ℓ ys) := by
  rw [checkQuatLPList_def, Bool.and_eq_true, Bool.and_eq_true] at h
  exact isQuaternarySeq_ofListSeq_of_check h.1.2

/-- Extract `xs.length = ℓ` from `checkQuatLPList ℓ xs ys = true`. -/
theorem length_left_of_checkQuatLPList {ℓ : ℕ} {xs ys : List (ℤ × ℤ)}
    (h : checkQuatLPList ℓ xs ys = true) : xs.length = ℓ := by
  rw [checkQuatLPList_def, Bool.and_eq_true, Bool.and_eq_true] at h
  exact length_of_checkQuatSeqList h.1.1

/-- Extract `ys.length = ℓ` from `checkQuatLPList ℓ xs ys = true`. -/
theorem length_right_of_checkQuatLPList {ℓ : ℕ} {xs ys : List (ℤ × ℤ)}
    (h : checkQuatLPList ℓ xs ys = true) : ys.length = ℓ := by
  rw [checkQuatLPList_def, Bool.and_eq_true, Bool.and_eq_true] at h
  exact length_of_checkQuatSeqList h.1.2

/-- Soundness of `checkQuatLPList`: any pair of lists accepted by `checkQuatLPList ℓ xs ys`
yields a valid Legendre pair `(ofListSeq ℓ xs, ofListSeq ℓ ys)`. -/
theorem isLegendrePair_ofListSeq_of_check {ℓ : ℕ} [NeZero ℓ] {xs ys : List (ℤ × ℤ)}
    (h : checkQuatLPList ℓ xs ys = true) :
    IsLegendrePair (ofListSeq ℓ xs) (ofListSeq ℓ ys) := by
  rw [checkQuatLPList_def, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hrange⟩ := h
  have hlenx := length_of_checkQuatSeqList hx
  have hleny := length_of_checkQuatSeqList hy
  rw [checkRange_eq_true] at hrange
  intro s hs
  rw [Finset.mem_Icc] at hs
  have hpair := hrange s hs.1 (by omega)
  rw [beq_iff_eq] at hpair
  rw [paf_ofListSeq_eq xs hlenx s, paf_ofListSeq_eq ys hleny s, ← pairToComplex_add,
    ← pafPairAtList_def, hpair]
  simp [pairToComplex]

/-- Entry sum formula for `ofListSeq` via `listPairSum`. -/
theorem sum_ofListSeq_eq {ℓ : ℕ} [NeZero ℓ] {xs : List (ℤ × ℤ)} (hxs : xs.length = ℓ) :
    ∑ j : ZMod ℓ, ofListSeq ℓ xs j =
      ((listPairSum xs).1 : ℂ) + ((listPairSum xs).2 : ℂ) * Complex.I := by
  rw [sum_zmod_eq_sum_range]
  change ∑ j ∈ Finset.range ℓ, ofListSeq ℓ xs (j : ZMod ℓ) = pairToComplex (listPairSum xs)
  rw [listPairSum, pairToComplex_pairTreeSumAux, hxs]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ofListSeq_natCast_of_lt ℓ xs (Finset.mem_range.mp hj)]
  rfl

/-- Exact periodic autocorrelation `PAF(exTwoA, 1) = -2`. -/
theorem paf_exTwoA_one : paf exTwoA 1 = -2 := by
  have h := paf_ofListSeq_eq (ℓ := 2) [(1, 0), (-1, 0)] rfl 1
  change paf exTwoA ((1 : ℕ) : ZMod 2) = pairToComplex (pafList [(1, 0), (-1, 0)] 1) at h
  have hpaf : pafList [(1, 0), (-1, 0)] 1 = (-2, 0) := rfl
  rw [Nat.cast_one, hpaf] at h
  simpa [pairToComplex] using h

/-- Exact periodic autocorrelation `PAF(exTwoB, 1) = 0`. -/
theorem paf_exTwoB_one : paf exTwoB 1 = 0 := by
  have h := paf_ofListSeq_eq (ℓ := 2) [(1, 0), (0, 1)] rfl 1
  change paf exTwoB ((1 : ℕ) : ZMod 2) = pairToComplex (pafList [(1, 0), (0, 1)] 1) at h
  have hpaf : pafList [(1, 0), (0, 1)] 1 = (0, 0) := rfl
  rw [Nat.cast_one, hpaf] at h
  simpa [pairToComplex] using h

/-- `exTwoA` is a quaternary sequence. -/
theorem isQuaternarySeq_exTwoA : IsQuaternarySeq exTwoA :=
  isQuaternarySeq_ofListSeq_of_check (by rfl)

/-- `exTwoB` is a quaternary sequence. -/
theorem isQuaternarySeq_exTwoB : IsQuaternarySeq exTwoB :=
  isQuaternarySeq_ofListSeq_of_check (by rfl)

/-- Kernel-checked `rfl` witness verifying the `ℓ = 2` example `([1, -1], [1, i])`. -/
theorem checkQuatLPList_exTwo :
    checkQuatLPList 2 [(1, 0), (-1, 0)] [(1, 0), (0, 1)] = true := rfl

/-- `(exTwoA, exTwoB)` is a quaternary Legendre pair of length `2`. -/
theorem isLegendrePair_exTwo : IsLegendrePair exTwoA exTwoB :=
  isLegendrePair_ofListSeq_of_check checkQuatLPList_exTwo

/-- `(exTwoA, exTwoB)` is a quaternary Legendre pair of length `2`. -/
theorem isQuaternaryLegendrePair_exTwo : IsQuaternaryLegendrePair exTwoA exTwoB :=
  ⟨isQuaternarySeq_exTwoA, isQuaternarySeq_exTwoB, isLegendrePair_exTwo⟩

/-- Entry sum of `exTwoA` equals `0`. -/
theorem sum_exTwoA : ∑ j : ZMod 2, exTwoA j = 0 := by
  have hsum : listPairSum [(1, 0), (-1, 0)] = (0, 0) := rfl
  rw [exTwoA_def, sum_ofListSeq_eq (ℓ := 2) rfl, hsum]
  norm_num

/-- Entry sum of `exTwoB` equals `1 + i`. -/
theorem sum_exTwoB : ∑ j : ZMod 2, exTwoB j = 1 + Complex.I := by
  have hsum : listPairSum [(1, 0), (0, 1)] = (1, 1) := rfl
  rw [exTwoB_def, sum_ofListSeq_eq (ℓ := 2) rfl, hsum]
  norm_num

/-- `oddExThreeA` is a quaternary sequence. -/
theorem isQuaternarySeq_oddExThreeA : IsQuaternarySeq oddExThreeA :=
  isQuaternarySeq_ofListSeq_of_check (by rfl)

/-- `oddExThreeB` is a quaternary sequence. -/
theorem isQuaternarySeq_oddExThreeB : IsQuaternarySeq oddExThreeB :=
  isQuaternarySeq_ofListSeq_of_check (by rfl)

/-- Kernel-checked `rfl` witness verifying the non-binary odd-length `ℓ = 3` pair
`([1, 1, -1], [i, -i, i])`. -/
theorem checkQuatLPList_oddExThree :
    checkQuatLPList 3 [(1, 0), (1, 0), (-1, 0)] [(0, 1), (0, -1), (0, 1)] = true := rfl

/-- `(oddExThreeA, oddExThreeB)` is a quaternary Legendre pair of length `3`. -/
theorem isLegendrePair_oddExThree : IsLegendrePair oddExThreeA oddExThreeB :=
  isLegendrePair_ofListSeq_of_check checkQuatLPList_oddExThree

/-- `(oddExThreeA, oddExThreeB)` is a quaternary Legendre pair of length `3`. -/
theorem isQuaternaryLegendrePair_oddExThree :
    IsQuaternaryLegendrePair oddExThreeA oddExThreeB :=
  ⟨isQuaternarySeq_oddExThreeA, isQuaternarySeq_oddExThreeB, isLegendrePair_oddExThree⟩

/-- Entry sum of `oddExThreeA` equals `1`. -/
theorem sum_oddExThreeA : ∑ j : ZMod 3, oddExThreeA j = 1 := by
  have hsum : listPairSum [(1, 0), (1, 0), (-1, 0)] = (1, 0) := rfl
  rw [oddExThreeA_def, sum_ofListSeq_eq (ℓ := 3) rfl, hsum]
  norm_num

/-- Entry sum of `oddExThreeB` equals `i`. -/
theorem sum_oddExThreeB : ∑ j : ZMod 3, oddExThreeB j = Complex.I := by
  have hsum : listPairSum [(0, 1), (0, -1), (0, 1)] = (0, 1) := rfl
  rw [oddExThreeB_def, sum_ofListSeq_eq (ℓ := 3) rfl, hsum]
  norm_num

end ComputableChecker

end Papers.arxiv_2212_10953
