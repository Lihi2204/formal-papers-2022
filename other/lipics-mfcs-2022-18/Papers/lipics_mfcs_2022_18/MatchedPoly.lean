/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. S. Bhargav, Sagnik Dutta, Nitin Saxena,
   "Improved Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits",
   lipics-mfcs-2022-18, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.18. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_18.Defs

import Mathlib.Data.Nat.Bitwise

/-!
# Barrier Matching Polynomials and Formula Constructors (MFCS 2022 §5)

Theory of valid bit-matchings `ValidMatching` and barrier polynomials `matchedPoly`
(`P_{(S, J_+, J_-, π, τ)}`) from Section 5 of Bhargav–Dutta–Saxena (MFCS 2022).

## Main definitions

* `Papers.«lipics-mfcs-2022-18».natToBitsEquiv`: bijection `Fin (2 ^ m) ≃ (Fin m → Bool)`.
* `Papers.«lipics-mfcs-2022-18».combineMatchCount`,
  `Papers.«lipics-mfcs-2022-18».ValidMatching.combine`: combining valid matchings across a
  finite partition of blocks.
* `Papers.«lipics-mfcs-2022-18».SumOfProdDecomp`: sum-of-products set-multilinear decomposition.

## Main results

* `Papers.«lipics-mfcs-2022-18».ValidMatching.card_JNeg`,
  `Papers.«lipics-mfcs-2022-18».ValidMatching.card_unmatchedBits`,
  `Papers.«lipics-mfcs-2022-18».ValidMatching.nonempty`: cardinality and existence of matchings.
* `Papers.«lipics-mfcs-2022-18».isSetMultilinear_matchedPoly`,
  `Papers.«lipics-mfcs-2022-18».coeff_matchedPoly`,
  `Papers.«lipics-mfcs-2022-18».relRank_matchedPoly`,
  `Papers.«lipics-mfcs-2022-18».relRank_matchedPoly_isMax`: full relative rank of `matchedPoly`.
* `Papers.«lipics-mfcs-2022-18».exists_formula_matchedPoly_card_le_one`,
  `Papers.«lipics-mfcs-2022-18».exists_formula_matchedPoly_min_zero`,
  `Papers.«lipics-mfcs-2022-18».exists_formula_matchedPoly_depth_one`: base formula constructions.
* `Papers.«lipics-mfcs-2022-18».exists_combine_validMatching`,
  `Papers.«lipics-mfcs-2022-18».exists_formula_combine`,
  `Papers.«lipics-mfcs-2022-18».exists_formula_combine_same_depth`: inductive combination and
  depth-preserving distributed combination lemmas for Claim 12 and Claim 15.
-/

public section

namespace Papers.lipics_mfcs_2022_18

open Function MvPolynomial Cslib.Circuits.Arithmetic

/-! ### Bit-string equivalence and matching cardinalities -/

section BitsAndMatching

private def bitsToNat {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ r : Fin m, if b r then 2 ^ r.val else 0

private theorem bitsToNat_succ {m : ℕ} (b : Fin (m + 1) → Bool) :
    bitsToNat b = (if b 0 then 1 else 0) + 2 * bitsToNat (fun r : Fin m => b r.succ) := by
  rw [bitsToNat, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', mul_ite, mul_zero,
    Finset.mul_sum, bitsToNat]

private theorem bitsToNat_lt {m : ℕ} (b : Fin m → Bool) : bitsToNat b < 2 ^ m := by
  induction m with
  | zero => simp [bitsToNat]
  | succ m ih =>
    rw [bitsToNat_succ, pow_succ']
    have hlt := ih (fun r : Fin m => b r.succ)
    cases h : b 0 <;> [simp only [Bool.false_eq_true, ↓reduceIte]; simp only [↓reduceIte]] <;> omega

private theorem testBit_two_mul_add_zero (bit : Bool) (n : ℕ) :
    Nat.testBit ((if bit then 1 else 0) + 2 * n) 0 = bit := by
  cases bit <;> simp [Nat.testBit, Nat.shiftRight_zero, Nat.add_mod]

private theorem testBit_two_mul_add_succ (bit : Bool) (n k : ℕ) :
    Nat.testBit ((if bit then 1 else 0) + 2 * n) (k + 1) = Nat.testBit n k := by
  have hdiv : ((if bit then 1 else 0) + 2 * n) / 2 = n := by cases bit <;> simp; omega
  rw [Nat.testBit_succ, hdiv]

private theorem testBit_bitsToNat {m : ℕ} (b : Fin m → Bool) (k : Fin m) :
    Nat.testBit (bitsToNat b) k.val = b k := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    rw [bitsToNat_succ]
    refine Fin.cases (testBit_two_mul_add_zero (b 0) _) (fun j => ?_) k
    simpa [Fin.val_succ] using
      (testBit_two_mul_add_succ (b 0) (bitsToNat (fun r => b r.succ)) j.val).trans
        (ih (fun r => b r.succ) j)

private theorem bitsToNat_testBit {m x : ℕ} (hx : x < 2 ^ m) :
    bitsToNat (fun r : Fin m => Nat.testBit x r.val) = x := by
  induction m generalizing x with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hx; subst hx; simp [bitsToNat]
  | succ m ih =>
    rw [bitsToNat_succ]
    have hx' : x / 2 < 2 ^ m := by rw [pow_succ'] at hx; omega
    have hsub : (fun r : Fin m => Nat.testBit x r.succ.val) =
        (fun r : Fin m => Nat.testBit (x / 2) r.val) := by
      funext r; simp [Fin.val_succ, Nat.testBit_succ]
    rw [hsub, ih hx']
    cases h0 : Nat.testBit x 0
    · have hm : x % 2 = 0 := by simpa [Nat.testBit, Nat.shiftRight_zero] using h0
      simp only [Fin.val_zero, h0, Bool.false_eq_true, ↓reduceIte]; omega
    · have hm : x % 2 = 1 := by simpa [Nat.testBit, Nat.shiftRight_zero] using h0
      simp only [Fin.val_zero, h0, ↓reduceIte]; omega

/-- Bijection between `Fin (2 ^ m)` and length-`m` bit strings via `Nat.testBit`. -/
def natToBitsEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) where
  toFun x r := Nat.testBit x.val r.val
  invFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  left_inv x := Fin.ext (bitsToNat_testBit x.isLt)
  right_inv b := funext fun k => testBit_bitsToNat b k

@[simp]
theorem natToBitsEquiv_apply (m : ℕ) (x : Fin (2 ^ m)) (r : Fin m) :
    natToBitsEquiv m x r = Nat.testBit x.val r.val := by unfold natToBitsEquiv; rfl

theorem ValidMatching.card_JNeg {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatching w S) : M.JNeg.card = min (posWeight w S) (negWeight w S) := by
  have h : M.JNeg.card = M.JPos.card := by
    rw [← Fintype.card_coe M.JNeg, ← Fintype.card_coe M.JPos]; exact Fintype.card_congr M.bij.symm
  exact h.trans M.card_JPos

theorem ValidMatching.card_unmatchedBits {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatching w S) : Fintype.card (UnmatchedBits M) = (∑ i ∈ S, w i).natAbs := by
  classical
  have hpos : Fintype.card (WordBitIndex w (wordPos w ∩ S)) = posWeight w S :=
    card_wordBitIndex w (wordPos w ∩ S)
  have hneg : Fintype.card (WordBitIndex w (wordNeg w ∩ S)) = negWeight w S :=
    card_wordBitIndex w (wordNeg w ∩ S)
  have hcpos : Fintype.card {x : WordBitIndex w (wordPos w ∩ S) // x ∉ M.JPos} =
      posWeight w S - min (posWeight w S) (negWeight w S) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hpos, M.card_JPos]
  have hcneg : Fintype.card {y : WordBitIndex w (wordNeg w ∩ S) // y ∉ M.JNeg} =
      negWeight w S - min (posWeight w S) (negWeight w S) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hneg, M.card_JNeg]
  change Fintype.card ({x : WordBitIndex w (wordPos w ∩ S) // x ∉ M.JPos} ⊕
    {y : WordBitIndex w (wordNeg w ∩ S) // y ∉ M.JNeg}) = _
  rw [Fintype.card_sum, hcpos, hcneg, ← posWeight_sub_negWeight w S]; omega

theorem ValidMatching.nonempty {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) :
    Nonempty (ValidMatching w S) := by
  classical
  set k := min (posWeight w S) (negWeight w S)
  have hkpos : k ≤ (Finset.univ : Finset (WordBitIndex w (wordPos w ∩ S))).card := by
    rw [Finset.card_univ]; exact (min_le_left _ _).trans_eq (card_wordBitIndex w _).symm
  have hkneg : k ≤ (Finset.univ : Finset (WordBitIndex w (wordNeg w ∩ S))).card := by
    rw [Finset.card_univ]; exact (min_le_right _ _).trans_eq (card_wordBitIndex w _).symm
  obtain ⟨JPos, -, hJPos⟩ := Finset.exists_subset_card_eq hkpos
  obtain ⟨JNeg, -, hJNeg⟩ := Finset.exists_subset_card_eq hkneg
  exact ⟨⟨JPos, JNeg, Fintype.equivOfCardEq (by simp [Fintype.card_coe, hJPos, hJNeg]), hJPos⟩⟩

end BitsAndMatching

/-! ### Bit-level block choice equivalence, coefficients, and full relative rank -/

section MatchedPolyRank

private theorem posWeight_eq_sum {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) :
    posWeight w S = ∑ i ∈ wordPos w ∩ S, (w i).natAbs := rfl

private theorem negWeight_eq_sum {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) :
    negWeight w S = ∑ i ∈ wordNeg w ∩ S, (w i).natAbs := rfl

private theorem choiceBit_eq_testBit {d : ℕ} {w : Fin d → ℤ} {S T : Finset (Fin d)} (hTS : T ⊆ S)
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S) (p : WordBitIndex w T) :
    choiceBit hTS c p = Nat.testBit (c ⟨p.1.1, hTS p.1.2⟩).1.2.val p.2.val := rfl

private noncomputable def choiceEquivBits {d : ℕ} {w : Fin d → ℤ} (T : Finset (Fin d)) :
    BlockChoice (Sigma.fst : WordVar w → Fin d) T ≃ (WordBitIndex w T → Bool) := by
  refine Equiv.ofBijective (fun c p => choiceBit Finset.Subset.rfl c p) ⟨?_, ?_⟩
  · intro c₁ c₂ h; funext i
    have hi : ∀ c : BlockChoice (Sigma.fst : WordVar w → Fin d) T,
        ∃ b : Fin (2 ^ (w i.1).natAbs), c i = ⟨⟨i.1, b⟩, rfl⟩ := fun c => by
      rcases c i with ⟨⟨a, b⟩, ha⟩; dsimp at ha; subst ha; exact ⟨b, rfl⟩
    obtain ⟨b₁, hb₁⟩ := hi c₁; obtain ⟨b₂, hb₂⟩ := hi c₂
    have hbits : (fun r : Fin (w i.1).natAbs => Nat.testBit b₁.val r.val) =
        (fun r : Fin (w i.1).natAbs => Nat.testBit b₂.val r.val) := by
      funext r; have hr := congrArg (fun f => f ⟨i, r⟩) h; dsimp only at hr
      rw [choiceBit_eq_testBit, choiceBit_eq_testBit] at hr
      rw [hb₁, hb₂] at hr; exact hr
    obtain rfl := (natToBitsEquiv (w i.1).natAbs).injective hbits
    exact hb₁.trans hb₂.symm
  · intro b
    refine ⟨fun i => ⟨⟨i.1, (natToBitsEquiv (w i.1).natAbs).symm fun r => b ⟨i, r⟩⟩, rfl⟩, ?_⟩
    funext ⟨i, r⟩; dsimp only; rw [choiceBit_eq_testBit]
    exact congrFun ((natToBitsEquiv (w i.1).natAbs).apply_symm_apply fun r => b ⟨i, r⟩) r

private theorem choiceEquivBits_apply {d : ℕ} {w : Fin d → ℤ} (T : Finset (Fin d))
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) T) (p : WordBitIndex w T) :
    choiceEquivBits T c p = choiceBit Finset.Subset.rfl c p := rfl

private theorem choiceBit_restrict {d : ℕ} {w : Fin d → ℤ} {S T U : Finset (Fin d)}
    (hTS : T ⊆ S) (hUT : U ⊆ T) (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S)
    (p : WordBitIndex w U) :
    choiceBit hUT (BlockChoice.restrict hTS c) p = choiceBit (hUT.trans hTS) c p := rfl

private def mergePosNeg {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S))
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w ∩ S)) :
    BlockChoice (Sigma.fst : WordVar w → Fin d) S :=
  fun i => if h : 0 ≤ w i.1 then
    ⟨(r ⟨i.1, Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr h, i.2⟩⟩).1,
      (r ⟨i.1, Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr h, i.2⟩⟩).2⟩
  else
    ⟨(c ⟨i.1, Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr (not_le.mp h), i.2⟩⟩).1,
      (c ⟨i.1, Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr (not_le.mp h), i.2⟩⟩).2⟩

private theorem choiceBit_mergePosNeg_pos {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S))
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w ∩ S))
    (p : WordBitIndex w (wordPos w ∩ S)) :
    choiceBit Finset.inter_subset_right (mergePosNeg r c) p =
      choiceBit Finset.Subset.rfl r p := by
  have hp : 0 ≤ w p.1.1 := mem_wordBlocks.mp (Finset.mem_inter.mp p.1.2).1
  rw [choiceBit_eq_testBit, choiceBit_eq_testBit, mergePosNeg, dite_eq_left hp]

private theorem choiceBit_mergePosNeg_neg {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S))
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w ∩ S))
    (q : WordBitIndex w (wordNeg w ∩ S)) :
    choiceBit Finset.inter_subset_right (mergePosNeg r c) q =
      choiceBit Finset.Subset.rfl c q := by
  have hq : ¬ 0 ≤ w q.1.1 := not_le.mpr (mem_wordBlocks.mp (Finset.mem_inter.mp q.1.2).1)
  rw [choiceBit_eq_testBit, choiceBit_eq_testBit, mergePosNeg, dite_eq_right hq]

private theorem blockMonomial_add_mergePosNeg {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S))
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w ∩ S)) :
    blockMonomial Sigma.fst (wordPos w ∩ S) r +
        blockMonomial Sigma.fst (wordNeg w ∩ S) c =
      blockMonomial Sigma.fst S (mergePosNeg r c) := by
  classical
  ext v
  rw [Finsupp.add_apply, blockMonomial_apply, blockMonomial_apply, blockMonomial_apply]
  by_cases hvS : v.1 ∈ S
  · rw [dite_eq_left hvS]
    by_cases hw : 0 ≤ w v.1
    · have hP : v.1 ∈ wordPos w ∩ S := Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr hw, hvS⟩
      have hN : v.1 ∉ wordNeg w ∩ S := fun h =>
        (not_lt.mpr hw) (mem_wordBlocks.mp (Finset.mem_inter.mp h).1)
      rw [dite_eq_left hP, dite_eq_right hN, add_zero]; simp [mergePosNeg, hw]
    · have hP : v.1 ∉ wordPos w ∩ S := fun h => hw (mem_wordBlocks.mp (Finset.mem_inter.mp h).1)
      have hN : v.1 ∈ wordNeg w ∩ S := Finset.mem_inter.mpr ⟨mem_wordBlocks.mpr (not_le.mp hw), hvS⟩
      rw [dite_eq_right hP, dite_eq_left hN, zero_add]; simp [mergePosNeg, hw]
  · simp [hvS, show v.1 ∉ wordPos w ∩ S from fun h => hvS (Finset.mem_inter.mp h).2,
      show v.1 ∉ wordNeg w ∩ S from fun h => hvS (Finset.mem_inter.mp h).2]

theorem isSetMultilinear_matchedPoly (K : Type*) [CommSemiring K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool) :
    MvPolynomial.IsSetMultilinear (Sigma.fst : WordVar w → Fin d) S (matchedPoly K w S M τ) := by
  classical
  rw [matchedPoly_eq_sum]
  refine MvPolynomial.IsSetMultilinear.sum Finset.univ fun c _ => ?_
  split_ifs
  · intro m hm
    obtain rfl : m = blockMonomial Sigma.fst S c :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    exact ⟨c, rfl⟩
  · exact MvPolynomial.IsSetMultilinear.zero

theorem coeff_matchedPoly (K : Type*) [CommSemiring K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    [DecidablePred (MatchesAssignment M τ)]
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S) :
    (matchedPoly K w S M τ).coeff (blockMonomial Sigma.fst S c) =
      if MatchesAssignment M τ c then 1 else 0 := by
  classical
  rw [matchedPoly_eq_sum, coeff_sum, Finset.sum_eq_single c]
  · split_ifs <;> simp
  · intro c' _ hc'; split_ifs <;> simp [MvPolynomial.coeff_monomial,
      (blockMonomial_injective Sigma.fst S).ne hc']
  · simp

private theorem card_le_rank_of_submatrix_eq_one {α β γ F : Type*} [Field F] [Fintype β]
    [Fintype γ] [DecidableEq γ] (M : Matrix α β F) (f : γ → α) (g : γ → β)
    (h : M.submatrix f g = 1) : Fintype.card γ ≤ M.rank := by
  rw [← Matrix.rank_one (R := F) (n := γ), ← h]; exact Matrix.rank_submatrix_le _ _ _

private theorem card_blockChoice_wordPos_inter {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) :
    Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S)) =
      2 ^ posWeight w S := by
  rw [Fintype.card_congr (choiceEquivBits (wordPos w ∩ S)), Fintype.card_fun,
    Fintype.card_bool, card_wordBitIndex w (wordPos w ∩ S)]; rfl

private theorem card_blockChoice_wordNeg_inter {d : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d)) :
    Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w ∩ S)) =
      2 ^ negWeight w S := by
  rw [Fintype.card_congr (choiceEquivBits (wordNeg w ∩ S)), Fintype.card_fun,
    Fintype.card_bool, card_wordBitIndex w (wordNeg w ∩ S)]; rfl

private theorem rank_relMatrix_matchedPoly_ge_neg (K : Type*) [Field K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (h : negWeight w S ≤ posWeight w S) :
    2 ^ negWeight w S ≤ (relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S)
      (wordNeg w ∩ S) (matchedPoly K w S M τ)).rank := by
  classical
  rw [← card_blockChoice_wordNeg_inter w S]
  have hJNeg : M.JNeg = Finset.univ := Finset.eq_univ_of_card _
    (by rw [M.card_JNeg, min_eq_right h]; exact (card_wordBitIndex w (wordNeg w ∩ S)).symm)
  let rowFn (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w ∩ S)) :=
    fun x => if hx : x ∈ M.JPos then choiceBit Finset.Subset.rfl c (M.bij ⟨x, hx⟩).1
      else τ (Sum.inl ⟨x, hx⟩)
  let rowOf c := (choiceEquivBits (wordPos w ∩ S)).symm (rowFn c)
  have hrow_apply : ∀ c x, choiceBit Finset.Subset.rfl (rowOf c) x = rowFn c x := fun c x => by
    simpa [rowOf, choiceEquivBits_apply] using
      congrArg (fun f => f x) ((choiceEquivBits (wordPos w ∩ S)).apply_symm_apply (rowFn c))
  refine card_le_rank_of_submatrix_eq_one _ rowOf id ?_; ext c c'
  rw [Matrix.submatrix_apply, id, relMatrix_apply, blockMonomial_add_mergePosNeg,
    coeff_matchedPoly, Matrix.one_apply]
  have hcond : MatchesAssignment M τ (mergePosNeg (rowOf c) c') ↔ c = c' := by
    constructor
    · intro hmatch; apply (choiceEquivBits (wordNeg w ∩ S)).injective; funext y
      obtain ⟨x, hx⟩ := M.bij.surjective ⟨y, hJNeg ▸ Finset.mem_univ y⟩
      have hx1 := hmatch.1 x
      rw [choiceBit_mergePosNeg_pos, choiceBit_mergePosNeg_neg, hrow_apply] at hx1
      have hrow : rowFn c x.1 = choiceBit Finset.Subset.rfl c (M.bij x).1 := by simp [rowFn, x.2]
      have hy_eq : (M.bij x).1 = y := congrArg Subtype.val hx
      rw [choiceEquivBits_apply, choiceEquivBits_apply, ← hy_eq, ← hx1, hrow]
    · rintro rfl; refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
      · rw [choiceBit_mergePosNeg_pos, choiceBit_mergePosNeg_neg, hrow_apply]; simp [rowFn, x.2]
      · rw [choiceBit_mergePosNeg_pos, hrow_apply]; simp [rowFn, x.2]
      · have hyu : y.1 ∈ Finset.univ := Finset.mem_univ y.1
        rw [← hJNeg] at hyu; exact absurd hyu y.2
  by_cases hcc' : c = c'
  · subst hcc'; simp [hcond.mpr rfl]
  · simp [hcc', mt hcond.mp hcc']

private theorem rank_relMatrix_matchedPoly_ge_pos (K : Type*) [Field K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (h : posWeight w S ≤ negWeight w S) :
    2 ^ posWeight w S ≤ (relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S)
      (wordNeg w ∩ S) (matchedPoly K w S M τ)).rank := by
  classical
  rw [← card_blockChoice_wordPos_inter w S]
  have hJPos : M.JPos = Finset.univ := Finset.eq_univ_of_card _
    (by rw [M.card_JPos, min_eq_left h]; exact (card_wordBitIndex w (wordPos w ∩ S)).symm)
  let colFn (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S)) :=
    fun y => if hy : y ∈ M.JNeg then choiceBit Finset.Subset.rfl r (M.bij.symm ⟨y, hy⟩).1
      else τ (Sum.inr ⟨y, hy⟩)
  let colOf r := (choiceEquivBits (wordNeg w ∩ S)).symm (colFn r)
  have hcol_apply : ∀ r y, choiceBit Finset.Subset.rfl (colOf r) y = colFn r y := fun r y => by
    simpa [colOf, choiceEquivBits_apply] using
      congrArg (fun f => f y) ((choiceEquivBits (wordNeg w ∩ S)).apply_symm_apply (colFn r))
  refine card_le_rank_of_submatrix_eq_one _ id colOf ?_; ext r r'
  rw [Matrix.submatrix_apply, id, relMatrix_apply, blockMonomial_add_mergePosNeg,
    coeff_matchedPoly, Matrix.one_apply]
  have hcond : MatchesAssignment M τ (mergePosNeg r (colOf r')) ↔ r = r' := by
    constructor
    · intro hmatch; apply (choiceEquivBits (wordPos w ∩ S)).injective; funext x
      have hx : x ∈ M.JPos := hJPos ▸ Finset.mem_univ x
      have hx1 := hmatch.1 ⟨x, hx⟩
      rw [choiceBit_mergePosNeg_pos, choiceBit_mergePosNeg_neg, hcol_apply] at hx1
      have hcol : colFn r' (M.bij ⟨x, hx⟩).1 = choiceBit Finset.Subset.rfl r' x := by
        simp [colFn, (M.bij ⟨x, hx⟩).2]
      simpa [choiceEquivBits_apply, hcol] using hx1
    · rintro rfl; refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
      · rw [choiceBit_mergePosNeg_pos, choiceBit_mergePosNeg_neg, hcol_apply]
        simp [colFn, (M.bij x).2]
      · have hxu : x.1 ∈ Finset.univ := Finset.mem_univ x.1
        rw [← hJPos] at hxu; exact absurd hxu x.2
      · rw [choiceBit_mergePosNeg_neg, hcol_apply]; simp [colFn, y.2]
  by_cases hrr' : r = r'
  · subst hrr'; simp [hcond.mpr rfl]
  · simp [hrr', mt hcond.mp hrr']

private theorem rank_relMatrix_matchedPoly (K : Type*) [Field K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool) :
    (relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S) (wordNeg w ∩ S)
        (matchedPoly K w S M τ)).rank = 2 ^ min (posWeight w S) (negWeight w S) := by
  have hup_pos : (relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S) (wordNeg w ∩ S)
      (matchedPoly K w S M τ)).rank ≤ 2 ^ posWeight w S :=
    (Matrix.rank_le_card_height _).trans (card_blockChoice_wordPos_inter w S).le
  have hup_neg : (relMatrix (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S) (wordNeg w ∩ S)
      (matchedPoly K w S M τ)).rank ≤ 2 ^ negWeight w S :=
    (Matrix.rank_le_card_width _).trans (card_blockChoice_wordNeg_inter w S).le
  rcases le_total (posWeight w S) (negWeight w S) with h | h
  · rw [min_eq_left h]; exact le_antisymm hup_pos (rank_relMatrix_matchedPoly_ge_pos K w S M τ h)
  · rw [min_eq_right h]; exact le_antisymm hup_neg (rank_relMatrix_matchedPoly_ge_neg K w S M τ h)

theorem relRank_matchedPoly (K : Type*) [Field K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool) :
    relRank (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S) (wordNeg w ∩ S)
        (matchedPoly K w S M τ) = (2 : ℝ) ^ (-(((∑ i ∈ S, w i).natAbs : ℝ) / 2)) := by
  rw [relRank, rank_relMatrix_matchedPoly, card_blockChoice_wordPos_inter,
    card_blockChoice_wordNeg_inter]
  set p := posWeight w S; set q := negWeight w S; have h2 : (0 : ℝ) < 2 := two_pos
  have hsqrt : √(((2 ^ p * 2 ^ q : ℕ) : ℝ)) = (2 : ℝ) ^ (((p : ℝ) + q) / 2) := by
    rw [Real.sqrt_eq_rpow, ← pow_add, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul h2.le]; congr 1; push_cast; ring
  rw [hsqrt, show (∑ i ∈ S, w i).natAbs = ((p : ℤ) - q).natAbs from
    (posWeight_sub_negWeight w S).symm ▸ rfl]
  rcases le_total q p with hpq | hpq
  · rw [min_eq_right hpq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_sub h2,
      show ((p : ℤ) - q).natAbs = p - q by omega]; congr 1; push_cast [hpq]; ring
  · rw [min_eq_left hpq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_sub h2,
      show ((p : ℤ) - q).natAbs = q - p by omega]; congr 1; push_cast [hpq]; ring

theorem relRank_matchedPoly_isMax (K : Type*) [Field K] {d : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (f : MvPolynomial (WordVar w) K) :
    relRank (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S) (wordNeg w ∩ S) f ≤
      relRank (Sigma.fst : WordVar w → Fin d) (wordPos w ∩ S) (wordNeg w ∩ S)
        (matchedPoly K w S M τ) := by
  have hblk : ∀ i : Fin d, Fintype.card {x : WordVar w // x.1 = i} = 2 ^ (w i).natAbs := fun i => by
    rw [Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]
  refine (relRank_le_two_rpow_abs_sum w hblk S f).trans_eq ?_
  rw [relRank_matchedPoly]; congr 2
  rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl

end MatchedPolyRank

/-! ### Base formula constructors on numbered variables -/

section BaseFormulas

private noncomputable def assignOfMatched {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatching w S) (τ : UnmatchedBits M → Bool) (ρ : {x // x ∈ M.JPos} → Bool) :
    BlockChoice (Sigma.fst : WordVar w → Fin d) S :=
  mergePosNeg
    ((choiceEquivBits (wordPos w ∩ S)).symm fun x =>
      if hx : x ∈ M.JPos then ρ ⟨x, hx⟩ else τ (Sum.inl ⟨x, hx⟩))
    ((choiceEquivBits (wordNeg w ∩ S)).symm fun y =>
      if hy : y ∈ M.JNeg then ρ (M.bij.symm ⟨y, hy⟩) else τ (Sum.inr ⟨y, hy⟩))

private theorem choiceBit_assignOfMatched_pos {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatching w S) (τ : UnmatchedBits M → Bool) (ρ : {x // x ∈ M.JPos} → Bool)
    (x : WordBitIndex w (wordPos w ∩ S)) :
    choiceBit Finset.inter_subset_right (assignOfMatched M τ ρ) x =
      if hx : x ∈ M.JPos then ρ ⟨x, hx⟩ else τ (Sum.inl ⟨x, hx⟩) := by
  rw [assignOfMatched, choiceBit_mergePosNeg_pos]
  exact congrArg (fun g => g x) ((choiceEquivBits (wordPos w ∩ S)).apply_symm_apply _)

private theorem choiceBit_assignOfMatched_neg {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatching w S) (τ : UnmatchedBits M → Bool) (ρ : {x // x ∈ M.JPos} → Bool)
    (y : WordBitIndex w (wordNeg w ∩ S)) :
    choiceBit Finset.inter_subset_right (assignOfMatched M τ ρ) y =
      if hy : y ∈ M.JNeg then ρ (M.bij.symm ⟨y, hy⟩) else τ (Sum.inr ⟨y, hy⟩) := by
  rw [assignOfMatched, choiceBit_mergePosNeg_neg]
  exact congrArg (fun g => g y) ((choiceEquivBits (wordNeg w ∩ S)).apply_symm_apply _)

private theorem assignOfMatched_injective {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatching w S) (τ : UnmatchedBits M → Bool) :
    Function.Injective (assignOfMatched M τ) := by
  intro ρ₁ ρ₂ h; funext ⟨x, hx⟩
  simpa [choiceBit_assignOfMatched_pos, hx] using
    congrArg (fun c => choiceBit Finset.inter_subset_right c x) h

private theorem matchesAssignment_iff_exists_assignOfMatched {d : ℕ} {w : Fin d → ℤ}
    {S : Finset (Fin d)} (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S) :
    MatchesAssignment M τ c ↔ ∃ ρ, assignOfMatched M τ ρ = c := by
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨fun x => choiceBit Finset.inter_subset_right c x.1, ?_⟩
    funext i
    have hpos_eq : (choiceEquivBits (wordPos w ∩ S)).symm (fun x =>
        if hx : x ∈ M.JPos then choiceBit Finset.inter_subset_right c x
        else τ (Sum.inl ⟨x, hx⟩)) = BlockChoice.restrict Finset.inter_subset_right c := by
      apply (choiceEquivBits (wordPos w ∩ S)).injective; rw [Equiv.apply_symm_apply]
      funext x; rw [choiceEquivBits_apply, choiceBit_restrict]
      split_ifs with hx <;> [rfl; exact (h2 ⟨x, hx⟩).symm]
    have hneg_eq : (choiceEquivBits (wordNeg w ∩ S)).symm (fun y =>
        if hy : y ∈ M.JNeg then choiceBit Finset.inter_subset_right c (M.bij.symm ⟨y, hy⟩).1
        else τ (Sum.inr ⟨y, hy⟩)) = BlockChoice.restrict Finset.inter_subset_right c := by
      apply (choiceEquivBits (wordNeg w ∩ S)).injective; rw [Equiv.apply_symm_apply]
      funext y; rw [choiceEquivBits_apply, choiceBit_restrict]
      split_ifs with hy <;> [simpa using h1 (M.bij.symm ⟨y, hy⟩); exact (h3 ⟨y, hy⟩).symm]
    rw [assignOfMatched, hpos_eq, hneg_eq]
    by_cases hw : 0 ≤ w i.1 <;> simp [mergePosNeg, BlockChoice.restrict, hw]
  · rintro ⟨ρ, rfl⟩; refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
    · rw [choiceBit_assignOfMatched_pos, choiceBit_assignOfMatched_neg]; simp [x.2, (M.bij x).2]
    · rw [choiceBit_assignOfMatched_pos]; simp [x.2]
    · rw [choiceBit_assignOfMatched_neg]; simp [y.2]

private theorem matchedPoly_eq_sum_assignOfMatched (K : Type*) [CommSemiring K] {d : ℕ}
    (w : Fin d → ℤ) (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool) :
    matchedPoly K w S M τ = ∑ ρ : ({x // x ∈ M.JPos} → Bool),
      ∏ i : S, (X (assignOfMatched M τ ρ i).1 : MvPolynomial (WordVar w) K) := by
  classical
  rw [matchedPoly_eq_sum]
  have hprod : ∀ c : BlockChoice (Sigma.fst : WordVar w → Fin d) S,
      MvPolynomial.monomial (blockMonomial Sigma.fst S c) (1 : K) =
        ∏ i : S, (X (c i).1 : MvPolynomial (WordVar w) K) := fun c => by
    rw [blockMonomial, MvPolynomial.monomial_sum_one]; rfl
  simp_rw [hprod, matchesAssignment_iff_exists_assignOfMatched M τ]
  symm
  have himg : (∑ ρ : {x // x ∈ M.JPos} → Bool,
      ∏ i : S, (X (assignOfMatched M τ ρ i).1 : MvPolynomial (WordVar w) K)) =
      ∑ c ∈ Finset.univ.image (assignOfMatched M τ),
        ∏ i : S, (X (c i).1 : MvPolynomial (WordVar w) K) :=
    (Finset.sum_image (f := fun c : BlockChoice (Sigma.fst : WordVar w → Fin d) S =>
      ∏ i : S, (X (c i).1 : MvPolynomial (WordVar w) K))
      fun a _ b _ hab => assignOfMatched_injective M τ hab).symm
  rw [himg]; symm; rw [← Finset.sum_filter]; congr 1; ext c; simp [Finset.mem_image]

private theorem rename_prod_X {K : Type*} [CommSemiring K] {d N : ℕ} {w : Fin d → ℤ}
    {S : Finset (Fin d)} (f : WordVar w ≃ Fin N)
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S) :
    rename f (∏ i : S, (X (c i).1 : MvPolynomial (WordVar w) K)) =
      ∏ i ∈ S.attach, (X (f (c i).1) : MvPolynomial (Fin N) K) := by
  rw [map_prod]; simp only [rename_X, Finset.attach_eq_univ]

private theorem matchedPoly_eq_prod_of_min_zero (K : Type*) [CommSemiring K] {d : ℕ}
    (w : Fin d → ℤ) (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (hmin : min (posWeight w S) (negWeight w S) = 0) (ρ₀ : {x // x ∈ M.JPos} → Bool) :
    matchedPoly K w S M τ =
      ∏ i : S, (X (assignOfMatched M τ ρ₀ i).1 : MvPolynomial (WordVar w) K) := by
  classical
  have hJ : M.JPos = ∅ := Finset.card_eq_zero.mp (M.card_JPos.trans hmin)
  have : Subsingleton ({x // x ∈ M.JPos} → Bool) :=
    ⟨fun _ _ => funext fun x => absurd x.2 (by simp [hJ])⟩
  rw [matchedPoly_eq_sum_assignOfMatched, Finset.sum_eq_single ρ₀]
  · intro ρ _ hρ; exact absurd (Subsingleton.elim ρ ρ₀) hρ
  · simp

private theorem singleton_pairwiseDisjoint {d : ℕ} (S : Finset (Fin d)) :
    (S.attach : Set S).PairwiseDisjoint (fun i : S => ({i.1} : Finset (Fin d))) :=
  fun _ _ _ _ hab => Finset.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hab)

private theorem biUnion_attach_singleton {d : ℕ} (S : Finset (Fin d)) :
    S.attach.biUnion (fun i : S => ({i.1} : Finset (Fin d))) = S := by ext x; simp

theorem exists_formula_matchedPoly_min_zero (K : Type*) [CommSemiring K] {d N : ℕ}
    (w : Fin d → ℤ) (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (f : WordVar w ≃ Fin N) (hmin : min (posWeight w S) (negWeight w S) = 0) :
    ∃ F : SPFormula K N, F.IsSetMultilinear (fun j => (f.symm j).1) S ∧
      F.productDepth ≤ 1 ∧ F.nodeCount ≤ S.card + 1 ∧
      F.polynomial = rename f (matchedPoly K w S M τ) := by
  classical
  have hJ : M.JPos = ∅ := Finset.card_eq_zero.mp (M.card_JPos.trans hmin)
  let ρ₀ : {x // x ∈ M.JPos} → Bool := fun x => absurd x.2 (by simp [hJ])
  let c₀ := assignOfMatched M τ ρ₀
  refine ⟨SPFormula.prodOn S.attach fun i => .input (f (c₀ i).1), ?_,
    SPFormula.productDepth_prodOn_le fun _ _ => (SPFormula.productDepth_input _).le, ?_, ?_⟩
  · refine (congrArg (SPFormula.IsSetMultilinear _ _) (biUnion_attach_singleton S)).mp
      (SPFormula.isSetMultilinear_prodOn (singleton_pairwiseDisjoint S) fun i _ => ?_)
    simpa [(c₀ i).2] using SPFormula.IsSetMultilinear.input (K := K)
      (blk := fun j => (f.symm j).1) (f (c₀ i).1)
  · rw [SPFormula.nodeCount_prodOn]; simp [Finset.card_attach]
  · rw [SPFormula.polynomial_prodOn, matchedPoly_eq_prod_of_min_zero K w S M τ hmin ρ₀,
      rename_prod_X]; simp [c₀]

theorem exists_formula_matchedPoly_card_le_one (K : Type*) [CommSemiring K] {d N : ℕ}
    (w : Fin d → ℤ) (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (f : WordVar w ≃ Fin N) (hS : S.card ≤ 1) :
    ∃ F : SPFormula K N, F.IsSetMultilinear (fun j => (f.symm j).1) S ∧
      F.productDepth = 0 ∧ F.nodeCount = 1 ∧
      F.polynomial = rename f (matchedPoly K w S M τ) := by
  classical
  have hmin : min (posWeight w S) (negWeight w S) = 0 := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [posWeight_eq_sum]; simp
    · have hsub : ∀ j ∈ S, j = i := fun j hj => Finset.card_le_one.mp hS j hj i hi
      by_cases hw : 0 ≤ w i
      · have hneg : wordNeg w ∩ S = ∅ := by
          ext j; simp only [Finset.mem_inter, mem_wordBlocks, Finset.notMem_empty, iff_false,
            not_and]; intro hj hjS; have hji := hsub j hjS; subst hji; omega
        rw [negWeight_eq_sum, hneg]; simp
      · have hpos : wordPos w ∩ S = ∅ := by
          ext j; simp only [Finset.mem_inter, mem_wordBlocks, Finset.notMem_empty, iff_false,
            not_and]; intro hj hjS; have hji := hsub j hjS; subst hji; omega
        rw [posWeight_eq_sum, hpos]; simp
  have hJ : M.JPos = ∅ := Finset.card_eq_zero.mp (M.card_JPos.trans hmin)
  let ρ₀ : {x // x ∈ M.JPos} → Bool := fun x => absurd x.2 (by simp [hJ])
  let c₀ := assignOfMatched M τ ρ₀
  have hpoly := matchedPoly_eq_prod_of_min_zero K w S M τ hmin ρ₀
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · obtain rfl := Finset.card_eq_zero.mp h0
    refine ⟨SPFormula.const 1, SPFormula.IsSetMultilinear.const 1,
      SPFormula.productDepth_const 1, SPFormula.nodeCount_const 1, by simp [hpoly]⟩
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨.input (f (c₀ ⟨i, Finset.mem_singleton_self i⟩).1), ?_,
      SPFormula.productDepth_input _, rfl, ?_⟩
    · simpa [(c₀ ⟨i, Finset.mem_singleton_self i⟩).2] using
        SPFormula.IsSetMultilinear.input (K := K) (blk := fun j => (f.symm j).1)
          (f (c₀ ⟨i, Finset.mem_singleton_self i⟩).1)
    · rw [hpoly, rename_prod_X, Finset.attach_eq_univ]
      have huniq : ∀ j : ({i} : Finset (Fin d)), j = ⟨i, Finset.mem_singleton_self i⟩ :=
        fun j => Subtype.ext (Finset.mem_singleton.mp j.2)
      rw [Finset.prod_eq_single ⟨i, Finset.mem_singleton_self i⟩
        (fun j _ hj => absurd (huniq j) hj) (fun h => absurd (Finset.mem_univ _) h)]
      simp [c₀]

theorem exists_formula_matchedPoly_depth_one (K : Type*) [CommSemiring K] {d N : ℕ}
    (w : Fin d → ℤ) (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (f : WordVar w ≃ Fin N) :
    ∃ F : SPFormula K N, F.IsSetMultilinear (fun j => (f.symm j).1) S ∧
      F.productDepth ≤ 1 ∧
        F.nodeCount ≤ 1 + 2 ^ min (posWeight w S) (negWeight w S) * (S.card + 1) ∧
      F.polynomial = rename f (matchedPoly K w S M τ) := by
  classical
  let F : SPFormula K N :=
    SPFormula.sumOn Finset.univ (fun _ => (1 : K)) fun ρ : {x // x ∈ M.JPos} → Bool =>
      SPFormula.prodOn S.attach fun i => .input (f (assignOfMatched M τ ρ i).1)
  refine ⟨F, ?_, SPFormula.productDepth_sumOn_le _ fun _ _ =>
    SPFormula.productDepth_prodOn_le fun _ _ => (SPFormula.productDepth_input _).le, ?_, ?_⟩
  · refine SPFormula.isSetMultilinear_sumOn _ fun ρ _ =>
      (congrArg (SPFormula.IsSetMultilinear _ _) (biUnion_attach_singleton S)).mp
        (SPFormula.isSetMultilinear_prodOn (singleton_pairwiseDisjoint S) fun i _ => ?_)
    simpa [(assignOfMatched M τ ρ i).2] using SPFormula.IsSetMultilinear.input (K := K)
      (blk := fun j => (f.symm j).1) (f (assignOfMatched M τ ρ i).1)
  · rw [SPFormula.nodeCount_sumOn]
    have hcard : (Finset.univ : Finset ({x // x ∈ M.JPos} → Bool)).card =
        2 ^ min (posWeight w S) (negWeight w S) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, M.card_JPos]
    have hchild : ∀ ρ : {x // x ∈ M.JPos} → Bool,
        (SPFormula.prodOn S.attach fun i =>
          (.input (f (assignOfMatched M τ ρ i).1) : SPFormula K N)).nodeCount = S.card + 1 :=
      fun ρ => by rw [SPFormula.nodeCount_prodOn]; simp [Finset.card_attach]
    simp only [hchild, Finset.sum_const, smul_eq_mul, hcard]; omega
  · rw [SPFormula.polynomial_sumOn, matchedPoly_eq_sum_assignOfMatched, map_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [C_1, one_mul, SPFormula.polynomial_prodOn, rename_prod_X]; simp

end BaseFormulas

/-! ### Inductive partition combination lemma -/

section Combine

private def liftBitPos {d : ℕ} {w : Fin d → ℤ} {S T : Finset (Fin d)} (hTS : T ⊆ S)
    (x : WordBitIndex w (wordPos w ∩ T)) : WordBitIndex w (wordPos w ∩ S) :=
  ⟨⟨x.1.1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp x.1.2).1,
    hTS (Finset.mem_inter.mp x.1.2).2⟩⟩, x.2⟩

private def liftBitNeg {d : ℕ} {w : Fin d → ℤ} {S T : Finset (Fin d)} (hTS : T ⊆ S)
    (y : WordBitIndex w (wordNeg w ∩ T)) : WordBitIndex w (wordNeg w ∩ S) :=
  ⟨⟨y.1.1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp y.1.2).1,
    hTS (Finset.mem_inter.mp y.1.2).2⟩⟩, y.2⟩

private theorem choiceBit_restrict_liftPos {d : ℕ} {w : Fin d → ℤ} {S T : Finset (Fin d)}
    (hTS : T ⊆ S) (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S)
    (x : WordBitIndex w (wordPos w ∩ T)) :
    choiceBit Finset.inter_subset_right (BlockChoice.restrict hTS c) x =
      choiceBit Finset.inter_subset_right c (liftBitPos hTS x) := rfl

private theorem choiceBit_restrict_liftNeg {d : ℕ} {w : Fin d → ℤ} {S T : Finset (Fin d)}
    (hTS : T ⊆ S) (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S)
    (y : WordBitIndex w (wordNeg w ∩ T)) :
    choiceBit Finset.inter_subset_right (BlockChoice.restrict hTS c) y =
      choiceBit Finset.inter_subset_right c (liftBitNeg hTS y) := rfl

private theorem sigma_wordBitPos_eq {d r : ℕ} {w : Fin d → ℤ} {P : Fin r → Finset (Fin d)}
    {i j : Fin r} (h : i = j) (x : WordBitIndex w (wordPos w ∩ P i))
    (y : WordBitIndex w (wordPos w ∩ P j)) (h1 : x.1.1 = y.1.1) (h2 : x.2 ≍ y.2) :
    (⟨i, x⟩ : Σ k, WordBitIndex w (wordPos w ∩ P k)) = ⟨j, y⟩ := by
  subst h; rcases x with ⟨⟨x1, _⟩, x2⟩; rcases y with ⟨⟨y1, _⟩, y2⟩
  dsimp at h1 h2; subst h1; obtain rfl := eq_of_heq h2; rfl

private theorem sigma_wordBitNeg_eq {d r : ℕ} {w : Fin d → ℤ} {P : Fin r → Finset (Fin d)}
    {i j : Fin r} (h : i = j) (x : WordBitIndex w (wordNeg w ∩ P i))
    (y : WordBitIndex w (wordNeg w ∩ P j)) (h1 : x.1.1 = y.1.1) (h2 : x.2 ≍ y.2) :
    (⟨i, x⟩ : Σ k, WordBitIndex w (wordNeg w ∩ P k)) = ⟨j, y⟩ := by
  subst h; rcases x with ⟨⟨x1, _⟩, x2⟩; rcases y with ⟨⟨y1, _⟩, y2⟩
  dsimp at h1 h2; subst h1; obtain rfl := eq_of_heq h2; rfl

private noncomputable def partBitPosEquiv {d r : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) :
    WordBitIndex w (wordPos w ∩ S) ≃ Σ i : Fin r, WordBitIndex w (wordPos w ∩ P i) := by
  classical
  have hPsub : ∀ i, P i ⊆ S := fun i => hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)
  have hex : ∀ x : WordBitIndex w (wordPos w ∩ S), ∃ i : Fin r, x.1.1 ∈ P i := fun x => by
    have hx : x.1.1 ∈ Finset.univ.biUnion P := by rw [hunion]; exact (Finset.mem_inter.mp x.1.2).2
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx; exact ⟨i, hi⟩
  refine
    { toFun := fun x => ⟨Classical.choose (hex x), ⟨⟨x.1.1, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp x.1.2).1, Classical.choose_spec (hex x)⟩⟩, x.2⟩⟩
      invFun := fun p => liftBitPos (hPsub p.1) p.2
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨i, x⟩ => by
        have huniq : Classical.choose (hex (liftBitPos (hPsub i) x)) = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne)
            (Classical.choose_spec (hex (liftBitPos (hPsub i) x))) (Finset.mem_inter.mp x.1.2).2
        exact sigma_wordBitPos_eq huniq _ x rfl HEq.rfl }

private noncomputable def partBitNegEquiv {d r : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) :
    WordBitIndex w (wordNeg w ∩ S) ≃ Σ i : Fin r, WordBitIndex w (wordNeg w ∩ P i) := by
  classical
  have hPsub : ∀ i, P i ⊆ S := fun i => hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)
  have hex : ∀ y : WordBitIndex w (wordNeg w ∩ S), ∃ i : Fin r, y.1.1 ∈ P i := fun y => by
    have hy : y.1.1 ∈ Finset.univ.biUnion P := by rw [hunion]; exact (Finset.mem_inter.mp y.1.2).2
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy; exact ⟨i, hi⟩
  refine
    { toFun := fun y => ⟨Classical.choose (hex y), ⟨⟨y.1.1, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp y.1.2).1, Classical.choose_spec (hex y)⟩⟩, y.2⟩⟩
      invFun := fun p => liftBitNeg (hPsub p.1) p.2
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨i, y⟩ => by
        have huniq : Classical.choose (hex (liftBitNeg (hPsub i) y)) = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne)
            (Classical.choose_spec (hex (liftBitNeg (hPsub i) y))) (Finset.mem_inter.mp y.1.2).2
        exact sigma_wordBitNeg_eq huniq _ y rfl HEq.rfl }

/-- Number of new matched bit pairs created when combining matchings on a partition `P` of `S`. -/
@[expose] def combineMatchCount {d r : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d))
    (P : Fin r → Finset (Fin d)) : ℕ :=
  (∑ i : Fin r, (∑ j ∈ P i, w j).natAbs - (∑ j ∈ S, w j).natAbs) / 2

theorem two_mul_combineMatchCount_le {d r : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d))
    (P : Fin r → Finset (Fin d)) :
    2 * combineMatchCount w S P ≤ ∑ i : Fin r, (∑ j ∈ P i, w j).natAbs :=
  (Nat.mul_div_le _ 2).trans (Nat.sub_le _ _)

private theorem sum_posWeight_partition {d r : ℕ} (w : Fin d → ℤ) {S : Finset (Fin d)}
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) : ∑ i : Fin r, posWeight w (P i) = posWeight w S := by
  simp_rw [posWeight_eq_sum]; simp only [← hunion, Finset.inter_biUnion]
  rw [Finset.sum_biUnion]
  exact fun i _ j _ hij => Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    (hdisj hij)

private theorem sum_negWeight_partition {d r : ℕ} (w : Fin d → ℤ) {S : Finset (Fin d)}
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) : ∑ i : Fin r, negWeight w (P i) = negWeight w S := by
  simp_rw [negWeight_eq_sum]; simp only [← hunion, Finset.inter_biUnion]
  rw [Finset.sum_biUnion]
  exact fun i _ j _ hij => Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    (hdisj hij)

private theorem posWeight_sub_eq_sum_unmatched {d r : ℕ} (w : Fin d → ℤ) {S : Finset (Fin d)}
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) (Ms : (i : Fin r) → ValidMatching w (P i)) :
    let uPos := posWeight w S - ∑ i : Fin r, (Ms i).JPos.card
    let uNeg := negWeight w S - ∑ i : Fin r, (Ms i).JNeg.card
    uPos + uNeg = ∑ i : Fin r, (∑ j ∈ P i, w j).natAbs ∧ min uPos uNeg = combineMatchCount w S P ∧
      min (posWeight w S) (negWeight w S) = (∑ i : Fin r, (Ms i).JPos.card) + min uPos uNeg := by
  have hsum_unm : (posWeight w S - ∑ i : Fin r, (Ms i).JPos.card) +
      (negWeight w S - ∑ i : Fin r, (Ms i).JNeg.card) = ∑ i : Fin r, (∑ j ∈ P i, w j).natAbs := by
    rw [← sum_posWeight_partition w P hdisj hunion, ← sum_negWeight_partition w P hdisj hunion]
    have hpart : ∀ i : Fin r, (posWeight w (P i) - (Ms i).JPos.card) +
        (negWeight w (P i) - (Ms i).JNeg.card) = (∑ j ∈ P i, w j).natAbs := fun i => by
      rw [(Ms i).card_JPos, (Ms i).card_JNeg, ← posWeight_sub_negWeight w (P i)]; omega
    have hsub1 : ∑ i : Fin r, (posWeight w (P i) - (Ms i).JPos.card) +
        ∑ i : Fin r, (Ms i).JPos.card = ∑ i : Fin r, posWeight w (P i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel ((Ms i).card_JPos ▸ min_le_left _ _)
    have hsub2 : ∑ i : Fin r, (negWeight w (P i) - (Ms i).JNeg.card) +
        ∑ i : Fin r, (Ms i).JNeg.card = ∑ i : Fin r, negWeight w (P i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel ((Ms i).card_JNeg ▸ min_le_right _ _)
    rw [← Finset.sum_congr rfl fun i _ => hpart i, Finset.sum_add_distrib]; omega
  have hle_pos : ∑ i : Fin r, (Ms i).JPos.card ≤ posWeight w S :=
    sum_posWeight_partition w P hdisj hunion ▸
      Finset.sum_le_sum fun i _ => (Ms i).card_JPos ▸ min_le_left _ _
  have hle_neg : ∑ i : Fin r, (Ms i).JNeg.card ≤ negWeight w S :=
    sum_negWeight_partition w P hdisj hunion ▸
      Finset.sum_le_sum fun i _ => (Ms i).card_JNeg ▸ min_le_right _ _
  have hsame : ∑ i : Fin r, (Ms i).JPos.card = ∑ i : Fin r, (Ms i).JNeg.card :=
    Finset.sum_congr rfl fun i _ => by rw [(Ms i).card_JPos, (Ms i).card_JNeg]
  have hdiff : ((posWeight w S - ∑ i : Fin r, (Ms i).JPos.card : ℕ) : ℤ) -
      ((negWeight w S - ∑ i : Fin r, (Ms i).JNeg.card : ℕ) : ℤ) = ∑ j ∈ S, w j := by
    rw [← posWeight_sub_negWeight w S]; omega
  refine ⟨hsum_unm, ?_, ?_⟩
  · rw [combineMatchCount, ← hsum_unm, ← hdiff]; omega
  · omega

private structure CombineBundle {d r : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d))
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) (Ms : (i : Fin r) → ValidMatching w (P i)) where
  M : ValidMatching w S
  newPos : Finset (WordBitIndex w (wordPos w ∩ S))
  newNeg : Finset (WordBitIndex w (wordNeg w ∩ S))
  newBij : {x // x ∈ newPos} ≃ {y // y ∈ newNeg}
  card_newPos : newPos.card = combineMatchCount w S P
  mem_JPos_iff : ∀ i (x : WordBitIndex w (wordPos w ∩ P i)),
    liftBitPos (hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)) x ∈ M.JPos ↔
      x ∈ (Ms i).JPos ∨
        liftBitPos (hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)) x ∈ newPos
  mem_JNeg_iff : ∀ i (y : WordBitIndex w (wordNeg w ∩ P i)),
    liftBitNeg (hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)) y ∈ M.JNeg ↔
      y ∈ (Ms i).JNeg ∨
        liftBitNeg (hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)) y ∈ newNeg
  disj_newPos_old : ∀ i (x : WordBitIndex w (wordPos w ∩ P i)),
    liftBitPos (hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)) x ∈ newPos →
      x ∉ (Ms i).JPos
  disj_newNeg_old : ∀ i (y : WordBitIndex w (wordNeg w ∩ P i)),
    liftBitNeg (hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)) y ∈ newNeg →
      y ∉ (Ms i).JNeg
  bij_old : ∀ i (x : WordBitIndex w (wordPos w ∩ P i)) (hx : x ∈ (Ms i).JPos)
    (hx' : liftBitPos (hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)) x ∈ M.JPos),
    (M.bij ⟨liftBitPos _ x, hx'⟩).1 =
      liftBitNeg (hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)) ((Ms i).bij ⟨x,
        hx⟩).1
  bij_new : ∀ (x : WordBitIndex w (wordPos w ∩ S)) (hx : x ∈ newPos) (hx' : x ∈ M.JPos),
    (M.bij ⟨x, hx'⟩).1 = (newBij ⟨x, hx⟩).1

private theorem mem_sigma_of_eq {r : ℕ} {α : Fin r → Type*} {J : ∀ i, Finset (α i)}
    {p q : Σ i, α i} (h : p = q) (hp : p.2 ∈ J p.1) : q.2 ∈ J q.1 := by subst h; exact hp

private theorem card_filter_equiv_sigma {α : Type*} [Fintype α] {r : ℕ}
    {β : Fin r → Type*} [∀ i, DecidableEq (β i)]
    (e : α ≃ Σ i, β i) (J : ∀ i, Finset (β i)) :
    (Finset.univ.filter fun a => (e a).2 ∈ J (e a).1).card = ∑ i : Fin r, (J i).card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun a _ => ⟨(e a).1, (e a).2⟩)
    (fun _ ha => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h => e.injective h) (fun ⟨i, b⟩ hb =>
      ⟨e.symm ⟨i, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_sigma_of_eq (J := J) (e.apply_symm_apply ⟨i, b⟩).symm (Finset.mem_sigma.mp hb).2⟩,
        e.apply_symm_apply _⟩)

private theorem sigma_roundtrip_eq {r : ℕ} {α β : Fin r → Type*} {J : ∀ i, Finset (α i)}
    {K : ∀ i, Finset (β i)} (π : ∀ i, {x // x ∈ J i} ≃ {y // y ∈ K i})
    {p q : Σ i, β i} (h : p = q) (hp : p.2 ∈ K p.1) (hq : q.2 ∈ K q.1) :
    (⟨p.1, ((π p.1).symm ⟨p.2, hp⟩).1⟩ : Σ i, α i) = ⟨q.1, ((π q.1).symm ⟨q.2, hq⟩).1⟩ := by
  subst h; rfl

private theorem sigma_roundtrip_eq' {r : ℕ} {α β : Fin r → Type*} {J : ∀ i, Finset (α i)}
    {K : ∀ i, Finset (β i)} (π : ∀ i, {x // x ∈ J i} ≃ {y // y ∈ K i})
    {p q : Σ i, α i} (h : p = q) (hp : p.2 ∈ J p.1) (hq : q.2 ∈ J q.1) :
    (⟨p.1, (π p.1 ⟨p.2, hp⟩).1⟩ : Σ i, β i) = ⟨q.1, (π q.1 ⟨q.2, hq⟩).1⟩ := by
  subst h; rfl

section CombineBij

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {r : ℕ} {γ : Fin r → Type*} {δ : Fin r → Type*}
  (ePos : α ≃ Σ i, γ i) (eNeg : β ≃ Σ i, δ i)
  (JPos : ∀ i, Finset (γ i)) (JNeg : ∀ i, Finset (δ i))
  (π : ∀ i, {x // x ∈ JPos i} ≃ {y // y ∈ JNeg i})
  (oldPos newPos : Finset α) (oldNeg newNeg : Finset β)
  (holdPos : ∀ x, x ∈ oldPos ↔ (ePos x).2 ∈ JPos (ePos x).1)
  (holdNeg : ∀ y, y ∈ oldNeg ↔ (eNeg y).2 ∈ JNeg (eNeg y).1)
  (newBij : {x // x ∈ newPos} ≃ {y // y ∈ newNeg})

private noncomputable def combineBijTo (x : {x // x ∈ oldPos ∪ newPos}) :
    {y // y ∈ oldNeg ∪ newNeg} :=
  if hx : x.1 ∈ oldPos then
    let q : Σ i, δ i := ⟨(ePos x.1).1, (π (ePos x.1).1 ⟨(ePos x.1).2, (holdPos x.1).mp hx⟩).1⟩
    ⟨eNeg.symm q, Finset.mem_union_left _ ((holdNeg _).mpr
      (mem_sigma_of_eq (J := JNeg) (eNeg.apply_symm_apply q).symm (π _ _).2))⟩
  else
    let hxnew : x.1 ∈ newPos := (Finset.mem_union.mp x.2).resolve_left hx
    ⟨(newBij ⟨x.1, hxnew⟩).1, Finset.mem_union_right _ (newBij ⟨x.1, hxnew⟩).2⟩

private noncomputable def combineBijInv (y : {y // y ∈ oldNeg ∪ newNeg}) :
    {x // x ∈ oldPos ∪ newPos} :=
  if hy : y.1 ∈ oldNeg then
    let p : Σ i, γ i := ⟨(eNeg y.1).1, ((π (eNeg y.1).1).symm
      ⟨(eNeg y.1).2, (holdNeg y.1).mp hy⟩).1⟩
    ⟨ePos.symm p, Finset.mem_union_left _ ((holdPos _).mpr
      (mem_sigma_of_eq (J := JPos) (ePos.apply_symm_apply p).symm ((π _).symm _).2))⟩
  else
    let hynew : y.1 ∈ newNeg := (Finset.mem_union.mp y.2).resolve_left hy
    ⟨(newBij.symm ⟨y.1, hynew⟩).1, Finset.mem_union_right _ (newBij.symm ⟨y.1, hynew⟩).2⟩

private theorem combineBij_left_inv (hdisjNeg : Disjoint oldNeg newNeg)
    (x : {x // x ∈ oldPos ∪ newPos}) :
    combineBijInv ePos eNeg JPos JNeg π oldPos newPos oldNeg newNeg holdPos holdNeg newBij
      (combineBijTo ePos eNeg JPos JNeg π oldPos newPos oldNeg newNeg holdPos holdNeg newBij x) =
      x := by
  apply Subtype.ext
  by_cases hx : x.1 ∈ oldPos
  · rw [combineBijTo, dite_eq_left hx, combineBijInv]
    set q : Σ i, δ i := ⟨(ePos x.1).1, (π (ePos x.1).1 ⟨(ePos x.1).2, (holdPos x.1).mp hx⟩).1⟩
    have hy : eNeg.symm q ∈ oldNeg := (holdNeg _).mpr
      (mem_sigma_of_eq (J := JNeg) (eNeg.apply_symm_apply q).symm (π _ _).2)
    rw [dite_eq_left hy]; apply ePos.injective; rw [ePos.apply_symm_apply]
    rw [sigma_roundtrip_eq π (eNeg.apply_symm_apply q) _ (π _ _).2]; simp [q]
  · rw [combineBijTo, dite_eq_right hx, combineBijInv]
    have hxnew : x.1 ∈ newPos := (Finset.mem_union.mp x.2).resolve_left hx
    have hy : (newBij ⟨x.1, hxnew⟩).1 ∉ oldNeg :=
      fun h => Finset.disjoint_right.mp hdisjNeg (newBij ⟨x.1, hxnew⟩).2 h
    rw [dite_eq_right hy]; dsimp only
    exact congrArg Subtype.val (newBij.symm_apply_apply ⟨x.1, hxnew⟩)

private theorem combineBij_right_inv (hdisjPos : Disjoint oldPos newPos)
    (y : {y // y ∈ oldNeg ∪ newNeg}) :
    combineBijTo ePos eNeg JPos JNeg π oldPos newPos oldNeg newNeg holdPos holdNeg newBij
      (combineBijInv ePos eNeg JPos JNeg π oldPos newPos oldNeg newNeg holdPos holdNeg newBij y) =
      y := by
  apply Subtype.ext
  by_cases hy : y.1 ∈ oldNeg
  · rw [combineBijInv, dite_eq_left hy, combineBijTo]
    set p : Σ i, γ i := ⟨(eNeg y.1).1, ((π (eNeg y.1).1).symm
      ⟨(eNeg y.1).2, (holdNeg y.1).mp hy⟩).1⟩
    have hx : ePos.symm p ∈ oldPos := (holdPos _).mpr
      (mem_sigma_of_eq (J := JPos) (ePos.apply_symm_apply p).symm ((π _).symm _).2)
    rw [dite_eq_left hx]; apply eNeg.injective; rw [eNeg.apply_symm_apply]
    rw [sigma_roundtrip_eq' π (ePos.apply_symm_apply p) _ ((π _).symm _).2]; simp [p]
  · rw [combineBijInv, dite_eq_right hy, combineBijTo]
    have hynew : y.1 ∈ newNeg := (Finset.mem_union.mp y.2).resolve_left hy
    have hx : (newBij.symm ⟨y.1, hynew⟩).1 ∉ oldPos :=
      fun h => Finset.disjoint_right.mp hdisjPos (newBij.symm ⟨y.1, hynew⟩).2 h
    rw [dite_eq_right hx]; dsimp only
    exact congrArg Subtype.val (newBij.apply_symm_apply ⟨y.1, hynew⟩)

end CombineBij

private noncomputable def buildCombineBundle {d r : ℕ} (w : Fin d → ℤ) (S : Finset (Fin d))
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) (Ms : (i : Fin r) → ValidMatching w (P i)) :
    CombineBundle w S P hdisj hunion Ms := by
  classical
  let ePos := partBitPosEquiv (w := w) P hdisj hunion
  let eNeg := partBitNegEquiv (w := w) P hdisj hunion
  let oldPos := Finset.univ.filter fun x => (ePos x).2 ∈ (Ms (ePos x).1).JPos
  let oldNeg := Finset.univ.filter fun y => (eNeg y).2 ∈ (Ms (eNeg y).1).JNeg
  have holdPos_iff : ∀ x, x ∈ oldPos ↔ (ePos x).2 ∈ (Ms (ePos x).1).JPos := fun x =>
    Finset.mem_filter.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have holdNeg_iff : ∀ y, y ∈ oldNeg ↔ (eNeg y).2 ∈ (Ms (eNeg y).1).JNeg := fun y =>
    Finset.mem_filter.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have holdPos_card : oldPos.card = ∑ i : Fin r, (Ms i).JPos.card :=
    card_filter_equiv_sigma ePos (fun i => (Ms i).JPos)
  have holdNeg_card : oldNeg.card = ∑ i : Fin r, (Ms i).JNeg.card :=
    card_filter_equiv_sigma eNeg (fun i => (Ms i).JNeg)
  let m := combineMatchCount w S P
  have hcounts := posWeight_sub_eq_sum_unmatched w P hdisj hunion Ms
  have htotPos : Fintype.card (WordBitIndex w (wordPos w ∩ S)) = posWeight w S :=
    card_wordBitIndex w (wordPos w ∩ S)
  have htotNeg : Fintype.card (WordBitIndex w (wordNeg w ∩ S)) = negWeight w S :=
    card_wordBitIndex w (wordNeg w ∩ S)
  have hcomplPos : m ≤ oldPosᶜ.card := by
    rw [Finset.card_compl, htotPos, holdPos_card]; dsimp only [m]; rw [← hcounts.2.1]
    exact min_le_left _ _
  have hcomplNeg : m ≤ oldNegᶜ.card := by
    rw [Finset.card_compl, htotNeg, holdNeg_card]; dsimp only [m]; rw [← hcounts.2.1]
    exact min_le_right _ _
  let newPos := Classical.choose (Finset.exists_subset_card_eq hcomplPos)
  let newNeg := Classical.choose (Finset.exists_subset_card_eq hcomplNeg)
  have hnewPos := Classical.choose_spec (Finset.exists_subset_card_eq hcomplPos)
  have hnewNeg := Classical.choose_spec (Finset.exists_subset_card_eq hcomplNeg)
  have hdisjPos : Disjoint oldPos newPos :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_compl.mp (hnewPos.1 hx2)) hx1
  have hdisjNeg : Disjoint oldNeg newNeg :=
    Finset.disjoint_left.mpr fun y hy1 hy2 => (Finset.mem_compl.mp (hnewNeg.1 hy2)) hy1
  have hcard_JPos : (oldPos ∪ newPos).card = min (posWeight w S) (negWeight w S) := by
    rw [Finset.card_union_of_disjoint hdisjPos, holdPos_card, hnewPos.2]
    dsimp only [m]; rw [← hcounts.2.1, ← hcounts.2.2]
  let newBij : {x // x ∈ newPos} ≃ {y // y ∈ newNeg} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hnewPos.2, hnewNeg.2])
  let bijTo := combineBijTo ePos eNeg (fun i => (Ms i).JPos) (fun i => (Ms i).JNeg)
    (fun i => (Ms i).bij) oldPos newPos oldNeg newNeg holdPos_iff holdNeg_iff newBij
  let bijInv := combineBijInv ePos eNeg (fun i => (Ms i).JPos) (fun i => (Ms i).JNeg)
    (fun i => (Ms i).bij) oldPos newPos oldNeg newNeg holdPos_iff holdNeg_iff newBij
  have hbij_left := combineBij_left_inv ePos eNeg (fun i => (Ms i).JPos) (fun i => (Ms i).JNeg)
    (fun i => (Ms i).bij) oldPos newPos oldNeg newNeg holdPos_iff holdNeg_iff newBij hdisjNeg
  have hbij_right := combineBij_right_inv ePos eNeg (fun i => (Ms i).JPos) (fun i => (Ms i).JNeg)
    (fun i => (Ms i).bij) oldPos newPos oldNeg newNeg holdPos_iff holdNeg_iff newBij hdisjPos
  refine ⟨⟨oldPos ∪ newPos, oldNeg ∪ newNeg, ⟨bijTo, bijInv, hbij_left, hbij_right⟩,
    hcard_JPos⟩, newPos, newNeg, newBij, hnewPos.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x; change ePos.symm ⟨i, x⟩ ∈ oldPos ∪ newPos ↔ _
    rw [Finset.mem_union, holdPos_iff]
    exact or_congr_left
      ⟨fun h => mem_sigma_of_eq (J := fun j => (Ms j).JPos) (ePos.apply_symm_apply ⟨i, x⟩) h,
      fun h => mem_sigma_of_eq (J := fun j => (Ms j).JPos) (ePos.apply_symm_apply ⟨i, x⟩).symm h⟩
  · intro i y; change eNeg.symm ⟨i, y⟩ ∈ oldNeg ∪ newNeg ↔ _
    rw [Finset.mem_union, holdNeg_iff]
    exact or_congr_left
      ⟨fun h => mem_sigma_of_eq (J := fun j => (Ms j).JNeg) (eNeg.apply_symm_apply ⟨i, y⟩) h,
      fun h => mem_sigma_of_eq (J := fun j => (Ms j).JNeg) (eNeg.apply_symm_apply ⟨i, y⟩).symm h⟩
  · intro i x hxin hxold
    change ePos.symm ⟨i, x⟩ ∈ newPos at hxin
    exact Finset.disjoint_left.mp hdisjPos ((holdPos_iff _).mpr
      (mem_sigma_of_eq (J := fun j => (Ms j).JPos) (ePos.apply_symm_apply ⟨i, x⟩).symm hxold)) hxin
  · intro i y hyin hyold
    change eNeg.symm ⟨i, y⟩ ∈ newNeg at hyin
    exact Finset.disjoint_left.mp hdisjNeg ((holdNeg_iff _).mpr
      (mem_sigma_of_eq (J := fun j => (Ms j).JNeg) (eNeg.apply_symm_apply ⟨i, y⟩).symm hyold)) hyin
  · intro i x hx hx'
    have hxold : ePos.symm ⟨i, x⟩ ∈ oldPos := (holdPos_iff _).mpr
      (mem_sigma_of_eq (J := fun j => (Ms j).JPos) (ePos.apply_symm_apply ⟨i, x⟩).symm hx)
    change (bijTo ⟨ePos.symm ⟨i, x⟩, hx'⟩).1 = eNeg.symm ⟨i, ((Ms i).bij ⟨x, hx⟩).1⟩
    dsimp [bijTo, combineBijTo]; rw [dite_eq_left hxold]; dsimp only
    exact congrArg eNeg.symm
      (sigma_roundtrip_eq' (fun j => (Ms j).bij) (ePos.apply_symm_apply ⟨i, x⟩) _ hx)
  · intro x hx hx'
    have hxnot : x ∉ oldPos := Finset.disjoint_right.mp hdisjPos hx
    change (bijTo ⟨x, hx'⟩).1 = _; dsimp [bijTo, combineBijTo]; rw [dite_eq_right hxnot]

/-- Combine valid matchings `Ms i` on a partition `P` of `S` into a valid matching on `S`. -/
noncomputable def ValidMatching.combine {d r : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) (Ms : (i : Fin r) → ValidMatching w (P i)) :
    ValidMatching w S := (buildCombineBundle w S P hdisj hunion Ms).M

private noncomputable def splitChoiceEquiv {d r : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) :
    BlockChoice (Sigma.fst : WordVar w → Fin d) S ≃
      ((i : Fin r) → BlockChoice (Sigma.fst : WordVar w → Fin d) (P i)) := by
  classical
  have hPsub : ∀ i, P i ⊆ S := fun i => hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)
  have hex_part : ∀ k ∈ S, ∃! i : Fin r, k ∈ P i := fun k hk => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ hk)
    exact ⟨i, hi, fun j hj => by_contra fun hne => Finset.disjoint_left.mp (hdisj hne) hj hi⟩
  refine
    { toFun := fun c i => BlockChoice.restrict (hPsub i) c
      invFun := fun cs k => ⟨(cs (Classical.choose (hex_part k.1 k.2))
        ⟨k.1, (Classical.choose_spec (hex_part k.1 k.2)).1⟩).1,
        (cs _ ⟨k.1, (Classical.choose_spec (hex_part k.1 k.2)).1⟩).2⟩
      left_inv := fun _ => by funext k; apply Subtype.ext; rfl
      right_inv := fun cs => by
        funext i k; apply Subtype.ext
        have huniq : Classical.choose (hex_part k.1 (hPsub i k.2)) = i :=
          ((Classical.choose_spec (hex_part k.1 (hPsub i k.2))).2 i k.2).symm
        have hEq : ∀ (j : Fin r) (hj : j = i) (hkj : k.1 ∈ P j),
            (cs j ⟨k.1, hkj⟩).1 = (cs i k).1 := by rintro j rfl hkj; rfl
        exact hEq _ huniq _ }

private theorem blockMonomial_splitChoiceEquiv {d r : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S)
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) S) :
    ∑ i : Fin r, blockMonomial Sigma.fst (P i) (splitChoiceEquiv P hdisj hunion c i) =
      blockMonomial Sigma.fst S c := by
  classical
  have hPsub : ∀ i, P i ⊆ S := fun i => hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)
  ext v; rw [Finsupp.finsetSum_apply, blockMonomial_apply]
  by_cases hv : v.1 ∈ S
  · rw [dite_eq_left hv]
    obtain ⟨i₀, -, hi₀⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ hv)
    rw [Finset.sum_eq_single i₀]
    · rw [blockMonomial_apply, dite_eq_left hi₀]; rfl
    · exact fun j _ hji => blockMonomial_apply_of_notMem _ _ fun hj =>
        Finset.disjoint_left.mp (hdisj hji) hj hi₀
    · simp
  · rw [dite_eq_right hv]
    exact Finset.sum_eq_zero fun i _ => blockMonomial_apply_of_notMem _ _ fun hi => hv (hPsub i hi)

private theorem prod_monomial_one {σ K ι : Type*} [CommSemiring K] (s : Finset ι)
    (f : ι → σ →₀ ℕ) :
    (∏ i ∈ s, (MvPolynomial.monomial (f i) (1 : K))) =
      MvPolynomial.monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      MvPolynomial.monomial_mul_monomial, mul_one]

theorem exists_combine_validMatching (K : Type*) [CommSemiring K] {d r : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) (Ms : (i : Fin r) → ValidMatching w (P i)) :
    ∃ (M : ValidMatching w S) (m : ℕ)
      (subTau : (UnmatchedBits M → Bool) → (Fin m → Bool) →
        (i : Fin r) → (UnmatchedBits (Ms i) → Bool)),
      2 * m ≤ ∑ i : Fin r, (∑ j ∈ P i, w j).natAbs ∧
      ∀ τ : UnmatchedBits M → Bool,
        matchedPoly K w S M τ =
          ∑ ρ : Fin m → Bool, ∏ i : Fin r, matchedPoly K w (P i) (Ms i) (subTau τ ρ i) := by
  classical
  let B := buildCombineBundle w S P hdisj hunion Ms
  let m := combineMatchCount w S P
  have hPsub : ∀ i, P i ⊆ S := fun i => hunion ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ i)
  let idxEquiv : {x // x ∈ B.newPos} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, B.card_newPos])
  let subTau : (UnmatchedBits B.M → Bool) → (Fin m → Bool) →
      (i : Fin r) → (UnmatchedBits (Ms i) → Bool) := fun τ ρ i u =>
    match u with
    | Sum.inl ⟨x, hx⟩ =>
      let x' := liftBitPos (hPsub i) x
      if hx' : x' ∈ B.newPos then ρ (idxEquiv ⟨x', hx'⟩)
      else τ (Sum.inl ⟨x', fun hm => ((B.mem_JPos_iff i x).mp hm).elim hx hx'⟩)
    | Sum.inr ⟨y, hy⟩ =>
      let y' := liftBitNeg (hPsub i) y
      if hy' : y' ∈ B.newNeg then ρ (idxEquiv (B.newBij.symm ⟨y', hy'⟩))
      else τ (Sum.inr ⟨y', fun hm => ((B.mem_JNeg_iff i y).mp hm).elim hy hy'⟩)
  refine ⟨B.M, m, subTau, two_mul_combineMatchCount_le w S P, fun τ => ?_⟩
  have hsplitPos : ∀ x : WordBitIndex w (wordPos w ∩ S),
      ∃ (i : Fin r) (xi : WordBitIndex w (wordPos w ∩ P i)), liftBitPos (hPsub i) xi = x := by
    intro ⟨⟨k, hk⟩, b⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ (Finset.mem_inter.mp hk).2)
    exact ⟨i, ⟨⟨k, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk).1, hi⟩⟩, b⟩, rfl⟩
  have hsplitNeg : ∀ y : WordBitIndex w (wordNeg w ∩ S),
      ∃ (i : Fin r) (yi : WordBitIndex w (wordNeg w ∩ P i)), liftBitNeg (hPsub i) yi = y := by
    intro ⟨⟨k, hk⟩, b⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ (Finset.mem_inter.mp hk).2)
    exact ⟨i, ⟨⟨k, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hk).1, hi⟩⟩, b⟩, rfl⟩
  have hkey : ∀ c : BlockChoice (Sigma.fst : WordVar w → Fin d) S,
      (MatchesAssignment B.M τ c ↔ ∃ ρ : Fin m → Bool, ∀ i,
        MatchesAssignment (Ms i) (subTau τ ρ i) (BlockChoice.restrict (hPsub i) c)) ∧
      (∀ ρ₁ ρ₂ : Fin m → Bool,
        (∀ i, MatchesAssignment (Ms i) (subTau τ ρ₁ i) (BlockChoice.restrict (hPsub i) c)) →
        (∀ i, MatchesAssignment (Ms i) (subTau τ ρ₂ i) (BlockChoice.restrict (hPsub i) c)) →
        ρ₁ = ρ₂) := by
    intro c
    have huniq_ρ : ∀ (ρ : Fin m → Bool)
        (h : ∀ i, MatchesAssignment (Ms i) (subTau τ ρ i) (BlockChoice.restrict (hPsub i) c))
        (a : Fin m), ρ a = choiceBit Finset.inter_subset_right c (idxEquiv.symm a).1 := by
      intro ρ h a; obtain ⟨i, x, hx⟩ := hsplitPos (idxEquiv.symm a).1
      have hx' : liftBitPos (hPsub i) x ∈ B.newPos := hx ▸ (idxEquiv.symm a).2
      have hxnot : x ∉ (Ms i).JPos := B.disj_newPos_old i x hx'
      have h2 := (h i).2.1 ⟨x, hxnot⟩; rw [choiceBit_restrict_liftPos] at h2
      have hsub_eq : subTau τ ρ i (Sum.inl ⟨x, hxnot⟩) = ρ a := by
        dsimp [subTau]; rw [dite_eq_left hx']; congr 1
        exact (congrArg (fun z => idxEquiv z) (Subtype.ext hx)).trans (idxEquiv.apply_symm_apply a)
      rw [hsub_eq] at h2; exact hx ▸ h2.symm
    refine ⟨⟨fun hM => ?_, ?_⟩, fun ρ₁ ρ₂ h1 h2 => funext fun a =>
        (huniq_ρ ρ₁ h1 a).trans (huniq_ρ ρ₂ h2 a).symm⟩
    · refine ⟨fun a => choiceBit Finset.inter_subset_right c (idxEquiv.symm a).1, fun i => ?_⟩
      refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
      · have hx' : liftBitPos (hPsub i) x.1 ∈ B.M.JPos := (B.mem_JPos_iff i x.1).mpr (Or.inl x.2)
        have h1 := hM.1 ⟨liftBitPos (hPsub i) x.1, hx'⟩; rw [B.bij_old i x.1 x.2 hx'] at h1
        rw [choiceBit_restrict_liftPos, choiceBit_restrict_liftNeg]; exact h1
      · rw [choiceBit_restrict_liftPos]; dsimp [subTau]
        by_cases hx'new : liftBitPos (hPsub i) x.1 ∈ B.newPos
        · rw [dite_eq_left hx'new, idxEquiv.symm_apply_apply]
        · rw [dite_eq_right hx'new]
          exact hM.2.1 ⟨_, fun hm => ((B.mem_JPos_iff i x.1).mp hm).elim x.2 hx'new⟩
      · rw [choiceBit_restrict_liftNeg]; dsimp [subTau]
        by_cases hy'new : liftBitNeg (hPsub i) y.1 ∈ B.newNeg
        · rw [dite_eq_left hy'new, idxEquiv.symm_apply_apply]
          let x0 := B.newBij.symm ⟨liftBitNeg (hPsub i) y.1, hy'new⟩
          obtain ⟨k, xk, hxk⟩ := hsplitPos x0.1
          have hx0M : x0.1 ∈ B.M.JPos :=
            hxk ▸ (B.mem_JPos_iff k xk).mpr (Or.inr (hxk.symm ▸ x0.2))
          have h1 := hM.1 ⟨x0.1, hx0M⟩
          rw [B.bij_new x0.1 x0.2 hx0M,
            congrArg Subtype.val (B.newBij.apply_symm_apply ⟨_, hy'new⟩)] at h1
          exact h1.symm
        · rw [dite_eq_right hy'new]
          exact hM.2.2 ⟨_, fun hm => ((B.mem_JNeg_iff i y.1).mp hm).elim y.2 hy'new⟩
    · rintro ⟨ρ, h⟩; refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
      · rcases x with ⟨xval, hxval⟩; obtain ⟨i, xi, rfl⟩ := hsplitPos xval
        rcases (B.mem_JPos_iff i xi).mp hxval with h1 | h2
        · have hsub1 := (h i).1 ⟨xi, h1⟩
          rw [choiceBit_restrict_liftPos, choiceBit_restrict_liftNeg] at hsub1
          rw [B.bij_old i xi h1 hxval]; exact hsub1
        · have hnot_pos : xi ∉ (Ms i).JPos := B.disj_newPos_old i xi h2
          have hp_lhs := (h i).2.1 ⟨xi, hnot_pos⟩; rw [choiceBit_restrict_liftPos] at hp_lhs
          have hsub_pos : subTau τ ρ i (Sum.inl ⟨xi, hnot_pos⟩) =
              ρ (idxEquiv ⟨liftBitPos (hPsub i) xi, h2⟩) := by dsimp [subTau]; rw [dite_eq_left h2]
          rw [hsub_pos] at hp_lhs
          obtain ⟨j, yj, hyj⟩ := hsplitNeg (B.newBij ⟨liftBitPos (hPsub i) xi, h2⟩).1
          have hy'new : liftBitNeg (hPsub j) yj ∈ B.newNeg :=
            hyj ▸ (B.newBij ⟨liftBitPos (hPsub i) xi, h2⟩).2
          have hnot_neg : yj ∉ (Ms j).JNeg := B.disj_newNeg_old j yj hy'new
          have hp_rhs := (h j).2.2 ⟨yj, hnot_neg⟩; rw [choiceBit_restrict_liftNeg] at hp_rhs
          have hsub_neg : subTau τ ρ j (Sum.inr ⟨yj, hnot_neg⟩) =
              ρ (idxEquiv ⟨liftBitPos (hPsub i) xi, h2⟩) := by
            dsimp [subTau]; rw [dite_eq_left hy'new]; congr 1
            have : (⟨liftBitNeg (hPsub j) yj, hy'new⟩ : {z // z ∈ B.newNeg}) =
                B.newBij ⟨liftBitPos (hPsub i) xi, h2⟩ := Subtype.ext hyj
            rw [this, B.newBij.symm_apply_apply]
          rw [hsub_neg] at hp_rhs; rw [hyj] at hp_rhs
          rw [B.bij_new _ h2 hxval]; exact hp_lhs.trans hp_rhs.symm
      · rcases x with ⟨xval, hxval⟩; obtain ⟨i, xi, rfl⟩ := hsplitPos xval
        have hp := (h i).2.1 ⟨xi, fun h1 => hxval ((B.mem_JPos_iff i xi).mpr (Or.inl h1))⟩
        rw [choiceBit_restrict_liftPos] at hp; dsimp [subTau] at hp
        rw [dite_eq_right fun h2 => hxval ((B.mem_JPos_iff i xi).mpr (Or.inr h2))] at hp; exact hp
      · rcases y with ⟨yval, hyval⟩; obtain ⟨i, yi, rfl⟩ := hsplitNeg yval
        have hp := (h i).2.2 ⟨yi, fun h1 => hyval ((B.mem_JNeg_iff i yi).mpr (Or.inl h1))⟩
        rw [choiceBit_restrict_liftNeg] at hp; dsimp [subTau] at hp
        rw [dite_eq_right fun h2 => hyval ((B.mem_JNeg_iff i yi).mpr (Or.inr h2))] at hp; exact hp
  have hprod_expand : ∀ ρ : Fin m → Bool,
      ∏ i : Fin r, matchedPoly K w (P i) (Ms i) (subTau τ ρ i) =
        ∑ c : BlockChoice (Sigma.fst : WordVar w → Fin d) S,
          if ∀ i, MatchesAssignment (Ms i) (subTau τ ρ i) (BlockChoice.restrict (hPsub i) c) then
            MvPolynomial.monomial (blockMonomial Sigma.fst S c) 1 else 0 := by
    intro ρ; simp only [matchedPoly_eq_sum]; rw [Fintype.prod_sum]
    refine Finset.sum_bij (fun cs _ => (splitChoiceEquiv P hdisj hunion).symm cs)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h =>
        (splitChoiceEquiv P hdisj hunion).symm.injective h)
      (fun c _ => ⟨splitChoiceEquiv P hdisj hunion c, Finset.mem_univ _,
        (splitChoiceEquiv P hdisj hunion).symm_apply_apply c⟩) fun cs _ => ?_
    have hcs : ∀ i, BlockChoice.restrict (hPsub i)
        ((splitChoiceEquiv P hdisj hunion).symm cs) = cs i := fun i => by
      change (splitChoiceEquiv P hdisj hunion ((splitChoiceEquiv P hdisj hunion).symm cs)) i = cs i
      rw [Equiv.apply_symm_apply]
    simp only [hcs]
    by_cases hall : ∀ i : Fin r, MatchesAssignment (Ms i) (subTau τ ρ i) (cs i)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h),
        Finset.prod_congr rfl fun i _ => ite_eq_left_iff.mpr (fun h => absurd (hall i) h),
        prod_monomial_one]
      have heq := blockMonomial_splitChoiceEquiv P hdisj hunion
        ((splitChoiceEquiv P hdisj hunion).symm cs)
      exact congrArg (fun m => MvPolynomial.monomial m (1 : K))
        (by simpa only [Equiv.apply_symm_apply] using heq)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
      push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hprod_expand]; rw [Finset.sum_comm, matchedPoly_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hM : MatchesAssignment B.M τ c
  · rw [ite_eq_left_iff.mpr (fun h => absurd hM h)]
    obtain ⟨ρ₀, hρ₀⟩ := (hkey c).1.mp hM
    rw [Finset.sum_eq_single ρ₀]
    · simp [hρ₀]
    · intro ρ _ hne
      have : ¬ ∀ i, MatchesAssignment (Ms i) (subTau τ ρ i)
          (BlockChoice.restrict (hPsub i) c) := fun h => hne ((hkey c).2 ρ ρ₀ h hρ₀)
      simp [this]
    · simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hM)]; symm
    refine Finset.sum_eq_zero fun ρ _ => ?_
    have : ¬ ∀ i, MatchesAssignment (Ms i) (subTau τ ρ i)
        (BlockChoice.restrict (hPsub i) c) := fun h => hM ((hkey c).1.mpr ⟨ρ, h⟩)
    simp [this]

end Combine

/-! ### Depth-preserving distributed combination (`SumOfProdDecomp`) -/

section Distribute

/-- A sum-of-products set-multilinear decomposition of `p` on block set `S`, having `k`
summands, each a scalar multiple of a product of set-multilinear formulas on disjoint block sets
covering `S` of product-depth at most `δ` and total child node count at most `B`. -/
structure SumOfProdDecomp {K : Type*} [CommSemiring K] {N d : ℕ}
    (blk : Fin N → Fin d) (S : Finset (Fin d)) (δ k B : ℕ)
    (p : MvPolynomial (Fin N) K) : Type _ where
  /-- Number of factors in the `a`-th product summand. -/
  arity : Fin k → ℕ
  /-- Scalar coefficient of the `a`-th product summand. -/
  coeff : Fin k → K
  /-- Disjoint block subsets for the factors of the `a`-th summand. -/
  parts : (a : Fin k) → Fin (arity a) → Finset (Fin d)
  /-- Subformulas for the factors of the `a`-th summand. -/
  factors : (a : Fin k) → Fin (arity a) → SPFormula K N
  /-- The block subsets of each summand are pairwise disjoint. -/
  disj : ∀ a, Pairwise (Disjoint on parts a)
  /-- The block subsets of each summand cover `S`. -/
  union_eq : ∀ a, Finset.univ.biUnion (parts a) = S
  /-- Each factor is syntactically set-multilinear on its block subset. -/
  isSetMultilinear : ∀ a l, (factors a l).IsSetMultilinear blk (parts a l)
  /-- Each factor has product-depth at most `δ`. -/
  depth_le : ∀ a l, (factors a l).productDepth ≤ δ
  /-- Total node count of the factors in each summand is at most `B`. -/
  nodeCount_sum_le : ∀ a, ∑ l, (factors a l).nodeCount ≤ B
  /-- The sum of products equals `p`. -/
  poly_eq : (∑ a : Fin k, C (coeff a) * ∏ l : Fin (arity a), (factors a l).polynomial) = p

/-- Convert a `SumOfProdDecomp` into an `SPFormula` of product-depth at most `δ + 1`. -/
noncomputable def SumOfProdDecomp.toSPFormula {K : Type*} [CommSemiring K] {N d : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {δ k B : ℕ} {p : MvPolynomial (Fin N) K}
    (D : SumOfProdDecomp blk S δ k B p) : SPFormula K N :=
  SPFormula.sumOn Finset.univ D.coeff fun a => SPFormula.prodOn Finset.univ (D.factors a)

theorem SumOfProdDecomp.isSetMultilinear_toSPFormula {K : Type*} [CommSemiring K] {N d : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {δ k B : ℕ} {p : MvPolynomial (Fin N) K}
    (D : SumOfProdDecomp blk S δ k B p) : D.toSPFormula.IsSetMultilinear blk S :=
  SPFormula.isSetMultilinear_sumOn _ fun a _ =>
    (congrArg (SPFormula.IsSetMultilinear _ _) (D.union_eq a)).mp
      (SPFormula.isSetMultilinear_prodOn ((D.disj a).set_pairwise _) fun l _ =>
        D.isSetMultilinear a l)

theorem SumOfProdDecomp.productDepth_toSPFormula_le {K : Type*} [CommSemiring K] {N d : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {δ k B : ℕ} {p : MvPolynomial (Fin N) K}
    (D : SumOfProdDecomp blk S δ k B p) : D.toSPFormula.productDepth ≤ δ + 1 :=
  SPFormula.productDepth_sumOn_le _ fun a _ =>
    SPFormula.productDepth_prodOn_le fun l _ => D.depth_le a l

theorem SumOfProdDecomp.nodeCount_toSPFormula_le {K : Type*} [CommSemiring K] {N d : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {δ k B : ℕ} {p : MvPolynomial (Fin N) K}
    (D : SumOfProdDecomp blk S δ k B p) : D.toSPFormula.nodeCount ≤ 1 + k * (1 + B) := by
  rw [SumOfProdDecomp.toSPFormula, SPFormula.nodeCount_sumOn]
  have hsum : ∑ a : Fin k, (SPFormula.prodOn Finset.univ (D.factors a)).nodeCount ≤
      ∑ _a : Fin k, (1 + B) := Finset.sum_le_sum fun a _ => by
    rw [SPFormula.nodeCount_prodOn]; have := D.nodeCount_sum_le a; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum; omega

@[simp]
theorem SumOfProdDecomp.polynomial_toSPFormula {K : Type*} [CommSemiring K] {N d : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {δ k B : ℕ} {p : MvPolynomial (Fin N) K}
    (D : SumOfProdDecomp blk S δ k B p) : D.toSPFormula.polynomial = p := by
  rw [SumOfProdDecomp.toSPFormula, SPFormula.polynomial_sumOn]
  simp_rw [SPFormula.polynomial_prodOn]; exact D.poly_eq

/-- Any single set-multilinear `SPFormula` of depth `≤ δ` and size `≤ B` is a `1`-term
`SumOfProdDecomp`. -/
def SumOfProdDecomp.ofFormula {K : Type*} [CommSemiring K] {N d : ℕ} {blk : Fin N → Fin d}
    {S : Finset (Fin d)} {δ B : ℕ} (F : SPFormula K N) (hsm : F.IsSetMultilinear blk S)
    (hdepth : F.productDepth ≤ δ) (hnode : F.nodeCount ≤ B) :
    SumOfProdDecomp blk S δ 1 B F.polynomial where
  arity _ := 1; coeff _ := 1; parts _ _ := S; factors _ _ := F
  disj _ i j hij := absurd (Subsingleton.elim i j) hij; union_eq _ := by ext x; simp
  isSetMultilinear _ _ := hsm; depth_le _ _ := hdepth; nodeCount_sum_le _ := by simpa using hnode
  poly_eq := by simp

/-- Take a finite sum of `SumOfProdDecomp`s over `ι` indices with a common child bound `B`. -/
noncomputable def SumOfProdDecomp.finSum {K : Type*} [CommSemiring K] {N d ι : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {δ B : ℕ} {k : Fin ι → ℕ}
    {q : Fin ι → MvPolynomial (Fin N) K}
    (D : ∀ j : Fin ι, SumOfProdDecomp blk S δ (k j) B (q j)) :
    SumOfProdDecomp blk S δ (∑ j : Fin ι, k j) B (∑ j : Fin ι, q j) := by
  classical
  let e : (Σ j : Fin ι, Fin (k j)) ≃ Fin (∑ j : Fin ι, k j) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
  refine
    { arity := fun a => (D (e.symm a).1).arity (e.symm a).2,
      coeff := fun a => (D (e.symm a).1).coeff (e.symm a).2,
      parts := fun a => (D (e.symm a).1).parts (e.symm a).2,
      factors := fun a => (D (e.symm a).1).factors (e.symm a).2,
      disj := fun a => (D (e.symm a).1).disj (e.symm a).2,
      union_eq := fun a => (D (e.symm a).1).union_eq (e.symm a).2,
      isSetMultilinear := fun a l => (D (e.symm a).1).isSetMultilinear (e.symm a).2 l,
      depth_le := fun a l => (D (e.symm a).1).depth_le (e.symm a).2 l,
      nodeCount_sum_le := fun a => (D (e.symm a).1).nodeCount_sum_le (e.symm a).2, poly_eq := ?_ }
  rw [Fintype.sum_equiv e.symm _ (fun p =>
    C ((D p.1).coeff p.2) * ∏ l, ((D p.1).factors p.2 l).polynomial) (fun _ => rfl),
    Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => (D j).poly_eq

private theorem disj_sigma_parts {r d : ℕ} {arity : Fin r → ℕ}
    {parts : ∀ i, Fin (arity i) → Finset (Fin d)}
    (hdisj : ∀ i, Pairwise (Disjoint on parts i)) {p₁ p₂ : Σ i, Fin (arity i)}
    (hne : p₁ ≠ p₂) (hi : p₁.1 = p₂.1) : Disjoint (parts p₁.1 p₁.2) (parts p₂.1 p₂.2) := by
  rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩; dsimp at hi; subst hi
  exact hdisj i₁ fun h => hne (by subst h; rfl)

/-- Distribute a product of `SumOfProdDecomp`s over a partition `P` of `S`, preserving depth `δ`. -/
noncomputable def SumOfProdDecomp.prod {K : Type*} [CommSemiring K] {N d r : ℕ}
    {blk : Fin N → Fin d} {S : Finset (Fin d)} {P : Fin r → Finset (Fin d)}
    (hdisj : Pairwise (Disjoint on P)) (hunion : Finset.univ.biUnion P = S)
    {δ : ℕ} {k B : Fin r → ℕ} {q : Fin r → MvPolynomial (Fin N) K}
    (D : ∀ i : Fin r, SumOfProdDecomp blk (P i) δ (k i) (B i) (q i)) :
    SumOfProdDecomp blk S δ (∏ i : Fin r, k i) (∑ i : Fin r, B i) (∏ i : Fin r, q i) := by
  classical
  let e : ((i : Fin r) → Fin (k i)) ≃ Fin (∏ i : Fin r, k i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let eChild (α : (i : Fin r) → Fin (k i)) :
      (Σ i : Fin r, Fin ((D i).arity (α i))) ≃ Fin (∑ i : Fin r, (D i).arity (α i)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
  refine
    { arity := fun a => ∑ i : Fin r, (D i).arity (e.symm a i),
      coeff := fun a => ∏ i : Fin r, (D i).coeff (e.symm a i),
      parts := fun a l => ((D ((eChild (e.symm a)).symm l).1).parts
        (e.symm a ((eChild (e.symm a)).symm l).1) ((eChild (e.symm a)).symm l).2),
      factors := fun a l => ((D ((eChild (e.symm a)).symm l).1).factors
        (e.symm a ((eChild (e.symm a)).symm l).1) ((eChild (e.symm a)).symm l).2),
      disj := ?_, union_eq := ?_,
      isSetMultilinear := fun a l => ((D ((eChild (e.symm a)).symm l).1).isSetMultilinear
        (e.symm a ((eChild (e.symm a)).symm l).1) ((eChild (e.symm a)).symm l).2),
      depth_le := fun a l => ((D ((eChild (e.symm a)).symm l).1).depth_le
        (e.symm a ((eChild (e.symm a)).symm l).1) ((eChild (e.symm a)).symm l).2),
      nodeCount_sum_le := ?_, poly_eq := ?_ }
  · intro a l₁ l₂ hne; dsimp [Function.onFun]
    let α := e.symm a; let p₁ := (eChild α).symm l₁; let p₂ := (eChild α).symm l₂
    by_cases hi : p₁.1 = p₂.1
    · exact @disj_sigma_parts r d (fun i => (D i).arity (α i)) (fun i => (D i).parts (α i))
        (fun i => (D i).disj (α i)) p₁ p₂ (fun h => hne ((eChild α).symm.injective h)) hi
    · exact Disjoint.mono
        ((Finset.subset_biUnion_of_mem (fun l => (D p₁.1).parts (α p₁.1) l)
          (Finset.mem_univ p₁.2)).trans_eq ((D p₁.1).union_eq (α p₁.1)))
        ((Finset.subset_biUnion_of_mem (fun l => (D p₂.1).parts (α p₂.1) l)
          (Finset.mem_univ p₂.2)).trans_eq ((D p₂.1).union_eq (α p₂.1))) (hdisj hi)
  · intro a; set α := e.symm a; rw [← hunion]
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
    · rintro ⟨l, hx⟩; set p := (eChild α).symm l; refine ⟨p.1, ?_⟩
      rw [← (D p.1).union_eq (α p.1), Finset.mem_biUnion]; exact ⟨p.2, Finset.mem_univ _, hx⟩
    · rintro ⟨i, hx⟩; rw [← (D i).union_eq (α i), Finset.mem_biUnion] at hx
      obtain ⟨l, _, hx⟩ := hx; refine ⟨eChild α ⟨i, l⟩, ?_⟩; rw [Equiv.symm_apply_apply]; exact hx
  · intro a; set α := e.symm a
    rw [Fintype.sum_equiv (eChild α).symm _ (fun p =>
      ((D p.1).factors (α p.1) p.2).nodeCount) (fun _ => rfl), Fintype.sum_sigma]
    exact Finset.sum_le_sum fun i _ => (D i).nodeCount_sum_le (α i)
  · rw [Fintype.sum_equiv e.symm _ (fun α => C (∏ i, (D i).coeff (α i)) *
      ∏ l : Fin (∑ i, (D i).arity (α i)),
        let p := (eChild α).symm l; ((D p.1).factors (α p.1) p.2).polynomial) (fun _ => rfl)]
    symm
    calc ∏ i : Fin r, q i = ∏ i : Fin r, ∑ a : Fin (k i), C ((D i).coeff a) *
            ∏ l : Fin ((D i).arity a), ((D i).factors a l).polynomial :=
          Finset.prod_congr rfl fun i _ => ((D i).poly_eq).symm
      _ = ∑ α : (i : Fin r) → Fin (k i), ∏ i : Fin r, C ((D i).coeff (α i)) *
            ∏ l : Fin ((D i).arity (α i)), ((D i).factors (α i) l).polynomial := by
          rw [Fintype.prod_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.prod_mul_distrib, map_prod]; congr 1
          rw [Fintype.prod_equiv (eChild α).symm _ (fun p =>
            ((D p.1).factors (α p.1) p.2).polynomial) (fun _ => rfl)]
          exact (Fintype.prod_sigma (fun p : Σ i, Fin ((D i).arity (α i)) =>
            ((D p.1).factors (α p.1) p.2).polynomial)).symm

theorem sumOfProdDecomp_depth_one (K : Type*) [CommSemiring K] {d N : ℕ}
    (w : Fin d → ℤ) (S : Finset (Fin d)) (M : ValidMatching w S) (τ : UnmatchedBits M → Bool)
    (f : WordVar w ≃ Fin N) : Nonempty (SumOfProdDecomp (fun j => (f.symm j).1) S 0
      (2 ^ min (posWeight w S) (negWeight w S)) S.card (rename f (matchedPoly K w S M τ))) := by
  classical
  let e : ({x // x ∈ M.JPos} → Bool) ≃ Fin (2 ^ min (posWeight w S) (negWeight w S)) :=
    Fintype.equivFinOfCardEq
      (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, M.card_JPos])
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨
    { arity := fun _ => S.card, coeff := fun _ => 1, parts := fun _ l => {(eS.symm l).1},
      factors := fun a l =>
        Cslib.Circuits.Formula.input (f (assignOfMatched M τ (e.symm a) (eS.symm l)).1),
      disj := fun _ l₁ l₂ hne => by
        dsimp [Function.onFun]; rw [Finset.disjoint_singleton]
        exact fun h => hne (eS.symm.injective (Subtype.ext h)),
      union_eq := fun _ => by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨l, h⟩ => h ▸ (eS.symm l).2, fun hx => ⟨eS ⟨x, hx⟩, by simp⟩⟩,
      isSetMultilinear := fun a l => by
        simpa [(assignOfMatched M τ (e.symm a) (eS.symm l)).2] using
          SPFormula.IsSetMultilinear.input (K := K) (blk := fun j => (f.symm j).1)
            (f (assignOfMatched M τ (e.symm a) (eS.symm l)).1),
      depth_le := fun _ _ => (SPFormula.productDepth_input _).le,
      nodeCount_sum_le := fun _ => by simp, poly_eq := ?_ }⟩
  rw [Fintype.sum_equiv e.symm _ (fun ρ => C (1 : K) * ∏ l : Fin S.card, SPFormula.polynomial
    (Cslib.Circuits.Formula.input (f (assignOfMatched M τ ρ (eS.symm l)).1))) (fun _ => rfl),
    matchedPoly_eq_sum_assignOfMatched, map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [C_1, one_mul, map_prod]; simp only [SPFormula.polynomial_input, rename_X]
  exact Fintype.prod_equiv eS.symm _ (fun s => (X (f (assignOfMatched M τ ρ s).1) :
    MvPolynomial (Fin N) K)) (fun _ => rfl)

theorem sumOfProdDecomp_combine (K : Type*) [CommSemiring K] {d r N δ : ℕ}
    (w : Fin d → ℤ) (S : Finset (Fin d)) (P : Fin r → Finset (Fin d))
    (hdisj : Pairwise (Disjoint on P)) (hunion : Finset.univ.biUnion P = S)
    (Ms : (i : Fin r) → ValidMatching w (P i)) (f : WordVar w ≃ Fin N) (B : Fin r → ℕ)
    (hsub : ∀ (i : Fin r) (τi : UnmatchedBits (Ms i) → Bool), ∃ G : SPFormula K N,
      G.IsSetMultilinear (fun j => (f.symm j).1) (P i) ∧ G.productDepth ≤ δ ∧
      G.nodeCount ≤ B i ∧ G.polynomial = rename f (matchedPoly K w (P i) (Ms i) τi)) :
    ∃ (M : ValidMatching w S) (m : ℕ), 2 * m ≤ ∑ i : Fin r, (∑ j ∈ P i, w j).natAbs ∧
      ∀ τ : UnmatchedBits M → Bool, Nonempty (SumOfProdDecomp (fun j => (f.symm j).1) S δ
        (2 ^ m) (∑ i : Fin r, B i) (rename f (matchedPoly K w S M τ))) := by
  classical
  obtain ⟨M, m, subTau, hm, hdecomp⟩ := exists_combine_validMatching K w S P hdisj hunion Ms
  refine ⟨M, m, hm, fun τ => ?_⟩
  choose G hG_sm hG_depth hG_node hG_poly using fun ρ i => hsub i (subTau τ ρ i)
  let e : (Fin m → Bool) ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨
    { arity := fun _ => r, coeff := fun _ => 1, parts := fun _ i => P i,
      factors := fun a i => G (e.symm a) i, disj := fun _ => hdisj, union_eq := fun _ => hunion,
      isSetMultilinear := fun a i => hG_sm (e.symm a) i,
      depth_le := fun a i => hG_depth (e.symm a) i,
      nodeCount_sum_le := fun a => Finset.sum_le_sum fun i _ => hG_node (e.symm a) i,
      poly_eq := ?_ }⟩
  rw [Fintype.sum_equiv e.symm _ (fun ρ => C (1 : K) * ∏ i : Fin r, (G ρ i).polynomial)
    (fun _ => rfl), hdecomp τ, map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [C_1, one_mul, map_prod]; exact Finset.prod_congr rfl fun i _ => hG_poly ρ i

theorem exists_formula_combine (K : Type*) [CommSemiring K] {d r N δ : ℕ} (w : Fin d → ℤ)
    (S : Finset (Fin d)) (P : Fin r → Finset (Fin d)) (hdisj : Pairwise (Disjoint on P))
    (hunion : Finset.univ.biUnion P = S) (Ms : (i : Fin r) → ValidMatching w (P i))
    (f : WordVar w ≃ Fin N) (B : Fin r → ℕ)
    (hsub : ∀ (i : Fin r) (τi : UnmatchedBits (Ms i) → Bool), ∃ G : SPFormula K N,
      G.IsSetMultilinear (fun j => (f.symm j).1) (P i) ∧ G.productDepth ≤ δ ∧
      G.nodeCount ≤ B i ∧ G.polynomial = rename f (matchedPoly K w (P i) (Ms i) τi)) :
    ∃ (M : ValidMatching w S) (m : ℕ), 2 * m ≤ ∑ i : Fin r, (∑ j ∈ P i, w j).natAbs ∧
      ∀ τ : UnmatchedBits M → Bool, ∃ F : SPFormula K N,
        F.IsSetMultilinear (fun j => (f.symm j).1) S ∧ F.productDepth ≤ δ + 1 ∧
        F.nodeCount ≤ 1 + 2 ^ m * (1 + ∑ i : Fin r, B i) ∧
        F.polynomial = rename f (matchedPoly K w S M τ) := by
  obtain ⟨M, m, hm, hD⟩ := sumOfProdDecomp_combine K w S P hdisj hunion Ms f B hsub
  refine ⟨M, m, hm, fun τ => ?_⟩; obtain ⟨D⟩ := hD τ
  exact ⟨D.toSPFormula, D.isSetMultilinear_toSPFormula, D.productDepth_toSPFormula_le,
    D.nodeCount_toSPFormula_le, D.polynomial_toSPFormula⟩

theorem exists_formula_combine_same_depth (K : Type*) [CommSemiring K] {d r N δ : ℕ}
    (w : Fin d → ℤ) (S : Finset (Fin d)) (P : Fin r → Finset (Fin d))
    (hdisj : Pairwise (Disjoint on P)) (hunion : Finset.univ.biUnion P = S)
    (Ms : (i : Fin r) → ValidMatching w (P i)) (f : WordVar w ≃ Fin N)
    (K_bound B : Fin r → ℕ)
    (hsub : ∀ (i : Fin r) (τi : UnmatchedBits (Ms i) → Bool), ∃ k ≤ K_bound i,
      Nonempty (SumOfProdDecomp (fun j => (f.symm j).1) (P i) δ k (B i)
        (rename f (matchedPoly K w (P i) (Ms i) τi)))) :
    ∃ (M : ValidMatching w S) (m : ℕ), 2 * m ≤ ∑ i : Fin r, (∑ j ∈ P i, w j).natAbs ∧
      ∀ τ : UnmatchedBits M → Bool, ∃ F : SPFormula K N,
        F.IsSetMultilinear (fun j => (f.symm j).1) S ∧ F.productDepth ≤ δ + 1 ∧
        F.nodeCount ≤ 1 + 2 ^ m * (∏ i : Fin r, K_bound i) * (1 + ∑ i : Fin r, B i) ∧
        F.polynomial = rename f (matchedPoly K w S M τ) := by
  classical
  obtain ⟨M, m, subTau, hm, hdecomp⟩ := exists_combine_validMatching K w S P hdisj hunion Ms
  refine ⟨M, m, hm, fun τ => ?_⟩
  let e : (Fin m → Bool) ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq (by simp)
  have hρ : ∀ ρ : Fin m → Bool, ∃ k ≤ ∏ i : Fin r, K_bound i,
      Nonempty (SumOfProdDecomp (fun j => (f.symm j).1) S δ k (∑ i : Fin r, B i)
        (∏ i : Fin r, rename f (matchedPoly K w (P i) (Ms i) (subTau τ ρ i)))) := by
    intro ρ; choose k hk_le hD using fun i => hsub i (subTau τ ρ i)
    exact ⟨∏ i : Fin r, k i, Finset.prod_le_prod (fun i _ => hk_le i),
      ⟨SumOfProdDecomp.prod hdisj hunion fun i => Classical.choice (hD i)⟩⟩
  choose k_ρ hk_ρ hD_ρ using fun a : Fin (2 ^ m) => hρ (e.symm a)
  let Dsum := SumOfProdDecomp.finSum fun a => Classical.choice (hD_ρ a)
  refine ⟨Dsum.toSPFormula, Dsum.isSetMultilinear_toSPFormula, Dsum.productDepth_toSPFormula_le,
    ?_, ?_⟩
  · have hk_sum : ∑ a : Fin (2 ^ m), k_ρ a ≤ 2 ^ m * ∏ i : Fin r, K_bound i :=
      (Finset.sum_le_sum fun a _ => hk_ρ a).trans_eq (by simp [Finset.sum_const])
    exact Dsum.nodeCount_toSPFormula_le.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk_sum) 1)
  · rw [Dsum.polynomial_toSPFormula, Fintype.sum_equiv e.symm _ (fun ρ =>
      ∏ i : Fin r, rename f (matchedPoly K w (P i) (Ms i) (subTau τ ρ i))) (fun _ => rfl),
      hdecomp τ, map_sum]
    exact Finset.sum_congr rfl fun ρ _ => (map_prod _ _ _).symm

end Distribute

end Papers.lipics_mfcs_2022_18
