module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Alnour Altoum, Mariam
   Zaarour, "Integer Representations of Classical Weyl Groups", arXiv:2211.00427,
   https://arxiv.org/abs/2211.00427. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.TypeD
public import Papers.arxiv_2211_00427.NumberSystem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Integer Representation of Even-Signed Permutations

This module formalizes Section 1 (the group $D_n$ of even-signed permutations acting on
$I_n = \{-n, \dots, -1, 1, \dots, n\}$) and Section 3 ("Integer Representation of Even-Signed
Permutations") of Hasan Arslan, Alnour Altoum, and Mariam Zaarour, "Integer Representations of
Classical Weyl Groups" (`arXiv:2211.00427`).

## Main declarations

- `SignedDomain`, `negSignedDomain`, `val_negSignedDomain`, `negSignedDomain_involutive`,
  `OddSignedBijection`, `instGroupOddSignedBijection`, `OddSignedBijection.one_def`,
  `OddSignedBijection.mul_def`, `OddSignedBijection.inv_def`, `OddSignedBijection.val_one`,
  `OddSignedBijection.val_mul`, `OddSignedBijection.val_inv`, `signedDomainIdx`,
  `posSignedDomain`, `signedPermToOddFun`, `oddBijectionToPerm`, `oddBijectionToSignedPerm`,
  `signedPermEquivOddBijection`, `signedPermEquivOddBijection_apply_pos`,
  `signedPermEquivOddBijection_apply_neg`, `card_typeDSubgroup_eq`, `card_typeDSubgroup_zero`:
  realization of the hyperoctahedral group $B_n$ as sign-equivariant permutations of $I_n$,
  explicit group isomorphism with `SignedPerm n`, and cardinality $2^{n - 1} n!$ of $D_n$.
- `Subexceedant`, `Subexceedant.val1`, `Subexceedant.toPerm`, `Subexceedant.ofPerm`,
  `Subexceedant.ofPerm_toPerm`, `Subexceedant.toPerm_ofPerm`, `Subexceedant.toPerm_eq_list_foldl`,
  `digitsToSubexceedant`, `digitsToSubexceedant_val1_zero`,
  `digitsToSubexceedant_val1_succ`, `digitsToSubexceedant_bounds`:
  subexceedant functions on $\{1, \dots, n\}$, the Mantaci–Rakotondrajao bijection
  $\phi(f) = (n\, f(n)) \cdots (1\, f(1))$ with $S_n$, and the subexceedant function
  $f(1) = 1$, $f(i) = 1 + \lfloor d_{i - 1} / 2 \rfloor$ ($2 \le i \le n$) associated to a
  $D_n$-type numeral.
- `oddDigitCount`, `oddDigitCount_def`, `digitsSign`, `digitsSign_zero`, `digitsSign_succ`,
  `digitsToSignedPerm`, `digitsToSignedPerm_negCount`, `digitsToSignedPerm_mem_typeDSubgroup`,
  `digitsToTypeD`, `natToTypeD`: odd-digit counter $\tau(x)$, sign assignment
  $s_1 = (-1)^{\tau(x)}$ and $s_i = (-1)^{d_{i - 1}}$, and forward map into $D_n$.
- `typeDRemBit`, `typeDToDigits`, `typeDToDigits_oddDigitCount`,
  `sign_zero_eq_decide_odd_oddDigitCount`, `typeDToNat`: inverse algorithm extracting the
  $D_n$-type digits and integer from an even-signed permutation together with parity verification
  at the first coordinate.
- `typeDToDigits_digitsToTypeD`, `digitsToTypeD_typeDToDigits`, `digitsEquivTypeD`,
  `digitsEquivTypeD_apply`, `digitsEquivTypeD_symm_apply`, `typeDIntEquiv`,
  `typeDIntEquiv_apply`, `typeDIntEquiv_symm_apply`, `natLtEquivTypeD`, `natLtEquivTypeD_apply`,
  `natLtEquivTypeD_symm_apply`, `typeDIntEquivZero`, `typeDIntEquivZero_apply`,
  `typeDIntEquivZero_symm_apply`, `variableTypeDMap`, `variableTypeDMap_injective`: fixed-rank
  bijections with $D_n$ and injective variable-length map on positive integers.

## Source correspondence

Corresponds to Sections 1 and 3 of `main.tex` (`arXiv:2211.00427`):

- Section 1 ($B_n$ acting on $I_n$ and $D_n$ of size $2^{n-1}n!$): `SignedDomain`,
  `negSignedDomain`, `OddSignedBijection`, `signedPermEquivOddBijection`,
  `card_typeDSubgroup_eq`, `card_typeDSubgroup_zero`.
- Section 3 (`\label{subex}`, `\label{subexc}`): `Subexceedant`, `Subexceedant.toPerm`,
  `Subexceedant.ofPerm`, `Subexceedant.ofPerm_toPerm`, `Subexceedant.toPerm_ofPerm`,
  `Subexceedant.toPerm_eq_list_foldl`, `digitsToSubexceedant`, `digitsToSubexceedant_val1_zero`,
  `digitsToSubexceedant_val1_succ`, `digitsToSubexceedant_bounds`.
- Section 3 (forward map $\alpha_x \in D_n$): `oddDigitCount`, `digitsSign`, `digitsToSignedPerm`,
  `digitsToSignedPerm_mem_typeDSubgroup`, `digitsToTypeD`, `natToTypeD`.
- Section 3 (inverse algorithm and $s_1$ parity check): `typeDRemBit`, `typeDToDigits`,
  `typeDToDigits_oddDigitCount`, `sign_zero_eq_decide_odd_oddDigitCount`, `typeDToNat`.
- Section 3 (bijection theorem): `typeDToDigits_digitsToTypeD`, `digitsToTypeD_typeDToDigits`,
  `digitsEquivTypeD`, `typeDIntEquiv`, `natLtEquivTypeD`, `typeDIntEquivZero`,
  `variableTypeDMap`, `variableTypeDMap_injective`.
-/

@[expose] public section

namespace Papers.arxiv_2211_00427

/-! ### 1. Signed Permutations on $I_n$ and the Group $D_n$ -/

section SignedDomainAction

/-- The signed index domain `I_n = {-n, ..., -1, 1, ..., n}` of nonzero integers with absolute
value at most `n`. -/
abbrev SignedDomain (n : ℕ) :=
  {i : ℤ // i ≠ 0 ∧ i.natAbs ≤ n}

/-- Sign-negation involution `i ↦ -i` on `SignedDomain n`. -/
def negSignedDomain {n : ℕ} (i : SignedDomain n) : SignedDomain n :=
  ⟨-i.1, neg_ne_zero.mpr i.2.1, by simpa using i.2.2⟩

/-- Underlying integer value of `negSignedDomain i`. -/
@[simp]
theorem val_negSignedDomain {n : ℕ} (i : SignedDomain n) :
    (negSignedDomain i).1 = -i.1 := rfl

/-- `negSignedDomain` is an involution on `SignedDomain n`. -/
theorem negSignedDomain_involutive {n : ℕ} :
    Function.Involutive (negSignedDomain (n := n)) := by
  intro i
  ext
  simp

private lemma negSignedDomain_apply_apply {n : ℕ} (i : SignedDomain n) :
    negSignedDomain (negSignedDomain i) = i :=
  negSignedDomain_involutive i

/-- Sign-equivariant bijections of `SignedDomain n` (`α (-i) = -α i` for all `i ∈ I_n`). -/
abbrev OddSignedBijection (n : ℕ) :=
  {α : Equiv.Perm (SignedDomain n) //
    ∀ i : SignedDomain n, α (negSignedDomain i) = negSignedDomain (α i)}

/-- Group structure on `OddSignedBijection n` as the subgroup of sign-equivariant permutations
of `SignedDomain n`. -/
instance instGroupOddSignedBijection (n : ℕ) : Group (OddSignedBijection n) where
  one := ⟨1, fun _ ↦ rfl⟩
  mul α β := ⟨α.1 * β.1, fun i ↦ by simp only [Equiv.Perm.mul_apply, β.2 i, α.2 (β.1 i)]⟩
  inv α := ⟨α.1⁻¹, fun i ↦ by
    have h1 : α.1 (negSignedDomain (α.1⁻¹ i)) = negSignedDomain (α.1 (α.1.symm i)) :=
      α.2 (α.1⁻¹ i)
    rw [α.1.apply_symm_apply] at h1
    exact α.1.symm_apply_eq.mpr h1.symm⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel α := Subtype.ext (inv_mul_cancel α.1)

namespace OddSignedBijection

/-- Definitional characterization of the identity in `OddSignedBijection n`. -/
theorem one_def (n : ℕ) :
    (1 : OddSignedBijection n) = ⟨1, fun _ ↦ rfl⟩ := rfl

/-- Definitional characterization of multiplication in `OddSignedBijection n`. -/
theorem mul_def {n : ℕ} (α β : OddSignedBijection n) :
    α * β =
      ⟨α.1 * β.1, fun i ↦ by simp only [Equiv.Perm.mul_apply, β.2 i, α.2 (β.1 i)]⟩ := rfl

/-- Definitional characterization of inversion in `OddSignedBijection n`. -/
theorem inv_def {n : ℕ} (α : OddSignedBijection n) :
    α⁻¹ = ⟨α.1⁻¹, fun i ↦ by
      have h1 : α.1 (negSignedDomain (α.1⁻¹ i)) = negSignedDomain (α.1 (α.1.symm i)) :=
        α.2 (α.1⁻¹ i)
      rw [α.1.apply_symm_apply] at h1
      exact α.1.symm_apply_eq.mpr h1.symm⟩ := rfl

/-- Underlying permutation of `1` in `OddSignedBijection n`. -/
theorem val_one (n : ℕ) : (1 : OddSignedBijection n).1 = 1 := rfl

/-- Underlying permutation of `α * β` in `OddSignedBijection n`. -/
@[simp, grind =]
theorem val_mul {n : ℕ} (α β : OddSignedBijection n) : (α * β).1 = α.1 * β.1 := rfl

/-- Underlying permutation of `α⁻¹` in `OddSignedBijection n`. -/
@[simp, grind =]
theorem val_inv {n : ℕ} (α : OddSignedBijection n) : (α⁻¹).1 = α.1⁻¹ := rfl

end OddSignedBijection

/-- Zero-based coordinate index `|i| - 1 : Fin n` of an element `i : SignedDomain n`. -/
def signedDomainIdx {n : ℕ} (i : SignedDomain n) : Fin n :=
  ⟨i.1.natAbs - 1, by
    have h1 := i.2.1
    have h2 := i.2.2
    omega⟩

private lemma val_signedDomainIdx {n : ℕ} (i : SignedDomain n) :
    (signedDomainIdx i).val = i.1.natAbs - 1 := rfl

private lemma signedDomainIdx_neg {n : ℕ} (i : SignedDomain n) :
    signedDomainIdx (negSignedDomain i) = signedDomainIdx i := by
  ext
  simp [val_signedDomainIdx]

/-- Canonical positive element `k + 1` in `SignedDomain n` for `k : Fin n`. -/
def posSignedDomain {n : ℕ} (k : Fin n) : SignedDomain n :=
  ⟨(k.val : ℤ) + 1, by omega, by omega⟩

private lemma signedDomainIdx_posSignedDomain {n : ℕ} (k : Fin n) :
    signedDomainIdx (posSignedDomain k) = k := by
  ext
  rw [val_signedDomainIdx]
  change ((k.val : ℤ) + 1).natAbs - 1 = k.val
  omega

private lemma posSignedDomain_signedDomainIdx_of_pos {n : ℕ} (i : SignedDomain n) (hi : 0 < i.1) :
    posSignedDomain (signedDomainIdx i) = i := by
  ext
  simp only [posSignedDomain, val_signedDomainIdx]
  omega

private lemma posSignedDomain_signedDomainIdx_of_not_pos {n : ℕ} (i : SignedDomain n)
    (hi : ¬ 0 < i.1) :
    posSignedDomain (signedDomainIdx i) = negSignedDomain i := by
  have hne := i.2.1
  ext
  simp only [posSignedDomain, val_signedDomainIdx, val_negSignedDomain]
  omega

/-- Action of a signed permutation `a : SignedPerm n` on `SignedDomain n`. -/
def signedPermToOddFun {n : ℕ} (a : SignedPerm n) (i : SignedDomain n) :
    SignedDomain n :=
  let k := signedDomainIdx i
  ⟨if 0 < i.1 then a.signedVal k else -a.signedVal k, by
    have hne := a.signedVal_ne_zero k
    split_ifs <;> omega, by
    have habs := a.natAbs_signedVal k
    have hlt := (a.perm k).isLt
    split_ifs
    · omega
    · simp only [Int.natAbs_neg]
      omega⟩

private lemma val_signedPermToOddFun {n : ℕ} (a : SignedPerm n) (i : SignedDomain n) :
    (signedPermToOddFun a i).1 =
      if 0 < i.1 then a.signedVal (signedDomainIdx i)
      else -a.signedVal (signedDomainIdx i) := rfl

private lemma signedDomainIdx_signedPermToOddFun {n : ℕ} (a : SignedPerm n)
    (i : SignedDomain n) :
    signedDomainIdx (signedPermToOddFun a i) = a.perm (signedDomainIdx i) := by
  ext
  rw [val_signedDomainIdx, val_signedPermToOddFun]
  split_ifs
  · rw [SignedPerm.natAbs_signedVal, Nat.add_sub_cancel]
  · rw [Int.natAbs_neg, SignedPerm.natAbs_signedVal, Nat.add_sub_cancel]

private lemma signedPermToOddFun_neg {n : ℕ} (a : SignedPerm n) (i : SignedDomain n) :
    signedPermToOddFun a (negSignedDomain i) = negSignedDomain (signedPermToOddFun a i) := by
  have hne := i.2.1
  ext
  simp only [val_signedPermToOddFun, val_negSignedDomain, signedDomainIdx_neg]
  split_ifs <;> omega

private lemma signedPermToOddFun_one {n : ℕ} (i : SignedDomain n) :
    signedPermToOddFun (1 : SignedPerm n) i = i := by
  have hne := i.2.1
  ext
  rw [val_signedPermToOddFun, SignedPerm.signedVal_one, val_signedDomainIdx]
  split_ifs <;> omega

private lemma signedPermToOddFun_mul {n : ℕ} (a b : SignedPerm n) (i : SignedDomain n) :
    signedPermToOddFun (a * b) i = signedPermToOddFun a (signedPermToOddFun b i) := by
  ext
  rw [val_signedPermToOddFun, val_signedPermToOddFun, signedDomainIdx_signedPermToOddFun,
    val_signedPermToOddFun, SignedPerm.signedVal_mul]
  set k := signedDomainIdx i
  have hne := b.signedVal_ne_zero k
  by_cases hi : 0 < i.1 <;> by_cases hb : b.sign k = true
  · have hlt : b.signedVal k < 0 := (b.isNegative_iff_signedVal_lt_zero k).mp hb
    simp only [hi, ↓reduceIte, hb]
    split_ifs <;> [omega; ring]
  · have hnlt : ¬ b.signedVal k < 0 := by
      rw [← b.isNegative_iff_signedVal_lt_zero k]
      exact hb
    simp only [hi, ↓reduceIte, hb, Bool.false_eq_true]
    split_ifs <;> [ring; omega]
  · have hlt : b.signedVal k < 0 := (b.isNegative_iff_signedVal_lt_zero k).mp hb
    simp only [hi, ↓reduceIte, hb]
    split_ifs <;> [ring; omega]
  · have hnlt : ¬ b.signedVal k < 0 := by
      rw [← b.isNegative_iff_signedVal_lt_zero k]
      exact hb
    simp only [hi, ↓reduceIte, hb, Bool.false_eq_true]
    split_ifs <;> [omega; ring]

/-- Underlying permutation of `Fin n` extracted from a sign-equivariant bijection
`α : OddSignedBijection n`. -/
def oddBijectionToPerm {n : ℕ} (α : OddSignedBijection n) : Equiv.Perm (Fin n) where
  toFun k := signedDomainIdx (α.1 (posSignedDomain k))
  invFun m := signedDomainIdx (α.1.symm (posSignedDomain m))
  left_inv k := by
    dsimp only
    set z := α.1 (posSignedDomain k)
    by_cases hz : 0 < z.1
    · rw [posSignedDomain_signedDomainIdx_of_pos z hz, α.1.symm_apply_apply,
        signedDomainIdx_posSignedDomain]
    · rw [posSignedDomain_signedDomainIdx_of_not_pos z hz, ← α.2 (posSignedDomain k),
        α.1.symm_apply_apply, signedDomainIdx_neg, signedDomainIdx_posSignedDomain]
  right_inv m := by
    dsimp only
    set w := α.1.symm (posSignedDomain m)
    by_cases hw : 0 < w.1
    · rw [posSignedDomain_signedDomainIdx_of_pos w hw, α.1.apply_symm_apply,
        signedDomainIdx_posSignedDomain]
    · rw [posSignedDomain_signedDomainIdx_of_not_pos w hw, α.2 w, α.1.apply_symm_apply,
        signedDomainIdx_neg, signedDomainIdx_posSignedDomain]

/-- Signed permutation in `SignedPerm n` extracted from `α : OddSignedBijection n`. -/
def oddBijectionToSignedPerm {n : ℕ} (α : OddSignedBijection n) : SignedPerm n where
  perm := oddBijectionToPerm α
  sign k := decide ((α.1 (posSignedDomain k)).1 < 0)

private lemma signedVal_oddBijectionToSignedPerm {n : ℕ} (α : OddSignedBijection n)
    (k : Fin n) :
    (oddBijectionToSignedPerm α).signedVal k = (α.1 (posSignedDomain k)).1 := by
  rw [SignedPerm.signedVal_def]
  change (if decide ((α.1 (posSignedDomain k)).1 < 0) then (-1 : ℤ) else 1) *
    (((signedDomainIdx (α.1 (posSignedDomain k))).val : ℤ) + 1) = (α.1 (posSignedDomain k)).1
  rw [val_signedDomainIdx]
  have hne := (α.1 (posSignedDomain k)).2.1
  by_cases hlt : (α.1 (posSignedDomain k)).1 < 0
  · simp only [hlt, decide_true, ↓reduceIte]
    omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Explicit group isomorphism `SignedPerm n ≃* OddSignedBijection n` identifying `SignedPerm n`
with sign-equivariant permutations of `I_n = {-n, ..., -1, 1, ..., n}` (rightmost permutation
acting first). -/
def signedPermEquivOddBijection (n : ℕ) : SignedPerm n ≃* OddSignedBijection n where
  toFun a :=
    ⟨{ toFun := signedPermToOddFun a
       invFun := signedPermToOddFun a⁻¹
       left_inv := fun i ↦ by rw [← signedPermToOddFun_mul, inv_mul_cancel, signedPermToOddFun_one]
       right_inv := fun i ↦ by
         rw [← signedPermToOddFun_mul, mul_inv_cancel, signedPermToOddFun_one] },
     fun i ↦ by exact signedPermToOddFun_neg a i⟩
  invFun := oddBijectionToSignedPerm
  left_inv a := by
    refine SignedPerm.eq_of_forall_signedVal fun k ↦ ?_
    rw [signedVal_oddBijectionToSignedPerm]
    change (signedPermToOddFun a (posSignedDomain k)).1 = a.signedVal k
    rw [val_signedPermToOddFun, signedDomainIdx_posSignedDomain]
    have hpos : 0 < (posSignedDomain k).1 := by
      simp [posSignedDomain]
    simp [hpos]
  right_inv α := by
    refine Subtype.ext (Equiv.Perm.ext fun i ↦ ?_)
    change signedPermToOddFun (oddBijectionToSignedPerm α) i = α.1 i
    by_cases hi : 0 < i.1
    · rw [← posSignedDomain_signedDomainIdx_of_pos i hi]
      ext
      rw [val_signedPermToOddFun, signedDomainIdx_posSignedDomain,
        signedVal_oddBijectionToSignedPerm]
      have hpos : 0 < (posSignedDomain (signedDomainIdx i)).1 := by
        simp [posSignedDomain]
      simp [hpos]
    · have hi' : i = negSignedDomain (posSignedDomain (signedDomainIdx i)) := by
        rw [posSignedDomain_signedDomainIdx_of_not_pos i hi, negSignedDomain_apply_apply]
      rw [hi', signedPermToOddFun_neg, α.2]
      congr 1
      ext
      rw [val_signedPermToOddFun, signedDomainIdx_posSignedDomain,
        signedVal_oddBijectionToSignedPerm]
      have hpos : 0 < (posSignedDomain (signedDomainIdx i)).1 := by
        simp [posSignedDomain]
      simp [hpos]
  map_mul' a b := by
    refine Subtype.ext (Equiv.Perm.ext fun i ↦ ?_)
    exact signedPermToOddFun_mul a b i

/-- Evaluation of `signedPermEquivOddBijection n a` on a positive element `(k : ℤ) + 1` of
`SignedDomain n`. -/
@[simp]
theorem signedPermEquivOddBijection_apply_pos {n : ℕ} (a : SignedPerm n) (k : ℕ)
    (hk : (k : ℤ) + 1 ≠ 0 ∧ ((k : ℤ) + 1).natAbs ≤ n) :
    ((signedPermEquivOddBijection n a).1 ⟨(k : ℤ) + 1, hk⟩).1 =
      a.signedVal ⟨k, by omega⟩ := by
  change (signedPermToOddFun a ⟨(k : ℤ) + 1, hk⟩).1 = a.signedVal ⟨k, by omega⟩
  rw [val_signedPermToOddFun]
  have hpos : 0 < (⟨(k : ℤ) + 1, hk⟩ : SignedDomain n).1 := by simp
  simp only [hpos, ↓reduceIte]
  congr 2

/-- Evaluation of `signedPermEquivOddBijection n a` on a negative element `-((k : ℤ) + 1)` of
`SignedDomain n`. -/
theorem signedPermEquivOddBijection_apply_neg {n : ℕ} (a : SignedPerm n) (k : ℕ)
    (hk : -((k : ℤ) + 1) ≠ 0 ∧ (-((k : ℤ) + 1)).natAbs ≤ n) :
    ((signedPermEquivOddBijection n a).1 ⟨-((k : ℤ) + 1), hk⟩).1 =
      -a.signedVal ⟨k, by simp only [Int.natAbs_neg] at hk; omega⟩ := by
  change (signedPermToOddFun a ⟨-((k : ℤ) + 1), hk⟩).1 = _
  rw [val_signedPermToOddFun]
  have hnpos : ¬ 0 < (⟨-((k : ℤ) + 1), hk⟩ : SignedDomain n).1 := by simp
  simp only [hnpos, ↓reduceIte]
  congr 3

/-- For `1 ≤ n`, the cardinality of the even-signed permutation group `SignedPerm.typeDSubgroup n`
is `2 ^ (n - 1) * n!`. -/
theorem card_typeDSubgroup_eq (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (SignedPerm.typeDSubgroup n) = 2 ^ (n - 1) * n.factorial :=
  SignedPerm.card_typeDSubgroup hn

/-- At `n = 0`, the cardinality of `SignedPerm.typeDSubgroup 0` is `1`. -/
theorem card_typeDSubgroup_zero :
    Fintype.card (SignedPerm.typeDSubgroup 0) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨1, fun π ↦ ?_⟩
  exact Subtype.ext (SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.elim0 i)
    (funext fun i ↦ Fin.elim0 i))

end SignedDomainAction

/-! ### 2. Subexceedant Functions and the Bijection with $S_n$ -/

section SubexceedantMap

/-- A subexceedant function on `Fin n`: for each `k : Fin n`, `f k : Fin (k.val + 1)`
(corresponding in 1-based notation to `1 ≤ f(i) ≤ i` for `1 ≤ i ≤ n`). -/
abbrev Subexceedant (n : ℕ) :=
  (k : Fin n) → Fin (k.val + 1)

namespace Subexceedant

/-- One-based value `f(k + 1) ∈ {1, ..., k + 1}` of a subexceedant function. -/
def val1 {n : ℕ} (f : Subexceedant n) (k : Fin n) : ℕ :=
  (f k).val + 1

/-- Definitional unfolding of `Subexceedant.val1`. -/
theorem val1_def {n : ℕ} (f : Subexceedant n) (k : Fin n) :
    f.val1 k = (f k).val + 1 := rfl

/-- Lower bound `1 ≤ f.val1 k`. -/
theorem one_le_val1 {n : ℕ} (f : Subexceedant n) (k : Fin n) :
    1 ≤ f.val1 k :=
  Nat.succ_pos _

/-- Upper bound `f.val1 k ≤ k.val + 1`. -/
theorem val1_le {n : ℕ} (f : Subexceedant n) (k : Fin n) :
    f.val1 k ≤ k.val + 1 :=
  (f k).isLt

/-- Extensionality for `Subexceedant n` via 1-based values `val1`. -/
theorem ext_val1 {n : ℕ} {f g : Subexceedant n} (h : ∀ k : Fin n, f.val1 k = g.val1 k) :
    f = g := by
  funext k
  ext
  have hk := h k
  simp only [val1_def] at hk
  omega

/-- Embed a permutation of `Fin n` into `Fin (n + 1)` by fixing `Fin.last n`. -/
def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (σ.symm i).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp
  right_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp

private lemma liftPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPerm σ (Fin.last n) = Fin.last n := by
  simp [liftPerm]

private lemma liftPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPerm σ i.castSucc = (σ i).castSucc := by
  simp [liftPerm]

private lemma liftPerm_one {n : ℕ} :
    liftPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  refine Equiv.Perm.ext fun x ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp [liftPerm]

private lemma liftPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    liftPerm (σ * τ) = liftPerm σ * liftPerm τ := by
  refine Equiv.Perm.ext fun x ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp [liftPerm]

private lemma liftPerm_swap {n : ℕ} (a b : Fin n) :
    liftPerm (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  refine Equiv.Perm.ext fun x ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · rw [liftPerm_last, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
      (Fin.castSucc_ne_last b).symm]
  · rw [liftPerm_castSucc]
    by_cases hia : i = a
    · subst hia
      simp
    · by_cases hib : i = b
      · subst hib
        simp
      · have hia' : i.castSucc ≠ a.castSucc :=
          fun h ↦ hia (Fin.ext (congrArg (fun x : Fin (n + 1) ↦ x.val) h))
        have hib' : i.castSucc ≠ b.castSucc :=
          fun h ↦ hib (Fin.ext (congrArg (fun x : Fin (n + 1) ↦ x.val) h))
        rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hia' hib']

private lemma swap_mul_self_eq_one {α : Type*} [DecidableEq α] (a b : α) :
    Equiv.swap a b * Equiv.swap a b = 1 := by
  refine Equiv.Perm.ext fun x ↦ ?_
  change Equiv.swap a b (Equiv.swap a b x) = x
  by_cases ha : x = a
  · subst ha; simp
  · by_cases hb : x = b
    · subst hb; simp
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Restrict a permutation of `Fin (n + 1)` that fixes `Fin.last n` to a permutation of
`Fin n`. -/
def restrictPerm {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (hτ : τ (Fin.last n) = Fin.last n) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨(τ i.castSucc).val, by
    have hne : τ i.castSucc ≠ Fin.last n := by
      intro h
      exact Fin.castSucc_ne_last i (τ.injective (h.trans hτ.symm))
    have hlt := (τ i.castSucc).isLt
    have hval : (τ i.castSucc).val ≠ n := fun hv ↦ hne (Fin.ext hv)
    omega⟩
  invFun i := ⟨(τ.symm i.castSucc).val, by
    have hsymm : τ.symm (Fin.last n) = Fin.last n :=
      τ.symm_apply_eq.mpr hτ.symm
    have hne : τ.symm i.castSucc ≠ Fin.last n := by
      intro h
      exact Fin.castSucc_ne_last i (τ.symm.injective (h.trans hsymm.symm))
    have hlt := (τ.symm i.castSucc).isLt
    have hval : (τ.symm i.castSucc).val ≠ n := fun hv ↦ hne (Fin.ext hv)
    omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have h1 : ∀ h : (τ i.castSucc).val < n,
        (⟨(τ i.castSucc).val, h⟩ : Fin n).castSucc = τ i.castSucc := fun _ ↦ Fin.ext rfl
    rw [h1, τ.symm_apply_apply]
    rfl
  right_inv i := by
    apply Fin.ext
    dsimp only
    have h1 : ∀ h : (τ.symm i.castSucc).val < n,
        (⟨(τ.symm i.castSucc).val, h⟩ : Fin n).castSucc = τ.symm i.castSucc := fun _ ↦ Fin.ext rfl
    rw [h1, τ.apply_symm_apply]
    rfl

private lemma liftPerm_restrictPerm {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hτ : τ (Fin.last n) = Fin.last n) :
    liftPerm (restrictPerm τ hτ) = τ := by
  refine Equiv.Perm.ext fun x ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · rw [liftPerm_last, hτ]
  · rw [liftPerm_castSucc]
    exact Fin.ext rfl

/-- Mantaci–Rakotondrajao map `ϕ : Subexceedant n → Equiv.Perm (Fin n)`, defined recursively by
`ϕ(f) = (n f(n)) ⋯ (2 f(2)) (1 f(1))`. -/
def toPerm : {n : ℕ} → Subexceedant n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | n + 1, f =>
    Equiv.swap (Fin.last n) (f (Fin.last n)) * liftPerm (toPerm (fun k : Fin n ↦ f k.castSucc))

/-- Inverse Mantaci–Rakotondrajao algorithm recovering a subexceedant function from a permutation
`π : Equiv.Perm (Fin n)`. -/
def ofPerm : {n : ℕ} → Equiv.Perm (Fin n) → Subexceedant n
  | 0, _ => fun k ↦ Fin.elim0 k
  | n + 1, π =>
    let c := π (Fin.last n)
    let τ := Equiv.swap (Fin.last n) c * π
    have hτ : τ (Fin.last n) = Fin.last n := by
      change Equiv.swap (Fin.last n) c (π (Fin.last n)) = Fin.last n
      exact Equiv.swap_apply_right (Fin.last n) c
    let f' := ofPerm (restrictPerm τ hτ)
    Fin.lastCases (motive := fun k : Fin (n + 1) ↦ Fin (k.val + 1)) c (fun i ↦ f' i)

private lemma ofPerm_last {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    ofPerm π (Fin.last n) = π (Fin.last n) := by
  simp [ofPerm]

private lemma ofPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin n)
    (hτ : (Equiv.swap (Fin.last n) (π (Fin.last n)) * π) (Fin.last n) = Fin.last n) :
    ofPerm π i.castSucc =
      ofPerm (restrictPerm (Equiv.swap (Fin.last n) (π (Fin.last n)) * π) hτ) i := by
  simp [ofPerm]

/-- Left-inverse property: `ofPerm (f.toPerm) = f`. -/
theorem ofPerm_toPerm : ∀ {n : ℕ} (f : Subexceedant n), ofPerm f.toPerm = f
  | 0, _ => funext fun k ↦ Fin.elim0 k
  | n + 1, f => by
    let f' : Subexceedant n := fun k ↦ f k.castSucc
    have hπ : f.toPerm = Equiv.swap (Fin.last n) (f (Fin.last n)) * liftPerm f'.toPerm := rfl
    have hc : f.toPerm (Fin.last n) = f (Fin.last n) := by
      rw [hπ]
      change Equiv.swap (Fin.last n) (f (Fin.last n)) (liftPerm f'.toPerm (Fin.last n)) = _
      rw [liftPerm_last, Equiv.swap_apply_left]
    have hτ_eq :
        Equiv.swap (Fin.last n) (f.toPerm (Fin.last n)) * f.toPerm = liftPerm f'.toPerm := by
      rw [hc, hπ, ← mul_assoc, swap_mul_self_eq_one, one_mul]
    have hτ : (Equiv.swap (Fin.last n) (f.toPerm (Fin.last n)) * f.toPerm) (Fin.last n) =
        Fin.last n := by
      rw [hτ_eq, liftPerm_last]
    have hrest :
        restrictPerm (Equiv.swap (Fin.last n) (f.toPerm (Fin.last n)) * f.toPerm) hτ =
          f'.toPerm := by
      refine Equiv.Perm.ext fun i ↦ Fin.ext ?_
      change ((Equiv.swap (Fin.last n) (f.toPerm (Fin.last n)) * f.toPerm) i.castSucc).val =
        (f'.toPerm i).val
      rw [hτ_eq, liftPerm_castSucc]
      rfl
    funext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [ofPerm_last, hc]
    · rw [ofPerm_castSucc f.toPerm i hτ, hrest, ofPerm_toPerm f']

/-- Right-inverse property: `(ofPerm π).toPerm = π`. -/
theorem toPerm_ofPerm : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)), (ofPerm π).toPerm = π
  | 0, π => Equiv.Perm.ext fun k ↦ Fin.elim0 k
  | n + 1, π => by
    let c := π (Fin.last n)
    let τ := Equiv.swap (Fin.last n) c * π
    have hτ : τ (Fin.last n) = Fin.last n := by
      change Equiv.swap (Fin.last n) c (π (Fin.last n)) = Fin.last n
      exact Equiv.swap_apply_right (Fin.last n) c
    have hlast : ofPerm π (Fin.last n) = c := by
      simp [ofPerm, c]
    have hcast : (fun k : Fin n ↦ ofPerm π k.castSucc) = ofPerm (restrictPerm τ hτ) := by
      funext k
      simp [ofPerm, τ, c]
    change Equiv.swap (Fin.last n) (ofPerm π (Fin.last n)) *
      liftPerm (toPerm (fun k : Fin n ↦ ofPerm π k.castSucc)) = π
    rw [hlast, hcast, toPerm_ofPerm (restrictPerm τ hτ), liftPerm_restrictPerm τ hτ]
    dsimp only [τ]
    rw [← mul_assoc, swap_mul_self_eq_one, one_mul]

private lemma finRange_succ_last (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_finRange] at hi₁
  by_cases hi : i < n
  · have hlen : i < ((List.finRange n).map Fin.castSucc).length := by simp [hi]
    rw [List.getElem_append_left hlen]
    ext
    simp
  · have heq : i = n := by omega
    subst i
    have hlen : ((List.finRange n).map Fin.castSucc).length ≤ n := by simp
    rw [List.getElem_append_right hlen]
    ext
    simp

private lemma liftPerm_foldl_swap {n : ℕ} (g : Fin n → Fin n) (h : Fin (n + 1) → Fin (n + 1))
    (hgh : ∀ j : Fin n, h j.castSucc = (g j).castSucc) :
    ∀ (l : List (Fin n)) (init : Equiv.Perm (Fin n)),
      liftPerm (l.foldl (fun σ i ↦ Equiv.swap i (g i) * σ) init) =
        (l.map Fin.castSucc).foldl (fun σ i ↦ Equiv.swap i (h i) * σ) (liftPerm init)
  | [], _ => rfl
  | i :: l, init => by
    simp only [List.foldl_cons, List.map_cons]
    rw [liftPerm_foldl_swap g h hgh l (Equiv.swap i (g i) * init), liftPerm_mul, liftPerm_swap,
      hgh i]

/-- Explicit product-of-transpositions formula for `Subexceedant.toPerm`:
`ϕ(f) = (n f(n)) ⋯ (2 f(2)) (1 f(1))`. -/
theorem toPerm_eq_list_foldl :
    ∀ {n : ℕ} (f : Subexceedant n),
      f.toPerm =
        (List.finRange n).foldl
          (fun σ i ↦
            Equiv.swap i ⟨(f i).val, Nat.lt_of_lt_of_le (f i).isLt (Nat.succ_le_of_lt i.isLt)⟩ * σ)
          1
  | 0, _ => rfl
  | n + 1, f => by
    let f' : Subexceedant n := fun k ↦ f k.castSucc
    let g : Fin n → Fin n :=
      fun k ↦ ⟨(f' k).val, Nat.lt_of_lt_of_le (f' k).isLt (Nat.succ_le_of_lt k.isLt)⟩
    let h : Fin (n + 1) → Fin (n + 1) :=
      fun i ↦ ⟨(f i).val, Nat.lt_of_lt_of_le (f i).isLt (Nat.succ_le_of_lt i.isLt)⟩
    have hgh : ∀ j : Fin n, h j.castSucc = (g j).castSucc := fun _ ↦ Fin.ext rfl
    have hlast : f (Fin.last n) = h (Fin.last n) := Fin.ext rfl
    change Equiv.swap (Fin.last n) (f (Fin.last n)) * liftPerm f'.toPerm = _
    rw [finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [toPerm_eq_list_foldl f', liftPerm_foldl_swap g h hgh (List.finRange n) 1, liftPerm_one,
      hlast]

end Subexceedant

/-- Subexceedant function `f : Subexceedant n` associated to a `D_n`-type digit
tuple `d`, defined in 1-based indexing by `f(1) = 1` and `f(i) = 1 + ⌊d_{i - 1} / 2⌋` for
`2 ≤ i ≤ n`. -/
def digitsToSubexceedant {n : ℕ} (_hn : 1 ≤ n) (d : TypeDDigits n) :
    Subexceedant n :=
  fun k ↦
    if hk : k.val = 0 then ⟨0, Nat.succ_pos k.val⟩
    else
      let j : Fin (n - 1) := ⟨k.val - 1, by omega⟩
      ⟨(d j).val / 2, by
        have hj : j.val = k.val - 1 := rfl
        have hd := (d j).isLt
        omega⟩

/-- At coordinate `0`, the 1-based value `(digitsToSubexceedant hn d).val1 ⟨0, hn⟩` equals `1`. -/
@[simp]
theorem digitsToSubexceedant_val1_zero {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n) :
    (digitsToSubexceedant hn d).val1 ⟨0, hn⟩ = 1 := by
  simp [Subexceedant.val1_def, digitsToSubexceedant]

/-- At coordinate `j + 1`, the 1-based value `(digitsToSubexceedant hn d).val1 ⟨j + 1, _⟩` equals
`(d j).val / 2 + 1`. -/
@[simp]
theorem digitsToSubexceedant_val1_succ {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n)
    (j : Fin (n - 1)) :
    (digitsToSubexceedant hn d).val1 ⟨j.val + 1, by omega⟩ = (d j).val / 2 + 1 := by
  simp [Subexceedant.val1_def, digitsToSubexceedant]

/-- Subexceedant bounds `1 ≤ f.val1 k ∧ f.val1 k ≤ k.val + 1` for `digitsToSubexceedant hn d`. -/
theorem digitsToSubexceedant_bounds {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n) (k : Fin n) :
    1 ≤ (digitsToSubexceedant hn d).val1 k ∧ (digitsToSubexceedant hn d).val1 k ≤ k.val + 1 :=
  ⟨(digitsToSubexceedant hn d).one_le_val1 k, (digitsToSubexceedant hn d).val1_le k⟩

end SubexceedantMap

/-! ### 3. Odd-Digit Counter, Sign Assignment, and Forward Map into $D_n$ -/

section ForwardMap

/-- Number `τ(x)` of odd digits appearing in a `D_n`-type digit tuple `d`. -/
def oddDigitCount {n : ℕ} (d : TypeDDigits n) : ℕ :=
  (Finset.univ.filter fun j : Fin (n - 1) ↦ Odd (d j).val).card

/-- Definitional unfolding of `oddDigitCount`. -/
theorem oddDigitCount_def {n : ℕ} (d : TypeDDigits n) :
    oddDigitCount d = (Finset.univ.filter fun j : Fin (n - 1) ↦ Odd (d j).val).card := rfl

/-- Sign assignment `Fin n → Bool` (`true` for negative) associated to a `D_n`-type digit tuple
`d`: coordinate `0` is negative iff `oddDigitCount d` is odd, and coordinate `j + 1` is negative
iff `(d j).val` is odd. -/
def digitsSign {n : ℕ} (_hn : 1 ≤ n) (d : TypeDDigits n) (k : Fin n) : Bool :=
  if hk : k.val = 0 then decide (Odd (oddDigitCount d))
  else
    let j : Fin (n - 1) := ⟨k.val - 1, by omega⟩
    decide (Odd (d j).val)

/-- At coordinate `0`, `digitsSign hn d` is `true` iff `oddDigitCount d` is odd. -/
@[simp]
theorem digitsSign_zero {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n) :
    digitsSign hn d ⟨0, hn⟩ = decide (Odd (oddDigitCount d)) := by
  simp [digitsSign]

/-- At coordinate `j + 1`, `digitsSign hn d` is `true` iff `(d j).val` is odd. -/
@[simp]
theorem digitsSign_succ {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n) (j : Fin (n - 1)) :
    digitsSign hn d ⟨j.val + 1, by omega⟩ = decide (Odd (d j).val) := by
  simp [digitsSign]

/-- Signed permutation `α_x ∈ B_n` associated to a `D_n`-type digit tuple `d`. -/
def digitsToSignedPerm {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n) :
    SignedPerm n :=
  ⟨(digitsToSubexceedant hn d).toPerm, digitsSign hn d⟩

private lemma negCount_eq_sign_zero_add {n : ℕ} (hn : 1 ≤ n) (a : SignedPerm n) :
    a.negCount =
      (if a.sign ⟨0, hn⟩ then 1 else 0) +
        (Finset.univ.filter fun j : Fin (n - 1) ↦
          a.sign ⟨j.val + 1, by omega⟩ = true).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [SignedPerm.negCount_def]
  simp only [SignedPerm.isNegative_iff, Finset.card_filter, Fin.sum_univ_succ]
  congr 1

/-- Number of negative entries of `digitsToSignedPerm hn d`. -/
theorem digitsToSignedPerm_negCount {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n) :
    (digitsToSignedPerm hn d).negCount =
      (if Odd (oddDigitCount d) then 1 else 0) + oddDigitCount d := by
  rw [negCount_eq_sign_zero_add hn]
  change (if digitsSign hn d ⟨0, hn⟩ = true then 1 else 0) +
      (Finset.univ.filter fun j : Fin (n - 1) ↦
        digitsSign hn d ⟨j.val + 1, by omega⟩ = true).card =
    (if Odd (oddDigitCount d) then 1 else 0) + oddDigitCount d
  simp only [digitsSign_zero, digitsSign_succ, oddDigitCount_def]
  rcases Nat.even_or_odd (Finset.univ.filter fun j : Fin (n - 1) ↦ Odd (d j).val).card with
    he | ho
  · have hno := Nat.not_odd_iff_even.mpr he
    simp [hno]
  · simp [ho]

/-- The signed permutation `digitsToSignedPerm hn d` always has an even number of negative
entries and hence lies in `SignedPerm.typeDSubgroup n`. -/
theorem digitsToSignedPerm_mem_typeDSubgroup {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n) :
    digitsToSignedPerm hn d ∈ SignedPerm.typeDSubgroup n := by
  rw [SignedPerm.mem_typeDSubgroup_iff, digitsToSignedPerm_negCount]
  rcases Nat.even_or_odd (oddDigitCount d) with he | ho
  · have hno : ¬ Odd (oddDigitCount d) := Nat.not_odd_iff_even.mpr he
    simp [hno, he]
  · simp only [ho, ↓reduceIte]
    obtain ⟨k, hk⟩ := ho
    rw [hk]
    exact ⟨k + 1, by ring⟩

/-- Forward map sending a `D_n`-type digit tuple `d` to an element of
`SignedPerm.typeDSubgroup n`. -/
def digitsToTypeD {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n) :
    SignedPerm.typeDSubgroup n :=
  ⟨digitsToSignedPerm hn d, digitsToSignedPerm_mem_typeDSubgroup hn d⟩

/-- Forward map sending `x : Fin (2 ^ (n - 1) * n!)` to an element of
`SignedPerm.typeDSubgroup n`. -/
def natToTypeD {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 ^ (n - 1) * n.factorial)) :
    SignedPerm.typeDSubgroup n :=
  digitsToTypeD hn (finEquivTypeDDigits n hn x)

end ForwardMap

/-! ### 4. Inverse Algorithm and Parity Verification -/

section InverseMap

/-- Remainder bit `r_i ∈ {0, 1}` extracted from the sign of coordinate `j + 1` of `π : SignedPerm n`
(`0` when positive, `1` when negative). -/
def typeDRemBit {n : ℕ} (π : SignedPerm n) (j : Fin (n - 1)) : ℕ :=
  if π.sign ⟨j.val + 1, by omega⟩ then 1 else 0

private lemma typeDRemBit_lt_two {n : ℕ} (π : SignedPerm n) (j : Fin (n - 1)) :
    typeDRemBit π j < 2 := by
  rw [typeDRemBit]
  split_ifs <;> omega

private lemma odd_two_mul_add_typeDRemBit_iff {n : ℕ} (π : SignedPerm n) (m : ℕ)
    (j : Fin (n - 1)) :
    Odd (2 * m + typeDRemBit π j) ↔ π.sign ⟨j.val + 1, by omega⟩ = true := by
  rw [typeDRemBit]
  cases h : π.sign ⟨j.val + 1, by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, iff_false]
    exact Nat.not_odd_iff_even.mpr ⟨m, two_mul m⟩
  · simp only [↓reduceIte, iff_true]
    exact ⟨m, rfl⟩

/-- Inverse algorithm extracting the `D_n`-type digit tuple from an even-signed permutation
`π : SignedPerm.typeDSubgroup n`. -/
def typeDToDigits {n : ℕ} (_hn : 1 ≤ n) (π : SignedPerm.typeDSubgroup n) :
    TypeDDigits n :=
  let f := Subexceedant.ofPerm π.1.perm
  fun j ↦
    let k : Fin n := ⟨j.val + 1, by omega⟩
    ⟨2 * (f.val1 k - 1) + typeDRemBit π.1 j, by
      have hk : k.val = j.val + 1 := rfl
      have hle : f.val1 k ≤ k.val + 1 := f.val1_le k
      have hrem : typeDRemBit π.1 j < 2 := typeDRemBit_lt_two π.1 j
      omega⟩

/-- Parity relation between the first sign bit `π.1.sign ⟨0, hn⟩`, `oddDigitCount`, and
`π.1.negCount` for any `π : SignedPerm.typeDSubgroup n`. -/
theorem typeDToDigits_oddDigitCount {n : ℕ} (hn : 1 ≤ n)
    (π : SignedPerm.typeDSubgroup n) :
    (if π.1.sign ⟨0, hn⟩ then 1 else 0) + oddDigitCount (typeDToDigits hn π) =
      π.1.negCount := by
  rw [negCount_eq_sign_zero_add hn π.1, oddDigitCount_def]
  congr 1
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact odd_two_mul_add_typeDRemBit_iff π.1
    ((Subexceedant.ofPerm π.1.perm).val1 ⟨j.val + 1, by omega⟩ - 1) j

/-- Verification of the first sign bit `s_1` from the odd-digit count of `typeDToDigits hn π`. -/
theorem sign_zero_eq_decide_odd_oddDigitCount {n : ℕ} (hn : 1 ≤ n)
    (π : SignedPerm.typeDSubgroup n) :
    π.1.sign ⟨0, hn⟩ = decide (Odd (oddDigitCount (typeDToDigits hn π))) := by
  have heven : Even π.1.negCount := (SignedPerm.mem_typeDSubgroup_iff π.1).mp π.2
  rw [← typeDToDigits_oddDigitCount hn π] at heven
  cases hs : π.1.sign ⟨0, hn⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, zero_add] at heven
    have hno : ¬ Odd (oddDigitCount (typeDToDigits hn π)) := Nat.not_odd_iff_even.mpr heven
    simp [hno]
  · simp only [hs, ↓reduceIte] at heven
    have ho : Odd (oddDigitCount (typeDToDigits hn π)) := by
      by_contra hno
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hno
      rw [hk] at heven
      obtain ⟨m, hm⟩ := heven
      omega
    simp [ho]

/-- Inverse map sending `π : SignedPerm.typeDSubgroup n` to its integer index in
`Fin (2 ^ (n - 1) * n!)`. -/
def typeDToNat {n : ℕ} (hn : 1 ≤ n) (π : SignedPerm.typeDSubgroup n) :
    Fin (2 ^ (n - 1) * n.factorial) :=
  (finEquivTypeDDigits n hn).symm (typeDToDigits hn π)

end InverseMap

/-! ### 5. Bijection Theorems and Variable-Length Embedding -/

section BijectionTheorems

/-- Left-inverse identity: applying `typeDToDigits hn` after `digitsToTypeD hn` recovers `d`. -/
theorem typeDToDigits_digitsToTypeD {n : ℕ} (hn : 1 ≤ n) (d : TypeDDigits n) :
    typeDToDigits hn (digitsToTypeD hn d) = d := by
  funext j
  ext
  simp only [typeDToDigits, digitsToTypeD, digitsToSignedPerm,
    Subexceedant.ofPerm_toPerm, digitsToSubexceedant_val1_succ,
    Nat.add_sub_cancel, typeDRemBit, digitsSign_succ, decide_eq_true_eq, Nat.odd_iff]
  split_ifs <;> omega

private lemma digitsToSubexceedant_typeDToDigits {n : ℕ} (hn : 1 ≤ n)
    (π : SignedPerm.typeDSubgroup n) :
    digitsToSubexceedant hn (typeDToDigits hn π) = Subexceedant.ofPerm π.1.perm := by
  refine Subexceedant.ext_val1 fun k ↦ ?_
  by_cases hk : k.val = 0
  · obtain rfl : k = ⟨0, hn⟩ := Fin.ext hk
    rw [digitsToSubexceedant_val1_zero]
    have h1 : 1 ≤ (Subexceedant.ofPerm π.1.perm).val1 ⟨0, hn⟩ :=
      (Subexceedant.ofPerm π.1.perm).one_le_val1 ⟨0, hn⟩
    have h2 : (Subexceedant.ofPerm π.1.perm).val1 ⟨0, hn⟩ ≤
        (⟨0, hn⟩ : Fin n).val + 1 :=
      (Subexceedant.ofPerm π.1.perm).val1_le ⟨0, hn⟩
    omega
  · let j : Fin (n - 1) := ⟨k.val - 1, by omega⟩
    have hk_eq : k = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
    rw [hk_eq, digitsToSubexceedant_val1_succ]
    simp only [typeDToDigits]
    have h1 : 1 ≤ (Subexceedant.ofPerm π.1.perm).val1 ⟨j.val + 1, by omega⟩ :=
      (Subexceedant.ofPerm π.1.perm).one_le_val1 _
    have hrem : typeDRemBit π.1 j < 2 := typeDRemBit_lt_two π.1 j
    omega

/-- Right-inverse identity: applying `digitsToTypeD hn` after `typeDToDigits hn` recovers `π`. -/
theorem digitsToTypeD_typeDToDigits {n : ℕ} (hn : 1 ≤ n)
    (π : SignedPerm.typeDSubgroup n) :
    digitsToTypeD hn (typeDToDigits hn π) = π := by
  refine Subtype.ext (SignedPerm.ext ?_ ?_)
  · change (digitsToSubexceedant hn (typeDToDigits hn π)).toPerm = π.1.perm
    rw [digitsToSubexceedant_typeDToDigits hn π, Subexceedant.toPerm_ofPerm]
  · funext k
    change digitsSign hn (typeDToDigits hn π) k = π.1.sign k
    by_cases hk : k.val = 0
    · obtain rfl : k = ⟨0, hn⟩ := Fin.ext hk
      rw [digitsSign_zero, sign_zero_eq_decide_odd_oddDigitCount hn π]
    · let j : Fin (n - 1) := ⟨k.val - 1, by omega⟩
      have hk_eq : k = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
      rw [hk_eq, digitsSign_succ]
      simp only [typeDToDigits]
      cases hs : π.1.sign ⟨j.val + 1, by omega⟩
      · have hno : ¬ Odd (2 * ((Subexceedant.ofPerm π.1.perm).val1
            ⟨j.val + 1, by omega⟩ - 1) + typeDRemBit π.1 j) := by
          rw [odd_two_mul_add_typeDRemBit_iff, hs]
          decide
        simp [hno]
      · have ho : Odd (2 * ((Subexceedant.ofPerm π.1.perm).val1
            ⟨j.val + 1, by omega⟩ - 1) + typeDRemBit π.1 j) :=
          (odd_two_mul_add_typeDRemBit_iff π.1 _ j).mpr hs
        simp [ho]

/-- Equivalence between `TypeDDigits n` and `SignedPerm.typeDSubgroup n` for `1 ≤ n`. -/
def digitsEquivTypeD (n : ℕ) (hn : 1 ≤ n) :
    TypeDDigits n ≃ SignedPerm.typeDSubgroup n where
  toFun := digitsToTypeD hn
  invFun := typeDToDigits hn
  left_inv := typeDToDigits_digitsToTypeD hn
  right_inv := digitsToTypeD_typeDToDigits hn

/-- Forward evaluation of `digitsEquivTypeD`. -/
@[simp, grind =]
theorem digitsEquivTypeD_apply (n : ℕ) (hn : 1 ≤ n) (d : TypeDDigits n) :
    digitsEquivTypeD n hn d = digitsToTypeD hn d := rfl

/-- Inverse evaluation of `digitsEquivTypeD`. -/
@[simp, grind =]
theorem digitsEquivTypeD_symm_apply (n : ℕ) (hn : 1 ≤ n) (π : SignedPerm.typeDSubgroup n) :
    (digitsEquivTypeD n hn).symm π = typeDToDigits hn π := rfl

/-- Sharp bijection between `Fin (2 ^ (n - 1) * n!)` and `SignedPerm.typeDSubgroup n` for
`1 ≤ n`. -/
def typeDIntEquiv (n : ℕ) (hn : 1 ≤ n) :
    Fin (2 ^ (n - 1) * n.factorial) ≃ SignedPerm.typeDSubgroup n :=
  (finEquivTypeDDigits n hn).trans (digitsEquivTypeD n hn)

/-- Forward evaluation of `typeDIntEquiv`. -/
@[simp, grind =]
theorem typeDIntEquiv_apply (n : ℕ) (hn : 1 ≤ n)
    (x : Fin (2 ^ (n - 1) * n.factorial)) :
    typeDIntEquiv n hn x = natToTypeD hn x := rfl

/-- Inverse evaluation of `typeDIntEquiv`. -/
@[simp, grind =]
theorem typeDIntEquiv_symm_apply (n : ℕ) (hn : 1 ≤ n) (π : SignedPerm.typeDSubgroup n) :
    (typeDIntEquiv n hn).symm π = typeDToNat hn π := rfl

/-- Sharp bijection between `{x : ℕ // x < 2 ^ (n - 1) * n!}` and `SignedPerm.typeDSubgroup n`
for `1 ≤ n`. -/
def natLtEquivTypeD (n : ℕ) (hn : 1 ≤ n) :
    {x : ℕ // x < 2 ^ (n - 1) * n.factorial} ≃ SignedPerm.typeDSubgroup n where
  toFun x := natToTypeD hn ⟨x.1, x.2⟩
  invFun π := ⟨(typeDToNat hn π).1, (typeDToNat hn π).2⟩
  left_inv x := Subtype.ext (congrArg Fin.val ((typeDIntEquiv n hn).left_inv ⟨x.1, x.2⟩))
  right_inv π := (typeDIntEquiv n hn).right_inv π

/-- Forward evaluation of `natLtEquivTypeD`. -/
@[simp, grind =]
theorem natLtEquivTypeD_apply (n : ℕ) (hn : 1 ≤ n)
    (x : {x : ℕ // x < 2 ^ (n - 1) * n.factorial}) :
    natLtEquivTypeD n hn x = natToTypeD hn ⟨x.1, x.2⟩ := rfl

/-- Inverse evaluation of `natLtEquivTypeD`. -/
@[simp, grind =]
theorem natLtEquivTypeD_symm_apply (n : ℕ) (hn : 1 ≤ n) (π : SignedPerm.typeDSubgroup n) :
    (natLtEquivTypeD n hn).symm π = ⟨(typeDToNat hn π).1, (typeDToNat hn π).2⟩ := rfl

/-- Trivial rank-0 bijection between `Fin 1` and `SignedPerm.typeDSubgroup 0`. -/
def typeDIntEquivZero : Fin 1 ≃ SignedPerm.typeDSubgroup 0 where
  toFun _ := 1
  invFun _ := 0
  left_inv x := (Fin.eq_zero x).symm
  right_inv π := by
    refine Subtype.ext (SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.elim0 i)
      (funext fun i ↦ Fin.elim0 i))

/-- Forward evaluation of `typeDIntEquivZero`. -/
@[simp, grind =]
theorem typeDIntEquivZero_apply (x : Fin 1) :
    typeDIntEquivZero x = 1 := rfl

/-- Inverse evaluation of `typeDIntEquivZero`. -/
@[simp, grind =]
theorem typeDIntEquivZero_symm_apply (π : SignedPerm.typeDSubgroup 0) :
    typeDIntEquivZero.symm π = 0 := rfl

/-- Variable-length map sending each positive integer `x` to `(k, α_x)` in
`Σ k : ℕ, SignedPerm.typeDSubgroup (k + 2)`, where `k + 2` is the `D_n`-type rank of `x`. -/
def variableTypeDMap (x : {x : ℕ // 0 < x}) :
    Σ k : ℕ, SignedPerm.typeDSubgroup (k + 2) :=
  let p := posNatEquivLeadingNonzeroTypeDDigits x
  ⟨p.1, digitsToTypeD (by omega) p.2.1⟩

private lemma leadingNonzero_eq_of_digitsToTypeD_eq :
    ∀ {k₁ k₂ : ℕ} {d₁ : LeadingNonzeroTypeDDigits k₁} {d₂ : LeadingNonzeroTypeDDigits k₂},
      (⟨k₁, digitsToTypeD (by omega) d₁.1⟩ :
        Σ k : ℕ, SignedPerm.typeDSubgroup (k + 2)) =
      ⟨k₂, digitsToTypeD (by omega) d₂.1⟩ →
      (⟨k₁, d₁⟩ : Σ k : ℕ, LeadingNonzeroTypeDDigits k) = ⟨k₂, d₂⟩
  | k₁, _, d₁, d₂, h => by
    obtain ⟨rfl, hπ⟩ := Sigma.mk.inj_iff.mp h
    have hπ' : digitsToTypeD (by omega) d₁.1 = digitsToTypeD (by omega) d₂.1 :=
      eq_of_heq hπ
    have hd : d₁.1 = d₂.1 := (digitsEquivTypeD (k₁ + 2) (by omega)).injective hπ'
    congr 1
    exact Subtype.ext hd

/-- Injectivity of the variable-length integer-to-even-signed-permutation map
`variableTypeDMap`. -/
theorem variableTypeDMap_injective : Function.Injective variableTypeDMap := by
  intro x₁ x₂ h
  exact posNatEquivLeadingNonzeroTypeDDigits.injective
    (leadingNonzero_eq_of_digitsToTypeD_eq h)

end BijectionTheorems

end Papers.arxiv_2211_00427
