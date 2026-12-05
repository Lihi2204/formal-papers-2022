module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawsan Khaskeia, Robert Shwartz,
   "Generalization of the basis theorem for the B-type Coxeter groups", arXiv:2205.00596,
   https://arxiv.org/abs/2205.00596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.NormalForm
public import Papers.arxiv_2205_00596.SymmetricOGS
import Mathlib.Tactic.FinCases

/-!
# Generalized Standard OGS and Exchange Laws for the Hyperoctahedral Group

This module formalizes the Coxeter conventions, signed one-line notation, left descent set,
Björner–Brenti normal reduced words, generalized standard ordered generating system (OGS)
`⟨τ_1, ..., τ_n⟩`, power formulas, coset uniqueness theorem, and eight-subcase exchange laws for
the hyperoctahedral group `SignedPerm n` ($B_n$) from Section 2 of Sawsan Khaskeia and Robert
Shwartz, *"Generalization of the basis theorem for the B-type Coxeter groups"*,
`arXiv:2205.00596v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_00596.bnOneLine`, `Papers.arxiv_2205_00596.bnEval`,
  `Papers.arxiv_2205_00596.bnOneLineExt`, `Papers.arxiv_2205_00596.bnDes`: signed one-line
  evaluation `π(j) = π⁻¹.signedVal j`, odd extension `π(-i) = -π(i)` on `[±n]`, and `des(π)`.
* `Papers.arxiv_2205_00596.bnNormTuple`, `Papers.arxiv_2205_00596.bnNormWord`,
  `Papers.arxiv_2205_00596.existsUnique_bnNormalForm`: normal reduced form of `SignedPerm n`.
* `Papers.arxiv_2205_00596.bnGenTau`, `Papers.arxiv_2205_00596.bnOneLine_bnGenTau`,
  `Papers.arxiv_2205_00596.bnGenTau_eq_simpleReflection_zero_mul_symGenT`,
  `Papers.arxiv_2205_00596.bnOneLine_bnGenTau_zpow`: generators `τ_k`, `τ_k = s_0 · t_k`,
  order `2 * k`, and explicit power formulas.
* `Papers.arxiv_2205_00596.IsBnOGSExp`, `Papers.arxiv_2205_00596.bnOGSEval`,
  `Papers.arxiv_2205_00596.existsUnique_bnOGS`, `Papers.arxiv_2205_00596.bnOGSEquiv`,
  `Papers.arxiv_2205_00596.bnCanonicalWord`, `Papers.arxiv_2205_00596.bnStandardOGS`:
  generalized standard OGS on `[-k, k)`, sparse canonical words, and `[0, 2k)` OGS.
* `Papers.arxiv_2205_00596.bnGenTau_exchange`: eight-subcase exchange laws for `τ_q^{r_q} ·
  τ_p^{r_p}`.

## Source correspondence

*  (`main.tex:228-283`): `bnSignedSet`, `bnOneLine`, `bnEval`, `bnOneLineExt`,
  `bnDes`, `mem_bnDes_iff_isLeftDescent`, `mem_bnDes_iff_length_lt`.
*  (`main.tex:291-307`): `bnNormTuple`, `bnNormWord`,
  `coxeterLength_eq_sum_bnNormTuple`, `existsUnique_bnNormalForm`, `bnNormalForm_example_six`.
*  (`main.tex:315-331`): `bnGenTau`, `bnOneLine_bnGenTau`,
  `bnGenTau_eq_simpleReflection_zero_mul_symGenT`.
*  (`main.tex:334-366`): `bnGenTau_pow_self`, `bnGenTau_zpow_neg_self`,
  `orderOf_bnGenTau`, `bnOneLine_bnGenTau_zpow_neg_self`, `bnOneLine_bnGenTau_zpow_pos`,
  `bnOneLine_bnGenTau_zpow_neg`, `bnOneLine_bnGenTau_zpow`.
*  (`main.tex:371-417`): `IsBnOGSExp`, `bnOGSEval`, `existsUnique_bnOGS`,
  `bnOGSEquiv`, `bnCanonicalWord`, `eq_bnCanonicalWord_iff`, `bnStandardOGS`, `bnOGS_example_four`.
* Exchange laws (`main.tex:422-728`): `bnGenTau_exchange_pos_of_le_sub`,
  `bnGenTau_exchange_pos_of_between`, `bnGenTau_exchange_pos_of_sub_le`,
  `bnGenTau_exchange_neg_self_of_le_sub`, `bnGenTau_exchange_neg_self_of_sub_lt`,
  `bnGenTau_exchange_neg_of_le_sub`, `bnGenTau_exchange_neg_of_between`,
  `bnGenTau_exchange_neg_of_sub_le`, `bnGenTau_exchange`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2205_00596

/-! ### Signed one-line evaluation, descents, and normal reduced words in $B_n$ -/

/-- The signed domain `[±n] = {i ∈ ℤ | 1 ≤ i ≤ n ∨ -n ≤ i ≤ -1}` of `SignedPerm n`. -/
def bnSignedSet (n : ℕ) : Set ℤ := {i : ℤ | (1 ≤ i ∧ i ≤ n) ∨ (-(n : ℤ) ≤ i ∧ i ≤ -1)}

/-- Membership in `bnSignedSet n` is equivalent to `1 ≤ |i| ≤ n`. -/
theorem mem_bnSignedSet_iff {n : ℕ} {i : ℤ} :
    i ∈ bnSignedSet n ↔ 1 ≤ i.natAbs ∧ i.natAbs ≤ n := by
  change ((1 ≤ i ∧ i ≤ n) ∨ (-(n : ℤ) ≤ i ∧ i ≤ -1)) ↔ _; omega

/-- Left-to-right signed one-line evaluation `π(j + 1) = π⁻¹.signedVal j` on `SignedPerm n`. -/
def bnOneLine {n : ℕ} (π : SignedPerm n) (j : Fin n) : ℤ := π⁻¹.signedVal j
theorem bnOneLine_def {n : ℕ} (π : SignedPerm n) (j : Fin n) :
    bnOneLine π j = π⁻¹.signedVal j := (rfl)
@[simp] theorem bnOneLine_one {n : ℕ} (j : Fin n) :
    bnOneLine (1 : SignedPerm n) j = ((j : ℕ) : ℤ) + 1 := by simp [bnOneLine_def]
/-- Every signed one-line entry `bnOneLine π j` is nonzero. -/
theorem bnOneLine_ne_zero {n : ℕ} (π : SignedPerm n) (j : Fin n) : bnOneLine π j ≠ 0 :=
  π⁻¹.signedVal_ne_zero j

/-- Taking absolute values `[|π(1)|; ...; |π(n)|]` recovers `symOneLine π.perm` (+ 1). -/
@[simp] theorem natAbs_bnOneLine {n : ℕ} (π : SignedPerm n) (j : Fin n) :
    (bnOneLine π j).natAbs = (symOneLine π.perm j : ℕ) + 1 := by
  rw [bnOneLine_def, SignedPerm.natAbs_signedVal, SignedPerm.inv_perm, symOneLine_def]

/-- Every entry `bnOneLine π j` has absolute value in `{1, ..., n}`. -/
theorem natAbs_bnOneLine_bounds {n : ℕ} (π : SignedPerm n) (j : Fin n) :
    1 ≤ (bnOneLine π j).natAbs ∧ (bnOneLine π j).natAbs ≤ n := by
  rw [natAbs_bnOneLine]; have := (symOneLine π.perm j).isLt; omega

/-- Left-to-right multiplication law `(π₁ · π₂)(j) = π₂(π₁(j))` with `π₂(-i) = -π₂(i)`. -/
theorem bnOneLine_mul {n : ℕ} (π₁ π₂ : SignedPerm n) (j : Fin n) :
    bnOneLine (π₁ * π₂) j = (if bnOneLine π₁ j < 0 then -1 else 1) *
      bnOneLine π₂ ⟨(bnOneLine π₁ j).natAbs - 1,
        by have := natAbs_bnOneLine_bounds π₁ j; omega⟩ := by
  rw [bnOneLine_def, mul_inv_rev, SignedPerm.signedVal_mul]
  simp only [← SignedPerm.isNegative_iff, SignedPerm.isNegative_iff_signedVal_lt_zero,
    ← bnOneLine_def]
  congr 2; ext; dsimp only; have := π₁⁻¹.natAbs_signedVal j; rw [← bnOneLine_def] at this; omega

/-- Two signed permutations are equal iff their left-to-right one-line evaluations agree. -/
theorem eq_iff_forall_bnOneLine {n : ℕ} {π₁ π₂ : SignedPerm n} :
    π₁ = π₂ ↔ ∀ j : Fin n, bnOneLine π₁ j = bnOneLine π₂ j :=
  ⟨fun h j ↦ congrArg (bnOneLine · j) h,
    fun h ↦ inv_injective (SignedPerm.eq_of_forall_signedVal h)⟩

/-- Odd integer extension `π : ℤ → ℤ` acting on `[±n]` by `π(-i) = -π(i)` and fixing `ℤ \ [±n]`. -/
def bnEval {n : ℕ} (π : SignedPerm n) (x : ℤ) : ℤ :=
  if h : 1 ≤ x.natAbs ∧ x.natAbs ≤ n then
    (if x < 0 then -1 else 1) * bnOneLine π ⟨x.natAbs - 1, by omega⟩
  else x
theorem bnEval_def {n : ℕ} (π : SignedPerm n) (x : ℤ) : bnEval π x =
    if h : 1 ≤ x.natAbs ∧ x.natAbs ≤ n then
      (if x < 0 then -1 else 1) * bnOneLine π ⟨x.natAbs - 1, by omega⟩
    else x := (rfl)
private lemma bnEval_of_mem {n : ℕ} (π : SignedPerm n) {x : ℤ}
    (hx : 1 ≤ x.natAbs ∧ x.natAbs ≤ n) :
    bnEval π x = (if x < 0 then -1 else 1) * bnOneLine π ⟨x.natAbs - 1, by omega⟩ :=
  dite_eq_left_of_eq_true (eq_true hx)
private lemma bnEval_of_not_mem {n : ℕ} (π : SignedPerm n) {x : ℤ}
    (hx : ¬ (1 ≤ x.natAbs ∧ x.natAbs ≤ n)) : bnEval π x = x :=
  dite_eq_right_of_eq_false (eq_false hx)

@[simp] theorem bnEval_zero {n : ℕ} (π : SignedPerm n) : bnEval π 0 = 0 := by simp [bnEval_def]

/-- On `1 ≤ j + 1 ≤ n`, `bnEval π (j + 1)` coincides with `bnOneLine π j`. -/
@[simp] theorem bnEval_natCast_succ {n : ℕ} (π : SignedPerm n) (j : Fin n) :
    bnEval π (((j : ℕ) : ℤ) + 1) = bnOneLine π j := by
  have hj := j.isLt; rw [bnEval_of_mem π (by omega)]
  simp only [show ¬ (((j : ℕ) : ℤ) + 1 < 0) by omega, ↓reduceIte, one_mul]
  exact congrArg (bnOneLine π) (Fin.ext (by dsimp; omega))

/-- Oddness `π(-x) = -π(x)` of `bnEval` for every integer `x`. -/
@[simp] theorem bnEval_neg {n : ℕ} (π : SignedPerm n) (x : ℤ) :
    bnEval π (-x) = -bnEval π x := by simp only [bnEval_def, Int.natAbs_neg]; split_ifs <;> omega

@[simp] theorem bnEval_one {n : ℕ} (x : ℤ) : bnEval (1 : SignedPerm n) x = x := by
  rw [bnEval_def]; split_ifs <;> [simp [bnOneLine_one]; simp [bnOneLine_one]; rfl] <;> omega

/-- Left-to-right composition `(π₁ · π₂)(x) = π₂(π₁(x))` on all integers `x : ℤ`. -/
@[simp] theorem bnEval_mul {n : ℕ} (π₁ π₂ : SignedPerm n) (x : ℤ) :
    bnEval (π₁ * π₂) x = bnEval π₂ (bnEval π₁ x) := by
  by_cases hx : 1 ≤ x.natAbs ∧ x.natAbs ≤ n
  · rw [bnEval_of_mem (π₁ * π₂) hx, bnEval_of_mem π₁ hx, bnOneLine_mul]
    set j : Fin n := ⟨x.natAbs - 1, by omega⟩
    set v := bnOneLine π₁ j
    have hb : 1 ≤ v.natAbs ∧ v.natAbs ≤ n := natAbs_bnOneLine_bounds π₁ j
    have hne : v ≠ 0 := bnOneLine_ne_zero π₁ j
    have hy : 1 ≤ ((if x < 0 then -1 else 1) * v).natAbs ∧
        ((if x < 0 then -1 else 1) * v).natAbs ≤ n := by
      split_ifs <;> simp only [neg_one_mul, one_mul, Int.natAbs_neg] <;> exact hb
    have hidx : (⟨((if x < 0 then -1 else 1) * v).natAbs - 1, by omega⟩ : Fin n) =
        ⟨v.natAbs - 1, by omega⟩ := by ext; split_ifs <;> simp
    rw [bnEval_of_mem π₂ hy, hidx]
    set w := bnOneLine π₂ ⟨v.natAbs - 1, by omega⟩
    split_ifs <;> omega
  · rw [bnEval_of_not_mem (π₁ * π₂) hx, bnEval_of_not_mem π₁ hx, bnEval_of_not_mem π₂ hx]

/-- `bnEval π` preserves the signed domain `bnSignedSet n = [±n]`. -/
theorem bnEval_mem_bnSignedSet_iff {n : ℕ} (π : SignedPerm n) (x : ℤ) :
    bnEval π x ∈ bnSignedSet n ↔ x ∈ bnSignedSet n := by
  rw [mem_bnSignedSet_iff, mem_bnSignedSet_iff]
  by_cases hx : 1 ≤ x.natAbs ∧ x.natAbs ≤ n
  · rw [bnEval_of_mem π hx]
    have hb := natAbs_bnOneLine_bounds π ⟨x.natAbs - 1, by omega⟩
    split_ifs <;> simp only [neg_one_mul, one_mul, Int.natAbs_neg] <;>
      exact ⟨fun _ ↦ hx, fun _ ↦ hb⟩
  · rw [bnEval_of_not_mem π hx]

/-- Two signed permutations are equal iff their `bnEval` values agree on `{1, ..., n}`. -/
theorem eq_iff_forall_bnEval {n : ℕ} {π₁ π₂ : SignedPerm n} :
    π₁ = π₂ ↔ ∀ x : ℤ, 1 ≤ x → x ≤ n → bnEval π₁ x = bnEval π₂ x := by
  rw [eq_iff_forall_bnOneLine]; refine ⟨fun h x hx1 hxn ↦ ?_, fun h j ↦ ?_⟩
  · have heq := h ⟨x.toNat - 1, by omega⟩
    have hx_eq : x = (((⟨x.toNat - 1, by omega⟩ : Fin n) : ℕ) : ℤ) + 1 := by dsimp; omega
    rw [hx_eq, bnEval_natCast_succ, bnEval_natCast_succ, heq]
  · exact (bnEval_natCast_succ π₁ j).symm.trans
      ((h (((j : ℕ) : ℤ) + 1) (by omega) (by have := j.isLt; omega)).trans
        (bnEval_natCast_succ π₂ j))

/-- The Coxeter generator `s_0` exchanges `1` and `-1` and fixes all other integers. -/
theorem bnEval_simpleReflection_zero {n : ℕ} (h0 : 0 < n) (x : ℤ) :
    bnEval (SignedPerm.coxeterSimpleRev ⟨0, h0⟩) x =
      if x = 1 then -1 else if x = -1 then 1 else x := by
  by_cases hx : 1 ≤ x.natAbs ∧ x.natAbs ≤ n
  · rw [bnEval_of_mem _ hx, bnOneLine_def, SignedPerm.coxeterSimpleRev_inv,
      SignedPerm.signedVal_coxeterSimpleRev_zero h0]; dsimp only; split_ifs <;> omega
  · rw [bnEval_of_not_mem _ hx]; split_ifs <;> omega

/-- For `1 ≤ i + 1 < n`, `s_{i+1}` exchanges `i + 1 ↔ i + 2` and `-(i + 1) ↔ -(i + 2)`. -/
theorem bnEval_simpleReflection_succ {n i : ℕ} (hi : i + 1 < n) (x : ℤ) :
    bnEval (SignedPerm.coxeterSimpleRev ⟨i + 1, hi⟩) x =
      let c : ℤ := (i : ℕ) + 1
      if x = c then c + 1 else if x = c + 1 then c
      else if x = -c then -(c + 1) else if x = -(c + 1) then -c else x := by
  by_cases hx : 1 ≤ x.natAbs ∧ x.natAbs ≤ n
  · rw [bnEval_of_mem _ hx, bnOneLine_def, SignedPerm.coxeterSimpleRev_inv,
      SignedPerm.signedVal_coxeterSimpleRev_succ hi]; dsimp only; split_ifs <;> omega
  · rw [bnEval_of_not_mem _ hx]; dsimp only; split_ifs <;> omega

/-- Extended signed one-line evaluation on `Fin (n + 1)` setting `π(0) := 0`. -/
def bnOneLineExt {n : ℕ} (π : SignedPerm n) (i : Fin (n + 1)) : ℤ :=
  if h : (i : ℕ) = 0 then 0 else bnOneLine π ⟨(i : ℕ) - 1, by omega⟩
theorem bnOneLineExt_def {n : ℕ} (π : SignedPerm n) (i : Fin (n + 1)) :
    bnOneLineExt π i = if h : (i : ℕ) = 0 then 0 else bnOneLine π ⟨(i : ℕ) - 1, by omega⟩ := (rfl)
@[simp] theorem bnOneLineExt_zero {n : ℕ} (π : SignedPerm n) : bnOneLineExt π 0 = 0 := by
  simp [bnOneLineExt_def]
@[simp] theorem bnOneLineExt_succ {n : ℕ} (π : SignedPerm n) (j : Fin n) :
    bnOneLineExt π j.succ = bnOneLine π j := by simp [bnOneLineExt_def]

/-- `bnOneLineExt π i` agrees with `bnEval π (i : ℕ)` for all `i : Fin (n + 1)`. -/
theorem bnOneLineExt_eq_bnEval {n : ℕ} (π : SignedPerm n) (i : Fin (n + 1)) :
    bnOneLineExt π i = bnEval π (i : ℕ) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [Nat.cast_add, Nat.cast_one]

/-- Left descent finset `des(π) = {0 ≤ i ≤ n - 1 | π(i) > π(i + 1)}` with `π(0) = 0`. -/
def bnDes {n : ℕ} (π : SignedPerm n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ bnOneLineExt π i.succ < bnOneLineExt π i.castSucc
theorem bnDes_def {n : ℕ} (π : SignedPerm n) : bnDes π =
    Finset.univ.filter fun i : Fin n ↦ bnOneLineExt π i.succ < bnOneLineExt π i.castSucc := (rfl)
@[simp] theorem mem_bnDes_iff {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    i ∈ bnDes π ↔ bnOneLineExt π i.succ < bnOneLineExt π i.castSucc := by simp [bnDes_def]

/-- `i ∈ bnDes π` iff `i` is a left descent of `π` in `SignedPerm.coxeterSystemRev n`. -/
theorem mem_bnDes_iff_isLeftDescent {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    i ∈ bnDes π ↔ (SignedPerm.coxeterSystemRev n).IsLeftDescent π i := by
  rw [mem_bnDes_iff, bnOneLineExt_succ]; rcases i with ⟨_ | j, hi⟩
  · rw [SignedPerm.isLeftDescent_coxeterSystemRev_zero_iff hi, ← bnOneLine_def,
      show (⟨0, hi⟩ : Fin n).castSucc = 0 from rfl, bnOneLineExt_zero]
  · rw [SignedPerm.isLeftDescent_coxeterSystemRev_succ_iff hi, ← bnOneLine_def, ← bnOneLine_def,
      show (⟨j + 1, hi⟩ : Fin n).castSucc = (⟨j, Nat.lt_of_succ_lt hi⟩ : Fin n).succ from rfl,
      bnOneLineExt_succ]

/-- `i ∈ bnDes π` iff left multiplication by `s_i` strictly decreases Coxeter length. -/
theorem mem_bnDes_iff_length_lt {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    i ∈ bnDes π ↔ (SignedPerm.coxeterSystemRev n).length (SignedPerm.coxeterSimpleRev i * π) <
      (SignedPerm.coxeterSystemRev n).length π := by
  rw [mem_bnDes_iff_isLeftDescent, CoxeterSystem.isLeftDescent_iff,
    SignedPerm.coxeterSystemRev_simple]
  have := (SignedPerm.coxeterSystemRev n).length_simple_mul π i
  rw [SignedPerm.coxeterSystemRev_simple] at this; omega

/-- Canonical Björner–Brenti normal-form exponent tuple `0 ≤ y_i ≤ 2i + 1` of `π : SignedPerm n`. -/
noncomputable def bnNormTuple {n : ℕ} (π : SignedPerm n) :
    {y : Fin n → ℕ // ∀ i : Fin n, y i ≤ 2 * (i : ℕ) + 1} :=
  (SignedPerm.normalWordEquiv n).symm π
theorem bnNormTuple_def {n : ℕ} (π : SignedPerm n) :
    bnNormTuple π = (SignedPerm.normalWordEquiv n).symm π := (rfl)

/-- Canonical Björner–Brenti normal reduced word `norm(π)` of `π : SignedPerm n`. -/
noncomputable def bnNormWord {n : ℕ} (π : SignedPerm n) : List (Fin n) :=
  SignedPerm.normalWord n (bnNormTuple π).1
theorem bnNormWord_def {n : ℕ} (π : SignedPerm n) :
    bnNormWord π = SignedPerm.normalWord n (bnNormTuple π).1 := (rfl)

/-- Evaluating `bnNormWord π` in `SignedPerm.coxeterSystemRev n` recovers `π`. -/
theorem wordProd_bnNormWord {n : ℕ} (π : SignedPerm n) :
    (SignedPerm.coxeterSystemRev n).wordProd (bnNormWord π) = π := by
  rw [bnNormWord, ← SignedPerm.normalWordEquiv_apply, bnNormTuple, Equiv.apply_symm_apply]

@[simp] theorem prod_map_simpleReflection_bnNormWord {n : ℕ} (π : SignedPerm n) :
    ((bnNormWord π).map SignedPerm.coxeterSimpleRev).prod = π := by
  rw [← SignedPerm.coxeterSystemRev_wordProd, wordProd_bnNormWord]

/-- The canonical normal word `bnNormWord π` is reduced in `SignedPerm.coxeterSystemRev n`. -/
theorem isReduced_bnNormWord {n : ℕ} (π : SignedPerm n) :
    (SignedPerm.coxeterSystemRev n).IsReduced (bnNormWord π) :=
  SignedPerm.isReduced_normalWord (bnNormTuple π).2

/-- Coxeter length `ℓ(π)` equals the sum `∑_{i=0}^{n-1} y_i` of normal-form block lengths. -/
theorem coxeterLength_eq_sum_bnNormTuple {n : ℕ} (π : SignedPerm n) :
    (SignedPerm.coxeterSystemRev n).length π = ∑ i : Fin n, (bnNormTuple π).1 i := by
  conv_lhs => rw [← wordProd_bnNormWord π]
  exact SignedPerm.coxeterSystemRev_length_wordProd_normalWord (bnNormTuple π).2

/-- Every `π : SignedPerm n` admits a unique normal-form tuple `0 ≤ y_i ≤ 2i + 1`. -/
theorem existsUnique_bnNormalForm {n : ℕ} (π : SignedPerm n) :
    ∃! y : Fin n → ℕ, (∀ i : Fin n, y i ≤ 2 * (i : ℕ) + 1) ∧
      (SignedPerm.coxeterSystemRev n).wordProd (SignedPerm.normalWord n y) = π := by
  refine ⟨(bnNormTuple π).1, ⟨(bnNormTuple π).2, wordProd_bnNormWord π⟩, fun y ⟨hy, hprod⟩ ↦ ?_⟩
  have heq :
      SignedPerm.normalWordEquiv n ⟨y, hy⟩ = SignedPerm.normalWordEquiv n (bnNormTuple π) := by
    rw [SignedPerm.normalWordEquiv_apply, SignedPerm.normalWordEquiv_apply]
    exact hprod.trans (wordProd_bnNormWord π).symm
  exact congrArg Subtype.val ((SignedPerm.normalWordEquiv n).injective heq)

/-- Worked normal-form example on `SignedPerm 6` (`y = ![1, 3, 0, 4, 7, 3]`, length `18`). -/
theorem bnNormalForm_example_six :
    let y : Fin 6 → ℕ := ![1, 3, 0, 4, 7, 3]
    SignedPerm.normalWord 6 y = [0, 1, 0, 1, 3, 2, 1, 0, 4, 3, 2, 1, 0, 1, 2, 5, 4, 3] ∧
      (SignedPerm.coxeterSystemRev 6).IsReduced (SignedPerm.normalWord 6 y) ∧
      (SignedPerm.coxeterSystemRev 6).length
        ((SignedPerm.coxeterSystemRev 6).wordProd (SignedPerm.normalWord 6 y)) = 18 := by
  let y : Fin 6 → ℕ := ![1, 3, 0, 4, 7, 3]
  have hy : ∀ i : Fin 6, y i ≤ 2 * (i : ℕ) + 1 := fun i ↦ by fin_cases i <;> decide
  refine ⟨?_, SignedPerm.isReduced_normalWord hy,
    by rw [SignedPerm.coxeterSystemRev_length_wordProd_normalWord hy]; decide⟩
  rw [SignedPerm.normalWord_def]; simp only [SignedPerm.normalBlock_def]; decide

/-! ### Canonical generators $\tau_k$, power formulas, and generalized standard OGS -/

/-- Canonical generator `τ_k = ∏_{j=0}^{k-1} s_j` of `SignedPerm n` for `1 ≤ k ≤ n` (`1` else). -/
def bnGenTau (n k : ℕ) : SignedPerm n :=
  if hk : 1 ≤ k ∧ k ≤ n then
    ((List.finRange k).map fun j : Fin k ↦ SignedPerm.coxeterSimpleRev (Fin.castLE hk.2 j)).prod
  else 1
theorem bnGenTau_of_le {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    bnGenTau n k = ((List.finRange k).map fun j : Fin k ↦
      SignedPerm.coxeterSimpleRev (Fin.castLE hkn j)).prod :=
  dite_eq_left_of_eq_true (eq_true ⟨hk₁, hkn⟩)
theorem bnGenTau_of_not_range {n k : ℕ} (h : ¬ (1 ≤ k ∧ k ≤ n)) : bnGenTau n k = 1 :=
  dite_eq_right_of_eq_false (eq_false h)
@[simp] theorem bnGenTau_zero (n : ℕ) : bnGenTau n 0 = 1 := bnGenTau_of_not_range (by omega)

/-- Expression of `bnGenTau n k` (`1 ≤ k ≤ n`) as a Coxeter word product `s_0 ⋯ s_{k-1}`. -/
theorem bnGenTau_eq_wordProd {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    bnGenTau n k =
      (SignedPerm.coxeterSystemRev n).wordProd ((List.finRange k).map (Fin.castLE hkn)) := by
  rw [bnGenTau_of_le hk₁ hkn, SignedPerm.coxeterSystemRev_wordProd, List.map_map]; rfl

/-- At `k = 1` (`1 ≤ n`), `τ_1 = s_0`. -/
theorem bnGenTau_one {n : ℕ} (hn : 1 ≤ n) :
    bnGenTau n 1 = SignedPerm.coxeterSimpleRev ⟨0, hn⟩ := by
  rw [bnGenTau_of_le le_rfl hn, List.finRange_succ, List.finRange_zero]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl

private lemma bnGenTau_succ {n k : ℕ} (hk₁ : 1 ≤ k) (hk : k + 1 ≤ n) :
    bnGenTau n (k + 1) = bnGenTau n k * SignedPerm.coxeterSimpleRev ⟨k, hk⟩ := by
  rw [bnGenTau_of_le (by omega) hk, bnGenTau_of_le hk₁ (by omega), List.finRange_succ_last,
    List.map_append, List.map_map, List.map_singleton, List.prod_append, List.prod_singleton]; rfl

/-- Parabolic embedding `SignedPerm.castLEEmb` maps `bnGenTau m k` to `bnGenTau n k` (`k ≤ m`). -/
@[simp] theorem castLEEmb_bnGenTau {m n k : ℕ} (hmn : m ≤ n) (hkm : k ≤ m) :
    SignedPerm.castLEEmb hmn (bnGenTau m k) = bnGenTau n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₁
  · simp
  · rw [bnGenTau_of_le hk₁ hkm, bnGenTau_of_le hk₁ (hkm.trans hmn), map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun j _ ↦ by simp [Fin.castLE_castLE])

/-- For `k ≤ m ≤ n`, `bnGenTau n k` lies in the standard parabolic subgroup
`⟨s_0, ..., s_{m-1}⟩`. -/
theorem bnGenTau_mem_parabolic_lt {n m k : ℕ} (hmn : m ≤ n) (hkm : k ≤ m) :
    bnGenTau n k ∈ (SignedPerm.coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < m} := by
  rw [SignedPerm.parabolic_lt_eq_range_castLEEmb hmn]
  exact ⟨bnGenTau m k, castLEEmb_bnGenTau hmn hkm⟩

private lemma bnEval_bnGenTau {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) (x : ℤ) :
    bnEval (bnGenTau n k) x =
      if x = 1 then -(k : ℤ) else if 2 ≤ x ∧ x ≤ k then x - 1
      else if x = -1 then (k : ℤ) else if -(k : ℤ) ≤ x ∧ x ≤ -2 then x + 1 else x := by
  induction k generalizing x with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm₁
    · rw [bnGenTau_one hkn, bnEval_simpleReflection_zero hkn]; split_ifs <;> omega
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have hr : r + 1 < n := by omega
      rw [bnGenTau_succ (by omega) hkn, bnEval_mul, ih (by omega) (by omega) x,
        bnEval_simpleReflection_succ hr]
      dsimp only; split_ifs <;> omega

/-- Signed one-line action of `τ_k` (`1 ≤ k ≤ n`): `τ_k(1) = -k`, `τ_k(j) = j - 1` for
`2 ≤ j ≤ k`, and `τ_k(j) = j` for `k + 1 ≤ j ≤ n`. -/
theorem bnOneLine_bnGenTau {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) (j : Fin n) :
    bnOneLine (bnGenTau n k) j =
      if (j : ℕ) = 0 then -(k : ℤ) else if (j : ℕ) < k then (j : ℕ) else (j : ℕ) + 1 := by
  rw [← bnEval_natCast_succ, bnEval_bnGenTau hk₁ hkn]; split_ifs <;> omega

/-- Decomposition `τ_k = s_0 · t_k` relating `bnGenTau` to the symmetric cycle `symGenT`. -/
theorem bnGenTau_eq_simpleReflection_zero_mul_symGenT {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    bnGenTau n k =
      SignedPerm.coxeterSimpleRev ⟨0, by omega⟩ * SignedPerm.permEmbedHom n (symGenT n k) := by
  rcases eq_or_lt_of_le hk₁ with rfl | hk₂
  · rw [bnGenTau_one hkn, symGenT_one, map_one, mul_one]
  · have hn0 : 0 < n := by omega
    rw [eq_iff_forall_bnOneLine]; intro j
    rw [bnOneLine_bnGenTau hk₁ hkn, ← bnEval_natCast_succ, bnEval_mul,
      bnEval_simpleReflection_zero hn0]
    have hof (x : Fin n) : bnOneLine (SignedPerm.permEmbedHom n (symGenT n k)) x =
        ((symOneLine (symGenT n k) x : ℕ) : ℤ) + 1 := by
      rw [bnOneLine_def, ← map_inv, SignedPerm.signedVal_permEmbedHom, symOneLine_def]
    by_cases hj0 : (j : ℕ) = 0
    · obtain rfl : j = ⟨0, hn0⟩ := Fin.ext hj0
      have hneg1 : (-1 : ℤ) = -((((⟨0, hn0⟩ : Fin n) : ℕ) : ℤ) + 1) := by simp
      dsimp only; simp only [Nat.cast_zero, zero_add, ↓reduceIte]
      rw [hneg1, bnEval_neg, bnEval_natCast_succ, hof, symOneLine_symGenT hk₂ hkn]
      dsimp only; simp only [↓reduceIte]; omega
    · have hne1 : (((j : ℕ) : ℤ) + 1) ≠ 1 ∧ (((j : ℕ) : ℤ) + 1) ≠ -1 := by omega
      simp only [hne1.1, hne1.2, ↓reduceIte, bnEval_natCast_succ, hof, symOneLine_symGenT hk₂ hkn,
        hj0]; split_ifs <;> omega

private def tauActNegSelf (k x : ℤ) : ℤ := if -k ≤ x ∧ x ≤ k then -x else x
private def tauActNonneg (k ik x : ℤ) : ℤ :=
  if -k ≤ x ∧ x < -ik then x + ik
  else if -ik ≤ x ∧ x ≤ -1 then -x - ik + k
  else if 1 ≤ x ∧ x ≤ ik then -x + ik - k
  else if ik < x ∧ x ≤ k then x - ik
  else x
private def tauAct (k ik x : ℤ) : ℤ :=
  if 0 ≤ ik then tauActNonneg k ik x else tauActNegSelf k (tauActNonneg k (ik + k) x)

private lemma bnEval_prefixNeg {n k : ℕ} (hkn : k ≤ n) (x : ℤ) :
    bnEval (SignedPerm.prefixNeg (n := n) k) x = tauActNegSelf k x := by
  by_cases hx : 1 ≤ x.natAbs ∧ x.natAbs ≤ n
  · rw [bnEval_of_mem _ hx, bnOneLine_def, SignedPerm.prefixNeg_inv, SignedPerm.signedVal_prefixNeg]
    dsimp only [tauActNegSelf]; split_ifs <;> omega
  · rw [bnEval_of_not_mem _ hx]; dsimp only [tauActNegSelf]; split_ifs <;> omega

private lemma bnEval_bnGenTau_pow_aux {n k r : ℕ} (hkn : k ≤ n) (hrk : r ≤ k) (x : ℤ) :
    bnEval (bnGenTau n k ^ r) x = tauActNonneg k r x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₁
  · obtain rfl : r = 0 := by omega
    simp [tauActNonneg]; split_ifs <;> omega
  · induction r generalizing x with
    | zero => rw [pow_zero, bnEval_one]; dsimp only [tauActNonneg]; split_ifs <;> omega
    | succ r ih =>
      rw [pow_succ, bnEval_mul, ih (by omega) x, bnEval_bnGenTau hk₁ hkn]
      dsimp only [tauActNonneg]; split_ifs <;> omega

/-- The `k`-th power `τ_k^k` (`k ≤ n`) equals the prefix sign-flip involution `prefixNeg k`. -/
theorem bnGenTau_pow_self {n k : ℕ} (hkn : k ≤ n) :
    bnGenTau n k ^ k = SignedPerm.prefixNeg k := by
  rw [eq_iff_forall_bnEval]; intro x _ _
  rw [bnEval_bnGenTau_pow_aux hkn le_rfl, bnEval_prefixNeg hkn]
  dsimp only [tauActNonneg, tauActNegSelf]; split_ifs <;> omega

/-- The `(-k)`-th power `τ_k^{-k}` (`k ≤ n`) equals `prefixNeg k`. -/
theorem bnGenTau_zpow_neg_self {n k : ℕ} (hkn : k ≤ n) :
    bnGenTau n k ^ (-(k : ℤ)) = SignedPerm.prefixNeg k := by
  rw [zpow_neg, zpow_natCast, bnGenTau_pow_self hkn, SignedPerm.prefixNeg_inv]

/-- Every generator `bnGenTau n k` satisfies `τ_k^{2k} = 1`. -/
@[simp] theorem bnGenTau_pow_two_mul (n k : ℕ) : bnGenTau n k ^ (2 * k) = 1 := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [two_mul, pow_add, bnGenTau_pow_self hk.2, SignedPerm.prefixNeg_mul_self]
  · rw [bnGenTau_of_not_range hk, one_pow]

@[simp] theorem bnGenTau_zpow_two_mul (n k : ℕ) : bnGenTau n k ^ (2 * (k : ℤ)) = 1 := by
  rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    bnGenTau_pow_two_mul]

private lemma bnEval_bnGenTau_zpow_eq (n k : ℕ) (ik : ℤ) (hkn : k ≤ n)
    (hlo : -(k : ℤ) ≤ ik) (hhi : ik ≤ k) (x : ℤ) :
    bnEval (bnGenTau n k ^ ik) x = tauAct k ik x := by
  dsimp only [tauAct]; split_ifs with hik0
  · have hcast : ((ik.toNat : ℕ) : ℤ) = ik := Int.toNat_of_nonneg hik0
    rw [← hcast, zpow_natCast, bnEval_bnGenTau_pow_aux hkn (by omega), hcast]
  · have hcast : (((ik + k).toNat : ℕ) : ℤ) = ik + k := Int.toNat_of_nonneg (by omega)
    have hsplit : bnGenTau n k ^ ik = bnGenTau n k ^ (ik + k).toNat * SignedPerm.prefixNeg k := by
      rw [← zpow_natCast, hcast, ← bnGenTau_zpow_neg_self hkn, ← zpow_add,
        show ik + (k : ℤ) + -(k : ℤ) = ik by ring]
    rw [hsplit, bnEval_mul, bnEval_bnGenTau_pow_aux hkn (by omega), bnEval_prefixNeg hkn, hcast]

/-- For `1 ≤ k ≤ n`, `bnGenTau n k` has group order `2 * k`. -/
theorem orderOf_bnGenTau {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    orderOf (bnGenTau n k) = 2 * k := by
  rw [orderOf_eq_iff (by omega)]; refine ⟨bnGenTau_pow_two_mul n k, fun m hm₂ hm₀ hpow ↦ ?_⟩
  have hev := congrArg (fun g ↦ bnEval g (k : ℤ)) hpow; rw [bnEval_one] at hev
  by_cases hmk : m ≤ k
  · rw [bnEval_bnGenTau_pow_aux hkn hmk] at hev
    dsimp only [tauActNonneg] at hev; split_ifs at hev <;> omega
  · have hsplit : bnGenTau n k ^ m = SignedPerm.prefixNeg k * bnGenTau n k ^ (m - k) := by
      rw [← bnGenTau_pow_self hkn, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit, bnEval_mul, bnEval_prefixNeg hkn, bnEval_bnGenTau_pow_aux hkn (by omega)] at hev
    dsimp only [tauActNegSelf, tauActNonneg] at hev; split_ifs at hev <;> omega

/-- Unified one-line formula for `τ_k^{i_k}` across the canonical range `-k ≤ i_k < k`. -/
theorem bnOneLine_bnGenTau_zpow {n k : ℕ} {ik : ℤ} (hk₁ : 1 ≤ k) (hkn : k ≤ n)
    (hlo : -(k : ℤ) ≤ ik) (hhi : ik < k) (j : Fin n) :
    bnOneLine (bnGenTau n k ^ ik) j =
      let j₁ : ℤ := (j : ℕ) + 1
      if 0 ≤ ik then
        if j₁ ≤ ik then -(j₁ - ik + k) else if (j : ℕ) + 1 ≤ k then j₁ - ik else j₁
      else
        if j₁ ≤ ik + k then j₁ - ik else if (j : ℕ) + 1 ≤ k then -(j₁ - ik - k) else j₁ := by
  rw [← bnEval_natCast_succ, bnEval_bnGenTau_zpow_eq n k ik hkn hlo (by omega)]
  dsimp only [tauAct, tauActNegSelf, tauActNonneg]; split_ifs <;> omega

/-- Power formula for `τ_k^{-k}` (`1 ≤ k ≤ n`): negates `1 ≤ j ≤ k` and fixes `k + 1 ≤ j ≤ n`. -/
theorem bnOneLine_bnGenTau_zpow_neg_self {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) (j : Fin n) :
    bnOneLine (bnGenTau n k ^ (-(k : ℤ))) j =
      if (j : ℕ) + 1 ≤ k then -(((j : ℕ) : ℤ) + 1) else ((j : ℕ) : ℤ) + 1 := by
  rw [bnOneLine_bnGenTau_zpow hk₁ hkn le_rfl (by omega)]; dsimp only; split_ifs <;> omega

/-- Power formula for `τ_k^{i_k}` when `0 < i_k < k` (`1 ≤ k ≤ n`). -/
theorem bnOneLine_bnGenTau_zpow_pos {n k : ℕ} {ik : ℤ} (hk₁ : 1 ≤ k) (hkn : k ≤ n)
    (hik₀ : 0 < ik) (hik : ik < k) (j : Fin n) :
    bnOneLine (bnGenTau n k ^ ik) j =
      let j₁ : ℤ := (j : ℕ) + 1
      if j₁ ≤ ik then -(j₁ - ik + k) else if (j : ℕ) + 1 ≤ k then j₁ - ik else j₁ := by
  rw [bnOneLine_bnGenTau_zpow hk₁ hkn (by omega) hik]; dsimp only; split_ifs <;> omega

/-- Power formula for `τ_k^{i_k}` when `-k < i_k < 0` (`1 ≤ k ≤ n`). -/
theorem bnOneLine_bnGenTau_zpow_neg {n k : ℕ} {ik : ℤ} (hk₁ : 1 ≤ k) (hkn : k ≤ n)
    (hik₀ : -(k : ℤ) < ik) (hik : ik < 0) (j : Fin n) :
    bnOneLine (bnGenTau n k ^ ik) j =
      let j₁ : ℤ := (j : ℕ) + 1
      if j₁ ≤ ik + k then j₁ - ik else if (j : ℕ) + 1 ≤ k then -(j₁ - ik - k) else j₁ := by
  rw [bnOneLine_bnGenTau_zpow hk₁ hkn (by omega) (by omega)]; dsimp only; split_ifs <;> omega

/-- For `0 ≤ i_n < n`, `τ_n^{i_n}(n) = n - i_n` (`n ≥ 1`). -/
theorem bnOneLine_bnGenTau_self_zpow_nonneg {n : ℕ} {in_ : ℤ} (hn : 1 ≤ n) (hlo : 0 ≤ in_)
    (hhi : in_ < n) : bnOneLine (bnGenTau n n ^ in_) ⟨n - 1, by omega⟩ = (n : ℤ) - in_ := by
  rw [bnOneLine_bnGenTau_zpow hn le_rfl (by omega) hhi]; dsimp only; split_ifs <;> omega

/-- For `-n ≤ i_n < 0`, `τ_n^{i_n}(n) = i_n` (`n ≥ 1`). -/
theorem bnOneLine_bnGenTau_self_zpow_neg {n : ℕ} {in_ : ℤ} (hn : 1 ≤ n) (hlo : -(n : ℤ) ≤ in_)
    (hhi : in_ < 0) : bnOneLine (bnGenTau n n ^ in_) ⟨n - 1, by omega⟩ = in_ := by
  rw [bnOneLine_bnGenTau_zpow hn le_rfl hlo (by omega)]; dsimp only; split_ifs <;> omega

/-- Validity predicate `-k ≤ i_k < k` (`k = (idx : ℕ) + 1`) for the generalized standard OGS of
`SignedPerm n`. -/
def IsBnOGSExp (n : ℕ) (i : Fin n → ℤ) : Prop :=
  ∀ k : Fin n, -(((k : ℕ) : ℤ) + 1) ≤ i k ∧ i k < ((k : ℕ) : ℤ) + 1
@[simp] theorem isBnOGSExp_iff {n : ℕ} (i : Fin n → ℤ) :
    IsBnOGSExp n i ↔ ∀ k : Fin n, -(((k : ℕ) : ℤ) + 1) ≤ i k ∧ i k < ((k : ℕ) : ℤ) + 1 := Iff.rfl

/-- Evaluates `i : Fin n → ℤ` in generalized standard OGS order `τ_1^{i_1} ⋯ τ_n^{i_n}`. -/
def bnOGSEval (n : ℕ) (i : Fin n → ℤ) : SignedPerm n :=
  ((List.finRange n).map fun k : Fin n ↦ bnGenTau n ((k : ℕ) + 1) ^ i k).prod
theorem bnOGSEval_def (n : ℕ) (i : Fin n → ℤ) : bnOGSEval n i =
    ((List.finRange n).map fun k : Fin n ↦ bnGenTau n ((k : ℕ) + 1) ^ i k).prod := (rfl)

/-- Coset decomposition of `bnOGSEval (m + 1) i` over the parabolic subgroup $\dot{B}_m$. -/
theorem bnOGSEval_succ (m : ℕ) (i : Fin (m + 1) → ℤ) :
    bnOGSEval (m + 1) i =
      SignedPerm.castLEEmb (Nat.le_succ m) (bnOGSEval m (i ∘ Fin.castSucc)) *
        bnGenTau (m + 1) (m + 1) ^ i (Fin.last m) := by
  rw [bnOGSEval_def, List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
    List.prod_append, List.prod_singleton, Fin.val_last, bnOGSEval_def, map_list_prod,
    List.map_map]; congr 1
  exact congrArg List.prod (List.map_congr_left fun k _ ↦ by
    dsimp only [Function.comp_apply, Fin.val_castSucc]
    rw [← castLEEmb_bnGenTau (Nat.le_succ m) (by omega), map_zpow])

private lemma bnOneLine_castLEEmb_mul_last (m : ℕ) (u : SignedPerm m) (v : SignedPerm (m + 1)) :
    bnOneLine (SignedPerm.castLEEmb (Nat.le_succ m) u * v) (Fin.last m) =
      bnOneLine v (Fin.last m) := by
  have hfix : bnOneLine (SignedPerm.castLEEmb (Nat.le_succ m) u) (Fin.last m) = (m : ℤ) + 1 := by
    rw [bnOneLine_def, ← map_inv, SignedPerm.signedVal_castLEEmb_ge (Nat.le_succ m) _ le_rfl,
      Fin.val_last]
  rw [← bnEval_natCast_succ, bnEval_mul, bnEval_natCast_succ, hfix,
    ← bnEval_natCast_succ v (Fin.last m), Fin.val_last]

/-- Every element `g : SignedPerm n` has a unique presentation `τ_1^{i_1} ⋯ τ_n^{i_n}` with
`-k ≤ i_k < k` (coset induction over $\dot{B}_{n-1}$). -/
theorem existsUnique_bnOGS {n : ℕ} (g : SignedPerm n) :
    ∃! i : Fin n → ℤ, IsBnOGSExp n i ∧ bnOGSEval n i = g := by
  induction n with
  | zero =>
    exact ⟨fun k ↦ k.elim0, ⟨fun k ↦ k.elim0, eq_iff_forall_bnOneLine.mpr fun k ↦ k.elim0⟩,
      fun _ _ ↦ funext fun k ↦ k.elim0⟩
  | succ m ih =>
    have hval_last (c : ℤ) (hlo : -((m : ℤ) + 1) ≤ c) (hhi : c < (m : ℤ) + 1) :
        bnOneLine (bnGenTau (m + 1) (m + 1) ^ c) (Fin.last m) =
          if 0 ≤ c then (m : ℤ) + 1 - c else c := by
      have hfin : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      by_cases hc0 : 0 ≤ c
      · simpa [hc0, hfin, Nat.cast_add, Nat.cast_one] using
          bnOneLine_bnGenTau_self_zpow_nonneg (n := m + 1) (by omega) hc0 (by omega)
      · simpa [hc0, hfin] using
          bnOneLine_bnGenTau_self_zpow_neg (n := m + 1) (by omega) (by omega) (by omega)
    set v := bnOneLine g (Fin.last m)
    have hvb := natAbs_bnOneLine_bounds g (Fin.last m)
    have hvne := bnOneLine_ne_zero g (Fin.last m)
    let c₀ : ℤ := if 0 < v then (m : ℤ) + 1 - v else v
    have hc₀_lo : -((m : ℤ) + 1) ≤ c₀ := by dsimp only [c₀]; split_ifs <;> omega
    have hc₀_hi : c₀ < (m : ℤ) + 1 := by dsimp only [c₀]; split_ifs <;> omega
    have hc₀_val : bnOneLine (bnGenTau (m + 1) (m + 1) ^ c₀) (Fin.last m) = v := by
      rw [hval_last c₀ hc₀_lo hc₀_hi]; dsimp only [c₀]; split_ifs <;> omega
    set τc := bnGenTau (m + 1) (m + 1) ^ c₀
    have hmem : (g * τc⁻¹)⁻¹ ∈
        (SignedPerm.coxeterSystemRev (m + 1)).parabolic {i : Fin (m + 1) | (i : ℕ) < m} := by
      rw [SignedPerm.mem_parabolic_lt_iff (Nat.le_succ m)]; intro j hj
      obtain rfl : j = Fin.last m := Fin.ext (by have := j.isLt; dsimp [Fin.last]; omega)
      rw [← bnOneLine_def, ← bnEval_natCast_succ, bnEval_mul, bnEval_natCast_succ,
        show bnOneLine g (Fin.last m) = v from rfl, ← hc₀_val, ← bnEval_natCast_succ,
        ← bnEval_mul, mul_inv_cancel, bnEval_one]
    have hmem' : g * τc⁻¹ ∈ (SignedPerm.castLEEmb (Nat.le_succ m)).range := by
      rw [← SignedPerm.parabolic_lt_eq_range_castLEEmb (Nat.le_succ m)]
      simpa using Subgroup.inv_mem _ hmem
    obtain ⟨u, hu⟩ := hmem'; obtain ⟨i₀, ⟨hi₀_val, hi₀_eq⟩, hi₀_uniq⟩ := ih u
    let i : Fin (m + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) i₀ c₀
    refine ⟨i, ⟨fun k ↦ ?_, ?_⟩, fun i' ⟨hi'_val, hi'_eq⟩ ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [i, Fin.snoc_last, Fin.val_last]; exact ⟨hc₀_lo, hc₀_hi⟩
      · simpa only [i, Fin.snoc_castSucc, Fin.val_castSucc] using hi₀_val j
    · rw [bnOGSEval_succ, show (i ∘ Fin.castSucc) = i₀ by ext j; simp [i],
        show i (Fin.last m) = c₀ by simp [i], hi₀_eq, hu, inv_mul_cancel_right]
    · have hlast_eq : bnOneLine (bnOGSEval (m + 1) i') (Fin.last m) = v := by rw [hi'_eq]
      rw [bnOGSEval_succ, bnOneLine_castLEEmb_mul_last] at hlast_eq
      have hb' := hi'_val (Fin.last m); rw [Fin.val_last] at hb'
      rw [hval_last (i' (Fin.last m)) hb'.1 hb'.2] at hlast_eq
      have hlast : i' (Fin.last m) = c₀ := by dsimp only [c₀]; split_ifs at hlast_eq ⊢ <;> omega
      have hpre_prod : SignedPerm.castLEEmb (Nat.le_succ m) (bnOGSEval m (i' ∘ Fin.castSucc)) =
          SignedPerm.castLEEmb (Nat.le_succ m) u := by
        rw [bnOGSEval_succ, hlast] at hi'_eq; exact (eq_mul_inv_iff_mul_eq.mpr hi'_eq).trans hu.symm
      have hpre_eq := hi₀_uniq (i' ∘ Fin.castSucc) ⟨fun j ↦ by
        simpa only [Function.comp_apply, Fin.val_castSucc] using hi'_val j.castSucc,
        SignedPerm.castLEEmb_injective (Nat.le_succ m) hpre_prod⟩
      ext k
      exact Fin.lastCases (by simp [i, hlast]) (fun j ↦ by simpa [i] using congrFun hpre_eq j) k

/-- Canonical generalized standard OGS exponent tuple `i : Fin n → ℤ` (`-k ≤ i_k < k`) of `g`. -/
noncomputable def bnOGSExp {n : ℕ} (g : SignedPerm n) : Fin n → ℤ := (existsUnique_bnOGS g).choose
/-- `bnOGSExp g` satisfies `-k ≤ i_k < k` for every `k`. -/
theorem bnOGSExp_valid {n : ℕ} (g : SignedPerm n) : IsBnOGSExp n (bnOGSExp g) :=
  (existsUnique_bnOGS g).choose_spec.1.1
@[simp] theorem bnOGSEval_bnOGSExp {n : ℕ} (g : SignedPerm n) : bnOGSEval n (bnOGSExp g) = g :=
  (existsUnique_bnOGS g).choose_spec.1.2
/-- Uniqueness of canonical `[-k, k)` OGS exponent tuples evaluating to `g`. -/
theorem bnOGSExp_unique {n : ℕ} {g : SignedPerm n} {i : Fin n → ℤ} (hvalid : IsBnOGSExp n i)
    (heval : bnOGSEval n i = g) : i = bnOGSExp g :=
  (existsUnique_bnOGS g).choose_spec.2 i ⟨hvalid, heval⟩
theorem bnOGSExp_bnOGSEval {n : ℕ} {i : Fin n → ℤ} (hvalid : IsBnOGSExp n i) :
    bnOGSExp (bnOGSEval n i) = i := (bnOGSExp_unique hvalid rfl).symm

/-- Bijection between canonical `[-k, k)` exponent tuples and elements of `SignedPerm n`. -/
noncomputable def bnOGSEquiv (n : ℕ) : {i : Fin n → ℤ // IsBnOGSExp n i} ≃ SignedPerm n where
  toFun e := bnOGSEval n e.1
  invFun g := ⟨bnOGSExp g, bnOGSExp_valid g⟩
  left_inv e := Subtype.ext (bnOGSExp_bnOGSEval e.2)
  right_inv := bnOGSEval_bnOGSExp
@[simp] theorem bnOGSEquiv_apply {n : ℕ} (e : {i : Fin n → ℤ // IsBnOGSExp n i}) :
    bnOGSEquiv n e = bnOGSEval n e.1 := (rfl)
@[simp] theorem bnOGSEquiv_symm_apply_coe {n : ℕ} (g : SignedPerm n) :
    ((bnOGSEquiv n).symm g).1 = bnOGSExp g := (rfl)

/-- Evaluates a sparse `(k_j, i_j)` list as `∏_j τ_{k_j}^{i_j}` in `SignedPerm n`. -/
def bnWordEval (n : ℕ) (w : List (ℕ × ℤ)) : SignedPerm n :=
  (w.map fun p ↦ bnGenTau n p.1 ^ p.2).prod
theorem bnWordEval_def (n : ℕ) (w : List (ℕ × ℤ)) :
    bnWordEval n w = (w.map fun p ↦ bnGenTau n p.1 ^ p.2).prod := (rfl)
@[simp] theorem bnWordEval_nil (n : ℕ) : bnWordEval n [] = 1 := (rfl)
@[simp] theorem bnWordEval_cons (n : ℕ) (p : ℕ × ℤ) (w : List (ℕ × ℤ)) :
    bnWordEval n (p :: w) = bnGenTau n p.1 ^ p.2 * bnWordEval n w := by simp [bnWordEval_def]
@[simp] theorem bnWordEval_append (n : ℕ) (w₁ w₂ : List (ℕ × ℤ)) :
    bnWordEval n (w₁ ++ w₂) = bnWordEval n w₁ * bnWordEval n w₂ := by simp [bnWordEval_def]

/-- Predicate characterizing sparse canonical OGS words `[(k_1, i_1), ..., (k_m, i_m)]` with
`1 ≤ k_1 < ⋯ < k_m ≤ n`, `-k_j ≤ i_j < k_j`, and `i_j ≠ 0`. -/
def IsBnCanonicalWord (n : ℕ) (w : List (ℕ × ℤ)) : Prop :=
  w.Pairwise (fun a b ↦ a.1 < b.1) ∧
    ∀ p ∈ w, 1 ≤ p.1 ∧ p.1 ≤ n ∧ -(p.1 : ℤ) ≤ p.2 ∧ p.2 < p.1 ∧ p.2 ≠ 0
theorem isBnCanonicalWord_iff (n : ℕ) (w : List (ℕ × ℤ)) :
    IsBnCanonicalWord n w ↔ w.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ p ∈ w, 1 ≤ p.1 ∧ p.1 ≤ n ∧ -(p.1 : ℤ) ≤ p.2 ∧ p.2 < p.1 ∧ p.2 ≠ 0 := Iff.rfl
@[simp] theorem isBnCanonicalWord_nil (n : ℕ) : IsBnCanonicalWord n [] := by
  simp [IsBnCanonicalWord]

/-- The unique sparse canonical OGS word `[(k_1, i_1), ..., (k_m, i_m)]` representing `g`. -/
noncomputable def bnCanonicalWord {n : ℕ} (g : SignedPerm n) : List (ℕ × ℤ) :=
  (List.finRange n).filterMap fun k : Fin n ↦
    if bnOGSExp g k = 0 then none else some ((k : ℕ) + 1, bnOGSExp g k)
theorem bnCanonicalWord_def {n : ℕ} (g : SignedPerm n) :
    bnCanonicalWord g = (List.finRange n).filterMap fun k : Fin n ↦
      if bnOGSExp g k = 0 then none else some ((k : ℕ) + 1, bnOGSExp g k) := (rfl)
theorem mem_bnCanonicalWord_iff {n : ℕ} {g : SignedPerm n} {p : ℕ × ℤ} :
    p ∈ bnCanonicalWord g ↔
      ∃ k : Fin n, p.1 = (k : ℕ) + 1 ∧ p.2 = bnOGSExp g k ∧ bnOGSExp g k ≠ 0 := by
  rw [bnCanonicalWord_def, List.mem_filterMap]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ?_, fun ⟨k, hp1, hp2, hne⟩ ↦ ⟨k, List.mem_finRange k, ?_⟩⟩
  · split_ifs at hk with hz
    cases Option.some.inj hk; exact ⟨k, rfl, rfl, hz⟩
  · rcases p with ⟨_, _⟩; subst hp1 hp2; simp [hne]

private lemma pairwise_sparse_aux {n : ℕ} (i : Fin n → ℤ) :
    ∀ l : List (Fin n), l.Pairwise (· < ·) →
      (l.filterMap fun k : Fin n ↦
        if i k = 0 then none else some ((k : ℕ) + 1, i k)).Pairwise (fun a b ↦ a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | k :: l, h => by
    rw [List.pairwise_cons] at h; simp only [List.filterMap_cons]
    split_ifs with hz
    · exact pairwise_sparse_aux i l h.2
    · rw [List.pairwise_cons]; refine ⟨fun p hp ↦ ?_, pairwise_sparse_aux i l h.2⟩
      obtain ⟨k', hk', hp'⟩ := List.mem_filterMap.mp hp; split_ifs at hp'
      cases Option.some.inj hp'; exact Nat.add_lt_add_right (Fin.lt_def.mp (h.1 k' hk')) 1

/-- `bnCanonicalWord g` satisfies `IsBnCanonicalWord n`. -/
theorem isBnCanonicalWord_bnCanonicalWord {n : ℕ} (g : SignedPerm n) :
    IsBnCanonicalWord n (bnCanonicalWord g) := by
  refine ⟨pairwise_sparse_aux (bnOGSExp g) _ (List.pairwise_lt_finRange n), fun p hp ↦ ?_⟩
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hp; split_ifs at hk with hz
  cases Option.some.inj hk; have hb := bnOGSExp_valid g k; have hlt := k.isLt
  refine ⟨by omega, by omega, ?_, ?_, hz⟩ <;> dsimp only <;> omega

/-- Evaluating `bnCanonicalWord g` recovers `g`. -/
@[simp] theorem bnWordEval_bnCanonicalWord {n : ℕ} (g : SignedPerm n) :
    bnWordEval n (bnCanonicalWord g) = g := by
  rw [bnWordEval_def, bnCanonicalWord, List.map_filterMap]
  have hprod : ∀ l : List (Fin n),
      (l.filterMap fun k : Fin n ↦ Option.map (fun p : ℕ × ℤ ↦ bnGenTau n p.1 ^ p.2)
        (if bnOGSExp g k = 0 then none else some ((k : ℕ) + 1, bnOGSExp g k))).prod =
      (l.map fun k : Fin n ↦ bnGenTau n ((k : ℕ) + 1) ^ bnOGSExp g k).prod := fun l ↦ by
    induction l with
    | nil => rfl
    | cons k l ih =>
      simp only [List.filterMap_cons, List.map_cons, List.prod_cons]
      by_cases hk : bnOGSExp g k = 0 <;> simp [hk, ih]
  rw [hprod, ← bnOGSEval_def, bnOGSEval_bnOGSExp]

private def expOfWord (n : ℕ) (w : List (ℕ × ℤ)) (k : Fin n) : ℤ :=
  ((w.find? fun p ↦ p.1 == (k : ℕ) + 1).map Prod.snd).getD 0

private lemma sparse_reconstruct_aux (n : ℕ) :
    ∀ (l : List (Fin n)) (w : List (ℕ × ℤ)), l.Pairwise (· < ·) →
      w.Pairwise (fun a b ↦ a.1 < b.1) →
      (∀ p ∈ w, p.2 ≠ 0 ∧ ∃ k ∈ l, (k : ℕ) + 1 = p.1) →
      (l.filterMap fun k : Fin n ↦
        if expOfWord n w k = 0 then none else some ((k : ℕ) + 1, expOfWord n w k)) = w ∧
      (l.map fun k : Fin n ↦ bnGenTau n ((k : ℕ) + 1) ^ expOfWord n w k).prod = bnWordEval n w
  | [], w, _, _, hcov => by
    cases w with
    | nil => exact ⟨rfl, rfl⟩
    | cons p _ => obtain ⟨_, k, hk, _⟩ := hcov p List.mem_cons_self; simp at hk
  | k :: l, [], hl, _, _ => by
    rw [List.pairwise_cons] at hl
    have ih := sparse_reconstruct_aux n l [] hl.2 List.Pairwise.nil (by simp)
    have h0 : expOfWord n [] k = 0 := rfl
    simp only [List.filterMap_cons, List.map_cons, List.prod_cons, h0, ↓reduceIte, zpow_zero,
      one_mul]
    exact ih
  | k :: l, p :: w', hl, hw, hcov => by
    rw [List.pairwise_cons] at hl hw
    by_cases hkp : (k : ℕ) + 1 = p.1
    · have hcov' : ∀ q ∈ w', q.2 ≠ 0 ∧ ∃ k' ∈ l, (k' : ℕ) + 1 = q.1 := fun q hq ↦ by
        obtain ⟨hq0, k', hk', hqk⟩ := hcov q (List.mem_cons_of_mem p hq)
        refine ⟨hq0, k', (List.mem_cons.mp hk').resolve_left fun e ↦ ?_, hqk⟩
        have := hw.1 q hq; subst e; omega
      have heq_l : ∀ k' ∈ l, expOfWord n (p :: w') k' = expOfWord n w' k' := fun k' hk' ↦ by
        have hlt : (k : ℕ) < (k' : ℕ) := Fin.lt_def.mp (hl.1 k' hk')
        have hne : (p.1 == (k' : ℕ) + 1) = false := beq_false_of_ne (by omega)
        simp only [expOfWord, List.find?_cons, hne]
      have hexpk : expOfWord n (p :: w') k = p.2 := by
        have heq_b : (p.1 == (k : ℕ) + 1) = true := beq_iff_eq.mpr hkp.symm
        simp only [expOfWord, List.find?_cons, heq_b, Option.map_some, Option.getD_some]
      have hp0 : p.2 ≠ 0 := (hcov p List.mem_cons_self).1
      have ih := sparse_reconstruct_aux n l w' hl.2 hw.2 hcov'
      have hfm : (l.filterMap fun k' : Fin n ↦ if expOfWord n (p :: w') k' = 0 then none
          else some ((k' : ℕ) + 1, expOfWord n (p :: w') k')) = w' := by
        rw [List.filterMap_congr fun k' hk' ↦ by rw [heq_l k' hk']]; exact ih.1
      have hpr : (l.map fun k' : Fin n ↦
          bnGenTau n ((k' : ℕ) + 1) ^ expOfWord n (p :: w') k').prod = bnWordEval n w' := by
        rw [List.map_congr_left fun k' hk' ↦ by rw [heq_l k' hk']]; exact ih.2
      refine ⟨?_, ?_⟩
      · simp only [List.filterMap_cons, hexpk, hp0, ↓reduceIte, hkp, Prod.mk.eta, hfm]
      · simp only [List.map_cons, List.prod_cons, hexpk, hkp, hpr, bnWordEval_def]
    · have hcov' : ∀ q ∈ p :: w', q.2 ≠ 0 ∧ ∃ k' ∈ l, (k' : ℕ) + 1 = q.1 := fun q hq ↦ by
        obtain ⟨hq0, k', hk', hqk⟩ := hcov q hq
        refine ⟨hq0, k', (List.mem_cons.mp hk').resolve_left fun e ↦ ?_, hqk⟩
        subst e; rcases List.mem_cons.mp hq with rfl | hq'
        · exact hkp hqk
        · obtain ⟨_, k₀, hk₀, hk₀p⟩ := hcov p List.mem_cons_self
          rcases List.mem_cons.mp hk₀ with rfl | hk₀'
          · exact hkp hk₀p
          · have := Fin.lt_def.mp (hl.1 k₀ hk₀'); have := hw.1 q hq'; omega
      have hexpk : expOfWord n (p :: w') k = 0 := by
        dsimp only [expOfWord]
        cases hf : (p :: w').find? (fun q ↦ q.1 == (k : ℕ) + 1) with
        | none => rfl
        | some q =>
          exfalso; have hq := List.mem_of_find?_eq_some hf
          have hq1 : q.1 = (k : ℕ) + 1 := by simpa using List.find?_some hf
          obtain ⟨_, k', hk', hk'q⟩ := hcov' q hq
          have := Fin.lt_def.mp (hl.1 k' hk'); omega
      have ih := sparse_reconstruct_aux n l (p :: w') hl.2 (List.pairwise_cons.mpr hw) hcov'
      simp only [List.filterMap_cons, List.map_cons, List.prod_cons, hexpk, ↓reduceIte, zpow_zero,
        one_mul]
      exact ih

/-- Uniqueness characterization of the sparse canonical OGS word `bnCanonicalWord g`. -/
theorem eq_bnCanonicalWord_iff {n : ℕ} {g : SignedPerm n} {w : List (ℕ × ℤ)} :
    w = bnCanonicalWord g ↔ IsBnCanonicalWord n w ∧ bnWordEval n w = g := by
  refine ⟨fun h ↦ h ▸ ⟨isBnCanonicalWord_bnCanonicalWord g, bnWordEval_bnCanonicalWord g⟩, ?_⟩
  rintro ⟨⟨hpw, hmem⟩, heval⟩
  have hcov : ∀ p ∈ w, p.2 ≠ 0 ∧ ∃ k ∈ List.finRange n, (k : ℕ) + 1 = p.1 := fun p hp ↦ by
    have hb := hmem p hp
    exact ⟨hb.2.2.2.2, ⟨p.1 - 1, by omega⟩, List.mem_finRange _, by dsimp; omega⟩
  obtain ⟨hfm, hpr⟩ := sparse_reconstruct_aux n (List.finRange n) w
    (List.pairwise_lt_finRange n) hpw hcov
  have hvalid : IsBnOGSExp n (expOfWord n w) := fun k ↦ by
    dsimp only [expOfWord]; cases hf : w.find? (fun p ↦ p.1 == (k : ℕ) + 1) with
    | none => simp
    | some p =>
      have hp := hmem p (List.mem_of_find?_eq_some hf)
      have hp1 : p.1 = (k : ℕ) + 1 := by simpa using List.find?_some hf
      simp only [Option.map_some, Option.getD_some]; omega
  have hexp := bnOGSExp_unique hvalid (by rw [bnOGSEval_def, hpr, heval])
  rw [bnCanonicalWord, ← hexp, hfm]

/-- Standard `[0, 2k)` `OrderedGeneratingSystem` structure on `SignedPerm n` induced by
`bnGenTau`. -/
noncomputable def bnStandardOGS (n : ℕ) : OrderedGeneratingSystem (SignedPerm n) n where
  gen k := bnGenTau n ((k : ℕ) + 1)
  bound k := 2 * ((k : ℕ) + 1)
  bound_dvd_orderOf k _ := by rw [orderOf_bnGenTau (by omega) (by omega)]; exact ⟨by omega, dvd_rfl⟩
  bound_eq_zero_of_orderOf_eq_zero k hk := by
    rw [orderOf_bnGenTau (by omega) (by omega)] at hk; omega
  existsUnique_presentation g := by
    have hord : ∀ k : Fin n, orderOf (bnGenTau n ((k : ℕ) + 1)) ≠ 0 := fun k ↦ by
      rw [orderOf_bnGenTau (by omega) (by omega)]; omega
    let toNonneg (k : Fin n) (x : ℤ) : ℤ := if 0 ≤ x then x else x + 2 * (((k : ℕ) : ℤ) + 1)
    let toSym (k : Fin n) (y : ℤ) : ℤ :=
      if y < ((k : ℕ) : ℤ) + 1 then y else y - 2 * (((k : ℕ) : ℤ) + 1)
    have hpow_toNonneg (k : Fin n) (x : ℤ) :
        bnGenTau n ((k : ℕ) + 1) ^ toNonneg k x = bnGenTau n ((k : ℕ) + 1) ^ x := by
      dsimp only [toNonneg]; split_ifs
      · rfl
      · rw [zpow_add,
          show 2 * (((k : ℕ) : ℤ) + 1) = 2 * (((k : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
          bnGenTau_zpow_two_mul, mul_one]
    refine ⟨fun k ↦ toNonneg k (bnOGSExp g k), ⟨fun k _ ↦ ?_, ?_⟩, ?_⟩
    · have hb := bnOGSExp_valid g k; dsimp only [toNonneg]; split_ifs <;> omega
    · simp only [hpow_toNonneg]; exact bnOGSEval_bnOGSExp g
    · rintro exp ⟨hvalid, heval⟩
      have hsym_valid : IsBnOGSExp n (fun k ↦ toSym k (exp k)) := fun k ↦ by
        have hb := hvalid k (hord k); dsimp only [toSym]; split_ifs <;> omega
      have hsym_eval : bnOGSEval n (fun k ↦ toSym k (exp k)) = g := by
        rw [bnOGSEval_def, ← heval]
        exact congrArg List.prod (List.map_congr_left fun k _ ↦ by
          dsimp only [toSym]; split_ifs
          · rfl
          · rw [sub_eq_add_neg, zpow_add, zpow_neg,
              show 2 * (((k : ℕ) : ℤ) + 1) = 2 * (((k : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
              bnGenTau_zpow_two_mul, inv_one, mul_one])
      have heq := bnOGSExp_unique hsym_valid hsym_eval
      ext k; rw [← congrFun heq k]
      have hb := hvalid k (hord k); dsimp only [toNonneg, toSym]; split_ifs <;> omega
@[simp] theorem bnStandardOGS_gen (n : ℕ) (k : Fin n) :
    (bnStandardOGS n).gen k = bnGenTau n ((k : ℕ) + 1) := (rfl)
@[simp] theorem bnStandardOGS_bound (n : ℕ) (k : Fin n) :
    (bnStandardOGS n).bound k = 2 * ((k : ℕ) + 1) := (rfl)

/-- The canonical elements `{τ_k | 1 ≤ k ≤ n}` generate `SignedPerm n`. -/
theorem closure_bnGenTau (n : ℕ) :
    Subgroup.closure {g : SignedPerm n | ∃ k, (1 ≤ k ∧ k ≤ n) ∧ bnGenTau n k = g} = ⊤ := by
  have hset : {g : SignedPerm n | ∃ k, (1 ≤ k ∧ k ≤ n) ∧ bnGenTau n k = g} =
      Set.range (bnStandardOGS n).gen := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_range, bnStandardOGS_gen]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨(k : ℕ) + 1, ⟨by omega, by omega⟩, hk⟩⟩
    rintro ⟨k, ⟨hk₁, hkn⟩, rfl⟩; exact ⟨⟨k - 1, by omega⟩, by dsimp only; congr 1; omega⟩
  rw [hset]; exact (bnStandardOGS n).closure_range_gen

/-- Worked OGS example on `SignedPerm 4`: `π = τ_1^{-1} · τ_2 · τ_3^{-1} · τ_4^{-3}` has one-line
notation `[-2, -1, -4, -3]` and canonical exponent tuple `![-1, 1, -1, -3]`. -/
theorem bnOGS_example_four :
    let π : SignedPerm 4 :=
      bnGenTau 4 1 ^ (-1 : ℤ) * bnGenTau 4 2 * bnGenTau 4 3 ^ (-1 : ℤ) * bnGenTau 4 4 ^ (-3 : ℤ)
    List.ofFn (bnOneLine π) = [-2, -1, -4, -3] ∧ bnOGSExp π = ![-1, 1, -1, -3] := by
  let π : SignedPerm 4 :=
    bnGenTau 4 1 ^ (-1 : ℤ) * bnGenTau 4 2 * bnGenTau 4 3 ^ (-1 : ℤ) * bnGenTau 4 4 ^ (-3 : ℤ)
  have hvalid : IsBnOGSExp 4 ![-1, 1, -1, -3] := fun k ↦ by fin_cases k <;> decide
  have heval : bnOGSEval 4 ![-1, 1, -1, -3] = π := by
    simp [bnOGSEval_def, List.finRange_succ_last, List.finRange_zero, π, mul_assoc]
  have hfn : bnOneLine π = ![-2, -1, -4, -3] := funext fun j ↦ by
    have step (m : ℕ) (r x : ℤ) (hm : m ≤ 4) (h1 : -(m : ℤ) ≤ r) (h2 : r ≤ m) :
        bnEval (bnGenTau 4 m ^ r) x = tauAct m r x :=
      bnEval_bnGenTau_zpow_eq 4 m r hm h1 h2 x
    rw [← bnEval_natCast_succ]; dsimp only [π]
    rw [show bnGenTau 4 2 = bnGenTau 4 2 ^ (1 : ℤ) from (zpow_one _).symm,
      bnEval_mul, bnEval_mul, bnEval_mul]
    fin_cases j <;> {
      dsimp only
      rw [step 1 (-1) _ (by decide) (by decide) (by decide),
        step 2 1 _ (by decide) (by decide) (by decide),
        step 3 (-1) _ (by decide) (by decide) (by decide),
        step 4 (-3) _ (by decide) (by decide) (by decide)]
      decide }
  exact ⟨by rw [hfn]; decide, (bnOGSExp_unique hvalid heval).symm⟩

/-! ### Eight-subcase exchange laws for $\tau_q^{r_q} \cdot \tau_p^{r_p}$ -/

private def tauActNeg (k ik x : ℤ) : ℤ :=
  if -k ≤ x ∧ x < -ik - k then -x - ik - k
  else if -ik - k ≤ x ∧ x ≤ -1 then x + ik
  else if 1 ≤ x ∧ x ≤ ik + k then x - ik
  else if ik + k < x ∧ x ≤ k then -x + ik + k
  else x

private lemma tauAct_of_nonneg {k ik : ℤ} (h : 0 ≤ ik) (x : ℤ) :
    tauAct k ik x = tauActNonneg k ik x :=
  ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private lemma tauAct_of_add_eq_zero {k ik : ℤ} (hk : 0 ≤ k) (h : ik + k = 0) (x : ℤ) :
    tauAct k ik x = tauActNegSelf k x := by
  dsimp only [tauAct, tauActNegSelf, tauActNonneg]; split_ifs <;> omega

private lemma tauAct_of_nonpos {k ik : ℤ} (hlo : -k ≤ ik) (hhi : ik ≤ 0) (x : ℤ) :
    tauAct k ik x = tauActNeg k ik x := by
  dsimp only [tauAct, tauActNegSelf, tauActNonneg, tauActNeg]; split_ifs <;> omega

private lemma eq_mul_three_of_tauAct {n m₁ m₂ a₁ a₂ a₃ : ℕ} {r₁ r₂ e₁ e₂ e₃ : ℤ}
    (hm₁ : m₁ ≤ n ∧ -(m₁ : ℤ) ≤ r₁ ∧ r₁ ≤ m₁) (hm₂ : m₂ ≤ n ∧ -(m₂ : ℤ) ≤ r₂ ∧ r₂ ≤ m₂)
    (ha₁ : a₁ ≤ n ∧ -(a₁ : ℤ) ≤ e₁ ∧ e₁ ≤ a₁) (ha₂ : a₂ ≤ n ∧ -(a₂ : ℤ) ≤ e₂ ∧ e₂ ≤ a₂)
    (ha₃ : a₃ ≤ n ∧ -(a₃ : ℤ) ≤ e₃ ∧ e₃ ≤ a₃)
    (heq : ∀ x y₁ y₂ x₁ x₂ x₃ : ℤ, 1 ≤ x → x ≤ n →
      y₁ = tauAct m₁ r₁ x → y₂ = tauAct m₂ r₂ y₁ →
      x₁ = tauAct a₁ e₁ x → x₂ = tauAct a₂ e₂ x₁ → x₃ = tauAct a₃ e₃ x₂ → y₂ = x₃) :
    bnGenTau n m₁ ^ r₁ * bnGenTau n m₂ ^ r₂ =
      bnGenTau n a₁ ^ e₁ * bnGenTau n a₂ ^ e₂ * bnGenTau n a₃ ^ e₃ := by
  rw [eq_iff_forall_bnEval]; intro x hx1 hxn; simp only [bnEval_mul]
  exact heq x _ _ _ _ _ hx1 hxn
    (bnEval_bnGenTau_zpow_eq n m₁ r₁ hm₁.1 hm₁.2.1 hm₁.2.2 x)
    (bnEval_bnGenTau_zpow_eq n m₂ r₂ hm₂.1 hm₂.2.1 hm₂.2.2 _)
    (bnEval_bnGenTau_zpow_eq n a₁ e₁ ha₁.1 ha₁.2.1 ha₁.2.2 x)
    (bnEval_bnGenTau_zpow_eq n a₂ e₂ ha₂.1 ha₂.2.1 ha₂.2.2 _)
    (bnEval_bnGenTau_zpow_eq n a₃ e₃ ha₃.1 ha₃.2.1 ha₃.2.2 _)

private lemma eq_mul_four_of_tauAct {n m₁ m₂ a₁ a₂ a₃ a₄ : ℕ} {r₁ r₂ e₁ e₂ e₃ e₄ : ℤ}
    (hm₁ : m₁ ≤ n ∧ -(m₁ : ℤ) ≤ r₁ ∧ r₁ ≤ m₁) (hm₂ : m₂ ≤ n ∧ -(m₂ : ℤ) ≤ r₂ ∧ r₂ ≤ m₂)
    (ha₁ : a₁ ≤ n ∧ -(a₁ : ℤ) ≤ e₁ ∧ e₁ ≤ a₁) (ha₂ : a₂ ≤ n ∧ -(a₂ : ℤ) ≤ e₂ ∧ e₂ ≤ a₂)
    (ha₃ : a₃ ≤ n ∧ -(a₃ : ℤ) ≤ e₃ ∧ e₃ ≤ a₃) (ha₄ : a₄ ≤ n ∧ -(a₄ : ℤ) ≤ e₄ ∧ e₄ ≤ a₄)
    (heq : ∀ x y₁ y₂ x₁ x₂ x₃ x₄ : ℤ, 1 ≤ x → x ≤ n →
      y₁ = tauAct m₁ r₁ x → y₂ = tauAct m₂ r₂ y₁ →
      x₁ = tauAct a₁ e₁ x → x₂ = tauAct a₂ e₂ x₁ →
      x₃ = tauAct a₃ e₃ x₂ → x₄ = tauAct a₄ e₄ x₃ → y₂ = x₄) :
    bnGenTau n m₁ ^ r₁ * bnGenTau n m₂ ^ r₂ =
      bnGenTau n a₁ ^ e₁ * bnGenTau n a₂ ^ e₂ * bnGenTau n a₃ ^ e₃ * bnGenTau n a₄ ^ e₄ := by
  rw [eq_iff_forall_bnEval]; intro x hx1 hxn; simp only [bnEval_mul]
  exact heq x _ _ _ _ _ _ hx1 hxn
    (bnEval_bnGenTau_zpow_eq n m₁ r₁ hm₁.1 hm₁.2.1 hm₁.2.2 x)
    (bnEval_bnGenTau_zpow_eq n m₂ r₂ hm₂.1 hm₂.2.1 hm₂.2.2 _)
    (bnEval_bnGenTau_zpow_eq n a₁ e₁ ha₁.1 ha₁.2.1 ha₁.2.2 x)
    (bnEval_bnGenTau_zpow_eq n a₂ e₂ ha₂.1 ha₂.2.1 ha₂.2.2 _)
    (bnEval_bnGenTau_zpow_eq n a₃ e₃ ha₃.1 ha₃.2.1 ha₃.2.2 _)
    (bnEval_bnGenTau_zpow_eq n a₄ e₄ ha₄.1 ha₄.2.1 ha₄.2.2 _)

/-- Positive-exponent exchange law (`0 < r_p < p`, `p ≤ q - r_q`):
`τ_q^{r_q} · τ_p^{r_p} = τ_{r_q}^{-r_q} · τ_{r_q + r_p}^{r_q} · τ_{p + r_q}^{r_p} · τ_q^{r_q}`. -/
theorem bnGenTau_exchange_pos_of_le_sub {n p q rq : ℕ} {rp : ℤ} (hp₁ : 1 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hrq₁ : 1 ≤ rq) (hrq : rq < q) (hrp₀ : 0 < rp) (hrp : rp < p)
    (hcase : p ≤ q - rq) :
    bnGenTau n q ^ (rq : ℤ) * bnGenTau n p ^ rp =
      bnGenTau n rq ^ (-(rq : ℤ)) * bnGenTau n (rq + rp.toNat) ^ (rq : ℤ) *
        bnGenTau n (p + rq) ^ rp * bnGenTau n q ^ (rq : ℤ) := by
  have hrp_cast : ((rp.toNat : ℕ) : ℤ) = rp := Int.toNat_of_nonneg (by omega)
  refine eq_mul_four_of_tauAct (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    fun x y₁ y₂ x₁ x₂ x₃ x₄ hx1 hxn hy₁ hy₂ hx₁ hx₂ hx₃ hx₄ ↦ ?_
  rw [tauAct_of_nonneg (by omega)] at hy₁
  rw [tauAct_of_nonneg (by omega)] at hy₂
  rw [tauAct_of_add_eq_zero (by omega) (by omega)] at hx₁
  rw [tauAct_of_nonneg (by omega)] at hx₂
  rw [tauAct_of_nonneg (by omega)] at hx₃
  rw [tauAct_of_nonneg (by omega)] at hx₄
  (dsimp only [tauActNonneg] at hy₁; split_ifs at hy₁ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hy₂; split_ifs at hy₂ <;> try omega) <;>
    (dsimp only [tauActNegSelf] at hx₁; split_ifs at hx₁ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₂; split_ifs at hx₂ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₃; split_ifs at hx₃ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₄; split_ifs at hx₄ <;> omega)

/-- Positive-exponent exchange law (`0 < r_p < p`, `r_p ≤ q - r_q ≤ p`):
`τ_q^{r_q} · τ_p^{r_p} = τ_{r_q}^{p - q} · τ_{r_q + r_p}^{q - p} · τ_q^{r_q + r_p}`. -/
theorem bnGenTau_exchange_pos_of_between {n p q rq : ℕ} {rp : ℤ} (hp₁ : 1 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hrq₁ : 1 ≤ rq) (hrq : rq < q) (hrp₀ : 0 < rp) (hrp : rp < p)
    (hlo : rp ≤ (q : ℤ) - rq) (hhi : q - rq ≤ p) :
    bnGenTau n q ^ (rq : ℤ) * bnGenTau n p ^ rp =
      bnGenTau n rq ^ ((p : ℤ) - q) * bnGenTau n (rq + rp.toNat) ^ ((q : ℤ) - p) *
        bnGenTau n q ^ ((rq : ℤ) + rp) := by
  have hrp_cast : ((rp.toNat : ℕ) : ℤ) = rp := Int.toNat_of_nonneg (by omega)
  refine eq_mul_three_of_tauAct (by omega) (by omega) (by omega) (by omega) (by omega)
    fun x y₁ y₂ x₁ x₂ x₃ hx1 hxn hy₁ hy₂ hx₁ hx₂ hx₃ ↦ ?_
  rw [tauAct_of_nonneg (by omega)] at hy₁
  rw [tauAct_of_nonneg (by omega)] at hy₂
  rw [tauAct_of_nonpos (by omega) (by omega)] at hx₁
  rw [tauAct_of_nonneg (by omega)] at hx₂
  rw [tauAct_of_nonneg (by omega)] at hx₃
  (dsimp only [tauActNonneg] at hy₁; split_ifs at hy₁ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hy₂; split_ifs at hy₂ <;> try omega) <;>
    (dsimp only [tauActNeg] at hx₁; split_ifs at hx₁ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₂; split_ifs at hx₂ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₃; split_ifs at hx₃ <;> omega)

/-- Positive-exponent exchange law (`0 < r_p < p`, `q - r_q ≤ r_p`):
`τ_q^{r_q} · τ_p^{r_p} = τ_{p + r_q - q}^{r_q + r_p - q} · τ_{r_q}^{p - r_p - r_q} ·
τ_q^{r_q + r_p - p - q}`. -/
theorem bnGenTau_exchange_pos_of_sub_le {n p q rq : ℕ} {rp : ℤ} (hp₁ : 1 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hrq₁ : 1 ≤ rq) (hrq : rq < q) (hrp₀ : 0 < rp) (hrp : rp < p)
    (hcase : (q : ℤ) - rq ≤ rp) :
    bnGenTau n q ^ (rq : ℤ) * bnGenTau n p ^ rp =
      bnGenTau n (p + rq - q) ^ ((rq : ℤ) + rp - q) *
        bnGenTau n rq ^ ((p : ℤ) - rp - rq) *
        bnGenTau n q ^ ((rq : ℤ) + rp - p - q) := by
  refine eq_mul_three_of_tauAct (by omega) (by omega) (by omega) (by omega) (by omega)
    fun x y₁ y₂ x₁ x₂ x₃ hx1 hxn hy₁ hy₂ hx₁ hx₂ hx₃ ↦ ?_
  rw [tauAct_of_nonneg (by omega)] at hy₁
  rw [tauAct_of_nonneg (by omega)] at hy₂
  rw [tauAct_of_nonneg (by omega)] at hx₁
  rw [tauAct_of_nonpos (by omega) (by omega)] at hx₂
  rw [tauAct_of_nonpos (by omega) (by omega)] at hx₃
  (dsimp only [tauActNonneg] at hy₁; split_ifs at hy₁ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hy₂; split_ifs at hy₂ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₁; split_ifs at hx₁ <;> try omega) <;>
    (dsimp only [tauActNeg] at hx₂; split_ifs at hx₂ <;> try omega) <;>
    (dsimp only [tauActNeg] at hx₃; split_ifs at hx₃ <;> omega)

/-- Half-turn exchange law (`r_p = -p`, `p ≤ q - r_q`):
`τ_q^{r_q} · τ_p^{-p} = τ_{r_q}^{-r_q} · τ_{p + r_q}^{-p - r_q} · τ_q^{r_q}`. -/
theorem bnGenTau_exchange_neg_self_of_le_sub {n p q rq : ℕ} (hp₁ : 1 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hrq₁ : 1 ≤ rq) (hrq : rq < q) (hcase : p ≤ q - rq) :
    bnGenTau n q ^ (rq : ℤ) * bnGenTau n p ^ (-(p : ℤ)) =
      bnGenTau n rq ^ (-(rq : ℤ)) * bnGenTau n (p + rq) ^ (-(p : ℤ) - rq) *
        bnGenTau n q ^ (rq : ℤ) := by
  refine eq_mul_three_of_tauAct (by omega) (by omega) (by omega) (by omega) (by omega)
    fun x y₁ y₂ x₁ x₂ x₃ hx1 hxn hy₁ hy₂ hx₁ hx₂ hx₃ ↦ ?_
  rw [tauAct_of_nonneg (by omega)] at hy₁
  rw [tauAct_of_add_eq_zero (by omega) (by omega)] at hy₂
  rw [tauAct_of_add_eq_zero (by omega) (by omega)] at hx₁
  rw [tauAct_of_add_eq_zero (by omega) (by omega)] at hx₂
  rw [tauAct_of_nonneg (by omega)] at hx₃
  (dsimp only [tauActNonneg] at hy₁; split_ifs at hy₁ <;> try omega) <;>
    (dsimp only [tauActNegSelf] at hy₂; split_ifs at hy₂ <;> try omega) <;>
    (dsimp only [tauActNegSelf] at hx₁; split_ifs at hx₁ <;> try omega) <;>
    (dsimp only [tauActNegSelf] at hx₂; split_ifs at hx₂ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₃; split_ifs at hx₃ <;> omega)

/-- Half-turn exchange law (`r_p = -p`, `q - r_q < p`):
`τ_q^{r_q} · τ_p^{-p} = τ_{p + r_q - q}^{-p - r_q + q} · τ_{r_q}^{-r_q} · τ_q^{r_q - q}`. -/
theorem bnGenTau_exchange_neg_self_of_sub_lt {n p q rq : ℕ} (hp₁ : 1 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hrq₁ : 1 ≤ rq) (hrq : rq < q) (hcase : q - rq < p) :
    bnGenTau n q ^ (rq : ℤ) * bnGenTau n p ^ (-(p : ℤ)) =
      bnGenTau n (p + rq - q) ^ (-(p : ℤ) - rq + q) * bnGenTau n rq ^ (-(rq : ℤ)) *
        bnGenTau n q ^ ((rq : ℤ) - q) := by
  refine eq_mul_three_of_tauAct (by omega) (by omega) (by omega) (by omega) (by omega)
    fun x y₁ y₂ x₁ x₂ x₃ hx1 hxn hy₁ hy₂ hx₁ hx₂ hx₃ ↦ ?_
  rw [tauAct_of_nonneg (by omega)] at hy₁
  rw [tauAct_of_add_eq_zero (by omega) (by omega)] at hy₂
  rw [tauAct_of_add_eq_zero (by omega) (by omega)] at hx₁
  rw [tauAct_of_add_eq_zero (by omega) (by omega)] at hx₂
  rw [tauAct_of_nonpos (by omega) (by omega)] at hx₃
  (dsimp only [tauActNonneg] at hy₁; split_ifs at hy₁ <;> try omega) <;>
    (dsimp only [tauActNegSelf] at hy₂; split_ifs at hy₂ <;> try omega) <;>
    (dsimp only [tauActNegSelf] at hx₁; split_ifs at hx₁ <;> try omega) <;>
    (dsimp only [tauActNegSelf] at hx₂; split_ifs at hx₂ <;> try omega) <;>
    (dsimp only [tauActNeg] at hx₃; split_ifs at hx₃ <;> omega)

/-- Negative-exponent exchange law (`-p < r_p < 0`, `p ≤ q - r_q`):
`τ_q^{r_q} · τ_p^{r_p} = τ_{r_q + r_p + p}^{r_q} · τ_{p + r_q}^{r_p - r_q} · τ_q^{r_q}`. -/
theorem bnGenTau_exchange_neg_of_le_sub {n p q rq : ℕ} {rp : ℤ} (hp₁ : 1 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hrq₁ : 1 ≤ rq) (hrq : rq < q) (hrp₀ : -(p : ℤ) < rp) (hrp : rp < 0)
    (hcase : p ≤ q - rq) :
    bnGenTau n q ^ (rq : ℤ) * bnGenTau n p ^ rp =
      bnGenTau n ((rq : ℤ) + rp + p).toNat ^ (rq : ℤ) * bnGenTau n (p + rq) ^ (rp - rq) *
        bnGenTau n q ^ (rq : ℤ) := by
  have hm_cast : ((((rq : ℤ) + rp + p).toNat : ℕ) : ℤ) = (rq : ℤ) + rp + p :=
    Int.toNat_of_nonneg (by omega)
  refine eq_mul_three_of_tauAct (by omega) (by omega) (by omega) (by omega) (by omega)
    fun x y₁ y₂ x₁ x₂ x₃ hx1 hxn hy₁ hy₂ hx₁ hx₂ hx₃ ↦ ?_
  rw [tauAct_of_nonneg (by omega)] at hy₁
  rw [tauAct_of_nonpos (by omega) (by omega)] at hy₂
  rw [tauAct_of_nonneg (by omega)] at hx₁
  rw [tauAct_of_nonpos (by omega) (by omega)] at hx₂
  rw [tauAct_of_nonneg (by omega)] at hx₃
  (dsimp only [tauActNonneg] at hy₁; split_ifs at hy₁ <;> try omega) <;>
    (dsimp only [tauActNeg] at hy₂; split_ifs at hy₂ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₁; split_ifs at hx₁ <;> try omega) <;>
    (dsimp only [tauActNeg] at hx₂; split_ifs at hx₂ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₃; split_ifs at hx₃ <;> omega)

/-- Negative-exponent exchange law (`-p < r_p < 0`, `r_p + p ≤ q - r_q ≤ p`):
`τ_q^{r_q} · τ_p^{r_p} = τ_{p + r_q - q}^{-p - r_q + q} · τ_{r_q}^{p + r_q - q} ·
τ_{r_q + r_p + p}^{q - p} · τ_q^{p + r_p - q + r_q}`. -/
theorem bnGenTau_exchange_neg_of_between {n p q rq : ℕ} {rp : ℤ} (hp₁ : 1 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hrq₁ : 1 ≤ rq) (hrq : rq < q) (hrp₀ : -(p : ℤ) < rp) (hrp : rp < 0)
    (hlo : rp + p ≤ (q : ℤ) - rq) (hhi : q - rq ≤ p) :
    bnGenTau n q ^ (rq : ℤ) * bnGenTau n p ^ rp =
      bnGenTau n (p + rq - q) ^ (-(p : ℤ) - rq + q) *
        bnGenTau n rq ^ ((p : ℤ) + rq - q) *
        bnGenTau n ((rq : ℤ) + rp + p).toNat ^ ((q : ℤ) - p) *
        bnGenTau n q ^ ((p : ℤ) + rp - q + rq) := by
  have hm_cast : ((((rq : ℤ) + rp + p).toNat : ℕ) : ℤ) = (rq : ℤ) + rp + p :=
    Int.toNat_of_nonneg (by omega)
  refine eq_mul_four_of_tauAct (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    fun x y₁ y₂ x₁ x₂ x₃ x₄ hx1 hxn hy₁ hy₂ hx₁ hx₂ hx₃ hx₄ ↦ ?_
  rw [tauAct_of_nonneg (by omega)] at hy₁
  rw [tauAct_of_nonpos (by omega) (by omega)] at hy₂
  rw [tauAct_of_add_eq_zero (by omega) (by omega)] at hx₁
  rw [tauAct_of_nonneg (by omega)] at hx₂
  rw [tauAct_of_nonneg (by omega)] at hx₃
  rw [tauAct_of_nonpos (by omega) (by omega)] at hx₄
  (dsimp only [tauActNonneg] at hy₁; split_ifs at hy₁ <;> try omega) <;>
    (dsimp only [tauActNeg] at hy₂; split_ifs at hy₂ <;> try omega) <;>
    (dsimp only [tauActNegSelf] at hx₁; split_ifs at hx₁ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₂; split_ifs at hx₂ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₃; split_ifs at hx₃ <;> try omega) <;>
    (dsimp only [tauActNeg] at hx₄; split_ifs at hx₄ <;> omega)

/-- Negative-exponent exchange law (`-p < r_p < 0`, `q - r_q ≤ r_p + p`):
`τ_q^{r_q} · τ_p^{r_p} = τ_{p + r_q - q}^{r_p} · τ_{r_q}^{-r_p} · τ_q^{r_q + r_p}`. -/
theorem bnGenTau_exchange_neg_of_sub_le {n p q rq : ℕ} {rp : ℤ} (hp₁ : 1 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hrq₁ : 1 ≤ rq) (hrq : rq < q) (hrp₀ : -(p : ℤ) < rp) (hrp : rp < 0)
    (hcase : (q : ℤ) - rq ≤ rp + p) :
    bnGenTau n q ^ (rq : ℤ) * bnGenTau n p ^ rp =
      bnGenTau n (p + rq - q) ^ rp * bnGenTau n rq ^ (-rp) * bnGenTau n q ^ ((rq : ℤ) + rp) := by
  refine eq_mul_three_of_tauAct (by omega) (by omega) (by omega) (by omega) (by omega)
    fun x y₁ y₂ x₁ x₂ x₃ hx1 hxn hy₁ hy₂ hx₁ hx₂ hx₃ ↦ ?_
  rw [tauAct_of_nonneg (by omega)] at hy₁
  rw [tauAct_of_nonpos (by omega) (by omega)] at hy₂
  rw [tauAct_of_nonpos (by omega) (by omega)] at hx₁
  rw [tauAct_of_nonneg (by omega)] at hx₂
  rw [tauAct_of_nonneg (by omega)] at hx₃
  (dsimp only [tauActNonneg] at hy₁; split_ifs at hy₁ <;> try omega) <;>
    (dsimp only [tauActNeg] at hy₂; split_ifs at hy₂ <;> try omega) <;>
    (dsimp only [tauActNeg] at hx₁; split_ifs at hx₁ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₂; split_ifs at hx₂ <;> try omega) <;>
    (dsimp only [tauActNonneg] at hx₃; split_ifs at hx₃ <;> omega)

/-- Unified eight-subcase exchange law rewriting `τ_q^{r_q} · τ_p^{r_p}` (`1 ≤ p < q ≤ n`,
`1 ≤ r_q < q`, `-p ≤ r_p < p`, `r_p ≠ 0`). -/
theorem bnGenTau_exchange {n p q rq : ℕ} {rp : ℤ} (hp₁ : 1 ≤ p) (hpq : p < q) (hqn : q ≤ n)
    (hrq₁ : 1 ≤ rq) (hrq : rq < q) (hrp_lo : -(p : ℤ) ≤ rp) (hrp_hi : rp < p) (hrp_ne : rp ≠ 0) :
    bnGenTau n q ^ (rq : ℤ) * bnGenTau n p ^ rp =
      if 0 < rp then
        if p ≤ q - rq then
          bnGenTau n rq ^ (-(rq : ℤ)) * bnGenTau n (rq + rp.toNat) ^ (rq : ℤ) *
            bnGenTau n (p + rq) ^ rp * bnGenTau n q ^ (rq : ℤ)
        else if rp ≤ (q : ℤ) - rq then
          bnGenTau n rq ^ ((p : ℤ) - q) * bnGenTau n (rq + rp.toNat) ^ ((q : ℤ) - p) *
            bnGenTau n q ^ ((rq : ℤ) + rp)
        else
          bnGenTau n (p + rq - q) ^ ((rq : ℤ) + rp - q) *
            bnGenTau n rq ^ ((p : ℤ) - rp - rq) * bnGenTau n q ^ ((rq : ℤ) + rp - p - q)
      else if rp = -(p : ℤ) then
        if p ≤ q - rq then
          bnGenTau n rq ^ (-(rq : ℤ)) * bnGenTau n (p + rq) ^ (-(p : ℤ) - rq) *
            bnGenTau n q ^ (rq : ℤ)
        else
          bnGenTau n (p + rq - q) ^ (-(p : ℤ) - rq + q) * bnGenTau n rq ^ (-(rq : ℤ)) *
            bnGenTau n q ^ ((rq : ℤ) - q)
      else
        if p ≤ q - rq then
          bnGenTau n ((rq : ℤ) + rp + p).toNat ^ (rq : ℤ) * bnGenTau n (p + rq) ^ (rp - rq) *
            bnGenTau n q ^ (rq : ℤ)
        else if rp + p ≤ (q : ℤ) - rq then
          bnGenTau n (p + rq - q) ^ (-(p : ℤ) - rq + q) *
            bnGenTau n rq ^ ((p : ℤ) + rq - q) *
            bnGenTau n ((rq : ℤ) + rp + p).toNat ^ ((q : ℤ) - p) *
            bnGenTau n q ^ ((p : ℤ) + rp - q + rq)
        else
          bnGenTau n (p + rq - q) ^ rp * bnGenTau n rq ^ (-rp) *
            bnGenTau n q ^ ((rq : ℤ) + rp) := by
  split_ifs with hpos h1 h2 hneg h3 h4 h5
  · exact bnGenTau_exchange_pos_of_le_sub hp₁ hpq hqn hrq₁ hrq hpos hrp_hi h1
  · exact bnGenTau_exchange_pos_of_between hp₁ hpq hqn hrq₁ hrq hpos hrp_hi h2 (by omega)
  · exact bnGenTau_exchange_pos_of_sub_le hp₁ hpq hqn hrq₁ hrq hpos hrp_hi (by omega)
  · rw [hneg]; exact bnGenTau_exchange_neg_self_of_le_sub hp₁ hpq hqn hrq₁ hrq h3
  · rw [hneg]; exact bnGenTau_exchange_neg_self_of_sub_lt hp₁ hpq hqn hrq₁ hrq (by omega)
  · exact bnGenTau_exchange_neg_of_le_sub hp₁ hpq hqn hrq₁ hrq (by omega) (by omega) h4
  · exact bnGenTau_exchange_neg_of_between hp₁ hpq hqn hrq₁ hrq (by omega) (by omega) h5 (by omega)
  · exact bnGenTau_exchange_neg_of_sub_le hp₁ hpq hqn hrq₁ hrq (by omega) (by omega) (by omega)

end Papers.arxiv_2205_00596
