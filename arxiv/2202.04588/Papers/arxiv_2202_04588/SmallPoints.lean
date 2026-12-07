module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakić,
   "Super-regular Steiner 2-designs", arXiv:2202.04588, https://arxiv.org/abs/2202.04588.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceMatrixExt
public import PaperLib.Combinatorics.BlockDesign.PartialSpreadDF
public import PaperLib.Combinatorics.BlockDesign.StrongDifferenceFamily
public import PaperLib.NumberTheory.ExponentialSum.CyclotomicCoset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2202_04588.Defs
public import Papers.arxiv_2202_04588.DifferenceFamilies
public import Papers.arxiv_2202_04588.StrongDifferenceLifting
public import Papers.arxiv_2202_04588.Cyclotomy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Quantitative Point-Count Bounds for `k = 15` (`arXiv:2202.04588v2`, Section 9)

Formalizes Section 9 ("A huge number of points") of Marco Buratti and Anamari Nakić,
*"Super-regular Steiner 2-designs"* (`arXiv:2202.04588v2`), under standard Lean axioms, analyzing
three successive constructions of super-regular Steiner `2-(v, 15, 1)` designs:

1. **Case 1 (Main construction at `k = 15`)**: Composing the replicated Paley-plus-full-field
   additive `(ZMod 5, 15, 126)`-SDF with the zero-sum `15`-tuple difference matrix over `ZMod 3`
   gives an additive `(ZMod 5 × ZMod 3, 15, 14 * 3^15)`-SDF (`case1MainSDF`), yielding a
   super-regular `2-(3 * 5^9565939, 15, 1)` design (`thm_smallPoints_case1_main_15`).
2. **Case 2 (`sigmaPrime` via Lemma 7.4)**: Exhibiting the explicit three-block additive
   `(ZMod 15, 15, 42)`-SDF `sigmaPrime` (`ex_sigmaPrime_isAdditiveSDF`) reduces the cyclotomic
   threshold to `i = 31` (`6 * 31 = 186`), yielding a super-regular `2-(3 * 5^187, 15, 1)` design
   (`thm_smallPoints_case2_sigmaPrime_15`).
3. **Case 3 (Symmetric cyclotomic lifting of `sigmaPrime`)**: Exploiting the `{0} ∪ 2 • A_h`
   structure of `sigmaPrime` produces an additive `(ZMod 15 × F, ZMod 15 × {0}, 15, 1)`-DF
   whenever `|F| ≡ 1 [MOD 42]` and `13^2 * 21^26 < |F|`
   (`thm_smallPoints_case3_symmSDF_relativeDF`), yielding a super-regular `2-(3 * 5^55, 15, 1)`
   design (`thm_smallPoints_case3_fivePow54`).

## Main declarations

- `sigmaPrimeBaseTuple`, `sigmaPrimeBlocks`, `sigmaPrime`, `ex_sigmaPrime_isAdditiveSDF`:
  the explicit `(ZMod 15, 15, 42)` additive strong difference family `Σ'`.
- `case1PaleySDF`, `case1MainSDF`, `case1MainSDF_isAdditiveSDF`, `case1_exp_eq`,
  `case1_orderOf_five`, `case1_ordProj_two_eq`, `case1_modEq_two_mul_lam1`, `case1_ineq`,
  `thm_smallPoints_case1_main_15`: Case 1 arithmetic and `2-(3 * 5^9565939, 15, 1)` design.
- `case2_orderOf_five`, `case2_ordProj_two_eq`, `case2_pow_modEq_of_odd`, `case2_ineq_thirtyOne`,
  `case2_ineq_le_of_odd_lt`, `case2_thirtyOne_min_odd`, `thm_smallPoints_case2_sigmaPrime_15`:
  Case 2 arithmetic, minimality of `i = 31`, and `2-(3 * 5^187, 15, 1)` design.
- `sigmaPrimeLiftPt`, `sigmaPrimeLiftBlock`, `thm_smallPoints_case3_symmSDF_relativeDF`,
  `case3_ineq_fivePow54`, `case3_ineq_fivePow48_lt`, `case3_fivePow54_modEq`,
  `thm_smallPoints_case3_fivePow54`: Case 3 symmetric cyclotomic lifting of `sigmaPrime`,
  exponent thresholds, and `2-(3 * 5^55, 15, 1)` design.

## Source correspondence

- `main.tex` (`arXiv:2202.04588v2`):
  - Section 9 (`L1296-L1363`): Case 1 (`L1304-L1316`), Case 2 (`L1318-L1334`), Case 3
    (`L1335-L1362`).

## Formalization Notes

- In Section 9 Case 3 (`main.tex` `L1354-L1359`), the preprint asserts that Lemma `\ref{BP}`
  guarantees the symmetric lifting whenever `q > 6^2 * 21^12` (which yields `q = 5^30` and
  `v = 3 * 5^31`). Because choosing the seventh coordinate `ℓ_{h,6}` in each block imposes
  `1 + 2 * 6 = 13` shifted cyclotomic constraints (`ℓ_{h,6} - 0`, `ℓ_{h,6} - ℓ_{h,j}`, and
  `ℓ_{h,6} + ℓ_{h,j}` for `j < 6`), Lemma `\ref{BP}` applies for `q > 13^2 * 21^26`, giving
  `q = 5^54` and `v = 3 * 5^55` (`5^48 < 13^2 * 21^26 < 5^54`).
-/

public section

namespace Papers.arxiv_2202_04588

section SigmaPrimeSDF

/-- The three `7`-element base tuples in `ZMod 15` supporting the `(15, 15, 42)`-SDF `Σ'`:
`{1, 2, 3, 7, 9, 11, 12}`, `{1, 3, 4, 5, 7, 12, 13}`, and `{1, 5, 8, 10, 11, 12, 13}`. -/
def sigmaPrimeBaseTuple (h : Fin 3) (j : Fin 7) : ZMod 15 :=
  match h, j with
  | 0, 0 => 1 | 0, 1 => 2  | 0, 2 => 3  | 0, 3 => 7  | 0, 4 => 9  | 0, 5 => 11 | 0, 6 => 12
  | 1, 0 => 1 | 1, 1 => 3  | 1, 2 => 4  | 1, 3 => 5  | 1, 4 => 7  | 1, 5 => 12 | 1, 6 => 13
  | 2, 0 => 1 | 2, 1 => 5  | 2, 2 => 8  | 2, 3 => 10 | 2, 4 => 11 | 2, 5 => 12 | 2, 6 => 13

/-- Definitional unfolding of `sigmaPrimeBaseTuple`. -/
lemma sigmaPrimeBaseTuple_def (h : Fin 3) (j : Fin 7) :
    sigmaPrimeBaseTuple h j =
      match h, j with
      | 0, 0 => 1 | 0, 1 => 2  | 0, 2 => 3  | 0, 3 => 7  | 0, 4 => 9  | 0, 5 => 11 | 0, 6 => 12
      | 1, 0 => 1 | 1, 1 => 3  | 1, 2 => 4  | 1, 3 => 5  | 1, 4 => 7  | 1, 5 => 12 | 1, 6 => 13
      | 2, 0 => 1 | 2, 1 => 5  | 2, 2 => 8  | 2, 3 => 10 | 2, 4 => 11 | 2, 5 => 12 | 2, 6 => 13 :=
  by rfl

/-- Every entry of `sigmaPrimeBaseTuple` is nonzero in `ZMod 15`. -/
lemma sigmaPrimeBaseTuple_ne_zero (h : Fin 3) (j : Fin 7) : sigmaPrimeBaseTuple h j ≠ 0 := by
  fin_cases h <;> fin_cases j <;> decide

/-- Each block support `sigmaPrimeBaseTuple h : Fin 7 → ZMod 15` is injective. -/
lemma sigmaPrimeBaseTuple_injective (h : Fin 3) :
    Function.Injective (sigmaPrimeBaseTuple h) := by
  intro j₁ j₂ hj
  fin_cases h <;> fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd hj (by decide)

/-- The three `15`-multisets `B, B', B''` in `ZMod 15` forming `Σ'` (`main.tex` L1321–1323). -/
def sigmaPrimeBlocks : Fin 3 → Multiset (ZMod 15)
  | 0 => ({0} : Multiset (ZMod 15)) + 2 • ({1, 2, 3, 7, 9, 11, 12} : Multiset (ZMod 15))
  | 1 => ({0} : Multiset (ZMod 15)) + 2 • ({1, 3, 4, 5, 7, 12, 13} : Multiset (ZMod 15))
  | 2 => ({0} : Multiset (ZMod 15)) + 2 • ({1, 5, 8, 10, 11, 12, 13} : Multiset (ZMod 15))

/-- Definitional unfolding of `sigmaPrimeBlocks`. -/
lemma sigmaPrimeBlocks_def (h : Fin 3) :
    sigmaPrimeBlocks h =
      match h with
      | 0 => ({0} : Multiset (ZMod 15)) + 2 • ({1, 2, 3, 7, 9, 11, 12} : Multiset (ZMod 15))
      | 1 => ({0} : Multiset (ZMod 15)) + 2 • ({1, 3, 4, 5, 7, 12, 13} : Multiset (ZMod 15))
      | 2 => ({0} : Multiset (ZMod 15)) + 2 • ({1, 5, 8, 10, 11, 12, 13} : Multiset (ZMod 15)) :=
  by cases h using Fin.cases with | zero => rfl | succ i => fin_cases i <;> rfl

/-- Evaluation of `sigmaPrimeBlocks 0`. -/
@[simp]
lemma sigmaPrimeBlocks_zero :
    sigmaPrimeBlocks 0 =
      ({0} : Multiset (ZMod 15)) + 2 • ({1, 2, 3, 7, 9, 11, 12} : Multiset (ZMod 15)) := by rfl

/-- Evaluation of `sigmaPrimeBlocks 1`. -/
@[simp]
lemma sigmaPrimeBlocks_one :
    sigmaPrimeBlocks 1 =
      ({0} : Multiset (ZMod 15)) + 2 • ({1, 3, 4, 5, 7, 12, 13} : Multiset (ZMod 15)) := by rfl

/-- Evaluation of `sigmaPrimeBlocks 2`. -/
@[simp]
lemma sigmaPrimeBlocks_two :
    sigmaPrimeBlocks 2 =
      ({0} : Multiset (ZMod 15)) + 2 • ({1, 5, 8, 10, 11, 12, 13} : Multiset (ZMod 15)) := by rfl

/-- Expression of `sigmaPrimeBlocks h` via `sigmaPrimeBaseTuple h`. -/
lemma sigmaPrimeBlocks_eq_map_baseTuple (h : Fin 3) :
    sigmaPrimeBlocks h =
      ({0} : Multiset (ZMod 15)) +
        2 • ((Finset.univ : Finset (Fin 7)).val.map (sigmaPrimeBaseTuple h)) := by
  fin_cases h <;> decide

/-- Every block of `sigmaPrime` has cardinality `15`. -/
lemma card_sigmaPrimeBlocks (h : Fin 3) : (sigmaPrimeBlocks h).card = 15 := by
  fin_cases h <;> decide

/-- Every block of `sigmaPrime` sums to `0` in `ZMod 15`. -/
lemma sum_sigmaPrimeBlocks (h : Fin 3) : (sigmaPrimeBlocks h).sum = 0 := by
  fin_cases h <;> decide

/-- The additive `(ZMod 15, 15, 42)` strong difference family `Σ' = {B, B', B''}`. -/
def sigmaPrime : Multiset (Multiset (ZMod 15)) :=
  {sigmaPrimeBlocks 0, sigmaPrimeBlocks 1, sigmaPrimeBlocks 2}

/-- Definitional unfolding of `sigmaPrime`. -/
lemma sigmaPrime_def :
    sigmaPrime = ({sigmaPrimeBlocks 0, sigmaPrimeBlocks 1, sigmaPrimeBlocks 2} :
      Multiset (Multiset (ZMod 15))) := by rfl

/-- Representation of `sigmaPrime` as the image of `Finset.univ : Finset (Fin 3)`. -/
lemma sigmaPrime_eq_map :
    sigmaPrime = (Finset.univ : Finset (Fin 3)).val.map sigmaPrimeBlocks := by
  decide

/-- Cardinality of `sigmaPrime`. -/
@[simp]
lemma card_sigmaPrime : sigmaPrime.card = 3 := by
  decide

private def spBlockList : Fin 3 → List (ZMod 15)
  | 0 => [0, 1, 1, 2, 2, 3, 3, 7, 7, 9, 9, 11, 11, 12, 12]
  | 1 => [0, 1, 1, 3, 3, 4, 4, 5, 5, 7, 7, 12, 12, 13, 13]
  | 2 => [0, 1, 1, 5, 5, 8, 8, 10, 10, 11, 11, 12, 12, 13, 13]

private lemma sigmaPrimeBlocks_eq_coe (h : Fin 3) :
    sigmaPrimeBlocks h = (spBlockList h : Multiset (ZMod 15)) := by
  fin_cases h <;> decide

private def listDiffCount (l : List (ZMod 15)) (x : ZMod 15) : ℕ :=
  if x = 0 then (l.dedup.map fun y ↦ l.count y * (l.count y - 1)).sum
  else (l.dedup.map fun y ↦ l.count (x + y) * l.count y).sum

private lemma count_diffMultiset_coe (l : List (ZMod 15)) (x : ZMod 15) :
    ((l : Multiset (ZMod 15)).diffMultiset).count x = listDiffCount l x := by
  have hval : ((l : Multiset (ZMod 15)).toFinset.val) = (l.dedup : Multiset (ZMod 15)) := by
    refine (Multiset.Nodup.ext (l : Multiset (ZMod 15)).toFinset.nodup
      (Multiset.coe_nodup.mpr l.nodup_dedup)).mpr fun y ↦ ?_
    simp [List.mem_dedup]
  dsimp only [listDiffCount]
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left rfl, Multiset.count_diffMultiset_zero, Finset.sum_eq_multiset_sum]
    change ((l : Multiset (ZMod 15)).toFinset.val.map fun y ↦
      (l : Multiset (ZMod 15)).count y * ((l : Multiset (ZMod 15)).count y - 1)).sum = _
    rw [hval]
    simp [Multiset.coe_count]
  · rw [ite_eq_right hx, Multiset.count_diffMultiset_of_ne_eq_sum _ hx, Finset.sum_eq_multiset_sum]
    change ((l : Multiset (ZMod 15)).toFinset.val.map fun y ↦
      (l : Multiset (ZMod 15)).count (x + y) * (l : Multiset (ZMod 15)).count y).sum = _
    rw [hval]
    simp [Multiset.coe_count]

/-- **Section 9 (`main.tex` L1320–1325)**: `sigmaPrime` is an additive `(ZMod 15, 15, 42)`-SDF. -/
theorem ex_sigmaPrime_isAdditiveSDF : sigmaPrime.IsAdditiveSDF 15 42 := by
  rw [Multiset.isAdditiveSDF_iff, Multiset.isStrongDiffFamily_iff]
  refine ⟨⟨by decide, fun B hB ↦ ?_, ?_⟩, fun B hB ↦ ?_⟩
  · rw [sigmaPrime_eq_map, Multiset.mem_map] at hB
    rcases hB with ⟨h, _, rfl⟩
    exact card_sigmaPrimeBlocks h
  · rw [sigmaPrime_def, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.cons_bind, Multiset.cons_bind, Multiset.singleton_bind,
      sigmaPrimeBlocks_eq_coe 0, sigmaPrimeBlocks_eq_coe 1, sigmaPrimeBlocks_eq_coe 2]
    ext x
    rw [Multiset.count_add, Multiset.count_add,
      count_diffMultiset_coe, count_diffMultiset_coe, count_diffMultiset_coe,
      Multiset.count_nsmul]
    fin_cases x <;> decide
  · rw [sigmaPrime_eq_map, Multiset.mem_map] at hB
    rcases hB with ⟨h, _, rfl⟩
    exact sum_sigmaPrimeBlocks h

end SigmaPrimeSDF

section Case1MainConstruction

/-- The replicated Paley-plus-full-field additive `(ZMod 5, 15, 126)`-SDF at `q = 5`, `r = 3`. -/
noncomputable def case1PaleySDF : Multiset (Multiset (ZMod 5)) := by
  classical
  let f5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact
    {3 • ({0} : Multiset (ZMod 5)) +
      (2 * 3) • (FiniteField.quadraticResidues (ZMod 5)).val} +
      (3 - 1) • {3 • (Finset.univ : Finset (ZMod 5)).val}

/-- Definitional unfolding of `case1PaleySDF`. -/
lemma case1PaleySDF_def :
    case1PaleySDF =
      (by
        classical
        let f5 : Fact (Nat.Prime 5) := ⟨by decide⟩
        exact
          {3 • ({0} : Multiset (ZMod 5)) +
            (2 * 3) • (FiniteField.quadraticResidues (ZMod 5)).val} +
            (3 - 1) • {3 • (Finset.univ : Finset (ZMod 5)).val}) := by
  rfl

/-- The composed additive `(ZMod 5 × ZMod 3, 15, 14 * 3^15)`-SDF `Σ ∘ M` from Theorem 8.2 at
`k = 15` (`main.tex` L1306–1308). -/
noncomputable def case1MainSDF : Multiset (Multiset (ZMod 5 × ZMod 3)) :=
  case1PaleySDF.sdfComposeDM (Matrix.zeroSumTuplesDM (ZMod 3) 15)

/-- Definitional unfolding of `case1MainSDF`. -/
lemma case1MainSDF_def :
    case1MainSDF = case1PaleySDF.sdfComposeDM (Matrix.zeroSumTuplesDM (ZMod 3) 15) := by
  rfl

/-- `case1MainSDF` is an additive `(ZMod 5 × ZMod 3, 15, 14 * 3^15)`-SDF. -/
theorem case1MainSDF_isAdditiveSDF : case1MainSDF.IsAdditiveSDF 15 (14 * 3 ^ 15) := by
  classical
  let f5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hFcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hS0 : case1PaleySDF.IsAdditiveSDF 15 (14 * 3 ^ 2) := by
    have h := FiniteField.isAdditiveSDF_paleyReplicatedFamily (F := ZMod 5)
      (by rw [hFcard]; decide) (by rw [hFcard]) (r := 3) (by decide)
    rw [hFcard] at h
    dsimp only at h
    convert h using 2
    rw [case1PaleySDF_def]
    dsimp only
    congr!
  have hM := Matrix.isAdditiveDiffMatrix_zeroSumTuplesDM (H := ZMod 3) (k := 15) (by decide)
  rw [ZMod.card 3] at hM
  have hS0' : case1PaleySDF.IsAdditiveSDF (Fintype.card (Fin 15)) (14 * 3 ^ 2) := by
    rwa [Fintype.card_fin]
  have hcomp := Multiset.isAdditiveSDF_sdfComposeDM hS0' hM (by decide : 0 < 3 ^ (15 - 2))
  rw [Fintype.card_fin] at hcomp
  have hlam : (14 * 3 ^ 2) * 3 ^ (15 - 2) = 14 * 3 ^ 15 := by decide
  rw [hlam] at hcomp
  rwa [case1MainSDF_def]

/-- Number of blocks in `case1MainSDF`: `case1MainSDF.card = 3 ^ 15`. -/
theorem card_case1MainSDF : case1MainSDF.card = 3 ^ 15 := by
  have hmul := case1MainSDF_isAdditiveSDF.isStrongDiffFamily.card_mul_eq
  rw [Fintype.card_prod, ZMod.card 5, ZMod.card 3] at hmul
  have heq : case1MainSDF.card * (15 * (15 - 1)) = 3 ^ 15 * (15 * (15 - 1)) := by
    rw [hmul]
    ring
  exact mul_right_cancel₀ (by decide) heq

/-- Coprimality `Nat.Coprime 5 (14 * 3 ^ 15)`. -/
lemma coprime_five_case1Lam : Nat.Coprime 5 (14 * 3 ^ 15) :=
  Nat.Coprime.mul_right (by decide) ((by decide : Nat.Coprime 5 3).pow_right 15)

/-- Exponent identity `2 * 3 ^ 14 = 9565938`. -/
theorem case1_exp_eq : 2 * 3 ^ 14 = 9565938 := by
  decide

private lemma unitOfCoprime_pow_eq_one {a N e : ℕ} (hcop : Nat.Coprime a N)
    (hmod : a ^ e ≡ 1 [MOD N]) : (ZMod.unitOfCoprime a hcop) ^ e = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
    ← Nat.cast_one]
  exact (ZMod.natCast_eq_natCast_iff (a ^ e) 1 N).mpr hmod

private lemma modEq_one_of_unitOfCoprime_pow_eq_one {a N e : ℕ}
    (hcop : Nat.Coprime a N) (h : (ZMod.unitOfCoprime a hcop) ^ e = 1) : a ^ e ≡ 1 [MOD N] := by
  have hval := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
    ← Nat.cast_one] at hval
  exact (ZMod.natCast_eq_natCast_iff (a ^ e) 1 N).mp hval

private lemma five_pow_two_mul_three_pow_mod (m : ℕ) :
    5 ^ (2 * 3 ^ m) ≡ 1 + 2 * 3 ^ (m + 1) [MOD 3 ^ (m + 2)] := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [← Int.natCast_modEq_iff] at ih ⊢
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ih.symm
    push_cast at hk
    have hpow : (5 : ℤ) ^ (2 * 3 ^ m) = 1 + 2 * 3 ^ (m + 1) + k * 3 ^ (m + 2) := by
      linarith
    have hcube : (5 : ℤ) ^ (2 * 3 ^ (m + 1)) = ((5 : ℤ) ^ (2 * 3 ^ m)) ^ 3 := by
      rw [← pow_mul, show 2 * 3 ^ m * 3 = 2 * 3 ^ (m + 1) by ring]
    have hpush : ((5 ^ (2 * 3 ^ (m + 1)) : ℕ) : ℤ) = (5 : ℤ) ^ (2 * 3 ^ (m + 1)) := by
      push_cast; rfl
    rw [hpush, hcube, hpow]
    refine Int.modEq_iff_dvd.mpr ⟨-(k + 3 ^ m * (2 + 3 * k) ^ 2 +
      3 ^ (2 * m) * (2 + 3 * k) ^ 3), ?_⟩
    push_cast
    ring

private lemma five_pow_three_pow_mod_seven (k : ℕ) (hk : 1 ≤ k) :
    5 ^ (3 ^ k) ≡ 6 [MOD 7] := by
  have h3mod : 3 ^ k ≡ 3 [MOD 6] := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      calc 3 ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ]
        _ ≡ 3 * 3 [MOD 6] := ih.mul_right 3
        _ ≡ 3 [MOD 6] := by decide
  obtain ⟨t, ht⟩ : ∃ t, 3 ^ k = 6 * t + 3 := ⟨3 ^ k / 6, by
    have hmod : 3 ^ k % 6 = 3 := by simpa [Nat.ModEq] using h3mod
    omega⟩
  rw [ht, pow_add, pow_mul]
  have h56 : 5 ^ 6 ≡ 1 [MOD 7] := by decide
  calc (5 ^ 6) ^ t * 5 ^ 3 ≡ 1 ^ t * 5 ^ 3 [MOD 7] := (h56.pow t).mul_right (5 ^ 3)
    _ ≡ 6 [MOD 7] := by rw [one_pow, one_mul]; decide

/-- Order of `5` in `(ZMod (14 * 3 ^ 15))ˣ` is `2 * 3 ^ 14 = 9565938` (`main.tex` L1309). -/
theorem case1_orderOf_five :
    orderOf (ZMod.unitOfCoprime 5 coprime_five_case1Lam : (ZMod (14 * 3 ^ 15))ˣ) =
      2 * 3 ^ 14 := by
  let _ : NeZero (14 * 3 ^ 15) := ⟨by positivity⟩
  set u : (ZMod (14 * 3 ^ 15))ˣ := ZMod.unitOfCoprime 5 coprime_five_case1Lam
  have hmod3 : 5 ^ (2 * 3 ^ 14) ≡ 1 [MOD 3 ^ 15] := by
    have h16 := five_pow_two_mul_three_pow_mod 14
    have h15 := h16.of_dvd (Nat.pow_dvd_pow 3 (by decide : 15 ≤ 16))
    have h2 : 1 + 2 * 3 ^ 15 ≡ 1 [MOD 3 ^ 15] := by
      rw [Nat.ModEq, add_comm, mul_comm 2, Nat.mul_add_mod_self_left]
    exact h15.trans h2
  have hmod7 : 5 ^ (2 * 3 ^ 14) ≡ 1 [MOD 7] := by
    have h6 : 5 ^ 6 ≡ 1 [MOD 7] := by decide
    rw [show 2 * 3 ^ 14 = 6 * 3 ^ 13 by ring, pow_mul]
    have hp := h6.pow (3 ^ 13)
    rwa [one_pow] at hp
  have hmod2 : 5 ^ (2 * 3 ^ 14) ≡ 1 [MOD 2] := by
    have h1 : 5 ≡ 1 [MOD 2] := by decide
    have hp := h1.pow (2 * 3 ^ 14)
    rwa [one_pow] at hp
  have h1 : 1 ≤ 5 ^ (2 * 3 ^ 14) := Nat.one_le_pow (2 * 3 ^ 14) 5 (by decide)
  have hdvd_full : 14 * 3 ^ 15 ∣ 5 ^ (2 * 3 ^ 14) - 1 := by
    have hd2 : 2 ∣ 5 ^ (2 * 3 ^ 14) - 1 := (Nat.modEq_iff_dvd' h1).mp hmod2.symm
    have hd7 : 7 ∣ 5 ^ (2 * 3 ^ 14) - 1 := (Nat.modEq_iff_dvd' h1).mp hmod7.symm
    have hd3 : 3 ^ 15 ∣ 5 ^ (2 * 3 ^ 14) - 1 := (Nat.modEq_iff_dvd' h1).mp hmod3.symm
    have h14 : 14 ∣ 5 ^ (2 * 3 ^ 14) - 1 :=
      (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd hd2 hd7
    have hcop : Nat.Coprime 14 (3 ^ 15) := (by decide : Nat.Coprime 14 3).pow_right 15
    exact hcop.mul_dvd_of_dvd_of_dvd h14 hd3
  have hmod_full : 5 ^ (2 * 3 ^ 14) ≡ 1 [MOD 14 * 3 ^ 15] :=
    ((Nat.modEq_iff_dvd' h1 (n := 14 * 3 ^ 15) (a := 1)
      (b := 5 ^ (2 * 3 ^ 14))).mpr hdvd_full).symm
  have hpow_one : u ^ (2 * 3 ^ 14) = 1 :=
    unitOfCoprime_pow_eq_one coprime_five_case1Lam hmod_full
  have ho_dvd : orderOf u ∣ 2 * 3 ^ 14 := orderOf_dvd_of_pow_eq_one hpow_one
  refine Nat.dvd_antisymm ho_dvd ?_
  by_contra hnot
  have hne : orderOf u ≠ 2 * 3 ^ 14 := fun heq ↦ hnot (heq ▸ dvd_rfl)
  have hlt : orderOf u < 2 * 3 ^ 14 := lt_of_le_of_ne (Nat.le_of_dvd (by positivity) ho_dvd) hne
  have h_even_or : 2 ∣ orderOf u ∨ Nat.Coprime 2 (orderOf u) := by
    rcases Nat.even_or_odd (orderOf u) with ⟨k, hk⟩ | hodd
    · exact Or.inl ⟨k, by omega⟩
    · exact Or.inr (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (fun ⟨k, hk⟩ ↦ by
        rcases hodd with ⟨m, hm⟩; omega))
  rcases h_even_or with ⟨k, hk⟩ | hcop2
  · have hk_dvd : k ∣ 3 ^ 14 := by
      have : 2 * k ∣ 2 * 3 ^ 14 := hk ▸ ho_dvd
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) this
    obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hk_dvd
    have hj13 : j ≤ 13 := by
      by_contra hj14
      have hj_eq : j = 14 := by omega
      rw [hj_eq] at hk
      omega
    have ho_dvd2 : orderOf u ∣ 2 * 3 ^ 13 := by
      rw [hk]
      exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 hj13)
    have hpow2 : u ^ (2 * 3 ^ 13) = 1 := orderOf_dvd_iff_pow_eq_one.mp ho_dvd2
    have hmod_full' : 5 ^ (2 * 3 ^ 13) ≡ 1 [MOD 14 * 3 ^ 15] :=
      modEq_one_of_unitOfCoprime_pow_eq_one coprime_five_case1Lam hpow2
    have hmod_315 : 5 ^ (2 * 3 ^ 13) ≡ 1 [MOD 3 ^ 15] :=
      hmod_full'.of_dvd (dvd_mul_left (3 ^ 15) 14)
    have h15 := (five_pow_two_mul_three_pow_mod 13).symm.trans hmod_315
    have h314_gt : 1 < 3 ^ 14 := one_lt_pow₀ (by decide) (by decide)
    have hlt15 : 1 + 2 * 3 ^ 14 < 3 ^ 15 := by
      rw [show 3 ^ 15 = 3 * 3 ^ 14 by ring]
      omega
    have h1lt15 : 1 < 3 ^ 15 := Nat.one_lt_pow (by decide) (by decide)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt15, Nat.mod_eq_of_lt h1lt15] at h15
    have : 2 * 3 ^ 14 = 0 := by omega
    exact absurd this (by positivity)
  · have ho_dvd3 : orderOf u ∣ 3 ^ 14 := hcop2.symm.dvd_of_dvd_mul_left ho_dvd
    have hpow3 : u ^ (3 ^ 14) = 1 := orderOf_dvd_iff_pow_eq_one.mp ho_dvd3
    have hmod_full' : 5 ^ (3 ^ 14) ≡ 1 [MOD 14 * 3 ^ 15] :=
      modEq_one_of_unitOfCoprime_pow_eq_one coprime_five_case1Lam hpow3
    have hmod7' : 5 ^ (3 ^ 14) ≡ 1 [MOD 7] :=
      hmod_full'.of_dvd (dvd_trans (by decide : 7 ∣ 14) (dvd_mul_right 14 (3 ^ 15)))
    have h61 := (five_pow_three_pow_mod_seven 14 (by decide)).symm.trans hmod7'
    revert h61
    decide

private lemma case1_four_mul_lam_add_one_le : 4 * (14 * 3 ^ 15) + 1 ≤ 5 ^ (2 * 3 ^ 14) := by
  have h37 : 3 ^ 7 < 5 ^ 5 := by decide
  have h38 : 3 ^ 8 < 5 ^ 6 := by decide
  have h315 : 3 ^ 15 < 5 ^ 11 := by
    rw [show (15 : ℕ) = 7 + 8 by decide, show (11 : ℕ) = 5 + 6 by decide, pow_add, pow_add]
    exact Nat.mul_lt_mul'' h37 h38
  have h57 : 4 * 14 + 1 < 5 ^ 3 := by decide
  have h1 : 4 * (14 * 3 ^ 15) + 1 < 5 ^ 14 := by
    have h15_pos : 1 ≤ 3 ^ 15 := Nat.one_le_pow _ _ (by decide)
    calc 4 * (14 * 3 ^ 15) + 1 ≤ (4 * 14 + 1) * 3 ^ 15 := by nlinarith
      _ < 5 ^ 3 * 5 ^ 11 := Nat.mul_lt_mul'' h57 h315
      _ = 5 ^ 14 := by rw [← pow_add]
  have h14_le : 7 ≤ 3 ^ 14 :=
    le_trans (by decide : 7 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by decide))
  have h2 : 5 ^ 14 ≤ 5 ^ (2 * 3 ^ 14) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Congruence `5 ^ (2 * 3 ^ 14) ≡ 4 * (14 * 3 ^ 15) + 1 [MOD 2 * (4 * (14 * 3 ^ 15))]`
(`main.tex` L1311). -/
theorem case1_modEq_two_mul_lam1 :
    5 ^ (2 * 3 ^ 14) ≡ 4 * (14 * 3 ^ 15) + 1 [MOD 2 * (4 * (14 * 3 ^ 15))] := by
  have hmod3 : 5 ^ (2 * 3 ^ 14) ≡ 4 * (14 * 3 ^ 15) + 1 [MOD 3 ^ 15] := by
    have h15 := (five_pow_two_mul_three_pow_mod 14).of_dvd
      (Nat.pow_dvd_pow 3 (by decide : 15 ≤ 16))
    have h2 : 1 + 2 * 3 ^ 15 ≡ 1 [MOD 3 ^ 15] := by
      rw [Nat.ModEq, add_comm, mul_comm 2, Nat.mul_add_mod_self_left]
    have h3 : 4 * (14 * 3 ^ 15) + 1 ≡ 1 [MOD 3 ^ 15] := by
      rw [show 4 * (14 * 3 ^ 15) + 1 = 3 ^ 15 * 56 + 1 by ring,
        Nat.ModEq, Nat.mul_add_mod_self_left]
    exact (h15.trans h2).trans h3.symm
  have hmod7 : 5 ^ (2 * 3 ^ 14) ≡ 4 * (14 * 3 ^ 15) + 1 [MOD 7] := by
    have h6 : 5 ^ 6 ≡ 1 [MOD 7] := by decide
    have h5 : 5 ^ (2 * 3 ^ 14) ≡ 1 [MOD 7] := by
      rw [show 2 * 3 ^ 14 = 6 * 3 ^ 13 by ring, pow_mul]
      have hp := h6.pow (3 ^ 13)
      rwa [one_pow] at hp
    have h7 : 4 * (14 * 3 ^ 15) + 1 ≡ 1 [MOD 7] := by
      rw [show 4 * (14 * 3 ^ 15) + 1 = 7 * (8 * 3 ^ 15) + 1 by ring,
        Nat.ModEq, Nat.mul_add_mod_self_left]
    exact h5.trans h7.symm
  have hmod16 : 5 ^ (2 * 3 ^ 14) ≡ 4 * (14 * 3 ^ 15) + 1 [MOD 16] := by
    have h3sq : 3 ^ 2 ≡ 1 [MOD 4] := by decide
    have h314 : 3 ^ 14 ≡ 1 [MOD 4] := by
      rw [show 14 = 2 * 7 by decide, pow_mul]
      have hp := h3sq.pow 7
      rwa [one_pow] at hp
    have h315 : 3 ^ 15 ≡ 3 [MOD 4] := by
      calc 3 ^ 15 = 3 ^ 14 * 3 := by rw [pow_succ]
        _ ≡ 1 * 3 [MOD 4] := h314.mul_right 3
        _ ≡ 3 [MOD 4] := by decide
    obtain ⟨t, ht⟩ : ∃ t, 3 ^ 14 = 4 * t + 1 := ⟨3 ^ 14 / 4, by
      have hm : 3 ^ 14 % 4 = 1 := h314
      omega⟩
    have h54 : 5 ^ 4 ≡ 1 [MOD 16] := by decide
    have h5n : 5 ^ (2 * 3 ^ 14) ≡ 9 [MOD 16] := by
      rw [show 2 * 3 ^ 14 = 4 * (2 * t) + 2 by rw [ht]; ring, pow_add, pow_mul]
      calc (5 ^ 4) ^ (2 * t) * 5 ^ 2 ≡ 1 ^ (2 * t) * 5 ^ 2 [MOD 16] :=
            (h54.pow (2 * t)).mul_right (5 ^ 2)
        _ ≡ 9 [MOD 16] := by rw [one_pow, one_mul]; decide
    have h3odd : 3 ^ 15 % 2 = 1 := by
      have hm : 3 ^ 15 % 4 = 3 := h315
      omega
    obtain ⟨s, hs⟩ : ∃ s, 3 ^ 15 = 2 * s + 1 := ⟨3 ^ 15 / 2, by omega⟩
    have hrhs : 4 * (14 * 3 ^ 15) + 1 ≡ 9 [MOD 16] := by
      rw [hs, show 4 * (14 * (2 * s + 1)) + 1 = 16 * (7 * s + 3) + 9 by ring,
        Nat.ModEq, Nat.mul_add_mod_self_left]
    exact h5n.trans hrhs.symm
  have hgt : 4 * (14 * 3 ^ 15) + 1 ≤ 5 ^ (2 * 3 ^ 14) := case1_four_mul_lam_add_one_le
  have hd3 : 3 ^ 15 ∣ 5 ^ (2 * 3 ^ 14) - (4 * (14 * 3 ^ 15) + 1) :=
    (Nat.modEq_iff_dvd' hgt).mp hmod3.symm
  have hd7 : 7 ∣ 5 ^ (2 * 3 ^ 14) - (4 * (14 * 3 ^ 15) + 1) :=
    (Nat.modEq_iff_dvd' hgt).mp hmod7.symm
  have hd16 : 16 ∣ 5 ^ (2 * 3 ^ 14) - (4 * (14 * 3 ^ 15) + 1) :=
    (Nat.modEq_iff_dvd' hgt).mp hmod16.symm
  have h112 : 16 * 7 ∣ 5 ^ (2 * 3 ^ 14) - (4 * (14 * 3 ^ 15) + 1) :=
    (by decide : Nat.Coprime 16 7).mul_dvd_of_dvd_of_dvd hd16 hd7
  have hfull : 16 * 7 * 3 ^ 15 ∣ 5 ^ (2 * 3 ^ 14) - (4 * (14 * 3 ^ 15) + 1) :=
    ((by decide : Nat.Coprime (16 * 7) 3).pow_right 15).mul_dvd_of_dvd_of_dvd h112 hd3
  rw [show 2 * (4 * (14 * 3 ^ 15)) = 16 * 7 * 3 ^ 15 by ring]
  exact ((Nat.modEq_iff_dvd' hgt).mpr hfull).symm

/-- Largest power of `2` dividing `(5 ^ (2 * 3 ^ 14) - 1) / (14 * 3 ^ 15)` is `4`
(`main.tex` L1310). -/
theorem case1_ordProj_two_eq :
    ordProj[2] ((5 ^ (2 * 3 ^ 14) - 1) / (14 * 3 ^ 15)) = 4 := by
  set lam := 14 * 3 ^ 15
  set m := (5 ^ (2 * 3 ^ 14) - 1) / lam
  have hlam_pos : 0 < lam := by positivity
  have hgt : 4 * lam + 1 ≤ 5 ^ (2 * 3 ^ 14) := case1_four_mul_lam_add_one_le
  have hmod := case1_modEq_two_mul_lam1
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hgt).mp hmod.symm
  have hsub : 5 ^ (2 * 3 ^ 14) - 1 = lam * (8 * t + 4) := by
    have : 5 ^ (2 * 3 ^ 14) - (4 * lam + 1) = 2 * (4 * lam) * t := ht
    omega
  have hm_eq : m = 4 * (2 * t + 1) := by
    dsimp only [m]
    rw [hsub, Nat.mul_div_cancel_left _ hlam_pos]
    ring
  have hm_fac : m.factorization 2 = 2 := by
    rw [hm_eq, show (4 : ℕ) = 2 ^ 2 by decide,
      Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      smul_eq_mul, mul_one, Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
  change 2 ^ m.factorization 2 = 4
  rw [hm_fac]
  decide

private lemma nat_pow_mul_lt_pow {a b c d : ℕ} (ha : 1 < a) (h : b * c < d) :
    (a ^ b) ^ c < a ^ d := by
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right ha h

/-- Threshold inequality `27 ^ 2 * (56 * 3 ^ 15) ^ 54 < 5 ^ (2 * 3 ^ 14)` (`main.tex` L1312). -/
theorem case1_ineq : 27 ^ 2 * (56 * 3 ^ 15) ^ 54 < 5 ^ (2 * 3 ^ 14) := by
  have h56 : 56 ^ 3 < 5 ^ 8 := by decide
  have h56_54 : 56 ^ 54 < 5 ^ 144 := by
    rw [show (54 : ℕ) = 3 * 18 by decide, show (144 : ℕ) = 8 * 18 by decide, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left h56 (by decide)
  have h37 : 3 ^ 7 < 5 ^ 5 := by decide
  have h34 : 3 ^ 4 < 5 ^ 3 := by decide
  have h3_816 : 3 ^ 816 < (5 ^ 5) ^ 116 * 5 ^ 3 := by
    rw [show (816 : ℕ) = 7 * 116 + 4 by decide, pow_add, pow_mul]
    exact Nat.mul_lt_mul'' (Nat.pow_lt_pow_left h37 (by decide)) h34
  have hfac : 27 ^ 2 * (56 * 3 ^ 15) ^ 54 = 56 ^ 54 * 3 ^ 816 := by
    rw [show (27 : ℕ) = 3 ^ 3 by decide, mul_pow, ← pow_mul, ← pow_mul,
      mul_left_comm, ← pow_add, show 3 * 2 + 15 * 54 = 816 by decide]
  have h147 : (5 : ℕ) ^ 144 * ((5 ^ 5) ^ 116 * 5 ^ 3) < (5 ^ 5) ^ 146 := by
    rw [mul_left_comm, ← pow_add, mul_comm]
    have h150 : (5 : ℕ) ^ (144 + 3) < (5 ^ 5) ^ 30 := by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)
    calc 5 ^ (144 + 3) * (5 ^ 5) ^ 116
        < (5 ^ 5) ^ 30 * (5 ^ 5) ^ 116 := Nat.mul_lt_mul_of_pos_right h150 (by positivity)
      _ = (5 ^ 5) ^ 146 := by rw [← pow_add]
  have h365 : 365 ≤ 3 ^ 14 :=
    le_trans (by decide : 365 ≤ 3 ^ 6) (Nat.pow_le_pow_right (by decide) (by decide))
  rw [hfac]
  exact lt_trans (lt_trans (Nat.mul_lt_mul'' h56_54 h3_816) h147)
    (nat_pow_mul_lt_pow (by decide) (by omega : 5 * 146 < 2 * 3 ^ 14))

/-- **Section 9, Case 1 (`main.tex` L1304–1316)**: The main construction yields a super-regular
Steiner `2-(3 * 5 ^ 9565939, 15, 1)` design. -/
theorem thm_smallPoints_case1_main_15 :
    ExistsSuperRegularSteinerDesign (3 * 5 ^ 9565939) 15 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let G := ZMod 5 × ZMod 3
  let F := GaloisField 5 (2 * 3 ^ 14)
  let _ : Fintype F := Fintype.ofFinite F
  have hexp_ne : 2 * 3 ^ 14 ≠ 0 := by
    have : 1 ≤ 3 ^ 14 := Nat.one_le_pow _ _ (by decide)
    omega
  have hFcard : Fintype.card F = 5 ^ (2 * 3 ^ 14) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 (2 * 3 ^ 14) hexp_ne]
  have hGcard : Fintype.card G = 15 := by
    rw [Fintype.card_prod, ZMod.card 5, ZMod.card 3]
  have hGzs : IsZeroSumGroup G :=
    isZeroSumGroup_iff.mpr (by decide : (∑ x : ZMod 5 × ZMod 3, x) = 0)
  have hchar : ringChar F ∣ 15 := by
    rw [ringChar.eq F 5]; decide
  let S₁ := 4 • case1MainSDF
  have hS₁ : S₁.IsAdditiveSDF 15 (56 * 3 ^ 15) := by
    have h4 := case1MainSDF_isAdditiveSDF.nsmul (by decide : 0 < 4)
    rwa [show 4 * (14 * 3 ^ 15) = 56 * 3 ^ 15 by ring] at h4
  have hmod : Fintype.card F ≡ 56 * 3 ^ 15 + 1 [MOD 2 * (56 * 3 ^ 15)] := by
    have h4 : 4 * (14 * 3 ^ 15) = 56 * 3 ^ 15 := by ring
    rw [hFcard, ← h4]
    exact case1_modEq_two_mul_lam1
  have hG_lt : Fintype.card G < 2 * (56 * 3 ^ 15) ^ (2 * 15 - 5) * S₁.card := by
    rw [hGcard]
    have hS₁_pos : 1 ≤ S₁.card := hS₁.isStrongDiffFamily.card_pos
    have hpow_ge : 56 ≤ (56 * 3 ^ 15) ^ (2 * 15 - 5) := by
      have h1 : 56 ≤ 56 * 3 ^ 15 := Nat.le_mul_of_pos_right 56 (by positivity)
      exact le_trans h1 (Nat.le_self_pow (by decide) (56 * 3 ^ 15))
    calc 15 < 2 * 56 * 1 := by decide
      _ ≤ 2 * (56 * 3 ^ 15) ^ (2 * 15 - 5) * S₁.card := by nlinarith
  have hq : (2 * 15 - 3) ^ 2 * (56 * 3 ^ 15) ^ (4 * 15 - 6) < Fintype.card F := by
    rw [hFcard]; exact case1_ineq
  obtain ⟨ℱ, hℱ⟩ := thm_additive_sdf_to_relativeDF_dvd hS₁ (by decide) hchar hmod hG_lt hq
  have hmod14 : Fintype.card F ≡ 1 [MOD 15 - 1] := by
    have hdvd : 14 ∣ 2 * (56 * 3 ^ 15) := ⟨8 * 3 ^ 15, by ring⟩
    exact (hmod.of_dvd hdvd).trans (by
      rw [show 56 * 3 ^ 15 + 1 = 14 * (4 * 3 ^ 15) + 1 by ring,
        Nat.ModEq, Nat.mul_add_mod_self_left])
  obtain ⟨K, _, _, _, hsr⟩ := lem_additive_kq_superRegular (G := G) (F := F) (k := 15)
    (by decide) hGcard hGzs hchar hmod14 hℱ (n := 1) le_rfl
  have hv_eq : 15 * Fintype.card F ^ 1 = 3 * 5 ^ 9565939 := by
    rw [pow_one, hFcard, case1_exp_eq, pow_succ' 5 9565938,
      show (15 : ℕ) = 3 * 5 by decide, mul_assoc]
  rw [hv_eq] at hsr
  exact existsSuperRegularSteinerDesign_of_group hsr

end Case1MainConstruction

section Case2SigmaPrime

/-- Coprimality `Nat.Coprime 5 42`. -/
lemma coprime_five_fortyTwo : Nat.Coprime 5 42 := by
  decide

/-- Order of `5` in `(ZMod 42)ˣ` is `6` (`main.tex` L1327). -/
theorem case2_orderOf_five :
    orderOf (ZMod.unitOfCoprime 5 coprime_five_fortyTwo : (ZMod 42)ˣ) = 6 := by
  set u : (ZMod 42)ˣ := ZMod.unitOfCoprime 5 coprime_five_fortyTwo
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨by decide, fun m hm6 hm0 ↦ ?_⟩
  interval_cases m <;> decide

/-- Largest power of `2` dividing `(5 ^ 6 - 1) / 42` is `4` (`main.tex` L1327). -/
theorem case2_ordProj_two_eq : ordProj[2] ((5 ^ 6 - 1) / 42) = 4 := by
  have hm_eq : (5 ^ 6 - 1) / 42 = 2 ^ 2 * 93 := by decide
  have hm_fac : ((5 ^ 6 - 1) / 42).factorization 2 = 2 := by
    rw [hm_eq, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      smul_eq_mul, mul_one, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
  change 2 ^ ((5 ^ 6 - 1) / 42).factorization 2 = 4
  rw [hm_fac]
  decide

/-- For every odd `i`, `5 ^ (6 * i) ≡ 169 [MOD 336]` (`main.tex` L1329–1331). -/
theorem case2_pow_modEq_of_odd {i : ℕ} (hi : Odd i) : 5 ^ (6 * i) ≡ 169 [MOD 336] := by
  rcases hi with ⟨j, rfl⟩
  rw [show 6 * (2 * j + 1) = 12 * j + 6 by ring, pow_add, pow_mul]
  have h12 : 5 ^ 12 ≡ 1 [MOD 336] := by decide
  have h6 : 5 ^ 6 ≡ 169 [MOD 336] := by decide
  calc (5 ^ 12) ^ j * 5 ^ 6 ≡ 1 ^ j * 169 [MOD 336] := (h12.pow j).mul h6
    _ ≡ 169 [MOD 336] := by simp [Nat.ModEq]

/-- Upper threshold at `i = 31`: `27 ^ 2 * 168 ^ 54 < 5 ^ 186` (`main.tex` L1331). -/
theorem case2_ineq_thirtyOne : 27 ^ 2 * 168 ^ 54 < 5 ^ (6 * 31) := by
  have h27 : 27 ^ 2 < 5 ^ 5 := by decide
  have h168 : 168 ^ 3 < 5 ^ 10 := by decide
  have h168_54 : 168 ^ 54 < 5 ^ 180 := by
    rw [show (54 : ℕ) = 3 * 18 by decide, show (180 : ℕ) = 10 * 18 by decide, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left h168 (by decide)
  calc 27 ^ 2 * 168 ^ 54 < 5 ^ 5 * 5 ^ 180 := Nat.mul_lt_mul'' h27 h168_54
    _ = 5 ^ 185 := by rw [← pow_add]
    _ < 5 ^ (6 * 31) := Nat.pow_lt_pow_right (by decide) (by decide)

/-- Lower threshold for odd `i < 31`: `5 ^ (6 * i) ≤ 27 ^ 2 * 168 ^ 54` (`main.tex` L1331). -/
theorem case2_ineq_le_of_odd_lt {i : ℕ} (hi : Odd i) (hlt : i < 31) :
    5 ^ (6 * i) ≤ 27 ^ 2 * 168 ^ 54 := by
  have hi29 : i ≤ 29 := by
    rcases hi with ⟨k, rfl⟩
    omega
  have h5_3 : 5 ^ 3 < 27 ^ 2 := by decide
  have h5_19 : 5 ^ 19 < 168 ^ 6 := by decide
  have h5_171 : 5 ^ 171 < 168 ^ 54 := by
    rw [show (171 : ℕ) = 19 * 9 by decide, show (54 : ℕ) = 6 * 9 by decide, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left h5_19 (by decide)
  have h5_174 : 5 ^ 174 < 27 ^ 2 * 168 ^ 54 := by
    rw [show (174 : ℕ) = 3 + 171 by decide, pow_add]
    exact Nat.mul_lt_mul'' h5_3 h5_171
  have hle : 5 ^ (6 * i) ≤ 5 ^ 174 := Nat.pow_le_pow_right (by decide) (by omega)
  exact hle.trans h5_174.le

/-- `31` is the smallest odd integer `i` satisfying `27 ^ 2 * 168 ^ 54 < 5 ^ (6 * i)`
(`main.tex` L1331). -/
theorem case2_thirtyOne_min_odd :
    Odd 31 ∧ 27 ^ 2 * 168 ^ 54 < 5 ^ (6 * 31) ∧
      ∀ i : ℕ, Odd i → 27 ^ 2 * 168 ^ 54 < 5 ^ (6 * i) → 31 ≤ i := by
  refine ⟨⟨15, by decide⟩, case2_ineq_thirtyOne, fun i hi hgt ↦ ?_⟩
  by_contra hlt
  have hle := case2_ineq_le_of_odd_lt hi (by omega)
  omega

/-- **Section 9, Case 2 (`main.tex` L1318–1334)**: Using `sigmaPrime` in Lemma 7.4 yields a
super-regular `2-(3 * 5 ^ 187, 15, 1)` design. -/
theorem thm_smallPoints_case2_sigmaPrime_15 :
    ExistsSuperRegularSteinerDesign (3 * 5 ^ 187) 15 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 186
  let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 5 ^ 186 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 186 (by decide)]
  have hGcard : Fintype.card (ZMod 15) = 15 := ZMod.card 15
  have hGzs : IsZeroSumGroup (ZMod 15) :=
    isZeroSumGroup_iff.mpr (by decide : (∑ x : ZMod 15, x) = 0)
  have hchar : ringChar F ∣ 15 := by
    rw [ringChar.eq F 5]; decide
  let S₁ := 4 • sigmaPrime
  have hS₁ : S₁.IsAdditiveSDF 15 168 := by
    simpa [S₁] using ex_sigmaPrime_isAdditiveSDF.nsmul (by decide : 0 < 4)
  have hmod : Fintype.card F ≡ 169 [MOD 336] := by
    rw [hFcard, show (186 : ℕ) = 6 * 31 by decide]
    exact case2_pow_modEq_of_odd ⟨15, by decide⟩
  have hG_lt : Fintype.card (ZMod 15) < 2 * 168 ^ (2 * 15 - 5) * S₁.card := by
    rw [hGcard]
    have hS₁_pos : 1 ≤ S₁.card := hS₁.isStrongDiffFamily.card_pos
    have hpow_ge : 168 ≤ 168 ^ (2 * 15 - 5) := Nat.le_self_pow (by decide) 168
    calc 15 < 2 * 168 * 1 := by decide
      _ ≤ 2 * 168 ^ (2 * 15 - 5) * S₁.card := by nlinarith
  have hq : (2 * 15 - 3) ^ 2 * 168 ^ (4 * 15 - 6) < Fintype.card F := by
    rw [hFcard]
    exact case2_ineq_thirtyOne
  obtain ⟨ℱ, hℱ⟩ := thm_additive_sdf_to_relativeDF_dvd hS₁ (by decide) hchar
    (by simpa using hmod) hG_lt hq
  have hmod14 : Fintype.card F ≡ 1 [MOD 15 - 1] :=
    (hmod.of_dvd (by decide : 14 ∣ 336)).trans (by decide)
  obtain ⟨K, _, _, _, hsr⟩ := lem_additive_kq_superRegular (G := ZMod 15) (F := F) (k := 15)
    (by decide) hGcard hGzs hchar hmod14 hℱ (n := 1) le_rfl
  have hv_eq : 15 * Fintype.card F ^ 1 = 3 * 5 ^ 187 := by
    rw [pow_one, hFcard, show (187 : ℕ) = 1 + 186 by decide, pow_add, pow_one]
    ring
  rw [hv_eq] at hsr
  exact existsSuperRegularSteinerDesign_of_group hsr

end Case2SigmaPrime

section Case3SymmetricLifting

/-- Lifted point in `ZMod 15 × F` indexed by `Option (Fin 7 × Bool)`: `none ↦ (0, 0)`,
`some (j, false) ↦ (a_{h,j}, ℓ h j)`, and `some (j, true) ↦ (a_{h,j}, -ℓ h j)`
(`main.tex` L1340–1342). -/
def sigmaPrimeLiftPt {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3) :
    Option (Fin 7 × Bool) → ZMod 15 × F
  | none => (0, 0)
  | some (j, false) => (sigmaPrimeBaseTuple h j, ℓ h j)
  | some (j, true) => (sigmaPrimeBaseTuple h j, -ℓ h j)

/-- Definitional unfolding of `sigmaPrimeLiftPt`. -/
lemma sigmaPrimeLiftPt_def {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3)
    (u : Option (Fin 7 × Bool)) :
    sigmaPrimeLiftPt ℓ h u =
      match u with
      | none => (0, 0)
      | some (j, false) => (sigmaPrimeBaseTuple h j, ℓ h j)
      | some (j, true) => (sigmaPrimeBaseTuple h j, -ℓ h j) := by
  rcases u with _ | ⟨j, _ | _⟩ <;> rfl

/-- Evaluation of `sigmaPrimeLiftPt` at `none`. -/
@[simp]
lemma sigmaPrimeLiftPt_none {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3) :
    sigmaPrimeLiftPt ℓ h none = (0, 0) := by rfl

/-- Evaluation of `sigmaPrimeLiftPt` at `some (j, false)`. -/
@[simp]
lemma sigmaPrimeLiftPt_some_false {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3)
    (j : Fin 7) :
    sigmaPrimeLiftPt ℓ h (some (j, false)) = (sigmaPrimeBaseTuple h j, ℓ h j) := by rfl

/-- Evaluation of `sigmaPrimeLiftPt` at `some (j, true)`. -/
@[simp]
lemma sigmaPrimeLiftPt_some_true {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3)
    (j : Fin 7) :
    sigmaPrimeLiftPt ℓ h (some (j, true)) = (sigmaPrimeBaseTuple h j, -ℓ h j) := by rfl

/-- Symmetric lifted base block `L_h ⊆ ZMod 15 × F` constructed from `sigmaPrime`
(`main.tex` L1340–1342). -/
noncomputable def sigmaPrimeLiftBlock {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F)
    (h : Fin 3) : Finset (ZMod 15 × F) := by
  classical
  exact Finset.univ.image (sigmaPrimeLiftPt ℓ h)

/-- Definitional unfolding of `sigmaPrimeLiftBlock`. -/
lemma sigmaPrimeLiftBlock_def {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3) :
    sigmaPrimeLiftBlock ℓ h =
      (by classical exact Finset.univ.image (sigmaPrimeLiftPt ℓ h)) := by rfl

/-- Membership characterization for `sigmaPrimeLiftBlock`. -/
lemma mem_sigmaPrimeLiftBlock_iff {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3)
    (x : ZMod 15 × F) :
    x ∈ sigmaPrimeLiftBlock ℓ h ↔
      x = (0, 0) ∨ ∃ j : Fin 7,
        x = (sigmaPrimeBaseTuple h j, ℓ h j) ∨ x = (sigmaPrimeBaseTuple h j, -ℓ h j) := by
  classical
  rw [sigmaPrimeLiftBlock_def, Finset.mem_image]
  constructor
  · rintro ⟨_ | ⟨j, _ | _⟩, _, rfl⟩
    exacts [Or.inl rfl, Or.inr ⟨j, Or.inl rfl⟩, Or.inr ⟨j, Or.inr rfl⟩]
  · rintro (rfl | ⟨j, rfl | rfl⟩)
    exacts [⟨none, Finset.mem_univ _, rfl⟩, ⟨some (j, false), Finset.mem_univ _, rfl⟩,
      ⟨some (j, true), Finset.mem_univ _, rfl⟩]

private abbrev SpIdx := Option (Fin 7 × Bool)

private def spCoord (h : Fin 3) : SpIdx → ZMod 15
  | none => 0
  | some (j, _) => sigmaPrimeBaseTuple h j

private def spSnd {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3) : SpIdx → F
  | none => 0
  | some (j, false) => ℓ h j
  | some (j, true) => -ℓ h j

private lemma sigmaPrimeLiftPt_fst {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3)
    (u : SpIdx) : (sigmaPrimeLiftPt ℓ h u).1 = spCoord h u := by
  rcases u with _ | ⟨j, _ | _⟩ <;> rfl

private lemma sigmaPrimeLiftPt_snd {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3)
    (u : SpIdx) : (sigmaPrimeLiftPt ℓ h u).2 = spSnd ℓ h u := by
  rcases u with _ | ⟨j, _ | _⟩ <;> rfl

private lemma spSnd_some {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3)
    (j : Fin 7) (b : Bool) : spSnd ℓ h (some (j, b)) = if b then -ℓ h j else ℓ h j := by
  cases b <;> rfl

private def spFlipIdx : SpIdx → SpIdx
  | none => none
  | some (j, b) => some (j, !b)

private def spHalfPair : SpIdx × SpIdx → Bool
  | (none, some (_, b)) | (some (_, b), none) => !b
  | (some (j₁, b₁), some (j₂, b₂)) => if j₁.1 < j₂.1 then !b₂ else !b₁
  | _ => false

private lemma spFlipIdx_invol (u : SpIdx) : spFlipIdx (spFlipIdx u) = u := by
  rcases u with _ | ⟨j, _ | _⟩ <;> rfl

private lemma spCoord_spFlipIdx (h : Fin 3) (u : SpIdx) :
    spCoord h (spFlipIdx u) = spCoord h u := by
  rcases u with _ | ⟨j, _ | _⟩ <;> rfl

private lemma spSnd_spFlipIdx {F : Type*} [AddGroup F] (ℓ : Fin 3 → Fin 7 → F) (h : Fin 3)
    (u : SpIdx) : spSnd ℓ h (spFlipIdx u) = -spSnd ℓ h u := by
  rcases u with _ | ⟨j, _ | _⟩ <;> simp [spSnd, spFlipIdx]

private lemma spHalfPair_spFlip {u v : SpIdx} (hne : u ≠ v) :
    spHalfPair (spFlipIdx u, spFlipIdx v) = !spHalfPair (u, v) := by
  rcases u with _ | ⟨j₁, b₁⟩ <;> rcases v with _ | ⟨j₂, b₂⟩
  · exact absurd rfl hne
  · cases b₂ <;> rfl
  · cases b₁ <;> rfl
  · dsimp only [spFlipIdx, spHalfPair]; split_ifs <;> simp

private lemma spHalfPair_swap {u v : SpIdx} {h : Fin 3} (hne0 : spCoord h u - spCoord h v ≠ 0) :
    spHalfPair (v, u) = spHalfPair (u, v) := by
  rcases u with _ | ⟨j₁, b₁⟩ <;> rcases v with _ | ⟨j₂, b₂⟩
  · simp [spCoord] at hne0
  · rfl
  · rfl
  · have hj : j₁.1 ≠ j₂.1 := fun heq ↦ hne0 (by have := Fin.ext heq; subst this; simp [spCoord])
    dsimp only [spHalfPair]
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
    exacts [by simp [hlt, show ¬ j₂.1 < j₁.1 by omega], absurd heq hj,
      by simp [hgt, show ¬ j₁.1 < j₂.1 by omega]]

private lemma map_spCoord_univ (h : Fin 3) :
    (Finset.univ : Finset SpIdx).val.map (spCoord h) = sigmaPrimeBlocks h := by
  fin_cases h <;> decide

private def spDiffSet (g : ZMod 15) : Finset (Fin 3 × SpIdx × SpIdx) :=
  Finset.univ.filter fun t ↦ t.2.1 ≠ t.2.2 ∧ spCoord t.1 t.2.1 - spCoord t.1 t.2.2 = g

private def spDiffHalf (g : ZMod 15) : Finset (Fin 3 × SpIdx × SpIdx) :=
  (spDiffSet g).filter fun t ↦ spHalfPair (t.2.1, t.2.2) = true

private def spFlipTriple (t : Fin 3 × SpIdx × SpIdx) : Fin 3 × SpIdx × SpIdx :=
  (t.1, spFlipIdx t.2.1, spFlipIdx t.2.2)

private lemma spFlipTriple_invol (t : Fin 3 × SpIdx × SpIdx) :
    spFlipTriple (spFlipTriple t) = t := by
  ext <;> simp [spFlipTriple, spFlipIdx_invol]

private lemma spFlipTriple_injective : Function.Injective spFlipTriple :=
  fun _ _ h ↦ by simpa [spFlipTriple_invol] using congrArg spFlipTriple h

private lemma mem_spDiffSet_flip {g : ZMod 15} {t : Fin 3 × SpIdx × SpIdx} :
    spFlipTriple t ∈ spDiffSet g ↔ t ∈ spDiffSet g := by
  simp only [spDiffSet, Finset.mem_filter, Finset.mem_univ, true_and, spFlipTriple,
    spCoord_spFlipIdx]
  refine ⟨fun ⟨hne, heq⟩ ↦ ⟨fun h ↦ hne (by rw [h]), heq⟩,
    fun ⟨hne, heq⟩ ↦ ⟨fun h ↦ hne ?_, heq⟩⟩
  have := congrArg spFlipIdx h; rwa [spFlipIdx_invol, spFlipIdx_invol] at this

private lemma card_spDiffSet (g : ZMod 15) : (spDiffSet g).card = 42 := by
  have hcnt := congrArg (Multiset.count g)
    ex_sigmaPrime_isAdditiveSDF.isStrongDiffFamily.bind_diffMultiset_eq
  rw [Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ g), mul_one,
    show sigmaPrime.bind Multiset.diffMultiset = (Finset.univ : Finset (Fin 3)).val.bind fun h ↦
      (Finset.univ : Finset SpIdx).offDiag.val.map fun p ↦ spCoord h p.1 - spCoord h p.2 from by
      rw [sigmaPrime_eq_map, Multiset.bind_map]
      exact Multiset.bind_congr fun h _ ↦ by
        rw [← map_spCoord_univ h, Multiset.diffMultiset_map_univ],
    Multiset.count_bind, ← Finset.sum_eq_multiset_sum] at hcnt
  have hterm : ∀ h : Fin 3, ((Finset.univ : Finset SpIdx).offDiag.val.map
      (fun p ↦ spCoord h p.1 - spCoord h p.2)).count g =
      ((Finset.univ : Finset (SpIdx × SpIdx)).filter
        fun p ↦ p.1 ≠ p.2 ∧ spCoord h p.1 - spCoord h p.2 = g).card := fun h ↦ by
    rw [Multiset.count_map]
    change (((Finset.univ : Finset SpIdx).offDiag).val.filter
      fun p ↦ g = spCoord h p.1 - spCoord h p.2).card = _
    rw [← Finset.filter_val]
    exact congrArg Finset.card (by ext ⟨u, v⟩; simp [Finset.mem_offDiag, eq_comm])
  simp_rw [hterm] at hcnt
  rw [spDiffSet, Finset.card_filter, Fintype.sum_prod_type, ← hcnt]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [Finset.card_filter]

private lemma spDiffSet_eq_union_flip (g : ZMod 15) :
    spDiffSet g = spDiffHalf g ∪ (spDiffHalf g).image spFlipTriple ∧
      Disjoint (spDiffHalf g) ((spDiffHalf g).image spFlipTriple) := by
  have hunion : spDiffSet g = spDiffHalf g ∪ (spDiffHalf g).image spFlipTriple := by
    ext t; rw [Finset.mem_union, Finset.mem_image]
    refine ⟨fun ht ↦ ?_, ?_⟩
    · by_cases hb : spHalfPair (t.2.1, t.2.2) = true
      · exact Or.inl (Finset.mem_filter.mpr ⟨ht, hb⟩)
      · refine Or.inr ⟨spFlipTriple t, Finset.mem_filter.mpr ⟨mem_spDiffSet_flip.mpr ht, ?_⟩,
          spFlipTriple_invol t⟩
        dsimp only [spFlipTriple]
        rw [spHalfPair_spFlip (Finset.mem_filter.mp ht).2.1, Bool.eq_false_iff.mpr hb]; rfl
    · rintro (ht | ⟨t', ht', rfl⟩)
      exacts [(Finset.mem_filter.mp ht).1, mem_spDiffSet_flip.mpr (Finset.mem_filter.mp ht').1]
  refine ⟨hunion, Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_⟩
  rcases Finset.mem_image.mp ht2 with ⟨t', ht', rfl⟩
  rw [spDiffHalf, Finset.mem_filter] at ht1 ht'; dsimp only [spFlipTriple] at ht1
  rw [spHalfPair_spFlip (Finset.mem_filter.mp ht'.1).2.1, ht'.2] at ht1
  exact Bool.noConfusion ht1.2

private lemma card_spDiffHalf (g : ZMod 15) : (spDiffHalf g).card = 21 := by
  obtain ⟨hunion, hdisj⟩ := spDiffSet_eq_union_flip g
  have h42 := card_spDiffSet g
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ spFlipTriple_injective] at h42; omega

private def etaCase3 : Fin 3 × Fin 7 ≃ ZMod 21 where
  toFun p := ((7 * p.1.1 + p.2.1 : ℕ) : ZMod 21)
  invFun z := (⟨z.val / 7, by have := z.val_lt; omega⟩, ⟨z.val % 7, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    ext <;> dsimp <;> rw [ZMod.val_natCast_of_lt (by omega)] <;> omega
  right_inv z := by dsimp; rw [Nat.div_add_mod z.val 7, ZMod.natCast_zmod_val]

private def isSpTypeA : Fin 3 × SpIdx × SpIdx → Bool
  | (_, none, some _) | (_, some _, none) => true
  | _ => false

private def spTypeAKey : Fin 3 × SpIdx × SpIdx → ZMod 21
  | (h, none, some (j, _)) | (h, some (j, _), none) => etaCase3 (h, j)
  | _ => 0

private lemma zmod15_double_eq_zero {g : ZMod 15} (h : g + g = 0) : g = 0 := by
  fin_cases g <;> first | rfl | exact absurd h (by decide)

private lemma injOn_spTypeAKey {g : ZMod 15} (hg0 : g ≠ 0) :
    Set.InjOn spTypeAKey ((spDiffHalf g).filter fun t ↦ isSpTypeA t = true) := by
  have hshape : ∀ t ∈ (spDiffHalf g).filter (fun t ↦ isSpTypeA t = true),
      ∃ h j, (t = (h, none, some (j, false)) ∧ -sigmaPrimeBaseTuple h j = g) ∨
        (t = (h, some (j, false), none) ∧ sigmaPrimeBaseTuple h j = g) := by
    rintro ⟨h, _ | ⟨j₁, b₁⟩, _ | ⟨j₂, b₂⟩⟩ ht <;>
      rw [Finset.mem_filter, spDiffHalf, Finset.mem_filter, spDiffSet, Finset.mem_filter] at ht
    · simp [isSpTypeA] at ht
    · obtain rfl : b₂ = false := by simpa [spHalfPair] using ht.1.2
      exact ⟨h, j₂, Or.inl ⟨rfl, by simpa [spCoord] using ht.1.1.2.2⟩⟩
    · obtain rfl : b₁ = false := by simpa [spHalfPair] using ht.1.2
      exact ⟨h, j₁, Or.inr ⟨rfl, by simpa [spCoord] using ht.1.1.2.2⟩⟩
    · simp [isSpTypeA] at ht
  intro t₁ ht₁ t₂ ht₂ heq
  obtain ⟨h₁, j₁, ⟨rfl, hg1⟩ | ⟨rfl, hg1⟩⟩ := hshape t₁ ht₁ <;>
    obtain ⟨h₂, j₂, ⟨rfl, hg2⟩ | ⟨rfl, hg2⟩⟩ := hshape t₂ ht₂ <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (etaCase3.injective heq)
  · rfl
  · exact absurd (zmod15_double_eq_zero (by nth_rw 1 [← hg1]; rw [← hg2, neg_add_cancel])) hg0
  · exact absurd (zmod15_double_eq_zero (by nth_rw 1 [← hg1]; rw [← hg2, add_neg_cancel])) hg0
  · rfl

private noncomputable def spTypeBEquiv (g : ZMod 15) (hg0 : g ≠ 0) :
    ↥((spDiffHalf g).filter fun t ↦ isSpTypeA t = false) ≃
      ↥((Finset.univ : Finset (ZMod 21)) \
        (((spDiffHalf g).filter fun t ↦ isSpTypeA t = true).image spTypeAKey)) := by
  classical
  refine Fintype.equivOfCardEq ?_
  have hAB : ((spDiffHalf g).filter fun t ↦ isSpTypeA t = true).card +
      ((spDiffHalf g).filter fun t ↦ isSpTypeA t = false).card = 21 := by
    have hB : ((spDiffHalf g).filter fun t ↦ isSpTypeA t = false) =
        (spDiffHalf g).filter fun t ↦ ¬ (isSpTypeA t = true) := by ext t; simp
    rw [hB, Finset.card_filter_add_card_filter_not, card_spDiffHalf]
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_image_of_injOn (injOn_spTypeAKey hg0), Finset.card_univ, ZMod.card]; omega

private def spZeroTarget (α₂ : ZMod 21) : Fin 3 × SpIdx × SpIdx → ZMod 21
  | (h, some (j, _), _) => α₂ + etaCase3 (h, j)
  | _ => 0

private noncomputable def spTypeBVal (g : ZMod 15) (t : Fin 3 × SpIdx × SpIdx) : ZMod 21 := by
  classical
  exact if h : g ≠ 0 ∧ t ∈ (spDiffHalf g).filter fun x ↦ isSpTypeA x = false then
    (spTypeBEquiv g h.1 ⟨t, h.2⟩).1 else spTypeAKey t

private noncomputable def spTargetRaw (α₂ : ZMod 21) (g : ZMod 15)
    (t : Fin 3 × SpIdx × SpIdx) : ZMod 21 :=
  if g = 0 then spZeroTarget α₂ t
  else if g.val ≤ 7 then spTypeBVal g t else spTypeBVal (-g) (t.1, t.2.2, t.2.1)

private lemma zmod15_val_le_seven_neg {g : ZMod 15} (hg0 : g ≠ 0) :
    (-g).val ≤ 7 ↔ ¬ g.val ≤ 7 := by
  fin_cases g <;> first | exact absurd rfl hg0 | decide

private lemma mem_spDiffHalf_swap {g : ZMod 15} (hg0 : g ≠ 0) {h : Fin 3} {u v : SpIdx}
    (ht : (h, u, v) ∈ spDiffHalf g) : (h, v, u) ∈ spDiffHalf (-g) := by
  rw [spDiffHalf, Finset.mem_filter, spDiffSet, Finset.mem_filter] at ht ⊢
  refine ⟨⟨Finset.mem_univ _, ht.1.2.1.symm, ?_⟩, ?_⟩
  · dsimp only; rw [← neg_sub (spCoord h u) (spCoord h v), ht.1.2.2]
  · dsimp only; rw [spHalfPair_swap (by rw [ht.1.2.2]; exact hg0)]; exact ht.2

private lemma spTargetRaw_neg (α₂ : ZMod 21) {g : ZMod 15} (hg0 : g ≠ 0)
    (h : Fin 3) (u v : SpIdx) :
    spTargetRaw α₂ (-g) (h, v, u) = spTargetRaw α₂ g (h, u, v) := by
  rw [spTargetRaw, spTargetRaw, ite_eq_right (neg_ne_zero.mpr hg0), ite_eq_right hg0]
  by_cases hg7 : g.val ≤ 7
  · rw [ite_eq_right (fun hle ↦ (zmod15_val_le_seven_neg hg0).mp hle hg7), ite_eq_left hg7, neg_neg]
  · rw [ite_eq_left ((zmod15_val_le_seven_neg hg0).mpr hg7), ite_eq_right hg7]

private lemma spTargetRaw_typeA (α₂ : ZMod 21) {g : ZMod 15} (hg0 : g ≠ 0)
    {h : Fin 3} {u v : SpIdx} (hA : isSpTypeA (h, u, v) = true) :
    spTargetRaw α₂ g (h, u, v) = spTypeAKey (h, u, v) := by
  classical
  have hB : ∀ g₀ t₀, isSpTypeA t₀ = true → spTypeBVal g₀ t₀ = spTypeAKey t₀ := fun g₀ t₀ hA₀ ↦ by
    rw [spTypeBVal, dite_eq_right]; rintro ⟨_, hmem⟩
    rw [Finset.mem_filter, hA₀] at hmem; exact Bool.noConfusion hmem.2
  by_cases hg7 : g.val ≤ 7
  · rw [spTargetRaw, ite_eq_right hg0, ite_eq_left hg7]; exact hB g _ hA
  · rw [spTargetRaw, ite_eq_right hg0, ite_eq_right hg7, hB (-g) (h, v, u) (by
      rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;> simp_all [isSpTypeA])]
    rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;> simp_all [isSpTypeA, spTypeAKey]

private lemma spDiffHalf_zero_eq {t : Fin 3 × SpIdx × SpIdx} (ht : t ∈ spDiffHalf 0) :
    ∃ (h : Fin 3) (j : Fin 7), t = (h, some (j, false), some (j, true)) := by
  rw [spDiffHalf, Finset.mem_filter, spDiffSet, Finset.mem_filter] at ht
  rcases t with ⟨h, _ | ⟨j₁, b₁⟩, _ | ⟨j₂, b₂⟩⟩
  · exact absurd rfl ht.1.2.1
  · exact absurd (neg_eq_zero.mp (by simpa [spCoord] using ht.1.2.2))
      (sigmaPrimeBaseTuple_ne_zero h j₂)
  · exact absurd (by simpa [spCoord] using ht.1.2.2) (sigmaPrimeBaseTuple_ne_zero h j₁)
  · obtain rfl : j₁ = j₂ := sigmaPrimeBaseTuple_injective h (sub_eq_zero.mp (by
      simpa [spCoord] using ht.1.2.2))
    have hb₁ : b₁ = false := by
      have := ht.2; dsimp only [spHalfPair] at this
      rw [ite_eq_right (lt_irrefl j₁.1)] at this; cases b₁ <;> simp_all
    subst hb₁; cases b₂ <;> [exact absurd rfl ht.1.2.1; exact ⟨h, j₁, rfl⟩]

private lemma injOn_spTargetRaw (α₂ : ZMod 21) (g : ZMod 15) :
    Set.InjOn (spTargetRaw α₂ g) (spDiffHalf g) := by
  classical
  by_cases hg0 : g = 0
  · subst hg0; intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨h₁, j₁, rfl⟩ := spDiffHalf_zero_eq ht₁
    obtain ⟨h₂, j₂, rfl⟩ := spDiffHalf_zero_eq ht₂
    rw [spTargetRaw, ite_eq_left rfl, spTargetRaw, ite_eq_left rfl] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (etaCase3.injective (add_left_cancel heq)); rfl
  · have inj_B : ∀ g₀ : ZMod 15, g₀ ≠ 0 → Set.InjOn (spTypeBVal g₀) (spDiffHalf g₀) := by
      intro g₀ hg₀ t₁ ht₁ t₂ ht₂ heq
      rw [spTypeBVal, spTypeBVal] at heq
      cases ha1 : isSpTypeA t₁ <;> cases ha2 : isSpTypeA t₂
      · rw [dite_eq_left ⟨hg₀, Finset.mem_filter.mpr ⟨ht₁, ha1⟩⟩,
          dite_eq_left ⟨hg₀, Finset.mem_filter.mpr ⟨ht₂, ha2⟩⟩] at heq
        exact congrArg Subtype.val ((spTypeBEquiv g₀ hg₀).injective (Subtype.ext heq))
      · rw [dite_eq_left ⟨hg₀, Finset.mem_filter.mpr ⟨ht₁, ha1⟩⟩,
          dite_eq_right fun h ↦ by simp [ha2] at h] at heq
        exact absurd (heq.symm ▸ Finset.mem_image_of_mem spTypeAKey
            (Finset.mem_filter.mpr ⟨ht₂, ha2⟩))
          (Finset.mem_sdiff.mp (spTypeBEquiv g₀ hg₀ ⟨t₁, Finset.mem_filter.mpr ⟨ht₁, ha1⟩⟩).2).2
      · rw [dite_eq_right fun h ↦ by simp [ha1] at h,
          dite_eq_left ⟨hg₀, Finset.mem_filter.mpr ⟨ht₂, ha2⟩⟩] at heq
        exact absurd (heq ▸ Finset.mem_image_of_mem spTypeAKey (Finset.mem_filter.mpr ⟨ht₁, ha1⟩))
          (Finset.mem_sdiff.mp (spTypeBEquiv g₀ hg₀ ⟨t₂, Finset.mem_filter.mpr ⟨ht₂, ha2⟩⟩).2).2
      · rw [dite_eq_right fun h ↦ by simp [ha1] at h,
          dite_eq_right fun h ↦ by simp [ha2] at h] at heq
        exact injOn_spTypeAKey hg₀ (Finset.mem_filter.mpr ⟨ht₁, ha1⟩)
          (Finset.mem_filter.mpr ⟨ht₂, ha2⟩) heq
    by_cases hg7 : g.val ≤ 7 <;> intro t₁ ht₁ t₂ ht₂ heq
    · rw [spTargetRaw, ite_eq_right hg0, ite_eq_left hg7,
        spTargetRaw, ite_eq_right hg0, ite_eq_left hg7] at heq; exact inj_B g hg0 ht₁ ht₂ heq
    · rcases t₁ with ⟨h₁, u₁, v₁⟩; rcases t₂ with ⟨h₂, u₂, v₂⟩
      rw [spTargetRaw, ite_eq_right hg0, ite_eq_right hg7,
        spTargetRaw, ite_eq_right hg0, ite_eq_right hg7] at heq
      obtain ⟨rfl, rfl, rfl⟩ := inj_B (-g) (neg_ne_zero.mpr hg0)
        (mem_spDiffHalf_swap hg0 ht₁) (mem_spDiffHalf_swap hg0 ht₂) heq; rfl

private lemma ne_neg_self_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {x : F}
    (hx : x ≠ 0) (h : x = -x) : False :=
  hx ((mul_eq_zero.mp (by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel x)).resolve_left h2)

private lemma exists_symm_cyclotomic_lift {F : Type*} [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1)) (hr0 : r ≠ 0)
    (h2ne : (2 : F) ≠ 0) (hmod21 : Fintype.card F ≡ 1 [MOD 21])
    (hq : 13 ^ 2 * 21 ^ 26 < Fintype.card F) (α₂ : ZMod 21) (h : Fin 3) :
    ∀ (n : ℕ) (hn : n ≤ 7),
      ∃ ℓh : Fin n → F,
        (∀ j : Fin n, ℓh j ∈ ExponentialSum.cyclotomicClass F r 21
          (etaCase3 (h, ⟨j.1, lt_of_lt_of_le j.2 hn⟩))) ∧
        (∀ j₁ j₂ : Fin n, ∀ b : Bool, j₂.1 < j₁.1 →
          ℓh j₁ - (if b then -ℓh j₂ else ℓh j₂) ∈
            ExponentialSum.cyclotomicClass F r 21
              (spTargetRaw α₂
                (sigmaPrimeBaseTuple h ⟨j₁.1, lt_of_lt_of_le j₁.2 hn⟩ -
                  sigmaPrimeBaseTuple h ⟨j₂.1, lt_of_lt_of_le j₂.2 hn⟩)
                (h, some (⟨j₁.1, lt_of_lt_of_le j₁.2 hn⟩, false),
                    some (⟨j₂.1, lt_of_lt_of_le j₂.2 hn⟩, b)))) := by
  classical
  have _ : NeZero (21 : ℕ) := ⟨by decide⟩
  intro n
  induction n with
  | zero => intro _; exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j₁ ↦ Fin.elim0 j₁⟩
  | succ n ih =>
    intro hn
    obtain ⟨ℓ₀, hℓ₀, hℓ₁⟩ := ih (Nat.le_of_succ_le hn)
    let c : Option (Fin n × Bool) → F := fun u ↦ match u with
      | none => 0 | some (j, false) => ℓ₀ j | some (j, true) => -ℓ₀ j
    let γ : Option (Fin n × Bool) → ZMod 21 := fun u ↦ match u with
      | none => etaCase3 (h, ⟨n, hn⟩)
      | some (j, b) =>
        spTargetRaw α₂
          (sigmaPrimeBaseTuple h ⟨n, hn⟩ - sigmaPrimeBaseTuple h ⟨j.1, by have := j.2; omega⟩)
          (h, some (⟨n, hn⟩, false), some (⟨j.1, by have := j.2; omega⟩, b))
    have hℓ₀_ne0 : ∀ j : Fin n, ℓ₀ j ≠ 0 := fun j h0 ↦
      ExponentialSum.zero_notMem_cyclotomicClass hr0 21 _ (h0 ▸ hℓ₀ j)
    have hstep : ∀ (j₁ j₂ : Fin n) (b₁ b₂ : Bool), j₂.1 < j₁.1 →
        c (some (j₁, b₁)) = c (some (j₂, b₂)) → False := fun j₁ j₂ b₁ b₂ hlt heq ↦ by
      have hz : ∀ {γ} {z : F}, z ∈ ExponentialSum.cyclotomicClass F r 21 γ → z = 0 → False :=
        fun hm h0 ↦ ExponentialSum.zero_notMem_cyclotomicClass hr0 21 _ (h0 ▸ hm)
      cases b₁ <;> cases b₂ <;> dsimp only [c] at heq
      · exact hz (hℓ₁ j₁ j₂ false hlt) (by simpa using sub_eq_zero.mpr heq)
      · exact hz (hℓ₁ j₁ j₂ true hlt) (by simpa using sub_eq_zero.mpr heq)
      · exact hz (hℓ₁ j₁ j₂ true hlt) (by simp [← heq])
      · exact hz (hℓ₁ j₁ j₂ false hlt) (by simpa using sub_eq_zero.mpr (neg_inj.mp heq))
    have hc_inj : Function.Injective c := by
      rintro (_ | ⟨j₁, b₁⟩) (_ | ⟨j₂, b₂⟩) heq
      · rfl
      · cases b₂ <;> exact False.elim (hℓ₀_ne0 j₂ (by simpa [c] using heq.symm))
      · cases b₁ <;> exact False.elim (hℓ₀_ne0 j₁ (by simpa [c] using heq))
      · rcases lt_trichotomy j₁.1 j₂.1 with hlt | heqj | hgt
        · exact absurd heq.symm (hstep j₂ j₁ b₂ b₁ hlt)
        · obtain rfl : j₁ = j₂ := Fin.ext heqj
          cases b₁ <;> cases b₂ <;> first | rfl |
            exact absurd heq (ne_neg_self_of_two_ne_zero h2ne (hℓ₀_ne0 j₁)) |
            exact absurd heq.symm (ne_neg_self_of_two_ne_zero h2ne (hℓ₀_ne0 j₁))
        · exact absurd heq (hstep j₁ j₂ b₁ b₂ hgt)
    have hcard_S : (Finset.univ : Finset (Option (Fin n × Bool))).card = 1 + 2 * n := by
      simp; omega
    have hq_step : (1 + 2 * n) ^ 2 * 21 ^ (2 * (1 + 2 * n)) < Fintype.card F :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
        (Nat.pow_le_pow_right (by decide) (by omega))) hq
    obtain ⟨x, hx⟩ := lem_bp_cyclotomic_nonempty hr (by decide : 0 < 21) hmod21
      (by omega : 0 < 1 + 2 * n) hcard_S hc_inj.injOn γ hq_step
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨Fin.snoc ℓ₀ x, fun j ↦ ?_, fun j₁ j₂ b hlt ↦ ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; exact hℓ₀ j'
      · rw [Fin.snoc_last]; simpa [c, γ] using hx none trivial
    · rcases Fin.eq_castSucc_or_eq_last j₁ with ⟨j₁', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j₂ with ⟨j₂', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hℓ₁ j₁' j₂' b hlt
      · simp only [Fin.val_castSucc, Fin.val_last] at hlt; exfalso; have := j₁'.2; omega
      · rw [Fin.snoc_last, Fin.snoc_castSucc]
        have hxb := hx (some (j₂', b)) trivial; cases b <;> simpa [c, γ] using hxb
      · exact absurd hlt (lt_irrefl _)

/-- **Section 9, Case 3 (`main.tex` L1335–1356)**: Symmetric cyclotomic lifting of `sigmaPrime`
produces a simple additive `(ZMod 15 × F, ZMod 15 × {0}, 15, 1)`-relative difference family for
any finite field `F` with `Fintype.card F ≡ 1 [MOD 42]` and `13 ^ 2 * 21 ^ 26 < Fintype.card F`. -/
theorem thm_smallPoints_case3_symmSDF_relativeDF {F : Type*} [Field F] [Fintype F]
    (hmod : Fintype.card F ≡ 1 [MOD 42]) (hq : 13 ^ 2 * 21 ^ 26 < Fintype.card F) :
    ∃ ℱ : Finset (Finset (ZMod 15 × F)),
      AddSubgroup.IsSimpleAdditiveRelativeDF ℱ (leftZeroSubgroup (ZMod 15) F) 15 1 := by
  classical
  have _ : NeZero (21 : ℕ) := ⟨by decide⟩
  have hdvd42 : 42 ∣ Fintype.card F - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_of_lt Fintype.one_lt_card)).mp hmod.symm
  have hdvd21 : 21 ∣ Fintype.card F - 1 := dvd_trans (by decide) hdvd42
  have hmod21 : Fintype.card F ≡ 1 [MOD 21] := hmod.of_dvd (by decide)
  have h2ne : (2 : F) ≠ 0 := fun h0 ↦ by
    obtain ⟨e, _, hcard⟩ := FiniteField.card F (ringChar F)
    have hrc : ringChar F = 2 := (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F (ringChar F))
      Nat.prime_two).mp ((CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0)
    have h2d : 2 ∣ Fintype.card F := by rw [hcard, hrc]; exact dvd_pow_self 2 e.pos.ne'
    rcases hdvd42 with ⟨t, ht⟩; have := Fintype.one_lt_card (α := F); omega
  obtain ⟨r, hr⟩ : ∃ r : F, IsPrimitiveRoot r (Fintype.card F - 1) := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    exact ⟨(g : F), IsPrimitiveRoot.iff_orderOf.mpr (by
      rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg,
        Nat.card_eq_fintype_card, Fintype.card_units])⟩
  have hr0 : r ≠ 0 := hr.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have hneg1 : (-1 : F) ∈ ExponentialSum.cyclotomicClass F r 21 0 :=
    ExponentialSum.neg_one_mem_cyclotomicClass_zero hr (by decide) hdvd42
  have h2_erase : (2 : F) ∈ (Finset.univ : Finset F).erase 0 :=
    Finset.mem_erase.mpr ⟨h2ne, Finset.mem_univ _⟩
  rw [← ExponentialSum.biUnion_cyclotomicClass_eq_erase_zero hr hdvd21, Finset.mem_biUnion]
    at h2_erase
  obtain ⟨α₂, _, h2cls⟩ := h2_erase
  choose ℓ hℓ₀ hℓ₁ using fun h : Fin 3 ↦
    exists_symm_cyclotomic_lift hr hr0 h2ne hmod21 hq α₂ h 7 le_rfl
  let L : Fin 3 → Finset (ZMod 15 × F) := sigmaPrimeLiftBlock ℓ
  have hpt_inj : ∀ h : Fin 3, Function.Injective (sigmaPrimeLiftPt ℓ h) := fun h u v heq ↦ by
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    rcases u with _ | ⟨j₁, b₁⟩ <;> rcases v with _ | ⟨j₂, b₂⟩
    · rfl
    · cases b₂ <;> exact False.elim (sigmaPrimeBaseTuple_ne_zero h j₂ h1.symm)
    · cases b₁ <;> exact False.elim (sigmaPrimeBaseTuple_ne_zero h j₁ h1)
    · obtain rfl : j₁ = j₂ :=
        sigmaPrimeBaseTuple_injective h (by cases b₁ <;> cases b₂ <;> exact h1)
      have hne0 : ℓ h j₁ ≠ 0 := fun h0 ↦
        ExponentialSum.zero_notMem_cyclotomicClass hr0 21 _ (h0 ▸ hℓ₀ h j₁)
      cases b₁ <;> cases b₂ <;> simp only [sigmaPrimeLiftPt_some_false,
        sigmaPrimeLiftPt_some_true] at h2 <;> first | rfl |
        exact absurd h2 (ne_neg_self_of_two_ne_zero h2ne hne0) |
        exact absurd h2.symm (ne_neg_self_of_two_ne_zero h2ne hne0)
  have hL_sdf : Multiset.IsStrongDiffFamily
      ((Finset.univ : Finset (Fin 3)).val.map fun h ↦ (L h).val.map Prod.fst) 15 42 := by
    rw [show ((Finset.univ : Finset (Fin 3)).val.map fun h ↦ (L h).val.map Prod.fst) = sigmaPrime
      from by
        rw [sigmaPrime_eq_map]; refine Multiset.map_congr rfl fun h _ ↦ ?_; dsimp only [L]
        rw [sigmaPrimeLiftBlock_def, Finset.image_val_of_injOn (hpt_inj h).injOn,
          Multiset.map_map, ← map_spCoord_univ h]
        exact Multiset.map_congr rfl fun u _ ↦ by rcases u with _ | ⟨j, _ | _⟩ <;> rfl]
    exact ex_sigmaPrime_isAdditiveSDF.isStrongDiffFamily
  have hL_sum : ∀ h : Fin 3, ∑ x ∈ L h, x = 0 := fun h ↦ by
    dsimp only [L]; rw [sigmaPrimeLiftBlock_def, Finset.sum_image (fun u _ v _ huv ↦ hpt_inj h huv)]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; change (∑ u : SpIdx, spCoord h u) = 0
      rw [Finset.sum_eq_multiset_sum, map_spCoord_univ h]; exact sum_sigmaPrimeBlocks h
    · rw [Prod.snd_sum]; change (∑ u : SpIdx, spSnd ℓ h u) = 0
      simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, spSnd,
        neg_add_cancel, Finset.sum_const_zero, zero_add]
  have hneg_mem : ∀ {γ : ZMod 21} {y : F}, y ∈ ExponentialSum.cyclotomicClass F r 21 γ →
      -y ∈ ExponentialSum.cyclotomicClass F r 21 γ := fun hy ↦ by
    simpa using ExponentialSum.mul_mem_cyclotomicClass hr0 hneg1 hy
  have hhalf_cls : ∀ (g : ZMod 15) (t : Fin 3 × SpIdx × SpIdx), t ∈ spDiffHalf g →
      spSnd ℓ t.1 t.2.1 - spSnd ℓ t.1 t.2.2 ∈
        ExponentialSum.cyclotomicClass F r 21 (spTargetRaw α₂ g t) := by
    have hbase : ∀ (g₀ : ZMod 15), g₀ ≠ 0 → ∀ (t₀ : Fin 3 × SpIdx × SpIdx), t₀ ∈ spDiffHalf g₀ →
        (∀ h j₁ j₂ b₁, t₀ = (h, some (j₁, b₁), some (j₂, false)) → j₁.1 < j₂.1 → False) →
        spSnd ℓ t₀.1 t₀.2.1 - spSnd ℓ t₀.1 t₀.2.2 ∈
          ExponentialSum.cyclotomicClass F r 21 (spTargetRaw α₂ g₀ t₀) := by
      intro g₀ hg₀ ⟨h, u, v⟩ ht₀ hdir
      rw [spDiffHalf, Finset.mem_filter, spDiffSet, Finset.mem_filter] at ht₀; dsimp only at ht₀
      rcases u with _ | ⟨j₁, b₁⟩ <;> rcases v with _ | ⟨j₂, b₂⟩
      · exact absurd rfl ht₀.1.2.1
      · obtain rfl : b₂ = false := by simpa [spHalfPair] using ht₀.2
        rw [spTargetRaw_typeA α₂ hg₀ rfl]; simpa [spSnd, spTypeAKey] using hneg_mem (hℓ₀ h j₂)
      · obtain rfl : b₁ = false := by simpa [spHalfPair] using ht₀.2
        rw [spTargetRaw_typeA α₂ hg₀ rfl]; simpa [spSnd, spTypeAKey] using hℓ₀ h j₁
      · have hj : j₁ ≠ j₂ := fun heq ↦ hg₀ (by rw [← ht₀.1.2.2, heq]; simp [spCoord])
        rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
        · have hb₂ : b₂ = false := by
            have := ht₀.2; dsimp only [spHalfPair] at this; rw [ite_eq_left hlt] at this
            cases b₂ <;> simp_all
          subst hb₂; exact False.elim (hdir h j₁ j₂ b₁ rfl hlt)
        · exact absurd (Fin.ext heq) hj
        · have hb₁ : b₁ = false := by
            have := ht₀.2; dsimp only [spHalfPair] at this
            rw [ite_eq_right (by omega : ¬ j₁.1 < j₂.1)] at this; cases b₁ <;> simp_all
          subst hb₁; rw [← ht₀.1.2.2]; dsimp only
          rw [spSnd_some, spSnd_some, ite_eq_right Bool.false_ne_true]; exact hℓ₁ h j₁ j₂ b₂ hgt
    intro g t ht
    by_cases hg0 : g = 0
    · subst hg0; obtain ⟨h, j, rfl⟩ := spDiffHalf_zero_eq ht
      rw [spTargetRaw, ite_eq_left rfl, show spSnd ℓ h (some (j, false)) -
        spSnd ℓ h (some (j, true)) = 2 * ℓ h j by simp [spSnd, two_mul]]
      exact ExponentialSum.mul_mem_cyclotomicClass hr0 h2cls (hℓ₀ h j)
    · rcases t with ⟨h, u, v⟩
      by_cases hswap : ∃ j₁ j₂ b₁, u = some (j₁, b₁) ∧ v = some (j₂, false) ∧ j₁.1 < j₂.1
      · rcases hswap with ⟨j₁, j₂, b₁, rfl, rfl, hlt⟩; rw [← spTargetRaw_neg α₂ hg0 h]
        have hmem := hbase (-g) (neg_ne_zero.mpr hg0) (h, some (j₂, false), some (j₁, b₁))
          (mem_spDiffHalf_swap hg0 ht) (fun _ _ _ _ heq hlt' ↦ by cases heq; omega)
        rw [show spSnd ℓ h (some (j₁, b₁)) - spSnd ℓ h (some (j₂, false)) =
          -(spSnd ℓ h (some (j₂, false)) - spSnd ℓ h (some (j₁, b₁))) by ring]
        exact hneg_mem hmem
      · exact hbase g hg0 (h, u, v) ht fun _ j₁ j₂ b₁ heq hlt ↦
          by cases heq; exact hswap ⟨j₁, j₂, b₁, rfl, rfl, hlt⟩
  let eF : Fˣ ≃ Fin (Fintype.card Fˣ) := Fintype.equivFin Fˣ
  let U0 : Finset Fˣ := (Finset.univ : Finset Fˣ).filter
    fun m : Fˣ ↦ (m : F) ∈ ExponentialSum.cyclotomicClass F r 21 0
  let M : Finset Fˣ := U0.filter fun m ↦ (eF m).1 < (eF (-m)).1
  have hneg_U0 : ∀ {m : Fˣ}, m ∈ U0 → -m ∈ U0 := fun hm ↦ by
    simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; simpa using hneg_mem hm
  have hM_part : M.val + (M.image (fun m : Fˣ ↦ -m)).val = U0.val := by
    have hdisj : Disjoint M (M.image (fun m : Fˣ ↦ -m)) := Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      rcases Finset.mem_image.mp h2 with ⟨m', hm', rfl⟩
      have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp hm').2
      rw [neg_neg] at ha; omega
    have hunion : M ∪ M.image (fun m : Fˣ ↦ -m) = U0 := by
      ext m; rw [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      refine ⟨?_, fun hmU ↦ ?_⟩
      · rintro (⟨hmU, _⟩ | ⟨m', hm', rfl⟩)
        exacts [hmU, hneg_U0 (Finset.mem_filter.mp hm').1]
      · have hne : m ≠ -m := fun heq ↦
          ne_neg_self_of_two_ne_zero h2ne m.ne_zero (by simpa using congrArg Units.val heq)
        rcases lt_or_gt_of_ne fun hi ↦ hne (eF.injective (Fin.ext hi)) with hlt | hgt
        · exact Or.inl ⟨hmU, hlt⟩
        · exact Or.inr ⟨-m, Finset.mem_filter.mpr ⟨hneg_U0 hmU, by rw [neg_neg]; exact hgt⟩,
            neg_neg m⟩
    rw [← hunion, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
  have hC0_card : U0.card = (Fintype.card F - 1) / 21 := by
    have hC0_val : U0.val.map Units.val = (ExponentialSum.cyclotomicClass F r 21 0).val := by
      refine (Multiset.Nodup.ext (U0.nodup.map fun _ _ h ↦ Units.ext h)
        (ExponentialSum.cyclotomicClass F r 21 0).nodup).mpr fun x ↦ ?_
      simp only [Multiset.mem_map, Finset.mem_val, U0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨m, hm, hm'⟩ ↦ hm' ▸ hm, fun hx ↦ ⟨Units.mk0 x fun h0 ↦
        ExponentialSum.zero_notMem_cyclotomicClass hr0 21 0 (h0 ▸ hx), hx, rfl⟩⟩
    simpa [Multiset.card_map, Finset.card_val, ExponentialSum.card_cyclotomicClass hr hdvd21 0]
      using congrArg Multiset.card hC0_val
  refine ⟨sdfLiftBlocks L M, constr_sdf_lifting_additiveRelativeDF hL_sdf hL_sum fun g ↦ ?_⟩
  let d : Fin 3 × SpIdx × SpIdx → F := fun t ↦ spSnd ℓ t.1 t.2.1 - spSnd ℓ t.1 t.2.2
  have hstep1 : sdfLiftSecondDiff L g = (spDiffSet g).val.map d := by
    rw [sdfLiftSecondDiff_eq]
    have hrow : ∀ h : Fin 3,
        (((L h).offDiag.val).filter fun p ↦ p.1.1 - p.2.1 = g).map (fun p ↦ p.1.2 - p.2.2) =
        ((((Finset.univ : Finset SpIdx).offDiag.val).filter
          fun uv ↦ spCoord h uv.1 - spCoord h uv.2 = g).map fun uv ↦ (h, uv.1, uv.2)).map d :=
      fun h ↦ by
        have hinv : (L h).offDiag = (Finset.univ : Finset SpIdx).offDiag.image
            fun uv ↦ (sigmaPrimeLiftPt ℓ h uv.1, sigmaPrimeLiftPt ℓ h uv.2) := by
          ext ⟨x, y⟩
          simp only [L, sigmaPrimeLiftBlock_def, Finset.mem_offDiag, Finset.mem_image,
            Finset.mem_univ, true_and, Prod.exists]
          constructor
          · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩, hne⟩; exact ⟨u, v, fun huv ↦ hne (congrArg _ huv), rfl⟩
          · rintro ⟨u, v, huv, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨⟨u, rfl⟩, ⟨v, rfl⟩, fun hxy ↦ huv (hpt_inj h hxy)⟩
        rw [hinv, Finset.image_val_of_injOn (fun uv₁ _ uv₂ _ heq ↦
          Prod.ext (hpt_inj h (Prod.mk.inj heq).1) (hpt_inj h (Prod.mk.inj heq).2)),
          Multiset.filter_map, Multiset.map_map, Multiset.map_map]
        dsimp only [Function.comp_def, d]; simp_rw [sigmaPrimeLiftPt_fst, sigmaPrimeLiftPt_snd]
    have heq_set : (spDiffSet g).val = (Finset.univ : Finset (Fin 3)).val.bind fun h ↦
        (((Finset.univ : Finset SpIdx).offDiag.val).filter
          fun uv ↦ spCoord h uv.1 - spCoord h uv.2 = g).map fun uv ↦ (h, uv.1, uv.2) := by
      have hnod : ((Finset.univ : Finset (Fin 3)).val.bind fun h ↦
          (((Finset.univ : Finset SpIdx).offDiag.val).filter
            fun uv ↦ spCoord h uv.1 - spCoord h uv.2 = g).map
            fun uv ↦ (h, uv.1, uv.2)).Nodup := by
        refine Multiset.nodup_bind.mpr
          ⟨fun h _ ↦ ((Finset.univ : Finset SpIdx).offDiag.nodup.filter _).map
            (fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ by cases heq; rfl),
           Finset.univ.nodup.pairwise fun h₁ _ h₂ _ hne ↦ ?_⟩
        rw [Function.onFun, Multiset.disjoint_left]; intro x hx1 hx2
        rcases Multiset.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases Multiset.mem_map.mp hx2 with ⟨_, _, heq⟩; exact hne (congrArg Prod.fst heq).symm
      refine (Multiset.Nodup.ext (spDiffSet g).nodup hnod).mpr fun ⟨h, u, v⟩ ↦ ?_
      simp [spDiffSet, Multiset.mem_bind, Finset.mem_offDiag]
    rw [Multiset.bind_congr fun h _ ↦ hrow h, heq_set, Multiset.map_bind]
  have hΔ : sdfLiftSecondDiff L g =
      (spDiffHalf g).val.map d + (spDiffHalf g).val.map fun t ↦ -d t := by
    obtain ⟨hunion, hdisj⟩ := spDiffSet_eq_union_flip g
    rw [hstep1, hunion, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val,
      Multiset.map_add, Finset.image_val_of_injOn spFlipTriple_injective.injOn, Multiset.map_map]
    congr 1; refine Multiset.map_congr rfl fun t _ ↦ ?_
    dsimp only [Function.comp_apply, d, spFlipTriple]; rw [spSnd_spFlipIdx, spSnd_spFlipIdx]; ring
  have hbind_sum :
      ((spDiffHalf g).val.map d + (spDiffHalf g).val.map fun t ↦ -d t).bind
          (fun y ↦ M.val.map fun m : Fˣ ↦ (m : F) * y) =
        (spDiffHalf g).val.bind fun t ↦ U0.val.map fun m : Fˣ ↦ (m : F) * d t := by
    rw [Multiset.add_bind, Multiset.bind_map, Multiset.bind_map]
    have hcomb : ∀ (s : Multiset (Fin 3 × SpIdx × SpIdx))
        (f₁ f₂ : Fin 3 × SpIdx × SpIdx → Multiset F),
        s.bind f₁ + s.bind f₂ = s.bind fun t ↦ f₁ t + f₂ t := fun s f₁ f₂ ↦ by
      induction s using Multiset.induction_on with | empty => simp | cons a s ih =>
        rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.cons_bind, ← ih]; abel
    rw [hcomb]; refine Multiset.bind_congr fun t _ ↦ ?_
    have hneg_img : (M.val.map fun m : Fˣ ↦ (m : F) * (-d t)) =
        (M.image (fun m : Fˣ ↦ -m)).val.map fun m : Fˣ ↦ (m : F) * d t := by
      rw [Finset.image_val_of_injOn neg_injective.injOn, Multiset.map_map]
      exact Multiset.map_congr rfl fun m _ ↦ by simp [neg_mul, mul_neg]
    rw [hneg_img, ← Multiset.map_add, hM_part]
  have hslice : ∀ t ∈ spDiffHalf g,
      U0.val.map (fun m : Fˣ ↦ (m : F) * d t) =
        (ExponentialSum.cyclotomicClass F r 21 (spTargetRaw α₂ g t)).val := fun t ht ↦ by
    have hcls : d t ∈ ExponentialSum.cyclotomicClass F r 21 (spTargetRaw α₂ g t) := hhalf_cls g t ht
    have hdt0 : d t ≠ 0 := fun h0 ↦ ExponentialSum.zero_notMem_cyclotomicClass hr0 21 _ (h0 ▸ hcls)
    have hnod : (U0.val.map fun m : Fˣ ↦ (m : F) * d t).Nodup :=
      U0.nodup.map fun _ _ hm ↦ Units.ext (mul_right_cancel₀ hdt0 hm)
    refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun z ↦ by
      by_cases hz : z ∈ U0.val.map fun m : Fˣ ↦ (m : F) * d t
      · rcases Multiset.mem_map.mp hz with ⟨m, hm, rfl⟩
        rw [Multiset.count_eq_one_of_mem hnod hz]
        have hmul := ExponentialSum.mul_mem_cyclotomicClass hr0 (Finset.mem_filter.mp hm).2 hcls
        rw [zero_add] at hmul; exact Multiset.count_pos.mpr hmul
      · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _) ?_
    rw [Finset.card_val, ExponentialSum.card_cyclotomicClass hr hdvd21 _, Multiset.card_map,
      Finset.card_val, hC0_card]
  have hhalf_map : (spDiffHalf g).val.map (spTargetRaw α₂ g) =
      (Finset.univ : Finset (ZMod 21)).val := by
    have hhalf_img : (spDiffHalf g).image (spTargetRaw α₂ g) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Finset.card_image_of_injOn (injOn_spTargetRaw α₂ g), card_spDiffHalf, ZMod.card])
    rw [← hhalf_img, Finset.image_val_of_injOn (injOn_spTargetRaw α₂ g)]
  have hbind_eq : ((spDiffHalf g).val.bind fun t ↦
        (ExponentialSum.cyclotomicClass F r 21 (spTargetRaw α₂ g t)).val) =
      (Finset.univ : Finset (ZMod 21)).val.bind
        (fun γ ↦ (ExponentialSum.cyclotomicClass F r 21 γ).val) := by
    rw [← hhalf_map, Multiset.bind_map]
  have hnod_bind : ((Finset.univ : Finset (ZMod 21)).val.bind
      (fun γ ↦ (ExponentialSum.cyclotomicClass F r 21 γ).val)).Nodup :=
    Multiset.nodup_bind.mpr ⟨fun γ _ ↦ (ExponentialSum.cyclotomicClass F r 21 γ).nodup,
      Finset.univ.nodup.pairwise fun _ _ _ _ hne ↦ Finset.disjoint_val.mpr
        (ExponentialSum.disjoint_cyclotomicClass_of_ne hr (by decide) hdvd21 hne)⟩
  rw [hΔ, hbind_sum, Multiset.bind_congr hslice, hbind_eq,
    (by rw [Finset.biUnion_val, hnod_bind.dedup] :
      ((Finset.univ : Finset (ZMod 21)).val.bind
        fun γ ↦ (ExponentialSum.cyclotomicClass F r 21 γ).val) =
        ((Finset.univ : Finset (ZMod 21)).biUnion (ExponentialSum.cyclotomicClass F r 21)).val),
    ExponentialSum.biUnion_cyclotomicClass_eq_erase_zero hr hdvd21]
  refine (Multiset.Nodup.ext ((Finset.univ : Finset F).erase 0).nodup
    (Finset.univ.nodup.map fun _ _ h ↦ Units.ext h)).mpr fun x ↦ ?_
  simp only [Finset.mem_val, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Multiset.mem_map,
    true_and]
  exact ⟨fun hx0 ↦ ⟨Units.mk0 x hx0, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero⟩

/-- `13 ^ 2 * 21 ^ 26 < 5 ^ 54` (`main.tex` L1354–1356). -/
theorem case3_ineq_fivePow54 : 13 ^ 2 * 21 ^ 26 < 5 ^ 54 := by
  have hmul := Nat.mul_lt_mul'' (by decide : 13 ^ 2 * 21 ^ 2 < 64 * 5 ^ 6)
    (Nat.pow_lt_pow_left (by decide : 2 * 21 ^ 4 < 5 ^ 8) (by decide : 6 ≠ 0))
  rw [show (13 ^ 2 * 21 ^ 2) * (2 * 21 ^ 4) ^ 6 = 64 * (13 ^ 2 * 21 ^ 26) by ring,
    show (64 * 5 ^ 6) * (5 ^ 8) ^ 6 = 64 * 5 ^ 54 by ring] at hmul
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- `5 ^ 48 < 13 ^ 2 * 21 ^ 26`, showing `i = 9` (`q = 5^54`) is the smallest power of `5^6`
exceeding `13 ^ 2 * 21 ^ 26`. -/
theorem case3_ineq_fivePow48_lt : 5 ^ 48 < 13 ^ 2 * 21 ^ 26 := by
  have hmul := Nat.mul_lt_mul'' (by decide : 5 ^ 3 < 13 ^ 2)
    (Nat.pow_lt_pow_left (by decide : 5 ^ 9 < 21 ^ 5) (by decide : 5 ≠ 0))
  rw [← pow_mul, ← pow_add] at hmul
  exact lt_trans hmul (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide : 1 < 21) (by decide : 25 < 26)) (by decide))

/-- `5 ^ 54 ≡ 1 [MOD 42]` (`main.tex` L1355). -/
theorem case3_fivePow54_modEq : 5 ^ 54 ≡ 1 [MOD 42] := by
  rw [show (54 : ℕ) = 6 * 9 by decide, pow_mul]
  simpa using (by decide : 5 ^ 6 ≡ 1 [MOD 42]).pow 9

/-- **Section 9, Case 3 (`main.tex` L1335–1362)**: Symmetric cyclotomic lifting of `sigmaPrime` at
`q = 5 ^ 54` yields a super-regular Steiner `2-(3 * 5 ^ 55, 15, 1)` design. -/
theorem thm_smallPoints_case3_fivePow54 :
    ExistsSuperRegularSteinerDesign (3 * 5 ^ 55) 15 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 54; let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 5 ^ 54 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 54 (by decide)]
  have hGcard : Fintype.card (ZMod 15) = 15 := ZMod.card 15
  have hGzs : IsZeroSumGroup (ZMod 15) :=
    isZeroSumGroup_iff.mpr (by decide : (∑ x : ZMod 15, x) = 0)
  have hchar : ringChar F ∣ 15 := by rw [ringChar.eq F 5]; decide
  have hmod42 : Fintype.card F ≡ 1 [MOD 42] := hFcard ▸ case3_fivePow54_modEq
  obtain ⟨ℱ, hℱ⟩ := thm_smallPoints_case3_symmSDF_relativeDF hmod42
    (hFcard ▸ case3_ineq_fivePow54)
  obtain ⟨K, _, _, _, hsr⟩ := lem_additive_kq_superRegular (G := ZMod 15) (F := F) (k := 15)
    (by decide) hGcard hGzs hchar (hmod42.of_dvd (by decide)) hℱ (n := 1) le_rfl
  rw [show 15 * Fintype.card F ^ 1 = 3 * 5 ^ 55 by
    rw [pow_one, hFcard, show (55 : ℕ) = 1 + 54 by decide, pow_add, pow_one]; ring] at hsr
  exact existsSuperRegularSteinerDesign_of_group hsr

end Case3SymmetricLifting

end Papers.arxiv_2202_04588
