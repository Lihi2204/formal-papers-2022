module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Jinhong Yuan,
   "Constrained Error Pattern Generation for GRAND", arXiv:2205.11773 (v1),
   https://arxiv.org/abs/2205.11773v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Constrained Error Pattern Generation for GRAND

This module formalizes the mathematical preliminaries for constrained error pattern generation
in Guessing Random Additive Noise Decoding (GRAND) and Ordered Reliability Bits GRAND
(ORBGRAND), following Sections 1--2 and Figure 3 of Mohammad Rowshan and Jinhong Yuan,
*Constrained Error Pattern Generation for GRAND* (`arXiv:2205.11773v1`), in Lean with standard
axioms.

## Main declarations

* `errSupport`: support finset of a binary vector `e : Fin n → ZMod 2`, identified with
  `Function.support e` and with `hammingNorm e`.
* `awgnDensity`, `bpskMod`, `hardDecision`, `sqDist_bpskMod_hardDecision_add`, and
  `mlCodeword_iff_min_softErrorWeight`: equivalence between maximum-likelihood decoding over an
  AWGN channel with BPSK modulation and minimum soft-reliability error weight subject to the
  parity-check syndrome constraint `H *ᵥ (hardDecision r + e) = 0`.
* `validError_satisfies_constraint`, `validError_satisfies_row_constraint`, and
  `validError_satisfies_dual_constraint`: any valid error pattern satisfies every row check and
  every check from `H.generatedBy` (equivalently `C.euclideanDual`).
* `filter_find?_eq_of_valid_subset`, `findIdx_filter_le`, `findIdx_filter_lt`: pruning
  candidate lists by necessary parity constraints preserves the first valid error pattern and
  strictly reduces query count whenever a pruned candidate precedes it, preserving decoding
  success within the same query budget `b' = b`.
* `logisticWeight`, `boundedDistinctPartitions`, `orbgrandPartitionEquiv`, and
  `card_logisticWeight_eq_card_boundedDistinctPartitions`: bijection between binary error patterns
  of logistic weight `w` and distinct integer partitions of `w` with parts bounded by `n`.
* `checkedBy_rowAdd_eq`, `checkedBy_rowPerm_eq`, and `isBasis_euclideanDual_of_isParityCheckMatrix`:
  invariance of the checked code, parity-check property, and linear independence of rows under
  row addition (transvections) and row permutations, together with the dual-code basis identity.

## Source correspondence

* Section 2 (notations): `errSupport`, `card_errSupport_eq_hammingNorm`, `errSupport_zero`,
  `errSupport_one`.
* Section 2.1, Eq. (1)--(2): `awgnDensity`, `awgnDensity_le_iff_sqDist_le`, `bpskMod`,
  `hardDecision`, `sqDist_bpskMod_hardDecision_add`, `mlCodeword_iff_min_softErrorWeight`.
* Section 2.1, Eq. (3) and distinct integer partitions: `logisticWeight`,
  `boundedDistinctPartitions`, `orbgrandPartitionEquiv`,
  `card_logisticWeight_eq_card_boundedDistinctPartitions`, `distincts_one_parts`,
  `distincts_two_parts`.
* Sections 2.2--2.3: `validError_satisfies_constraint`, `checkedBy_rowAdd_eq`,
  `checkedBy_rowPerm_eq`, `isBasis_euclideanDual_of_isParityCheckMatrix`.
* Section 5 and Figure 3: `filter_find?_eq_of_valid_subset`, `findIdx_filter_le`,
  `findIdx_filter_lt`, `findIdx_filter_lt_budget`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2205_11773

open Matrix
open TauCeti (LinearCode)

/-! ### Binary vector support and Hamming weight -/

section Support

variable {n : ℕ}

/-- The support of a binary vector `e : Fin n → ZMod 2` as the finset of nonzero coordinates. -/
def errSupport (e : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ e i ≠ 0)

/-- Definitional unfolding of `errSupport`. -/
theorem errSupport_def (e : Fin n → ZMod 2) :
    errSupport e = Finset.univ.filter (fun i ↦ e i ≠ 0) :=
  rfl

/-- Membership in the error support holds exactly at nonzero coordinates. -/
@[simp, grind =]
theorem mem_errSupport {e : Fin n → ZMod 2} {i : Fin n} :
    i ∈ errSupport e ↔ e i ≠ 0 := by
  simp [errSupport_def]

/-- Membership in the binary error support holds exactly at coordinates equal to `1`. -/
theorem mem_errSupport_iff_eq_one {e : Fin n → ZMod 2} {i : Fin n} :
    i ∈ errSupport e ↔ e i = 1 := by
  rw [mem_errSupport]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hcases : e i = 0 ∨ e i = 1 := by
    match e i with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  rcases hcases with h | h
  · rw [h]
    exact ⟨fun h0 ↦ absurd rfl h0, fun h1 ↦ absurd h1.symm h10⟩
  · rw [h]
    exact ⟨fun _ ↦ rfl, fun _ ↦ h10⟩

/-- Coercing the error support finset to a set recovers `Function.support`. -/
theorem coe_errSupport_eq_support (e : Fin n → ZMod 2) :
    (errSupport e : Set (Fin n)) = Function.support e := by
  ext i
  simp

/-- The cardinality of the error support equals the Hamming weight `hammingNorm e`. -/
theorem card_errSupport_eq_hammingNorm (e : Fin n → ZMod 2) :
    (errSupport e).card = hammingNorm e :=
  rfl

/-- The error support of the all-zero vector is empty. -/
@[simp]
theorem errSupport_zero : errSupport (0 : Fin n → ZMod 2) = ∅ := by
  ext i
  simp

/-- The error support of the all-one vector is the full coordinate finset. -/
@[simp]
theorem errSupport_one : errSupport (1 : Fin n → ZMod 2) = Finset.univ := by
  ext i
  simp

/-- The cardinality of the error support of the all-one vector is the block length `n`. -/
theorem card_errSupport_one : (errSupport (1 : Fin n → ZMod 2)).card = n := by
  simp

end Support

/-! ### AWGN likelihood, BPSK hard decision, and GRAND equivalence -/

section MLDecoding

/-- Isotropic `n`-dimensional AWGN channel conditional density with noise standard deviation `σ`
for received vector `r` given modulated vector `x`. -/
noncomputable def awgnDensity {n : ℕ} (σ : ℝ) (r x : Fin n → ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) *
    Real.exp (-(∑ i : Fin n, (r i - x i) ^ 2) / (2 * σ ^ 2))

/-- Definitional unfolding of `awgnDensity`. -/
theorem awgnDensity_def {n : ℕ} (σ : ℝ) (r x : Fin n → ℝ) :
    awgnDensity σ r x =
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) *
        Real.exp (-(∑ i : Fin n, (r i - x i) ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- For positive noise standard deviation `σ`, maximizing `awgnDensity` is equivalent to
minimizing squared Euclidean distance. -/
theorem awgnDensity_le_iff_sqDist_le {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (r x₁ x₂ : Fin n → ℝ) :
    awgnDensity σ r x₁ ≤ awgnDensity σ r x₂ ↔
      ∑ i : Fin n, (r i - x₂ i) ^ 2 ≤ ∑ i : Fin n, (r i - x₁ i) ^ 2 := by
  have hden : 0 < 2 * σ ^ 2 := by positivity
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hpre : 0 < (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos hbase _
  rw [awgnDensity_def, awgnDensity_def, mul_le_mul_iff_right₀ hpre, Real.exp_le_exp,
    div_le_div_iff_of_pos_right hden, neg_le_neg_iff]

/-- Coordinatewise BPSK modulation mapping `0 ↦ a` and `1 ↦ -a`. -/
def bpskMod {n : ℕ} (a : ℝ) (c : Fin n → ZMod 2) (i : Fin n) : ℝ :=
  if c i = 0 then a else -a

/-- Definitional unfolding of `bpskMod`. -/
theorem bpskMod_def {n : ℕ} (a : ℝ) (c : Fin n → ZMod 2) (i : Fin n) :
    bpskMod a c i = if c i = 0 then a else -a :=
  rfl

/-- Coordinatewise evaluation of BPSK modulation. -/
@[simp, grind =]
theorem bpskMod_apply {n : ℕ} (a : ℝ) (c : Fin n → ZMod 2) (i : Fin n) :
    bpskMod a c i = if c i = 0 then a else -a :=
  rfl

/-- Coordinatewise hard-decision demodulation returning `0` on nonnegative observations and `1`
on negative observations. -/
noncomputable def hardDecision {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : ZMod 2 :=
  if 0 ≤ r i then 0 else 1

/-- Definitional unfolding of `hardDecision`. -/
theorem hardDecision_def {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    hardDecision r i = if 0 ≤ r i then 0 else 1 :=
  rfl

/-- Coordinatewise evaluation of hard-decision demodulation. -/
@[simp, grind =]
theorem hardDecision_apply {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    hardDecision r i = if 0 ≤ r i then 0 else 1 :=
  rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private theorem hardDecision_add_add_self {n : ℕ} (r : Fin n → ℝ) (c : Fin n → ZMod 2) :
    hardDecision r + (c + hardDecision r) = c := by
  ext i
  simp only [Pi.add_apply]
  have h := zmod2_add_self (hardDecision r i)
  calc
    hardDecision r i + (c i + hardDecision r i)
        = c i + (hardDecision r i + hardDecision r i) := by abel
    _ = c i := by rw [h, add_zero]

/-- Squared Euclidean distance decomposition around hard-decision demodulation: flipping the bits
in `errSupport e` increases the squared distance from `r` by `4 * a * ∑ i ∈ errSupport e, |r i|`. -/
theorem sqDist_bpskMod_hardDecision_add {n : ℕ} (a : ℝ) (r : Fin n → ℝ)
    (e : Fin n → ZMod 2) :
    ∑ i : Fin n, (r i - bpskMod a (hardDecision r + e) i) ^ 2 =
      ∑ i : Fin n, (r i - bpskMod a (hardDecision r) i) ^ 2 +
        4 * a * ∑ i ∈ errSupport e, |r i| := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hcoord (i : Fin n) :
      (r i - bpskMod a (hardDecision r + e) i) ^ 2 =
        (r i - bpskMod a (hardDecision r) i) ^ 2 +
          if i ∈ errSupport e then 4 * a * |r i| else 0 := by
    simp only [bpskMod_apply, Pi.add_apply, hardDecision_apply, mem_errSupport]
    rcases zmod2_eq_zero_or_one (e i) with he0 | he1
    · simp [he0]
    · by_cases hr : 0 ≤ r i
      · have habs : |r i| = r i := abs_of_nonneg hr
        simp only [hr, ↓reduceIte, he1, zero_add, habs]
        split_ifs <;> first | contradiction | ring
      · have hrlt : r i < 0 := lt_of_not_ge hr
        have habs : |r i| = -r i := abs_of_neg hrlt
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        simp only [hr, ↓reduceIte, he1, h11, habs]
        split_ifs <;> first | contradiction | ring
  calc
    ∑ i : Fin n, (r i - bpskMod a (hardDecision r + e) i) ^ 2
        = ∑ i : Fin n,
            ((r i - bpskMod a (hardDecision r) i) ^ 2 +
              if i ∈ errSupport e then 4 * a * |r i| else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = (∑ i : Fin n, (r i - bpskMod a (hardDecision r) i) ^ 2) +
          ∑ i : Fin n, (if i ∈ errSupport e then 4 * a * |r i| else 0) :=
          Finset.sum_add_distrib
    _ = (∑ i : Fin n, (r i - bpskMod a (hardDecision r) i) ^ 2) +
          ∑ i ∈ errSupport e, (4 * a * |r i|) := by
          congr 1
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ i : Fin n, (r i - bpskMod a (hardDecision r) i) ^ 2 +
          4 * a * ∑ i ∈ errSupport e, |r i| := by
          rw [Finset.mul_sum]

/-- Equivalence between maximizing AWGN density and minimizing squared Euclidean distance over
a binary linear code. -/
theorem mlCodeword_awgnDensity_iff_sqDist {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (a : ℝ)
    (r : Fin n → ℝ) (C : LinearCode (ZMod 2) (Fin n)) (cHat : Fin n → ZMod 2) :
    (cHat ∈ C ∧ ∀ c ∈ C, awgnDensity σ r (bpskMod a c) ≤ awgnDensity σ r (bpskMod a cHat)) ↔
      (cHat ∈ C ∧
        ∀ c ∈ C,
          ∑ i : Fin n, (r i - bpskMod a cHat i) ^ 2 ≤
            ∑ i : Fin n, (r i - bpskMod a c i) ^ 2) := by
  constructor <;> rintro ⟨hcHat, hmin⟩ <;> refine ⟨hcHat, fun c hc ↦ ?_⟩
  · exact (awgnDensity_le_iff_sqDist_le hσ r (bpskMod a c) (bpskMod a cHat)).mp (hmin c hc)
  · exact (awgnDensity_le_iff_sqDist_le hσ r (bpskMod a c) (bpskMod a cHat)).mpr (hmin c hc)

/-- Equivalence between maximum-likelihood BPSK decoding for a binary linear code `C` with
parity-check matrix `H` and GRAND error-pattern search minimizing `∑ i ∈ errSupport e, |r i|`
subject to `H *ᵥ (hardDecision r + e) = 0`. -/
theorem mlCodeword_iff_min_softErrorWeight {n m : ℕ} {a : ℝ} (ha : 0 < a)
    (r : Fin n → ℝ) {C : LinearCode (ZMod 2) (Fin n)}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (cHat : Fin n → ZMod 2) :
    (cHat ∈ C ∧
      ∀ c ∈ C,
        ∑ i : Fin n, (r i - bpskMod a cHat i) ^ 2 ≤
          ∑ i : Fin n, (r i - bpskMod a c i) ^ 2) ↔
      let eHat := cHat + hardDecision r
      H *ᵥ (hardDecision r + eHat) = 0 ∧
        ∀ e : Fin n → ZMod 2, H *ᵥ (hardDecision r + e) = 0 →
          ∑ i ∈ errSupport eHat, |r i| ≤ ∑ i ∈ errSupport e, |r i| := by
  have h4a : 0 < 4 * a := by positivity
  have hmem : ∀ x : Fin n → ZMod 2, x ∈ C ↔ H *ᵥ x = 0 :=
    TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH
  have hback : hardDecision r + (cHat + hardDecision r) = cHat :=
    hardDecision_add_add_self r cHat
  constructor
  · rintro ⟨hcHat, hmin⟩
    refine ⟨?_, fun e he ↦ ?_⟩
    · rw [show hardDecision r + (cHat + hardDecision r) = cHat from hback]
      exact (hmem cHat).mp hcHat
    · have hc : hardDecision r + e ∈ C := (hmem _).mpr he
      have hsq := hmin (hardDecision r + e) hc
      rw [← hback, sqDist_bpskMod_hardDecision_add a r (cHat + hardDecision r),
        sqDist_bpskMod_hardDecision_add a r e] at hsq
      have hmul :
          4 * a * ∑ i ∈ errSupport (cHat + hardDecision r), |r i| ≤
            4 * a * ∑ i ∈ errSupport e, |r i| := by linarith
      exact (mul_le_mul_iff_right₀ h4a).mp hmul
  · rintro ⟨heHat, hmin⟩
    change H *ᵥ (hardDecision r + (cHat + hardDecision r)) = 0 at heHat
    rw [hback] at heHat
    refine ⟨(hmem cHat).mpr heHat, fun c hc ↦ ?_⟩
    have he : H *ᵥ (hardDecision r + (c + hardDecision r)) = 0 := by
      rw [hardDecision_add_add_self]
      exact (hmem c).mp hc
    have hw := hmin (c + hardDecision r) he
    have hmul :
        4 * a * ∑ i ∈ errSupport (cHat + hardDecision r), |r i| ≤
          4 * a * ∑ i ∈ errSupport (c + hardDecision r), |r i| :=
      (mul_le_mul_iff_right₀ h4a).mpr hw
    calc
      ∑ i : Fin n, (r i - bpskMod a cHat i) ^ 2
          = ∑ i : Fin n, (r i - bpskMod a (hardDecision r + (cHat + hardDecision r)) i) ^ 2 := by
            rw [hback]
      _ = ∑ i : Fin n, (r i - bpskMod a (hardDecision r) i) ^ 2 +
            4 * a * ∑ i ∈ errSupport (cHat + hardDecision r), |r i| :=
            sqDist_bpskMod_hardDecision_add a r (cHat + hardDecision r)
      _ ≤ ∑ i : Fin n, (r i - bpskMod a (hardDecision r) i) ^ 2 +
            4 * a * ∑ i ∈ errSupport (c + hardDecision r), |r i| := by
            linarith
      _ = ∑ i : Fin n, (r i - bpskMod a (hardDecision r + (c + hardDecision r)) i) ^ 2 :=
            (sqDist_bpskMod_hardDecision_add a r (c + hardDecision r)).symm
      _ = ∑ i : Fin n, (r i - bpskMod a c i) ^ 2 := by
            rw [hardDecision_add_add_self]

/-- Every error pattern `e` satisfying `H *ᵥ (v + e) = 0` satisfies every parity constraint
`h ⬝ᵥ (v + e) = 0` coming from the row space `H.generatedBy`. -/
theorem validError_satisfies_constraint {n m : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (v e : Fin n → ZMod 2)
    (he : H *ᵥ (v + e) = 0) {h : Fin n → ZMod 2} (hh : h ∈ H.generatedBy) :
    h ⬝ᵥ (v + e) = 0 := by
  have hmem : v + e ∈ H.checkedBy := Matrix.mem_checkedBy_iff.mpr he
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy] at hmem
  exact (Submodule.mem_euclideanDual.mp hmem) h hh

/-- Every error pattern `e` satisfying `H *ᵥ (v + e) = 0` satisfies each row parity check
`H.row j ⬝ᵥ (v + e) = 0`. -/
theorem validError_satisfies_row_constraint {n m : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (v e : Fin n → ZMod 2)
    (he : H *ᵥ (v + e) = 0) (j : Fin m) :
    H.row j ⬝ᵥ (v + e) = 0 :=
  validError_satisfies_constraint H v e he (H.row_mem_generatedBy j)

/-- When `H` is a parity-check matrix for `C`, every valid error pattern `e` satisfying
`H *ᵥ (v + e) = 0` satisfies every dual codeword constraint `h ⬝ᵥ (v + e) = 0` for
`h ∈ C.euclideanDual`. -/
theorem validError_satisfies_dual_constraint {n m : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (v e : Fin n → ZMod 2)
    (he : H *ᵥ (v + e) = 0) {h : Fin n → ZMod 2} (hh : h ∈ C.euclideanDual) :
    h ⬝ᵥ (v + e) = 0 := by
  have hmem : v + e ∈ C := (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH _).mpr he
  exact (Submodule.mem_euclideanDual'.mp hh) (v + e) hmem

end MLDecoding

/-! ### Candidate list pruning and query reduction -/

section ListPruning

private theorem filter_find?_eq_aux {α : Type*} (L : List α) (isValid P : α → Bool)
    (hsub : ∀ e, isValid e = true → P e = true) :
    (L.filter P).find? isValid = L.find? isValid := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hv : isValid x = true
    · have hp : P x = true := hsub x hv
      rw [List.filter_cons_of_pos hp, List.find?_cons_of_pos hv, List.find?_cons_of_pos hv]
    · have hvf : isValid x = false := Bool.eq_false_iff.mpr hv
      by_cases hp : P x = true
      · rw [List.filter_cons_of_pos hp, List.find?_cons_of_neg (by simp [hvf]),
          List.find?_cons_of_neg (by simp [hvf]), ih]
      · have hpf : P x = false := Bool.eq_false_iff.mpr hp
        rw [List.filter_cons_of_neg (by simp [hpf]),
          List.find?_cons_of_neg (by simp [hvf]), ih]

private theorem findIdx_filter_le_aux {α : Type*} (L : List α) (isValid P : α → Bool)
    (hsub : ∀ e, isValid e = true → P e = true) :
    (L.filter P).findIdx isValid ≤ L.findIdx isValid := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hv : isValid x = true
    · have hp : P x = true := hsub x hv
      simp only [List.filter_cons_of_pos hp, List.findIdx_cons, hv, ↓reduceIte, le_refl]
    · have hvf : isValid x = false := Bool.eq_false_iff.mpr hv
      by_cases hp : P x = true
      · simp only [List.filter_cons_of_pos hp, List.findIdx_cons, hvf, Bool.false_eq_true,
          ↓reduceIte]
        exact Nat.succ_le_succ ih
      · have hpf : P x = false := Bool.eq_false_iff.mpr hp
        rw [List.filter_cons_of_neg (by simp [hpf])]
        simp only [List.findIdx_cons, hvf, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_succ_of_le ih

private theorem findIdx_filter_lt_aux {α : Type*} (L : List α) (isValid P : α → Bool)
    (hsub : ∀ e, isValid e = true → P e = true)
    (hex : ∃ e ∈ L.take (L.findIdx isValid), P e = false) :
    (L.filter P).findIdx isValid < L.findIdx isValid := by
  induction L with
  | nil => simp at hex
  | cons x xs ih =>
    by_cases hv : isValid x = true
    · simp only [List.findIdx_cons, hv, ↓reduceIte, List.take_zero, List.not_mem_nil,
        false_and, exists_false] at hex
    · have hvf : isValid x = false := Bool.eq_false_iff.mpr hv
      by_cases hp : P x = true
      · rcases hex with ⟨e, hemem, hefalse⟩
        simp only [List.findIdx_cons, hvf, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons,
          List.mem_cons] at hemem
        rcases hemem with rfl | hemem
        · exact absurd hp (by simp [hefalse])
        · simp only [List.filter_cons_of_pos hp, List.findIdx_cons, hvf, Bool.false_eq_true,
            ↓reduceIte]
          exact Nat.succ_lt_succ (ih ⟨e, hemem, hefalse⟩)
      · have hpf : P x = false := Bool.eq_false_iff.mpr hp
        rw [List.filter_cons_of_neg (by simp [hpf])]
        simp only [List.findIdx_cons, hvf, Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_le (findIdx_filter_le_aux xs isValid P hsub)

/-- Filtering a candidate error list by a predicate `P` satisfied by every valid error pattern
returns the exact same first valid error pattern. -/
theorem filter_find?_eq_of_valid_subset {n : ℕ} (L : List (Fin n → ZMod 2))
    (isValid P : (Fin n → ZMod 2) → Bool)
    (hsub : ∀ e, isValid e = true → P e = true) :
    (L.filter P).find? isValid = L.find? isValid :=
  filter_find?_eq_aux L isValid P hsub

/-- Filtering a candidate error list by a predicate `P` satisfied by every valid error pattern
never increases the index of the first valid error pattern. -/
theorem findIdx_filter_le {n : ℕ} (L : List (Fin n → ZMod 2))
    (isValid P : (Fin n → ZMod 2) → Bool)
    (hsub : ∀ e, isValid e = true → P e = true) :
    (L.filter P).findIdx isValid ≤ L.findIdx isValid :=
  findIdx_filter_le_aux L isValid P hsub

/-- If at least one candidate preceding the first valid error pattern fails `P`, then filtering
by `P` strictly reduces the index (query count) at which the first valid error pattern appears. -/
theorem findIdx_filter_lt {n : ℕ} (L : List (Fin n → ZMod 2))
    (isValid P : (Fin n → ZMod 2) → Bool)
    (hsub : ∀ e, isValid e = true → P e = true)
    (hex : ∃ e ∈ L.take (L.findIdx isValid), P e = false) :
    (L.filter P).findIdx isValid < L.findIdx isValid :=
  findIdx_filter_lt_aux L isValid P hsub hex

/-- Any search succeeding within query budget `b` on `L` also succeeds within the same budget
`b' = b` on `L.filter P`, returning the identical valid error pattern. -/
theorem findIdx_filter_lt_budget {n : ℕ} (L : List (Fin n → ZMod 2))
    (isValid P : (Fin n → ZMod 2) → Bool)
    (hsub : ∀ e, isValid e = true → P e = true)
    {b : ℕ} (hb : L.findIdx isValid < b) :
    (L.filter P).findIdx isValid < b ∧ (L.filter P).find? isValid = L.find? isValid :=
  ⟨(findIdx_filter_le L isValid P hsub).trans_lt hb,
    filter_find?_eq_of_valid_subset L isValid P hsub⟩

/-- Filtering a candidate error list by a finite collection `S ⊆ H.generatedBy` of parity
constraints preserves the first valid error pattern and reduces query count whenever any
preceding candidate violates a constraint in `S`. -/
theorem parityFilter_preserves_valid_and_reduces_queries {n m : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2)
    (S : Finset (Fin n → ZMod 2)) (hS : ∀ h ∈ S, h ∈ H.generatedBy)
    (L : List (Fin n → ZMod 2)) :
    let isValid : (Fin n → ZMod 2) → Bool := fun e ↦ decide (H *ᵥ (v + e) = 0)
    let P : (Fin n → ZMod 2) → Bool := fun e ↦ decide (∀ h ∈ S, h ⬝ᵥ (v + e) = 0)
    (L.filter P).find? isValid = L.find? isValid ∧
      (L.filter P).findIdx isValid ≤ L.findIdx isValid := by
  intro isValid P
  have hsub : ∀ e, isValid e = true → P e = true := by
    intro e he
    have hmul : H *ᵥ (v + e) = 0 := of_decide_eq_true he
    exact decide_eq_true fun h hh ↦
      validError_satisfies_constraint H v e hmul (hS h hh)
  exact ⟨filter_find?_eq_of_valid_subset L isValid P hsub,
    findIdx_filter_le L isValid P hsub⟩

end ListPruning

/-! ### ORBGRAND logistic weight and distinct integer partitions -/

section LogisticWeight

/-- Logistic weight `w_L(z) = ∑ i = 1..n, z_i * i` of a binary vector `z : Fin n → ZMod 2`
using 1-based positions `i.val + 1`. -/
def logisticWeight {n : ℕ} (z : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, (z i).val * (i.val + 1)

/-- Definitional unfolding of `logisticWeight`. -/
theorem logisticWeight_def {n : ℕ} (z : Fin n → ZMod 2) :
    logisticWeight z = ∑ i : Fin n, (z i).val * (i.val + 1) :=
  rfl

/-- The all-zero vector has logistic weight zero. -/
@[simp]
theorem logisticWeight_zero {n : ℕ} : logisticWeight (0 : Fin n → ZMod 2) = 0 := by
  simp [logisticWeight]

/-- A binary vector has logistic weight zero if and only if it is the all-zero vector. -/
theorem logisticWeight_eq_zero_iff {n : ℕ} {z : Fin n → ZMod 2} :
    logisticWeight z = 0 ↔ z = 0 := by
  rw [logisticWeight_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rcases Nat.mul_eq_zero.mp hi with hz | hpos
    · exact (ZMod.val_eq_zero (z i)).mp hz
    · omega
  · rintro rfl i _
    simp

/-- The logistic weight of `z` equals the sum of `1`-based indices `i.val + 1` over
`errSupport z`. -/
theorem logisticWeight_eq_sum_errSupport {n : ℕ} (z : Fin n → ZMod 2) :
    logisticWeight z = ∑ i ∈ errSupport z, (i.val + 1) := by
  rw [logisticWeight_def]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h1v : (1 : ZMod 2).val = 1 := rfl
  have h0v : (0 : ZMod 2).val = 0 := rfl
  have hterm (i : Fin n) :
      (z i).val * (i.val + 1) = if i ∈ errSupport z then i.val + 1 else 0 := by
    simp only [mem_errSupport]
    rcases zmod2_eq_zero_or_one (z i) with hz0 | hz1
    · simp [hz0, h0v]
    · simp [hz1, h1v, h10]
  calc
    ∑ i : Fin n, (z i).val * (i.val + 1)
        = ∑ i : Fin n, if i ∈ errSupport z then i.val + 1 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ i ∈ errSupport z, (i.val + 1) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]

private theorem sum_fin_succ_eq_triangular (n : ℕ) :
    ∑ i : Fin n, (i.val + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k |>.two_dvd)
    have hk2 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1) |>.two_dvd)
    have hring : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
    omega

/-- The all-one vector has logistic weight equal to the triangular number `n * (n + 1) / 2`. -/
theorem logisticWeight_one {n : ℕ} :
    logisticWeight (1 : Fin n → ZMod 2) = n * (n + 1) / 2 := by
  rw [logisticWeight_eq_sum_errSupport, errSupport_one]
  exact sum_fin_succ_eq_triangular n

/-- Every binary vector of length `n` has logistic weight at most `n * (n + 1) / 2`. -/
theorem logisticWeight_le_triangular {n : ℕ} (z : Fin n → ZMod 2) :
    logisticWeight z ≤ n * (n + 1) / 2 := by
  calc
    logisticWeight z = ∑ i ∈ errSupport z, (i.val + 1) := logisticWeight_eq_sum_errSupport z
    _ ≤ ∑ i : Fin n, (i.val + 1) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = n * (n + 1) / 2 := sum_fin_succ_eq_triangular n

/-- Partitions of `w` into distinct positive parts bounded above by `n`. -/
def boundedDistinctPartitions (n w : ℕ) : Finset (Nat.Partition w) :=
  (Nat.Partition.distincts w).filter (fun p ↦ ∀ x ∈ p.parts, x ≤ n)

/-- Definitional unfolding of `boundedDistinctPartitions`. -/
theorem boundedDistinctPartitions_def (n w : ℕ) :
    boundedDistinctPartitions n w =
      (Nat.Partition.distincts w).filter (fun p ↦ ∀ x ∈ p.parts, x ≤ n) :=
  rfl

/-- Membership in `boundedDistinctPartitions n w` means distinct parts all at most `n`. -/
@[simp]
theorem mem_boundedDistinctPartitions {n w : ℕ} {p : Nat.Partition w} :
    p ∈ boundedDistinctPartitions n w ↔ p.parts.Nodup ∧ ∀ x ∈ p.parts, x ≤ n := by
  simp [boundedDistinctPartitions_def, Nat.Partition.distincts]

private theorem succ_fin_val_inj {n : ℕ} :
    Function.Injective (fun i : Fin n ↦ i.val + 1) := by
  intro i j h
  dsimp only at h
  exact Fin.ext (by omega)

/-- Equivalence between length-`n` binary vectors of logistic weight `w` and distinct-part
integer partitions of `w` with all parts at most `n`. -/
def orbgrandPartitionEquiv (n w : ℕ) :
    {z : Fin n → ZMod 2 // logisticWeight z = w} ≃
      {p : Nat.Partition w // p ∈ boundedDistinctPartitions n w} where
  toFun z :=
    ⟨{ parts := (errSupport z.1).val.map (fun i : Fin n ↦ i.val + 1)
       parts_pos := by
         intro x hx
         simp only [Multiset.mem_map, Finset.mem_val] at hx
         rcases hx with ⟨i, _, rfl⟩
         exact Nat.succ_pos i.val
       parts_sum := by
         have hsum :
             ((errSupport z.1).val.map (fun i : Fin n ↦ i.val + 1)).sum =
               ∑ i ∈ errSupport z.1, (i.val + 1) :=
           (Finset.sum_eq_multiset_sum (errSupport z.1) (fun i : Fin n ↦ i.val + 1)).symm
         rw [hsum, ← logisticWeight_eq_sum_errSupport z.1, z.2] },
     by
       rw [mem_boundedDistinctPartitions]
       refine ⟨?_, ?_⟩
       · exact (errSupport z.1).nodup.map succ_fin_val_inj
       · intro x hx
         simp only [Multiset.mem_map, Finset.mem_val] at hx
         rcases hx with ⟨i, _, rfl⟩
         exact i.isLt⟩
  invFun p :=
    let z : Fin n → ZMod 2 := fun i ↦ if i.val + 1 ∈ p.1.parts then 1 else 0
    ⟨z, by
      have hprop := mem_boundedDistinctPartitions.mp p.2
      have hsup : errSupport z = Finset.univ.filter (fun i : Fin n ↦ i.val + 1 ∈ p.1.parts) := by
        ext i
        rw [mem_errSupport, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, z]
        split_ifs with h <;> simp [h]
      have himg : (errSupport z).image (fun i : Fin n ↦ i.val + 1) = p.1.parts.toFinset := by
        ext x
        rw [Finset.mem_image, Multiset.mem_toFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [hsup, Finset.mem_filter] at hi
          exact hi.2
        · intro hx
          have hpos : 0 < x := p.1.parts_pos hx
          have hle : x ≤ n := hprop.2 x hx
          refine ⟨⟨x - 1, by omega⟩, ?_, by simp [Nat.sub_add_cancel hpos]⟩
          rw [hsup, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [Nat.sub_add_cancel hpos] using hx
      calc
        logisticWeight z = ∑ i ∈ errSupport z, (i.val + 1) := logisticWeight_eq_sum_errSupport z
        _ = ∑ x ∈ (errSupport z).image (fun i : Fin n ↦ i.val + 1), x := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact succ_fin_val_inj hab
        _ = ∑ x ∈ p.1.parts.toFinset, x := by rw [himg]
        _ = (p.1.parts.toFinset.val.map id).sum := Finset.sum_eq_multiset_sum p.1.parts.toFinset id
        _ = p.1.parts.sum := by
            rw [Multiset.map_id, Multiset.toFinset_val, hprop.1.dedup]
        _ = w := p.1.parts_sum⟩
  left_inv z := by
    apply Subtype.ext
    ext i
    simp only [Multiset.mem_map, Finset.mem_val, mem_errSupport]
    by_cases hzi : z.1 i = 0
    · have hnot : ¬∃ a : Fin n, z.1 a ≠ 0 ∧ a.val + 1 = i.val + 1 := by
        rintro ⟨a, hne, ha⟩
        exact hne ((succ_fin_val_inj ha) ▸ hzi)
      simp only [hnot, ↓reduceIte, hzi]
    · have hex : ∃ a : Fin n, z.1 a ≠ 0 ∧ a.val + 1 = i.val + 1 := ⟨i, hzi, rfl⟩
      simp only [hex, ↓reduceIte]
      rcases zmod2_eq_zero_or_one (z.1 i) with hz0 | hz1
      · exact absurd hz0 hzi
      · exact hz1.symm
  right_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    have hprop := mem_boundedDistinctPartitions.mp p.2
    have hnodupL :
        ((errSupport (fun i : Fin n ↦ if i.val + 1 ∈ p.1.parts then (1 : ZMod 2) else 0)).val.map
          (fun i : Fin n ↦ i.val + 1)).Nodup :=
      (errSupport _).nodup.map succ_fin_val_inj
    rw [Multiset.Nodup.ext hnodupL hprop.1]
    intro x
    simp only [Multiset.mem_map, Finset.mem_val, mem_errSupport]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_contra hnot
      simp [hnot] at hi
    · intro hx
      have hpos : 0 < x := p.1.parts_pos hx
      have hle : x ≤ n := hprop.2 x hx
      refine ⟨⟨x - 1, by omega⟩, ?_, by simp [Nat.sub_add_cancel hpos]⟩
      have hx' : (⟨x - 1, by omega⟩ : Fin n).val + 1 ∈ p.1.parts := by
        simpa [Nat.sub_add_cancel hpos] using hx
      simp [hx']

/-- The parts multiset of `orbgrandPartitionEquiv n w z` is the image of `errSupport z` under
`i ↦ i.val + 1`. -/
@[simp]
theorem orbgrandPartitionEquiv_apply_parts (n w : ℕ)
    (z : {z : Fin n → ZMod 2 // logisticWeight z = w}) :
    (orbgrandPartitionEquiv n w z).1.parts =
      (errSupport z.1).val.map (fun i : Fin n ↦ i.val + 1) :=
  rfl

/-- Coordinatewise inverse of `orbgrandPartitionEquiv n w`: coordinate `i` is `1` if and only if
`i.val + 1` is a part of `p`. -/
@[simp]
theorem orbgrandPartitionEquiv_symm_apply_coord (n w : ℕ)
    (p : {p : Nat.Partition w // p ∈ boundedDistinctPartitions n w}) (i : Fin n) :
    ((orbgrandPartitionEquiv n w).symm p).1 i =
      if i.val + 1 ∈ p.1.parts then 1 else 0 :=
  rfl

/-- The number of length-`n` binary error vectors with logistic weight `w` equals the number of
distinct-part integer partitions of `w` with all parts at most `n`. -/
theorem card_logisticWeight_eq_card_boundedDistinctPartitions (n w : ℕ) :
    (Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ logisticWeight z = w)).card =
      (boundedDistinctPartitions n w).card := by
  have hcard := Fintype.card_congr (orbgrandPartitionEquiv n w)
  rw [Fintype.card_subtype, Fintype.card_coe] at hcard
  exact hcard

/-- Every distinct-part partition of `1` has parts `{1}`. -/
theorem distincts_one_parts {p : Nat.Partition 1}
    (hp : p ∈ Nat.Partition.distincts 1) : p.parts = {1} := by
  have _ := hp
  exact Nat.Partition.partition_one_parts p

/-- Every distinct-part partition of `2` has parts `{2}`. -/
theorem distincts_two_parts {p : Nat.Partition 2}
    (hp : p ∈ Nat.Partition.distincts 2) : p.parts = {2} := by
  have hnodup : p.parts.Nodup := by
    simpa [Nat.Partition.distincts] using hp
  by_cases h2 : 2 ∈ p.parts
  · have herase : (p.parts.erase 2).sum = 0 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
      rw [p.parts_sum, Multiset.sum_cons] at hs
      omega
    have hempty : p.parts.erase 2 = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
      have hpos : 0 < x := p.parts_pos (Multiset.erase_subset 2 p.parts hx)
      have hle : x ≤ (p.parts.erase 2).sum := Multiset.le_sum_of_mem hx
      omega
    have hcons := Multiset.cons_erase h2
    rw [hempty] at hcons
    exact hcons.symm
  · have honly1 : ∀ x ∈ p.parts, x = 1 := by
      intro x hx
      have hpos : 0 < x := p.parts_pos hx
      have hle : x ≤ 2 := Nat.Partition.le_of_mem_parts hx
      have hne : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
      omega
    have hrep : p.parts = Multiset.replicate (Multiset.card p.parts) 1 :=
      Multiset.eq_replicate_card.mpr honly1
    have hcard : Multiset.card p.parts = 2 := by
      have hs := congrArg Multiset.sum hrep
      rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      exact hs.symm
    rw [hcard] at hrep
    rw [hrep] at hnodup
    have hfalse : ¬ (Multiset.replicate 2 1).Nodup := by decide
    exact absurd hnodup hfalse

/-- There is a unique distinct-part partition of `1`. -/
theorem card_distincts_one : (Nat.Partition.distincts 1).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨Nat.Partition.indiscrete 1, ?_⟩
  ext p
  simp only [Finset.mem_singleton, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro hp
    exact Nat.Partition.ext (by simp)
  · rintro rfl
    simp

/-- There is a unique distinct-part partition of `2`. -/
theorem card_distincts_two : (Nat.Partition.distincts 2).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨Nat.Partition.indiscrete 2, ?_⟩
  ext p
  simp only [Finset.mem_singleton]
  constructor
  · intro hp
    exact Nat.Partition.ext (by
      rw [distincts_two_parts hp, Nat.Partition.indiscrete_parts (by decide)])
  · rintro rfl
    simp [Nat.Partition.distincts]

end LogisticWeight

/-! ### Parity-check matrix row operations and dual code basis -/

section ParityCheckManipulation

/-- Replacing row `j₁` of `H` by `H.row j₁ + H.row j₂` equals left multiplication by the
transvection `Matrix.transvection j₁ j₂ (1 : ZMod 2)`. -/
theorem updateRow_add_eq_transvection_mul {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (j₁ j₂ : Fin m) :
    Matrix.of (Function.update H j₁ (H.row j₁ + H.row j₂)) =
      Matrix.transvection j₁ j₂ (1 : ZMod 2) * H := by
  ext a b
  change (H.updateRow j₁ (H.row j₁ + H.row j₂)) a b =
    (Matrix.transvection j₁ j₂ (1 : ZMod 2) * H) a b
  by_cases ha : a = j₁
  · subst ha
    rw [Matrix.updateRow_self, Matrix.transvection_mul_apply_same]
    simp [Matrix.row_apply]
  · rw [Matrix.updateRow_ne ha, Matrix.transvection_mul_apply_of_ne j₁ j₂ a b ha]

/-- Adding row `j₂` to a distinct row `j₁` (`j₁ ≠ j₂`) is left multiplication by an invertible
transvection matrix. -/
theorem isUnit_transvection_one {m : ℕ} {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    IsUnit (Matrix.transvection j₁ j₂ (1 : ZMod 2)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transvection_of_ne j₁ j₂ hj 1]
  exact isUnit_one

/-- Adding one row of a binary parity-check matrix to another distinct row leaves `checkedBy`
unchanged. -/
theorem checkedBy_rowAdd_eq {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    (Matrix.of (Function.update H j₁ (H.row j₁ + H.row j₂))).checkedBy = H.checkedBy := by
  rw [updateRow_add_eq_transvection_mul]
  exact Matrix.checkedBy_mul_of_isUnit (isUnit_transvection_one hj) H

/-- Adding one row of a binary parity-check matrix to another distinct row preserves the
parity-check predicate for `C`. -/
theorem isParityCheckMatrix_rowAdd_iff {m n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) (H : Matrix (Fin m) (Fin n) (ZMod 2))
    {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    C.IsParityCheckMatrix (Matrix.of (Function.update H j₁ (H.row j₁ + H.row j₂))) ↔
      C.IsParityCheckMatrix H := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def, TauCeti.LinearCode.isParityCheckMatrix_def,
    checkedBy_rowAdd_eq H hj]

/-- Adding one row of a binary parity-check matrix to another distinct row preserves linear
independence of the rows. -/
theorem linearIndependent_rowAdd_iff {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    LinearIndependent (ZMod 2)
        (Matrix.of (Function.update H j₁ (H.row j₁ + H.row j₂))).row ↔
      LinearIndependent (ZMod 2) H.row := by
  rw [updateRow_add_eq_transvection_mul, ← Matrix.vecMul_injective_iff,
    ← Matrix.vecMul_injective_iff]
  have hP := isUnit_transvection_one hj
  have hsurj : Function.Surjective (Matrix.transvection j₁ j₂ (1 : ZMod 2)).vecMul :=
    Matrix.vecMul_surjective_iff_isUnit.mpr hP
  have hinj : Function.Injective (Matrix.transvection j₁ j₂ (1 : ZMod 2)).vecMul :=
    Matrix.vecMul_injective_of_isUnit hP
  have hcomp :
      (Matrix.transvection j₁ j₂ (1 : ZMod 2) * H).vecMul =
        H.vecMul ∘ (Matrix.transvection j₁ j₂ (1 : ZMod 2)).vecMul := by
    funext v
    exact (Matrix.vecMul_vecMul v (Matrix.transvection j₁ j₂ (1 : ZMod 2)) H).symm
  rw [hcomp]
  constructor
  · intro hcompinj x y hxy
    obtain ⟨x', rfl⟩ := hsurj x
    obtain ⟨y', rfl⟩ := hsurj y
    exact congrArg (Matrix.transvection j₁ j₂ (1 : ZMod 2)).vecMul (hcompinj hxy)
  · intro hHinj
    exact hHinj.comp hinj

/-- Permuting the rows of a binary parity-check matrix leaves `checkedBy` unchanged. -/
theorem checkedBy_rowPerm_eq {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (σ : Equiv.Perm (Fin m)) :
    (H.submatrix σ id).checkedBy = H.checkedBy := by
  rw [Matrix.checkedBy_eq_iff_generatedBy_eq]
  exact Matrix.generatedBy_submatrix_rows_eq_of_surjective H σ σ.surjective

/-- Permuting the rows of a binary parity-check matrix preserves the parity-check predicate
for `C`. -/
theorem isParityCheckMatrix_rowPerm_iff {m n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin m)) :
    C.IsParityCheckMatrix (H.submatrix σ id) ↔ C.IsParityCheckMatrix H := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def, TauCeti.LinearCode.isParityCheckMatrix_def,
    checkedBy_rowPerm_eq H σ]

/-- Permuting the rows of a binary parity-check matrix preserves linear independence of the
rows. -/
theorem linearIndependent_rowPerm_iff {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (σ : Equiv.Perm (Fin m)) :
    LinearIndependent (ZMod 2) (H.submatrix σ id).row ↔
      LinearIndependent (ZMod 2) H.row := by
  have hrow : (H.submatrix σ id).row = H.row ∘ σ := by
    ext j k
    rfl
  rw [hrow]
  exact linearIndependent_equiv σ

/-- The rows of any parity-check matrix for `C` generate the Euclidean dual `C.euclideanDual`. -/
theorem generatedBy_eq_euclideanDual_of_isParityCheckMatrix {m n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) :
    H.generatedBy = C.euclideanDual := by
  rw [← TauCeti.LinearCode.isGeneratorMatrix_def]
  exact TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH

/-- A full-row-rank parity-check matrix `H` for `C` gives a `Module.Basis` of `C.euclideanDual`
formed by the rows of `H`. -/
noncomputable def dualBasisOfIsParityCheckMatrix {m n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent (ZMod 2) H.row) :
    Module.Basis (Fin m) (ZMod 2) C.euclideanDual :=
  (TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH).basis hli

/-- The `j`-th basis vector of `dualBasisOfIsParityCheckMatrix` is the `j`-th row of `H`. -/
@[simp]
theorem coe_dualBasisOfIsParityCheckMatrix {m n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent (ZMod 2) H.row) (j : Fin m) :
    (dualBasisOfIsParityCheckMatrix hH hli j : Fin n → ZMod 2) = H.row j := by
  simp [dualBasisOfIsParityCheckMatrix]

/-- If `H` is a parity-check matrix for `C` with linearly independent rows, then the rows of `H`
span `C.euclideanDual` (`H.generatedBy = C.euclideanDual`) and the row count satisfies
`m = n - Module.finrank (ZMod 2) C`. -/
theorem isBasis_euclideanDual_of_isParityCheckMatrix {m n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent (ZMod 2) H.row) :
    H.generatedBy = C.euclideanDual ∧ m = n - Module.finrank (ZMod 2) C := by
  refine ⟨generatedBy_eq_euclideanDual_of_isParityCheckMatrix hH, ?_⟩
  simpa only [Fintype.card_fin] using
    TauCeti.LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent hH hli

end ParityCheckManipulation

end Papers.arxiv_2205_11773
