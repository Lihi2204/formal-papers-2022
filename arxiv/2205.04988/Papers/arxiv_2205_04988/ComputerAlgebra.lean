module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Computation of P(n,m),
   the Number of Integer Partitions of n into Exactly m Parts", arXiv:2205.04988 (v4),
   https://arxiv.org/abs/2205.04988v4. Original paper copyright (c) 2022 M. J. Kronenburg, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements, algorithms, and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04988.Algorithms
public import Papers.arxiv_2205_04988.Basic
public import Papers.arxiv_2205_04988.DistinctIdentity
public import Papers.arxiv_2205_04988.ListRecurrences
public import Papers.arxiv_2205_04988.SmallParts

/-!
# Computer Algebra Functions and Unified Partition Routines (`arXiv:2205.04988v4`, Section 7)

Formalization of Section 7 (*Computer Algebra Program*) of M. J. Kronenburg,
*"Computation of $P(n,m)$, the Number of Integer Partitions of $n$ into Exactly $m$ Parts"*
(`arXiv:2205.04988v4`, 2022-06-06), under standard Lean axioms. In `v4`, `PartitionsQList[n]`
computes `[Q(1), ..., Q(n)]` via Merca's algorithm (`partqupdatemerca[n]`, `mercaQArray`), while
Ewell's `Q(n)` update (`partqupdateewell[n]`, `ewellQArray`, `partitionsQListEwell`) remains in
the package and is proved equal to `partitionsQList`.

## Main declarations

- **Computable square-root loop bounds & `P(n)`/`Q(n)` lists (`Papers.arxiv_2205_04988`)**:
  `kmaxEwellTriNat`, `kmaxEwellSqNat`, `kmaxEwellQNat`, `kmaxMercaQNat`, `ewellPArray`,
  `partitionsPList`, `ewellQArray`, `partitionsQListEwell`, `mercaQIncLoop`, `mercaQArray`,
  `mercaQArray_size`, `mercaQArray_getElem!`, `mercaQArray_eq_ewellQArray`, `partitionsQList`,
  `partitionsQListEwell_eq`, and exactness proofs.
- **Unified single-value routines**: `partitionsInPartsP`, `partitionsInPartsP_def`,
  `partitionsInPartsP_eq_card_exactParts`, `partitionsInPartsQ`, `partitionsInPartsQ_def`,
  `partitionsInPartsQ_eq_card_distinctExactParts`.
- **Partition list routines (`P(n, 1)..P(n, n)` and `P(m, m)..P(n, m)`)**:
  `pListNDPAux`, `partitionsInPartsPListN`, `partitionsInPartsPListN_eq_ofFn`,
  `length_partitionsInPartsPListN`, `partitionsInPartsPListN_getElem`,
  `sum_partitionsInPartsPListN`, `partitionsInPartsPList`, `partitionsInPartsPList_zero_right`,
  `partitionsInPartsPList_eq_algo1Array_toList`, `length_partitionsInPartsPList`,
  `partitionsInPartsPList_getElem`.
- **Distinct-part list routines (`Q(n, 1)..Q(n, m_max)` and `Q(m(m+1)/2, m)..Q(n, m)`)**:
  `qMaxParts`, `qMaxParts_eq_kmaxEwellTri`, `qMaxParts_eq_natSqrt`, `le_qMaxParts_iff`,
  `card_distinctExactParts_eq_zero_of_qMaxParts_lt`, `partitionsInPartsQListN`,
  `qListDPAux`, `partitionsInPartsQListDP`, `partitionsInPartsQListDP_eq`,
  `partitionsInPartsQListN_getElem`, `sum_partitionsInPartsQListN`, `partitionsInPartsQList`,
  `partitionsInPartsQList_zero_right`, `length_partitionsInPartsQList`,
  `partitionsInPartsQList_getElem`.
- **Complexity bounds & witnesses**: `pListNDPSteps`, `pListNDPSteps_dp_le`, `pListNDPSteps_le`,
  `pListNDPSteps_isBigO`, `qListDPSteps`, `qListDPSteps_isBigO`, `algo1ListSteps_isBigO`,
  `worstCaseWithCacheSteps_isBigO`, `partitionsInPartsQSteps`, `partitionsInPartsQSteps_isBigO`,
  `partitionsInPartsQWithCacheSteps_isBigO`, `partitionsInPartsQListSteps`,
  `partitionsInPartsQListSteps_isBigO`, `computerAlgebra_witnesses`,
  `computerAlgebraMerca_witnesses`.

## Source correspondence

Section 7 (`mjk34paper.ltx`, lines 366–531):
- `PartitionsPList[n]` (lines 371–375, 439, 461–470): `ewellPArray`, `partitionsPList`.
- `PartitionsQList[n]` (lines 376–380, 440, 471–483): `mercaQIncLoop`, `mercaQArray`,
  `partitionsQList` (using Merca's `partqupdatemerca[n]`, lines 477–483); `ewellQArray` and
  `partitionsQListEwell` cover `partqupdateewell[n]` (lines 471–476).
- `PartitionsInPartsP[n, m]` (lines 381–384, 441–443): `partitionsInPartsP`,
  `partitionsInPartsP_eq_card_exactParts`, `worstCaseWithCacheSteps_isBigO`.
- `PartitionsInPartsQ[n, m]` (lines 385–387, 444–445): `partitionsInPartsQ`,
  `partitionsInPartsQ_eq_card_distinctExactParts`, `partitionsInPartsQSteps_isBigO`,
  `partitionsInPartsQWithCacheSteps_isBigO`.
- `PartitionsInPartsPList[n]` (lines 49–50, 388–391, 446; cf. `partitionsinpartsplist1[n_]`,
  lines 500–511): `pListNDPAux`, `partitionsInPartsPListN`, `partitionsInPartsPListN_eq_ofFn`,
  `partitionsInPartsPListN_getElem`, `sum_partitionsInPartsPListN`, `pListNDPSteps_isBigO`
  (computable single-sweep `O(n^2)` DP variant; `partitionsinpartsplist1[n_]` with
  `ListConvolve` is formalized in `ListConvolve`).
- `PartitionsInPartsPList[n, m]` (lines 49–50, 392–395, 447–449; cf.
  `partitionsinpartsplist1[n_,m_]`, lines 512–521): `partitionsInPartsPList`,
  `partitionsInPartsPList_zero_right`, `partitionsInPartsPList_eq_algo1Array_toList`,
  `length_partitionsInPartsPList`, `partitionsInPartsPList_getElem`, `algo1ListSteps_isBigO`
  (`algo1Array` / `partitionsinpartsp2` `O(n^2)` DP variant; the full `0.21 n^{0.78}` threshold
  and `ListConvolve` branch are formalized in `ListConvolveM`).
- `PartitionsInPartsQList[n]` (lines 396–399, 450, 522–527): `qMaxParts`, `le_qMaxParts_iff`,
  `card_distinctExactParts_eq_zero_of_qMaxParts_lt`, `partitionsInPartsQListN`,
  `partitionsInPartsQListDP`, `partitionsInPartsQListDP_eq`, `qListDPSteps_isBigO`.
- `PartitionsInPartsQList[n, m]` (lines 400–403, 451–452): `partitionsInPartsQList`,
  `partitionsInPartsQList_zero_right`, `length_partitionsInPartsQList`,
  `partitionsInPartsQList_getElem`, `partitionsInPartsQListSteps_isBigO`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Asymptotics Finset

namespace Papers.arxiv_2205_04988

open Nat.Partition

/-! ### Computable Square-Root Bounds and Ewell `P(n)` / `Q(n)` Lists -/

private lemma two_mul_tri_nat_ca (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma le_natSqrt_sub_div_iff (a b c n k : ℕ) (hb : 0 < b)
    (hsq : (2 * b * k + 1) ^ 2 ≤ a * n + 1 ↔ c ≤ n) :
    c ≤ n ↔ k ≤ (Nat.sqrt (a * n + 1) - 1) / (2 * b) := by
  have h1 : 1 ≤ Nat.sqrt (a * n + 1) := Nat.le_sqrt.mpr (by omega)
  have h2 : k ≤ (Nat.sqrt (a * n + 1) - 1) / (2 * b) ↔
      2 * b * k + 1 ≤ Nat.sqrt (a * n + 1) := by
    rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]; omega
  rw [h2, Nat.le_sqrt, ← sq, hsq]

/-- Computable `Nat.sqrt` formula `(Nat.sqrt (8 * n + 1) - 1) / 2` for `kmaxEwellTri n`. -/
def kmaxEwellTriNat (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- Definitional unfolding of `kmaxEwellTriNat`. -/
theorem kmaxEwellTriNat_def (n : ℕ) : kmaxEwellTriNat n = (Nat.sqrt (8 * n + 1) - 1) / 2 := rfl

@[simp] theorem kmaxEwellTriNat_zero : kmaxEwellTriNat 0 = 0 := by decide

/-- `kmaxEwellTriNat n` equals `kmaxEwellTri n` for all `n : ℕ`. -/
theorem kmaxEwellTriNat_eq (n : ℕ) : kmaxEwellTriNat n = kmaxEwellTri n := by
  have hiff (k : ℕ) : k ≤ kmaxEwellTriNat n ↔ k ≤ kmaxEwellTri n := by
    rw [← tri_le_iff_le_kmaxEwellTri, kmaxEwellTriNat_def]
    have h2 := two_mul_tri_nat_ca k
    have hsq : (2 * 1 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    exact (le_natSqrt_sub_div_iff 8 1 (k * (k + 1) / 2) n k (by decide)
      (by rw [hsq]; omega)).symm
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Computable `Nat.sqrt` formula `Nat.sqrt (n / 2)` for `kmaxEwellSq n`. -/
def kmaxEwellSqNat (n : ℕ) : ℕ := Nat.sqrt (n / 2)

/-- Definitional unfolding of `kmaxEwellSqNat`. -/
theorem kmaxEwellSqNat_def (n : ℕ) : kmaxEwellSqNat n = Nat.sqrt (n / 2) := rfl

@[simp] theorem kmaxEwellSqNat_zero : kmaxEwellSqNat 0 = 0 := by decide

/-- `kmaxEwellSqNat n` equals `kmaxEwellSq n` for all `n : ℕ`. -/
theorem kmaxEwellSqNat_eq (n : ℕ) : kmaxEwellSqNat n = kmaxEwellSq n := by
  have hiff (k : ℕ) : k ≤ kmaxEwellSqNat n ↔ k ≤ kmaxEwellSq n := by
    rw [← two_mul_sq_le_iff_le_kmaxEwellSq, kmaxEwellSqNat_def, Nat.le_sqrt, ← sq]
    omega
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Computable `Nat.sqrt` formula `(Nat.sqrt (12 * n + 1) - 1) / 6` for `kmaxEwellQ n`. -/
def kmaxEwellQNat (n : ℕ) : ℕ := (Nat.sqrt (12 * n + 1) - 1) / 6

/-- Definitional unfolding of `kmaxEwellQNat`. -/
theorem kmaxEwellQNat_def (n : ℕ) : kmaxEwellQNat n = (Nat.sqrt (12 * n + 1) - 1) / 6 := rfl

@[simp] theorem kmaxEwellQNat_zero : kmaxEwellQNat 0 = 0 := by decide

/-- `kmaxEwellQNat n` equals `kmaxEwellQ n` for all `n : ℕ`. -/
theorem kmaxEwellQNat_eq (n : ℕ) : kmaxEwellQNat n = kmaxEwellQ n := by
  have hiff (k : ℕ) : k ≤ kmaxEwellQNat n ↔ k ≤ kmaxEwellQ n := by
    rw [← two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ, kmaxEwellQNat_def]
    have hsq : (2 * 3 * k + 1) ^ 2 = 12 * (k * (3 * k + 1)) + 1 := by ring
    exact (le_natSqrt_sub_div_iff 12 3 (k * (3 * k + 1)) n k (by decide)
      (by rw [hsq]; omega)).symm
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Computable `Nat.sqrt` formula `Nat.sqrt (n / 3)` for `kmaxMercaQ n`. -/
def kmaxMercaQNat (n : ℕ) : ℕ := Nat.sqrt (n / 3)

/-- Definitional unfolding of `kmaxMercaQNat`. -/
theorem kmaxMercaQNat_def (n : ℕ) : kmaxMercaQNat n = Nat.sqrt (n / 3) := rfl

/-- Base case `kmaxMercaQNat 0 = 0`. -/
@[simp] theorem kmaxMercaQNat_zero : kmaxMercaQNat 0 = 0 := by decide

/-- `kmaxMercaQNat n` equals `kmaxMercaQ n` for all `n : ℕ`. -/
theorem kmaxMercaQNat_eq (n : ℕ) : kmaxMercaQNat n = kmaxMercaQ n := by
  have hiff (k : ℕ) : k ≤ kmaxMercaQNat n ↔ k ≤ kmaxMercaQ n := by
    rw [← three_mul_sq_le_iff_le_kmaxMercaQ, kmaxMercaQNat_def, Nat.le_sqrt, ← sq]
    omega
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Helper summing one arithmetic-progression triangular branch in Ewell's recurrence on `a`. -/
def ewellTriBranch (a : Array ℕ) (i b T : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (T + 1),
    if (b + 8 * t) * (b + 8 * t + 1) / 2 ≤ i then
      (a[(i - (b + 8 * t) * (b + 8 * t + 1) / 2) / 4]! : ℤ)
    else 0

/-- Definitional unfolding of `ewellTriBranch`. -/
theorem ewellTriBranch_def (a : Array ℕ) (i b T : ℕ) :
    ewellTriBranch a i b T =
      ∑ t ∈ Finset.range (T + 1),
        if (b + 8 * t) * (b + 8 * t + 1) / 2 ≤ i then
          (a[(i - (b + 8 * t) * (b + 8 * t + 1) / 2) / 4]! : ℤ)
        else 0 := rfl

/-- Cached array `[P(0), P(1), ..., P(n)]` computed via Ewell's split mod-`4` recurrence. -/
def ewellPArray : ℕ → Array ℕ
  | 0 => #[1]
  | n + 1 =>
    let a := ewellPArray n
    let i := n + 1
    let p := ewellStartPair ⟨i % 4, Nat.mod_lt i (by decide)⟩
    let T := kmaxEwellTriNat i
    let s₁ := ewellTriBranch a i p.1 T
    let s₂ := ewellTriBranch a i p.2 T
    let sqSum : ℤ := ∑ k ∈ Finset.Icc 1 (kmaxEwellSqNat i),
      (-1 : ℤ) ^ k * (a[i - 2 * k ^ 2]! : ℤ)
    a.push (s₁ + s₂ - 2 * sqSum).toNat

@[simp] theorem ewellPArray_zero : ewellPArray 0 = #[1] := rfl

/-- Definitional step of `ewellPArray` at `n + 1`. -/
theorem ewellPArray_succ (n : ℕ) :
    ewellPArray (n + 1) =
      let a := ewellPArray n
      let i := n + 1
      let p := ewellStartPair ⟨i % 4, Nat.mod_lt i (by decide)⟩
      let T := kmaxEwellTriNat i
      let s₁ := ewellTriBranch a i p.1 T
      let s₂ := ewellTriBranch a i p.2 T
      let sqSum : ℤ := ∑ k ∈ Finset.Icc 1 (kmaxEwellSqNat i),
        (-1 : ℤ) ^ k * (a[i - 2 * k ^ 2]! : ℤ)
      a.push (s₁ + s₂ - 2 * sqSum).toNat := rfl

private lemma getElem!_of_lt_ca (xs : Array ℕ) {i : ℕ} (hi : i < xs.size) : xs[i]! = xs[i] := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

private lemma getElem!_push_lt (xs : Array ℕ) (x : ℕ) {i : ℕ} (hi : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_of_lt_ca _ (by rw [Array.size_push]; omega), getElem!_of_lt_ca _ hi,
    Array.getElem_push_lt hi]

private lemma getElem!_push_eq (xs : Array ℕ) (x : ℕ) : (xs.push x)[xs.size]! = x := by
  rw [getElem!_of_lt_ca _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]

/-- Size of `ewellPArray n` is `n + 1`. -/
@[simp, grind =] theorem ewellPArray_size (n : ℕ) : (ewellPArray n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ewellPArray]; simp [ih]

private lemma ewellTriBranch_eq {i b T : ℕ} (hT : T = kmaxEwellTri i)
    {a : Array ℕ} (ha : ∀ j ≤ i - 1, a[j]! = Fintype.card j.Partition) (hi : 1 ≤ i) :
    ewellTriBranch a i b T =
      ∑ t ∈ (Finset.range (i + 1)).filter (fun t ↦ (b + 8 * t) * (b + 8 * t + 1) / 2 ≤ i),
        (Fintype.card ((i - (b + 8 * t) * (b + 8 * t + 1) / 2) / 4).Partition : ℤ) := by
  have hcongr : ewellTriBranch a i b T = ∑ t ∈ Finset.range (T + 1),
      if (b + 8 * t) * (b + 8 * t + 1) / 2 ≤ i then
        (Fintype.card ((i - (b + 8 * t) * (b + 8 * t + 1) / 2) / 4).Partition : ℤ)
      else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with hle
    · have hidx : (i - (b + 8 * t) * (b + 8 * t + 1) / 2) / 4 ≤ i - 1 := by omega
      rw [ha _ hidx]
    · rfl
  rw [hcongr, ← Finset.sum_filter]
  refine Finset.sum_subset (Finset.filter_subset_filter _
    (Finset.range_mono (Nat.succ_le_succ (hT ▸ kmaxEwellTri_le i)))) fun t ht hnot ↦ ?_
  exfalso; apply hnot; rw [Finset.mem_filter] at ht ⊢; refine ⟨Finset.mem_range.mpr ?_, ht.2⟩
  have hle := (tri_le_iff_le_kmaxEwellTri i (b + 8 * t)).mp ht.2
  rw [← hT] at hle; omega

/-- Exactness of `ewellPArray n`: `(ewellPArray n)[j]! = Fintype.card j.Partition` for `j ≤ n`. -/
theorem ewellPArray_getElem! {n j : ℕ} (hj : j ≤ n) :
    (ewellPArray n)[j]! = Fintype.card j.Partition := by
  induction n generalizing j with
  | zero => have hj0 : j = 0 := by omega
            subst hj0; simp [Fintype.card_unique]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hsz : j < (ewellPArray n).size := by rw [ewellPArray_size]; omega
      rw [ewellPArray, getElem!_push_lt _ _ hsz]; exact ih (Nat.lt_succ_iff.mp hlt)
    · have hsz : (ewellPArray n).size = n + 1 := ewellPArray_size n
      have hpush : ∀ v : ℕ, ((ewellPArray n).push v)[n + 1]! = v := fun v ↦
        (congrArg (fun k ↦ ((ewellPArray n).push v)[k]!) hsz.symm).trans (getElem!_push_eq _ v)
      rw [ewellPArray, hpush]
      have hs1 := ewellTriBranch_eq (b := (ewellStartPair ⟨(n + 1) % 4,
        Nat.mod_lt (n + 1) (by decide)⟩).1) (kmaxEwellTriNat_eq (n + 1))
        (fun j hj ↦ ih hj) (by omega)
      have hs2 := ewellTriBranch_eq (b := (ewellStartPair ⟨(n + 1) % 4,
        Nat.mod_lt (n + 1) (by decide)⟩).2) (kmaxEwellTriNat_eq (n + 1))
        (fun j hj ↦ ih hj) (by omega)
      have hsq : ∑ k ∈ Finset.Icc 1 (kmaxEwellSqNat (n + 1)),
            (-1 : ℤ) ^ k * ((ewellPArray n)[n + 1 - 2 * k ^ 2]! : ℤ) =
          ∑ k ∈ Finset.Icc 1 (kmaxEwellSq (n + 1)),
            (-1 : ℤ) ^ k * (Fintype.card (n + 1 - 2 * k ^ 2).Partition : ℤ) := by
        rw [kmaxEwellSqNat_eq]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkk : 1 ≤ k ^ 2 := one_le_pow₀ hk1
        rw [ih (by omega)]
      rw [hs1, hs2, hsq, ← card_partition_eq_ewell_split (n + 1)]
      exact Int.toNat_natCast _

/-- Computable list `[P(1), P(2), ..., P(n)]` via Ewell's recurrence (`PartitionsPList[n]`,
lines 371–375, 439). -/
def partitionsPList (n : ℕ) : List ℕ := (ewellPArray n).toList.drop 1

/-- Definitional unfolding of `partitionsPList`. -/
theorem partitionsPList_def (n : ℕ) : partitionsPList n = (ewellPArray n).toList.drop 1 := rfl

@[simp] theorem length_partitionsPList (n : ℕ) : (partitionsPList n).length = n := by
  simp [partitionsPList_def]

/-- Element specification for `partitionsPList n`: entry `i` (`i < n`) equals `P(i + 1)`. -/
theorem partitionsPList_getElem {n i : ℕ} (hi : i < (partitionsPList n).length) :
    (partitionsPList n)[i] = Fintype.card (i + 1).Partition := by
  have hin : i < n := by simpa using hi
  have hsz : 1 + i < (ewellPArray n).size := by rw [ewellPArray_size]; omega
  simp only [partitionsPList_def, List.getElem_drop, Array.getElem_toList]
  rw [← getElem!_of_lt_ca _ hsz, ewellPArray_getElem! (by omega), add_comm]

/-- Cached array `[Q(0), Q(1), ..., Q(n)]` computed via Ewell's `Q(n)` recurrence. -/
def ewellQArray (n : ℕ) : Array ℕ :=
  let pArr := ewellPArray n
  Array.ofFn fun i : Fin (n + 1) ↦
    let K := kmaxEwellQNat i.1
    let base : ℤ := (pArr[i.1]! : ℤ)
    let paired : ℤ := ∑ k ∈ Finset.Icc 1 K, (-1 : ℤ) ^ k *
      ((pArr[i.1 - k * (3 * k - 1)]! : ℤ) + (pArr[i.1 - k * (3 * k + 1)]! : ℤ))
    let tail : ℤ :=
      let k := K + 1
      if k * (3 * k - 1) ≤ i.1 then (-1 : ℤ) ^ K * (pArr[i.1 - k * (3 * k - 1)]! : ℤ) else 0
    (base + paired - tail).toNat

/-- Size of `ewellQArray n` is `n + 1`. -/
@[simp, grind =] theorem ewellQArray_size (n : ℕ) : (ewellQArray n).size = n + 1 := by
  simp [ewellQArray]

/-- Exactness of `ewellQArray n`: `(ewellQArray n)[j]! = #(distincts j)` for `j ≤ n`. -/
theorem ewellQArray_getElem! {n j : ℕ} (hj : j ≤ n) :
    (ewellQArray n)[j]! = #(distincts j) := by
  have hsz : j < (ewellQArray n).size := by simp [hj]
  rw [getElem!_of_lt_ca _ hsz]
  simp only [ewellQArray, Array.getElem_ofFn]
  have hrew : ∀ m ≤ n, (ewellPArray n)[m]! = Fintype.card m.Partition := fun m hm ↦
    ewellPArray_getElem! hm
  have h1 := hrew j hj
  have h2 : ∑ k ∈ Finset.Icc 1 (kmaxEwellQNat j), (-1 : ℤ) ^ k *
        (((ewellPArray n)[j - k * (3 * k - 1)]! : ℤ) +
         ((ewellPArray n)[j - k * (3 * k + 1)]! : ℤ)) =
      ∑ k ∈ Finset.Icc 1 (kmaxEwellQ j), (-1 : ℤ) ^ k *
        ((Fintype.card (j - k * (3 * k - 1)).Partition : ℤ) +
         (Fintype.card (j - k * (3 * k + 1)).Partition : ℤ)) := by
    rw [kmaxEwellQNat_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrew _ (by omega), hrew _ (by omega)]
  have h3 : (if (kmaxEwellQNat j + 1) * (3 * (kmaxEwellQNat j + 1) - 1) ≤ j then
        (-1 : ℤ) ^ kmaxEwellQNat j *
          ((ewellPArray n)[j - (kmaxEwellQNat j + 1) * (3 * (kmaxEwellQNat j + 1) - 1)]! : ℤ)
      else 0) =
      (if (kmaxEwellQ j + 1) * (3 * (kmaxEwellQ j + 1) - 1) ≤ j then
        (-1 : ℤ) ^ kmaxEwellQ j *
          (Fintype.card (j - (kmaxEwellQ j + 1) * (3 * (kmaxEwellQ j + 1) - 1)).Partition : ℤ)
      else 0) := by
    rw [kmaxEwellQNat_eq]; split_ifs with h
    · rw [hrew _ (by omega)]
    · rfl
  rw [h1, h2, h3, ← card_distincts_eq_ewell_kmax j]; exact Int.toNat_natCast _

/-- Computable list `[Q(1), Q(2), ..., Q(n)]` via Ewell's recurrence (`partqupdateewell[n]`,
lines 471–476). -/
def partitionsQListEwell (n : ℕ) : List ℕ := (ewellQArray n).toList.drop 1

/-- Definitional unfolding of `partitionsQListEwell`. -/
theorem partitionsQListEwell_def (n : ℕ) :
    partitionsQListEwell n = (ewellQArray n).toList.drop 1 := rfl

/-- Length of `partitionsQListEwell n` is `n`. -/
@[simp] theorem length_partitionsQListEwell (n : ℕ) : (partitionsQListEwell n).length = n := by
  simp [partitionsQListEwell_def]

/-- Element specification for `partitionsQListEwell n`: entry `i` (`i < n`) equals `Q(i + 1)`. -/
theorem partitionsQListEwell_getElem {n i : ℕ} (hi : i < (partitionsQListEwell n).length) :
    (partitionsQListEwell n)[i] = #(distincts (i + 1)) := by
  have hin : i < n := by simpa using hi
  have hsz : 1 + i < (ewellQArray n).size := by rw [ewellQArray_size]; omega
  simp only [partitionsQListEwell_def, List.getElem_drop, Array.getElem_toList]
  rw [← getElem!_of_lt_ca _ hsz, ewellQArray_getElem! (by omega), add_comm]

/-- Inner loop of `partqupdatemerca[n]` (lines 479–480), decrementing 1-based `kk` by `6 * k - 3`
and accumulating `(-1)^k * a[kk' - 1]!` over `rem` steps starting at `k`. -/
def mercaQIncLoop (a : Array ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, _, acc => acc
  | rem + 1, k, kk, acc =>
    let kk' := kk - (6 * k - 3)
    mercaQIncLoop a rem (k + 1) kk' (acc + (-1 : ℤ) ^ k * (a[kk' - 1]! : ℤ))

/-- Base case `mercaQIncLoop a 0 k kk acc = acc`. -/
@[simp] theorem mercaQIncLoop_zero (a : Array ℕ) (k kk : ℕ) (acc : ℤ) :
    mercaQIncLoop a 0 k kk acc = acc := rfl

private lemma mercaQIncLoop_spec (a : Array ℕ) (i k rem kk : ℕ) (acc : ℤ)
    (hk : 1 ≤ k) (hrem : k - 1 + rem = kmaxMercaQNat i)
    (hkk : kk = i + 1 - 3 * (k - 1) ^ 2) :
    mercaQIncLoop a rem k kk acc =
      acc + ∑ j ∈ Finset.Ico k (kmaxMercaQNat i + 1),
        (-1 : ℤ) ^ j * (a[i - 3 * j ^ 2]! : ℤ) := by
  induction rem generalizing k kk acc with
  | zero =>
    have hK : k = kmaxMercaQNat i + 1 := by omega
    subst hK; simp [mercaQIncLoop]
  | succ rem ih =>
    rw [mercaQIncLoop]
    have hk_le : 3 * k ^ 2 ≤ i :=
      (three_mul_sq_le_iff_le_kmaxMercaQ i k).mpr (by rw [← kmaxMercaQNat_eq]; omega)
    have hstep_eq : 3 * (k - 1) ^ 2 + (6 * k - 3) = 3 * k ^ 2 := by
      rcases k with _ | j; · omega
      rw [Nat.add_sub_cancel, show 6 * (j + 1) - 3 = 6 * j + 3 by omega]; ring
    have hkk'_eq : kk - (6 * k - 3) = i + 1 - 3 * k ^ 2 := by omega
    have hidx : kk - (6 * k - 3) - 1 = i - 3 * k ^ 2 := by omega
    have hih := ih (k + 1) (kk - (6 * k - 3))
      (acc + (-1 : ℤ) ^ k * (a[kk - (6 * k - 3) - 1]! : ℤ))
      (by omega) (by omega) (by simpa using hkk'_eq)
    rw [hih, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < kmaxMercaQNat i + 1), hidx,
      add_assoc]

/-- Cached array `[Q(0), Q(1), ..., Q(n)]` computed via Merca's `Q(n)` recurrence
(`partqupdatemerca[n]`, lines 477–483). -/
def mercaQArray : ℕ → Array ℕ
  | 0 => #[1]
  | n + 1 =>
    let a := mercaQArray n
    let i := n + 1
    let K := kmaxMercaQNat i
    let acc := mercaQIncLoop a K 1 (i + 1) 0
    a.push (-2 * acc + (mercaS i : ℤ)).toNat

/-- Base case `mercaQArray 0 = #[1]`. -/
@[simp] theorem mercaQArray_zero : mercaQArray 0 = #[1] := rfl

/-- Definitional step of `mercaQArray` at `n + 1`. -/
theorem mercaQArray_succ (n : ℕ) :
    mercaQArray (n + 1) =
      let a := mercaQArray n
      let i := n + 1
      let K := kmaxMercaQNat i
      let acc := mercaQIncLoop a K 1 (i + 1) 0
      a.push (-2 * acc + (mercaS i : ℤ)).toNat := rfl

/-- Size of `mercaQArray n` is `n + 1`. -/
@[simp, grind =] theorem mercaQArray_size (n : ℕ) : (mercaQArray n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mercaQArray_succ]; simp [ih]

/-- Exactness of `mercaQArray n`: `(mercaQArray n)[j]! = #(distincts j)` for `j ≤ n`. -/
theorem mercaQArray_getElem! {n j : ℕ} (hj : j ≤ n) :
    (mercaQArray n)[j]! = #(distincts j) := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    have h0 : (#(distincts 0) : ℤ) = 1 := by simp [card_distincts_eq_merca_kmax 0]
    rw [show (mercaQArray 0)[0]! = 1 by decide]
    exact_mod_cast h0.symm
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hsz : j < (mercaQArray n).size := by rw [mercaQArray_size]; omega
      rw [mercaQArray_succ, getElem!_push_lt _ _ hsz]
      exact ih (Nat.lt_succ_iff.mp hlt)
    · have hsz : (mercaQArray n).size = n + 1 := mercaQArray_size n
      have hpush : ∀ v : ℕ, ((mercaQArray n).push v)[n + 1]! = v := fun v ↦
        (congrArg (fun k ↦ ((mercaQArray n).push v)[k]!) hsz.symm).trans
          (getElem!_push_eq _ v)
      rw [mercaQArray_succ, hpush]
      have hloop := mercaQIncLoop_spec (mercaQArray n) (n + 1) 1 (kmaxMercaQNat (n + 1))
        (n + 2) 0 le_rfl (by omega) rfl
      simp only [zero_add] at hloop
      have hIco : Finset.Ico 1 (kmaxMercaQNat (n + 1) + 1) =
          Finset.Icc 1 (kmaxMercaQ (n + 1)) := by
        rw [kmaxMercaQNat_eq]; ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      have hsum : ∑ k ∈ Finset.Ico 1 (kmaxMercaQNat (n + 1) + 1),
            (-1 : ℤ) ^ k * ((mercaQArray n)[n + 1 - 3 * k ^ 2]! : ℤ) =
          ∑ k ∈ Finset.Icc 1 (kmaxMercaQ (n + 1)),
            (-1 : ℤ) ^ k * (#(distincts (n + 1 - 3 * k ^ 2)) : ℤ) := by
        rw [hIco]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ hk1
        rw [ih (by omega)]
      rw [hloop, hsum, show -2 * ∑ k ∈ Finset.Icc 1 (kmaxMercaQ (n + 1)),
            (-1 : ℤ) ^ k * (#(distincts (n + 1 - 3 * k ^ 2)) : ℤ) + (mercaS (n + 1) : ℤ) =
          (mercaS (n + 1) : ℤ) - 2 * ∑ k ∈ Finset.Icc 1 (kmaxMercaQ (n + 1)),
            (-1 : ℤ) ^ k * (#(distincts (n + 1 - 3 * k ^ 2)) : ℤ) by ring,
        ← card_distincts_eq_merca_kmax (n + 1)]
      exact Int.toNat_natCast _

/-- `mercaQArray n` agrees with `ewellQArray n` for all `n : ℕ`. -/
theorem mercaQArray_eq_ewellQArray (n : ℕ) : mercaQArray n = ewellQArray n := by
  refine Array.ext (by rw [mercaQArray_size, ewellQArray_size]) fun j hj1 hj2 ↦ ?_
  have hj : j ≤ n := by rw [mercaQArray_size] at hj1; omega
  rw [← getElem!_of_lt_ca _ hj1, ← getElem!_of_lt_ca _ hj2,
    mercaQArray_getElem! hj, ewellQArray_getElem! hj]

/-- Computable list `[Q(1), Q(2), ..., Q(n)]` via Merca's recurrence (`PartitionsQList[n]`,
lines 376–380, 440, 477–483). -/
def partitionsQList (n : ℕ) : List ℕ := (mercaQArray n).toList.drop 1

/-- Definitional unfolding of `partitionsQList` in terms of `mercaQArray`. -/
theorem partitionsQList_merca_def (n : ℕ) :
    partitionsQList n = (mercaQArray n).toList.drop 1 := rfl

/-- Equivalence of `partitionsQList` with Ewell's `(ewellQArray n).toList.drop 1`. -/
theorem partitionsQList_def (n : ℕ) : partitionsQList n = (ewellQArray n).toList.drop 1 := by
  rw [partitionsQList_merca_def, mercaQArray_eq_ewellQArray]

@[simp] theorem length_partitionsQList (n : ℕ) : (partitionsQList n).length = n := by
  simp [partitionsQList_merca_def]

/-- Element specification for `partitionsQList n`: entry `i` (`i < n`) equals `Q(i + 1)`. -/
theorem partitionsQList_getElem {n i : ℕ} (hi : i < (partitionsQList n).length) :
    (partitionsQList n)[i] = #(distincts (i + 1)) := by
  have hin : i < n := by simpa using hi
  have hsz : 1 + i < (mercaQArray n).size := by rw [mercaQArray_size]; omega
  simp only [partitionsQList_merca_def, List.getElem_drop, Array.getElem_toList]
  rw [← getElem!_of_lt_ca _ hsz, mercaQArray_getElem! (by omega), add_comm]

/-- `partitionsQListEwell n` agrees with `partitionsQList n` for all `n : ℕ`. -/
theorem partitionsQListEwell_eq (n : ℕ) : partitionsQListEwell n = partitionsQList n := by
  rw [partitionsQListEwell_def, partitionsQList_def]

/-! ### Unified `PartitionsInPartsP[n, m]` and `PartitionsInPartsQ[n, m]` -/

/-- Combined algorithm (`PartitionsInPartsP[n, m]`, lines 441–443) computing `P(n, m)`:
handles boundary cases `n = m = 0`, `m = 0 ∨ n < m`, `n = m`, uses `smallPartsFormula` for
`1 ≤ m ≤ 6`, Algorithm 1 for `100 * m^2 ≤ 729 * n` (`m ≤ 2.7 * √n`), and Algorithm 2 backed by
cached `ewellPArray (n - m)` above the practical threshold. -/
def partitionsInPartsP (n m : ℕ) : ℕ :=
  if n = 0 ∧ m = 0 then 1
  else if m = 0 ∨ n < m then 0
  else if n = m then 1
  else if m ≤ 6 then smallPartsFormula n m
  else if 100 * m ^ 2 ≤ 729 * n then algo1 n m
  else let pArr := ewellPArray (n - m); (algo2 (fun k ↦ pArr[k]!) n m).toNat

/-- Definitional unfolding of `partitionsInPartsP`. -/
theorem partitionsInPartsP_def (n m : ℕ) :
    partitionsInPartsP n m =
      if n = 0 ∧ m = 0 then 1
      else if m = 0 ∨ n < m then 0
      else if n = m then 1
      else if m ≤ 6 then smallPartsFormula n m
      else if 100 * m ^ 2 ≤ 729 * n then algo1 n m
      else let pArr := ewellPArray (n - m); (algo2 (fun k ↦ pArr[k]!) n m).toNat := rfl

@[simp] theorem partitionsInPartsP_zero_zero : partitionsInPartsP 0 0 = 1 := rfl

/-- Exactness of the combined algorithm `partitionsInPartsP` for all `n, m : ℕ`:
`partitionsInPartsP n m = P(n, m)`. -/
theorem partitionsInPartsP_eq_card_exactParts (n m : ℕ) :
    partitionsInPartsP n m = #(exactParts n m) := by
  rw [partitionsInPartsP_def]
  split_ifs with h0 hb heq hm6 hthresh
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rcases hb with rfl | hlt
    · rw [card_exactParts_zero_right]; split_ifs with hn
      · exact absurd ⟨hn, rfl⟩ h0
      · rfl
    · rw [card_exactParts_eq_zero_of_lt hlt]
  · subst heq; simp
  · push Not at hb
    exact smallPartsFormula_eq_card_exactParts (by omega) (Nat.pos_of_ne_zero hb.1) hm6
  · exact algo1_eq_card_exactParts n m
  · push Not at hb
    have ha2 := algo2_eq_card_exactParts (P := fun k ↦ (ewellPArray (n - m))[k]!)
      (n := n) (m := m) (Nat.pos_of_ne_zero hb.1) hb.2 fun k hk ↦ ewellPArray_getElem! hk
    dsimp only; rw [ha2, Int.toNat_natCast]

/-- Combined algorithm (`PartitionsInPartsQ[n, m]`, lines 444–445) computing `Q(n, m)` via
`Q(n, m) = P(n - m(m - 1)/2, m)`. -/
def partitionsInPartsQ (n m : ℕ) : ℕ :=
  if n - m * (m - 1) / 2 < m then 0 else partitionsInPartsP (n - m * (m - 1) / 2) m

/-- Definitional unfolding of `partitionsInPartsQ`. -/
theorem partitionsInPartsQ_def (n m : ℕ) :
    partitionsInPartsQ n m =
      if n - m * (m - 1) / 2 < m then 0 else partitionsInPartsP (n - m * (m - 1) / 2) m := rfl

/-- Exactness of `partitionsInPartsQ` for all `n, m : ℕ`:
`partitionsInPartsQ n m = Q(n, m)`. -/
theorem partitionsInPartsQ_eq_card_distinctExactParts (n m : ℕ) :
    partitionsInPartsQ n m = #(distinctExactParts n m) := by
  rw [partitionsInPartsQ_def, card_distinctExactParts_eq_card_exactParts]
  split_ifs with hlt
  · rw [card_exactParts_eq_zero_of_lt hlt]
  · exact partitionsInPartsP_eq_card_exactParts _ _

/-! ### Partition List Routines (`PartitionsInPartsPList` and `PartitionsInPartsQList`) -/

/-- Tail-recursive `O(n^2)` DP sweep helper for `partitionsInPartsPListN`, applying
`dpPass i (n - i)` for `rem` steps and accumulating `P(n, i)`. -/
def pListNDPAux (n i : ℕ) : ℕ → Array ℕ → List ℕ → List ℕ
  | 0, _, acc => acc.reverse
  | rem + 1, a, acc =>
    let a' := dpPass i (n - i) a
    pListNDPAux n (i + 1) rem a' (a'[n - i]! :: acc)

/-- Computable `O(n^2)` list `[P(n, 1), P(n, 2), ..., P(n, n)]` of partition counts of `n` into
`1 .. n` parts (`PartitionsInPartsPList[n]`, lines 49–50, 388–391, 446). Note: this module
implements the single `dpPass` sweep with `≤ n^2 / 4` DP additions, while the exact FFT-tuned
`ListConvolve` splitting (`partitionsinpartsplist1[n_]`, lines 500–511) is formalized and proved
equal in `ListConvolve` (`partitionsInPartsPListNConvolve`). -/
def partitionsInPartsPListN (n : ℕ) : List ℕ :=
  if n = 0 then [] else pListNDPAux n 2 (n - 1) (Array.replicate n 1) [1]

/-- Definitional unfolding of `partitionsInPartsPListN`. -/
theorem partitionsInPartsPListN_def (n : ℕ) :
    partitionsInPartsPListN n =
      if n = 0 then [] else pListNDPAux n 2 (n - 1) (Array.replicate n 1) [1] := rfl

@[simp] theorem partitionsInPartsPListN_zero : partitionsInPartsPListN 0 = [] := rfl

private lemma pListNDPAux_spec (n i rem : ℕ) (hi2 : 2 ≤ i) (hbound_le : i - 1 + rem ≤ n)
    (a : Array ℕ) (hsz : a.size = n) (acc : List ℕ) (hacc : acc.length = i - 1)
    (hacc_eq : ∀ k : ℕ, (hk : k < i - 1) →
      acc[i - 2 - k]'(by omega) = #(exactParts n (k + 1)))
    (ha : ∀ p ≤ n - (i - 1), a[p]! = #(exactParts (p + (i - 1)) (i - 1))) :
    pListNDPAux n i rem a acc =
      List.ofFn (fun j : Fin (i - 1 + rem) ↦ #(exactParts n (j.1 + 1))) := by
  induction rem generalizing i a acc with
  | zero =>
    unfold pListNDPAux; refine List.ext_getElem (by simp [hacc]) fun k hk1 hk2 ↦ ?_
    have hk_lt : k < i - 1 := by simpa using hk2
    rw [List.getElem_reverse, List.getElem_ofFn]; dsimp only
    simpa only [show acc.length - 1 - k = i - 2 - k by omega] using hacc_eq k hk_lt
  | succ rem ih =>
    unfold pListNDPAux; dsimp only
    have hin : i ≤ n := by omega
    have hbound : n - i < a.size := by rw [hsz]; omega
    have hdp := dpPass_spec (by omega : 1 ≤ i) hbound fun p hp ↦ ha p (by omega)
    have hval : (dpPass i (n - i) a)[n - i]! = #(exactParts n i) := by
      rw [hdp (n - i) le_rfl, Nat.sub_add_cancel hin]
    have hacc_eq' : ∀ k (hk : k < i), ((dpPass i (n - i) a)[n - i]! :: acc)[i - 1 - k]'(by
        simp [hacc]) = #(exactParts n (k + 1)) := by
      intro k hk
      by_cases hke : k = i - 1
      · subst hke; simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [hval, show i - 1 + 1 = i by omega]
      · have hlt : k < i - 1 := by omega
        have hidx : i - 1 - k = (i - 2 - k) + 1 := by omega
        simp_rw [hidx]; exact hacc_eq k hlt
    have hres := ih (i + 1) (by omega) (by omega) (dpPass i (n - i) a) (by simp [hsz])
      ((dpPass i (n - i) a)[n - i]! :: acc) (by simp [hacc]; omega) hacc_eq'
      (fun p hp ↦ by simpa using hdp p hp)
    refine hres.trans (List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_)
    rw [List.getElem_ofFn, List.getElem_ofFn]

/-- Exact specification `partitionsInPartsPListN n = List.ofFn fun i : Fin n ↦ P(n, i + 1)`. -/
theorem partitionsInPartsPListN_eq_ofFn (n : ℕ) :
    partitionsInPartsPListN n = List.ofFn fun i : Fin n ↦ #(exactParts n (i.1 + 1)) := by
  rw [partitionsInPartsPListN_def]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right (fun h ↦ absurd h hn.ne')]
    have ha0 : ∀ p ≤ n - (2 - 1),
        (Array.replicate n 1)[p]! = #(exactParts (p + (2 - 1)) (2 - 1)) := by
      intro p hp
      rw [getElem!_of_lt_ca _ (by simp; omega), Array.getElem_replicate, card_exactParts_one]
      simp
    have h1eq : (1 : ℕ) = #(exactParts n 1) := by simp [card_exactParts_one, hn.ne']
    rw [pListNDPAux_spec n 2 (n - 1) le_rfl (by omega) (Array.replicate n 1) (by simp) [1] rfl
      (fun k hk ↦ by have : k = 0 := by omega
                     subst this; exact h1eq) ha0]
    refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]

@[simp] theorem length_partitionsInPartsPListN (n : ℕ) :
    (partitionsInPartsPListN n).length = n := by simp [partitionsInPartsPListN_eq_ofFn]

/-- Element specification for `partitionsInPartsPListN n`: entry `i` (`i < n`) equals
`P(n, i + 1)`. -/
theorem partitionsInPartsPListN_getElem {n i : ℕ} (hi : i < (partitionsInPartsPListN n).length) :
    (partitionsInPartsPListN n)[i] = #(exactParts n (i + 1)) := by
  simp only [partitionsInPartsPListN_eq_ofFn, List.getElem_ofFn]

/-- Summing `partitionsInPartsPListN n` for `1 ≤ n` recovers the total partition count `P(n)`. -/
theorem sum_partitionsInPartsPListN {n : ℕ} (hn : 1 ≤ n) :
    (partitionsInPartsPListN n).sum = Fintype.card n.Partition := by
  rw [partitionsInPartsPListN_eq_ofFn, List.sum_ofFn, ← sum_card_exactParts_eq_card_partition n,
    Finset.sum_range_succ']
  simp [card_exactParts_zero_right, show n ≠ 0 by omega,
    Fin.sum_univ_eq_sum_range (fun k ↦ #(exactParts n (k + 1)))]

/-- List `[P(m, m), P(m + 1, m), ..., P(n, m)]` for `1 ≤ m ≤ n`, `1 :: List.replicate n 0`
(`PadRight[{1}, n + 1] = [P(0, 0), P(1, 0), ..., P(n, 0)]`) when `m = 0`, and `[]` when
`1 ≤ m` and `n < m` (`PartitionsInPartsPList[n, m]`, lines 447–449). -/
def partitionsInPartsPList (n m : ℕ) : List ℕ :=
  if m = 0 then 1 :: List.replicate n 0
  else if n < m then []
  else (algo1Array n m).toList

/-- Definitional unfolding of `partitionsInPartsPList`. -/
theorem partitionsInPartsPList_def (n m : ℕ) :
    partitionsInPartsPList n m =
      if m = 0 then 1 :: List.replicate n 0
      else if n < m then []
      else (algo1Array n m).toList := rfl

@[simp] theorem partitionsInPartsPList_zero_right (n : ℕ) :
    partitionsInPartsPList n 0 = 1 :: List.replicate n 0 := rfl

/-- When `1 ≤ m ≤ n`, `partitionsInPartsPList n m` agrees with `(algo1Array n m).toList`. -/
theorem partitionsInPartsPList_eq_algo1Array_toList {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    partitionsInPartsPList n m = (algo1Array n m).toList := by
  rw [partitionsInPartsPList_def, ite_eq_right (fun h ↦ absurd h (by omega)),
    ite_eq_right (fun h ↦ absurd h (by omega))]

/-- Length of `partitionsInPartsPList n m` for all `m ≤ n`. -/
theorem length_partitionsInPartsPList {n m : ℕ} (hmn : m ≤ n) :
    (partitionsInPartsPList n m).length = n - m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [partitionsInPartsPList_eq_algo1Array_toList hm hmn, Array.length_toList, algo1Array_size]

/-- Element specification for `partitionsInPartsPList n m` for all `m ≤ n`: entry `p` equals
`P(m + p, m)`. -/
theorem partitionsInPartsPList_getElem {n m p : ℕ} (hmn : m ≤ n)
    (hp : p < (partitionsInPartsPList n m).length) :
    (partitionsInPartsPList n m)[p] = #(exactParts (m + p) m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [partitionsInPartsPList_zero_right] at hp ⊢
    rcases p with _ | p
    · simp
    · simp only [List.getElem_cons_succ, List.getElem_replicate, zero_add,
        card_exactParts_zero_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  · simp only [partitionsInPartsPList_eq_algo1Array_toList hm hmn, algo1Array_toList hm,
      List.getElem_ofFn]
    rw [add_comm p m]

/-- Maximum number of distinct parts `m_max = ⌊(√(8n + 1) - 1) / 2⌋` for partitions of `n`
(`PartitionsInPartsQList[n]`, lines 396–399). -/
noncomputable def qMaxParts (n : ℕ) : ℕ := ⌊(Real.sqrt (8 * n + 1) - 1) / 2⌋.toNat

/-- Definitional unfolding of `qMaxParts`. -/
theorem qMaxParts_def (n : ℕ) : qMaxParts n = ⌊(Real.sqrt (8 * n + 1) - 1) / 2⌋.toNat := rfl

/-- `qMaxParts n` coincides with `kmaxEwellTri n`. -/
theorem qMaxParts_eq_kmaxEwellTri (n : ℕ) : qMaxParts n = kmaxEwellTri n := rfl

/-- Computable `Nat.sqrt` identity `qMaxParts n = (Nat.sqrt (8 * n + 1) - 1) / 2`. -/
theorem qMaxParts_eq_natSqrt (n : ℕ) : qMaxParts n = (Nat.sqrt (8 * n + 1) - 1) / 2 :=
  (kmaxEwellTriNat_eq n).symm

/-- Exact triangular characterization: `m ≤ qMaxParts n ↔ m * (m + 1) / 2 ≤ n`. -/
theorem le_qMaxParts_iff (n m : ℕ) : m ≤ qMaxParts n ↔ m * (m + 1) / 2 ≤ n :=
  (tri_le_iff_le_kmaxEwellTri n m).symm

/-- For every `m > qMaxParts n`, `Q(n, m) = 0`. -/
theorem card_distinctExactParts_eq_zero_of_qMaxParts_lt {n m : ℕ} (hm : qMaxParts n < m) :
    #(distinctExactParts n m) = 0 :=
  card_distinctExactParts_eq_zero_of_lt (not_le.mp (mt (le_qMaxParts_iff n m).mpr (not_le.mpr hm)))

/-- List `[Q(n, 1), Q(n, 2), ..., Q(n, qMaxParts n)]` of distinct-part partition counts of `n`
(`PartitionsInPartsQList[n]`, lines 396–399, 450). -/
noncomputable def partitionsInPartsQListN (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (qMaxParts n) ↦ partitionsInPartsQ n (i.1 + 1)

/-- Definitional unfolding of `partitionsInPartsQListN`. -/
theorem partitionsInPartsQListN_def (n : ℕ) :
    partitionsInPartsQListN n =
      List.ofFn fun i : Fin (qMaxParts n) ↦ partitionsInPartsQ n (i.1 + 1) := rfl

@[simp] theorem length_partitionsInPartsQListN (n : ℕ) :
    (partitionsInPartsQListN n).length = qMaxParts n := by simp [partitionsInPartsQListN_def]

/-- Element specification for `partitionsInPartsQListN n`: entry `i` (`i < qMaxParts n`) equals
`Q(n, i + 1)`. -/
theorem partitionsInPartsQListN_getElem {n i : ℕ}
    (hi : i < (partitionsInPartsQListN n).length) :
    (partitionsInPartsQListN n)[i] = #(distinctExactParts n (i + 1)) := by
  simp [partitionsInPartsQListN_def, partitionsInPartsQ_eq_card_distinctExactParts]

/-- Summing `partitionsInPartsQListN n` for `1 ≤ n` recovers the total distinct-part partition
count `Q(n)`. -/
theorem sum_partitionsInPartsQListN {n : ℕ} (hn : 1 ≤ n) :
    (partitionsInPartsQListN n).sum = #(distincts n) := by
  rw [partitionsInPartsQListN_def, List.sum_ofFn]
  simp_rw [partitionsInPartsQ_eq_card_distinctExactParts]
  rw [← sum_card_distinctExactParts_eq_card_distincts n, Finset.sum_range_succ']
  have hq0 : #(distinctExactParts n 0) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hp0 := (mem_distinctExactParts.mp hp).2
    have hsum := p.parts_sum
    rw [Multiset.card_eq_zero.mp hp0, Multiset.sum_zero] at hsum
    omega
  rw [hq0, add_zero, Fin.sum_univ_eq_sum_range (fun k ↦ #(distinctExactParts n (k + 1)))]
  refine Finset.sum_subset (Finset.range_mono (kmaxEwellTri_le n)) fun k _ hnot ↦ ?_
  have hgt : qMaxParts n < k + 1 := by
    rw [Finset.mem_range, not_lt] at hnot
    exact Nat.lt_succ_of_le hnot
  exact card_distinctExactParts_eq_zero_of_qMaxParts_lt hgt

/-- Tail-recursive DP sweep helper for `partitionsInPartsQListDP`, applying `dpPass i (nmax - i)`
for `rem` steps and accumulating `Q(n, i)`. -/
def qListDPAux (i : ℕ) : ℕ → ℕ → Array ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | rem + 1, nmax, a, acc =>
    let nmax' := nmax - i
    let a' := dpPass i nmax' a
    qListDPAux (i + 1) rem nmax' a' (a'[nmax']! :: acc)

/-- Computable DP implementation of `PartitionsInPartsQList[n]` (`partitionsinpartsqlist1[n]`,
lines 522–527), sweeping `i = 2 .. kmaxEwellTriNat n` with decreasing DP bounds `n - i(i+1)/2`. -/
def partitionsInPartsQListDP (n : ℕ) : List ℕ :=
  let mmax := kmaxEwellTriNat n
  if mmax = 0 then []
  else qListDPAux 2 (mmax - 1) (n - 1) (Array.replicate n 1) [1]

@[simp] theorem partitionsInPartsQListDP_zero : partitionsInPartsQListDP 0 = [] := by decide

private lemma qListDPAux_spec (n i rem nmax : ℕ) (hi2 : 2 ≤ i) (hnmax : nmax = n - (i - 1) * i / 2)
    (hrem : (i - 1 + rem) * (i + rem) / 2 ≤ n)
    (a : Array ℕ) (hsz : a.size = n) (acc : List ℕ)
    (hacc : acc.length = i - 1)
    (hacc_eq : ∀ k : ℕ, (hk : k < i - 1) →
      acc[i - 2 - k]'(by omega) = #(distinctExactParts n (k + 1)))
    (ha : ∀ p ≤ nmax, a[p]! = #(exactParts (p + (i - 1)) (i - 1))) :
    qListDPAux i rem nmax a acc =
      List.ofFn (fun j : Fin (i - 1 + rem) ↦ #(distinctExactParts n (j.1 + 1))) := by
  induction rem generalizing i nmax a acc with
  | zero =>
    unfold qListDPAux; refine List.ext_getElem (by simp [hacc]) fun k hk1 hk2 ↦ ?_
    have hk_lt : k < i - 1 := by simpa using hk2
    rw [List.getElem_reverse, List.getElem_ofFn]; dsimp only
    simpa only [show acc.length - 1 - k = i - 2 - k by omega] using hacc_eq k hk_lt
  | succ rem ih =>
    unfold qListDPAux; dsimp only
    have htri_step : (i - 1) * i / 2 + i = i * (i + 1) / 2 := by
      rcases i with _ | m; · omega
      simp only [Nat.add_sub_cancel]
      have h1' := two_mul_tri_nat_ca m; have h2' := two_mul_tri_nat_ca (m + 1)
      have hm : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
    have hnmax' : nmax - i = n - i * (i + 1) / 2 := by rw [hnmax]; omega
    have htri_next : i * (i + 1) / 2 ≤ (i - 1 + (rem + 1)) * (i + (rem + 1)) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    have htri_pos : 1 ≤ i * (i + 1) / 2 := by omega
    have hbound : nmax - i < a.size := by rw [hsz, hnmax']; omega
    have hdp := dpPass_spec (by omega : 1 ≤ i) hbound fun p hp ↦ ha p (hp.trans (Nat.sub_le _ _))
    have hval : (dpPass i (nmax - i) a)[nmax - i]! = #(distinctExactParts n i) := by
      rw [hdp (nmax - i) le_rfl, hnmax', card_distinctExactParts_eq_card_exactParts]
      have htri_sub : i * (i - 1) / 2 + i = i * (i + 1) / 2 := by
        rw [Nat.mul_comm i (i - 1)]; exact htri_step
      exact congrArg (fun x ↦ #(exactParts x i)) (by omega)
    have hacc_eq' : ∀ k (hk : k < i), ((dpPass i (nmax - i) a)[nmax - i]! :: acc)[i - 1 - k]'(by
        simp [hacc]) = #(distinctExactParts n (k + 1)) := by
      intro k hk
      by_cases hke : k = i - 1
      · subst hke
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [hval, show i - 1 + 1 = i by omega]
      · have hlt : k < i - 1 := by omega
        have hidx : i - 1 - k = (i - 2 - k) + 1 := by omega
        simp_rw [hidx]; exact hacc_eq k hlt
    have hrem' : (i + 1 - 1 + rem) * (i + 1 + rem) / 2 ≤ n := by
      rw [show i + 1 - 1 + rem = i - 1 + (rem + 1) by omega,
        show i + 1 + rem = i + (rem + 1) by omega]
      exact hrem
    have hres := ih (i + 1) (nmax - i) (by omega) (by simpa using hnmax') hrem'
      (dpPass i (nmax - i) a) (by simp [hsz])
      ((dpPass i (nmax - i) a)[nmax - i]! :: acc) (by simp [hacc]; omega) hacc_eq'
      (fun p hp ↦ by simpa using hdp p hp)
    refine hres.trans (List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_)
    rw [List.getElem_ofFn, List.getElem_ofFn]

/-- `partitionsInPartsQListDP n` computes `partitionsInPartsQListN n` for all `n : ℕ`. -/
theorem partitionsInPartsQListDP_eq (n : ℕ) :
    partitionsInPartsQListDP n = partitionsInPartsQListN n := by
  rw [partitionsInPartsQListDP]; split_ifs with hm0
  · have hq0 : qMaxParts n = 0 := by rwa [qMaxParts_eq_natSqrt]
    simp [partitionsInPartsQListN_def, hq0]
  · have hm_pos : 1 ≤ kmaxEwellTriNat n := Nat.pos_of_ne_zero hm0
    have hn_pos : 1 ≤ n := by
      have := (le_qMaxParts_iff n 1).mp (by rw [qMaxParts_eq_natSqrt]; exact hm_pos)
      simpa using this
    have htri : (1 + (kmaxEwellTriNat n - 1)) * (2 + (kmaxEwellTriNat n - 1)) / 2 ≤ n := by
      rw [show 1 + (kmaxEwellTriNat n - 1) = kmaxEwellTriNat n by omega,
        show 2 + (kmaxEwellTriNat n - 1) = kmaxEwellTriNat n + 1 by omega]
      exact (le_qMaxParts_iff n (kmaxEwellTriNat n)).mp (qMaxParts_eq_natSqrt n).ge
    have ha0 : ∀ p ≤ n - 1, (Array.replicate n 1)[p]! = #(exactParts (p + (2 - 1)) (2 - 1)) := by
      intro p hp
      rw [getElem!_of_lt_ca _ (by simp; omega), Array.getElem_replicate, card_exactParts_one]
      simp
    have h1eq : (1 : ℕ) = #(distinctExactParts n 1) := by
      rw [card_distinctExactParts_eq_card_exactParts, show n - 1 * (1 - 1) / 2 = n by simp,
        card_exactParts_one]
      split_ifs <;> omega
    rw [qListDPAux_spec n 2 (kmaxEwellTriNat n - 1) (n - 1) le_rfl (by simp) htri
      (Array.replicate n 1) (by simp) [1] rfl
      (fun k hk ↦ by have : k = 0 := by omega
                     subst this; exact h1eq) ha0]
    refine List.ext_getElem
      (by simp only [List.length_ofFn, length_partitionsInPartsQListN, qMaxParts_eq_natSqrt,
            ← kmaxEwellTriNat_def]
          omega)
      fun i hi1 hi2 ↦ ?_
    rw [partitionsInPartsQListN_getElem hi2, List.getElem_ofFn]

/-- List `[Q(m(m + 1)/2, m), ..., Q(n, m)]` computed via `PartitionsInPartsPList[n - m(m-1)/2, m]`
(`PartitionsInPartsQList[n, m]`, lines 451–452). -/
def partitionsInPartsQList (n m : ℕ) : List ℕ :=
  if n - m * (m - 1) / 2 < m then [] else partitionsInPartsPList (n - m * (m - 1) / 2) m

/-- Definitional unfolding of `partitionsInPartsQList`. -/
theorem partitionsInPartsQList_def (n m : ℕ) :
    partitionsInPartsQList n m =
      if n - m * (m - 1) / 2 < m then [] else partitionsInPartsPList (n - m * (m - 1) / 2) m := rfl

@[simp] theorem partitionsInPartsQList_zero_right (n : ℕ) :
    partitionsInPartsQList n 0 = 1 :: List.replicate n 0 := rfl

/-- Length of `partitionsInPartsQList n m` when `1 ≤ m` and `m * (m + 1) / 2 ≤ n`. -/
theorem length_partitionsInPartsQList {n m : ℕ} (hm : 1 ≤ m) (hmn : m * (m + 1) / 2 ≤ n) :
    (partitionsInPartsQList n m).length = n - m * (m + 1) / 2 + 1 := by
  have htri : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
    rcases m with _ | m
    · omega
    · have h2a := two_mul_tri_nat_ca m; have h2b := two_mul_tri_nat_ca (m + 1)
      have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; omega
  have hsub : m ≤ n - m * (m - 1) / 2 := by omega
  rw [partitionsInPartsQList_def, ite_eq_right (fun h ↦ absurd h (not_lt.mpr hsub)),
    length_partitionsInPartsPList hsub]; omega

/-- Element specification for `partitionsInPartsQList n m` (`1 ≤ m`, `m * (m + 1) / 2 ≤ n`):
entry `p` equals `Q(m * (m + 1) / 2 + p, m)`. -/
theorem partitionsInPartsQList_getElem {n m p : ℕ} (hm : 1 ≤ m) (hmn : m * (m + 1) / 2 ≤ n)
    (hp : p < (partitionsInPartsQList n m).length) :
    (partitionsInPartsQList n m)[p] = #(distinctExactParts (m * (m + 1) / 2 + p) m) := by
  have htri : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
    rcases m with _ | m
    · omega
    · have h2a := two_mul_tri_nat_ca m; have h2b := two_mul_tri_nat_ca (m + 1)
      have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; omega
  have hsub : m ≤ n - m * (m - 1) / 2 := by omega
  have heq : partitionsInPartsQList n m = partitionsInPartsPList (n - m * (m - 1) / 2) m := by
    rw [partitionsInPartsQList_def, ite_eq_right (fun h ↦ absurd h (not_lt.mpr hsub))]
  simp only [heq] at hp ⊢
  rw [partitionsInPartsPList_getElem hsub hp, card_distinctExactParts_eq_card_exactParts]
  exact congrArg (fun x ↦ #(exactParts x m)) (by omega)

/-! ### Complexity Bounds for Section 7 Routines and Cache Updates -/

/-- Exact step count (outer accumulation steps plus inner `dpPass` additions) of the `O(n^2)`
DP sweep `partitionsInPartsPListN n`. -/
def pListNDPSteps (n : ℕ) : ℕ :=
  n + ∑ i ∈ Finset.Icc 2 n, (n - i + 1 - i)

@[simp] theorem pListNDPSteps_zero : pListNDPSteps 0 = 0 := by decide

/-- Inner `dpPass` additions of `partitionsInPartsPListN n` satisfy `4 * ∑ ≤ n^2` (`≤ n^2 / 4`
additions). -/
theorem pListNDPSteps_dp_le (n : ℕ) :
    4 * ∑ i ∈ Finset.Icc 2 n, (n - i + 1 - i) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hle : ∑ i ∈ Finset.Icc 2 (n + 1), (n + 1 - i + 1 - i) ≤
          ∑ i ∈ Finset.Icc 2 (n + 1), ((n - i + 1 - i) + if i ≤ (n + 1) / 2 then 1 else 0) :=
        Finset.sum_le_sum fun i _ ↦ by
          split_ifs with h
          · omega
          · omega
      have hsplit : ∑ i ∈ Finset.Icc 2 (n + 1),
            ((n - i + 1 - i) + if i ≤ (n + 1) / 2 then 1 else 0) =
          (∑ i ∈ Finset.Icc 2 (n + 1), (n - i + 1 - i)) +
            ∑ i ∈ Finset.Icc 2 (n + 1), if i ≤ (n + 1) / 2 then 1 else 0 :=
        Finset.sum_add_distrib
      have htail : ∑ i ∈ Finset.Icc 2 (n + 1), (n - i + 1 - i) =
          ∑ i ∈ Finset.Icc 2 n, (n - i + 1 - i) := by
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]; omega
      have hind : ∑ i ∈ Finset.Icc 2 (n + 1), (if i ≤ (n + 1) / 2 then (1 : ℕ) else 0) =
          (Finset.Icc 2 ((n + 1) / 2)).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hcard : (Finset.Icc 2 ((n + 1) / 2)).card = (n + 1) / 2 - 1 := by
        rw [Nat.card_Icc]; omega
      have hinc : 4 * ((n + 1) / 2 - 1) ≤ 2 * n + 1 := by omega
      have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      linarith [hle, hsplit, htail, hind, hcard, hinc, ih, hsq]

/-- For `2 ≤ n`, `pListNDPSteps n ≤ n ^ 2`. -/
theorem pListNDPSteps_le_sq {n : ℕ} (hn : 2 ≤ n) : pListNDPSteps n ≤ n ^ 2 := by
  have hdp := pListNDPSteps_dp_le n
  have hn2 : 4 * n ≤ 3 * n ^ 2 := by nlinarith
  rw [pListNDPSteps]; omega

/-- Universal quadratic bound `pListNDPSteps n ≤ 2 * n ^ 2` for all `n : ℕ`. -/
theorem pListNDPSteps_le (n : ℕ) : pListNDPSteps n ≤ 2 * n ^ 2 := by
  rcases n with _ | _ | n
  · decide
  · decide
  · exact (pListNDPSteps_le_sq (by omega)).trans (by omega)

/-- `PartitionsInPartsPList[n]` (`[P(n, 1), ..., P(n, n)]`) runs in `O(n^2)` steps (lines
49–50, 388–391). -/
theorem pListNDPSteps_isBigO :
    (fun n ↦ (pListNDPSteps n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul]
  have h1R : ((pListNDPSteps n : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (pListNDPSteps_le_sq hn)
  simpa [Nat.cast_pow] using h1R

/-- Exact DP update step count of `partitionsInPartsQListDP n`. -/
noncomputable def qListDPSteps (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 2 (qMaxParts n), (n - i * (i + 1) / 2 + 1 - i)

/-- Explicit `O(n^{3/2})` step bound for `PartitionsInPartsQList[n]` (lines 396–399):
`qListDPSteps n ≤ 2 * n ^ (3 / 2)`. -/
theorem qListDPSteps_le_rpow (n : ℕ) : (qListDPSteps n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [qListDPSteps, qMaxParts_eq_natSqrt]
  · have hstep : qListDPSteps n ≤ qMaxParts n * n := by
      rw [qListDPSteps]
      calc ∑ i ∈ Finset.Icc 2 (qMaxParts n), (n - i * (i + 1) / 2 + 1 - i)
          ≤ ∑ _i ∈ Finset.Icc 2 (qMaxParts n), n :=
            Finset.sum_le_sum fun i hi ↦ by have := (Finset.mem_Icc.mp hi).1; omega
        _ ≤ qMaxParts n * n := by
            rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
            exact Nat.mul_le_mul_right n (by omega)
    have hq_le : (qMaxParts n : ℝ) ≤ 2 * Real.sqrt n := by
      rw [qMaxParts_eq_kmaxEwellTri]
      have hk := kmaxEwellTri_le_real n
      have h1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
      have hsq : Real.sqrt (8 * (n : ℝ) + 1) ≤ 3 * Real.sqrt n := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (by norm_num)]
        refine Real.sqrt_le_sqrt ?_
        have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        norm_num; linarith
      linarith
    have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
      rw [Real.rpow_div_two_eq_sqrt 3 (Nat.cast_nonneg n),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    have hcast : (qListDPSteps n : ℝ) ≤ (qMaxParts n : ℝ) * n := by exact_mod_cast hstep
    calc (qListDPSteps n : ℝ) ≤ (qMaxParts n : ℝ) * n := hcast
      _ ≤ (2 * Real.sqrt n) * n := mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg n)
      _ = 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hrpow]; ring

/-- `PartitionsInPartsQList[n]` runs in `O(n^{3/2})` steps (lines 396–399). -/
theorem qListDPSteps_isBigO :
    (fun n ↦ (qListDPSteps n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨2, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact qListDPSteps_le_rpow n

/-- DP step bound for computing `[P(m, m), ..., P(n, m)]` (`PartitionsInPartsPList[n, m]`) via
Algorithm 1 (`O(n^2)`, lines 49–50, 392–395). -/
theorem algo1ListSteps_isBigO (m : ℕ → ℕ) :
    (fun n ↦ (algo1Steps n (m n) : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul]
  have h1 : algo1Steps n (m n) ≤ n ^ 2 := by
    calc algo1Steps n (m n)
        ≤ min (m n) (n - m n) * (n - m n) := algo1Steps_le n (m n)
      _ ≤ n * n := Nat.mul_le_mul ((min_le_right _ _).trans (Nat.sub_le _ _)) (Nat.sub_le _ _)
      _ = n ^ 2 := (sq n).symm
  have h1R : ((algo1Steps n (m n) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
  simpa [Nat.cast_pow] using h1R

/-- Total complexity combining worst-case `PartitionsInPartsP` with Ewell cache computation
`ewellPListSteps n` remains `O(n^{3/2})` (Section 4, lines 283–285). -/
theorem worstCaseWithCacheSteps_isBigO :
    (fun n ↦ (worstCaseStepsPractical n + ewellPListSteps n : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  simpa only [Nat.cast_add] using worstCaseStepsPractical_isBigO.add ewellPListSteps_isBigO

/-- Combined step count of `PartitionsInPartsQ[n, m]` via `combinedStepsPractical`. -/
noncomputable def partitionsInPartsQSteps (n m : ℕ) : ℕ :=
  if n - m * (m - 1) / 2 < m then 0 else combinedStepsPractical (n - m * (m - 1) / 2) m

@[simp] theorem partitionsInPartsQSteps_zero_left (m : ℕ) :
    partitionsInPartsQSteps 0 m = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [partitionsInPartsQSteps, combinedStepsPractical_def]
  · simp [partitionsInPartsQSteps, hm]

/-- Explicit `O(n^{3/2})` step bound for `PartitionsInPartsQ[n, m]` (lines 385–387):
`partitionsInPartsQSteps n m ≤ 4 * n ^ (3 / 2)`. -/
theorem partitionsInPartsQSteps_le_rpow (n m : ℕ) :
    (partitionsInPartsQSteps n m : ℝ) ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [partitionsInPartsQSteps]
  split_ifs with hlt
  · rw [Nat.cast_zero]; positivity
  · set n' := n - m * (m - 1) / 2
    rcases Nat.eq_zero_or_pos n' with hn0 | hn'
    · have hm0 : m = 0 := by omega
      rw [hn0, hm0, combinedStepsPractical_def]
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, le_refl, ↓reduceIte,
        algo1Steps_zero_left]
      positivity
    · have hn'_le : (n' : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hrpow_le : (n' : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hn'_le (by norm_num)
      exact (combinedStepsPractical_le_rpow hn' m).trans
        (mul_le_mul_of_nonneg_left hrpow_le (by norm_num))

/-- `PartitionsInPartsQ[n, m]` runs in `O(n^{3/2})` steps (lines 385–387). -/
theorem partitionsInPartsQSteps_isBigO (m : ℕ → ℕ) :
    (fun n ↦ (partitionsInPartsQSteps n (m n) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨4, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact partitionsInPartsQSteps_le_rpow n (m n)

/-- Total complexity combining `PartitionsInPartsQ[n, m]` with Ewell cache computation
`ewellPListSteps n` remains `O(n^{3/2})` (lines 385–387). -/
theorem partitionsInPartsQWithCacheSteps_isBigO (m : ℕ → ℕ) :
    (fun n ↦ (partitionsInPartsQSteps n (m n) + ewellPListSteps n : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  simpa only [Nat.cast_add] using (partitionsInPartsQSteps_isBigO m).add ewellPListSteps_isBigO

/-- DP update step count of `PartitionsInPartsQList[n, m]` (matching `algo1Steps` on
`n - m * (m - 1) / 2`). -/
def partitionsInPartsQListSteps (n m : ℕ) : ℕ :=
  if n - m * (m - 1) / 2 < m then 0 else algo1Steps (n - m * (m - 1) / 2) m

/-- Quadratic upper bound `partitionsInPartsQListSteps n m ≤ n ^ 2`. -/
theorem partitionsInPartsQListSteps_le (n m : ℕ) :
    partitionsInPartsQListSteps n m ≤ n ^ 2 := by
  rw [partitionsInPartsQListSteps]; split_ifs
  · exact Nat.zero_le _
  · set n' := n - m * (m - 1) / 2
    calc algo1Steps n' m
        ≤ min m (n' - m) * (n' - m) := algo1Steps_le n' m
      _ ≤ n' * n' := Nat.mul_le_mul ((min_le_right _ _).trans (Nat.sub_le _ _)) (Nat.sub_le _ _)
      _ ≤ n * n := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = n ^ 2 := (sq n).symm

/-- `PartitionsInPartsQList[n, m]` runs in `O(n^2)` DP steps (lines 400–403). -/
theorem partitionsInPartsQListSteps_isBigO (m : ℕ → ℕ) :
    (fun n ↦ (partitionsInPartsQListSteps n (m n) : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul]
  have h1R : ((partitionsInPartsQListSteps n (m n) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (partitionsInPartsQListSteps_le n (m n))
  simpa [Nat.cast_pow] using h1R

/-! ### Non-Vacuity and Concrete Witnesses -/

/-- Concrete witnesses checking all Section 7 routines (`partitionsPList`, `partitionsQList`,
`partitionsInPartsP` including the `algo2` branch, `partitionsInPartsQ`,
`partitionsInPartsPListN`, `partitionsInPartsPList`, `qMaxParts`, `partitionsInPartsQListDP`,
and `partitionsInPartsQList`) on small parameters. -/
theorem computerAlgebra_witnesses :
    partitionsPList 8 = [1, 2, 3, 5, 7, 11, 15, 22] ∧
    partitionsQList 8 = [1, 1, 2, 2, 3, 4, 5, 6] ∧
    partitionsInPartsP 0 0 = 1 ∧ partitionsInPartsP 5 0 = 0 ∧
    partitionsInPartsP 10 4 = 9 ∧ partitionsInPartsP 12 7 = 7 ∧
    partitionsInPartsP 12 10 = 2 ∧
    partitionsInPartsQ 8 3 = 2 ∧ partitionsInPartsQ 5 3 = 0 ∧
    partitionsInPartsPListN 5 = [1, 2, 2, 1, 1] ∧
    partitionsInPartsPList 4 0 = [1, 0, 0, 0, 0] ∧
    partitionsInPartsPList 8 3 = [1, 1, 2, 3, 4, 5] ∧
    qMaxParts 10 = 4 ∧
    partitionsInPartsQListDP 10 = [1, 4, 4, 1] ∧
    partitionsInPartsQList 4 0 = [1, 0, 0, 0, 0] ∧
    partitionsInPartsQList 10 3 = [1, 1, 2, 3, 4] ∧
    pListNDPSteps 5 = 7 := by
  have hw := listRecurrences_witnesses
  have hpp : partitionsPList 8 = [1, 2, 3, 5, 7, 11, 15, 22] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [partitionsPList_getElem hi]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    · exact hw.2.1
    · exact hw.2.2.1
    · exact hw.2.2.2.1
    · exact hw.2.2.2.2.1
    · exact hw.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.2.2.1
    · simp at hi; omega
  have hpq : partitionsQList 8 = [1, 1, 2, 2, 3, 4, 5, 6] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [partitionsQList_getElem hi]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    · exact hw.2.2.2.2.2.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · simp at hi; omega
  have hp10_4 : partitionsInPartsP 10 4 = 9 := by
    rw [partitionsInPartsP_eq_card_exactParts, ← algo1_eq_card_exactParts]; decide
  have hp12_7 : partitionsInPartsP 12 7 = 7 := by
    rw [partitionsInPartsP_eq_card_exactParts, ← algo1_eq_card_exactParts]; decide
  have hp12_10 : partitionsInPartsP 12 10 = 2 := by
    rw [partitionsInPartsP_eq_card_exactParts, ← algo1_eq_card_exactParts]; decide
  have hq8_3 : partitionsInPartsQ 8 3 = 2 := by
    rw [partitionsInPartsQ_eq_card_distinctExactParts, card_distinctExactParts_eq_card_exactParts,
      ← algo1_eq_card_exactParts]; decide
  have hq5_3 : partitionsInPartsQ 5 3 = 0 := by
    rw [partitionsInPartsQ_eq_card_distinctExactParts]; simp
  have hplist8_3 : partitionsInPartsPList 8 3 = [1, 1, 2, 3, 4, 5] := by
    rw [partitionsInPartsPList_eq_algo1Array_toList (by omega) (by omega)]
    decide
  have hqmax10 : qMaxParts 10 = 4 := by
    refine le_antisymm ?_ ((le_qMaxParts_iff 10 4).mpr (by decide))
    exact Nat.lt_succ_iff.mp (not_le.mp (mt (le_qMaxParts_iff 10 5).mp (by decide)))
  have hqdp10 : partitionsInPartsQListDP 10 = [1, 4, 4, 1] := by
    rw [partitionsInPartsQListDP_eq]
    refine List.ext_getElem (by simp [hqmax10]) fun i hi _ ↦ ?_
    rw [partitionsInPartsQListN_getElem hi, card_distinctExactParts_eq_card_exactParts,
      ← algo1_eq_card_exactParts]
    simp only [length_partitionsInPartsQListN, hqmax10] at hi
    rcases i with _ | _ | _ | _ | i
    · simp only [List.getElem_cons_zero]; decide
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
    · omega
  have hqlist10_3 : partitionsInPartsQList 10 3 = [1, 1, 2, 3, 4] := by
    rw [partitionsInPartsQList_def]
    have hsub : ¬ 10 - 3 * (3 - 1) / 2 < 3 := by decide
    rw [ite_eq_right (fun h ↦ absurd h hsub), show 10 - 3 * (3 - 1) / 2 = 7 by rfl,
      partitionsInPartsPList_eq_algo1Array_toList (by omega) (by omega)]
    decide
  exact ⟨hpp, hpq, rfl, rfl, hp10_4, hp12_7, hp12_10, hq8_3, hq5_3, by decide, rfl, hplist8_3,
    hqmax10, hqdp10, rfl, hqlist10_3, by decide⟩

/-- Concrete witnesses for Merca's `PartitionsQList[n]` (`partqupdatemerca[n]`) update,
`kmaxMercaQNat`, `partitionsQListEwell`, and agreement with `ewellQArray`. -/
theorem computerAlgebraMerca_witnesses :
    kmaxMercaQNat 0 = 0 ∧ kmaxMercaQNat 2 = 0 ∧ kmaxMercaQNat 3 = 1 ∧
    kmaxMercaQNat 12 = 2 ∧
    mercaQArray 8 = #[1, 1, 1, 2, 2, 3, 4, 5, 6] ∧
    partitionsQList 8 = [1, 1, 2, 2, 3, 4, 5, 6] ∧
    partitionsQListEwell 8 = [1, 1, 2, 2, 3, 4, 5, 6] ∧
    mercaQArray 8 = ewellQArray 8 := by
  have hk_eq : ∀ n a : ℕ, a ^ 2 ≤ n / 3 → n / 3 < (a + 1) ^ 2 → kmaxMercaQNat n = a := by
    intro n a h1 h2
    rw [kmaxMercaQNat_def]
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr h2))
      (Nat.le_sqrt.mpr (by rwa [← sq]))
  have hm8 : mercaQArray 8 = #[1, 1, 1, 2, 2, 3, 4, 5, 6] := by
    have hto : (mercaQArray 8).toList = 1 :: partitionsQList 8 := by
      have hne : (mercaQArray 8).toList ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp at hlen
      have h0 : (mercaQArray 8).toList[0]'(List.length_pos_of_ne_nil hne) = 1 := by
        rw [Array.getElem_toList, ← getElem!_of_lt_ca _ (by simp),
          mercaQArray_getElem! (by omega)]
        exact listRecurrences_witnesses.2.2.2.2.2.2.2.2.2.1
      rw [partitionsQList_merca_def]
      cases h : (mercaQArray 8).toList with
      | nil => exact absurd h hne
      | cons hd tl =>
        simp only [h, List.getElem_cons_zero] at h0
        simp [h0]
    exact Array.toList_inj.mp (hto.trans (by rw [computerAlgebra_witnesses.2.1]))
  have hpe8 : partitionsQListEwell 8 = [1, 1, 2, 2, 3, 4, 5, 6] := by
    rw [partitionsQListEwell_eq]; exact computerAlgebra_witnesses.2.1
  exact ⟨hk_eq 0 0 (by decide) (by decide), hk_eq 2 0 (by decide) (by decide),
    hk_eq 3 1 (by decide) (by decide), hk_eq 12 2 (by decide) (by decide),
    hm8, computerAlgebra_witnesses.2.1, hpe8, mercaQArray_eq_ewellQArray 8⟩

end Papers.arxiv_2205_04988
