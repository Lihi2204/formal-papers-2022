module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.TSP.Walk
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Optimal Linear Diagrams

This module formalizes the preliminaries of Alexander Dobler and Martin Nöllenburg,
"On Computing Optimal Linear Diagrams" (`arXiv:2206.08631`, Section 2 and Section 3).

## Main definitions

- `BinaryMatrix`: binary `m × n` matrices over `Bool`.
- `permuteCols`: permuting the columns of a binary matrix (`π(A)_{i,j} = A_{i, π(j)}`).
- `IsConsecutiveOnesBlock`: maximal non-empty blocks of consecutive ones in a binary row.
- `cons1Row`, `splitsRow`, `cons1Matrix`, `splitsMatrix`: consecutive-one block and split counts.
- `SetSystem`, `setSystemMatrixEquiv`: one-to-one correspondence between set systems and binary
  matrices.
- `HasC1P`: the consecutive ones property (`∃ π, splits(π(A)) = 0`).
- `colHammingDist`: column Hamming distance via Mathlib's `hammingDist`.
- `appendZeroCol`: appending a column of zeros to the right of a binary matrix.
- `tourLength`, `embedTour`, `extractPerm`: tours on `G(A')`, their cyclic lengths, and rotation
  around the appended zero column.

## Main results

- `card_isConsecutiveOnesBlock_eq_cons1Row`: the number of maximal consecutive-ones blocks in a
  row equals `cons1Row`.
- `tourLength_rotate`, `tourLength_eq_embedTour_extractPerm`: cyclic rotation invariance of tour
  length and reduction of any tour of `G(A')` to `embedTour (extractPerm T)`.
- `tourLength_eq_cslib_cycleCost`: agreement with `Cslib.Algorithms.Lean.TSP.cycleCost`.
-/

public section

namespace Papers.arxiv_2206_08631

open scoped BigOperators

/-! ### Binary matrices, column permutations, and consecutive ones -/

/-- A binary matrix with `m` rows and `n` columns, with entries in `Bool` (`true` = 1, `false` = 0)
(`arXiv:2206.08631`, Section 2). -/
abbrev BinaryMatrix (m n : ℕ) : Type := Matrix (Fin m) (Fin n) Bool

/-- Permute the columns of a binary matrix `A` by `π`: `permuteCols A π i j = A i (π j)`
(`arXiv:2206.08631`, Section 2). -/
@[expose] def permuteCols {m n : ℕ} (A : BinaryMatrix m n) (π : Equiv.Perm (Fin n)) :
    BinaryMatrix m n :=
  fun i j ↦ A i (π j)

@[simp]
theorem permuteCols_apply {m n : ℕ} (A : BinaryMatrix m n) (π : Equiv.Perm (Fin n))
    (i : Fin m) (j : Fin n) : permuteCols A π i j = A i (π j) :=
  rfl

@[simp]
theorem permuteCols_one {m n : ℕ} (A : BinaryMatrix m n) : permuteCols A 1 = A :=
  rfl

theorem permuteCols_mul {m n : ℕ} (A : BinaryMatrix m n) (π₁ π₂ : Equiv.Perm (Fin n)) :
    permuteCols (permuteCols A π₁) π₂ = permuteCols A (π₁ * π₂) :=
  rfl

/-- A pair `(p, q)` is a maximal non-empty block of consecutive ones in a binary row `r`
(`arXiv:2206.08631`, Section 2): `p ≤ q`, every entry in `[p, q]` is `true`, and `p` cannot be
extended left nor `q` extended right. -/
@[expose] def IsConsecutiveOnesBlock {n : ℕ} (r : Fin n → Bool) (p q : Fin n) : Prop :=
  p ≤ q ∧
  (∀ j : Fin n, p ≤ j → j ≤ q → r j = true) ∧
  (∀ h : 0 < p.val, r ⟨p.val - 1, by omega⟩ = false) ∧
  (∀ h : q.val + 1 < n, r ⟨q.val + 1, h⟩ = false)

instance {n : ℕ} (r : Fin n → Bool) (p q : Fin n) :
    Decidable (IsConsecutiveOnesBlock r p q) := by
  unfold IsConsecutiveOnesBlock
  infer_instance

/-- Indicator for whether position `j` starts a block of consecutive ones in row `r`:
`r j = true` and either `j = 0` or `r (j - 1) = false`. -/
@[expose] def isBlockStart {n : ℕ} (r : Fin n → Bool) (j : Fin n) : Bool :=
  r j && if h : 0 < j.val then !r ⟨j.val - 1, by omega⟩ else true

theorem isBlockStart_eq_true_iff {n : ℕ} (r : Fin n → Bool) (j : Fin n) :
    isBlockStart r j = true ↔
      r j = true ∧ (∀ h : 0 < j.val, r ⟨j.val - 1, by omega⟩ = false) := by
  unfold isBlockStart
  by_cases h : 0 < j.val <;> simp [h]

theorem isBlockStart_of_false {n : ℕ} {r : Fin n → Bool} {j : Fin n} (h : r j = false) :
    isBlockStart r j = false := by
  simp [isBlockStart, h]

theorem isBlockStart_of_val_zero {n : ℕ} (r : Fin n → Bool) {j : Fin n} (h : j.val = 0) :
    isBlockStart r j = r j := by
  simp [isBlockStart, h]

theorem isBlockStart_of_pos {n : ℕ} (r : Fin n → Bool) {j : Fin n} (h : 0 < j.val) :
    isBlockStart r j = (r j && !r ⟨j.val - 1, by omega⟩) := by
  simp [isBlockStart, h]

/-- Number of blocks of consecutive ones `cons1(r)` in a binary row `r`
(`arXiv:2206.08631`, Section 2). -/
@[expose] def cons1Row {n : ℕ} (r : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j ↦ isBlockStart r j = true).card

/-- `cons1Row r` counts the positions `j` where a consecutive-ones block begins. -/
theorem cons1Row_eq_card_blockStarts {n : ℕ} (r : Fin n → Bool) :
    cons1Row r = (Finset.univ.filter fun j ↦ isBlockStart r j = true).card := rfl

/-- Number of blocks of consecutive ones in a binary row represented as a `List Bool`. -/
@[expose] def cons1RowList : List Bool → ℕ
  | [] => 0
  | false :: t => cons1RowList t
  | true :: t =>
    match t with
    | [] => 1
    | false :: _ => 1 + cons1RowList t
    | true :: _ => cons1RowList t

/-- Number of gaps `splits(r)` between consecutive-ones blocks in a binary row `r`:
`cons1(r) - 1` if `r` contains a `true` entry, and `0` otherwise (`arXiv:2206.08631`, Section 2). -/
@[expose] def splitsRow {n : ℕ} (r : Fin n → Bool) : ℕ :=
  if ∃ j, r j = true then cons1Row r - 1 else 0

/-- Total number of blocks of consecutive ones `cons1(A) = ∑ i, cons1(r_i)` in a binary matrix `A`
(`arXiv:2206.08631`, Section 2). -/
@[expose] def cons1Matrix {m n : ℕ} (A : BinaryMatrix m n) : ℕ :=
  ∑ i : Fin m, cons1Row (A i)

/-- `cons1Matrix A` sums `cons1Row` across all rows of `A`. -/
theorem cons1Matrix_eq_sum {m n : ℕ} (A : BinaryMatrix m n) :
    cons1Matrix A = ∑ i : Fin m, cons1Row (A i) := rfl

/-- Total number of splits `splits(A) = ∑ i, splits(r_i)` in a binary matrix `A`
(`arXiv:2206.08631`, Section 2). -/
@[expose] def splitsMatrix {m n : ℕ} (A : BinaryMatrix m n) : ℕ :=
  ∑ i : Fin m, splitsRow (A i)

/-- A binary matrix `A` has the consecutive ones property (C1P) if there exists a column
permutation `π` with `splits(π(A)) = 0` (`arXiv:2206.08631`, Section 3). -/
@[expose] def HasC1P {m n : ℕ} (A : BinaryMatrix m n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), splitsMatrix (permuteCols A π) = 0

/-! ### Equivalence between maximal blocks and block starts -/

private lemma exists_block_end {n : ℕ} (r : Fin n → Bool) (p : Fin n) (hp : r p = true) :
    ∃ q : Fin n, p ≤ q ∧ (∀ j : Fin n, p ≤ j → j ≤ q → r j = true) ∧
      (∀ h : q.val + 1 < n, r ⟨q.val + 1, h⟩ = false) := by
  suffices h : ∀ d : ℕ, ∀ q : Fin n, n - q.val = d → p ≤ q →
      (∀ j : Fin n, p ≤ j → j ≤ q → r j = true) →
      ∃ q' : Fin n, p ≤ q' ∧ (∀ j : Fin n, p ≤ j → j ≤ q' → r j = true) ∧
        (∀ h : q'.val + 1 < n, r ⟨q'.val + 1, h⟩ = false) by
    exact h (n - p.val) p rfl le_rfl (fun j h1 h2 ↦ by
      have : j = p := le_antisymm h2 h1
      simpa [this] using hp)
  intro d
  induction d with
  | zero =>
    intro q hq _ _
    omega
  | succ d ih =>
    intro q hq hpq hall
    by_cases hlt : q.val + 1 < n
    · cases hnext : r ⟨q.val + 1, hlt⟩ with
      | false =>
        exact ⟨q, hpq, hall, fun _ ↦ hnext⟩
      | true =>
        apply ih ⟨q.val + 1, hlt⟩ (by dsimp; omega) (le_trans hpq (Fin.le_def.2 (by dsimp; omega)))
        intro j hjp hjq
        by_cases heq : j.val = q.val + 1
        · have : j = ⟨q.val + 1, hlt⟩ := Fin.ext heq
          simpa [this] using hnext
        · exact hall j hjp (Fin.le_def.2 (by have := Fin.le_def.1 hjq; dsimp at this; omega))
    · exact ⟨q, hpq, hall, fun h ↦ absurd h hlt⟩

private lemma block_end_unique {n : ℕ} (r : Fin n → Bool) {p q₁ q₂ : Fin n}
    (h1 : IsConsecutiveOnesBlock r p q₁) (h2 : IsConsecutiveOnesBlock r p q₂) : q₁ = q₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hq1 : q₁.val + 1 < n := by have := Fin.lt_def.1 hlt; omega
    have hfalse := h1.2.2.2 hq1
    have htrue := h2.2.1 ⟨q₁.val + 1, hq1⟩
      (Fin.le_def.2 (by have := Fin.le_def.1 h1.1; dsimp; omega))
      (Fin.le_def.2 (by have := Fin.lt_def.1 hlt; dsimp; omega))
    rw [hfalse] at htrue
    contradiction
  · have hq2 : q₂.val + 1 < n := by have := Fin.lt_def.1 hlt; omega
    have hfalse := h2.2.2.2 hq2
    have htrue := h1.2.1 ⟨q₂.val + 1, hq2⟩
      (Fin.le_def.2 (by have := Fin.le_def.1 h2.1; dsimp; omega))
      (Fin.le_def.2 (by have := Fin.lt_def.1 hlt; dsimp; omega))
    rw [hfalse] at htrue
    contradiction

/-- The cardinality of the set of maximal consecutive-ones blocks `(p, q)` in row `r` equals
`cons1Row r`. -/
theorem card_isConsecutiveOnesBlock_eq_cons1Row {n : ℕ} (r : Fin n → Bool) :
    (Finset.univ.filter fun pq : Fin n × Fin n ↦ IsConsecutiveOnesBlock r pq.1 pq.2).card =
      cons1Row r := by
  unfold cons1Row
  refine Finset.card_bij (fun pq _ ↦ pq.1) ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
    rw [isBlockStart_eq_true_iff]
    exact ⟨hpq.2.1 pq.1 le_rfl hpq.1, hpq.2.2.1⟩
  · intro pq₁ h1 pq₂ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    refine Prod.ext heq ?_
    cases pq₁; cases pq₂; dsimp at heq h1 h2 ⊢
    subst heq
    exact block_end_unique r h1 h2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [isBlockStart_eq_true_iff] at hp
    obtain ⟨q, hpq, hall, hmax⟩ := exists_block_end r p hp.1
    exact ⟨(p, q), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpq, hall, hp.2, hmax⟩, rfl⟩

/-- A binary row has `cons1Row r = 0` if and only if all its entries are `false`. -/
theorem cons1Row_eq_zero_iff {n : ℕ} (r : Fin n → Bool) :
    cons1Row r = 0 ↔ ∀ j : Fin n, r j = false := by
  constructor
  · intro h0 j
    by_contra hne
    have htrue : r j = true := by cases hr : r j <;> simp_all
    -- Find the smallest index `p` with `r p = true`.
    have hex : ∃ k : ℕ, ∃ hk : k < n, r ⟨k, hk⟩ = true := ⟨j.val, j.isLt, htrue⟩
    classical
    let p := Nat.find hex
    have hp_spec : ∃ hk : p < n, r ⟨p, hk⟩ = true := Nat.find_spec hex
    obtain ⟨hp_lt, hp_true⟩ := hp_spec
    have hstart : isBlockStart r ⟨p, hp_lt⟩ = true := by
      rw [isBlockStart_eq_true_iff]
      refine ⟨hp_true, fun hpos ↦ ?_⟩
      dsimp at hpos
      have hmin := Nat.find_min hex (show p - 1 < p by omega)
      cases hr : r ⟨p - 1, by omega⟩ with
      | false => rfl
      | true => exact absurd ⟨by omega, hr⟩ hmin
    have hmem : (⟨p, hp_lt⟩ : Fin n) ∈ Finset.univ.filter fun i ↦ isBlockStart r i = true := by
      simp [hstart]
    have hpos_card : 0 < cons1Row r := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  · intro hall
    unfold cons1Row
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    rw [isBlockStart_eq_true_iff]
    simp [hall j]

/-- `cons1Row r` is positive if and only if `r` contains at least one `true` entry. -/
theorem cons1Row_pos_iff {n : ℕ} (r : Fin n → Bool) :
    0 < cons1Row r ↔ ∃ j : Fin n, r j = true := by
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have h0 : cons1Row r = 0 := (cons1Row_eq_zero_iff r).2 (fun j ↦ by
      cases hr : r j <;> simp_all)
    omega
  · rintro ⟨j, hj⟩
    by_contra h
    have h0 : cons1Row r = 0 := by omega
    have := (cons1Row_eq_zero_iff r).1 h0 j
    rw [hj] at this
    contradiction

/-- `splitsRow r` always equals `cons1Row r - 1` (in `ℕ`). -/
theorem splitsRow_eq_sub_one {n : ℕ} (r : Fin n → Bool) :
    splitsRow r = cons1Row r - 1 := by
  unfold splitsRow
  split_ifs with h
  · rfl
  · have h0 : cons1Row r = 0 := by
      rw [cons1Row_eq_zero_iff]
      intro j
      cases hr : r j
      · rfl
      · exact absurd ⟨j, hr⟩ h
    omega

/-- `cons1Row r` is at most the number of `true` entries in `r`. -/
theorem cons1Row_le_card_ones {n : ℕ} (r : Fin n → Bool) :
    cons1Row r ≤ (Finset.univ.filter fun j ↦ r j = true).card := by
  unfold cons1Row
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ((isBlockStart_eq_true_iff r j).1 hj).1

/-- `cons1Matrix A` is at most the total number of `true` entries in `A`. -/
theorem cons1Matrix_le_card_ones {m n : ℕ} (A : BinaryMatrix m n) :
    cons1Matrix A ≤ ∑ i : Fin m, (Finset.univ.filter fun j ↦ A i j = true).card :=
  Finset.sum_le_sum fun i _ ↦ cons1Row_le_card_ones (A i)

/-- A row with `splitsRow r = 0` has at most one block of consecutive ones. -/
theorem splitsRow_eq_zero_iff {n : ℕ} (r : Fin n → Bool) :
    splitsRow r = 0 ↔ cons1Row r ≤ 1 := by
  rw [splitsRow_eq_sub_one]
  omega

/-- A binary matrix has `splitsMatrix A = 0` iff every row has `cons1Row (A i) ≤ 1`. -/
theorem splitsMatrix_eq_zero_iff {m n : ℕ} (A : BinaryMatrix m n) :
    splitsMatrix A = 0 ↔ ∀ i : Fin m, cons1Row (A i) ≤ 1 := by
  unfold splitsMatrix
  rw [Finset.sum_eq_zero_iff]
  simp [splitsRow_eq_zero_iff]

/-- `cons1Row r` as a sum of `0`/`1` indicators over `Fin n`. -/
theorem cons1Row_eq_sum {n : ℕ} (r : Fin n → Bool) :
    cons1Row r = ∑ j : Fin n, if isBlockStart r j = true then 1 else 0 := by
  rw [cons1Row, Finset.card_filter]

/-- Equivalence between `cons1RowList` on `l` and `cons1Row` on `fun j : Fin l.length ↦ l[j]`. -/
theorem cons1RowList_eq_cons1Row (l : List Bool) :
    cons1RowList l = cons1Row (fun j : Fin l.length ↦ l[j]) := by
  induction l with
  | nil =>
    simp [cons1RowList, cons1Row]
  | cons a t ih =>
    have hsplit :
        cons1Row (fun j : Fin (a :: t).length ↦ (a :: t)[j]) =
        (if isBlockStart (fun j : Fin (a :: t).length ↦ (a :: t)[j]) 0 = true then 1 else 0) +
        ∑ j : Fin t.length,
          if isBlockStart (fun k : Fin (a :: t).length ↦ (a :: t)[k]) j.succ = true
          then 1 else 0 := by
      rw [cons1Row_eq_sum]
      exact Fin.sum_univ_succ (fun j : Fin (t.length + 1) ↦
        if isBlockStart (fun k : Fin (a :: t).length ↦ (a :: t)[k]) j = true then 1 else 0)
    have hsucc_pos : ∀ (j : Fin t.length), 0 < j.val →
        isBlockStart (fun k : Fin (a :: t).length ↦ (a :: t)[k]) j.succ =
          isBlockStart (fun k : Fin t.length ↦ t[k]) j := by
      intro ⟨v, hv⟩ hjpos
      dsimp at hjpos
      cases v with
      | zero => omega
      | succ v' =>
        simp [isBlockStart]
    cases a with
    | false =>
      simp only [cons1RowList]
      rw [ih, hsplit, cons1Row_eq_sum]
      have h0 : isBlockStart (fun j : Fin (false :: t).length ↦ (false :: t)[j]) 0 = false := by
        simp [isBlockStart]
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj0 : j.val = 0
      · rcases j with ⟨v, hv⟩
        dsimp at hj0
        subst hj0
        simp [isBlockStart]
      · rw [hsucc_pos j (by omega)]
    | true =>
      cases t with
      | nil =>
        simp [cons1RowList, cons1Row, isBlockStart]
      | cons b t' =>
        cases b with
        | false =>
          have hstep : cons1RowList (true :: false :: t') = 1 + cons1RowList (false :: t') := rfl
          rw [hstep, ih, hsplit, cons1Row_eq_sum]
          have h0 : isBlockStart (fun j : Fin (true :: false :: t').length ↦
              (true :: false :: t')[j]) 0 = true := by
            simp [isBlockStart]
          rw [h0]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj0 : j.val = 0
          · rcases j with ⟨v, hv⟩
            dsimp at hj0
            subst hj0
            simp [isBlockStart]
          · rw [hsucc_pos j (by omega)]
        | true =>
          have hstep : cons1RowList (true :: true :: t') = cons1RowList (true :: t') := rfl
          rw [hstep, ih, hsplit, cons1Row_eq_sum]
          have h0 : isBlockStart (fun j : Fin (true :: true :: t').length ↦
              (true :: true :: t')[j]) 0 = true := by
            simp [isBlockStart]
          rw [h0]
          simp only [↓reduceIte]
          have hL :
              (∑ j : Fin (true :: t').length,
                if isBlockStart (fun k : Fin (true :: t').length ↦ (true :: t')[k]) j = true
                then 1 else 0) =
              (if isBlockStart (fun k : Fin (true :: t').length ↦ (true :: t')[k]) 0 = true
                then 1 else 0) +
              ∑ j : Fin t'.length,
                if isBlockStart (fun k : Fin (true :: t').length ↦ (true :: t')[k]) j.succ = true
                then 1 else 0 :=
            Fin.sum_univ_succ (n := t'.length) (fun j : Fin (t'.length + 1) ↦
              if isBlockStart (fun k : Fin (true :: t').length ↦ (true :: t')[k]) j = true
              then 1 else 0)
          have hR :
              (∑ j : Fin (true :: t').length,
                if isBlockStart (fun k : Fin (true :: true :: t').length ↦
                    (true :: true :: t')[k]) j.succ = true then 1 else 0) =
              (if isBlockStart (fun k : Fin (true :: true :: t').length ↦
                  (true :: true :: t')[k]) (0 : Fin (t'.length + 1)).succ = true then 1 else 0) +
              ∑ j : Fin t'.length,
                if isBlockStart (fun k : Fin (true :: true :: t').length ↦
                    (true :: true :: t')[k]) j.succ.succ = true then 1 else 0 :=
            Fin.sum_univ_succ (n := t'.length) (fun j : Fin (t'.length + 1) ↦
              if isBlockStart (fun k : Fin (true :: true :: t').length ↦
                  (true :: true :: t')[k]) j.succ = true then 1 else 0)
          rw [hL, hR]
          have ht0 : isBlockStart (fun k : Fin (true :: t').length ↦ (true :: t')[k]) 0 = true := by
            simp [isBlockStart]
          have h1 : isBlockStart (fun k : Fin (true :: true :: t').length ↦
              (true :: true :: t')[k]) (0 : Fin (t'.length + 1)).succ = false := by
            simp [isBlockStart]
          rw [ht0, h1]
          simp only [↓reduceIte, Bool.false_eq_true, zero_add]
          congr 1

/-! ### Set systems and one-to-one correspondence with binary matrices -/

/-- A finite set system `(S, U)` with universe `Fin n` and `m` sets `S_i ⊆ Fin n`
(`arXiv:2206.08631`, Section 3). -/
@[ext]
structure SetSystem (m n : ℕ) where
  /-- The `m` subsets of the universe `Fin n`. -/
  sets : Fin m → Finset (Fin n)

/-- Convert a set system `(S, U)` to its incidence binary matrix `A_{i,j} = 1 ↔ u_j ∈ S_i`
(`arXiv:2206.08631`, Section 3). -/
@[expose] def setSystemToMatrix {m n : ℕ} (S : SetSystem m n) : BinaryMatrix m n :=
  fun i j ↦ decide (j ∈ S.sets i)

/-- Convert a binary matrix `A` to the set system with `S_i = {j | A_{i,j} = 1}`
(`arXiv:2206.08631`, Section 3). -/
@[expose] def matrixToSetSystem {m n : ℕ} (A : BinaryMatrix m n) : SetSystem m n :=
  ⟨fun i ↦ Finset.univ.filter fun j ↦ A i j = true⟩

/-- One-to-one correspondence between set systems with `m` sets on `n` elements and `m × n`
binary matrices (`arXiv:2206.08631`, Section 3). -/
@[expose] def setSystemMatrixEquiv (m n : ℕ) : SetSystem m n ≃ BinaryMatrix m n where
  toFun := setSystemToMatrix
  invFun := matrixToSetSystem
  left_inv S := by
    ext i j
    simp [setSystemToMatrix, matrixToSetSystem]
  right_inv A := by
    ext i j
    simp [setSystemToMatrix, matrixToSetSystem]

/-! ### Column Hamming distance, zero-column extension, and TSP tours -/

/-- Hamming distance `d_h(c_i, c_j)` between two columns of a binary matrix `A`, reusing
Mathlib's `hammingDist` (`arXiv:2206.08631`, Section 2). -/
@[expose] def colHammingDist {m n : ℕ} (A : BinaryMatrix m n) (j₁ j₂ : Fin n) : ℕ :=
  hammingDist (fun i ↦ A i j₁) (fun i ↦ A i j₂)

theorem colHammingDist_comm {m n : ℕ} (A : BinaryMatrix m n) (j₁ j₂ : Fin n) :
    colHammingDist A j₁ j₂ = colHammingDist A j₂ j₁ :=
  hammingDist_comm _ _

theorem colHammingDist_self {m n : ℕ} (A : BinaryMatrix m n) (j : Fin n) :
    colHammingDist A j j = 0 :=
  hammingDist_self _

theorem colHammingDist_eq_sum {m n : ℕ} (A : BinaryMatrix m n) (j₁ j₂ : Fin n) :
    colHammingDist A j₁ j₂ = ∑ i : Fin m, if A i j₁ ≠ A i j₂ then 1 else 0 := by
  simp [colHammingDist, hammingDist, Finset.card_filter]

/-- Append a column of zeros (`false`) to the right of a binary matrix `A`
(`arXiv:2206.08631`, Lemma 1 / Section 4.1). -/
@[expose] def appendZeroCol {m n : ℕ} (A : BinaryMatrix m n) : BinaryMatrix m (n + 1) :=
  fun i j ↦ if h : j.val < n then A i ⟨j.val, h⟩ else false

@[simp]
theorem appendZeroCol_castSucc {m n : ℕ} (A : BinaryMatrix m n) (i : Fin m) (j : Fin n) :
    appendZeroCol A i j.castSucc = A i j := by
  simp [appendZeroCol, j.isLt]

@[simp]
theorem appendZeroCol_last {m n : ℕ} (A : BinaryMatrix m n) (i : Fin m) :
    appendZeroCol A i (Fin.last n) = false := by
  simp [appendZeroCol]

/-- Next cyclic index in `Fin N`. -/
@[expose] def nextCyclic {N : ℕ} (k : Fin N) : Fin N :=
  ⟨(k.val + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- Cyclic tour length of a tour `T : Equiv.Perm (Fin N)` in the complete graph on `Fin N`
under distance matrix `D`: `D_{i_N, i_1} + ∑_{k=1}^{N-1} D_{i_k, i_{k+1}}`
(`arXiv:2206.08631`, Section 2). -/
@[expose] def tourLength {N : ℕ} (D : Fin N → Fin N → ℕ) (T : Equiv.Perm (Fin N)) : ℕ :=
  ∑ k : Fin N, D (T k) (T (nextCyclic k))

/-- `tourLength D T` equals the cyclic sum of consecutive edge distances along `T`. -/
theorem tourLength_eq_sum {N : ℕ} (D : Fin N → Fin N → ℕ) (T : Equiv.Perm (Fin N)) :
    tourLength D T = ∑ k : Fin N, D (T k) (T (nextCyclic k)) := rfl

/-- Cyclic shift permutation `j ↦ (j + s) mod N` on `Fin N`. -/
@[expose] def cyclicShift {N : ℕ} (s : ℕ) : Equiv.Perm (Fin N) where
  toFun k := ⟨(k.val + s) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  invFun k := ⟨(k.val + (N - s % N)) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  left_inv k := by
    have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
    ext
    dsimp only
    rw [Nat.mod_add_mod]
    have h1 : (k.val + s + (N - s % N)) % N = (k.val + (s % N + (N - s % N))) % N := by
      rw [add_assoc, Nat.add_mod, Nat.add_mod s]
      conv_rhs => rw [Nat.add_mod, Nat.add_mod (s % N), Nat.mod_mod]
    rw [h1, Nat.add_sub_of_le (le_of_lt (Nat.mod_lt s hN)), Nat.add_mod_right,
      Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
    ext
    dsimp only
    rw [Nat.mod_add_mod]
    have h1 : (k.val + (N - s % N) + s) % N = (k.val + ((N - s % N) + s % N)) % N := by
      rw [add_assoc, Nat.add_mod, Nat.add_mod (N - s % N)]
      conv_rhs => rw [Nat.add_mod, Nat.add_mod (N - s % N), Nat.mod_mod]
    rw [h1, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt s hN)), Nat.add_mod_right,
      Nat.mod_eq_of_lt k.isLt]

theorem nextCyclic_cyclicShift {N : ℕ} (s : ℕ) (k : Fin N) :
    cyclicShift s (nextCyclic k) = nextCyclic (cyclicShift s k) := by
  ext
  simp only [cyclicShift, nextCyclic, Equiv.coe_fn_mk]
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  ring_nf

theorem cyclicShift_one_symm_succ {n : ℕ} (j : Fin n) :
    (cyclicShift 1).symm j.succ = j.castSucc := by
  apply (cyclicShift 1).injective
  rw [Equiv.apply_symm_apply]
  ext
  simp [cyclicShift, Nat.mod_eq_of_lt (show j.val + 1 < n + 1 by omega)]

/-- Cyclic rotation of a tour leaves its length unchanged. -/
theorem tourLength_cyclicShift {N : ℕ} (D : Fin N → Fin N → ℕ) (T : Equiv.Perm (Fin N)) (s : ℕ) :
    tourLength D (T * cyclicShift s) = tourLength D T := by
  unfold tourLength
  refine Fintype.sum_equiv (cyclicShift s) _ _ fun k ↦ ?_
  simp only [Equiv.Perm.mul_apply, nextCyclic_cyclicShift]

/-- Embed a column permutation `π : Equiv.Perm (Fin n)` as a tour on `Fin (n + 1)` starting at
the appended zero column `Fin.last n`, followed by `π 0, …, π (n - 1)`. -/
@[expose] def embedTour {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun k :=
    if h : k.val = 0 then Fin.last n
    else (π ⟨k.val - 1, by omega⟩).castSucc
  invFun v :=
    if h : v.val < n then (π.symm ⟨v.val, h⟩).succ
    else 0
  left_inv k := by
    ext
    by_cases h : k.val = 0
    · simp [h]
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply,
        Fin.val_succ]
      omega
  right_inv v := by
    ext
    by_cases h : v.val < n
    · simp [h]
    · have hv : v.val = n := by omega
      simp [hv]

@[simp]
theorem embedTour_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    embedTour π 0 = Fin.last n := by
  simp [embedTour]

@[simp]
theorem embedTour_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    embedTour π j.succ = (π j).castSucc := by
  simp [embedTour]

/-- Extract the column permutation `π = (i_{k+1}, …, i_{n+1}, i_1, …, i_{k-1})` from a tour `T`
on `Fin (n + 1)` where `T k = Fin.last n` (`arXiv:2206.08631`, Lemma 1 and Lemma 2). -/
@[expose] def extractPerm {n : ℕ} (T : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  let T' : Equiv.Perm (Fin (n + 1)) := T * cyclicShift (T.symm (Fin.last n)).val
  have hT0 : T' 0 = Fin.last n := by
    change T (cyclicShift (T.symm (Fin.last n)).val 0) = Fin.last n
    have h0 : cyclicShift (T.symm (Fin.last n)).val 0 = T.symm (Fin.last n) := by
      ext
      simp [cyclicShift, Nat.mod_eq_of_lt (T.symm (Fin.last n)).isLt]
    rw [h0, Equiv.apply_symm_apply]
  have hlt : ∀ j : Fin n, (T' j.succ).val < n := fun j ↦ by
    have hne : T' j.succ ≠ Fin.last n := by
      intro heq
      have := T'.injective (heq.trans hT0.symm)
      exact Fin.succ_ne_zero j this
    have := (T' j.succ).isLt
    have hvn : (T' j.succ).val ≠ n := fun hv ↦ hne (Fin.ext hv)
    omega
  have hsymm_ne : ∀ v : Fin n, T'.symm v.castSucc ≠ 0 := fun v heq ↦ by
    have hv := congrArg T' heq
    rw [Equiv.apply_symm_apply, hT0] at hv
    have := congrArg Fin.val hv
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  { toFun := fun j ↦ ⟨(T' j.succ).val, hlt j⟩
    invFun := fun v ↦ (T'.symm v.castSucc).pred (hsymm_ne v)
    left_inv := fun j ↦ by
      ext
      have hcast : (⟨(T' j.succ).val, hlt j⟩ : Fin n).castSucc = T' j.succ := by
        ext; rfl
      simp [hcast]
    right_inv := fun v ↦ by
      ext
      simp [Fin.succ_pred] }

theorem embedTour_extractPerm {n : ℕ} (T : Equiv.Perm (Fin (n + 1))) :
    embedTour (extractPerm T) = T * cyclicShift (T.symm (Fin.last n)).val := by
  ext k
  by_cases h : k.val = 0
  · have hk : k = 0 := Fin.ext h
    subst hk
    have h0 : cyclicShift (T.symm (Fin.last n)).val 0 = T.symm (Fin.last n) := by
      ext
      simp [cyclicShift, Nat.mod_eq_of_lt (T.symm (Fin.last n)).isLt]
    simp [embedTour, Equiv.Perm.mul_apply, h0]
  · have hk : k = (⟨k.val - 1, by omega⟩ : Fin n).succ := by
      ext; simp; omega
    conv_lhs => rw [hk, embedTour_succ]
    simp [extractPerm, ← hk]

@[simp]
theorem extractPerm_embedTour {n : ℕ} (π : Equiv.Perm (Fin n)) :
    extractPerm (embedTour π) = π := by
  have h := embedTour_extractPerm (embedTour π)
  have hsymm : (embedTour π).symm (Fin.last n) = 0 := by
    apply (embedTour π).injective
    simp
  rw [hsymm] at h
  have hshift : cyclicShift (N := n + 1) (0 : Fin (n + 1)).val = 1 := by
    ext k
    simp [cyclicShift, Nat.mod_eq_of_lt k.isLt]
  rw [hshift, mul_one] at h
  ext j
  have hj := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) ↦ (σ j.succ).val) h
  simpa using hj

/-- Any tour `T` on `Fin (n + 1)` has the same cyclic length as `embedTour (extractPerm T)`. -/
theorem tourLength_eq_embedTour_extractPerm {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℕ)
    (T : Equiv.Perm (Fin (n + 1))) :
    tourLength D T = tourLength D (embedTour (extractPerm T)) := by
  rw [embedTour_extractPerm, tourLength_cyclicShift]

/-- Explicit characterization of the extracted permutation `extractPerm T` at index `j`:
it is the `j`-th entry after `k = T.symm (Fin.last n)` in cyclic order. -/
theorem extractPerm_apply_val {n : ℕ} (T : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (extractPerm T j).val =
      (T ⟨((j.val + 1) + (T.symm (Fin.last n)).val) % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos n)⟩).val :=
  rfl

/-- Bridge to `Cslib.Algorithms.Lean.TSP.cycleCost`: our `tourLength D T` equals the closed-walk
cost of the vertex sequence `(List.finRange N).map T`. -/
theorem tourLength_eq_cslib_cycleCost {N : ℕ} (D : Fin N → Fin N → ℕ) (T : Equiv.Perm (Fin N)) :
    tourLength D T = Cslib.Algorithms.Lean.TSP.cycleCost D ((List.finRange N).map T) := by
  cases N with
  | zero =>
    simp [tourLength, Cslib.Algorithms.Lean.TSP.cycleCost]
  | succ m =>
    have hwalk : ∀ d : ℕ, ∀ (k : ℕ) (hk : k ≤ m), m - k = d →
        Cslib.Algorithms.Lean.TSP.walkCost D (T ⟨k, by omega⟩)
          (((List.finRange (m + 1)).drop (k + 1)).map T) (T 0) =
        ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun x ↦ k ≤ x.val),
          D (T i) (T (nextCyclic i)) := by
      intro d
      induction d with
      | zero =>
        intro k hk hmk
        have hkm : k = m := by omega
        subst hkm
        have hdrop : (List.finRange (k + 1)).drop (k + 1) = [] := by simp
        rw [hdrop, List.map_nil, Cslib.Algorithms.Lean.TSP.walkCost]
        have hfilt : (Finset.univ : Finset (Fin (k + 1))).filter (fun x ↦ k ≤ x.val) =
            {⟨k, Nat.lt_succ_self k⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        congr 2
        ext
        simp [nextCyclic]
      | succ d ih =>
        intro k hk hmk
        have hlt : k + 1 < (List.finRange (m + 1)).length := by simp; omega
        rw [List.drop_eq_getElem_cons hlt, List.map_cons, Cslib.Algorithms.Lean.TSP.walkCost]
        have hget : (List.finRange (m + 1))[k + 1]'hlt = ⟨k + 1, by omega⟩ := by simp
        rw [hget, ih (k + 1) (by omega) (by omega)]
        have hfilt :
            (Finset.univ : Finset (Fin (m + 1))).filter (fun x ↦ k ≤ x.val) =
            insert ⟨k, by omega⟩
              ((Finset.univ : Finset (Fin (m + 1))).filter (fun x ↦ k + 1 ≤ x.val)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp)]
        congr 1
        congr 2
        ext
        simp [nextCyclic, Nat.mod_eq_of_lt (show k + 1 < m + 1 by omega)]
    have hfr : (List.finRange (m + 1)).map T =
        T 0 :: ((List.finRange (m + 1)).drop 1).map T := by
      have h0 : 0 < (List.finRange (m + 1)).length := by simp
      conv_lhs => rw [← List.drop_zero (l := List.finRange (m + 1)), List.drop_eq_getElem_cons h0]
      simp
    rw [hfr, Cslib.Algorithms.Lean.TSP.cycleCost_cons]
    have hw0 := hwalk m 0 (Nat.zero_le m) (by omega)
    have h0eq : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0eq] at hw0
    rw [hw0]
    unfold tourLength
    congr 1
    ext x
    simp

end Papers.arxiv_2206_08631
