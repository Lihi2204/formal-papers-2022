module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12375.PivotOperations
public import Papers.arxiv_2208_12375.PlanarCrossing

import Papers.arxiv_2208_12375.PivotInvariance

/-!
# The Intermediate Planar Network Pivot Algorithm

This module formalizes the intermediate pivot algorithm, its $O(n^3)$
operation bound, non-inconclusiveness, and TNN witness (`\label{claim-alg-works}` items 1--3)
following Sections 2.2 and 3.1 of Galvin and Zhang
(`main.tex`).

## Main declarations

- **Column scanning & triangle check**: `Papers.arxiv_2208_12375.firstNonPosInCol`,
  `Papers.arxiv_2208_12375.firstNonPosInColOps`, `Papers.arxiv_2208_12375.canonTriangleF`,
  `Papers.arxiv_2208_12375.canonTriangleG`, `Papers.arxiv_2208_12375.isTriangleInstanceCheck`,
  `Papers.arxiv_2208_12375.exists_isTriangleInstance_iff_canon`,
  `Papers.arxiv_2208_12375.isTriangleInstanceCheck_eq_true_iff`.
- **Pivot algorithm**: `Papers.arxiv_2208_12375.PivotAlgOutcome`,
  `Papers.arxiv_2208_12375.pivotAlgState`, `Papers.arxiv_2208_12375.PivotAlgReport`,
  `Papers.arxiv_2208_12375.pivotAlgReport`, `Papers.arxiv_2208_12375.pivotAlgOps`,
  `Papers.arxiv_2208_12375.pivotAlgOps_le`.
- **Correctness & TNN witness**: `Papers.arxiv_2208_12375.pivotAlgState_active_invariant`,
  `Papers.arxiv_2208_12375.pivotAlgReport_ne_inconclusive`,
  `Papers.arxiv_2208_12375.gridPathMatrix_pivotAlgState_of_none`,
  `Papers.arxiv_2208_12375.pivotAlgReport_tnn_spec`.

## Source correspondence

Source file: `main.tex`, Sections 2.2 and 3.1:
- `\label{alg-main}` (`main.tex:487-503`): `firstNonPosInCol`, `isTriangleInstanceCheck`,
  `PivotAlgOutcome`, `pivotAlgState`, `PivotAlgReport`, `pivotAlgReport`.
- `\label{claim-alg-works}` item 1 (`main.tex:533, 544-546`): `pivotAlgOps`, `pivotAlgOps_le`.
- `\label{claim-alg-works}` item 2 & `\label{obsv-pivot-good}` (`main.tex:534, 548-557`):
  `pivotAlgState_active_invariant`, `pivotAlgReport_ne_inconclusive`.
- `\label{claim-alg-works}` item 3 (`main.tex:535, 560-572`):
  `gridPathMatrix_pivotAlgState_of_none`, `pivotAlgReport_tnn_spec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset

section ColumnScan

variable {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]

/-- Scans column `k` of `A` from row `k` downward for the first entry `≤ 0`. -/
def firstNonPosInCol (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : Option { m : Fin n // k ≤ m } :=
  ((List.finRange (n - k.1)).find? fun d ↦ decide (A ⟨k.1 + d.1, by omega⟩ k ≤ 0)).map
    fun d ↦ ⟨⟨k.1 + d.1, by omega⟩, Fin.le_def.mpr (by simp)⟩

lemma firstNonPosInCol_def (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    firstNonPosInCol A k =
      ((List.finRange (n - k.1)).find? fun d ↦ decide (A ⟨k.1 + d.1, by omega⟩ k ≤ 0)).map
        fun d ↦ ⟨⟨k.1 + d.1, by omega⟩, Fin.le_def.mpr (by simp)⟩ := rfl

/-- `firstNonPosInCol A k` returns `none` iff every entry at or below `(k, k)` in column `k` is
strictly positive. -/
theorem firstNonPosInCol_none_iff (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    firstNonPosInCol A k = none ↔ ∀ m : Fin n, k ≤ m → 0 < A m k := by
  rw [firstNonPosInCol_def, Option.map_eq_none_iff, List.find?_eq_none]
  simp only [List.mem_finRange, decide_eq_true_eq, not_le, forall_const]
  refine ⟨fun h m hkm ↦ ?_, fun h d ↦ h ⟨k.1 + d.1, by omega⟩ (Fin.le_def.mpr (by simp))⟩
  exact (Fin.ext (Nat.add_sub_of_le hkm) : (⟨k.1 + (m.1 - k.1), by omega⟩ : Fin n) = m) ▸
    h ⟨m.1 - k.1, by omega⟩

/-- `firstNonPosInCol A k` returns `some ⟨m, hkm⟩` iff `k ≤ m`, `A m k ≤ 0`, and every entry in
column `k` strictly between `k` and `m` is strictly positive. -/
theorem firstNonPosInCol_some_iff (A : Matrix (Fin n) (Fin n) R) (k m : Fin n) :
    (∃ hkm : k ≤ m, firstNonPosInCol A k = some ⟨m, hkm⟩) ↔
      k ≤ m ∧ A m k ≤ 0 ∧ ∀ i : Fin n, k ≤ i → i < m → 0 < A i k := by
  rw [firstNonPosInCol_def]; constructor
  · rintro ⟨hkm, h⟩
    obtain ⟨d, hd, hdm⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hd_pred, t, _, ht_get, ht_before⟩ := List.find?_eq_some_iff_getElem.mp hd
    simp only [List.getElem_finRange] at ht_get ht_before
    have hm_eq : (⟨k.1 + d.1, by omega⟩ : Fin n) = m := Fin.ext (congrArg (fun x ↦ x.1.1) hdm)
    have hm_val : m.1 = k.1 + d.1 := (congrArg Fin.val hm_eq).symm
    have ht_eq : t = d.1 := by simpa using congrArg Fin.val ht_get
    refine ⟨hkm, hm_eq ▸ of_decide_eq_true hd_pred, fun i hki him ↦ ?_⟩
    have hfalse := ht_before (i.1 - k.1)
      (by have : k.1 ≤ i.1 := hki; have : i.1 < m.1 := him; omega)
    simp only [Fin.val_cast, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hfalse
    exact (Fin.ext (Nat.add_sub_of_le hki) : (⟨k.1 + (i.1 - k.1), by omega⟩ : Fin n) = i) ▸ hfalse
  · rintro ⟨hkm, hmk, hall⟩
    refine ⟨hkm, Option.map_eq_some_iff.mpr ⟨⟨m.1 - k.1, by omega⟩,
      List.find?_eq_some_iff_getElem.mpr ⟨?_, m.1 - k.1, by simp; omega, by simp, fun j hj ↦ ?_⟩,
      by ext; simp; omega⟩⟩
    · simp only [decide_eq_true_eq]
      rwa [show (⟨k.1 + (m.1 - k.1), by omega⟩ : Fin n) = m from Fin.ext (Nat.add_sub_of_le hkm)]
    · simp only [List.getElem_finRange, Fin.val_cast, Bool.not_eq_true',
        decide_eq_false_iff_not, not_le]
      exact hall ⟨k.1 + j, by omega⟩ (Fin.le_def.mpr (by simp)) (Fin.lt_def.mpr (by simp; omega))

theorem firstNonPosInCol_eq_some_iff (A : Matrix (Fin n) (Fin n) R) (k : Fin n)
    (m : { m : Fin n // k ≤ m }) :
    firstNonPosInCol A k = some m ↔
      A m.1 k ≤ 0 ∧ ∀ i : Fin n, k ≤ i → i < m.1 → 0 < A i k :=
  ⟨fun h ↦ ((firstNonPosInCol_some_iff A k m.1).mp ⟨m.2, h⟩).2,
   fun ⟨hle, hpos⟩ ↦ ((firstNonPosInCol_some_iff A k m.1).mpr ⟨m.2, hle, hpos⟩).2⟩

/-- Number of column-entry comparisons performed by `firstNonPosInCol A k`. -/
def firstNonPosInColOps (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : ℕ :=
  match firstNonPosInCol A k with | none => n - k.1 | some m => m.1.1 - k.1 + 1

lemma firstNonPosInColOps_def (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    firstNonPosInColOps A k =
      match firstNonPosInCol A k with | none => n - k.1 | some m => m.1.1 - k.1 + 1 := rfl

/-- Column scan comparison bound `firstNonPosInColOps A k ≤ n - k.1`. -/
theorem firstNonPosInColOps_le_sub (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    firstNonPosInColOps A k ≤ n - k.1 := by
  rw [firstNonPosInColOps_def]; rcases firstNonPosInCol A k with _ | ⟨m, hkm⟩
  · exact le_rfl
  · exact Nat.succ_le_of_lt (Nat.sub_lt_sub_right hkm m.isLt)

/-- Upper bound `firstNonPosInColOps A k ≤ n`. -/
theorem firstNonPosInColOps_le (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    firstNonPosInColOps A k ≤ n := (firstNonPosInColOps_le_sub A k).trans (Nat.sub_le n k.1)

end ColumnScan

section CanonicalTriangleCheck

variable {n : ℕ} {R : Type*}

/-- Canonical column-parameter sequence `f` extracted from the top diagonal of the `(m, k)`
subtriangle of `A`. -/
def canonTriangleF (A : Matrix (Fin n) (Fin n) R) {m k : Fin n} (hkm : k ≤ m) :
    Fin (n - m.1) → R :=
  fun l ↦ A ⟨m.1 + l.1, by omega⟩ ⟨k.1 + l.1, by have : k.1 ≤ m.1 := hkm; omega⟩

lemma canonTriangleF_def (A : Matrix (Fin n) (Fin n) R) {m k : Fin n} (hkm : k ≤ m) :
    canonTriangleF A hkm =
      fun l ↦ A ⟨m.1 + l.1, by omega⟩ ⟨k.1 + l.1, by have : k.1 ≤ m.1 := hkm; omega⟩ := rfl

@[simp] theorem canonTriangleF_apply (A : Matrix (Fin n) (Fin n) R) {m k : Fin n} (hkm : k ≤ m)
    (l : Fin (n - m.1)) : canonTriangleF A hkm l =
      A ⟨m.1 + l.1, by omega⟩ ⟨k.1 + l.1, by have : k.1 ≤ m.1 := hkm; omega⟩ := rfl

variable [AddCommGroup R]

/-- Canonical row-offset sequence `g` (normalized by `g 0 = 0`) extracted from column `k` of the
`(m, k)` subtriangle of `A`. -/
def canonTriangleG (A : Matrix (Fin n) (Fin n) R) (m k : Fin n) : Fin (n - m.1) → R :=
  fun d ↦ A m k - A ⟨m.1 + d.1, by omega⟩ k

lemma canonTriangleG_def (A : Matrix (Fin n) (Fin n) R) (m k : Fin n) :
    canonTriangleG A m k = fun d ↦ A m k - A ⟨m.1 + d.1, by omega⟩ k := rfl

@[simp] theorem canonTriangleG_apply (A : Matrix (Fin n) (Fin n) R) (m k : Fin n)
    (d : Fin (n - m.1)) : canonTriangleG A m k d = A m k - A ⟨m.1 + d.1, by omega⟩ k := rfl

/-- Equivalence between arbitrary-parameter triangle-instance existence at `(m, k)` and the
canonical parameter pair `(canonTriangleF A hkm, canonTriangleG A m k)`. -/
theorem exists_isTriangleInstance_iff_canon (A : Matrix (Fin n) (Fin n) R) (m k : Fin n) :
    (∃ f g : Fin (n - m.1) → R, IsTriangleInstance A m k f g) ↔
      ∃ hkm : k ≤ m, IsTriangleInstance A m k (canonTriangleF A hkm) (canonTriangleG A m k) := by
  refine ⟨fun ⟨f, g, hT⟩ ↦ ⟨hT.le, isTriangleInstance_iff.mpr ⟨hT.le, fun l₁ l₂ hle ↦ ?_⟩⟩,
    fun ⟨hkm, hT⟩ ↦ ⟨canonTriangleF A hkm, canonTriangleG A m k, hT⟩⟩
  let z : Fin (n - m.1) := ⟨0, Nat.sub_pos_of_lt m.isLt⟩
  have h12 := hT.entry_eq hle; have h22 := hT.entry_eq (l₁ := l₂) (l₂ := l₂) le_rfl
  have h00 := hT.entry_eq (l₁ := z) (l₂ := z) le_rfl
  have hd0 := hT.entry_eq (l₁ := ⟨l₁.1 - l₂.1, by omega⟩) (l₂ := z) (Nat.zero_le _)
  have h0_eq : ∀ a : ℕ, (⟨a - a, by omega⟩ : Fin (n - m.1)) = z := fun _ ↦ Fin.ext (Nat.sub_self _)
  rw [h0_eq l₂.1] at h22
  rw [h0_eq 0, (Fin.ext (Nat.add_zero m.1) : (⟨m.1 + z.1, by omega⟩ : Fin n) = m),
    (Fin.ext (Nat.add_zero k.1) : (⟨k.1 + z.1, by have := hT.le; omega⟩ : Fin n) = k)] at h00
  rw [(Fin.ext rfl : (⟨(⟨l₁.1 - l₂.1, by omega⟩ : Fin (n - m.1)).1 - z.1, by omega⟩ :
      Fin (n - m.1)) = ⟨l₁.1 - l₂.1, by omega⟩),
    (Fin.ext (Nat.add_zero k.1) : (⟨k.1 + z.1, by have := hT.le; omega⟩ : Fin n) = k)] at hd0
  rw [canonTriangleF_apply, canonTriangleG_apply, h12, h22, h00, hd0]; abel

/-- Computable Boolean check deciding whether the subtriangle of `A` headed at `(m, k)` is an
instance of `A(f, g)` for some `f, g`. -/
def isTriangleInstanceCheck [DecidableEq R] (A : Matrix (Fin n) (Fin n) R) (m k : Fin n) : Bool :=
  if hkm : k ≤ m then decide (∀ l₁ l₂ : Fin (n - m.1), l₂.1 ≤ l₁.1 →
    A ⟨m.1 + l₁.1, by omega⟩ ⟨k.1 + l₂.1, by have : k.1 ≤ m.1 := hkm; omega⟩ =
      canonTriangleF A hkm l₂ - canonTriangleG A m k ⟨l₁.1 - l₂.1, by omega⟩)
  else false

lemma isTriangleInstanceCheck_def [DecidableEq R] (A : Matrix (Fin n) (Fin n) R) (m k : Fin n) :
    isTriangleInstanceCheck A m k = if hkm : k ≤ m then decide (∀ l₁ l₂ : Fin (n - m.1),
      l₂.1 ≤ l₁.1 → A ⟨m.1 + l₁.1, by omega⟩ ⟨k.1 + l₂.1, by have : k.1 ≤ m.1 := hkm; omega⟩ =
        canonTriangleF A hkm l₂ - canonTriangleG A m k ⟨l₁.1 - l₂.1, by omega⟩)
      else false := rfl

/-- Characterization of `Papers.arxiv_2208_12375.isTriangleInstanceCheck A m k = true`. -/
theorem isTriangleInstanceCheck_eq_true_iff [DecidableEq R] (A : Matrix (Fin n) (Fin n) R)
    (m k : Fin n) : isTriangleInstanceCheck A m k = true ↔
      ∃ f g : Fin (n - m.1) → R, IsTriangleInstance A m k f g := by
  rw [exists_isTriangleInstance_iff_canon, isTriangleInstanceCheck_def]
  by_cases hkm : k ≤ m
  · rw [dite_eq_left hkm, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨hkm, isTriangleInstance_iff.mpr ⟨hkm, h⟩⟩,
      fun ⟨_, hT⟩ l₁ l₂ hle ↦ hT.entry_eq hle⟩
  · rw [dite_eq_right hkm]; simp [hkm]

end CanonicalTriangleCheck

/-! ### The intermediate pivot algorithm -/

section PivotAlgorithm

/-- Halting outcome reported when `Papers.arxiv_2208_12375.pivotAlgState` stops before
completing all `n` columns. -/
inductive PivotAlgOutcome (n : ℕ)
  | notTnn (m k : Fin n) | inconclusive (m k : Fin n)
  deriving DecidableEq

/-- Final report returned after running `n` steps of the intermediate pivot algorithm. -/
inductive PivotAlgReport (n : ℕ) (R : Type*)
  | tnn (A : Matrix (Fin n) (Fin n) R)
  | notTnn (A : Matrix (Fin n) (Fin n) R) (m k : Fin n)
  | inconclusive (A : Matrix (Fin n) (Fin n) R) (m k : Fin n)

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- State `(A_k, outcome)` after `k` column steps of the intermediate pivot algorithm. -/
def pivotAlgState (a e : Fin n → R) : ℕ → Matrix (Fin n) (Fin n) R × Option (PivotAlgOutcome n)
  | 0 => (origArray a e, none)
  | k + 1 => let st := pivotAlgState a e k; match st.2 with
    | some _ => st
    | none => if hk : k < n then match firstNonPosInCol st.1 ⟨k, hk⟩ with
        | none => (st.1, none)
        | some ⟨m, _⟩ => if st.1 m ⟨k, hk⟩ < 0 then (st.1, some (.notTnn m ⟨k, hk⟩))
          else if st.1 m ⟨k, hk⟩ = 0 && isTriangleInstanceCheck st.1 m ⟨k, hk⟩ then
            (pivotArray st.1 m ⟨k, hk⟩, none) else (st.1, some (.inconclusive m ⟨k, hk⟩))
      else st

lemma pivotAlgState_def (a e : Fin n → R) (k : ℕ) :
    pivotAlgState a e k = match k with
      | 0 => (origArray a e, none)
      | m + 1 => let st := pivotAlgState a e m; match st.2 with
        | some _ => st
        | none => if hm : m < n then match firstNonPosInCol st.1 ⟨m, hm⟩ with
            | none => (st.1, none)
            | some ⟨r, _⟩ => if st.1 r ⟨m, hm⟩ < 0 then (st.1, some (.notTnn r ⟨m, hm⟩))
              else if st.1 r ⟨m, hm⟩ = 0 && isTriangleInstanceCheck st.1 r ⟨m, hm⟩ then
                (pivotArray st.1 r ⟨m, hm⟩, none) else (st.1, some (.inconclusive r ⟨m, hm⟩))
          else st := by cases k <;> rfl

@[simp, grind =]
theorem pivotAlgState_zero (a e : Fin n → R) : pivotAlgState a e 0 = (origArray a e, none) := rfl

theorem pivotAlgState_succ (a e : Fin n → R) (k : ℕ) :
    pivotAlgState a e (k + 1) = match (pivotAlgState a e k).2 with
      | some _ => pivotAlgState a e k
      | none => if hk : k < n then
          let A := (pivotAlgState a e k).1; match firstNonPosInCol A ⟨k, hk⟩ with
          | none => (A, none)
          | some ⟨m, _⟩ => if A m ⟨k, hk⟩ < 0 then (A, some (.notTnn m ⟨k, hk⟩))
            else if A m ⟨k, hk⟩ = 0 && isTriangleInstanceCheck A m ⟨k, hk⟩ then
              (pivotArray A m ⟨k, hk⟩, none) else (A, some (.inconclusive m ⟨k, hk⟩))
        else pivotAlgState a e k := rfl

theorem pivotAlgState_succ_of_some {a e : Fin n → R} {k : ℕ} {o : PivotAlgOutcome n}
    (h : (pivotAlgState a e k).2 = some o) :
    pivotAlgState a e (k + 1) = pivotAlgState a e k := by rw [pivotAlgState_succ, h]

/-- Monotone persistence of a halted state `some o` for all `m ≥ k`. -/
theorem pivotAlgState_of_le_of_some {a e : Fin n → R} {k m : ℕ} {o : PivotAlgOutcome n}
    (hkm : k ≤ m) (h : (pivotAlgState a e k).2 = some o) :
    pivotAlgState a e m = pivotAlgState a e k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm
  induction d with
  | zero => rfl | succ d ih => rw [Nat.add_succ, pivotAlgState_succ_of_some (ih.symm ▸ h), ih]

/-- Active-state downward persistence for `k ≤ m`. -/
theorem pivotAlgState_snd_eq_none_of_le {a e : Fin n → R} {k m : ℕ} (hkm : k ≤ m)
    (h : (pivotAlgState a e m).2 = none) : (pivotAlgState a e k).2 = none := by
  cases hk : (pivotAlgState a e k).2 with
  | none => rfl
  | some o => have hm := congrArg Prod.snd (pivotAlgState_of_le_of_some hkm hk)
              rw [h, hk] at hm; cases hm

theorem pivotAlgState_succ_of_ge (a e : Fin n → R) {k : ℕ} (hk : n ≤ k) :
    pivotAlgState a e (k + 1) = pivotAlgState a e k := by
  rw [pivotAlgState_succ]
  cases (pivotAlgState a e k).2 with | some _ => rfl | none => exact dite_eq_right (not_lt_of_ge hk)

theorem pivotAlgState_succ_of_none_of_lt {a e : Fin n → R} {k : ℕ}
    (hnone : (pivotAlgState a e k).2 = none) (hk : k < n) :
    pivotAlgState a e (k + 1) = match firstNonPosInCol (pivotAlgState a e k).1 ⟨k, hk⟩ with
      | none => ((pivotAlgState a e k).1, none)
      | some ⟨m, _⟩ => if (pivotAlgState a e k).1 m ⟨k, hk⟩ < 0 then
          ((pivotAlgState a e k).1, some (.notTnn m ⟨k, hk⟩))
        else if (pivotAlgState a e k).1 m ⟨k, hk⟩ = 0 &&
            isTriangleInstanceCheck (pivotAlgState a e k).1 m ⟨k, hk⟩ then
          (pivotArray (pivotAlgState a e k).1 m ⟨k, hk⟩, none)
        else ((pivotAlgState a e k).1, some (.inconclusive m ⟨k, hk⟩)) := by
  rw [pivotAlgState_succ, hnone, dite_eq_left hk]

theorem pivotAlgState_succ_of_firstNonPos_none {a e : Fin n → R} {k : ℕ}
    (hnone : (pivotAlgState a e k).2 = none) (hk : k < n)
    (hscan : firstNonPosInCol (pivotAlgState a e k).1 ⟨k, hk⟩ = none) :
    pivotAlgState a e (k + 1) = ((pivotAlgState a e k).1, none) := by
  rw [pivotAlgState_succ_of_none_of_lt hnone hk, hscan]

theorem pivotAlgState_succ_of_firstNonPos_neg {a e : Fin n → R} {k : ℕ} (hk : k < n)
    {m : Fin n} {hkm : ⟨k, hk⟩ ≤ m} (hnone : (pivotAlgState a e k).2 = none)
    (hscan : firstNonPosInCol (pivotAlgState a e k).1 ⟨k, hk⟩ = some ⟨m, hkm⟩)
    (hneg : (pivotAlgState a e k).1 m ⟨k, hk⟩ < 0) :
    pivotAlgState a e (k + 1) = ((pivotAlgState a e k).1, some (.notTnn m ⟨k, hk⟩)) := by
  simp [pivotAlgState_succ_of_none_of_lt hnone hk, hscan, hneg]

theorem pivotAlgState_succ_of_firstNonPos_zero {a e : Fin n → R} {k : ℕ} (hk : k < n)
    {m : Fin n} {hkm : ⟨k, hk⟩ ≤ m} (hnone : (pivotAlgState a e k).2 = none)
    (hscan : firstNonPosInCol (pivotAlgState a e k).1 ⟨k, hk⟩ = some ⟨m, hkm⟩)
    (hzero : (pivotAlgState a e k).1 m ⟨k, hk⟩ = 0)
    (htri : isTriangleInstanceCheck (pivotAlgState a e k).1 m ⟨k, hk⟩ = true) :
    pivotAlgState a e (k + 1) = (pivotArray (pivotAlgState a e k).1 m ⟨k, hk⟩, none) := by
  simp [pivotAlgState_succ_of_none_of_lt hnone hk, hscan, hzero, htri]

/-- Final report produced by the intermediate pivot algorithm on `a, e : Fin n → R`. -/
def pivotAlgReport (a e : Fin n → R) : PivotAlgReport n R :=
  match pivotAlgState a e n with
  | (A, none) => .tnn A | (A, some (.notTnn m k)) => .notTnn A m k
  | (A, some (.inconclusive m k)) => .inconclusive A m k

lemma pivotAlgReport_def (a e : Fin n → R) : pivotAlgReport a e = match pivotAlgState a e n with
    | (A, none) => .tnn A | (A, some (.notTnn m k)) => .notTnn A m k
    | (A, some (.inconclusive m k)) => .inconclusive A m k := rfl

theorem pivotAlgReport_tnn_iff (a e : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    pivotAlgReport a e = .tnn A ↔ pivotAlgState a e n = (A, none) := by
  rw [pivotAlgReport_def]; rcases pivotAlgState a e n with ⟨B, _ | ⟨m, k⟩ | ⟨m, k⟩⟩ <;> simp

theorem pivotAlgReport_notTnn_iff (a e : Fin n → R) (A : Matrix (Fin n) (Fin n) R) (m k : Fin n) :
    pivotAlgReport a e = .notTnn A m k ↔ pivotAlgState a e n = (A, some (.notTnn m k)) := by
  rw [pivotAlgReport_def]; rcases pivotAlgState a e n with ⟨B, _ | ⟨m', k'⟩ | ⟨m', k'⟩⟩ <;> simp

theorem pivotAlgReport_inconclusive_iff (a e : Fin n → R) (A : Matrix (Fin n) (Fin n) R)
    (m k : Fin n) : pivotAlgReport a e = .inconclusive A m k ↔
      pivotAlgState a e n = (A, some (.inconclusive m k)) := by
  rw [pivotAlgReport_def]; rcases pivotAlgState a e n with ⟨B, _ | ⟨m', k'⟩ | ⟨m', k'⟩⟩ <;> simp

end PivotAlgorithm

/-! ### $O(n^3)$ operation bound, non-inconclusiveness, and TNN witness -/

section PivotAlgCorrectness

section AlgebraicOrder

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- Operations performed during a single active column step `k` on `A`. -/
def pivotAlgStepOps (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : ℕ :=
  firstNonPosInColOps A k + match firstNonPosInCol A k with
    | none => 0
    | some ⟨m, _⟩ => if A m k < 0 then 1
        else if A m k = 0 && isTriangleInstanceCheck A m k then n ^ 2 else 0

lemma pivotAlgStepOps_def (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    pivotAlgStepOps A k = firstNonPosInColOps A k + match firstNonPosInCol A k with
      | none => 0
      | some ⟨m, _⟩ => if A m k < 0 then 1
          else if A m k = 0 && isTriangleInstanceCheck A m k then n ^ 2 else 0 := rfl

private lemma pivotAlgStepOps_le (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    pivotAlgStepOps A k ≤ n + n ^ 2 := by
  rw [pivotAlgStepOps_def]
  have hscan := firstNonPosInColOps_le A k; have hn_pos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n k.pos
  rcases firstNonPosInCol A k with _ | ⟨m, _⟩ <;> dsimp only
  · omega
  · split_ifs <;> omega

/-- Total number of arithmetic and comparison operations performed by the intermediate pivot
algorithm on `a, e : Fin n → R`. -/
def pivotAlgOps (a e : Fin n → R) : ℕ :=
  n ^ 2 + (Finset.range n).sum fun k ↦ if hk : k < n then
    if (pivotAlgState a e k).2 = none then pivotAlgStepOps (pivotAlgState a e k).1 ⟨k, hk⟩
    else 0 else 0

lemma pivotAlgOps_def (a e : Fin n → R) :
    pivotAlgOps a e = n ^ 2 + (Finset.range n).sum fun k ↦ if hk : k < n then
      if (pivotAlgState a e k).2 = none then pivotAlgStepOps (pivotAlgState a e k).1 ⟨k, hk⟩
      else 0 else 0 := rfl

/-- Cubic $O(n^3)$ operation bound for `pivotAlgOps`. -/
theorem pivotAlgOps_le (a e : Fin n → R) :
    pivotAlgOps a e ≤ n ^ 3 + 2 * n ^ 2 ∧ pivotAlgOps a e ≤ (n + 1) ^ 3 := by
  have hsum : (Finset.range n).sum (fun k ↦ if hk : k < n then
      if (pivotAlgState a e k).2 = none then pivotAlgStepOps (pivotAlgState a e k).1 ⟨k, hk⟩
      else 0 else 0) ≤ n * (n + n ^ 2) :=
    (Finset.sum_le_sum fun k hk_mem ↦ by
      rw [dite_eq_left (Finset.mem_range.mp hk_mem)]
      split_ifs with h <;> [exact pivotAlgStepOps_le _ _; exact Nat.zero_le _]).trans (by simp)
  have h1 : pivotAlgOps a e ≤ n ^ 3 + 2 * n ^ 2 := by
    rw [pivotAlgOps_def]; exact (Nat.add_le_add_left hsum _).trans_eq (by ring)
  exact ⟨h1, h1.trans (by nlinarith)⟩

/-- Exact one-step case split for active `pivotAlgState` when `(k, k)` is a triangle
instance. -/
theorem pivotAlgState_step_cases {a e : Fin n → R} {k : ℕ} (hk : k < n)
    (hnone : (pivotAlgState a e k).2 = none)
    (hT_ex : ∃ f g : Fin (n - k) → R,
      IsTriangleInstance (pivotAlgState a e k).1 ⟨k, hk⟩ ⟨k, hk⟩ f g) :
    (firstNonPosInCol (pivotAlgState a e k).1 ⟨k, hk⟩ = none ∧
      pivotAlgState a e (k + 1) = ((pivotAlgState a e k).1, none)) ∨
    (∃ m : Fin n, ∃ hkm : ⟨k, hk⟩ ≤ m,
      firstNonPosInCol (pivotAlgState a e k).1 ⟨k, hk⟩ = some ⟨m, hkm⟩ ∧
      (pivotAlgState a e k).1 m ⟨k, hk⟩ < 0 ∧
      pivotAlgState a e (k + 1) = ((pivotAlgState a e k).1, some (.notTnn m ⟨k, hk⟩))) ∨
    (∃ m : Fin n, ∃ hkm : ⟨k, hk⟩ ≤ m,
      firstNonPosInCol (pivotAlgState a e k).1 ⟨k, hk⟩ = some ⟨m, hkm⟩ ∧
      (pivotAlgState a e k).1 m ⟨k, hk⟩ = 0 ∧
      pivotAlgState a e (k + 1) = (pivotArray (pivotAlgState a e k).1 m ⟨k, hk⟩, none)) := by
  obtain ⟨f, g, hT⟩ := hT_ex
  cases hscan : firstNonPosInCol (pivotAlgState a e k).1 ⟨k, hk⟩ with
  | none => exact Or.inl ⟨rfl, pivotAlgState_succ_of_firstNonPos_none hnone hk hscan⟩
  | some p =>
    rcases p with ⟨m, hkm⟩
    obtain ⟨_, hm_le, _⟩ := (firstNonPosInCol_some_iff _ ⟨k, hk⟩ m).mp ⟨hkm, hscan⟩
    by_cases hneg : (pivotAlgState a e k).1 m ⟨k, hk⟩ < 0
    · exact Or.inr (Or.inl ⟨m, hkm, rfl, hneg,
        pivotAlgState_succ_of_firstNonPos_neg hk hnone hscan hneg⟩)
    · have hz : (pivotAlgState a e k).1 m ⟨k, hk⟩ = 0 := le_antisymm hm_le (not_lt.mp hneg)
      have htri := (isTriangleInstanceCheck_eq_true_iff _ m ⟨k, hk⟩).mpr ⟨_, _, hT.restrict_row hkm⟩
      exact Or.inr (Or.inr ⟨m, hkm, rfl, hz,
        pivotAlgState_succ_of_firstNonPos_zero hk hnone hscan hz htri⟩)

/-- Core loop invariant for active states (`snd = none`) at step `k ≤ n`: the `(k, k)` subtriangle
is a triangle instance, columns `< k` are nonnegative below the diagonal with positives strictly
above zeros, and entries strictly above the diagonal vanish. -/
theorem pivotAlgState_active_invariant (a e : Fin n → R) :
    ∀ k ≤ n, (pivotAlgState a e k).2 = none →
      let A := (pivotAlgState a e k).1
      (∀ hkn : k < n, ∃ f g : Fin (n - k) → R, IsTriangleInstance A ⟨k, hkn⟩ ⟨k, hkn⟩ f g) ∧
        (∀ j : Fin n, j.1 < k →
          (∀ i : Fin n, j ≤ i → 0 ≤ A i j) ∧
          (∀ i₁ i₂ : Fin n, j ≤ i₁ → i₁ ≤ i₂ → A i₁ j = 0 → A i₂ j = 0)) ∧
        (∀ i j : Fin n, i < j → A i j = 0)
  | 0, _, _ => ⟨fun h0 ↦ ⟨a, e, by simpa using origArray_isTriangleInstance_zero a e h0⟩,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ _ hij ↦ origArray_apply_of_lt a e hij⟩
  | k + 1, hkn, hnone => by
    have hk : k < n := hkn
    have hnone_k := pivotAlgState_snd_eq_none_of_le (Nat.le_succ k) hnone
    obtain ⟨hT_k, hcol_k, hupper_k⟩ := pivotAlgState_active_invariant a e k hk.le hnone_k
    obtain ⟨f, g, hT⟩ := hT_k hk
    rcases pivotAlgState_step_cases hk hnone_k ⟨f, g, hT⟩ with
      ⟨hscan, hst⟩ | ⟨_, _, _, _, hst⟩ | ⟨m, hkm, hscan, hm_zero, hst⟩
    · rw [congrArg Prod.fst hst]; have hpos := (firstNonPosInCol_none_iff _ ⟨k, hk⟩).mp hscan
      refine ⟨fun hk1 ↦ ⟨_, _, hT.succ hk1⟩, fun j hj ↦ ?_, hupper_k⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
      · exact hcol_k j hj_lt
      · obtain rfl : j = ⟨k, hk⟩ := Fin.ext hj_eq
        exact ⟨fun i hji ↦ (hpos i hji).le, fun i₁ _ hji1 _ hz ↦ absurd hz (hpos i₁ hji1).ne'⟩
    · rw [hst] at hnone; cases hnone
    · obtain ⟨_, _, habove_pos⟩ := (firstNonPosInCol_some_iff _ ⟨k, hk⟩ m).mp ⟨hkm, hscan⟩
      rw [congrArg Prod.fst hst]; dsimp only
      refine ⟨fun hk1 ↦ ⟨_, _, (hT.pivotArray_subtriangle hkm hk1).2⟩, fun j hj ↦ ?_,
        fun i j hij ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · have hnot_mem : ∀ i : Fin n, ¬ ((⟨k, hk⟩ : Fin n) ≤ m ∧ m ≤ i ∧
              (⟨k, hk⟩ : Fin n) ≤ j ∧ j.1 - k ≤ i.1 - m.1) := fun _ ⟨_, _, hkj, _⟩ ↦ by
            have : k ≤ j.1 := hkj; omega
          simpa [pivotArray_apply_of_not_mem _ (hnot_mem _)] using hcol_k j hj_lt
        · obtain rfl : j = ⟨k, hk⟩ := Fin.ext hj_eq
          have hcol_pos : ∀ i : Fin n, (⟨k, hk⟩ : Fin n) ≤ i → i < m →
              0 < pivotArray (pivotAlgState a e k).1 m ⟨k, hk⟩ i ⟨k, hk⟩ := fun i hki him ↦ by
            rw [pivotArray_apply_of_not_mem _ fun ⟨_, hmi, _⟩ ↦ not_le_of_gt him hmi]
            exact habove_pos i hki him
          have hcol_zero : ∀ i : Fin n, m ≤ i →
              pivotArray (pivotAlgState a e k).1 m ⟨k, hk⟩ i ⟨k, hk⟩ = 0 := fun i hmi ↦ by
            rw [pivotArray_apply_col _ hkm hmi, hm_zero]
          exact ⟨fun i hki ↦ (lt_or_ge i m).elim (fun h ↦ (hcol_pos i hki h).le)
              fun h ↦ (hcol_zero i h).ge,
            fun i₁ i₂ hki1 hi12 hzero ↦ (lt_or_ge i₁ m).elim
              (fun h ↦ absurd hzero (hcol_pos i₁ hki1 h).ne') fun h ↦ hcol_zero i₂ (h.trans hi12)⟩
      · rw [pivotArray_apply_of_not_mem _ fun ⟨hkm', hmi, hkj, _⟩ ↦ by
          have : k ≤ m.1 := hkm'; have : m.1 ≤ i.1 := hmi; have : k ≤ j.1 := hkj
          have : i.1 < j.1 := hij; omega]; exact hupper_k i j hij

/-- No step of `pivotAlgState` ever produces `.inconclusive`. -/
theorem pivotAlgState_snd_ne_inconclusive (a e : Fin n → R) (s : ℕ) (m k : Fin n) :
    (pivotAlgState a e s).2 ≠ some (.inconclusive m k) := by
  induction s with
  | zero => simp
  | succ s ih =>
    cases hs : (pivotAlgState a e s).2 with
    | some _ => rw [pivotAlgState_succ_of_some hs, hs]; rw [hs] at ih; exact ih
    | none =>
      by_cases hsn : s < n
      · rcases pivotAlgState_step_cases hsn hs
            ((pivotAlgState_active_invariant a e s hsn.le hs).1 hsn) with
          ⟨_, hst⟩ | ⟨_, _, _, _, hst⟩ | ⟨_, _, _, _, hst⟩ <;> simp [hst]
      · rw [pivotAlgState_succ_of_ge a e (not_lt.mp hsn), hs]; simp

/-- `pivotAlgReport` never terminates with an inconclusive report. -/
theorem pivotAlgReport_ne_inconclusive (a e : Fin n → R) (A : Matrix (Fin n) (Fin n) R)
    (m k : Fin n) : pivotAlgReport a e ≠ .inconclusive A m k := by
  intro h; rw [pivotAlgReport_inconclusive_iff] at h
  exact pivotAlgState_snd_ne_inconclusive a e n m k (congrArg Prod.snd h)

end AlgebraicOrder

section PathMatrixAndTnn

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]

/-- At every active step `k ≤ n`, the current array has path matrix equal to
`basisChangeMatrix R a e`. -/
theorem gridPathMatrix_pivotAlgState_of_none (a e : Fin n → R) :
    ∀ k ≤ n, (pivotAlgState a e k).2 = none →
      gridPathMatrix (pivotAlgState a e k).1 = basisChangeMatrix R a e
  | 0, _, _ => by rw [pivotAlgState_zero]; exact gridPathMatrix_origArray a e
  | k + 1, hkn, hnone => by
    have hk : k < n := hkn; have hnone_k := pivotAlgState_snd_eq_none_of_le (Nat.le_succ k) hnone
    have ih := gridPathMatrix_pivotAlgState_of_none a e k hk.le hnone_k
    obtain ⟨f, g, hT⟩ := (pivotAlgState_active_invariant a e k hk.le hnone_k).1 hk
    rcases pivotAlgState_step_cases hk hnone_k ⟨f, g, hT⟩ with
      ⟨_, hst⟩ | ⟨_, _, _, _, hst⟩ | ⟨m, hkm, _, hm_zero, hst⟩
    · rw [congrArg Prod.fst hst]; exact ih
    · rw [hst] at hnone; cases hnone
    · rw [congrArg Prod.fst hst]
      exact (gridPathMatrix_pivotArray_of_entry_eq_zero
        (hT.restrict_row hkm) hm_zero).trans ih

/-- Correctness of a `.tnn A` report: all entries of `A` are nonnegative, its path matrix equals
`basisChangeMatrix R a e`, and `basisChangeMatrix R a e` is totally
nonnegative. -/
theorem pivotAlgReport_tnn_spec [IsStrictOrderedRing R] {a e : Fin n → R}
    {A : Matrix (Fin n) (Fin n) R} (hrep : pivotAlgReport a e = .tnn A) :
    (∀ i j : Fin n, 0 ≤ A i j) ∧ gridPathMatrix A = basisChangeMatrix R a e ∧
      (basisChangeMatrix R a e).IsTotallyNonneg := by
  rw [pivotAlgReport_tnn_iff] at hrep
  have hnone : (pivotAlgState a e n).2 = none := congrArg Prod.snd hrep
  have hA : (pivotAlgState a e n).1 = A := congrArg Prod.fst hrep
  obtain ⟨_, hcol, hupper⟩ := pivotAlgState_active_invariant a e n le_rfl hnone
  have hpath := hA ▸ gridPathMatrix_pivotAlgState_of_none a e n le_rfl hnone
  have hnonneg : ∀ i j : Fin n, 0 ≤ A i j := fun i j ↦
    (le_or_gt j i).elim (fun hji ↦ hA ▸ (hcol j j.isLt).1 i hji) fun hij ↦ by
      rw [← hA, hupper i j hij]
  exact ⟨hnonneg, hpath, hpath ▸ isTotallyNonneg_gridPathMatrix fun i j _ ↦ hnonneg i j⟩

end PathMatrixAndTnn

end PivotAlgCorrectness

end Papers.arxiv_2208_12375
