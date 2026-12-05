module

/- Source paper attribution (adapted work):
   Adapted from: Moawwad El-Mikkawy and AbdelRahman Karawia, "A Hybrid Numerical Algorithm for
   Evaluating n-th Order Tridiagonal Determinants", arXiv:2207.11157 (2022-07-22),
   https://arxiv.org/abs/2207.11157. Copyright (c) 2022 Moawwad El-Mikkawy and AbdelRahman
   Karawia, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Papers.arxiv_2207_11157.Defs

import Mathlib.Tactic.Linarith

/-!
# Hybrid Numerical Tridiagonal Determinant Algorithm (Section 2, Algorithm 3 and Remark)

Formalization of Algorithm 3 (, `Paper.tex:176-192`) and the Section 2 Remark
(`Paper.tex:196-197`) from `arXiv:2207.11157`:

1. **Hybrid numerical algorithm (`Algorithm 3`)**: `hybridPivotLoop`, `hybridPivotState`,
   `hybridRecurrenceLoop`, and `hybridDet`, proving the loop-invariant characterization of
   `hybridPivotState`, the `c₁ = 0` (`d 0 = 0`) edge case (with joint witness
   `hybridAlgorithm_first_pivot_zero_witness_fin_three`), and unconditional determinant
   correctness `hybridDet_eq_det` over every field `K`.
2. **Skipping Step 3 (`Section 2 Remark`)**:
   - Nonzero leading pivots: `hybridRecurrenceSteps_eq_zero_of_forall_pivot_ne_zero`.
   - Real symmetric positive-definite matrices: `hybridRecurrenceSteps_eq_zero_of_posDef`.
   - Strictly row/column diagonally dominant matrices over any normed field `K`:
     `tridiagPivot_norm_gt_of_strictlyRowDiagDom`, `tridiagPivot_ne_zero_of_strictlyRowDiagDom`,
     `hybridRecurrenceSteps_eq_zero_of_strictlyRowDiagDom`, and
     `hybridRecurrenceSteps_eq_zero_of_strictlyColDiagDom`.
   - Joint-hypothesis witnesses: `hybridAlgorithm_nondegenerate_witness_fin_three` (symmetric
     positive-definite and diagonally dominant) and
     `hybridAlgorithm_nonSymm_strictlyDiagDom_witness_fin_three` (non-symmetric strictly row and
     column diagonally dominant).

All results are proved under standard Lean axioms.

## Source correspondence

* `Paper.tex` (`arXiv:2207.11157`, 2022-07-22):
  - Section 2, Algorithm 3 (, lines 176--192): `hybridPivotLoop`, `hybridPivotState`,
    `hybridRecurrenceLoop`, `hybridDet`, `hybridPivotState_idx_eq_of_first_zero`,
    `hybridPivotState_of_first_pivot_zero`, `hybridDet_of_first_pivot_zero`,
    `hybridAlgorithm_first_pivot_zero_witness_fin_three`, `hybridDet_eq_det`.
  - Section 2, Remark (lines 196--197): `hybridRecurrenceSteps_eq_zero_of_forall_pivot_ne_zero`,
    `hybridRecurrenceSteps_eq_zero_of_posDef`, `tridiagPivot_norm_gt_of_strictlyRowDiagDom`,
    `hybridRecurrenceSteps_eq_zero_of_strictlyRowDiagDom`,
    `hybridRecurrenceSteps_eq_zero_of_strictlyColDiagDom`,
    `hybridAlgorithm_nondegenerate_witness_fin_three`,
    `hybridAlgorithm_nonSymm_strictlyDiagDom_witness_fin_three`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_11157

open Matrix

/-! ### 1. Hybrid numerical algorithm (Algorithm 3) -/

section HybridAlgorithm

variable {K : Type*} [Field K]

/-- Bounded while-loop executing Steps 1--2 of the hybrid algorithm: while
`st.idx + 1 < n ∧ st.pivot ≠ 0`, advances to `st.idx + 1`,
`cNext = d (st.idx + 1) - a st.idx * b st.idx / st.pivot`, and `fNext = cNext * st.currMinor`. -/
noncomputable def hybridPivotLoop (a b d : ℕ → K) (n : ℕ) :
    ℕ → HybridPivotStep K → HybridPivotStep K
  | 0, st => st
  | fuel + 1, st =>
      @ite _ (st.idx + 1 < n ∧ st.pivot ≠ 0) (Classical.propDecidable _)
        (let cNext := d (st.idx + 1) - a st.idx * b st.idx / st.pivot
         let fNext := cNext * st.currMinor
         hybridPivotLoop a b d n fuel ⟨st.idx + 1, cNext, st.currMinor, fNext⟩)
        st

/-- Definitional equation for `hybridPivotLoop`. -/
theorem hybridPivotLoop_def (a b d : ℕ → K) (n : ℕ) :
    hybridPivotLoop a b d n = fun fuel st ↦ match fuel with
      | 0 => st
      | fuel + 1 =>
          @ite _ (st.idx + 1 < n ∧ st.pivot ≠ 0) (Classical.propDecidable _)
            (let cNext := d (st.idx + 1) - a st.idx * b st.idx / st.pivot
             let fNext := cNext * st.currMinor
             hybridPivotLoop a b d n fuel ⟨st.idx + 1, cNext, st.currMinor, fNext⟩)
            st := by
  ext fuel st <;> cases fuel <;> rfl

/-- Base evaluation `hybridPivotLoop a b d n 0 st = st`. -/
@[simp, grind =]
theorem hybridPivotLoop_zero (a b d : ℕ → K) (n : ℕ) (st : HybridPivotStep K) :
    hybridPivotLoop a b d n 0 st = st := by rfl

/-- Step evaluation of `hybridPivotLoop`. -/
@[simp, grind =]
theorem hybridPivotLoop_succ (a b d : ℕ → K) (n fuel : ℕ) (st : HybridPivotStep K) :
    hybridPivotLoop a b d n (fuel + 1) st =
      @ite _ (st.idx + 1 < n ∧ st.pivot ≠ 0) (Classical.propDecidable _)
        (let cNext := d (st.idx + 1) - a st.idx * b st.idx / st.pivot
         let fNext := cNext * st.currMinor
         hybridPivotLoop a b d n fuel ⟨st.idx + 1, cNext, st.currMinor, fNext⟩)
        st := by rfl

/-- Terminal state reached after Step 2 of the hybrid algorithm on an `n × n` tridiagonal matrix.
-/
noncomputable def hybridPivotState (a b d : ℕ → K) (n : ℕ) : HybridPivotStep K :=
  hybridPivotLoop a b d n (n - 1) ⟨0, d 0, 1, d 0⟩

/-- Definitional equation for `hybridPivotState`. -/
theorem hybridPivotState_def (a b d : ℕ → K) (n : ℕ) :
    hybridPivotState a b d n = hybridPivotLoop a b d n (n - 1) ⟨0, d 0, 1, d 0⟩ := by rfl

/-- Base evaluation `hybridPivotState a b d 0 = ⟨0, d 0, 1, d 0⟩`. -/
@[simp, grind =]
theorem hybridPivotState_zero (a b d : ℕ → K) :
    hybridPivotState a b d 0 = ⟨0, d 0, 1, d 0⟩ := by rfl

/-- Base evaluation `hybridPivotState a b d 1 = ⟨0, d 0, 1, d 0⟩`. -/
@[simp, grind =]
theorem hybridPivotState_one (a b d : ℕ → K) :
    hybridPivotState a b d 1 = ⟨0, d 0, 1, d 0⟩ := by rfl

/-- Step 3 three-term fallback loop of the hybrid algorithm, executing `steps` iterations starting
at index `k` (`1 ≤ k`) and computing `d k * fCurr - a (k - 1) * b (k - 1) * fPrev`. -/
def hybridRecurrenceLoop (a b d : ℕ → K) : ℕ → ℕ → K → K → K
  | 0, _, _, fCurr => fCurr
  | steps + 1, k, fPrev, fCurr =>
      hybridRecurrenceLoop a b d steps (k + 1) fCurr
        (d k * fCurr - a (k - 1) * b (k - 1) * fPrev)

/-- Definitional equation for `hybridRecurrenceLoop`. -/
theorem hybridRecurrenceLoop_def (a b d : ℕ → K) :
    hybridRecurrenceLoop a b d = fun steps k fPrev fCurr ↦ match steps with
      | 0 => fCurr
      | steps + 1 =>
          hybridRecurrenceLoop a b d steps (k + 1) fCurr
            (d k * fCurr - a (k - 1) * b (k - 1) * fPrev) := by
  ext steps k fPrev fCurr
  cases steps <;> rfl

/-- Base evaluation `hybridRecurrenceLoop a b d 0 k fPrev fCurr = fCurr`. -/
@[simp, grind =]
theorem hybridRecurrenceLoop_zero (a b d : ℕ → K) (k : ℕ) (fPrev fCurr : K) :
    hybridRecurrenceLoop a b d 0 k fPrev fCurr = fCurr := by rfl

/-- Recursive step of `hybridRecurrenceLoop`. -/
@[simp, grind =]
theorem hybridRecurrenceLoop_succ (a b d : ℕ → K) (steps k : ℕ) (fPrev fCurr : K) :
    hybridRecurrenceLoop a b d (steps + 1) k fPrev fCurr =
      hybridRecurrenceLoop a b d steps (k + 1) fCurr
        (d k * fCurr - a (k - 1) * b (k - 1) * fPrev) := by rfl

/-- Determinant of `tridiagMatrix a b d n` evaluated by the hybrid numerical algorithm. -/
noncomputable def hybridDet (a b d : ℕ → K) (n : ℕ) : K :=
  if n = 0 then 1
  else
    let st := hybridPivotState a b d n
    hybridRecurrenceLoop a b d (n - 1 - st.idx) (st.idx + 1) st.prevMinor st.currMinor

/-- Definitional equation for `hybridDet`. -/
theorem hybridDet_def (a b d : ℕ → K) (n : ℕ) :
    hybridDet a b d n =
      if n = 0 then 1
      else
        let st := hybridPivotState a b d n
        hybridRecurrenceLoop a b d (n - 1 - st.idx) (st.idx + 1) st.prevMinor st.currMinor := by
  rfl

/-- Evaluation `hybridDet a b d 0 = 1`. -/
@[simp, grind =]
theorem hybridDet_zero (a b d : ℕ → K) : hybridDet a b d 0 = 1 := by rfl

/-- Evaluation `hybridDet a b d 1 = d 0`. -/
@[simp, grind =]
theorem hybridDet_one (a b d : ℕ → K) : hybridDet a b d 1 = d 0 := by
  rw [hybridDet_def]
  simp

private lemma hybridPivotLoop_invariant (a b d : ℕ → K) (n fuel : ℕ) (st : HybridPivotStep K)
    (hlt : st.idx < n) (hfuel : n ≤ st.idx + fuel + 1)
    (hne : ∀ r < st.idx, tridiagPivot a b d r ≠ 0)
    (hpivot : st.pivot = tridiagPivot a b d st.idx)
    (hprev : st.prevMinor = (tridiagMatrix a b d st.idx).det)
    (hcurr : st.currMinor = (tridiagMatrix a b d (st.idx + 1)).det) :
    let st' := hybridPivotLoop a b d n fuel st
    st'.idx < n ∧
      (∀ r < st'.idx, tridiagPivot a b d r ≠ 0) ∧
      st'.pivot = tridiagPivot a b d st'.idx ∧
      st'.prevMinor = (tridiagMatrix a b d st'.idx).det ∧
      st'.currMinor = (tridiagMatrix a b d (st'.idx + 1)).det ∧
      (st'.idx + 1 = n ∨ tridiagPivot a b d st'.idx = 0) := by
  induction fuel generalizing st with
  | zero =>
    rw [hybridPivotLoop_zero]
    refine ⟨hlt, hne, hpivot, hprev, hcurr, Or.inl (by omega)⟩
  | succ fuel ih =>
    rw [hybridPivotLoop_succ]
    by_cases hcond : st.idx + 1 < n ∧ st.pivot ≠ 0
    · rw [ite_eq_left hcond]
      dsimp only
      have hne1 : ∀ r < st.idx + 1, tridiagPivot a b d r ≠ 0 := fun r hr ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
        · exact hne r hr'
        · exact hpivot ▸ hcond.2
      have hpivot1 :
          d (st.idx + 1) - a st.idx * b st.idx / st.pivot = tridiagPivot a b d (st.idx + 1) := by
        rw [hpivot, tridiagPivot_succ]
      have hcurr1 :
          (d (st.idx + 1) - a st.idx * b st.idx / st.pivot) * st.currMinor =
            (tridiagMatrix a b d (st.idx + 1 + 1)).det := by
        rw [hpivot1, hcurr, ← det_tridiagMatrix_succ_eq_tridiagPivot_mul a b d hne1]
      exact ih ⟨st.idx + 1, _, st.currMinor, _⟩ hcond.1 (by dsimp; omega) hne1 hpivot1 hcurr hcurr1
    · rw [ite_eq_right hcond]
      refine ⟨hlt, hne, hpivot, hprev, hcurr, ?_⟩
      by_cases hlt1 : st.idx + 1 < n
      · exact Or.inr (hpivot ▸ not_not.mp fun hnz ↦ hcond ⟨hlt1, hnz⟩)
      · exact Or.inl (by omega)

private lemma hybridPivotState_invariant {a b d : ℕ → K} {n : ℕ} (hn : 1 ≤ n) :
    let st := hybridPivotState a b d n
    st.idx < n ∧
      (∀ r < st.idx, tridiagPivot a b d r ≠ 0) ∧
      st.pivot = tridiagPivot a b d st.idx ∧
      st.prevMinor = (tridiagMatrix a b d st.idx).det ∧
      st.currMinor = (tridiagMatrix a b d (st.idx + 1)).det ∧
      (st.idx + 1 = n ∨ tridiagPivot a b d st.idx = 0) :=
  hybridPivotLoop_invariant a b d n (n - 1) ⟨0, d 0, 1, d 0⟩ hn (by omega)
    (fun r hr ↦ absurd hr (Nat.not_lt_zero r)) (tridiagPivot_zero a b d).symm
    (det_tridiagMatrix_zero a b d).symm (det_tridiagMatrix_one a b d).symm

/-- For `1 ≤ n`, the terminal index `(hybridPivotState a b d n).idx` satisfies `idx < n`. -/
theorem hybridPivotState_idx_lt (a b d : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (hybridPivotState a b d n).idx < n :=
  (hybridPivotState_invariant hn).1

/-- For `1 ≤ n`, every pivot strictly preceding `(hybridPivotState a b d n).idx` is nonzero. -/
theorem hybridPivotState_forall_lt_pivot_ne_zero (a b d : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    ∀ r < (hybridPivotState a b d n).idx, tridiagPivot a b d r ≠ 0 :=
  (hybridPivotState_invariant hn).2.1

/-- For `1 ≤ n`, `(hybridPivotState a b d n).pivot` equals `tridiagPivot a b d idx`. -/
theorem hybridPivotState_pivot_eq (a b d : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (hybridPivotState a b d n).pivot = tridiagPivot a b d (hybridPivotState a b d n).idx :=
  (hybridPivotState_invariant hn).2.2.1

/-- For `1 ≤ n`, `(hybridPivotState a b d n).prevMinor` equals the `idx × idx` leading principal
minor `(tridiagMatrix a b d idx).det`. -/
theorem hybridPivotState_prevMinor_eq_det (a b d : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (hybridPivotState a b d n).prevMinor =
      (tridiagMatrix a b d (hybridPivotState a b d n).idx).det :=
  (hybridPivotState_invariant hn).2.2.2.1

/-- For `1 ≤ n`, `(hybridPivotState a b d n).currMinor` equals the `(idx + 1) × (idx + 1)`
leading principal minor `(tridiagMatrix a b d (idx + 1)).det`. -/
theorem hybridPivotState_currMinor_eq_det (a b d : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (hybridPivotState a b d n).currMinor =
      (tridiagMatrix a b d ((hybridPivotState a b d n).idx + 1)).det :=
  (hybridPivotState_invariant hn).2.2.2.2.1

/-- For `1 ≤ n`, Step 2 stops either at the end of the matrix (`idx + 1 = n`) or at a zero pivot
(`tridiagPivot a b d idx = 0`). -/
theorem hybridPivotState_idx_add_one_eq_or_pivot_eq_zero (a b d : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (hybridPivotState a b d n).idx + 1 = n ∨
      tridiagPivot a b d (hybridPivotState a b d n).idx = 0 :=
  (hybridPivotState_invariant hn).2.2.2.2.2

/-- Exact characterization of the stopping index `(hybridPivotState a b d n).idx`: it equals the
unique index `k < n` whose preceding pivots are all nonzero and where `k + 1 = n` or
`tridiagPivot a b d k = 0`. -/
theorem hybridPivotState_idx_eq_of_first_zero (a b d : ℕ → K) {n k : ℕ} (hk : k < n)
    (hne : ∀ r < k, tridiagPivot a b d r ≠ 0)
    (hstop : k + 1 = n ∨ tridiagPivot a b d k = 0) :
    (hybridPivotState a b d n).idx = k := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hk)
  have hm_lt := hybridPivotState_idx_lt a b d hn
  have hm_ne := hybridPivotState_forall_lt_pivot_ne_zero a b d hn
  have hm_stop := hybridPivotState_idx_add_one_eq_or_pivot_eq_zero a b d hn
  rcases lt_trichotomy (hybridPivotState a b d n).idx k with hmk | hmk | hkm
  · rcases hm_stop with heq | hzero
    · omega
    · exact absurd hzero (hne _ hmk)
  · exact hmk
  · rcases hstop with heq | hzero
    · omega
    · exact absurd hzero (hm_ne _ hkm)

/-- For `1 ≤ n`, the Step 2 index and Step 3 iteration count sum to `n - 1`. -/
theorem hybridPivotState_idx_add_recurrenceSteps (a b d : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (hybridPivotState a b d n).idx + (n - 1 - (hybridPivotState a b d n).idx) = n - 1 := by
  have hlt := hybridPivotState_idx_lt a b d hn
  omega

/-- Edge case `c₁ = 0` (`d 0 = 0`) for Step 2 of Algorithm 3: when `d 0 = 0`, Step 2 stops
immediately at `idx = 0` (`m = 1`) with terminal state `⟨0, 0, 1, 0⟩`. -/
theorem hybridPivotState_of_first_pivot_zero (a b d : ℕ → K) (hd0 : d 0 = 0) (n : ℕ) :
    hybridPivotState a b d n = ⟨0, 0, 1, 0⟩ := by
  cases n with
  | zero => simp [hd0]
  | succ m =>
    rw [hybridPivotState_def, hd0]
    cases m with
    | zero => rfl
    | succ k =>
      rw [Nat.succ_sub_one, hybridPivotLoop_succ, ite_eq_right (fun h ↦ h.2 rfl)]

/-- Edge case `c₁ = 0` (`d 0 = 0`) for Step 3 of Algorithm 3: for `1 ≤ n` and `d 0 = 0`,
`hybridDet a b d n` executes `n - 1` iterations of `hybridRecurrenceLoop` starting at `k = 1`
with `(fPrev, fCurr) = (1, 0)`. -/
theorem hybridDet_of_first_pivot_zero (a b d : ℕ → K) (hd0 : d 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    hybridDet a b d n = hybridRecurrenceLoop a b d (n - 1) 1 1 0 := by
  have hne : n ≠ 0 := by omega
  rw [hybridDet_def, ite_eq_right hne, hybridPivotState_of_first_pivot_zero a b d hd0 n]
  simp

/-- Non-degenerate joint witness on `Fin 3` over `ℚ` for the zero-first-pivot branch (`d 0 = 0`):
with `a = 1`, `b = 2`, and `d = (0, 3, 4)`, the hybrid loop halts immediately at `⟨0, 0, 1, 0⟩`,
performs `2` three-term fallback recurrence steps, and evaluates both `hybridDet` and the matrix
determinant to `-8`. -/
theorem hybridAlgorithm_first_pivot_zero_witness_fin_three :
    let a : ℕ → ℚ := fun _ ↦ 1
    let b : ℕ → ℚ := fun _ ↦ 2
    let d : ℕ → ℚ := fun i ↦ if i = 0 then 0 else (i + 2 : ℚ)
    d 0 = 0 ∧
      hybridPivotState a b d 3 = ⟨0, 0, 1, 0⟩ ∧
      3 - 1 - (hybridPivotState a b d 3).idx = 2 ∧
      hybridDet a b d 3 = -8 ∧
      (tridiagMatrix a b d 3).det = -8 := by
  intro a b d
  have hd0 : d 0 = 0 := rfl
  have hst : hybridPivotState a b d 3 = ⟨0, 0, 1, 0⟩ :=
    hybridPivotState_of_first_pivot_zero a b d hd0 3
  have hsteps : 3 - 1 - (hybridPivotState a b d 3).idx = 2 := by
    rw [hst]
    rfl
  have hdet : (tridiagMatrix a b d 3).det = -8 := by
    rw [det_tridiagMatrix_add_two, det_tridiagMatrix_add_two, det_tridiagMatrix_one,
      det_tridiagMatrix_zero]
    norm_num [a, b, d]
  have hhdet : hybridDet a b d 3 = -8 := by
    rw [hybridDet_of_first_pivot_zero a b d hd0 (by omega : 1 ≤ 3)]
    simp [a, b, d]
    norm_num
  exact ⟨hd0, hst, hsteps, hhdet, hdet⟩

private lemma hybridRecurrenceLoop_eq_det (a b d : ℕ → K) (steps : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {fPrev fCurr : K} (hPrev : fPrev = (tridiagMatrix a b d (k - 1)).det)
    (hCurr : fCurr = (tridiagMatrix a b d k).det) :
    hybridRecurrenceLoop a b d steps k fPrev fCurr = (tridiagMatrix a b d (k + steps)).det := by
  induction steps generalizing k fPrev fCurr with
  | zero => simpa using hCurr
  | succ steps ih =>
    rcases k with _ | j
    · omega
    · rw [hybridRecurrenceLoop_succ]
      have hnext :
          d (j + 1) * fCurr - a (j + 1 - 1) * b (j + 1 - 1) * fPrev =
            (tridiagMatrix a b d (j + 2)).det := by
        have hprev' : fPrev = (tridiagMatrix a b d j).det := hPrev
        rw [Nat.add_sub_cancel, hprev', hCurr, det_tridiagMatrix_add_two]
      have hm : j + 1 + 1 + steps = j + 1 + (steps + 1) := by omega
      rw [ih (by omega) hCurr hnext, hm]

/-- **Correctness of the hybrid tridiagonal determinant algorithm**: for every field `K`, every
`n : ℕ`, and all tridiagonal entries `a, b, d : ℕ → K`,
`hybridDet a b d n = (tridiagMatrix a b d n).det` unconditionally. -/
theorem hybridDet_eq_det (a b d : ℕ → K) (n : ℕ) :
    hybridDet a b d n = (tridiagMatrix a b d n).det := by
  cases n with
  | zero => rw [hybridDet_zero, det_tridiagMatrix_zero]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    rw [hybridDet_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hprev := hybridPivotState_prevMinor_eq_det a b d hn
    have hcurr := hybridPivotState_currMinor_eq_det a b d hn
    have hlt := hybridPivotState_idx_lt a b d hn
    have heq :
        (hybridPivotState a b d (m + 1)).idx + 1 +
          (m + 1 - 1 - (hybridPivotState a b d (m + 1)).idx) = m + 1 := by omega
    rw [hybridRecurrenceLoop_eq_det a b d _ (Nat.succ_pos _) (by simpa using hprev) hcurr, heq]

end HybridAlgorithm

/-! ### 2. Skipping Step 3 under nonzero pivots, positive definiteness, and diagonal dominance -/

section RemarkSkipStep3

/-- Whenever `1 ≤ n` and all leading pivots `tridiagPivot a b d i` (`i + 1 < n`) are nonzero,
Step 2 advances all the way to `n - 1`, Step 3 executes `0` iterations, and
`hybridDet a b d n = (hybridPivotState a b d n).currMinor`. -/
theorem hybridRecurrenceSteps_eq_zero_of_forall_pivot_ne_zero {K : Type*} [Field K]
    (a b d : ℕ → K) {n : ℕ} (hn : 1 ≤ n)
    (hc : ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0) :
    (hybridPivotState a b d n).idx = n - 1 ∧
      n - 1 - (hybridPivotState a b d n).idx = 0 ∧
      hybridDet a b d n = (hybridPivotState a b d n).currMinor := by
  have hidx : (hybridPivotState a b d n).idx = n - 1 :=
    hybridPivotState_idx_eq_of_first_zero a b d (by omega : n - 1 < n)
      (fun r hr ↦ hc r (by omega)) (Or.inl (by omega))
  have hsteps : n - 1 - (hybridPivotState a b d n).idx = 0 := by rw [hidx, Nat.sub_self]
  refine ⟨hidx, hsteps, ?_⟩
  have hne : n ≠ 0 := by omega
  rw [hybridDet_def, ite_eq_right hne]
  dsimp only
  rw [hsteps, hybridRecurrenceLoop_zero]

/-- For any `1 ≤ n` and positive-definite real tridiagonal matrix `tridiagMatrix a b d n`, every
auxiliary pivot is strictly positive (`tridiagPivot_pos_of_posDef`), so Step 3 of Algorithm 3
executes `0` iterations (`idx = n - 1`, `steps = 0`, and `hybridDet = currMinor`). -/
theorem hybridRecurrenceSteps_eq_zero_of_posDef {n : ℕ} {a b d : ℕ → ℝ}
    (hn : 1 ≤ n) (hpd : (tridiagMatrix a b d n).PosDef) :
    (hybridPivotState a b d n).idx = n - 1 ∧
      n - 1 - (hybridPivotState a b d n).idx = 0 ∧
      hybridDet a b d n = (hybridPivotState a b d n).currMinor := by
  have hpos := tridiagPivot_pos_of_posDef hpd
  exact hybridRecurrenceSteps_eq_zero_of_forall_pivot_ne_zero a b d hn
    fun i hi ↦ ne_of_gt (hpos ⟨i, Nat.lt_of_succ_lt hi⟩)

/-- For any strictly row diagonally dominant tridiagonal matrix `tridiagMatrix a b d n` over a
normed field `K`, every leading pivot satisfies `‖a i‖ < ‖tridiagPivot a b d i‖` (`i + 1 < n`). -/
theorem tridiagPivot_norm_gt_of_strictlyRowDiagDom {K : Type*} [NormedField K]
    {n : ℕ} {a b d : ℕ → K}
    (hdom : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, ‖tridiagMatrix a b d n i j‖ < ‖tridiagMatrix a b d n i i‖) :
    ∀ i, i + 1 < n → ‖a i‖ < ‖tridiagPivot a b d i‖ := by
  intro i hi
  induction i with
  | zero =>
    have hj₁ : (⟨1, hi⟩ : Fin n) ∈ Finset.univ.erase ⟨0, Nat.lt_of_succ_lt hi⟩ :=
      Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
    have hle := Finset.single_le_sum
      (fun j _ ↦ norm_nonneg (tridiagMatrix a b d n ⟨0, Nat.lt_of_succ_lt hi⟩ j)) hj₁
    have hlt := lt_of_le_of_lt hle (hdom ⟨0, Nat.lt_of_succ_lt hi⟩)
    simp only [tridiagMatrix_apply] at hlt
    simpa [tridiagPivot_zero] using hlt
  | succ k ih =>
    have hk_lt : ‖a k‖ < ‖tridiagPivot a b d k‖ := ih (Nat.lt_of_succ_lt hi)
    have hc_pos : 0 < ‖tridiagPivot a b d k‖ := lt_of_le_of_lt (norm_nonneg _) hk_lt
    have hj₁ : (⟨k, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨k + 1, Nat.lt_of_succ_lt hi⟩ :=
      Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
    have hj₂ : (⟨k + 2, hi⟩ : Fin n) ∈ Finset.univ.erase ⟨k + 1, Nat.lt_of_succ_lt hi⟩ :=
      Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
    have hsub :
        ({⟨k, by omega⟩, ⟨k + 2, hi⟩} : Finset (Fin n)) ⊆
          Finset.univ.erase ⟨k + 1, Nat.lt_of_succ_lt hi⟩ := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hj₁
      · rw [Finset.mem_singleton.mp hj']
        exact hj₂
    have hsum :
        ‖tridiagMatrix a b d n ⟨k + 1, Nat.lt_of_succ_lt hi⟩ ⟨k, by omega⟩‖ +
            ‖tridiagMatrix a b d n ⟨k + 1, Nat.lt_of_succ_lt hi⟩ ⟨k + 2, hi⟩‖ ≤
          ∑ j ∈ Finset.univ.erase ⟨k + 1, Nat.lt_of_succ_lt hi⟩,
            ‖tridiagMatrix a b d n ⟨k + 1, Nat.lt_of_succ_lt hi⟩ j‖ := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ ↦ norm_nonneg (tridiagMatrix a b d n ⟨k + 1, Nat.lt_of_succ_lt hi⟩ j))
      rwa [Finset.sum_insert (by simp), Finset.sum_singleton] at hle
    have hrow_lt := lt_of_le_of_lt hsum (hdom ⟨k + 1, Nat.lt_of_succ_lt hi⟩)
    rw [tridiagMatrix_apply, tridiagMatrix_apply, tridiagMatrix_apply] at hrow_lt
    dsimp only at hrow_lt
    split_ifs at hrow_lt <;> try omega
    have hdiv : ‖a k * b k / tridiagPivot a b d k‖ ≤ ‖b k‖ := by
      rw [norm_div, norm_mul, div_le_iff₀ hc_pos, mul_comm ‖b k‖]
      exact mul_le_mul_of_nonneg_right hk_lt.le (norm_nonneg (b k))
    have hrev := norm_sub_norm_le (d (k + 1)) (a k * b k / tridiagPivot a b d k)
    rw [tridiagPivot_succ]
    linarith

/-- For any strictly row diagonally dominant tridiagonal matrix `tridiagMatrix a b d n` over a
normed field `K`, all leading pivots `tridiagPivot a b d i` (`i + 1 < n`) are nonzero. -/
theorem tridiagPivot_ne_zero_of_strictlyRowDiagDom {K : Type*} [NormedField K]
    {n : ℕ} {a b d : ℕ → K}
    (hdom : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, ‖tridiagMatrix a b d n i j‖ < ‖tridiagMatrix a b d n i i‖) :
    ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0 := by
  have hgt := tridiagPivot_norm_gt_of_strictlyRowDiagDom hdom
  intro i hi
  exact norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg (a i)) (hgt i hi))

/-- For any `1 ≤ n` and strictly row diagonally dominant tridiagonal matrix
`tridiagMatrix a b d n` over a normed field `K`, Step 3 of Algorithm 3 executes `0` iterations
(`idx = n - 1`, `steps = 0`, and `hybridDet = currMinor`). -/
theorem hybridRecurrenceSteps_eq_zero_of_strictlyRowDiagDom {K : Type*} [NormedField K]
    {n : ℕ} {a b d : ℕ → K} (hn : 1 ≤ n)
    (hdom : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, ‖tridiagMatrix a b d n i j‖ < ‖tridiagMatrix a b d n i i‖) :
    (hybridPivotState a b d n).idx = n - 1 ∧
      n - 1 - (hybridPivotState a b d n).idx = 0 ∧
      hybridDet a b d n = (hybridPivotState a b d n).currMinor :=
  hybridRecurrenceSteps_eq_zero_of_forall_pivot_ne_zero a b d hn
    (tridiagPivot_ne_zero_of_strictlyRowDiagDom hdom)

/-- For any `1 ≤ n` and strictly column diagonally dominant tridiagonal matrix
`tridiagMatrix a b d n` over a normed field `K`, transposing to
`(tridiagMatrix a b d n)ᵀ = tridiagMatrix b a d n` and applying `tridiagPivot_swap` shows that all
leading pivots are nonzero, so Step 3 of Algorithm 3 executes `0` iterations (`idx = n - 1`,
`steps = 0`, and `hybridDet = currMinor`). -/
theorem hybridRecurrenceSteps_eq_zero_of_strictlyColDiagDom {K : Type*} [NormedField K]
    {n : ℕ} {a b d : ℕ → K} (hn : 1 ≤ n)
    (hdom : ∀ j : Fin n,
      ∑ i ∈ Finset.univ.erase j, ‖tridiagMatrix a b d n i j‖ < ‖tridiagMatrix a b d n j j‖) :
    (hybridPivotState a b d n).idx = n - 1 ∧
      n - 1 - (hybridPivotState a b d n).idx = 0 ∧
      hybridDet a b d n = (hybridPivotState a b d n).currMinor := by
  have hdomT :
      ∀ i : Fin n,
        ∑ j ∈ Finset.univ.erase i, ‖tridiagMatrix b a d n i j‖ <
          ‖tridiagMatrix b a d n i i‖ := by
    intro i
    simpa only [← tridiagMatrix_transpose a b d n, transpose_apply] using hdom i
  have hneT := tridiagPivot_ne_zero_of_strictlyRowDiagDom hdomT
  refine hybridRecurrenceSteps_eq_zero_of_forall_pivot_ne_zero a b d hn fun i hi ↦ ?_
  rw [← tridiagPivot_swap a b d i]
  exact hneT i hi

/-- **Non-degenerate joint-hypothesis witness for Algorithm 3 and the Section 2 Remark**: on `Fin 3`
over `ℝ` with main diagonal `4` and off-diagonals `1`, `1 ≤ 3`, `(tridiagMatrix a b d 3).PosDef`,
strict row diagonal dominance, strict column diagonal dominance, Step 3 skipped (`idx = 2`,
`steps = 0`), and `hybridDet a b d 3 = 56 ∧ (tridiagMatrix a b d 3).det = 56` hold simultaneously.
-/
theorem hybridAlgorithm_nondegenerate_witness_fin_three :
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun _ ↦ 1
    let d : ℕ → ℝ := fun _ ↦ 4
    1 ≤ 3 ∧
      (tridiagMatrix a b d 3).PosDef ∧
      (∀ i : Fin 3,
        ∑ j ∈ Finset.univ.erase i, ‖tridiagMatrix a b d 3 i j‖ <
          ‖tridiagMatrix a b d 3 i i‖) ∧
      (∀ j : Fin 3,
        ∑ i ∈ Finset.univ.erase j, ‖tridiagMatrix a b d 3 i j‖ <
          ‖tridiagMatrix a b d 3 j j‖) ∧
      (hybridPivotState a b d 3).idx = 2 ∧
      3 - 1 - (hybridPivotState a b d 3).idx = 0 ∧
      hybridDet a b d 3 = 56 ∧
      (tridiagMatrix a b d 3).det = 56 := by
  intro a b d
  have hn : 1 ≤ 3 := by omega
  have hpd : (tridiagMatrix a b d 3).PosDef := by
    rw [posDef_symm_tridiagMatrix_iff]
    intro i
    fin_cases i <;> simp [a, d] <;> norm_num
  have hrow :
      ∀ i : Fin 3,
        ∑ j ∈ Finset.univ.erase i, ‖tridiagMatrix a b d 3 i j‖ <
          ‖tridiagMatrix a b d 3 i i‖ := by
    intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
    fin_cases i <;> simp [a, b, d]
    norm_num
  have hcol :
      ∀ j : Fin 3,
        ∑ i ∈ Finset.univ.erase j, ‖tridiagMatrix a b d 3 i j‖ <
          ‖tridiagMatrix a b d 3 j j‖ := by
    intro j
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), Fin.sum_univ_three]
    fin_cases j <;> simp [a, b, d]
    norm_num
  have hskip := hybridRecurrenceSteps_eq_zero_of_posDef hn hpd
  have hdet : (tridiagMatrix a b d 3).det = 56 := by
    rw [det_tridiagMatrix_add_two, det_tridiagMatrix_add_two, det_tridiagMatrix_one,
      det_tridiagMatrix_zero]
    norm_num [a, b, d]
  exact ⟨hn, hpd, hrow, hcol, hskip.1, hskip.2.1, by rw [hybridDet_eq_det, hdet], hdet⟩

/-- Non-degenerate joint witness on `Fin 3` over `ℝ` for a non-symmetric strictly row and column
diagonally dominant tridiagonal matrix (`a = 1`, `b = 2`, `d = (4, 5, 6)`): the matrix fails
symmetry, satisfies strict row and column diagonal dominance, skips the fallback recurrence
(`idx = 2`, `steps = 0`), and evaluates both `hybridDet` and the matrix determinant to `100`. -/
theorem hybridAlgorithm_nonSymm_strictlyDiagDom_witness_fin_three :
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun _ ↦ 2
    let d : ℕ → ℝ := fun i ↦ ((i + 4 : ℕ) : ℝ)
    1 ≤ 3 ∧
      ¬ (tridiagMatrix a b d 3).IsSymm ∧
      (∀ i : Fin 3,
        ∑ j ∈ Finset.univ.erase i, ‖tridiagMatrix a b d 3 i j‖ <
          ‖tridiagMatrix a b d 3 i i‖) ∧
      (∀ j : Fin 3,
        ∑ i ∈ Finset.univ.erase j, ‖tridiagMatrix a b d 3 i j‖ <
          ‖tridiagMatrix a b d 3 j j‖) ∧
      (hybridPivotState a b d 3).idx = 2 ∧
      3 - 1 - (hybridPivotState a b d 3).idx = 0 ∧
      hybridDet a b d 3 = 100 ∧
      (tridiagMatrix a b d 3).det = 100 := by
  intro a b d
  have hn : 1 ≤ 3 := by omega
  have hnsymm : ¬ (tridiagMatrix a b d 3).IsSymm := by
    intro hsymm
    have h01 : tridiagMatrix a b d 3 1 0 = tridiagMatrix a b d 3 0 1 :=
      congr_fun (congr_fun hsymm 0) 1
    simp [a, b] at h01
  have hrow :
      ∀ i : Fin 3,
        ∑ j ∈ Finset.univ.erase i, ‖tridiagMatrix a b d 3 i j‖ <
          ‖tridiagMatrix a b d 3 i i‖ := by
    intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
    fin_cases i <;> simp [a, b, d] <;> norm_num
  have hcol :
      ∀ j : Fin 3,
        ∑ i ∈ Finset.univ.erase j, ‖tridiagMatrix a b d 3 i j‖ <
          ‖tridiagMatrix a b d 3 j j‖ := by
    intro j
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), Fin.sum_univ_three]
    fin_cases j <;> simp [a, b, d] <;> norm_num
  have hskip := hybridRecurrenceSteps_eq_zero_of_strictlyRowDiagDom hn hrow
  have hdet : (tridiagMatrix a b d 3).det = 100 := by
    rw [det_tridiagMatrix_add_two, det_tridiagMatrix_add_two, det_tridiagMatrix_one,
      det_tridiagMatrix_zero]
    norm_num [a, b, d]
  exact ⟨hn, hnsymm, hrow, hcol, hskip.1, hskip.2.1, by rw [hybridDet_eq_det, hdet], hdet⟩

end RemarkSkipStep3

end Papers.arxiv_2207_11157
