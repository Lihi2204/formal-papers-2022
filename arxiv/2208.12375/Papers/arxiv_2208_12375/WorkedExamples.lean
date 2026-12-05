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

public import Papers.arxiv_2208_12375.MainTheorem

import Papers.arxiv_2208_12375.PivotInvariance

/-!
# Worked Examples and Joint Non-Vacuity Witnesses

This module verifies the worked numerical examples from Galvin and Zhang
(`main.tex`) together with joint intended-domain non-vacuity checks
on `ℝ` and over arbitrary strict ordered commutative rings.

## Main declarations

- `Papers.arxiv_2208_12375.pivotAlgReport_goodExample`,
  `Papers.arxiv_2208_12375.pivotAlgReport_goodExample_thirdPivot`:
  trace of `pivotAlgReport` on `a = ![3, 8, 7, 5, 2, 7]`, `e = ![2, 1, 3, 7, 3, 4]` and comparison
  between Figure `\label{good-network-3-ex}` (`A₂`) and the third-pivot output `A₃`.
- `Papers.arxiv_2208_12375.origArray_badExample_finFour`,
  `Papers.arxiv_2208_12375.origArray_badExample_entry_three_one`,
  `Papers.arxiv_2208_12375.pivotAlgReport_badExample`,
  `Papers.arxiv_2208_12375.negWitness_badExample`:
  explicit `4 × 4` network, algorithm trace, and negative-minor witness
  on `a = ![11, 8, 3, 1]`, `e = ![10, 9, 2, 1]`.
- `Papers.arxiv_2208_12375.negWitness_figSignPat`:
  `7 × 7` sign-pattern backward-marking trace.
- `Papers.arxiv_2208_12375.basisChangeMatrix_goodExample`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_badExample`:
  explicit `7 × 7` and `5 × 5` evaluations of
  `basisChangeMatrix` together with their total-nonnegativity / non-total-nonnegativity verdicts.
- `Papers.arxiv_2208_12375.pivotAlgorithm_joint_nonvacuity`,
  `Papers.arxiv_2208_12375.mainTheorem_joint_nonvacuity`:
  joint intended-domain non-vacuity witnesses exercising `thm_mainGZ_real`, `thm_mainGP`,
  `resGrowthNetwork`, and `claim_alg_works`.

## Source correspondence

Source file: `main.tex`:
- `\label{ex-mainGZ-good}` (`main.tex:180-197`): `basisChangeMatrix_goodExample`.
- `\label{ex-mainGZ-bad}` (`main.tex:199-215`): `basisChangeMatrix_badExample`.
- `\label{ex-good-quick-alg}`,
  `\label{fig-sign-pat}` (`main.tex:505-528, 591-611`): `pivotAlgReport_goodExample`,
  `pivotAlgReport_goodExample_thirdPivot`, `origArray_badExample_finFour`,
  `origArray_badExample_entry_three_one`, `pivotAlgReport_badExample`, `negWitness_badExample`,
  `negWitness_figSignPat`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted third pivot at `[5, 5]` on Figure
`\label{good-network-3-ex}` (`main.tex:505`) and the `[4, 2]` arithmetic discrepancy (`8 - 2 = 6`
vs. `7`) in Figure `\label{bad-network-ex}` (`main.tex:523`).
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset

section ExamplesAndSharpness

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Step-by-step trace of `pivotAlgReport` on `a = ![3, 8, 7, 5, 2, 7]` and
`e = ![2, 1, 3, 7, 3, 4]`, witnessing total nonnegativity of `basisChangeMatrix`. -/
theorem pivotAlgReport_goodExample :
    let a : Fin 6 → R := ![3, 8, 7, 5, 2, 7]; let e : Fin 6 → R := ![2, 1, 3, 7, 3, 4]
    let A₁ := pivotArray (origArray a e) 2 0; let A₂ := pivotArray A₁ 4 2
    let A₃ := pivotArray A₂ 4 4
    pivotAlgReport a e = .tnn A₃ ∧ (∀ i j : Fin 6, 0 ≤ A₃ i j) ∧
      gridPathMatrix A₃ = basisChangeMatrix R a e ∧
      (basisChangeMatrix R a e).IsTotallyNonneg := by
  intro a e A₁ A₂ A₃; set A₀ := origArray a e
  have hT0 := origArray_isTriangleInstance_zero a e (by decide)
  have hT2 := ((hT0.pivotArray_subtriangle (m := 2) (by decide : (0 : Fin 6) ≤ 2)
    (by decide)).2).succ (by decide)
  have hT4 := ((hT2.pivotArray_subtriangle (m := 4) (by decide : (2 : Fin 6) ≤ 4)
    (by decide)).2).succ (by decide)
  have step_none : ∀ {k : ℕ} (hk : k < 6) {B : Matrix (Fin 6) (Fin 6) R},
      pivotAlgState a e k = (B, none) → (∀ i : Fin 6, ⟨k, hk⟩ ≤ i → 0 < B i ⟨k, hk⟩) →
      pivotAlgState a e (k + 1) = (B, none) := fun {k} hk {B} hst hpos ↦ by
    simpa [hst] using pivotAlgState_succ_of_firstNonPos_none (congrArg Prod.snd hst) hk
      (by simpa [hst] using (firstNonPosInCol_none_iff _ ⟨k, hk⟩).mpr hpos)
  have step_pivot : ∀ {k : ℕ} (hk : k < 6) {m : Fin 6} (hkm : ⟨k, hk⟩ ≤ m)
      {B : Matrix (Fin 6) (Fin 6) R}, pivotAlgState a e k = (B, none) →
      (∃ f g, IsTriangleInstance B ⟨k, hk⟩ ⟨k, hk⟩ f g) → B m ⟨k, hk⟩ = 0 →
      (∀ i : Fin 6, ⟨k, hk⟩ ≤ i → i < m → 0 < B i ⟨k, hk⟩) →
      pivotAlgState a e (k + 1) = (pivotArray B m ⟨k, hk⟩, none) :=
    fun {k} hk {m} hkm {B} hst ⟨f, g, hT⟩ hz hpos ↦ by
      have hscan := ((firstNonPosInCol_some_iff _ ⟨k, hk⟩ m).mpr ⟨hkm, hz.le, hpos⟩).2
      have htri := (isTriangleInstanceCheck_eq_true_iff _ m ⟨k, hk⟩).mpr ⟨_, _, hT.restrict_row hkm⟩
      simpa [hst] using pivotAlgState_succ_of_firstNonPos_zero hk (congrArg Prod.snd hst)
        (by simpa [hst] using hscan) (by simpa [hst] using hz) (by simpa [hst] using htri)
  have hs1 := step_pivot (k := 0) (by decide) (m := 2) (by decide) rfl ⟨_, _, hT0⟩
    (by norm_num [A₀, a, e]) fun i _ hi2 ↦ by fin_cases i <;> simp at hi2 <;> norm_num [A₀, a, e]
  have hs2 := step_none (k := 1) (by decide) hs1 fun i hi1 ↦ by
    fin_cases i <;> simp at hi1 <;>
      norm_num [A₁, A₀, a, e, pivotArray_apply_of_not_mem, pivotArray_apply_inner]
  have hs3 := step_pivot (k := 2) (by decide) (m := 4) (by decide) hs2 ⟨_, _, hT2⟩
    (by norm_num [A₁, A₀, a, e, pivotArray_apply_inner]) fun i hi2 hi4 ↦ by
      fin_cases i <;> simp at hi2 hi4 <;>
        norm_num [A₁, A₀, a, e, pivotArray_apply_of_not_mem, pivotArray_apply_inner]
  have hs4 := step_none (k := 3) (by decide) hs3 fun i hi3 ↦ by
    fin_cases i <;> simp at hi3 <;>
      norm_num [A₂, A₁, A₀, a, e, pivotArray_apply_of_not_mem, pivotArray_apply_inner]
  have hs5 := step_pivot (k := 4) (by decide) (m := 4) (by decide) hs4 ⟨_, _, hT4⟩
    (by norm_num [A₂, A₁, A₀, a, e, pivotArray_apply_of_not_mem])
    fun i hi4 hlt ↦ absurd (lt_of_le_of_lt hi4 hlt) (lt_irrefl _)
  have hs6 := step_none (k := 5) (by decide) hs5 fun i hi5 ↦ by
    fin_cases i <;> simp at hi5
    norm_num [A₃, A₂, A₁, A₀, a, e, pivotArray_apply_inner, pivotArray_apply_of_not_mem]
  have hrep : pivotAlgReport a e = .tnn A₃ := (pivotAlgReport_tnn_iff a e A₃).mpr hs6
  exact ⟨hrep, pivotAlgReport_tnn_spec hrep⟩

/-- Explicit comparison between the two-pivot network `A₂` of Figure `\label{good-network-3-ex}`
and the actual final output `A₃` of `pivotAlgReport` on `a = ![3, 8, 7, 5, 2, 7]`,
`e = ![2, 1, 3, 7, 3, 4]` (`main.tex:505`): because `A₂ 4 4 = 0`, Algorithm `\ref{alg-main}`
performs a third pivot at `(4, 4)` (`[5, 5]`), yielding `A₃ ≠ A₂` while preserving nonnegativity
and `gridPathMatrix A₃ = gridPathMatrix A₂`. -/
theorem pivotAlgReport_goodExample_thirdPivot :
    let a : Fin 6 → R := ![3, 8, 7, 5, 2, 7]; let e : Fin 6 → R := ![2, 1, 3, 7, 3, 4]
    let A₁ := pivotArray (origArray a e) 2 0; let A₂ := pivotArray A₁ 4 2
    let A₃ := pivotArray A₂ 4 4
    A₂ 4 4 = 0 ∧ A₂ 5 4 = 1 ∧ A₃ 5 4 = 0 ∧ A₂ 5 5 = 5 ∧ A₃ 5 5 = 6 ∧ A₃ ≠ A₂ ∧
      pivotAlgReport a e = .tnn A₃ ∧ pivotAlgReport a e ≠ .tnn A₂ ∧
      (∀ i j : Fin 6, 0 ≤ A₂ i j) ∧ gridPathMatrix A₃ = gridPathMatrix A₂ := by
  intro a e A₁ A₂ A₃
  have hrep := pivotAlgReport_goodExample (R := R)
  have hA2_44 : A₂ 4 4 = 0 := by
    norm_num [A₂, A₁, a, e, pivotArray_apply_of_not_mem]
  have hA2_54 : A₂ 5 4 = 1 := by
    norm_num [A₂, A₁, a, e, pivotArray_apply_of_not_mem]
  have hA3_54 : A₃ 5 4 = 0 := by
    rw [show A₃ = pivotArray A₂ 4 4 from rfl, pivotArray_apply_col A₂ (by decide) (by decide),
      hA2_44]
  have hA2_55 : A₂ 5 5 = 5 := by
    norm_num [A₂, A₁, a, e, pivotArray_apply_of_not_mem]
  have hA3_55 : A₃ 5 5 = 6 := by
    norm_num [A₃, A₂, A₁, a, e, pivotArray_apply_inner, pivotArray_apply_of_not_mem]
  have hne : A₃ ≠ A₂ := fun h ↦ by
    have h54 : A₃ 5 4 = A₂ 5 4 := congrArg (fun M ↦ M 5 4) h
    rw [hA3_54, hA2_54] at h54
    exact zero_ne_one h54
  have hrep_ne : pivotAlgReport a e ≠ .tnn A₂ := by
    rw [hrep.1]
    intro h
    exact hne (PivotAlgReport.tnn.inj h)
  have hnonneg2 : ∀ i j : Fin 6, 0 ≤ A₂ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A₂, A₁, a, e, pivotArray_apply_col, pivotArray_apply_inner,
        pivotArray_apply_of_not_mem, origArray_apply_of_le, origArray_apply_of_lt]
  have hT0 := origArray_isTriangleInstance_zero a e (by decide)
  have hT2 := ((hT0.pivotArray_subtriangle (m := 2) (by decide : (0 : Fin 6) ≤ 2)
    (by decide)).2).succ (by decide)
  have hT4 := ((hT2.pivotArray_subtriangle (m := 4) (by decide : (2 : Fin 6) ≤ 4)
    (by decide)).2).succ (by decide)
  have hgrid : gridPathMatrix A₃ = gridPathMatrix A₂ :=
    gridPathMatrix_pivotArray_of_entry_eq_zero hT4 hA2_44
  exact ⟨hA2_44, hA2_54, hA3_54, hA2_55, hA3_55, hne, hrep.1, hrep_ne, hnonneg2, hgrid⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Explicit `4 × 4` network output by `pivotAlgReport` on
`a = ![11, 8, 3, 1]`, `e = ![10, 9, 2, 1]` (with entry `(3, 1)` equal to `8 - 2 = 6`). -/
theorem origArray_badExample_finFour :
    let a : Fin 4 → R := ![11, 8, 3, 1]; let e : Fin 4 → R := ![10, 9, 2, 1]
    origArray a e = Matrix.of
      ![![1, 0, 0, 0], ![2, -2, 0, 0], ![9, -1, -7, 0], ![10, 6, -6, -9]] := by
  intro a e
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | (rw [origArray_apply_of_le a e (by decide)]
       norm_num [a, e, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl])
    | (rw [origArray_apply_of_lt a e (by decide)]; simp)

/-- On `ℝ`, the `[4, 2]` (`0`-indexed `(3, 1)`) entry of `A(a, e)` for `a = ![11, 8, 3, 1]`,
`e = ![10, 9, 2, 1]` in Figure `\label{bad-network-ex}` evaluates `8 - 2 = 6` rather than `7`. -/
theorem origArray_badExample_entry_three_one :
    let a : Fin 4 → ℝ := ![11, 8, 3, 1]; let e : Fin 4 → ℝ := ![10, 9, 2, 1]
    origArray a e 3 1 = 8 - 2 ∧ origArray a e 3 1 = 6 ∧ origArray a e 3 1 ≠ 7 := by
  intro a e
  have h6 : origArray a e 3 1 = 6 := by
    rw [origArray_badExample_finFour]
    simp
  exact ⟨h6.trans (by norm_num), h6, by linarith⟩

/-- Concrete trace of `pivotAlgReport` on `a = ![11, 8, 3, 1]`, `e = ![10, 9, 2, 1]`,
terminating at `(1, 1)` with `.notTnn (origArray a e) 1 1`. -/
theorem pivotAlgReport_badExample :
    let a : Fin 4 → R := ![11, 8, 3, 1]; let e : Fin 4 → R := ![10, 9, 2, 1]
    pivotAlgReport a e = .notTnn (origArray a e) 1 1 := by
  intro a e; set A := origArray a e
  have hscan0 := (firstNonPosInCol_none_iff A 0).mpr fun i _ ↦ by fin_cases i <;> norm_num [A, a, e]
  have hs1 := pivotAlgState_succ_of_firstNonPos_none (a := a) (e := e) (k := 0) rfl (by decide)
    hscan0
  have hscan1 := ((firstNonPosInCol_some_iff A 1 1).mpr ⟨by decide, by norm_num [A, a, e],
    fun i hi hlt ↦ absurd (lt_of_le_of_lt hi hlt) (lt_irrefl _)⟩).2
  have hs2 : pivotAlgState a e 2 = (A, some (.notTnn 1 1)) := by
    simpa [hs1] using pivotAlgState_succ_of_firstNonPos_neg (k := 1) (by decide)
      (congrArg Prod.snd hs1) (by simpa [hs1] using hscan1) (by simp only [hs1]; norm_num [A, a, e])
  exact (pivotAlgReport_notTnn_iff a e A 1 1).mpr
    ((pivotAlgState_of_le_of_some (by decide : 2 ≤ 4) (congrArg Prod.snd hs2)).trans hs2)

private lemma list_ofFn_fin_eq {d N : ℕ} {f : Fin d → Fin N} {L : List (Fin N)}
    (hd : d = L.length) (hf : ∀ i : Fin L.length, (f ⟨i.1, hd.symm ▸ i.isLt⟩).1 = L[i.1].1) :
    List.ofFn f = L :=
  List.ext_getElem (by simp [hd]) fun i hi _ ↦ Fin.ext <|
    (congrArg Fin.val (List.getElem_ofFn ..)).trans (hf ⟨i, by simpa [hd] using hi⟩)

/-- Negative-minor witness trace on `a = ![11, 8, 3, 1]`, `e = ![10, 9, 2, 1]`: reports
`.notTnn (origArray a e) 1 1`, marks `[0, 1]`, rows `[1, 2]`, columns `[0, 1]`, and witnesses the
negative `2 × 2` minor `-2 < 0`. -/
theorem negWitness_badExample :
    let a : Fin 4 → R := ![11, 8, 3, 1]; let e : Fin 4 → R := ![10, 9, 2, 1]
    let A := origArray a e
    pivotAlgReport a e = .notTnn A 1 1 ∧ negWitnessMarks A 1 1 = [0, 1] ∧
      negWitnessLen A 1 1 = 1 ∧ List.ofFn (negWitnessTurns A 1 1) = [0, 1] ∧
      List.ofFn (negWitnessRows A 1 1) = [1, 2] ∧ List.ofFn (negWitnessCols A 1 1) = [0, 1] ∧
      ((basisChangeMatrix R a e).submatrix ![1, 2] ![0, 1]).det = -2 ∧
      ((basisChangeMatrix R a e).submatrix (negWitnessRows A 1 1)
        (negWitnessCols A 1 1)).det < 0 ∧
      ¬ (basisChangeMatrix R a e).IsTotallyNonneg := by
  intro a e A
  have hrep : pivotAlgReport a e = .notTnn A 1 1 := pivotAlgReport_badExample
  have hmax0 := (maxPosColBefore_some_iff A 0 1 0).mpr ⟨by decide, by norm_num [A, a, e],
    fun j' h0 h1 ↦ by fin_cases j' <;> simp at h0 h1⟩
  have hmarks : negWitnessMarks A 1 1 = [0, 1] := by
    simp [negWitnessMarks_def, hmax0]
  have hlen : negWitnessLen A 1 1 = 1 := by simp [negWitnessLen_def, hmarks]
  have hspec := pivotAlgReport_notTnn_spec hrep
  have h10 : basisChangeMatrix R a e 1 0 = 1 := by
    rw [show basisChangeMatrix R a e 1 0 = (a 0 - e 0) *
      basisChangeMatrix R a e 0 0 from basisChangeMatrix_succ_zero a e 0,
      basisChangeMatrix_zero_zero]; norm_num [a, e]
  have h20 : basisChangeMatrix R a e 2 0 = 2 := by
    rw [show basisChangeMatrix R a e 2 0 = (a 0 - e 1) *
      basisChangeMatrix R a e 1 0 from basisChangeMatrix_succ_zero a e 1,
      h10]; norm_num [a, e]
  have h21 : basisChangeMatrix R a e 2 1 = 0 := by
    rw [show basisChangeMatrix R a e 2 1 = basisChangeMatrix R a e 1 0 +
      (a 1 - e 1) * basisChangeMatrix R a e 1 1 from
        basisChangeMatrix_succ_succ_of_lt a e 1 0 (by decide),
      h10, basisChangeMatrix_diag]; norm_num [a, e]
  have hdet : ((basisChangeMatrix R a e).submatrix ![1, 2] ![0, 1]).det = -2 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, h10, basisChangeMatrix_diag, h20, h21]; norm_num
  have hL : negWitnessLen A 1 1 + 1 = ([1, 2] : List (Fin 5)).length := by simp [hlen]
  exact ⟨hrep, hmarks, hlen, (list_ofFn_negWitnessTurns A 1 1).trans hmarks,
    list_ofFn_fin_eq hL fun i ↦ by fin_cases i <;> simp [negWitnessRows_val, hlen],
    list_ofFn_fin_eq hL fun i ↦ by fin_cases i <;> simp [negWitnessCols_val, hlen],
    hdet, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2⟩

/-- Concrete verification on an explicit `7 × 7` sign-pattern array: `negWitnessMarks` produces
`l = 4`, marked columns `[0, 1, 2, 3, 5]`, consecutive sources `[3, 4, 5, 6, 7]`, consecutive sinks
`[1, 2, 3, 4, 5]`, and a strictly negative `5 × 5` minor. -/
theorem negWitness_figSignPat :
    let A : Matrix (Fin 7) (Fin 7) R := Matrix.of
      ![![1, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0],
        ![1, 1, 1, 1, 0, 0, 0], ![1, 0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 1, 0],
        ![1, 0, 1, 0, 0, -1, 1]]
    IsNegPivotWitnessAt A 6 5 ∧ negWitnessMarks A 6 5 = [0, 1, 2, 3, 5] ∧
      negWitnessLen A 6 5 = 4 ∧ List.ofFn (negWitnessTurns A 6 5) = [0, 1, 2, 3, 5] ∧
      List.ofFn (negWitnessRows A 6 5) = [3, 4, 5, 6, 7] ∧
      List.ofFn (negWitnessCols A 6 5) = [1, 2, 3, 4, 5] ∧
      ((gridPathMatrix A).submatrix (negWitnessRows A 6 5)
        (negWitnessCols A 6 5)).det < 0 := by
  intro A
  have hW : IsNegPivotWitnessAt A 6 5 := ⟨by decide,
    fun j hj i hji ↦ by fin_cases j <;> simp at hj <;> fin_cases i <;> simp at hji <;> norm_num [A],
    fun j hj i₁ i₂ hji1 hi12 hz ↦ by
      fin_cases j <;> simp at hj <;> fin_cases i₁ <;> simp at hji1 <;> norm_num [A] at hz <;>
        fin_cases i₂ <;> simp at hi12 <;> norm_num [A],
    fun i h5i hi6 ↦ by fin_cases i <;> simp at h5i hi6; norm_num [A], by norm_num [A]⟩
  have hm_prev : ∀ r k j : Fin 7, j < k → j.1 + 1 = k.1 → 0 < A r j →
      maxPosColBefore A r k = some j := fun r k j hjk hsucc hpos ↦
    (maxPosColBefore_some_iff A r k j).mpr ⟨hjk, hpos, fun j' h1 h2 ↦ by
      have : j.1 < j'.1 := h1; have : j'.1 < k.1 := h2; omega⟩
  have hm5 := (maxPosColBefore_some_iff A 5 5 3).mpr ⟨by decide, by norm_num [A],
    fun j' h1 h2 ↦ by fin_cases j' <;> simp at h1 h2; norm_num [A]⟩
  have hm4 := hm_prev 4 3 2 (by decide) rfl (by norm_num [A])
  have hm3 := hm_prev 3 2 1 (by decide) rfl (by norm_num [A])
  have hm2 := hm_prev 2 1 0 (by decide) rfl (by norm_num [A])
  have hm1 := (maxPosColBefore_none_iff A 1 0).mpr fun j' hj' ↦ absurd hj' (Fin.not_lt_zero j')
  have hmarks : negWitnessMarks A 6 5 = [0, 1, 2, 3, 5] := by
    simp [negWitnessMarks_def, hm5, hm4, hm3, hm2, hm1]
  have hlen : negWitnessLen A 6 5 = 4 := by simp [negWitnessLen_def, hmarks]
  have hL : negWitnessLen A 6 5 + 1 = ([3, 4, 5, 6, 7] : List (Fin 8)).length := by simp [hlen]
  exact ⟨hW, hmarks, hlen, (list_ofFn_negWitnessTurns A 6 5).trans hmarks,
    list_ofFn_fin_eq hL fun i ↦ by fin_cases i <;> simp [negWitnessRows_val, hlen],
    list_ofFn_fin_eq hL fun i ↦ by fin_cases i <;> simp [negWitnessCols_val, hlen],
    (det_submatrix_gridPathMatrix_lt_zero_of_negWitness hW).2.2.2.2.2⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma basisChangeMatrix_mk_succ_zero {n : ℕ} (a e : Fin n → R) {m : ℕ} (hm : m < n) :
    basisChangeMatrix R a e ⟨m + 1, Nat.succ_lt_succ hm⟩ 0 =
      (a ⟨0, Nat.zero_lt_of_lt hm⟩ - e ⟨m, hm⟩) *
        basisChangeMatrix R a e ⟨m, Nat.lt_succ_of_lt hm⟩ 0 :=
  basisChangeMatrix_succ_zero a e ⟨m, hm⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma basisChangeMatrix_mk_succ_succ {n : ℕ} (a e : Fin n → R) {m k : ℕ}
    (hm : m < n) (hk : k + 1 < n) :
    basisChangeMatrix R a e ⟨m + 1, Nat.succ_lt_succ hm⟩
        ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt hk)⟩ =
      basisChangeMatrix R a e ⟨m, Nat.lt_succ_of_lt hm⟩
          ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩ +
        (a ⟨k + 1, hk⟩ - e ⟨m, hm⟩) *
          basisChangeMatrix R a e ⟨m, Nat.lt_succ_of_lt hm⟩
            ⟨k + 1, Nat.lt_succ_of_lt hk⟩ :=
  basisChangeMatrix_succ_succ_of_lt a e ⟨m, hm⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ hk

/-- Explicit `7 × 7` change-of-basis matrix and total nonnegativity on
`a = ![3, 8, 7, 5, 2, 7]`, `e = ![2, 1, 3, 7, 3, 4]`. -/
theorem basisChangeMatrix_goodExample :
    let a : Fin 6 → R := ![3, 8, 7, 5, 2, 7]; let e : Fin 6 → R := ![2, 1, 3, 7, 3, 4]
    basisChangeMatrix R a e = Matrix.of
      ![![1, 0, 0, 0, 0, 0, 0],
        ![1, 1, 0, 0, 0, 0, 0],
        ![2, 8, 1, 0, 0, 0, 0],
        ![0, 42, 12, 1, 0, 0, 0],
        ![0, 42, 42, 10, 1, 0, 0],
        ![0, 210, 210, 62, 9, 1, 0],
        ![0, 840, 840, 272, 44, 12, 1]] ∧
      (basisChangeMatrix R a e).IsTotallyNonneg := by
  intro a e
  refine ⟨?_, (thm_mainGZ a e).mpr isRestrictedGrowth_goodExample⟩
  have h10 : basisChangeMatrix R a e 1 0 = 1 := by
    rw [show (1 : Fin 7) = ⟨0 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [basisChangeMatrix_zero_zero, a, e]
  have h20 : basisChangeMatrix R a e 2 0 = 2 := by
    rw [show (2 : Fin 7) = ⟨1 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [show (⟨1, by decide⟩ : Fin 7) = 1 from rfl, h10, a, e]
  have h30 : basisChangeMatrix R a e 3 0 = 0 := by
    rw [show (3 : Fin 7) = ⟨2 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl, h20, a, e]
  have h40 : basisChangeMatrix R a e 4 0 = 0 := by
    rw [show (4 : Fin 7) = ⟨3 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl, h30, a, e]
  have h50 : basisChangeMatrix R a e 5 0 = 0 := by
    rw [show (5 : Fin 7) = ⟨4 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl, h40, a, e]
  have h60 : basisChangeMatrix R a e 6 0 = 0 := by
    rw [show (6 : Fin 7) = ⟨5 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl, h50, a, e]
  have h21 : basisChangeMatrix R a e 2 1 = 8 := by
    simpa [a, e, h10, basisChangeMatrix_diag] using
      basisChangeMatrix_mk_succ_succ a e (m := 1) (k := 0) (by decide) (by decide)
  have h31 : basisChangeMatrix R a e 3 1 = 42 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 2) (k := 0) (by decide) (by decide)
    norm_num [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl,
      show (⟨1, by decide⟩ : Fin 7) = 1 from rfl,
      show (⟨2 + 1, by decide⟩ : Fin 7) = 3 from rfl, h20, h21, a, e] at this
    exact this
  have h41 : basisChangeMatrix R a e 4 1 = 42 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 3) (k := 0) (by decide) (by decide)
    norm_num [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl,
      show (⟨1, by decide⟩ : Fin 7) = 1 from rfl,
      show (⟨3 + 1, by decide⟩ : Fin 7) = 4 from rfl, h30, h31, a, e] at this
    exact this
  have h51 : basisChangeMatrix R a e 5 1 = 210 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 4) (k := 0) (by decide) (by decide)
    norm_num [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl,
      show (⟨1, by decide⟩ : Fin 7) = 1 from rfl,
      show (⟨4 + 1, by decide⟩ : Fin 7) = 5 from rfl, h40, h41, a, e] at this
    exact this
  have h61 : basisChangeMatrix R a e 6 1 = 840 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 5) (k := 0) (by decide) (by decide)
    norm_num [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl,
      show (⟨1, by decide⟩ : Fin 7) = 1 from rfl,
      show (⟨5 + 1, by decide⟩ : Fin 7) = 6 from rfl, h50, h51, a, e] at this
    exact this
  have h32 : basisChangeMatrix R a e 3 2 = 12 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 2) (k := 1) (by decide) (by decide)
    norm_num [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl,
      show (⟨1, by decide⟩ : Fin 7) = 1 from rfl,
      show (⟨2 + 1, by decide⟩ : Fin 7) = 3 from rfl, h21, basisChangeMatrix_diag, a, e] at this
    exact this
  have h42 : basisChangeMatrix R a e 4 2 = 42 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 3) (k := 1) (by decide) (by decide)
    norm_num [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl,
      show (⟨1, by decide⟩ : Fin 7) = 1 from rfl,
      show (⟨2, by decide⟩ : Fin 7) = 2 from rfl,
      show (⟨3 + 1, by decide⟩ : Fin 7) = 4 from rfl, h31, h32, a, e] at this
    exact this
  have h52 : basisChangeMatrix R a e 5 2 = 210 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 4) (k := 1) (by decide) (by decide)
    norm_num [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl,
      show (⟨1, by decide⟩ : Fin 7) = 1 from rfl,
      show (⟨2, by decide⟩ : Fin 7) = 2 from rfl,
      show (⟨4 + 1, by decide⟩ : Fin 7) = 5 from rfl, h41, h42, a, e] at this
    exact this
  have h62 : basisChangeMatrix R a e 6 2 = 840 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 5) (k := 1) (by decide) (by decide)
    norm_num [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl,
      show (⟨1, by decide⟩ : Fin 7) = 1 from rfl,
      show (⟨2, by decide⟩ : Fin 7) = 2 from rfl,
      show (⟨5 + 1, by decide⟩ : Fin 7) = 6 from rfl, h51, h52, a, e] at this
    exact this
  have h43 : basisChangeMatrix R a e 4 3 = 10 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 3) (k := 2) (by decide) (by decide)
    norm_num [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl,
      show (⟨2, by decide⟩ : Fin 7) = 2 from rfl,
      show (⟨3 + 1, by decide⟩ : Fin 7) = 4 from rfl, h32, basisChangeMatrix_diag, a, e] at this
    exact this
  have h53 : basisChangeMatrix R a e 5 3 = 62 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 4) (k := 2) (by decide) (by decide)
    norm_num [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl,
      show (⟨2, by decide⟩ : Fin 7) = 2 from rfl,
      show (⟨3, by decide⟩ : Fin 7) = 3 from rfl,
      show (⟨4 + 1, by decide⟩ : Fin 7) = 5 from rfl, h42, h43, a, e] at this
    exact this
  have h63 : basisChangeMatrix R a e 6 3 = 272 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 5) (k := 2) (by decide) (by decide)
    norm_num [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl,
      show (⟨2, by decide⟩ : Fin 7) = 2 from rfl,
      show (⟨3, by decide⟩ : Fin 7) = 3 from rfl,
      show (⟨5 + 1, by decide⟩ : Fin 7) = 6 from rfl, h52, h53, a, e] at this
    exact this
  have h54 : basisChangeMatrix R a e 5 4 = 9 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 4) (k := 3) (by decide) (by decide)
    norm_num [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl,
      show (⟨3, by decide⟩ : Fin 7) = 3 from rfl,
      show (⟨4 + 1, by decide⟩ : Fin 7) = 5 from rfl, h43, basisChangeMatrix_diag, a, e] at this
    exact this
  have h64 : basisChangeMatrix R a e 6 4 = 44 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 5) (k := 3) (by decide) (by decide)
    norm_num [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl,
      show (⟨3, by decide⟩ : Fin 7) = 3 from rfl,
      show (⟨4, by decide⟩ : Fin 7) = 4 from rfl,
      show (⟨5 + 1, by decide⟩ : Fin 7) = 6 from rfl, h53, h54, a, e] at this
    exact this
  have h65 : basisChangeMatrix R a e 6 5 = 12 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 5) (k := 4) (by decide) (by decide)
    norm_num [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl,
      show (⟨4, by decide⟩ : Fin 7) = 4 from rfl,
      show (⟨5 + 1, by decide⟩ : Fin 7) = 6 from rfl, h54, basisChangeMatrix_diag, a, e] at this
    exact this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisChangeMatrix_diag, basisChangeMatrix_eq_zero_of_lt,
      h10, h20, h30, h40, h50, h60, h21, h31, h41, h51, h61, h32, h42, h52, h62,
      h43, h53, h63, h54, h64, h65]

/-- Explicit `5 × 5` change-of-basis matrix on `a = ![11, 8, 3, 1]`,
`e = ![10, 9, 2, 1]`: all entries are nonnegative, yet the `{1, 2} × {0, 1}` minor equals `-2`,
so `basisChangeMatrix R a e` is not totally nonnegative. -/
theorem basisChangeMatrix_badExample :
    let a : Fin 4 → R := ![11, 8, 3, 1]; let e : Fin 4 → R := ![10, 9, 2, 1]
    basisChangeMatrix R a e = Matrix.of
      ![![1, 0, 0, 0, 0],
        ![1, 1, 0, 0, 0],
        ![2, 0, 1, 0, 0],
        ![18, 2, 1, 1, 0],
        ![180, 32, 4, 1, 1]] ∧
      (∀ m k : Fin 5, 0 ≤ basisChangeMatrix R a e m k) ∧
      ((basisChangeMatrix R a e).submatrix ![1, 2] ![0, 1]).det = -2 ∧
      ¬ (basisChangeMatrix R a e).IsTotallyNonneg := by
  intro a e
  have hbad := nonneg_entries_and_not_isTotallyNonneg_badExample (R := R)
  refine ⟨?_, hbad.1, hbad.2.1, hbad.2.2⟩
  have h10 : basisChangeMatrix R a e 1 0 = 1 := by
    rw [show (1 : Fin 5) = ⟨0 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [basisChangeMatrix_zero_zero, a, e]
  have h20 : basisChangeMatrix R a e 2 0 = 2 := by
    rw [show (2 : Fin 5) = ⟨1 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [show (⟨1, by decide⟩ : Fin 5) = 1 from rfl, h10, a, e]
  have h30 : basisChangeMatrix R a e 3 0 = 18 := by
    rw [show (3 : Fin 5) = ⟨2 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [show (⟨2, by decide⟩ : Fin 5) = 2 from rfl, h20, a, e]
  have h40 : basisChangeMatrix R a e 4 0 = 180 := by
    rw [show (4 : Fin 5) = ⟨3 + 1, by decide⟩ from rfl,
      basisChangeMatrix_mk_succ_zero a e (by decide)]
    norm_num [show (⟨3, by decide⟩ : Fin 5) = 3 from rfl, h30, a, e]
  have h21 : basisChangeMatrix R a e 2 1 = 0 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 1) (k := 0) (by decide) (by decide)
    norm_num [show (⟨1, by decide⟩ : Fin 5) = 1 from rfl,
      show (⟨1 + 1, by decide⟩ : Fin 5) = 2 from rfl, h10, basisChangeMatrix_diag, a, e] at this
    exact this
  have h31 : basisChangeMatrix R a e 3 1 = 2 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 2) (k := 0) (by decide) (by decide)
    norm_num [show (⟨2, by decide⟩ : Fin 5) = 2 from rfl,
      show (⟨1, by decide⟩ : Fin 5) = 1 from rfl,
      show (⟨2 + 1, by decide⟩ : Fin 5) = 3 from rfl, h20, h21, a, e] at this
    exact this
  have h41 : basisChangeMatrix R a e 4 1 = 32 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 3) (k := 0) (by decide) (by decide)
    norm_num [show (⟨3, by decide⟩ : Fin 5) = 3 from rfl,
      show (⟨1, by decide⟩ : Fin 5) = 1 from rfl,
      show (⟨3 + 1, by decide⟩ : Fin 5) = 4 from rfl, h30, h31, a, e] at this
    exact this
  have h32 : basisChangeMatrix R a e 3 2 = 1 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 2) (k := 1) (by decide) (by decide)
    norm_num [show (⟨2, by decide⟩ : Fin 5) = 2 from rfl,
      show (⟨1, by decide⟩ : Fin 5) = 1 from rfl,
      show (⟨2 + 1, by decide⟩ : Fin 5) = 3 from rfl, h21, basisChangeMatrix_diag, a, e] at this
    exact this
  have h42 : basisChangeMatrix R a e 4 2 = 4 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 3) (k := 1) (by decide) (by decide)
    norm_num [show (⟨3, by decide⟩ : Fin 5) = 3 from rfl,
      show (⟨1, by decide⟩ : Fin 5) = 1 from rfl,
      show (⟨2, by decide⟩ : Fin 5) = 2 from rfl,
      show (⟨3 + 1, by decide⟩ : Fin 5) = 4 from rfl, h31, h32, a, e] at this
    exact this
  have h43 : basisChangeMatrix R a e 4 3 = 1 := by
    have := basisChangeMatrix_mk_succ_succ a e (m := 3) (k := 2) (by decide) (by decide)
    norm_num [show (⟨3, by decide⟩ : Fin 5) = 3 from rfl,
      show (⟨2, by decide⟩ : Fin 5) = 2 from rfl,
      show (⟨3 + 1, by decide⟩ : Fin 5) = 4 from rfl, h32, basisChangeMatrix_diag, a, e] at this
    exact this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisChangeMatrix_diag, basisChangeMatrix_eq_zero_of_lt,
      h10, h20, h30, h40, h21, h31, h41, h32, h42, h43]

/-- Joint intended-domain non-vacuity witness for `pivotAlgReport`: over any strict
ordered commutative ring `R`, the algorithm produces both a genuine pivoted `.tnn` witness
(`n = 6`, `a = ![3, 8, 7, 5, 2, 7]`, `e = ![2, 1, 3, 7, 3, 4]`) and a genuine `.notTnn`
negative-minor witness (`n = 4`, `a = ![11, 8, 3, 1]`, `e = ![10, 9, 2, 1]`) obeying the
$O(n^3)$ and $O(n^2)$ operation bounds. -/
theorem pivotAlgorithm_joint_nonvacuity :
    let aPos : Fin 6 → R := ![3, 8, 7, 5, 2, 7]; let ePos : Fin 6 → R := ![2, 1, 3, 7, 3, 4]
    let aNeg : Fin 4 → R := ![11, 8, 3, 1]; let eNeg : Fin 4 → R := ![10, 9, 2, 1]
    (basisChangeMatrix R aPos ePos).IsTotallyNonneg ∧
      pivotAlgOps aPos ePos ≤ 6 ^ 3 + 2 * 6 ^ 2 ∧
      ¬ (basisChangeMatrix R aNeg eNeg).IsTotallyNonneg ∧
      negWitnessOps (origArray aNeg eNeg) 1 1 ≤ (4 + 1) ^ 2 :=
  ⟨pivotAlgReport_goodExample.2.2.2, (pivotAlgOps_le _ _).1,
    negWitness_badExample.2.2.2.2.2.2.2.2, negWitnessOps_le _ 1 1⟩

end ExamplesAndSharpness

section RealJointNonVacuity

/-- Joint intended-domain non-vacuity witness on `ℝ` simultaneously exercising `thm_mainGZ_real`,
`thm_mainGP`, `resGrowthNetwork`, and `claim_alg_works` on non-monotone (`aGood`/`eGood`,
`aBad`/`eBad`) and monotone (`aMono`/`eMonoPos`, `aMono`/`eMonoNeg`) real sequences. -/
theorem mainTheorem_joint_nonvacuity :
    let aGood : Fin 6 → ℝ := ![3, 8, 7, 5, 2, 7]
    let eGood : Fin 6 → ℝ := ![2, 1, 3, 7, 3, 4]
    let aBad : Fin 4 → ℝ := ![11, 8, 3, 1]
    let eBad : Fin 4 → ℝ := ![10, 9, 2, 1]
    let aMono : Fin 4 → ℝ := ![1, 3, 3, 6]
    let eMonoPos : Fin 4 → ℝ := ![0, 1, 2, 3]
    let eMonoNeg : Fin 4 → ℝ := ![0, 1, 3, 4]
    (IsRestrictedGrowth aGood eGood ∧
      (basisChangeMatrix ℝ aGood eGood).IsTotallyNonneg ∧
      gridPathMatrix (resGrowthNetwork aGood eGood) = basisChangeMatrix ℝ aGood eGood ∧
      resGrowthNetworkOps aGood eGood ≤ 2 * 6 * (6 + 1)) ∧
    (¬ IsRestrictedGrowth aBad eBad ∧
      ¬ (basisChangeMatrix ℝ aBad eBad).IsTotallyNonneg ∧
      (∀ m k : Fin 5, 0 ≤ basisChangeMatrix ℝ aBad eBad m k) ∧
      ∃ k₀ m₀ : Fin 4, IsNegPivotWitnessAt (resGrowthNetwork aBad eBad) m₀ k₀ ∧
        ((basisChangeMatrix ℝ aBad eBad).submatrix
          (negWitnessRows (resGrowthNetwork aBad eBad) m₀ k₀)
          (negWitnessCols (resGrowthNetwork aBad eBad) m₀ k₀)).det < 0) ∧
    (Monotone aMono ∧ IsWeaklyRestrictedGrowth aMono eMonoPos ∧
      (basisChangeMatrix ℝ aMono eMonoPos).IsTotallyNonneg ∧
      ¬ IsWeaklyRestrictedGrowth aMono eMonoNeg ∧
      (∃ m k : Fin 5, basisChangeMatrix ℝ aMono eMonoNeg m k < 0) ∧
      ¬ (basisChangeMatrix ℝ aMono eMonoNeg).IsTotallyNonneg) ∧
    pivotAlgOps aGood eGood ≤ 6 ^ 3 + 2 * 6 ^ 2 := by
  intro aGood eGood aBad eBad aMono eMonoPos eMonoNeg
  have hgood_rg : IsRestrictedGrowth aGood eGood := isRestrictedGrowth_goodExample
  have hgood_net := resGrowthNetwork_eq_of_isRestrictedGrowth hgood_rg
  have hbad_rg : ¬ IsRestrictedGrowth aBad eBad := not_isRestrictedGrowth_badExample
  obtain ⟨k₀, m₀, _, _, _, _, hWB, _, _, _, _, _, _, hdet_lt, hnot_tnn⟩ :=
    resGrowthNetwork_witness_of_not_isRestrictedGrowth hbad_rg
  obtain ⟨haMono, _, hwPos, _, hnwNeg, _, _⟩ := restrictedGrowth_joint_nonvacuity (R := ℝ)
  have hGP_pos := thm_mainGP haMono eMonoPos
  have hGP_neg := thm_mainGP haMono eMonoNeg
  exact ⟨⟨hgood_rg, (thm_mainGZ_real aGood eGood).mpr hgood_rg, hgood_net.2.2.1,
      (resGrowthNetworkOps_le aGood eGood).1⟩,
    ⟨hbad_rg, hnot_tnn, basisChangeMatrix_badExample.2.1, k₀, m₀, hWB, hdet_lt⟩,
    ⟨haMono, hwPos, hGP_pos.1.mpr hwPos, hnwNeg, hGP_neg.2 hnwNeg,
      hGP_neg.1.not.mpr hnwNeg⟩,
    (claim_alg_works aGood eGood).1.1⟩

end RealJointNonVacuity

end Papers.arxiv_2208_12375
