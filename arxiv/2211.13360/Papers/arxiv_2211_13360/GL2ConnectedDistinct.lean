module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Lopes, Manpreet Singh, "Constructing
   an infinite family of quandles from a quandle", arXiv:2211.13360,
   https://arxiv.org/abs/2211.13360. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13360.GL2Classes

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nontriviality, Infiniteness, and 2-Connectedness of Distinct-Eigenvalue Classes

Formalization of the opening of Section 4 and Subsection 4.1 of Pedro Lopes and Manpreet Singh,
*Constructing an infinite family of quandles from a quandle* (`arXiv:2211.13360`,
`document.tex`, lines 397–669), under standard Lean axioms.

## Main declarations

- `not_isTrivial_diagClass`, `infinite_diagClass`, `not_isTrivial_jordanClass`,
  `infinite_jordanClass`, `not_isTrivial_and_infinite_conjClass_of_nontrivial`,
  `not_isTrivial_and_infinite_of_nontrivial_orbit_gl2`: every nontrivial connected component of
  `ConjN (-1) (GL (Fin 2) ℂ)` is a non-trivial infinite subquandle.
- `exists_act_diagGL_swap_iff`: `D(μ₂, μ₁)` can be conjugated to `D(μ₁, μ₂)` in one step inside
  `diagClass μ₁ μ₂` if and only if `μ₁ = -μ₂`.
- `exists_conj_diagGL_of_entry10_ne_zero`: shared eigenvector-diagonalization solver for diagonal
  classes, also reused for opposite-eigenvalue classes.
- `exists_act_to_diagGL_of_offDiag_ne_zero`, `exists_inv_act_from_diagGL_of_offDiag_ne_zero`:
  one-step actions between non-diagonal matrices in `diagClass μ₁ μ₂` and `D(μ₁, μ₂)` / `D(μ₂, μ₁)`
  when `μ₁ ≠ ±μ₂`.
- `isNConnected_two_diagClass_of_ne_pm`, `isConnected_diagClass_of_ne_neg`: `2`-connectedness of
  `diagClass μ₁ μ₂` for `μ₁ ≠ ±μ₂`, and connectedness whenever `μ₁ ≠ -μ₂`.

## Source correspondence

`document.tex` (,
lines 397–669):
- : `not_isTrivial_diagClass`, `infinite_diagClass`,
  `not_isTrivial_jordanClass`, `infinite_jordanClass`,
  `not_isTrivial_and_infinite_conjClass_of_nontrivial`,
  `not_isTrivial_and_infinite_of_nontrivial_orbit_gl2`.
- : `exists_act_diagGL_swap_iff`.
- : `exists_act_to_diagGL_of_offDiag_ne_zero`,
  `exists_inv_act_from_diagGL_of_offDiag_ne_zero`.
- : `isNConnected_two_diagClass_of_ne_pm`,
  `isConnected_diagClass_of_ne_neg`.

## Formalization notes

All compiled theorem and lemma statements in Subsection 4.1 hold as stated. Minor proof-level slips
handled cleanly in formalization:
- In the proof of , the displayed inequality writes `1` in place of
  `α` in the upper-right entry of the compared matrix (harmless, as the diagonal entries already
  differ and `α = 1` witnesses non-triviality).
- In the proof of , the equation for `u` is treated as quadratic with division by
  `μ₁ - d`; when `d = μ₁`, the `u²` term vanishes and the equation reduces to a linear equation
  whose linear coefficient is nonzero because `μ₁ ≠ ±μ₂`, still yielding a valid solution.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2211_13360

/-! ### Private `2 × 2` Complex Matrix and Weyl Helpers -/

private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private lemma trace_mat2 (a b c d : ℂ) : (mat2 a b c d).trace = a + d := by
  simp [Matrix.trace, Fin.sum_univ_two, mat2]

private lemma det_mat2 (a b c d : ℂ) : (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two, mat2]

private noncomputable def gl2OfMat (a b c d : ℂ) (h : a * d - b * c ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (mat2 a b c d) (by rwa [det_mat2])

private lemma coe_gl2OfMat (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    (gl2OfMat a b c d h : Matrix (Fin 2) (Fin 2) ℂ) = mat2 a b c d := rfl

private lemma exists_sq_eq (z : ℂ) : ∃ r : ℂ, r ^ 2 = z :=
  IsAlgClosed.exists_pow_nat_eq z zero_lt_two

private lemma gl2_entry_eq {A B : GL (Fin 2) ℂ} (h : A = B) (i j : Fin 2) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) i j = (B : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [h]

private lemma weyl_conj_entries (A : GL (Fin 2) ℂ) :
    let w := TauCeti.GL2WeylElement ℂ
    ((w * A * w : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ∧
      ((w * A * w : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ∧
      ((w * A * w : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ∧
      ((w * A * w : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma weyl_conj_diagGL (μ₁ μ₂ : ℂˣ) :
    TauCeti.GL2WeylElement ℂ * TauCeti.diagGL ![μ₁, μ₂] * TauCeti.GL2WeylElement ℂ =
      TauCeti.diagGL ![μ₂, μ₁] := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma isConj_weyl_conj (A : GL (Fin 2) ℂ) :
    IsConj (TauCeti.GL2WeylElement ℂ * A * TauCeti.GL2WeylElement ℂ) A := by
  rw [isConj_iff]
  refine ⟨TauCeti.GL2WeylElement ℂ, ?_⟩
  rw [TauCeti.gl2WeylElement_inv]
  simp only [mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]
  rw [← mul_assoc, TauCeti.gl2WeylElement_mul_self, one_mul]

private lemma conjClass_diagGL_eq (μ₁ μ₂ : ℂˣ) :
    conjClass (TauCeti.diagGL ![μ₁, μ₂]) = diagClass μ₁ μ₂ := by
  rw [conjClass_def, ← glDiagSubquandle_def, ← diagClass_def]

private lemma conjClass_jordanGL_eq (μ : ℂˣ) :
    conjClass (TauCeti.jordanGL μ 1) = jordanClass μ := by
  rw [conjClass_def, ← glJordanSubquandle_def, ← jordanClass_def]

/-! ### Non-Triviality and Infiniteness of Nontrivial Connected Components -/

/-- For distinct eigenvalues `μ₁ ≠ μ₂`, `diagClass μ₁ μ₂` is a non-trivial quandle. -/
theorem not_isTrivial_diagClass {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂) :
    ¬ Shelf.IsTrivial (diagClass μ₁ μ₂) := by
  intro htriv
  let P : diagClass μ₁ μ₂ := ⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]),
    mem_diagClass_self μ₁ μ₂⟩
  let A : diagClass μ₁ μ₂ := ⟨Quandle.ConjN.ofVal (TauCeti.GL2Borel.mk μ₁ μ₂ 1),
    borel_mem_diagClass hne 1⟩
  have hact : P.1 ◃ A.1 = A.1 := congrArg Subtype.val (htriv P A)
  have hcomm : A.1.val * P.1.val = P.1.val * A.1.val := conjNNegOne_act_eq_iff.mp hact
  have h01 := gl2_entry_eq hcomm 0 1
  simp only [A, P, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    TauCeti.GL2Borel.coe_mk, TauCeti.diagGL_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  norm_num at h01
  exact hne (Units.ext h01.symm)

/-- For distinct eigenvalues `μ₁ ≠ μ₂`, `diagClass μ₁ μ₂` is infinite. -/
theorem infinite_diagClass {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂) : Infinite (diagClass μ₁ μ₂) := by
  refine Infinite.of_injective
    (fun α : ℂ ↦ (⟨Quandle.ConjN.ofVal (TauCeti.GL2Borel.mk μ₁ μ₂ α),
      borel_mem_diagClass hne α⟩ : diagClass μ₁ μ₂)) ?_
  intro α β h
  have h01 := congrFun₂
    (congrArg (fun x : diagClass μ₁ μ₂ ↦ (x.1.val : Matrix (Fin 2) (Fin 2) ℂ)) h) 0 1
  simpa using h01

/-- For every `μ : ℂˣ`, `jordanClass μ` is a non-trivial quandle. -/
theorem not_isTrivial_jordanClass (μ : ℂˣ) : ¬ Shelf.IsTrivial (jordanClass μ) := by
  intro htriv
  let A : jordanClass μ := ⟨Quandle.ConjN.ofVal (TauCeti.jordanGL μ 1), mem_jordanClass_self μ⟩
  let B : jordanClass μ := ⟨Quandle.ConjN.ofVal (lowerTriGL μ μ 1), lowerJordan_mem_jordanClass μ⟩
  have hact : B.1 ◃ A.1 = A.1 := congrArg Subtype.val (htriv B A)
  have hcomm : A.1.val * B.1.val = B.1.val * A.1.val := conjNNegOne_act_eq_iff.mp hact
  have h00 := gl2_entry_eq hcomm 0 0
  simp only [A, B, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.coe_jordanGL,
    lowerTriGL_apply_zero_zero, lowerTriGL_apply_zero_one, lowerTriGL_apply_one_zero,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h00
  have h10 : (1 : ℂ) = 0 := by linear_combination h00
  exact one_ne_zero h10

/-- For every `μ : ℂˣ`, `jordanClass μ` is infinite. -/
theorem infinite_jordanClass (μ : ℂˣ) : Infinite (jordanClass μ) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨Quandle.ConjN.ofVal (TauCeti.jordanGL μ ((n + 1 : ℕ) : ℂ)), by
      rw [mem_jordanClass_iff, Quandle.ConjN.val_ofVal]
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa [Units.val_mk0] using TauCeti.isConj_jordanGL μ (Units.mk0 _ hne)⟩ :
      jordanClass μ)) ?_
  intro m n h
  have h01 := congrFun₂
    (congrArg (fun x : jordanClass μ ↦ (x.1.val : Matrix (Fin 2) (Fin 2) ℂ)) h) 0 1
  simp only [TauCeti.coe_jordanGL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  exact Nat.succ.inj (Nat.cast_injective h01)

/-- Every connected component (conjugacy class) of `Quandle.ConjN (-1) (GL (Fin 2) ℂ)` having more
than one element is a non-trivial infinite subquandle. -/
theorem not_isTrivial_and_infinite_conjClass_of_nontrivial {A : GL (Fin 2) ℂ}
    (hA : Nontrivial (conjClass A)) :
    ¬ Shelf.IsTrivial (conjClass A) ∧ Infinite (conjClass A) := by
  rcases gl2_complex_conjugacy_classification A with
    ⟨μ₁, μ₂, hne, hconj⟩ | ⟨μ, hconj⟩ | ⟨μ, rfl⟩
  · have heq : conjClass A = diagClass μ₁ μ₂ :=
      (conjClass_eq_of_isConj hconj).trans (conjClass_diagGL_eq μ₁ μ₂)
    rw [heq]
    exact ⟨not_isTrivial_diagClass hne, infinite_diagClass hne⟩
  · have heq : conjClass A = jordanClass μ :=
      (conjClass_eq_of_isConj hconj).trans (conjClass_jordanGL_eq μ)
    rw [heq]
    exact ⟨not_isTrivial_jordanClass μ, infinite_jordanClass μ⟩
  · exfalso
    have hdiag : TauCeti.diagGL ![μ, μ] = Matrix.GeneralLinearGroup.scalar (Fin 2) μ := by
      have hconst : ![μ, μ] = fun _ : Fin 2 ↦ μ := by
        funext i
        fin_cases i <;> rfl
      rw [hconst, TauCeti.diagGL_const]
    have hsub : Subsingleton (conjClass (Matrix.GeneralLinearGroup.scalar (Fin 2) μ)) := by
      rw [← hdiag, conjClass_diagGL_eq]
      exact subsingleton_diagClass_self μ
    exact not_subsingleton_iff_nontrivial.mpr hA hsub

/-- Every connected component (`Inn`-orbit) of `Quandle.ConjN (-1) (GL (Fin 2) ℂ)` having more
than one element is a non-trivial infinite subquandle. -/
theorem not_isTrivial_and_infinite_of_nontrivial_orbit_gl2
    {C : Subquandle (Quandle.ConjN (-1) (GL (Fin 2) ℂ))}
    (hC : C ∈ Set.range orbitSubquandle) [Nontrivial C] :
    ¬ Shelf.IsTrivial C ∧ Infinite C := by
  obtain ⟨x, rfl⟩ := hC
  have horb : orbitSubquandle x = conjClass x.val := SetLike.ext' <| by
    rw [orbitSubquandle_def, ← coe_conjClass_eq_orbit]
  have hnt : Nontrivial (conjClass x.val) := horb ▸ ‹_›
  exact horb.symm ▸ not_isTrivial_and_infinite_conjClass_of_nontrivial hnt

/-! ### Diagonal Conjugacy Classes `M_{μ₁, μ₂}` with `μ₁ ≠ ±μ₂` -/

/-- For `μ₁ ≠ μ₂ : ℂˣ`, `D(μ₂, μ₁)` can be mapped to `D(μ₁, μ₂)` by a single action in
`diagClass μ₁ μ₂` if and only if `μ₁ = -μ₂`. -/
theorem exists_act_diagGL_swap_iff {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂) :
    (∃ X ∈ diagClass μ₁ μ₂,
      X ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₂, μ₁]) =
        Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂])) ↔ μ₁ = -μ₂ := by
  constructor
  · rintro ⟨X, hX, hact⟩
    have hcomm : TauCeti.diagGL ![μ₂, μ₁] * X.val = X.val * TauCeti.diagGL ![μ₁, μ₂] :=
      conjNNegOne_act_eq_iff.mp hact
    have hdiff : (μ₁ : ℂ) - μ₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (Units.ext h))
    have h00 : (X.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      have e00 := gl2_entry_eq hcomm 0 0
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.diagGL_apply,
        Matrix.cons_val_zero, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul,
        mul_zero, add_zero] at e00
      have hmul : ((μ₁ : ℂ) - μ₂) * (X.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
        linear_combination -e00
      exact (mul_eq_zero.mp hmul).resolve_left hdiff
    have h11 : (X.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      have e11 := gl2_entry_eq hcomm 1 1
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.diagGL_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte, zero_ne_one,
        one_ne_zero, zero_mul, mul_zero, zero_add] at e11
      have hmul : ((μ₁ : ℂ) - μ₂) * (X.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
        linear_combination e11
      exact (mul_eq_zero.mp hmul).resolve_left hdiff
    have htr := ((mem_diagClass_iff_trace_det hne).mp hX).1
    rw [Matrix.trace_fin_two, h00, h11, add_zero] at htr
    apply Units.ext
    rw [Units.val_neg]
    linear_combination -htr
  · intro hneg
    have hdet : (0 : ℂ) * 0 - 1 * ((μ₁ : ℂ) ^ 2) ≠ 0 := by
      simp [pow_ne_zero 2 μ₁.ne_zero]
    let X : GL (Fin 2) ℂ := gl2OfMat 0 1 ((μ₁ : ℂ) ^ 2) 0 hdet
    refine ⟨Quandle.ConjN.ofVal X, ?_, ?_⟩
    · rw [mem_diagClass_iff_trace_det hne]
      refine ⟨?_, ?_⟩
      · simp [X, coe_gl2OfMat, trace_mat2, hneg]
      · simp only [X, coe_gl2OfMat, det_mat2, hneg, Units.val_neg]
        ring
    · rw [conjNNegOne_act_eq_iff]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, coe_gl2OfMat, mat2, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hneg]
      ring

/-- Shared eigenvector-diagonalization solver for `diagClass μ₁ μ₂` and `diagClass 1 (-1)`: given
`A ∈ diagClass μ₁ μ₂` with `A 1 0 ≠ 0`, produces `X ∈ diagClass ν₁ ν₂` with `X ◃ A = D(μ₁, μ₂)`
whenever either `ν₁ + ν₂ ≠ 0` or `μ₁ ≠ A 1 1`. -/
theorem exists_conj_diagGL_of_entry10_ne_zero {μ₁ μ₂ ν₁ ν₂ : ℂˣ}
    (hμ : μ₁ ≠ μ₂) (hν : ν₁ ≠ ν₂) {A : Quandle.ConjN (-1) (GL (Fin 2) ℂ)}
    (hA : A ∈ diagClass μ₁ μ₂) (hc : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0)
    (hdeg : (ν₁ : ℂ) + ν₂ ≠ 0 ∨ (μ₁ : ℂ) ≠ (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1) :
    ∃ X ∈ diagClass ν₁ ν₂, X ◃ A = Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) := by
  set a : ℂ := (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b : ℂ := (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c : ℂ := (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d : ℂ := (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  obtain ⟨htrA, hdetA⟩ := (mem_diagClass_iff_trace_det hμ).mp hA
  rw [Matrix.trace_fin_two] at htrA
  rw [Matrix.det_fin_two] at hdetA
  have hμdiff : (μ₁ : ℂ) - μ₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hμ (Units.ext h))
  let α : ℂ := ((μ₁ : ℂ) - d) * ((μ₁ : ℂ) - μ₂) / c ^ 2
  let β : ℂ := -(((ν₁ : ℂ) + ν₂) * ((μ₁ : ℂ) - μ₂) / c)
  let γ : ℂ := (ν₁ : ℂ) * ν₂
  have hroot : ∃ u : ℂ, α * u ^ 2 + β * u + γ = 0 := by
    by_cases hα : α = 0
    · have hd_eq : (μ₁ : ℂ) = d := by
        have hnum : ((μ₁ : ℂ) - d) * ((μ₁ : ℂ) - μ₂) = 0 := by
          have h := hα
          dsimp [α] at h
          exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hc)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_right hμdiff)
      have hνsum : (ν₁ : ℂ) + ν₂ ≠ 0 := hdeg.resolve_right (not_not.mpr hd_eq)
      have hβ : β ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hνsum hμdiff) hc)
      refine ⟨-γ / β, ?_⟩
      rw [hα, zero_mul, zero_add]
      field_simp [hβ]
      ring
    · obtain ⟨r, hr⟩ := exists_sq_eq (β ^ 2 - 4 * α * γ)
      refine ⟨(-β + r) / (2 * α), ?_⟩
      calc α * ((-β + r) / (2 * α)) ^ 2 + β * ((-β + r) / (2 * α)) + γ
          = (r ^ 2 - (β ^ 2 - 4 * α * γ)) / (4 * α) := by field_simp [hα]; ring
        _ = 0 := by rw [hr]; simp
  obtain ⟨u, hu⟩ := hroot
  let v : ℂ := (ν₁ : ℂ) + ν₂ - u * ((μ₁ : ℂ) - d) / c
  have hdetX : (u * ((μ₁ : ℂ) - d) / c) * v - (v * ((μ₂ : ℂ) - d) / c) * u = (ν₁ : ℂ) * ν₂ := by
    have hquad : α * u ^ 2 + β * u + γ = 0 := hu
    dsimp [α, β, γ, v] at hquad ⊢
    field_simp [hc] at hquad ⊢
    linear_combination -hquad
  have hdetX_ne : (u * ((μ₁ : ℂ) - d) / c) * v - (v * ((μ₂ : ℂ) - d) / c) * u ≠ 0 := by
    rw [hdetX]
    exact mul_ne_zero ν₁.ne_zero ν₂.ne_zero
  let X : GL (Fin 2) ℂ :=
    gl2OfMat (u * ((μ₁ : ℂ) - d) / c) (v * ((μ₂ : ℂ) - d) / c) u v hdetX_ne
  refine ⟨Quandle.ConjN.ofVal X, ?_, ?_⟩
  · rw [mem_diagClass_iff_trace_det hν]
    refine ⟨?_, ?_⟩
    · simp only [X, coe_gl2OfMat, trace_mat2, v]
      ring
    · simp only [X, coe_gl2OfMat, det_mat2]
      exact hdetX
  · rw [conjNNegOne_act_eq_iff]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [X, coe_gl2OfMat, mat2, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        TauCeti.diagGL_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · suffices h : a * (u * ((μ₁ : ℂ) - d) / c) + b * u = u * ((μ₁ : ℂ) - d) / c * (μ₁ : ℂ) by
        simpa using h
      field_simp [hc]
      linear_combination u * (μ₁ : ℂ) * htrA - u * hdetA
    · suffices h : a * (v * ((μ₂ : ℂ) - d) / c) + b * v = v * ((μ₂ : ℂ) - d) / c * (μ₂ : ℂ) by
        simpa using h
      field_simp [hc]
      linear_combination v * (μ₂ : ℂ) * htrA - v * hdetA
    · suffices h : c * (u * ((μ₁ : ℂ) - d) / c) + d * u = u * (μ₁ : ℂ) by simpa using h
      field_simp [hc]
      ring
    · suffices h : c * (v * ((μ₂ : ℂ) - d) / c) + d * v = v * (μ₂ : ℂ) by simpa using h
      field_simp [hc]
      ring

/-- Extension of `exists_conj_diagGL_of_entry10_ne_zero` to any off-diagonal nonzero entry when
`ν₁ + ν₂ ≠ 0`, via Weyl conjugation. -/
private lemma exists_conj_diagGL_of_offDiag_ne_zero {μ₁ μ₂ ν₁ ν₂ : ℂˣ}
    (hμ : μ₁ ≠ μ₂) (hν : ν₁ ≠ ν₂) (hνneg : ν₁ ≠ -ν₂) {A : Quandle.ConjN (-1) (GL (Fin 2) ℂ)}
    (hA : A ∈ diagClass μ₁ μ₂)
    (hoff : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 ∨
      (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) :
    ∃ X ∈ diagClass ν₁ ν₂, X ◃ A = Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) := by
  have hνsum : (ν₁ : ℂ) + ν₂ ≠ 0 := by
    intro h
    apply hνneg
    apply Units.ext
    rw [Units.val_neg]
    linear_combination h
  rcases hoff with hb | hc
  · let w := TauCeti.GL2WeylElement ℂ
    let A' : Quandle.ConjN (-1) (GL (Fin 2) ℂ) := Quandle.ConjN.ofVal (w * A.val * w)
    have hA' : A' ∈ diagClass μ₂ μ₁ := by
      rw [← diagClass_comm, mem_diagClass_iff]
      exact (isConj_weyl_conj A.val).trans (mem_diagClass_iff.mp hA)
    have hA'10 : (A'.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
      simpa [A', w, (weyl_conj_entries A.val).2.2.1] using hb
    obtain ⟨X', hX', hact'⟩ :=
      exists_conj_diagGL_of_entry10_ne_zero hμ.symm hν hA' hA'10 (Or.inl hνsum)
    refine ⟨Quandle.ConjN.ofVal (w * X'.val * w),
      mem_diagClass_iff.mpr ((isConj_weyl_conj X'.val).trans (mem_diagClass_iff.mp hX')), ?_⟩
    have hcomm' := conjNNegOne_act_eq_iff.mp hact'
    rw [conjNNegOne_act_eq_iff]
    change A.val * (w * X'.val * w) = w * X'.val * w * TauCeti.diagGL ![μ₁, μ₂]
    have hw2 : w * w = 1 := TauCeti.gl2WeylElement_mul_self ℂ
    have hstep : w * (A.val * (w * X'.val * w)) * w =
        w * (w * X'.val * w * TauCeti.diagGL ![μ₁, μ₂]) * w := by
      calc w * (A.val * (w * X'.val * w)) * w
          = (w * A.val * w) * X'.val * (w * w) := by group
        _ = (w * A.val * w) * X'.val := by rw [hw2, mul_one]
        _ = X'.val * TauCeti.diagGL ![μ₂, μ₁] := hcomm'
        _ = (w * w) * X'.val * (w * TauCeti.diagGL ![μ₁, μ₂] * w) := by
          rw [hw2, one_mul, weyl_conj_diagGL]
        _ = w * (w * X'.val * w * TauCeti.diagGL ![μ₁, μ₂]) * w := by group
    calc A.val * (w * X'.val * w)
        = w * (w * (A.val * (w * X'.val * w)) * w) * w := by
          simp only [← mul_assoc, hw2, one_mul]
          simp only [mul_assoc, hw2, mul_one]
      _ = w * (w * (w * X'.val * w * TauCeti.diagGL ![μ₁, μ₂]) * w) * w := by rw [hstep]
      _ = w * X'.val * w * TauCeti.diagGL ![μ₁, μ₂] := by
          simp only [← mul_assoc, hw2, one_mul]
          simp only [mul_assoc, hw2, mul_one]
  · exact exists_conj_diagGL_of_entry10_ne_zero hμ hν hA hc (Or.inl hνsum)

/-- For `μ₁ ≠ ±μ₂` and any non-diagonal `A ∈ diagClass μ₁ μ₂`, there exist `X, Y ∈ diagClass μ₁ μ₂`
sending `A` to `D(μ₁, μ₂)` and `D(μ₂, μ₁)` in one step. -/
theorem exists_act_to_diagGL_of_offDiag_ne_zero {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂) (hneg : μ₁ ≠ -μ₂)
    {A : Quandle.ConjN (-1) (GL (Fin 2) ℂ)} (hA : A ∈ diagClass μ₁ μ₂)
    (hoff : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 ∨
      (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) :
    (∃ X ∈ diagClass μ₁ μ₂, X ◃ A = Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂])) ∧
      (∃ Y ∈ diagClass μ₁ μ₂, Y ◃ A = Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₂, μ₁])) := by
  refine ⟨exists_conj_diagGL_of_offDiag_ne_zero hne hne hneg hA hoff, ?_⟩
  have hA' : A ∈ diagClass μ₂ μ₁ := by rwa [diagClass_comm] at hA
  exact exists_conj_diagGL_of_offDiag_ne_zero hne.symm hne hneg hA' hoff

/-- For `μ₁ ≠ ±μ₂` and any non-diagonal `A ∈ diagClass μ₁ μ₂`, there exist
`X, Y ∈ diagClass μ₁⁻¹ μ₂⁻¹` whose inverses act on `D(μ₁, μ₂)` and `D(μ₂, μ₁)` to produce `A`. -/
theorem exists_inv_act_from_diagGL_of_offDiag_ne_zero {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂)
    (hneg : μ₁ ≠ -μ₂) {A : Quandle.ConjN (-1) (GL (Fin 2) ℂ)} (hA : A ∈ diagClass μ₁ μ₂)
    (hoff : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 ∨
      (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) :
    (∃ X ∈ diagClass μ₁⁻¹ μ₂⁻¹,
      Quandle.ConjN.ofVal X.val⁻¹ ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) = A) ∧
      (∃ Y ∈ diagClass μ₁⁻¹ μ₂⁻¹,
        Quandle.ConjN.ofVal Y.val⁻¹ ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₂, μ₁]) = A) := by
  have hinv_ne : μ₁⁻¹ ≠ μ₂⁻¹ := inv_injective.ne hne
  have hinv_neg : μ₁⁻¹ ≠ -μ₂⁻¹ := by
    intro h
    apply hneg
    have h' := congrArg Inv.inv h
    simpa [inv_neg] using h'
  have h1 := exists_conj_diagGL_of_offDiag_ne_zero hne hinv_ne hinv_neg hA hoff
  have hA' : A ∈ diagClass μ₂ μ₁ := by rwa [diagClass_comm] at hA
  have h2 := exists_conj_diagGL_of_offDiag_ne_zero hne.symm hinv_ne hinv_neg hA' hoff
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX, hact⟩ := h1
    refine ⟨X, hX, ?_⟩
    rw [conjNNegOne_act_eq_iff] at hact ⊢
    calc TauCeti.diagGL ![μ₁, μ₂] * X.val⁻¹
        = X.val⁻¹ * (X.val * TauCeti.diagGL ![μ₁, μ₂]) * X.val⁻¹ := by group
      _ = X.val⁻¹ * (A.val * X.val) * X.val⁻¹ := by rw [← hact]
      _ = X.val⁻¹ * A.val := by group
  · obtain ⟨Y, hY, hact⟩ := h2
    refine ⟨Y, hY, ?_⟩
    rw [conjNNegOne_act_eq_iff] at hact ⊢
    calc TauCeti.diagGL ![μ₂, μ₁] * Y.val⁻¹
        = Y.val⁻¹ * (Y.val * TauCeti.diagGL ![μ₂, μ₁]) * Y.val⁻¹ := by group
      _ = Y.val⁻¹ * (A.val * Y.val) * Y.val⁻¹ := by rw [← hact]
      _ = Y.val⁻¹ * A.val := by group

/-- For `μ₁, μ₂ : ℂˣ` with `μ₁ ≠ μ₂` and `μ₁ ≠ -μ₂`, `diagClass μ₁ μ₂` is `2`-connected. -/
theorem isNConnected_two_diagClass_of_ne_pm {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂) (hneg : μ₁ ≠ -μ₂) :
    Quandle.IsNConnected 2 (diagClass μ₁ μ₂) := by
  let x₀ : diagClass μ₁ μ₂ := ⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]),
    mem_diagClass_self μ₁ μ₂⟩
  refine Quandle.isNConnected_of_point (by norm_num : 1 ≤ 2) x₀ ?_ ?_
  · intro A
    by_cases hoff : (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 ∨
        (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0
    · obtain ⟨⟨X, hX, hact⟩, _⟩ :=
        exists_inv_act_from_diagGL_of_offDiag_ne_zero hne hneg A.2 hoff
      have hXinv : Quandle.ConjN.ofVal X.val⁻¹ ∈ diagClass μ₁ μ₂ := by
        simpa [inv_inv] using (inv_mem_diagClass_iff (μ₁ := μ₁⁻¹) (μ₂ := μ₂⁻¹)
          (X := X.val)).mpr (by simpa using hX)
      refine ⟨[⟨Quandle.ConjN.ofVal X.val⁻¹, hXinv⟩], by simp, by simp, ?_⟩
      exact Subtype.ext hact
    · push Not at hoff
      obtain ⟨h01, h10⟩ := hoff
      obtain ⟨htr, hdet⟩ := (mem_diagClass_iff_trace_det hne).mp A.2
      rw [Matrix.trace_fin_two] at htr
      rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
      set a := (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0
      set d := (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1
      have hfac : (a - (μ₁ : ℂ)) * (a - (μ₂ : ℂ)) = 0 := by
        linear_combination a * htr - hdet
      rcases mul_eq_zero.mp hfac with ha | ha
      · have ha1 : a = (μ₁ : ℂ) := sub_eq_zero.mp ha
        have hd2 : d = (μ₂ : ℂ) := by linear_combination htr - ha1
        have hAeq : A = x₀ := by
          apply Subtype.ext
          apply Quandle.ConjN.ext
          apply Units.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp [x₀, a, d, ha1, hd2, h01, h10]
        refine ⟨[x₀], by simp, by simp, ?_⟩
        rw [Rack.foldAct_singleton, Quandle.fix, hAeq]
      · have ha2 : a = (μ₂ : ℂ) := sub_eq_zero.mp ha
        have hd1 : d = (μ₁ : ℂ) := by linear_combination htr - ha2
        have hAeq : A.1 = Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₂, μ₁]) := by
          apply Quandle.ConjN.ext
          apply Units.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp [a, d, ha2, hd1, h01, h10]
        let B : Quandle.ConjN (-1) (GL (Fin 2) ℂ) :=
          Quandle.ConjN.ofVal (TauCeti.GL2Borel.mk μ₁ μ₂ 1)
        have hB : B ∈ diagClass μ₁ μ₂ := borel_mem_diagClass hne 1
        have hBoff : (B.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 ∨
            (B.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := Or.inl (by simp [B])
        obtain ⟨⟨Y, hY, hYact⟩, _⟩ :=
          exists_inv_act_from_diagGL_of_offDiag_ne_zero hne hneg hB hBoff
        have hYinv : Quandle.ConjN.ofVal Y.val⁻¹ ∈ diagClass μ₁ μ₂ := by
          simpa [inv_inv] using (inv_mem_diagClass_iff (μ₁ := μ₁⁻¹) (μ₂ := μ₂⁻¹)
            (X := Y.val)).mpr (by simpa using hY)
        obtain ⟨_, ⟨Z, hZ, hZact⟩⟩ := exists_act_to_diagGL_of_offDiag_ne_zero hne hneg hB hBoff
        refine ⟨[⟨Quandle.ConjN.ofVal Y.val⁻¹, hYinv⟩, ⟨Z, hZ⟩], by simp, by simp, ?_⟩
        apply Subtype.ext
        change Z ◃ (Quandle.ConjN.ofVal Y.val⁻¹ ◃ x₀.1) = A.1
        rw [hYact, hZact, hAeq]
  · intro k hk1 hk2 hconn
    have hk : k = 1 := by omega
    subst hk
    rw [Quandle.isWithinConnected_one_iff] at hconn
    have hswap : Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₂, μ₁]) ∈ diagClass μ₁ μ₂ :=
      diagGL_swap_mem_diagClass μ₁ μ₂
    obtain ⟨X, hX⟩ := hconn ⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₂, μ₁]), hswap⟩ x₀
    have hact : X.1 ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₂, μ₁]) =
        Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) := congrArg Subtype.val hX
    exact hneg ((exists_act_diagGL_swap_iff hne).mp ⟨X.1, X.2, hact⟩)

/-- For `μ₁, μ₂ : ℂˣ` with `μ₁ ≠ -μ₂`, `diagClass μ₁ μ₂` is a connected quandle. -/
theorem isConnected_diagClass_of_ne_neg {μ₁ μ₂ : ℂˣ} (hneg : μ₁ ≠ -μ₂) :
    Rack.IsConnected (diagClass μ₁ μ₂) := by
  by_cases hne : μ₁ = μ₂
  · subst hne
    have _ : Subsingleton (diagClass μ₁ μ₁) := subsingleton_diagClass_self μ₁
    rw [Rack.isConnected_iff]
    exact ⟨inferInstance, fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  · exact (isNConnected_two_diagClass_of_ne_pm hne hneg).isConnected

end Papers.arxiv_2211_13360
