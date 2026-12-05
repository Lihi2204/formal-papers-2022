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
import Papers.arxiv_2211_13360.GL2ConnectedDistinct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer

/-!
# 2-Connectedness of Opposite-Eigenvalue and Jordan Classes in `GL₂(ℂ)`

Formalization of Subsections 4.2 and 4.3 of Pedro Lopes and Manpreet Singh, *Constructing an
infinite family of quandles from a quandle* (`arXiv:2211.13360`,
`document.tex`, lines 671–1012), under standard Lean axioms.

## Main declarations

- `exists_act_from_diagGL_one_neg_one`, `not_exists_act_diagGL_one_neg_one_lowerTri`,
  `not_isNConnected_one_diagClass_one_neg_one`, `exists_act_diagGL_sign_triangular`,
  `isNConnected_two_diagClass_one_neg_one`: one-step reachability, failure of `1`-connectedness,
  and `2`-connectedness of `diagClass 1 (-1)`.
- `commute_diagClass_iff_mem_range_scalar`, `diagClassSelfEquiv`,
  `isEmpty_diagClassSelf_equiv_diagClass`, `isEmpty_diagClassSelf_equiv_jordanClass`,
  `commute_jordanClass_iff_mem_range_scalar`, `isNConnected_two_diagClass_opposite`:
  centralizer rigidity, singleton class equivalences/non-equivalences, and `2`-connectedness of
  every opposite-eigenvalue class `diagClass μ (-μ)`.
- `not_exists_act_jordanGL_two_to_one`, `not_isNConnected_one_jordanClass_one`,
  `exists_act_lowerJordanOne_of_entry01_ne_zero`, `exists_act_jordanGL_one_of_entry10_ne_zero`,
  `isNConnected_two_jordanClass_one`, `isNConnected_two_jordanClass`: failure of `1`-connectedness
  and `2`-connectedness of every Jordan class `jordanClass μ`.
- `isNConnected_two_conjClass_of_nontrivial`, `isNConnected_two_of_nontrivial_orbit_gl2`,
  `isNConnected_two_conjClassConj_of_nontrivial`: unified `2`-connectedness of every nontrivial
  conjugacy-class / `Inn`-orbit subquandle of `Quandle.ConjN (-1) (GL (Fin 2) ℂ)` and
  `Quandle.Conj (GL (Fin 2) ℂ)`.

## Source correspondence

`document.tex` (Subsections 4.2 and 4.3, lines 671–1012):
- : `exists_act_from_diagGL_one_neg_one`.
- : `not_exists_act_diagGL_one_neg_one_lowerTri`,
  `not_isNConnected_one_diagClass_one_neg_one`.
- : `exists_act_diagGL_sign_triangular`.
- : `isNConnected_two_diagClass_one_neg_one`.
- : `commute_diagClass_iff_mem_range_scalar`, `diagClassSelfEquiv`,
  `isEmpty_diagClassSelf_equiv_diagClass`, `isEmpty_diagClassSelf_equiv_jordanClass`.
- Centralizer remark (lines 884–886): `commute_jordanClass_iff_mem_range_scalar`.
- : `isNConnected_two_diagClass_opposite`.
- : `not_exists_act_jordanGL_two_to_one`,
  `not_isNConnected_one_jordanClass_one`.
- : `exists_act_lowerJordanOne_of_entry01_ne_zero`,
  `exists_act_jordanGL_one_of_entry10_ne_zero`.
- : `isNConnected_two_jordanClass_one`.
- : `isNConnected_two_jordanClass`,
  `isNConnected_two_conjClass_of_nontrivial`, `isNConnected_two_of_nontrivial_orbit_gl2`,
  `isNConnected_two_conjClassConj_of_nontrivial`.

## Formalization notes

All compiled theorem and lemma statements in Subsections 4.2 and 4.3 hold as stated. Minor
cross-reference typos in the source (`Corollary \ref{f}` and `Theorem \ref{2-connectedness-in-M1}`)
do not affect any mathematical statements.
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

private lemma weyl_conj_jordanGL (μ : ℂˣ) (b : ℂ) :
    TauCeti.GL2WeylElement ℂ * TauCeti.jordanGL μ b * TauCeti.GL2WeylElement ℂ =
      lowerTriGL μ μ b := by
  rw [lowerTriGL_def]
  congr 2
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma isConj_weyl_conj (A : GL (Fin 2) ℂ) :
    IsConj (TauCeti.GL2WeylElement ℂ * A * TauCeti.GL2WeylElement ℂ) A := by
  rw [isConj_iff]
  refine ⟨TauCeti.GL2WeylElement ℂ, ?_⟩
  rw [TauCeti.gl2WeylElement_inv]
  simp only [mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]
  rw [← mul_assoc, TauCeti.gl2WeylElement_mul_self, one_mul]

private lemma notMem_range_scalar_of_entry01_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h01 : M 0 1 ≠ 0) : M ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨c, hc⟩
  exact h01 (by simpa [Matrix.scalar_apply] using (congrFun₂ hc 0 1).symm)

private lemma conjClass_diagGL_eq (μ₁ μ₂ : ℂˣ) :
    conjClass (TauCeti.diagGL ![μ₁, μ₂]) = diagClass μ₁ μ₂ := by
  rw [conjClass_def, ← glDiagSubquandle_def, ← diagClass_def]

private lemma conjClass_jordanGL_eq (μ : ℂˣ) :
    conjClass (TauCeti.jordanGL μ 1) = jordanClass μ := by
  rw [conjClass_def, ← glJordanSubquandle_def, ← jordanClass_def]

private lemma one_ne_neg_one_units : (1 : ℂˣ) ≠ -1 := by
  intro h
  have h' : (1 : ℂ) = -1 := congrArg Units.val h
  norm_num at h'

/-! ### Opposite Eigenvalue Classes `M_{μ, -μ}` and Centralizer Rigidity -/

/-- Any `A ∈ diagClass 1 (-1)` whose `(0, 0)` entry is neither `1` nor `-1` is reached in one step
from both `D(1, -1)` and `D(-1, 1)`. -/
theorem exists_act_from_diagGL_one_neg_one {A : Quandle.ConjN (-1) (GL (Fin 2) ℂ)}
    (hA : A ∈ diagClass 1 (-1))
    (h1 : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 1)
    (hm1 : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ -1) :
    (∃ X ∈ diagClass 1 (-1),
      X ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![(1 : ℂˣ), -1]) = A) ∧
      (∃ Y ∈ diagClass 1 (-1),
        Y ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![(-1 : ℂˣ), 1]) = A) := by
  obtain ⟨htr, hdet⟩ := (mem_diagClass_iff_trace_det one_ne_neg_one_units).mp hA
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  simp only [Units.val_one, Units.val_neg, add_neg_cancel, mul_neg, mul_one] at htr hdet
  have hd_eq : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      -(A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by linear_combination htr
  have hc : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero, sub_zero, hd_eq] at hdet
    have hsq : ((A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) *
        ((A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + 1) = 0 := by
      linear_combination -hdet
    rcases mul_eq_zero.mp hsq with h | h
    · exact h1 (sub_eq_zero.mp h)
    · exact hm1 (eq_neg_of_add_eq_zero_left h)
  have hd1 : ((1 : ℂˣ) : ℂ) ≠ (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    rw [hd_eq]; simp only [Units.val_one]
    intro h; exact hm1 (by linear_combination h)
  have hdm1 : ((-1 : ℂˣ) : ℂ) ≠ (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    rw [hd_eq]; simp only [Units.val_neg, Units.val_one]
    intro h; exact h1 (by linear_combination h)
  have inv_step : ∀ {μ₁ μ₂ : ℂˣ} (X' : Quandle.ConjN (-1) (GL (Fin 2) ℂ)),
      X' ∈ diagClass 1 (-1) → X' ◃ A = Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) →
        ∃ X ∈ diagClass 1 (-1), X ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]) = A := by
    intro μ₁ μ₂ X' hX' hact
    have hXinv : Quandle.ConjN.ofVal X'.val⁻¹ ∈ diagClass 1 (-1) := by
      have h := (inv_mem_diagClass_iff (μ₁ := (1 : ℂˣ)) (μ₂ := -1) (X := X'.val)).mpr
        (by simpa using hX')
      simpa [inv_one, inv_neg] using h
    refine ⟨Quandle.ConjN.ofVal X'.val⁻¹, hXinv, ?_⟩
    rw [conjNNegOne_act_eq_iff] at hact ⊢
    calc TauCeti.diagGL ![μ₁, μ₂] * X'.val⁻¹
        = X'.val⁻¹ * (X'.val * TauCeti.diagGL ![μ₁, μ₂]) * X'.val⁻¹ := by group
      _ = X'.val⁻¹ * (A.val * X'.val) * X'.val⁻¹ := by rw [← hact]
      _ = X'.val⁻¹ * A.val := by group
  obtain ⟨X', hX', hXact⟩ := exists_conj_diagGL_of_entry10_ne_zero
    one_ne_neg_one_units one_ne_neg_one_units hA hc (Or.inr hd1)
  have hA' : A ∈ diagClass (-1) 1 := by rwa [diagClass_comm] at hA
  obtain ⟨Y', hY', hYact⟩ := exists_conj_diagGL_of_entry10_ne_zero
    one_ne_neg_one_units.symm one_ne_neg_one_units hA' hc (Or.inr hdm1)
  exact ⟨inv_step X' hX' hXact, inv_step Y' hY' hYact⟩

/-- For any `α ≠ 0`, `D(1, -1)` cannot reach `lowerTriGL (-1) 1 α` in one step in
`diagClass 1 (-1)`. -/
theorem not_exists_act_diagGL_one_neg_one_lowerTri {α : ℂ} (hα : α ≠ 0) :
    ¬ ∃ X ∈ diagClass 1 (-1),
      X ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![(1 : ℂˣ), -1]) =
        Quandle.ConjN.ofVal (lowerTriGL (-1) 1 α) := by
  rintro ⟨X, hX, hact⟩
  have hcomm : TauCeti.diagGL ![(1 : ℂˣ), -1] * X.val = X.val * lowerTriGL (-1) 1 α :=
    conjNNegOne_act_eq_iff.mp hact
  obtain ⟨htr, hdet⟩ := (mem_diagClass_iff_trace_det one_ne_neg_one_units).mp hX
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  simp only [Units.val_one, Units.val_neg, add_neg_cancel, mul_neg, mul_one] at htr hdet
  have e11 := gl2_entry_eq hcomm 1 1
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.diagGL_apply,
    lowerTriGL_apply_zero_one, lowerTriGL_apply_one_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, ↓reduceIte, one_ne_zero,
    Units.val_one, Units.val_neg, zero_mul, mul_zero, zero_add, neg_mul,
    one_mul, mul_one] at e11
  have hd0 : (X.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    have h2 : (2 : ℂ) * (X.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by linear_combination -e11
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have ha0 : (X.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by linear_combination htr - hd0
  have e00 := gl2_entry_eq hcomm 0 0
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.diagGL_apply,
    lowerTriGL_apply_zero_zero, lowerTriGL_apply_one_zero, Matrix.cons_val_zero,
    Fin.isValue, ↓reduceIte, zero_ne_one, Units.val_one, Units.val_neg, zero_mul, mul_zero,
    add_zero, zero_add, mul_neg, mul_one, ha0, neg_zero] at e00
  have hb0 : (X.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
    (mul_eq_zero.mp e00.symm).resolve_right hα
  rw [ha0, hb0, hd0] at hdet
  norm_num at hdet

/-- `diagClass 1 (-1)` is not `1`-connected. -/
theorem not_isNConnected_one_diagClass_one_neg_one :
    ¬ Quandle.IsNConnected 1 (diagClass 1 (-1)) := by
  intro hconn
  rw [Quandle.isNConnected_one_iff] at hconn
  have hB : Quandle.ConjN.ofVal (lowerTriGL (-1) 1 1) ∈ diagClass 1 (-1) := by
    rw [diagClass_comm]
    exact lowerTri_mem_diagClass one_ne_neg_one_units.symm 1
  obtain ⟨X, hX⟩ := hconn ⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![(1 : ℂˣ), -1]),
    mem_diagClass_self 1 (-1)⟩ ⟨Quandle.ConjN.ofVal (lowerTriGL (-1) 1 1), hB⟩
  exact not_exists_act_diagGL_one_neg_one_lowerTri one_ne_zero ⟨X.1, X.2, congrArg Subtype.val hX⟩

/-- For `γ ∈ {1, -1}` and any `α : ℂ`, `D(γ, -γ)` reaches both `GL2Borel.mk γ (-γ) α` and
`lowerTriGL γ (-γ) α` in one step in `diagClass 1 (-1)`. -/
theorem exists_act_diagGL_sign_triangular {γ : ℂˣ} (hγ : γ ∈ ({1, -1} : Set ℂˣ)) (α : ℂ) :
    (∃ X ∈ diagClass 1 (-1),
      X ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![γ, -γ]) =
        Quandle.ConjN.ofVal (TauCeti.GL2Borel.mk γ (-γ) α)) ∧
      (∃ X ∈ diagClass 1 (-1),
        X ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![γ, -γ]) =
          Quandle.ConjN.ofVal (lowerTriGL γ (-γ) α)) := by
  have hγsq : ((γ : ℂ) * (γ : ℂ)) = 1 := by
    rcases hγ with rfl | rfl <;> simp
  have hmem : ∀ (X : GL (Fin 2) ℂ),
      (X : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 →
      (X : Matrix (Fin 2) (Fin 2) ℂ).det = -1 →
      Quandle.ConjN.ofVal X ∈ diagClass 1 (-1) := by
    intro X htr hdet
    rw [mem_diagClass_iff_trace_det one_ne_neg_one_units]
    simp [htr, hdet]
  refine ⟨?_, ?_⟩
  · refine ⟨Quandle.ConjN.ofVal (TauCeti.GL2Borel.mk γ (-γ) (α / 2)), ?_, ?_⟩
    · refine hmem _ ?_ ?_
      · simp [Matrix.trace_fin_two]
      · simp [Matrix.det_fin_two, hγsq]
    · rw [conjNNegOne_act_eq_iff]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · refine ⟨Quandle.ConjN.ofVal (lowerTriGL γ (-γ) (α / 2)), ?_, ?_⟩
    · refine hmem _ ?_ ?_
      · simp
      · simp [hγsq]
    · rw [conjNNegOne_act_eq_iff]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      ring

/-- `diagClass 1 (-1)` is `2`-connected. -/
theorem isNConnected_two_diagClass_one_neg_one :
    Quandle.IsNConnected 2 (diagClass 1 (-1)) := by
  let x₀ : diagClass 1 (-1) := ⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![(1 : ℂˣ), -1]),
    mem_diagClass_self 1 (-1)⟩
  refine Quandle.isNConnected_of_point (by norm_num : 1 ≤ 2) x₀ ?_ ?_
  · intro A
    set a := (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    set b := (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    set c := (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    set d := (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    obtain ⟨htr, hdet⟩ := (mem_diagClass_iff_trace_det one_ne_neg_one_units).mp A.2
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two] at hdet
    simp only [Units.val_one, Units.val_neg, add_neg_cancel, mul_neg, mul_one] at htr hdet
    by_cases ha1 : a = 1
    · have hd1 : d = -1 := by linear_combination htr - ha1
      have hbc : b * c = 0 := by
        have hdet' : a * d - b * c = -1 := hdet
        rw [ha1, hd1] at hdet'
        linear_combination -hdet'
      rcases mul_eq_zero.mp hbc with hb0 | hc0
      · obtain ⟨_, ⟨X, hX, hact⟩⟩ := exists_act_diagGL_sign_triangular (γ := 1) (Or.inl rfl) c
        refine ⟨[⟨X, hX⟩], by simp, by simp, Subtype.ext ?_⟩
        change X ◃ x₀.1 = A.1
        rw [hact]
        apply Quandle.ConjN.ext; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hd1, hb0]
      · obtain ⟨⟨X, hX, hact⟩, _⟩ := exists_act_diagGL_sign_triangular (γ := 1) (Or.inl rfl) b
        refine ⟨[⟨X, hX⟩], by simp, by simp, Subtype.ext ?_⟩
        change X ◃ x₀.1 = A.1
        rw [hact]
        apply Quandle.ConjN.ext; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hd1, hc0]
    · by_cases ham1 : a = -1
      · have hd1 : d = 1 := by linear_combination htr - ham1
        have hbc : b * c = 0 := by
          have hdet' : a * d - b * c = -1 := hdet
          rw [ham1, hd1] at hdet'
          linear_combination -hdet'
        obtain ⟨Y, hY, hYact⟩ :=
          (exists_act_diagGL_swap_iff (μ₁ := (-1 : ℂˣ)) (μ₂ := 1)
            one_ne_neg_one_units.symm).mpr rfl
        rw [diagClass_comm] at hY
        rcases mul_eq_zero.mp hbc with hb0 | hc0
        · obtain ⟨_, ⟨Z, hZ, hZact⟩⟩ :=
            exists_act_diagGL_sign_triangular (γ := -1) (Or.inr rfl) c
          refine ⟨[⟨Y, hY⟩, ⟨Z, hZ⟩], by simp, by simp, Subtype.ext ?_⟩
          change Z ◃ (Y ◃ x₀.1) = A.1
          rw [hYact]
          have hZact' : Z ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![(-1 : ℂˣ), 1]) =
              Quandle.ConjN.ofVal (lowerTriGL (-1) 1 c) := by simpa [neg_neg] using hZact
          rw [hZact']
          apply Quandle.ConjN.ext; apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ham1, hd1, hb0]
        · obtain ⟨⟨Z, hZ, hZact⟩, _⟩ :=
            exists_act_diagGL_sign_triangular (γ := -1) (Or.inr rfl) b
          refine ⟨[⟨Y, hY⟩, ⟨Z, hZ⟩], by simp, by simp, Subtype.ext ?_⟩
          change Z ◃ (Y ◃ x₀.1) = A.1
          rw [hYact]
          have hZact' : Z ◃ Quandle.ConjN.ofVal (TauCeti.diagGL ![(-1 : ℂˣ), 1]) =
              Quandle.ConjN.ofVal (TauCeti.GL2Borel.mk (-1) 1 b) := by simpa [neg_neg] using hZact
          rw [hZact']
          apply Quandle.ConjN.ext; apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ham1, hd1, hc0]
      · obtain ⟨⟨X, hX, hact⟩, _⟩ := exists_act_from_diagGL_one_neg_one A.2 ha1 ham1
        exact ⟨[⟨X, hX⟩], by simp, by simp, Subtype.ext hact⟩
  · intro k hk1 hk2 hconn
    have hk : k = 1 := by omega
    subst hk
    exact not_isNConnected_one_diagClass_one_neg_one
      (Quandle.isNConnected_one_iff.mpr (Quandle.isWithinConnected_one_iff.mp hconn))

/-- An element `K : GL (Fin 2) ℂ` centralizes `diagClass μ₁ μ₂` (for `μ₁ ≠ μ₂`) if and only if
`K` is a scalar matrix. -/
theorem commute_diagClass_iff_mem_range_scalar {μ₁ μ₂ : ℂˣ} (hne : μ₁ ≠ μ₂) (K : GL (Fin 2) ℂ) :
    (∀ A ∈ diagClass μ₁ μ₂, Commute K A.val) ↔
      K ∈ Set.range (Matrix.GeneralLinearGroup.scalar (Fin 2)) := by
  constructor
  · intro hK
    have hdiag : K ∈ Subgroup.centralizer {TauCeti.diagGL ![μ₁, μ₂]} := by
      rw [Subgroup.mem_centralizer_iff]
      rintro g rfl
      exact (hK _ (mem_diagClass_self μ₁ μ₂)).symm.eq
    rw [TauCeti.centralizer_diagGL (by simpa using hne),
      TauCeti.mem_diagonalTorus_iff_exists_diagGL] at hdiag
    obtain ⟨t, rfl⟩ := hdiag
    have hU := (hK _ (borel_mem_diagClass hne 1)).eq
    have h01 := gl2_entry_eq hU 0 1
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.diagGL_apply,
      TauCeti.GL2Borel.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte,
      zero_ne_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h01
    refine ⟨t 0, ?_⟩
    have ht : t = fun _ : Fin 2 ↦ t 0 := by
      funext i
      fin_cases i
      · rfl
      · exact Units.ext h01.symm
    rw [ht, TauCeti.diagGL_const]
  · rintro ⟨k, rfl⟩ A _
    exact Matrix.GeneralLinearGroup.scalar_commute k A.val

/-- All singleton diagonal conjugacy classes `diagClass μ₁ μ₁` and `diagClass μ₂ μ₂` are
isomorphic. -/
def diagClassSelfEquiv (μ₁ μ₂ : ℂˣ) : diagClass μ₁ μ₁ ≃◃ diagClass μ₂ μ₂ where
  toFun _ := ⟨Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) μ₂), by
    rw [← SetLike.mem_coe, diagClass_eq_singleton_of_eq]
    rfl⟩
  invFun _ := ⟨Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) μ₁), by
    rw [← SetLike.mem_coe, diagClass_eq_singleton_of_eq]
    rfl⟩
  left_inv x := (subsingleton_diagClass_self μ₁).elim _ x
  right_inv y := (subsingleton_diagClass_self μ₂).elim _ y
  map_act' := (subsingleton_diagClass_self μ₂).elim _ _

/-- Evaluation of `diagClassSelfEquiv`. -/
@[simp, grind =]
theorem diagClassSelfEquiv_apply (μ₁ μ₂ : ℂˣ) (x : diagClass μ₁ μ₁) :
    (diagClassSelfEquiv μ₁ μ₂ x).1 =
      Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) μ₂) := by rfl

/-- Evaluation of `(diagClassSelfEquiv μ₁ μ₂).symm`. -/
@[simp, grind =]
theorem diagClassSelfEquiv_symm_apply (μ₁ μ₂ : ℂˣ) (y : diagClass μ₂ μ₂) :
    ((diagClassSelfEquiv μ₁ μ₂).symm y).1 =
      Quandle.ConjN.ofVal (Matrix.GeneralLinearGroup.scalar (Fin 2) μ₁) := by rfl

/-- A singleton class `diagClass μ μ` is never isomorphic to a distinct-eigenvalue class
`diagClass ν₁ ν₂`. -/
theorem isEmpty_diagClassSelf_equiv_diagClass (μ ν₁ ν₂ : ℂˣ) (hne : ν₁ ≠ ν₂) :
    IsEmpty (diagClass μ μ ≃◃ diagClass ν₁ ν₂) := by
  refine ⟨fun e ↦ ?_⟩
  have _ : Subsingleton (diagClass μ μ) := subsingleton_diagClass_self μ
  have _ : Infinite (diagClass ν₁ ν₂) := infinite_diagClass hne
  have _ : Finite (diagClass ν₁ ν₂) := Finite.of_equiv (diagClass μ μ) e.toEquiv
  exact not_finite (diagClass ν₁ ν₂)

/-- A singleton class `diagClass μ μ` is never isomorphic to a Jordan class `jordanClass ν`. -/
theorem isEmpty_diagClassSelf_equiv_jordanClass (μ ν : ℂˣ) :
    IsEmpty (diagClass μ μ ≃◃ jordanClass ν) := by
  refine ⟨fun e ↦ ?_⟩
  have _ : Subsingleton (diagClass μ μ) := subsingleton_diagClass_self μ
  have _ : Infinite (jordanClass ν) := infinite_jordanClass ν
  have _ : Finite (jordanClass ν) := Finite.of_equiv (diagClass μ μ) e.toEquiv
  exact not_finite (jordanClass ν)

/-- An element `K : GL (Fin 2) ℂ` centralizes `jordanClass μ` if and only if `K` is a scalar
matrix. -/
theorem commute_jordanClass_iff_mem_range_scalar (μ : ℂˣ) (K : GL (Fin 2) ℂ) :
    (∀ A ∈ jordanClass μ, Commute K A.val) ↔
      K ∈ Set.range (Matrix.GeneralLinearGroup.scalar (Fin 2)) := by
  constructor
  · intro hK
    have hj : K ∈ Subgroup.centralizer {TauCeti.jordanGL μ (1 : ℂ)} := by
      rw [Subgroup.mem_centralizer_iff]
      rintro g rfl
      exact (hK _ (mem_jordanClass_self μ)).symm.eq
    rw [TauCeti.centralizer_jordanGL (IsRegular.of_ne_zero one_ne_zero).left,
      TauCeti.mem_gl2ScalarUnipotent_iff] at hj
    obtain ⟨k, b, rfl⟩ := hj
    have hL := (hK _ (lowerJordan_mem_jordanClass μ)).eq
    have h00 := gl2_entry_eq hL 0 0
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.coe_jordanGL,
      lowerTriGL_apply_zero_zero, lowerTriGL_apply_zero_one, lowerTriGL_apply_one_zero,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, mul_one] at h00
    have hb0 : b = 0 := by linear_combination h00
    refine ⟨k, ?_⟩
    rw [hb0, TauCeti.jordanGL_zero]
  · rintro ⟨k, rfl⟩ A _
    exact Matrix.GeneralLinearGroup.scalar_commute k A.val

/-- For every `μ : ℂˣ`, `diagClass μ (-μ)` is `2`-connected. -/
theorem isNConnected_two_diagClass_opposite (μ : ℂˣ) :
    Quandle.IsNConnected 2 (diagClass μ (-μ)) := by
  have h := (Quandle.isNConnected_congr (diagClassScaleEquiv 1 (-1) μ)).mp
    isNConnected_two_diagClass_one_neg_one
  exact (Quandle.isNConnected_congr (diagClassCastEquiv (mul_one μ) (mul_neg_one μ))).mp h

/-! ### Non-Semisimple Jordan Classes `M_μ` -/

/-- No element `X ∈ jordanClass 1` maps `jordanGL 1 2` to `jordanGL 1 1` in one step. -/
theorem not_exists_act_jordanGL_two_to_one :
    ¬ ∃ X ∈ jordanClass 1,
      X ◃ Quandle.ConjN.ofVal (TauCeti.jordanGL 1 2) =
        Quandle.ConjN.ofVal (TauCeti.jordanGL 1 1) := by
  rintro ⟨X, hX, hact⟩
  have hcomm : TauCeti.jordanGL 1 2 * X.val = X.val * TauCeti.jordanGL 1 1 :=
    conjNNegOne_act_eq_iff.mp hact
  obtain ⟨_, htr, hdet⟩ := mem_jordanClass_iff_trace_det.mp hX
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  simp only [Units.val_one, mul_one] at htr hdet
  have e00 := gl2_entry_eq hcomm 0 0
  have e01 := gl2_entry_eq hcomm 0 1
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.coe_jordanGL,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Units.val_one, one_mul, mul_one, mul_zero, add_zero] at e00 e01
  have hc0 : (X.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have h2 : (2 : ℂ) * (X.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by linear_combination e00
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have had : (X.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      2 * (X.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by linear_combination -e01
  have hd : (X.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 2 / 3 := by
    have h3 : (3 : ℂ) * (X.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 2 := by
      linear_combination htr - had
    linear_combination (1 / 3 : ℂ) * h3
  have ha : (X.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 4 / 3 := by
    linear_combination had + 2 * hd
  rw [ha, hd, hc0] at hdet
  norm_num at hdet

/-- `jordanClass 1` is not `1`-connected. -/
theorem not_isNConnected_one_jordanClass_one :
    ¬ Quandle.IsNConnected 1 (jordanClass 1) := by
  intro hconn
  rw [Quandle.isNConnected_one_iff] at hconn
  have h2 : Quandle.ConjN.ofVal (TauCeti.jordanGL 1 2) ∈ jordanClass 1 := by
    rw [mem_jordanClass_iff, Quandle.ConjN.val_ofVal]
    simpa [Units.val_mk0] using TauCeti.isConj_jordanGL (1 : ℂˣ) (Units.mk0 (2 : ℂ) (by norm_num))
  obtain ⟨X, hX⟩ := hconn ⟨Quandle.ConjN.ofVal (TauCeti.jordanGL 1 2), h2⟩
    ⟨Quandle.ConjN.ofVal (TauCeti.jordanGL 1 1), mem_jordanClass_self 1⟩
  exact not_exists_act_jordanGL_two_to_one ⟨X.1, X.2, congrArg Subtype.val hX⟩

/-- Any `A ∈ jordanClass 1` with nonzero `(0, 1)` entry is reached in one step from
`lowerTriGL 1 1 1`. -/
theorem exists_act_lowerJordanOne_of_entry01_ne_zero {A : Quandle.ConjN (-1) (GL (Fin 2) ℂ)}
    (hA : A ∈ jordanClass 1) (hb : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0) :
    ∃ X ∈ jordanClass 1, X ◃ Quandle.ConjN.ofVal (lowerTriGL 1 1 1) = A := by
  set a := (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b := (A.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c := (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d := (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  obtain ⟨_, htr, hdet⟩ := mem_jordanClass_iff_trace_det.mp hA
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  simp only [Units.val_one, mul_one] at htr hdet
  obtain ⟨x, hx⟩ := exists_sq_eq c
  obtain ⟨y₀, hy₀⟩ := exists_sq_eq (-b)
  have hsq : (x * y₀) ^ 2 = (1 - a) ^ 2 := by
    linear_combination y₀ ^ 2 * hx + c * hy₀ + hdet - a * htr
  have hchoice : ∃ y : ℂ, y ^ 2 = -b ∧ x * y = 1 - a := by
    have hfac : (x * y₀ - (1 - a)) * (x * y₀ + (1 - a)) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact ⟨y₀, hy₀, sub_eq_zero.mp h⟩
    · exact ⟨-y₀, by linear_combination hy₀, by linear_combination -h⟩
  obtain ⟨y, hy, hxy⟩ := hchoice
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hy
    exact hb (by linear_combination hy)
  let w : ℂ := 2 - x
  let z : ℂ := (x * w - 1) / y
  have hdetX : x * w - y * z = 1 := by
    dsimp [z]
    field_simp [hy_ne]
    ring
  let X : GL (Fin 2) ℂ := gl2OfMat x y z w (by rw [hdetX]; exact one_ne_zero)
  refine ⟨Quandle.ConjN.ofVal X, ?_, ?_⟩
  · rw [mem_jordanClass_iff_trace_det]
    refine ⟨notMem_range_scalar_of_entry01_ne_zero (by simpa [X, coe_gl2OfMat, mat2] using hy_ne),
      ?_, ?_⟩
    · simp only [X, coe_gl2OfMat, trace_mat2, Units.val_one, w]
      ring
    · simp only [X, coe_gl2OfMat, det_mat2, Units.val_one, mul_one]
      exact hdetX
  · rw [conjNNegOne_act_eq_iff]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [X, coe_gl2OfMat, mat2, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue]
    · suffices h : x = x * a + y * c by simpa using h
      linear_combination -x * hxy + y * hx
    · suffices h : y = x * b + y * d by simpa using h
      linear_combination -x * hy + y * hxy - y * htr
    · suffices h : x + z = z * a + w * c by simpa using h
      linear_combination -z * hxy + w * hx - x * hdetX
    · suffices h : y + w = z * b + w * d by simpa using h
      linear_combination -z * hy + w * hxy - w * htr - y * hdetX

/-- Any `A ∈ jordanClass 1` with nonzero `(1, 0)` entry is reached in one step from
`jordanGL 1 1`. -/
theorem exists_act_jordanGL_one_of_entry10_ne_zero {A : Quandle.ConjN (-1) (GL (Fin 2) ℂ)}
    (hA : A ∈ jordanClass 1) (hc : (A.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) :
    ∃ X ∈ jordanClass 1, X ◃ Quandle.ConjN.ofVal (TauCeti.jordanGL 1 1) = A := by
  let w := TauCeti.GL2WeylElement ℂ
  let A' : Quandle.ConjN (-1) (GL (Fin 2) ℂ) := Quandle.ConjN.ofVal (w * A.val * w)
  have hA' : A' ∈ jordanClass 1 :=
    mem_jordanClass_iff.mpr ((isConj_weyl_conj A.val).trans (mem_jordanClass_iff.mp hA))
  have hA'01 : (A'.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := by
    simpa [A', w, (weyl_conj_entries A.val).2.1] using hc
  obtain ⟨X', hX', hact'⟩ := exists_act_lowerJordanOne_of_entry01_ne_zero hA' hA'01
  refine ⟨Quandle.ConjN.ofVal (w * X'.val * w),
    mem_jordanClass_iff.mpr ((isConj_weyl_conj X'.val).trans (mem_jordanClass_iff.mp hX')), ?_⟩
  have hcomm' := conjNNegOne_act_eq_iff.mp hact'
  rw [conjNNegOne_act_eq_iff]
  change TauCeti.jordanGL 1 1 * (w * X'.val * w) = w * X'.val * w * A.val
  have hw2 : w * w = 1 := TauCeti.gl2WeylElement_mul_self ℂ
  have hstep : w * (TauCeti.jordanGL 1 1 * (w * X'.val * w)) * w =
      w * (w * X'.val * w * A.val) * w := by
    calc w * (TauCeti.jordanGL 1 1 * (w * X'.val * w)) * w
        = (w * TauCeti.jordanGL 1 1 * w) * X'.val * (w * w) := by group
      _ = lowerTriGL 1 1 1 * X'.val := by rw [hw2, mul_one, weyl_conj_jordanGL]
      _ = X'.val * (w * A.val * w) := hcomm'
      _ = (w * w) * X'.val * (w * A.val * w) := by rw [hw2, one_mul]
      _ = w * (w * X'.val * w * A.val) * w := by group
  calc TauCeti.jordanGL 1 1 * (w * X'.val * w)
      = w * (w * (TauCeti.jordanGL 1 1 * (w * X'.val * w)) * w) * w := by
        simp only [← mul_assoc, hw2, one_mul]
        simp only [mul_assoc, hw2, mul_one]
    _ = w * (w * (w * X'.val * w * A.val) * w) * w := by rw [hstep]
    _ = w * X'.val * w * A.val := by
        simp only [← mul_assoc, hw2, one_mul]
        simp only [mul_assoc, hw2, mul_one]

/-- `jordanClass 1` is `2`-connected. -/
theorem isNConnected_two_jordanClass_one : Quandle.IsNConnected 2 (jordanClass 1) := by
  let x₀ : jordanClass 1 := ⟨Quandle.ConjN.ofVal (lowerTriGL 1 1 1),
    lowerJordan_mem_jordanClass 1⟩
  refine Quandle.isNConnected_of_point (by norm_num : 1 ≤ 2) x₀ ?_ ?_
  · intro A
    by_cases hb : (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0
    · obtain ⟨X, hX, hact⟩ := exists_act_lowerJordanOne_of_entry01_ne_zero A.2 hb
      exact ⟨[⟨X, hX⟩], by simp, by simp, Subtype.ext hact⟩
    · push Not at hb
      obtain ⟨hns, htr, hdet⟩ := mem_jordanClass_iff_trace_det.mp A.2
      rw [Matrix.trace_fin_two] at htr
      rw [Matrix.det_fin_two, hb, zero_mul, sub_zero] at hdet
      simp only [Units.val_one, mul_one] at htr hdet
      have hc : (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
        intro hc0
        have ha1 : (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
          have hsq : ((A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) ^ 2 = 0 := by
            linear_combination (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * htr - hdet
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        have hd1 : (A.1.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by linear_combination htr - ha1
        exact hns ⟨1, Matrix.ext fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, ha1, hd1, hb, hc0]⟩
      obtain ⟨Y, hY, hYact⟩ := exists_act_lowerJordanOne_of_entry01_ne_zero
        (mem_jordanClass_self 1) (by simp)
      obtain ⟨Z, hZ, hZact⟩ := exists_act_jordanGL_one_of_entry10_ne_zero A.2 hc
      refine ⟨[⟨Y, hY⟩, ⟨Z, hZ⟩], by simp, by simp, Subtype.ext ?_⟩
      change Z ◃ (Y ◃ x₀.1) = A.1
      rw [hYact, hZact]
  · intro k hk1 hk2 hconn
    have hk : k = 1 := by omega
    subst hk
    exact not_isNConnected_one_jordanClass_one
      (Quandle.isNConnected_one_iff.mpr (Quandle.isWithinConnected_one_iff.mp hconn))

/-- For every `μ : ℂˣ`, `jordanClass μ` is `2`-connected. -/
theorem isNConnected_two_jordanClass (μ : ℂˣ) : Quandle.IsNConnected 2 (jordanClass μ) := by
  have h := (Quandle.isNConnected_congr (jordanClassScaleEquiv 1 μ)).mp
    isNConnected_two_jordanClass_one
  have heq : μ * 1 = μ := mul_one μ
  exact heq ▸ h

/-! ### Unified 2-Connectedness of Nontrivial Connected Components -/

/-- Every nontrivial connected component (conjugacy class) of `Quandle.ConjN (-1) (GL (Fin 2) ℂ)`
is `2`-connected. -/
theorem isNConnected_two_conjClass_of_nontrivial {A : GL (Fin 2) ℂ}
    (hA : Nontrivial (conjClass A)) : Quandle.IsNConnected 2 (conjClass A) := by
  rcases gl2_complex_conjugacy_classification A with
    ⟨μ₁, μ₂, hne, hconj⟩ | ⟨μ, hconj⟩ | ⟨μ, rfl⟩
  · rw [conjClass_eq_of_isConj hconj, conjClass_diagGL_eq]
    by_cases hneg : μ₁ = -μ₂
    · subst hneg
      have h := isNConnected_two_diagClass_opposite (-μ₂)
      exact (Quandle.isNConnected_congr (diagClassCastEquiv rfl (neg_neg μ₂))).mp h
    · exact isNConnected_two_diagClass_of_ne_pm hne hneg
  · rw [conjClass_eq_of_isConj hconj, conjClass_jordanGL_eq]
    exact isNConnected_two_jordanClass μ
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
than one element is `2`-connected. -/
theorem isNConnected_two_of_nontrivial_orbit_gl2
    {C : Subquandle (Quandle.ConjN (-1) (GL (Fin 2) ℂ))}
    (hC : C ∈ Set.range orbitSubquandle) [Nontrivial C] : Quandle.IsNConnected 2 C := by
  obtain ⟨x, rfl⟩ := hC
  have horb : orbitSubquandle x = conjClass x.val := SetLike.ext' <| by
    rw [orbitSubquandle_def, ← coe_conjClass_eq_orbit]
  have hnt : Nontrivial (conjClass x.val) := horb ▸ ‹_›
  exact horb ▸ isNConnected_two_conjClass_of_nontrivial hnt

/-- Every nontrivial conjugacy-class subquandle of `Quandle.Conj (GL (Fin 2) ℂ)` is
`2`-connected. -/
theorem isNConnected_two_conjClassConj_of_nontrivial {A : GL (Fin 2) ℂ}
    (hA : Nontrivial (conjClassConj A)) : Quandle.IsNConnected 2 (conjClassConj A) := by
  have e : conjClass A⁻¹ ≃◃ conjClassConj A :=
    inv_inv A ▸ conjClassEquivConjClassConj A⁻¹
  have hnt : Nontrivial (conjClass A⁻¹) := e.symm.injective.nontrivial
  exact (Quandle.isNConnected_congr e).mp (isNConnected_two_conjClass_of_nontrivial hnt)

end Papers.arxiv_2211_13360
