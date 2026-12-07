module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ghorbani, Mathieu Huot, Shideh
   Hashemian, Amir Shaikhha, "Compiling Structured Tensor Algebra", arXiv:2211.10482,
   https://arxiv.org/abs/2211.10482. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10482.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6.1: Abstract Properties of the Reduction Problem (`arXiv:2211.10482`)

This module formalizes Section 6.1 (*Abstract view on the reduction problem*, `main.tex:1041-1114`)
of *Compiling Structured Tensor Algebra* (`arXiv:2211.10482`):

- Exact characterization of partial injective relations via preservation of the Hadamard product
  (`isPartialInjRel_iff_mulVec_hadamard`, `main.tex:1058`).
- Commutation of `forget` with partial injective relations (`forget_mulVec_of_isPartialInjRel`,
  `main.tex:1061`) and non-additivity of `forget` (`forget_not_additive`, `main.tex:1060`).
- Exact characterization of coordinate projections
  (`isCoordProj_iff_isPartialInjRel_and_isOrthogonalProj`,
  `isCoordProj_iff_hadamard_selfAdj_idem`), together with concrete counterexamples to the two
  inexact statements in `main.tex:1056-1057, 1085` (non-orthogonal partial injective projections
  and non-partial-injective orthogonal projections).
- Proof of Proposition Properties (1)–(5) (`main.tex:1073-1113`) for `exactImpl` and `projImpl` of
  compatible `ReductionSolution`s, a counterexample showing why `P * R = P` is required for
  Properties (1) and (3), the exact bijection between `ReductionSolution` and
  `ValidTensorStructure`, and tightening of an arbitrary `ReductionSolution` to an exact-support
  solution.
-/

public section

namespace Papers.arxiv_2211_10482

open scoped Matrix

section PartialInjRelCharacterization

/-- Section 6.1 (`main.tex:1058`): a matrix `F` is a partial injective relation if and only if
`F(A ⊙ B) = F(A) ⊙ F(B)` for all tensors `A, B`. -/
public theorem isPartialInjRel_iff_mulVec_hadamard {ι κ : Type*} [Fintype κ]
    (F : Matrix ι κ ℝ) :
    IsPartialInjRel F ↔
      ∀ A B : κ → ℝ, F *ᵥ tensorHadamard A B = tensorHadamard (F *ᵥ A) (F *ᵥ B) := by
  classical
  constructor
  · intro hF A B
    ext i
    rw [tensorHadamard_apply]
    rcases hF.exists_unique_or_zero i with h0 | ⟨j, hj1, _⟩
    · rw [mulVec_apply_of_row_zero h0, mulVec_apply_of_row_zero h0,
        mulVec_apply_of_row_zero h0]
      ring
    · rw [hF.mulVec_apply_of_eq_one hj1, hF.mulVec_apply_of_eq_one hj1,
        hF.mulVec_apply_of_eq_one hj1, tensorHadamard_apply]
  · intro hmul
    have hmul_single : ∀ (i : ι) (j k : κ),
        (F *ᵥ tensorHadamard (Pi.single j (1 : ℝ)) (Pi.single k 1)) i = F i j * F i k := by
      intro i j k
      have h := congrFun (hmul (Pi.single j 1) (Pi.single k 1)) i
      simpa [tensorHadamard_apply, Matrix.mulVec_single] using h
    have hentry : ∀ i j, F i j = 0 ∨ F i j = 1 := by
      intro i j
      have h := hmul_single i j j
      have hsq : tensorHadamard (Pi.single j (1 : ℝ)) (Pi.single j 1) = Pi.single j 1 := by
        ext l
        rw [tensorHadamard_apply]
        by_cases hlj : l = j
        · subst hlj
          simp
        · simp [Pi.single_eq_of_ne hlj]
      rw [hsq] at h
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at h
      have hfac : F i j * (F i j - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hprod_zero : ∀ (i : ι) {j k : κ}, j ≠ k → F i j * F i k = 0 := by
      intro i j k hjk
      have h := hmul_single i j k
      have hzero : tensorHadamard (Pi.single j (1 : ℝ)) (Pi.single k 1) = 0 := by
        ext l
        rw [tensorHadamard_apply, Pi.zero_apply]
        by_cases hlj : l = j
        · subst hlj
          simp [Pi.single_eq_of_ne hjk]
        · simp [Pi.single_eq_of_ne hlj]
      rw [hzero, Matrix.mulVec_zero, Pi.zero_apply] at h
      exact h.symm
    refine ⟨hentry, fun i ↦ ?_⟩
    by_cases h0 : ∀ j, F i j = 0
    · simp [h0]
    · push Not at h0
      rcases h0 with ⟨j, hj⟩
      have hj1 : F i j = 1 := (hentry i j).resolve_left hj
      rw [Finset.sum_eq_single j]
      · linarith
      · intro k _ hkj
        have hp := hprod_zero i hkj.symm
        rw [hj1, one_mul] at hp
        exact hp
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'

/-- Section 6.1 (`main.tex:1061`): any partial injective relation `F` commutes with the support
map `forget`: `⌊F(A)⌋ = F(⌊A⌋)`. -/
public theorem forget_mulVec_of_isPartialInjRel {ι κ : Type*} [Fintype κ]
    {F : Matrix ι κ ℝ} (hF : IsPartialInjRel F) (A : κ → ℝ) :
    forget (F *ᵥ A) = F *ᵥ forget A := by
  ext i
  rcases hF.exists_unique_or_zero i with h0 | ⟨j, hj1, _⟩
  · rw [mulVec_apply_of_row_zero h0,
      forget_apply_of_eq_zero (mulVec_apply_of_row_zero h0 A)]
  · rw [hF.mulVec_apply_of_eq_one hj1]
    by_cases hA : A j = 0
    · rw [forget_apply_of_eq_zero hA,
        forget_apply_of_eq_zero (by rw [hF.mulVec_apply_of_eq_one hj1, hA])]
    · rw [forget_apply_of_ne_zero hA,
        forget_apply_of_ne_zero (by rw [hF.mulVec_apply_of_eq_one hj1]; exact hA)]

/-- Section 6.1 (`main.tex:1060`): `forget` is not linear because it does not commute with
addition. -/
public theorem forget_not_additive :
    ∃ (A B : Fin 1 → ℝ), forget (A + B) ≠ forget A + forget B := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  have h1 : forget (fun _ : Fin 1 ↦ (1 : ℝ)) 0 = 1 :=
    forget_apply_of_ne_zero (by norm_num)
  have h2 : forget ((fun _ : Fin 1 ↦ (1 : ℝ)) + fun _ ↦ 1) 0 = 1 :=
    forget_apply_of_ne_zero (show (1 : ℝ) + 1 ≠ 0 by norm_num)
  simp only [Pi.add_apply, h1, h2] at h0
  norm_num at h0

end PartialInjRelCharacterization

section ProjectionCharacterizations

/-- Equivalence between `IsOrthogonalProj` (`P * P = P ∧ Pᵀ = P`) and idempotent self-adjointness
with respect to the Euclidean dot product. -/
public theorem isOrthogonalProj_iff_dotProduct {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) :
    IsOrthogonalProj P ↔
      P * P = P ∧ ∀ u v : ι → ℝ, dotProduct (P *ᵥ u) v = dotProduct u (P *ᵥ v) := by
  classical
  constructor
  · rintro ⟨hidem, hsym⟩
    refine ⟨hidem, fun u v ↦ ?_⟩
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  · rintro ⟨hidem, hadj⟩
    refine ⟨hidem, ?_⟩
    ext i j
    have h := hadj (Pi.single i 1) (Pi.single j 1)
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, dotProduct_single,
      single_dotProduct, mul_one, one_mul, Matrix.col_apply] at h
    simpa [Matrix.transpose_apply] using h

/-- Sharp characterization repairing `main.tex:1056-1057`: a matrix `P` is a coordinate projection
(`P = diagonal u` with `u i ∈ {0, 1}`) if and only if it is both a partial injective relation and
an orthogonal projection. -/
public theorem isCoordProj_iff_isPartialInjRel_and_isOrthogonalProj
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) :
    IsCoordProj P ↔ IsPartialInjRel P ∧ IsOrthogonalProj P := by
  constructor
  · intro hP
    exact ⟨hP.isPartialInjRel, hP.isOrthogonalProj⟩
  · rintro ⟨hpart, ⟨hidem, hsym⟩⟩
    rw [isCoordProj_iff]
    refine ⟨P.diag, fun i ↦ hpart.entry_zero_or_one i i, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      rcases hpart.entry_zero_or_one i j with h0 | h1
      · exact h0
      · exfalso
        have hji : P j i = 1 := by
          have := congrFun (congrFun hsym j) i
          simpa [Matrix.transpose_apply, h1] using this.symm
        have hii : 1 ≤ P i i := by
          have hsq : (P * P) i i = P i i := congrFun (congrFun hidem i) i
          rw [← hsq, Matrix.mul_apply]
          have hterm : P i j * P j i ≤ ∑ k : ι, P i k * P k i :=
            Finset.single_le_sum (f := fun k ↦ P i k * P k i)
              (fun k _ ↦ mul_nonneg (hpart.entry_nonneg i k) (hpart.entry_nonneg k i))
              (Finset.mem_univ j)
          rw [h1, hji, one_mul] at hterm
          exact hterm
        have hii1 : P i i = 1 := by
          rcases hpart.entry_zero_or_one i i with h0 | h1'
          · linarith
          · exact h1'
        have := hpart.eq_zero_of_ne h1 hij
        linarith

/-- Sharp characterization repairing `main.tex:1085`: a matrix `P` is a coordinate projection if
and only if `P(A) ⊙ B = A ⊙ P(B) = P(A) ⊙ P(B)` for all tensors `A, B`. -/
public theorem isCoordProj_iff_hadamard_selfAdj_idem
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) :
    IsCoordProj P ↔
      ∀ A B : ι → ℝ,
        tensorHadamard (P *ᵥ A) B = tensorHadamard A (P *ᵥ B) ∧
        tensorHadamard (P *ᵥ A) B = tensorHadamard (P *ᵥ A) (P *ᵥ B) := by
  constructor
  · intro hP A B
    rw [isCoordProj_iff] at hP
    rcases hP with ⟨u, hu, rfl⟩
    constructor
    · ext i
      simp only [tensorHadamard_apply, Matrix.mulVec_diagonal]
      ring
    · ext i
      simp only [tensorHadamard_apply, Matrix.mulVec_diagonal]
      rcases hu i with h | h <;> simp [h]
  · intro hAB
    have hoff : ∀ i j, i ≠ j → P i j = 0 := by
      intro i j hij
      have h := congrFun (hAB (Pi.single j 1) (Pi.single i 1)).1 i
      simp only [tensorHadamard_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply, Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hij, zero_mul] at h
      exact h
    have hdiag : ∀ i, P i i = 0 ∨ P i i = 1 := by
      intro i
      have h := congrFun (hAB (Pi.single i 1) (Pi.single i 1)).2 i
      simp only [tensorHadamard_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply, Pi.single_eq_same, mul_one] at h
      have hfac : P i i * (P i i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rw [isCoordProj_iff]
    refine ⟨P.diag, hdiag, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact hoff i j hij

/-- Counterexample to `main.tex:1056-1057` (first direction): a partial injective relation `P`
satisfying `P * P = P` need not be an orthogonal projection, and can violate both
`P(A) ⊙ B = A ⊙ P(B)` and Proposition Property (2) (`P(T) = ⌊P(T)⌋ ⊙ T`) even with a matching
partial injective relation `R` satisfying `R(P(T)) = T`. -/
public theorem not_isOrthogonalProj_of_isPartialInjRel_idempotent :
    ∃ (P R : Matrix (Fin 2) (Fin 2) ℝ) (T A B : Fin 2 → ℝ),
      IsPartialInjRel P ∧ P * P = P ∧ IsPartialInjRel R ∧ R *ᵥ (P *ᵥ T) = T ∧
      ¬ IsOrthogonalProj P ∧
      tensorHadamard (P *ᵥ A) B ≠ tensorHadamard A (P *ᵥ B) ∧
      P *ᵥ T ≠ tensorHadamard (forget (P *ᵥ T)) T := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let T : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let A : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let B : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨P, R, T, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P]
    · intro i
      fin_cases i <;> simp [P]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
  · constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [R]
    · intro i
      fin_cases i <;> simp [R]
  · ext i
    fin_cases i <;> simp [P, R, T, Matrix.mulVec, dotProduct]
  · intro h
    have h01 := congrFun (congrFun h.symm 0) 1
    simp [P] at h01
  · intro h
    have h1 := congrFun h 1
    simp [P, A, B, tensorHadamard_apply, Matrix.mulVec, dotProduct] at h1
  · intro h
    have h1 := congrFun h 1
    have hPT1 : (P *ᵥ T) 1 = 1 := by
      simp [P, T, Matrix.mulVec, dotProduct]
    rw [tensorHadamard_apply, hPT1] at h1
    simp [T] at h1

/-- Counterexample to `main.tex:1057` (parenthetical) and `main.tex:1085`: an orthogonal
projection `P` need not be a partial injective relation and need not satisfy
`P(A) ⊙ B = A ⊙ P(B)`. -/
public theorem not_isPartialInjRel_of_isOrthogonalProj :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (A B : Fin 2 → ℝ),
      IsOrthogonalProj P ∧ ¬ IsPartialInjRel P ∧
      tensorHadamard (P *ᵥ A) B ≠ tensorHadamard A (P *ᵥ B) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let A : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let B : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨P, A, B, ?_, ?_, ?_⟩
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P]
  · intro h
    rcases h.entry_zero_or_one 0 0 with h0 | h1
    · simp [P] at h0
    · simp [P] at h1
  · intro h
    have h0 := congrFun h 0
    simp [P, A, B, tensorHadamard_apply, Matrix.mulVec, dotProduct] at h0

end ProjectionCharacterizations

section PropositionProperties

/-- Counterexample showing why `P * R = P` is required for Properties (1) and (3) of the
Proposition (`main.tex:1073-1081`): with coordinate projection `P = I₂`, partial injective
relation `R = swap`, and `T = (1, 1)`, `R(P(T)) = T` holds, yet both `T_U(0) * T_R(0, 1) ≠ 0`
and `T_C(0) * T_R(0, 1) ≠ 0` (and `T_R = R - P` is not even nonnegative). -/
public theorem raw_solution_fails_prop1_and_prop3 :
    ∃ (T : Fin 2 → ℝ) (sol : RawReductionSolution T),
      (exactImpl sol).U 0 * (exactImpl sol).R 0 1 ≠ 0 ∧
      (exactImpl sol).C 0 * (exactImpl sol).R 0 1 ≠ 0 := by
  let T : Fin 2 → ℝ := fun _ ↦ 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ 1
  let sol : RawReductionSolution T :=
    { R := R
      P := P
      isPartialInj_R := by
        constructor
        · intro i j
          fin_cases i <;> fin_cases j <;> simp [R]
        · intro i
          fin_cases i <;> simp [R, Fin.sum_univ_two]
      isCoordProj_P := isCoordProj_diagonal fun _ ↦ Or.inr rfl
      reconstruct := by
        ext i
        fin_cases i <;> simp [R, P, T, Matrix.mulVec, dotProduct] }
  refine ⟨T, sol, ?_, ?_⟩
  · have hC0 : (sol.P *ᵥ T) 0 = 1 := by simp [sol, P, T]
    have hU0 : (exactImpl sol).U 0 = 1 := by
      rw [exactImpl_U]
      exact forget_apply_of_ne_zero (by rw [hC0]; norm_num)
    have hR01 : (exactImpl sol).R 0 1 = 1 := by
      simp [exactImpl_R, sol, R, P]
    rw [hU0, hR01]
    norm_num
  · have hC0 : (exactImpl sol).C 0 = 1 := by simp [exactImpl_C, sol, P, T]
    have hR01 : (exactImpl sol).R 0 1 = 1 := by simp [exactImpl_R, sol, R, P]
    rw [hC0, hR01]
    norm_num

/-- Properties (2), (4), and (5) of Proposition (`main.tex:1076, 1078-1080`) hold for every
`RawReductionSolution T` (matching the paper's proof sketches in `main.tex:1089-1113`). -/
public theorem rawSolution_props_2_4_5 {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : RawReductionSolution T) :
    (exactImpl sol).C = tensorHadamard (exactImpl sol).U T ∧
    tensorHadamard (exactImpl sol).U (exactImpl sol).U = (exactImpl sol).U ∧
    T = (exactImpl sol).C + (exactImpl sol).R *ᵥ (exactImpl sol).C := by
  have hPpart : IsPartialInjRel sol.P := sol.isCoordProj_P.isPartialInjRel
  have hPorth : IsOrthogonalProj sol.P := sol.isCoordProj_P.isOrthogonalProj
  have hPhad := (isCoordProj_iff_hadamard_selfAdj_idem sol.P).mp sol.isCoordProj_P
  refine ⟨?_, ?_, ?_⟩
  · -- Property (2): T_C = T_U ⊙ T (main.tex:1090-1096)
    rw [exactImpl_C, exactImpl_U]
    calc
      sol.P *ᵥ T = sol.P *ᵥ tensorHadamard T (forget T) := by rw [tensorHadamard_forget]
      _ = tensorHadamard (sol.P *ᵥ T) (sol.P *ᵥ forget T) :=
        (isPartialInjRel_iff_mulVec_hadamard sol.P).mp hPpart T (forget T)
      _ = tensorHadamard (sol.P *ᵥ T) (forget (sol.P *ᵥ T)) := by
        rw [forget_mulVec_of_isPartialInjRel hPpart]
      _ = tensorHadamard (forget (sol.P *ᵥ T)) (sol.P *ᵥ T) := tensorHadamard_comm _ _
      _ = tensorHadamard (sol.P *ᵥ forget T) (sol.P *ᵥ T) := by
        rw [forget_mulVec_of_isPartialInjRel hPpart]
      _ = tensorHadamard (sol.P *ᵥ forget T) T := (hPhad (forget T) T).2.symm
      _ = tensorHadamard (forget (sol.P *ᵥ T)) T := by
        rw [forget_mulVec_of_isPartialInjRel hPpart]
  · -- Property (4): T_U ⊙ T_U = T_U (main.tex:1100-1106)
    rw [exactImpl_U]
    exact forget_tensorHadamard_self (sol.P *ᵥ T)
  · -- Property (5): T = T_C + T_R(T_C) (main.tex:1108-1113)
    rw [exactImpl_C, exactImpl_R, Matrix.sub_mulVec, sol.reconstruct, Matrix.mulVec_mulVec,
      hPorth.idem]
    abel

/-- Helper lemma: under `P * R = P`, row `x` of `R - P` vanishes whenever `P.diag x = 1`. -/
public theorem ReductionSolution.sub_apply_of_diag_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} (sol : ReductionSolution T) {x : ι} (hx : sol.P.diag x = 1) (x' : ι) :
    (sol.R - sol.P) x x' = 0 := by
  have hPR := congrFun (congrFun sol.proj_comp_recon x) x'
  have hPdiag := sol.isCoordProj_P.eq_diagonal_diag
  rw [hPdiag, Matrix.diagonal_mul] at hPR
  simp only [hx, one_mul] at hPR
  rw [Matrix.sub_apply, ← hPdiag] at *
  rw [hPR, sub_self]

/-- Helper lemma: under `P * R = P`, `R - P` is itself a partial injective relation. -/
public theorem ReductionSolution.isPartialInjRel_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} (sol : ReductionSolution T) :
    IsPartialInjRel (sol.R - sol.P) := by
  have hPdiag := sol.isCoordProj_P.eq_diagonal_diag
  constructor
  · intro x x'
    rcases sol.isCoordProj_P.diag_eq_zero_or_one x with h0 | h1
    · have hPx : sol.P x x' = 0 := by
        rw [hPdiag, Matrix.diagonal_apply]
        split_ifs with h
        · exact h0
        · rfl
      rw [Matrix.sub_apply, hPx, sub_zero]
      exact sol.isPartialInj_R.entry_zero_or_one x x'
    · left
      exact sol.sub_apply_of_diag_eq_one h1 x'
  · intro x
    rcases sol.isCoordProj_P.diag_eq_zero_or_one x with h0 | h1
    · have hrow : ∀ x', (sol.R - sol.P) x x' = sol.R x x' := by
        intro x'
        have hPx : sol.P x x' = 0 := by
          rw [hPdiag, Matrix.diagonal_apply]
          split_ifs with h
          · exact h0
          · rfl
        rw [Matrix.sub_apply, hPx, sub_zero]
      simp_rw [hrow]
      exact sol.isPartialInj_R.row_sum_le_one x
    · have hrow : ∀ x', (sol.R - sol.P) x x' = 0 := sol.sub_apply_of_diag_eq_one h1
      simp [hrow]

/-- Section 6.1 Proposition (`main.tex:1073-1113`): for any compatible `ReductionSolution T`,
the exact-support implementation `exactImpl` satisfies all five properties (1)–(5). -/
public theorem exactImpl_hasReductionProps {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : ReductionSolution T) :
    HasReductionProps T (exactImpl sol.toRawReductionSolution) := by
  have h245 := rawSolution_props_2_4_5 sol.toRawReductionSolution
  have hPdiag := sol.isCoordProj_P.eq_diagonal_diag
  have h1 : ∀ x x', (exactImpl sol.toRawReductionSolution).U x *
      (exactImpl sol.toRawReductionSolution).R x x' = 0 := by
    intro x x'
    rw [exactImpl_U, exactImpl_R]
    rcases sol.isCoordProj_P.diag_eq_zero_or_one x with h0 | h1
    · have hPT0 : (sol.P *ᵥ T) x = 0 := by
        rw [hPdiag, Matrix.mulVec_diagonal, h0, zero_mul]
      rw [forget_apply_of_eq_zero hPT0, zero_mul]
    · rw [sol.sub_apply_of_diag_eq_one h1 x', mul_zero]
  refine ⟨h1, h245.1, ?_, h245.2.1, h245.2.2⟩
  · intro x x'
    rw [h245.1, tensorHadamard_apply]
    have hx := h1 x x'
    calc
      (exactImpl sol.toRawReductionSolution).U x * T x *
          (exactImpl sol.toRawReductionSolution).R x x'
        = T x * ((exactImpl sol.toRawReductionSolution).U x *
            (exactImpl sol.toRawReductionSolution).R x x') := by ring
      _ = 0 := by rw [hx, mul_zero]

/-- Section 6.1 Proposition (`main.tex:1073-1113`): for any compatible `ReductionSolution T`,
the projection-support implementation `projImpl` satisfies all five properties (1)–(5), together
with `{0, 1}`-valued `U`, partial injective `R`, and targets lying inside `U`. -/
public theorem projImpl_validTensorStructure {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    (sol : ReductionSolution T) :
    ValidTensorStructure T (projImpl sol) := by
  have hPdiag := sol.isCoordProj_P.eq_diagonal_diag
  have hPorth : IsOrthogonalProj sol.P := sol.isCoordProj_P.isOrthogonalProj
  have h1 : ∀ x x', (projImpl sol).U x * (projImpl sol).R x x' = 0 := by
    intro x x'
    rw [projImpl_U, projImpl_R]
    rcases sol.isCoordProj_P.diag_eq_zero_or_one x with h0 | h1
    · rw [h0, zero_mul]
    · rw [sol.sub_apply_of_diag_eq_one h1 x', mul_zero]
  have h2 : (projImpl sol).C = tensorHadamard (projImpl sol).U T := by
    rw [projImpl_C, projImpl_U, ← diagonal_mulVec_eq_tensorHadamard, ← hPdiag]
  have h3 : ∀ x x', (projImpl sol).C x * (projImpl sol).R x x' = 0 := by
    intro x x'
    rw [h2, tensorHadamard_apply]
    calc
      (projImpl sol).U x * T x * (projImpl sol).R x x'
        = T x * ((projImpl sol).U x * (projImpl sol).R x x') := by ring
      _ = 0 := by rw [h1 x x', mul_zero]
  have h4 : tensorHadamard (projImpl sol).U (projImpl sol).U = (projImpl sol).U := by
    ext x
    rw [tensorHadamard_apply, projImpl_U]
    rcases sol.isCoordProj_P.diag_eq_zero_or_one x with h | h <;> rw [h] <;> ring
  have h5 : T = (projImpl sol).C + (projImpl sol).R *ᵥ (projImpl sol).C := by
    rw [projImpl_C, projImpl_R, Matrix.sub_mulVec, sol.reconstruct, Matrix.mulVec_mulVec,
      hPorth.idem]
    abel
  refine ⟨⟨h1, h2, h3, h4, h5⟩,
    fun x ↦ by rw [projImpl_U]; exact sol.isCoordProj_P.diag_eq_zero_or_one x,
    by rw [projImpl_R]; exact sol.isPartialInjRel_sub, ?_⟩
  intro x x' hx
  rw [projImpl_R] at hx
  rw [projImpl_U]
  have hRP := congrFun (congrFun sol.recon_comp_proj x) x'
  rw [hPdiag, Matrix.mul_diagonal] at hRP
  rcases sol.isCoordProj_P.diag_eq_zero_or_one x' with h0 | h1
  · exfalso
    rw [h0, mul_zero] at hRP
    have hPx : sol.P x x' = 0 := by
      rw [hPdiag, Matrix.diagonal_apply]
      split_ifs with h
      · subst h; exact h0
      · rfl
    rw [Matrix.sub_apply, hRP.symm, hPx, sub_self] at hx
    norm_num at hx
  · exact h1

/-- Converse construction: any `TensorStructure ι` satisfying `ValidTensorStructure T s` comes
from a canonical `ReductionSolution T` via `P = diagonal s.U`, `R = P + s.R`. -/
public def reductionSolutionOfValid {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    {s : TensorStructure ι} (hs : ValidTensorStructure T s) :
    ReductionSolution T where
  R := Matrix.diagonal s.U + s.R
  P := Matrix.diagonal s.U
  isPartialInj_R := by
    constructor
    · intro x x'
      rcases hs.unique_zero_or_one x with h0 | h1
      · have hdx : Matrix.diagonal s.U x x' = 0 := by
          rw [Matrix.diagonal_apply]
          split_ifs with h
          · exact h0
          · rfl
        rw [Matrix.add_apply, hdx, zero_add]
        exact hs.redundancy_partialInj.entry_zero_or_one x x'
      · have hRx : s.R x x' = 0 := by
          have := hs.unique_disjoint_redundancy x x'
          rw [h1, one_mul] at this
          exact this
        rw [Matrix.add_apply, hRx, add_zero, Matrix.diagonal_apply]
        split_ifs with h
        · exact Or.inr h1
        · exact Or.inl rfl
    · intro x
      rcases hs.unique_zero_or_one x with h0 | h1
      · have hrow : ∀ x', (Matrix.diagonal s.U + s.R) x x' = s.R x x' := by
          intro x'
          have hdx : Matrix.diagonal s.U x x' = 0 := by
            rw [Matrix.diagonal_apply]
            split_ifs with h
            · exact h0
            · rfl
          rw [Matrix.add_apply, hdx, zero_add]
        simp_rw [hrow]
        exact hs.redundancy_partialInj.row_sum_le_one x
      · have hrow : ∀ x', (Matrix.diagonal s.U + s.R) x x' = Matrix.diagonal s.U x x' := by
          intro x'
          have hRx : s.R x x' = 0 := by
            have := hs.unique_disjoint_redundancy x x'
            rw [h1, one_mul] at this
            exact this
          rw [Matrix.add_apply, hRx, add_zero]
        simp_rw [hrow]
        exact (isCoordProj_diagonal hs.unique_zero_or_one).isPartialInjRel.row_sum_le_one x
  isCoordProj_P := isCoordProj_diagonal hs.unique_zero_or_one
  reconstruct := by
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec,
      (isCoordProj_diagonal hs.unique_zero_or_one).isOrthogonalProj.idem,
      diagonal_mulVec_eq_tensorHadamard, ← hs.compressed_eq, ← hs.reconstruct]
  proj_comp_recon := by
    ext x x'
    rw [Matrix.mul_add, Matrix.add_apply,
      (isCoordProj_diagonal hs.unique_zero_or_one).isOrthogonalProj.idem,
      Matrix.diagonal_mul, hs.unique_disjoint_redundancy x x', add_zero]
  recon_comp_proj := by
    ext x x'
    rw [Matrix.add_mul, Matrix.add_apply,
      (isCoordProj_diagonal hs.unique_zero_or_one).isOrthogonalProj.idem,
      Matrix.mul_diagonal]
    congr 1
    rcases hs.redundancy_partialInj.entry_zero_or_one x x' with h0 | h1
    · rw [h0, zero_mul]
    · rw [h1, hs.redundancy_target_unique x x' h1, mul_one]

public theorem reductionSolutionOfValid_R {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} {s : TensorStructure ι} (hs : ValidTensorStructure T s) :
    (reductionSolutionOfValid hs).R = Matrix.diagonal s.U + s.R := by rfl

public theorem reductionSolutionOfValid_P {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} {s : TensorStructure ι} (hs : ValidTensorStructure T s) :
    (reductionSolutionOfValid hs).P = Matrix.diagonal s.U := by rfl

/-- Round-trip identity: `projImpl (reductionSolutionOfValid hs) = s`. -/
public theorem projImpl_reductionSolutionOfValid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} {s : TensorStructure ι} (hs : ValidTensorStructure T s) :
    projImpl (reductionSolutionOfValid hs) = s := by
  ext i
  · simp [projImpl_U, reductionSolutionOfValid]
  · simp [projImpl_R, reductionSolutionOfValid]
  · simp [projImpl_C, reductionSolutionOfValid, diagonal_mulVec_eq_tensorHadamard, hs.compressed_eq]

/-- Round-trip identity: reconstructing a `ReductionSolution` from `projImpl sol` recovers
`sol`. -/
public theorem reductionSolutionOfValid_projImpl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} (sol : ReductionSolution T) :
    reductionSolutionOfValid (projImpl_validTensorStructure sol) = sol := by
  ext x y
  · change (Matrix.diagonal (projImpl sol).U + (projImpl sol).R) x y = sol.R x y
    rw [projImpl_U, projImpl_R, ← sol.isCoordProj_P.eq_diagonal_diag]
    simp
  · change Matrix.diagonal (projImpl sol).U x y = sol.P x y
    rw [projImpl_U, ← sol.isCoordProj_P.eq_diagonal_diag]

/-- Tightening any compatible `ReductionSolution T` restricts `P` to the exact support
`forget (P *ᵥ T)` while preserving the compressed tensor `T_C = P *ᵥ T` and yielding a tight
solution (`exactImpl = projImpl`). -/
public noncomputable def ReductionSolution.tighten {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} (sol : ReductionSolution T) : ReductionSolution T :=
  let u := forget (sol.P *ᵥ T)
  let P' := Matrix.diagonal u
  have hu : ∀ i, u i = 0 ∨ u i = 1 := forget_eq_zero_or_one (sol.P *ᵥ T)
  have hsub : IsPartialInjRel (sol.R - sol.P) := sol.isPartialInjRel_sub
  have hRP' : IsPartialInjRel ((sol.R - sol.P) * P') :=
    hsub.comp (isCoordProj_diagonal hu).isPartialInjRel
  have hP'T : P' *ᵥ T = sol.P *ᵥ T := by
    rw [diagonal_mulVec_eq_tensorHadamard]
    have h2 := (rawSolution_props_2_4_5 sol.toRawReductionSolution).1
    rw [exactImpl_C, exactImpl_U] at h2
    exact h2.symm
  have hdisj : ∀ x x', u x * ((sol.R - sol.P) * P') x x' = 0 := by
    intro x x'
    rcases hu x with h0 | h1
    · rw [h0, zero_mul]
    · have hne : (sol.P *ᵥ T) x ≠ 0 := forget_eq_one_iff.mp h1
      have hPdiag1 : sol.P.diag x = 1 := by
        rcases sol.isCoordProj_P.diag_eq_zero_or_one x with h0 | h1'
        · exfalso
          apply hne
          rw [sol.isCoordProj_P.eq_diagonal_diag, Matrix.mulVec_diagonal, h0, zero_mul]
        · exact h1'
      rw [Matrix.mul_diagonal, sol.sub_apply_of_diag_eq_one hPdiag1 x', zero_mul, mul_zero]
  reductionSolutionOfValid (s := ⟨u, (sol.R - sol.P) * P', sol.P *ᵥ T⟩)
    ⟨⟨hdisj,
      hP'T.symm.trans (diagonal_mulVec_eq_tensorHadamard u T),
      fun x x' ↦ by
        dsimp only
        have h2 := hP'T.symm.trans (diagonal_mulVec_eq_tensorHadamard u T)
        rw [h2, tensorHadamard_apply]
        calc
          u x * T x * ((sol.R - sol.P) * P') x x'
            = T x * (u x * ((sol.R - sol.P) * P') x x') := by ring
          _ = 0 := by rw [hdisj x x', mul_zero],
      forget_tensorHadamard_self (sol.P *ᵥ T),
      by
        dsimp only
        rw [← Matrix.mulVec_mulVec, diagonal_mulVec_eq_tensorHadamard,
          tensorHadamard_comm, tensorHadamard_forget]
        have h5 := (rawSolution_props_2_4_5 sol.toRawReductionSolution).2.2
        rw [exactImpl_C, exactImpl_R] at h5
        exact h5⟩,
      hu,
      hRP',
      fun x x' h1 ↦ by
        dsimp only at h1 ⊢
        rw [Matrix.mul_diagonal] at h1
        rcases hu x' with h0 | h1'
        · rw [h0, mul_zero] at h1
          norm_num at h1
        · exact h1'⟩

public theorem ReductionSolution.tighten_P {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} (sol : ReductionSolution T) :
    sol.tighten.P = Matrix.diagonal (forget (sol.P *ᵥ T)) := by rfl

public theorem ReductionSolution.tighten_R {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} (sol : ReductionSolution T) :
    sol.tighten.R =
      Matrix.diagonal (forget (sol.P *ᵥ T)) +
        (sol.R - sol.P) * Matrix.diagonal (forget (sol.P *ᵥ T)) := by rfl

/-- `sol.tighten` is tight: `sol.tighten.P.diag = forget (sol.tighten.P *ᵥ T)`. -/
public theorem ReductionSolution.tighten_isTight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℝ} (sol : ReductionSolution T) :
    sol.tighten.IsTight := by
  rw [ReductionSolution.isTight_iff]
  change (Matrix.diagonal (forget (sol.P *ᵥ T))).diag =
    forget (Matrix.diagonal (forget (sol.P *ᵥ T)) *ᵥ T)
  rw [Matrix.diag_diagonal, diagonal_mulVec_eq_tensorHadamard]
  have h2 := (rawSolution_props_2_4_5 sol.toRawReductionSolution).1
  rw [exactImpl_C, exactImpl_U] at h2
  rw [← h2]

end PropositionProperties

end Papers.arxiv_2211_10482
