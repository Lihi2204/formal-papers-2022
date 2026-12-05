module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00495.JacobiProcess

import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Section 6 Simulation Experiment: Shared Initial GSVs and Divergent Finite Free Evolution

This module formalizes the concrete matrix construction and main theoretical conclusion of
Section 6 (`\label{sec:simulation}`, `main.super.tex` lines 1868--1989 and 2033--2035) of
Adam W. Marcus, *Finite Free Point Processes* (`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Experimental matrix construction (`simD1`, `simD2Param`, `simD2`, `simH`, `simK`, `simF1`,
   `simF2Param`, `simF2`, `simAParam`, `simBParam`, `simA`, `simB`)**:
   dimensions $(k, n_1, n_2) = (4, 5, 10)$, row-zero-padded matrices $F_1 \in \mathcal{M}_{5, 4}$
   and $F_2 \in \mathcal{M}_{10, 4}$, right-multipliers $H = \mathrm{diag}(1, 1, 1, 500)$ and
   $K = \mathrm{diag}(500, 1, 1, 1)$, and Frobenius normalizations $\delta, \epsilon > 0$ ensuring
   $\mathrm{Tr}(A^{\mathsf{T}} A) = \mathrm{Tr}(B^{\mathsf{T}} B) = 1$
   (`trace_transpose_mul_self_simA`, `trace_transpose_mul_self_simB`).
2. **Identical initial squared generalized singular values (`detSubCharPoly_gsvdMatrix_simAParam`,
   `detSubCharPoly_gsvdMatrix_simA_eq_simB`, `detSubCharPoly_gsvdMatrix_sim_three`,
   `counterexample_sim_initial_gsv_printed`)**:
   for every $d_2 \in \mathbb{R}$, $A$ and $B$ have the exact same initial GSVD characteristic
   polynomial $\prod_{l} (x - c_l^2)$. For the printed $D_2 = 10 I_4$, the squared GSVs are
   $(1/26, 1/26, 1/5, 1/5)$, whereas $D_2 = 3 I_4$ yields the displayed tuple
   $(4/13, 4/13, 25/34, 25/34)$ (`main.super.tex` line 1946).
3. **Divergence of evolved expected GSVD polynomials (`evolvedGSVDPoly`,
   `evolvedGSVDPoly_simA_not_smul_simB`, `evolvedGSVDPoly_simA_ne_simB`)**:
   despite starting with identical generalized singular values and unit Frobenius norm, for every
   variance parameter $\theta > 0$ the evolved expected GSVD polynomials
   $\tilde{p}_A(0, w - 1, w, \theta)$ and $\tilde{p}_B(0, w - 1, w, \theta)$ satisfy
   $\tilde{p}_A(0) \tilde{p}_B(1) > \tilde{p}_B(0) \tilde{p}_A(1)$ and hence are not scalar
   multiples of each other (in particular, they cannot share the same multiset of roots).

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`),
Section 6:
- Section 6.1 (`\label{sec:exp_setup}`, lines 1868--1989): `simD1`, `simD2`, `simH`, `simK`,
  `simF1`, `simF2`, `simA`, `simB`, `trace_transpose_mul_self_simA`,
  `trace_transpose_mul_self_simB`, `detSubCharPoly_gsvdMatrix_simA_eq_simB`,
  `detSubCharPoly_gsvdMatrix_sim_three`, `counterexample_sim_initial_gsv_printed`,
  `evolvedGSVDPoly`.
- Section 6.2 (`\label{sec:exp_results}`, lines 2033--2035): `evolvedGSVDPoly_simA_cross_gt`,
  `evolvedGSVDPoly_simA_not_smul_simB`, `evolvedGSVDPoly_simA_ne_simB`.

## Formalization Notes

- **Section 6.1, initial squared GSV tuple (`arXiv:2205.00495v1`, `main.super.tex` lines 1889 and
  1946)**: line 1889 prints $D_2 = \mathrm{diag}(10, 10, 10, 10)$ while line 1946 states the
  resulting squared GSVs are $(4/13, 4/13, 25/34, 25/34)$. For $D_2 = 10 I_4$,
  $2^2 / (2^2 + 10^2) = 1/26$ and $5^2 / (5^2 + 10^2) = 1/5$
  (`counterexample_sim_initial_gsv_printed`), whereas $D_2 = 3 I_4$ produces
  $(4/13, 4/13, 25/34, 25/34)$ (`detSubCharPoly_gsvdMatrix_sim_three`). Also line 1962 prints
  $B^i \leftarrow A^{i-1} + Z_i$ for the recurrence $B^i \leftarrow B^{i-1} + Z_i$.
-/

public section

namespace Papers.arxiv_2205_00495

open scoped Matrix MatrixOrder Nat Polynomial

/-! ### 1. Experimental Matrix Definitions and Frobenius Normalization -/

section ExperimentMatrices

/-- Diagonal matrix $D_1 = \mathrm{diag}(2, 2, 5, 5) \in \mathcal{M}_{4, 4}(\mathbb{R})$. -/
def simD1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![2, 2, 5, 5]

/-- Parametric diagonal matrix $D_2(d_2) = d_2 I_4 \in \mathcal{M}_{4, 4}(\mathbb{R})$. -/
def simD2Param (d₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![d₂, d₂, d₂, d₂]

/-- Diagonal matrix $D_2 = \mathrm{diag}(10, 10, 10, 10) \in \mathcal{M}_{4, 4}(\mathbb{R})$. -/
def simD2 : Matrix (Fin 4) (Fin 4) ℝ :=
  simD2Param 10

/-- Right-multiplier $H = \mathrm{diag}(1, 1, 1, 500) \in \mathcal{M}_{4, 4}(\mathbb{R})$. -/
def simH : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, 1, 500]

/-- Right-multiplier $K = \mathrm{diag}(500, 1, 1, 1) \in \mathcal{M}_{4, 4}(\mathbb{R})$. -/
def simK : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![500, 1, 1, 1]

/-- $5 \times 4$ matrix $F_1$ formed by appending $5 - 4 = 1$ zero row to $D_1$. -/
def simF1 : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 < 4 then simD1 ⟨i.1, h⟩ j else 0

/-- $10 \times 4$ matrix $F_2(d_2)$ formed by appending $10 - 4 = 6$ zero rows to $D_2(d_2)$. -/
def simF2Param (d₂ : ℝ) : Matrix (Fin 10) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 < 4 then simD2Param d₂ ⟨i.1, h⟩ j else 0

/-- $10 \times 4$ matrix $F_2 = F_2(10)$ specialized at $d_2 = 10$. -/
def simF2 : Matrix (Fin 10) (Fin 4) ℝ :=
  simF2Param 10

/-- Unnormalized squared Frobenius norm $\mathrm{Tr}((F_1 H)^{\mathsf{T}}(F_1 H) +
(F_2(d_2) H)^{\mathsf{T}}(F_2(d_2) H))$ of the unscaled $A$-stack. -/
def simTraceAParam (d₂ : ℝ) : ℝ :=
  2 * (4 + d₂ ^ 2) + (1 + 500 ^ 2) * (25 + d₂ ^ 2)

/-- Unnormalized squared Frobenius norm $\mathrm{Tr}((F_1 K)^{\mathsf{T}}(F_1 K) +
(F_2(d_2) K)^{\mathsf{T}}(F_2(d_2) K))$ of the unscaled $B$-stack. -/
def simTraceBParam (d₂ : ℝ) : ℝ :=
  (500 ^ 2 + 1) * (4 + d₂ ^ 2) + 2 * (25 + d₂ ^ 2)

/-- Positive scaling constant $\delta(d_2) > 0$ normalizing $\mathrm{Tr}(A^{\mathsf{T}} A) = 1$. -/
noncomputable def simDeltaParam (d₂ : ℝ) : ℝ :=
  (Real.sqrt (simTraceAParam d₂))⁻¹

/-- Positive scaling constant $\epsilon(d_2) > 0$ normalizing
$\mathrm{Tr}(B^{\mathsf{T}} B) = 1$. -/
noncomputable def simEpsilonParam (d₂ : ℝ) : ℝ :=
  (Real.sqrt (simTraceBParam d₂))⁻¹

/-- Scaling constant $\delta$ for $D_2 = 10 I_4$. -/
noncomputable def simDelta : ℝ :=
  simDeltaParam 10

/-- Scaling constant $\epsilon$ for $D_2 = 10 I_4$. -/
noncomputable def simEpsilon : ℝ :=
  simEpsilonParam 10

/-- Upper $5 \times 4$ block $A_1(d_2) = \delta(d_2) F_1 H$. -/
noncomputable def simA1Param (d₂ : ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  simDeltaParam d₂ • (simF1 * simH)

/-- Lower $10 \times 4$ block $A_2(d_2) = \delta(d_2) F_2(d_2) H$. -/
noncomputable def simA2Param (d₂ : ℝ) : Matrix (Fin 10) (Fin 4) ℝ :=
  simDeltaParam d₂ • (simF2Param d₂ * simH)

/-- Stacked $(5 + 10) \times 4$ matrix $A(d_2) = [A_1(d_2); A_2(d_2)]$. -/
noncomputable def simAParam (d₂ : ℝ) : Matrix (Fin (5 + 10)) (Fin 4) ℝ :=
  Matrix.stackRows (simA1Param d₂) (simA2Param d₂)

/-- Upper $5 \times 4$ block $B_1(d_2) = \epsilon(d_2) F_1 K$. -/
noncomputable def simB1Param (d₂ : ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  simEpsilonParam d₂ • (simF1 * simK)

/-- Lower $10 \times 4$ block $B_2(d_2) = \epsilon(d_2) F_2(d_2) K$. -/
noncomputable def simB2Param (d₂ : ℝ) : Matrix (Fin 10) (Fin 4) ℝ :=
  simEpsilonParam d₂ • (simF2Param d₂ * simK)

/-- Stacked $(5 + 10) \times 4$ matrix $B(d_2) = [B_1(d_2); B_2(d_2)]$. -/
noncomputable def simBParam (d₂ : ℝ) : Matrix (Fin (5 + 10)) (Fin 4) ℝ :=
  Matrix.stackRows (simB1Param d₂) (simB2Param d₂)

/-- Upper $5 \times 4$ block $A_1 = A_1(10)$ specialized at $d_2 = 10$. -/
noncomputable abbrev simA1 : Matrix (Fin 5) (Fin 4) ℝ :=
  simA1Param 10

/-- Lower $10 \times 4$ block $A_2 = A_2(10)$ specialized at $d_2 = 10$. -/
noncomputable abbrev simA2 : Matrix (Fin 10) (Fin 4) ℝ :=
  simA2Param 10

/-- Stacked $(5 + 10) \times 4$ matrix $A = A(10)$ specialized at $d_2 = 10$. -/
noncomputable abbrev simA : Matrix (Fin (5 + 10)) (Fin 4) ℝ :=
  simAParam 10

/-- Upper $5 \times 4$ block $B_1 = B_1(10)$ specialized at $d_2 = 10$. -/
noncomputable abbrev simB1 : Matrix (Fin 5) (Fin 4) ℝ :=
  simB1Param 10

/-- Lower $10 \times 4$ block $B_2 = B_2(10)$ specialized at $d_2 = 10$. -/
noncomputable abbrev simB2 : Matrix (Fin 10) (Fin 4) ℝ :=
  simB2Param 10

/-- Stacked $(5 + 10) \times 4$ matrix $B = B(10)$ specialized at $d_2 = 10$. -/
noncomputable abbrev simB : Matrix (Fin (5 + 10)) (Fin 4) ℝ :=
  simBParam 10

private theorem simTraceAParam_pos (d₂ : ℝ) : 0 < simTraceAParam d₂ := by
  dsimp [simTraceAParam]; positivity

private theorem simTraceBParam_pos (d₂ : ℝ) : 0 < simTraceBParam d₂ := by
  dsimp [simTraceBParam]; positivity

private theorem simF1_transpose_mul_self :
    simF1ᵀ * simF1 = Matrix.diagonal ![4, 4, 25, 25] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [simF1, simD1, Matrix.mul_apply, Fin.sum_univ_five]

private theorem simF2Param_transpose_mul_self (d₂ : ℝ) :
    (simF2Param d₂)ᵀ * simF2Param d₂ = Matrix.diagonal ![d₂ ^ 2, d₂ ^ 2, d₂ ^ 2, d₂ ^ 2] := by
  ext i j
  rw [Matrix.mul_apply]
  have hsub : (∑ l : Fin 10, (simF2Param d₂)ᵀ i l * simF2Param d₂ l j) =
      ∑ l ∈ ({0, 1, 2, 3} : Finset (Fin 10)),
        (simF2Param d₂)ᵀ i l * simF2Param d₂ l j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hnot ↦ ?_
    have hl4 : ¬ l.1 < 4 := by
      fin_cases l <;> simp_all
    simp [simF2Param, hl4]
  rw [hsub]
  fin_cases i <;> fin_cases j <;>
    simp [simF2Param, simD2Param, sq]

private theorem simA1Param_gram (d₂ : ℝ) :
    (simA1Param d₂)ᵀ * simA1Param d₂ =
      (simTraceAParam d₂)⁻¹ • Matrix.diagonal ![4, 4, 25, 25 * 500 ^ 2] := by
  have hsq : (simDeltaParam d₂) ^ 2 = (simTraceAParam d₂)⁻¹ := by
    dsimp [simDeltaParam]
    rw [inv_pow, Real.sq_sqrt (simTraceAParam_pos d₂).le]
  have hprod : (simF1 * simH)ᵀ * (simF1 * simH) =
      Matrix.diagonal ![4, 4, 25, 25 * 500 ^ 2] := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc simF1ᵀ simF1 simH,
      simF1_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [simH, Matrix.mul_apply, Fin.sum_univ_four]
  rw [simA1Param, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, hsq, hprod]

private theorem simA2Param_gram (d₂ : ℝ) :
    (simA2Param d₂)ᵀ * simA2Param d₂ =
      (simTraceAParam d₂)⁻¹ •
        Matrix.diagonal ![d₂ ^ 2, d₂ ^ 2, d₂ ^ 2, d₂ ^ 2 * 500 ^ 2] := by
  have hsq : (simDeltaParam d₂) ^ 2 = (simTraceAParam d₂)⁻¹ := by
    dsimp [simDeltaParam]
    rw [inv_pow, Real.sq_sqrt (simTraceAParam_pos d₂).le]
  have hprod : (simF2Param d₂ * simH)ᵀ * (simF2Param d₂ * simH) =
      Matrix.diagonal ![d₂ ^ 2, d₂ ^ 2, d₂ ^ 2, d₂ ^ 2 * 500 ^ 2] := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (simF2Param d₂)ᵀ (simF2Param d₂) simH,
      simF2Param_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [simH, Matrix.mul_apply, Fin.sum_univ_four]; ring
  rw [simA2Param, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, hsq, hprod]

private theorem simB1Param_gram (d₂ : ℝ) :
    (simB1Param d₂)ᵀ * simB1Param d₂ =
      (simTraceBParam d₂)⁻¹ • Matrix.diagonal ![4 * 500 ^ 2, 4, 25, 25] := by
  have hsq : (simEpsilonParam d₂) ^ 2 = (simTraceBParam d₂)⁻¹ := by
    dsimp [simEpsilonParam]
    rw [inv_pow, Real.sq_sqrt (simTraceBParam_pos d₂).le]
  have hprod : (simF1 * simK)ᵀ * (simF1 * simK) =
      Matrix.diagonal ![4 * 500 ^ 2, 4, 25, 25] := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc simF1ᵀ simF1 simK,
      simF1_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [simK, Matrix.mul_apply, Fin.sum_univ_four]
  rw [simB1Param, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, hsq, hprod]

private theorem simB2Param_gram (d₂ : ℝ) :
    (simB2Param d₂)ᵀ * simB2Param d₂ =
      (simTraceBParam d₂)⁻¹ •
        Matrix.diagonal ![d₂ ^ 2 * 500 ^ 2, d₂ ^ 2, d₂ ^ 2, d₂ ^ 2] := by
  have hsq : (simEpsilonParam d₂) ^ 2 = (simTraceBParam d₂)⁻¹ := by
    dsimp [simEpsilonParam]
    rw [inv_pow, Real.sq_sqrt (simTraceBParam_pos d₂).le]
  have hprod : (simF2Param d₂ * simK)ᵀ * (simF2Param d₂ * simK) =
      Matrix.diagonal ![d₂ ^ 2 * 500 ^ 2, d₂ ^ 2, d₂ ^ 2, d₂ ^ 2] := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (simF2Param d₂)ᵀ (simF2Param d₂) simK,
      simF2Param_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [simK, Matrix.mul_apply, Fin.sum_univ_four]; ring
  rw [simB2Param, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, hsq, hprod]

/-- Unit squared Frobenius norm $\mathrm{Tr}(A(d_2)^{\mathsf{T}} A(d_2)) = 1$ for all
$d_2 \in \mathbb{R}$. -/
theorem trace_transpose_mul_self_simAParam (d₂ : ℝ) :
    ((simAParam d₂)ᵀ * simAParam d₂).trace = 1 := by
  rw [simAParam, Matrix.transpose_stackRows_mul_stackRows, simA1Param_gram, simA2Param_gram,
    ← smul_add, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_four, Fin.sum_univ_four]
  have hne : simTraceAParam d₂ ≠ 0 := (simTraceAParam_pos d₂).ne'
  dsimp [simTraceAParam] at hne ⊢
  field_simp [hne]
  ring

/-- Unit squared Frobenius norm $\mathrm{Tr}(B(d_2)^{\mathsf{T}} B(d_2)) = 1$ for all
$d_2 \in \mathbb{R}$. -/
theorem trace_transpose_mul_self_simBParam (d₂ : ℝ) :
    ((simBParam d₂)ᵀ * simBParam d₂).trace = 1 := by
  rw [simBParam, Matrix.transpose_stackRows_mul_stackRows, simB1Param_gram, simB2Param_gram,
    ← smul_add, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_four, Fin.sum_univ_four]
  have hne : simTraceBParam d₂ ≠ 0 := (simTraceBParam_pos d₂).ne'
  dsimp [simTraceBParam] at hne ⊢
  field_simp [hne]
  ring

/-- Unit squared Frobenius norm $\mathrm{Tr}(A^{\mathsf{T}} A) = 1$ for $A = A(10)$. -/
theorem trace_transpose_mul_self_simA : (simAᵀ * simA).trace = 1 :=
  trace_transpose_mul_self_simAParam 10

/-- Unit squared Frobenius norm $\mathrm{Tr}(B^{\mathsf{T}} B) = 1$ for $B = B(10)$. -/
theorem trace_transpose_mul_self_simB : (simBᵀ * simB).trace = 1 :=
  trace_transpose_mul_self_simBParam 10

end ExperimentMatrices

/-! ### 2. Shared Initial Generalized Singular Values and Errata Characterization -/

section SharedInitialGSVs

private theorem posDef_diagonal_of_pos {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal w).PosDef :=
  Matrix.PosDef.diagonal hw

private theorem detSubCharPoly_gsvdMatrix_of_gram_diag {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ}
    {u v : Fin k → ℝ}
    (hu : M₁ᵀ * M₁ = Matrix.diagonal u) (hv : M₂ᵀ * M₂ = Matrix.diagonal v)
    (huv : ∀ j, 0 < u j + v j) :
    detSubCharPoly (gsvdMatrix M₁ M₂) = nodalPoly (fun j ↦ u j / (u j + v j)) := by
  have hsum : M₁ᵀ * M₁ + M₂ᵀ * M₂ = Matrix.diagonal (fun j ↦ u j + v j) := by
    rw [hu, hv]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hpos : (M₁ᵀ * M₁ + M₂ᵀ * M₂).PosDef := hsum ▸ posDef_diagonal_of_pos huv
  apply Polynomial.funext; intro x
  rw [eval_detSubCharPoly_gsvdMatrix hpos x, eval_nodalPoly, hsum, hu]
  have hpen : x • Matrix.diagonal (fun j ↦ u j + v j) - Matrix.diagonal u =
      Matrix.diagonal (fun j ↦ x * (u j + v j) - u j) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hpen, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod_ne : (∏ i : Fin k, (u i + v i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (huv i).ne'
  have hfac : (∏ i : Fin k, (x * (u i + v i) - u i)) =
      (∏ i : Fin k, (u i + v i)) * ∏ i : Fin k, (x - u i / (u i + v i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : u i + v i ≠ 0 := (huv i).ne'
    field_simp [hi]
  rw [hfac, inv_mul_cancel_left₀ hprod_ne]

/-- Exact GSVD characteristic polynomial of $A(d_2)$ for all $d_2 \in \mathbb{R}$: its roots are
$\bigl(\frac{4}{4 + d_2^2}, \frac{4}{4 + d_2^2}, \frac{25}{25 + d_2^2},
\frac{25}{25 + d_2^2}\bigr)$. -/
theorem detSubCharPoly_gsvdMatrix_simAParam (d₂ : ℝ) :
    detSubCharPoly (gsvdMatrix (simA1Param d₂) (simA2Param d₂)) =
      nodalPoly ![4 / (4 + d₂ ^ 2), 4 / (4 + d₂ ^ 2),
        25 / (25 + d₂ ^ 2), 25 / (25 + d₂ ^ 2)] := by
  let s := (simTraceAParam d₂)⁻¹
  have hs : 0 < s := inv_pos.mpr (simTraceAParam_pos d₂)
  let u : Fin 4 → ℝ := fun j ↦ s * ![4, 4, 25, 25 * 500 ^ 2] j
  let v : Fin 4 → ℝ := fun j ↦ s * ![d₂ ^ 2, d₂ ^ 2, d₂ ^ 2, d₂ ^ 2 * 500 ^ 2] j
  have hu : (simA1Param d₂)ᵀ * simA1Param d₂ = Matrix.diagonal u := by
    rw [simA1Param_gram]; ext i j; by_cases hij : i = j <;> simp [hij, u, s]
  have hv : (simA2Param d₂)ᵀ * simA2Param d₂ = Matrix.diagonal v := by
    rw [simA2Param_gram]; ext i j; by_cases hij : i = j <;> simp [hij, v, s]
  have huv : ∀ j : Fin 4, 0 < u j + v j := fun j ↦ by
    fin_cases j <;> dsimp [u, v] <;> nlinarith [sq_nonneg d₂]
  rw [detSubCharPoly_gsvdMatrix_of_gram_diag hu hv huv]
  congr 1; ext j
  have hs_ne : s ≠ 0 := hs.ne'
  fin_cases j <;> dsimp [u, v] <;>
    field_simp [hs_ne, show (4 : ℝ) + d₂ ^ 2 ≠ 0 by positivity,
      show (25 : ℝ) + d₂ ^ 2 ≠ 0 by positivity]

/-- Exact GSVD characteristic polynomial of $B(d_2)$ for all $d_2 \in \mathbb{R}$, coinciding with
that of $A(d_2)$. -/
theorem detSubCharPoly_gsvdMatrix_simBParam (d₂ : ℝ) :
    detSubCharPoly (gsvdMatrix (simB1Param d₂) (simB2Param d₂)) =
      nodalPoly ![4 / (4 + d₂ ^ 2), 4 / (4 + d₂ ^ 2),
        25 / (25 + d₂ ^ 2), 25 / (25 + d₂ ^ 2)] := by
  let s := (simTraceBParam d₂)⁻¹
  have hs : 0 < s := inv_pos.mpr (simTraceBParam_pos d₂)
  let u : Fin 4 → ℝ := fun j ↦ s * ![4 * 500 ^ 2, 4, 25, 25] j
  let v : Fin 4 → ℝ := fun j ↦ s * ![d₂ ^ 2 * 500 ^ 2, d₂ ^ 2, d₂ ^ 2, d₂ ^ 2] j
  have hu : (simB1Param d₂)ᵀ * simB1Param d₂ = Matrix.diagonal u := by
    rw [simB1Param_gram]; ext i j; by_cases hij : i = j <;> simp [hij, u, s]
  have hv : (simB2Param d₂)ᵀ * simB2Param d₂ = Matrix.diagonal v := by
    rw [simB2Param_gram]; ext i j; by_cases hij : i = j <;> simp [hij, v, s]
  have huv : ∀ j : Fin 4, 0 < u j + v j := fun j ↦ by
    fin_cases j <;> dsimp [u, v] <;> nlinarith [sq_nonneg d₂]
  rw [detSubCharPoly_gsvdMatrix_of_gram_diag hu hv huv]
  congr 1; ext j
  have hs_ne : s ≠ 0 := hs.ne'
  fin_cases j <;> dsimp [u, v] <;>
    field_simp [hs_ne, show (4 : ℝ) + d₂ ^ 2 ≠ 0 by positivity,
      show (25 : ℝ) + d₂ ^ 2 ≠ 0 by positivity]

/-- For the printed matrices $A$ and $B$ ($D_2 = 10 I_4$), $A$ and $B$ share the exact same
initial squared GSV polynomial $\prod_l (x - c_l^2)$ with squared GSVs
$(1/26, 1/26, 1/5, 1/5)$. -/
theorem detSubCharPoly_gsvdMatrix_simA_eq_simB :
    detSubCharPoly (gsvdMatrix simA1 simA2) = detSubCharPoly (gsvdMatrix simB1 simB2) ∧
      detSubCharPoly (gsvdMatrix simA1 simA2) =
        nodalPoly ![1 / 26, 1 / 26, 1 / 5, 1 / 5] := by
  have hA := detSubCharPoly_gsvdMatrix_simAParam 10
  have hB := detSubCharPoly_gsvdMatrix_simBParam 10
  have hvec : (![4 / (4 + (10 : ℝ) ^ 2), 4 / (4 + (10 : ℝ) ^ 2),
      25 / (25 + (10 : ℝ) ^ 2), 25 / (25 + (10 : ℝ) ^ 2)] : Fin 4 → ℝ) =
      ![1 / 26, 1 / 26, 1 / 5, 1 / 5] := by
    ext j; fin_cases j <;> norm_num
  exact ⟨hA.trans hB.symm, hA.trans (congrArg nodalPoly hvec)⟩

/-- With $D_2 = 3 I_4$ (`d₂ = 3`), $A(3)$ and $B(3)$ have initial squared GSVs
$(4/13, 4/13, 25/34, 25/34)$. -/
theorem detSubCharPoly_gsvdMatrix_sim_three :
    detSubCharPoly (gsvdMatrix (simA1Param 3) (simA2Param 3)) =
        nodalPoly ![4 / 13, 4 / 13, 25 / 34, 25 / 34] ∧
      detSubCharPoly (gsvdMatrix (simB1Param 3) (simB2Param 3)) =
        nodalPoly ![4 / 13, 4 / 13, 25 / 34, 25 / 34] := by
  have hvec : (![4 / (4 + (3 : ℝ) ^ 2), 4 / (4 + (3 : ℝ) ^ 2),
      25 / (25 + (3 : ℝ) ^ 2), 25 / (25 + (3 : ℝ) ^ 2)] : Fin 4 → ℝ) =
      ![4 / 13, 4 / 13, 25 / 34, 25 / 34] := by
    ext j; fin_cases j <;> norm_num
  exact ⟨(detSubCharPoly_gsvdMatrix_simAParam 3).trans (congrArg nodalPoly hvec),
    (detSubCharPoly_gsvdMatrix_simBParam 3).trans (congrArg nodalPoly hvec)⟩

/-- For $D_2 = 10 I_4$, the GSVD characteristic polynomial of $(A_1, A_2)$ differs from the nodal
polynomial at $(4/13, 4/13, 25/34, 25/34)$. -/
theorem counterexample_sim_initial_gsv_printed :
    detSubCharPoly (gsvdMatrix simA1 simA2) ≠
      nodalPoly ![4 / 13, 4 / 13, 25 / 34, 25 / 34] := by
  intro heq
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval (4 / 13))
    (detSubCharPoly_gsvdMatrix_simA_eq_simB.2.symm.trans heq)
  simp only [eval_nodalPoly, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hev
  norm_num at hev

end SharedInitialGSVs

/-! ### 3. Divergence of Evolved Expected GSVD Polynomials for All $\theta > 0$ -/

section EvolvedDivergence

/-- Univariate evolved GSVD polynomial $\tilde{p}_{M_1, M_2}(0, w - 1, w, \theta) \in
\mathbb{R}[w]$ obtained by applying `qThetaOper` to `genCharPoly M₁ M₂` and specializing to
$(0, w - 1, w)$. -/
noncomputable def evolvedGSVDPoly {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) (θ : ℝ) : ℝ[X] :=
  MvPolynomial.aeval ![0, Polynomial.X - 1, Polynomial.X]
    (qThetaOper n₁ n₂ θ (genCharPoly M₁ M₂))

/-- Definitional unfolding of `evolvedGSVDPoly`. -/
theorem evolvedGSVDPoly_def {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) (θ : ℝ) :
    evolvedGSVDPoly M₁ M₂ θ =
      MvPolynomial.aeval ![0, Polynomial.X - 1, Polynomial.X]
        (qThetaOper n₁ n₂ θ (genCharPoly M₁ M₂)) := by rfl

private theorem eval_aeval_fin3 {w : Fin 3 → ℝ[X]} (P : MvPolynomial (Fin 3) ℝ) (t : ℝ) :
    (MvPolynomial.aeval w P).eval t =
      MvPolynomial.eval (fun i ↦ (w i).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

/-- Pointwise evaluation of `evolvedGSVDPoly M₁ M₂ θ` at `w : ℝ` equals
`MvPolynomial.eval ![0, w - 1, w] (qThetaOper n₁ n₂ θ (genCharPoly M₁ M₂))`. -/
@[simp, grind =]
theorem eval_evolvedGSVDPoly {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) (θ w : ℝ) :
    (evolvedGSVDPoly M₁ M₂ θ).eval w =
      MvPolynomial.eval ![0, w - 1, w] (qThetaOper n₁ n₂ θ (genCharPoly M₁ M₂)) := by
  have hv : (fun i : Fin 3 ↦ (![0, Polynomial.X - 1, Polynomial.X] i).eval w) =
      ![0, w - 1, w] := by
    ext i; fin_cases i <;> simp
  rw [evolvedGSVDPoly_def, eval_aeval_fin3, hv]

private theorem eval_zero_neg_one_zero_qThetaOper_homogeneous {n₁ n₂ k : ℕ} (hk : k ≤ n₁)
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous k) (θ : ℝ) :
    MvPolynomial.eval ![0, -1, 0] (qThetaOper n₁ n₂ θ p) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (((n₁ - (k - i)).choose i : ℝ) * (i ! : ℝ)) *
          (MvPolynomial.aeval ![Polynomial.X, -1, 0] p).coeff i * θ ^ i := by
  classical
  let ψ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ[X] :=
    MvPolynomial.aeval ![Polynomial.X, (-1 : ℝ[X]), 0]
  let L₁ : MvPolynomial (Fin 3) ℝ → ℝ :=
    fun q ↦ MvPolynomial.eval ![0, -1, 0] (qThetaOper n₁ n₂ θ q)
  let L₂ : MvPolynomial (Fin 3) ℝ → ℝ := fun q ↦
    ∑ i ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ i * (((n₁ - (k - i)).choose i : ℝ) * (i ! : ℝ)) * (ψ q).coeff i * θ ^ i
  have hsum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  have hL₁_sum : L₁ p = ∑ d ∈ p.support, L₁ (MvPolynomial.monomial d (p.coeff d)) := by
    dsimp [L₁]; conv_lhs => rw [hsum, map_sum, map_sum]
  have hL₂_sum : L₂ p = ∑ d ∈ p.support, L₂ (MvPolynomial.monomial d (p.coeff d)) := by
    dsimp [L₂]
    have hcoeff : ∀ i, (ψ p).coeff i =
        ∑ d ∈ p.support, (ψ (MvPolynomial.monomial d (p.coeff d))).coeff i := fun i ↦ by
      conv_lhs => rw [hsum, map_sum ψ, Polynomial.finsetSum_coeff]
    simp_rw [hcoeff, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  change L₁ p = L₂ p
  rw [hL₁_sum, hL₂_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hw := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hw
  have hdeg : d 0 + d 1 + d 2 = k := by simpa [Fin.sum_univ_three] using hw
  set c := p.coeff d
  have hd_eq : MvPolynomial.monomial d c = MvPolynomial.monomial (fin3Exp (d 0) (d 1) (d 2)) c :=
    congrArg (fun e ↦ MvPolynomial.monomial e c) (eq_fin3Exp d)
  rw [hd_eq]
  generalize d 0 = i₀, d 1 = j₀, d 2 = m₀ at hdeg ⊢
  dsimp [L₁, L₂, ψ]
  rw [qThetaOper_monomial_fin3Exp_eq_sum, map_sum]
  simp_rw [map_sum]
  have haeval : MvPolynomial.aeval ![Polynomial.X, (-1 : ℝ[X]), 0]
      (MvPolynomial.monomial (fin3Exp i₀ j₀ m₀) c) =
      if m₀ = 0 then Polynomial.C (c * (-1 : ℝ) ^ j₀) * Polynomial.X ^ i₀ else 0 := by
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    have h2 : (![Polynomial.X, (-1 : ℝ[X]), 0] : Fin 3 → ℝ[X]) 2 = 0 := rfl
    simp only [fin3Exp_apply_zero, fin3Exp_apply_one, fin3Exp_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, h2]
    split_ifs with hm0
    · subst hm0
      have hm1 : (-1 : ℝ[X]) ^ j₀ = Polynomial.C ((-1 : ℝ) ^ j₀) := by
        rw [← Polynomial.C_1, ← map_neg, ← map_pow]
      rw [pow_zero, mul_one, hm1, mul_comm (Polynomial.X ^ i₀), ← mul_assoc, ← map_mul]
    · rw [zero_pow hm0, mul_zero, mul_zero]
  rw [haeval]
  split_ifs with hm0
  · subst hm0
    have hj₀ : j₀ = k - i₀ := by omega
    have hi₀_le : i₀ ≤ n₁ - j₀ := by omega
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single i₀]
        · rw [Nat.add_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
            Nat.descFactorial_self, MvPolynomial.eval_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          have hv2 : (![(0 : ℝ), -1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
          simp only [fin3Exp_apply_zero, fin3Exp_apply_one, fin3Exp_apply_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, hv2, pow_zero, one_mul, mul_one,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, hj₀]
          have hsign : (-1 : ℝ) ^ (k - i₀ + i₀) = (-1 : ℝ) ^ i₀ * (-1 : ℝ) ^ (k - i₀) := by
            rw [← pow_add, add_comm]
          rw [hsign]; ring
        · intro i _ hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero, mul_zero,
            zero_mul]
        · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
      · intro r₂ _ hr₂
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three]
        have hv2 : (![(0 : ℝ), -1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
        simp [fin3Exp_apply_two, hv2, zero_pow hr₂]
      · simp
    · intro r₁ _ hr₁
      refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
      rcases eq_or_ne r₂ 0 with rfl | hr₂
      · rw [Nat.add_zero]
        rcases lt_or_gt_of_ne hr₁ with hlt | hgt
        · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three]
          simp [fin3Exp_apply_zero, zero_pow (by omega : i₀ - r₁ ≠ 0)]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, mul_zero,
            MvPolynomial.monomial_zero, map_zero]
      · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three]
        have hv2 : (![(0 : ℝ), -1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
        simp [fin3Exp_apply_two, hv2, hr₂]
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
  · simp only [Polynomial.coeff_zero, mul_zero, zero_mul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three]
    have hv2 : (![(0 : ℝ), -1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    simp [fin3Exp_apply_two, hv2, zero_pow (by omega : m₀ + r₂ ≠ 0)]

private theorem eval_zero_zero_one_qThetaOper_homogeneous {n₁ n₂ k : ℕ} (hk : k ≤ n₂)
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous k) (θ : ℝ) :
    MvPolynomial.eval ![0, 0, 1] (qThetaOper n₁ n₂ θ p) =
      ∑ i ∈ Finset.range (k + 1),
        (((n₂ - (k - i)).choose i : ℝ) * (i ! : ℝ)) *
          (MvPolynomial.aeval ![Polynomial.X, 0, 1] p).coeff i * θ ^ i := by
  classical
  let ψ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ[X] :=
    MvPolynomial.aeval ![Polynomial.X, (0 : ℝ[X]), 1]
  let L₁ : MvPolynomial (Fin 3) ℝ → ℝ :=
    fun q ↦ MvPolynomial.eval ![0, 0, 1] (qThetaOper n₁ n₂ θ q)
  let L₂ : MvPolynomial (Fin 3) ℝ → ℝ := fun q ↦
    ∑ i ∈ Finset.range (k + 1),
      (((n₂ - (k - i)).choose i : ℝ) * (i ! : ℝ)) * (ψ q).coeff i * θ ^ i
  have hsum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  have hL₁_sum : L₁ p = ∑ d ∈ p.support, L₁ (MvPolynomial.monomial d (p.coeff d)) := by
    dsimp [L₁]; conv_lhs => rw [hsum, map_sum, map_sum]
  have hL₂_sum : L₂ p = ∑ d ∈ p.support, L₂ (MvPolynomial.monomial d (p.coeff d)) := by
    dsimp [L₂]
    have hcoeff : ∀ i, (ψ p).coeff i =
        ∑ d ∈ p.support, (ψ (MvPolynomial.monomial d (p.coeff d))).coeff i := fun i ↦ by
      conv_lhs => rw [hsum, map_sum ψ, Polynomial.finsetSum_coeff]
    simp_rw [hcoeff, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  change L₁ p = L₂ p
  rw [hL₁_sum, hL₂_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hw := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hw
  have hdeg : d 0 + d 1 + d 2 = k := by simpa [Fin.sum_univ_three] using hw
  set c := p.coeff d
  have hd_eq : MvPolynomial.monomial d c = MvPolynomial.monomial (fin3Exp (d 0) (d 1) (d 2)) c :=
    congrArg (fun e ↦ MvPolynomial.monomial e c) (eq_fin3Exp d)
  rw [hd_eq]
  generalize d 0 = i₀, d 1 = j₀, d 2 = m₀ at hdeg ⊢
  dsimp [L₁, L₂, ψ]
  rw [qThetaOper_monomial_fin3Exp_eq_sum, map_sum]
  simp_rw [map_sum]
  have haeval : MvPolynomial.aeval ![Polynomial.X, (0 : ℝ[X]), 1]
      (MvPolynomial.monomial (fin3Exp i₀ j₀ m₀) c) =
      if j₀ = 0 then Polynomial.C c * Polynomial.X ^ i₀ else 0 := by
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    have h2 : (![Polynomial.X, (0 : ℝ[X]), 1] : Fin 3 → ℝ[X]) 2 = 1 := rfl
    simp only [fin3Exp_apply_zero, fin3Exp_apply_one, fin3Exp_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, h2, one_pow, mul_one]
    split_ifs with hj0
    · subst hj0; rw [pow_zero, mul_one]
    · rw [zero_pow hj0, mul_zero, mul_zero]
  rw [haeval]
  split_ifs with hj0
  · subst hj0
    have hm₀ : m₀ = k - i₀ := by omega
    have hi₀_le : i₀ ≤ n₂ - m₀ := by omega
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · rw [Nat.zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
            Nat.descFactorial_self, MvPolynomial.eval_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          have hv2 : (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
          simp only [fin3Exp_apply_zero, fin3Exp_apply_one, fin3Exp_apply_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, hv2, pow_zero, one_pow, mul_one,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, hm₀]
          ring
        · intro i _ hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero, mul_zero,
            zero_mul]
        · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
      · intro r₂ _ hr₂
        rw [Nat.zero_add]
        rcases lt_or_gt_of_ne hr₂ with hlt | hgt
        · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three]
          simp [fin3Exp_apply_zero, zero_pow (by omega : i₀ - r₂ ≠ 0)]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, mul_zero,
            MvPolynomial.monomial_zero, map_zero]
      · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
    · intro r₁ _ hr₁
      refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
      simp [fin3Exp_apply_one, hr₁]
    · simp
  · simp only [Polynomial.coeff_zero, mul_zero, zero_mul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three]
    simp [fin3Exp_apply_one, zero_pow (by omega : j₀ + r₁ ≠ 0)]

private theorem aeval_neg_one_zero_genCharPoly_diag {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ} {u : Fin k → ℝ}
    (hu : M₁ᵀ * M₁ = Matrix.diagonal u) :
    MvPolynomial.aeval ![Polynomial.X, -1, 0] (genCharPoly M₁ M₂) =
      ∏ l : Fin k, (Polynomial.X - Polynomial.C (u l)) := by
  apply Polynomial.funext; intro x
  rw [eval_aeval_fin3, Polynomial.eval_prod]
  have hv : (fun i : Fin 3 ↦ (![Polynomial.X, (-1 : ℝ[X]), 0] i).eval x) = ![x, -1, 0] := by
    ext i; fin_cases i <;> simp
  rw [hv, eval_genCharPoly, hu]
  have hmat : x • (1 : Matrix (Fin k) (Fin k) ℝ) + (-1 : ℝ) • Matrix.diagonal u +
      (0 : ℝ) • (M₂ᵀ * M₂) = Matrix.diagonal (fun l ↦ x - u l) := by
    ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]
  rw [hmat, Matrix.det_diagonal]
  exact Finset.prod_congr rfl fun l _ ↦ by simp

private theorem aeval_zero_one_genCharPoly_diag {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ} {v : Fin k → ℝ}
    (hv_diag : M₂ᵀ * M₂ = Matrix.diagonal v) :
    MvPolynomial.aeval ![Polynomial.X, 0, 1] (genCharPoly M₁ M₂) =
      ∏ l : Fin k, (Polynomial.X + Polynomial.C (v l)) := by
  apply Polynomial.funext; intro x
  rw [eval_aeval_fin3, Polynomial.eval_prod]
  have hv : (fun i : Fin 3 ↦ (![Polynomial.X, (0 : ℝ[X]), 1] i).eval x) = ![x, 0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hv, eval_genCharPoly, hv_diag]
  have hmat : x • (1 : Matrix (Fin k) (Fin k) ℝ) + (0 : ℝ) • (M₁ᵀ * M₁) +
      (1 : ℝ) • Matrix.diagonal v = Matrix.diagonal (fun l ↦ x + v l) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmat, Matrix.det_diagonal]
  exact Finset.prod_congr rfl fun l _ ↦ by simp

private theorem coeff_four_prod_sub (a b c d : ℝ) :
    let P : ℝ[X] := (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C d)
    P.coeff 0 = a * b * c * d ∧
      P.coeff 1 = -(a * b * c + a * b * d + a * c * d + b * c * d) ∧
      P.coeff 2 = a * b + a * c + a * d + b * c + b * d + c * d ∧
      P.coeff 3 = -(a + b + c + d) ∧
      P.coeff 4 = 1 := by
  intro P
  have hexp : P = Polynomial.C (a * b * c * d) * Polynomial.X ^ 0 +
      Polynomial.C (-(a * b * c + a * b * d + a * c * d + b * c * d)) * Polynomial.X ^ 1 +
      Polynomial.C (a * b + a * c + a * d + b * c + b * d + c * d) * Polynomial.X ^ 2 +
      Polynomial.C (-(a + b + c + d)) * Polynomial.X ^ 3 +
      Polynomial.C 1 * Polynomial.X ^ 4 := by
    apply Polynomial.funext; intro x
    dsimp [P]; simp; ring
  rw [hexp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add]
     repeat rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
     dsimp; ring)

private theorem coeff_four_prod_add (a b c d : ℝ) :
    let P : ℝ[X] := (Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b) *
      (Polynomial.X + Polynomial.C c) * (Polynomial.X + Polynomial.C d)
    P.coeff 0 = a * b * c * d ∧
      P.coeff 1 = a * b * c + a * b * d + a * c * d + b * c * d ∧
      P.coeff 2 = a * b + a * c + a * d + b * c + b * d + c * d ∧
      P.coeff 3 = a + b + c + d ∧
      P.coeff 4 = 1 := by
  have h := coeff_four_prod_sub (-a) (-b) (-c) (-d)
  simp only [map_neg, sub_neg_eq_add] at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, h4⟩

/-- Strict cross-evaluation inequality for the evolved GSVD polynomials of $A$ and $B$:
for every $\theta > 0$,
$\tilde{p}_A(0, -1, 0, \theta)\, \tilde{p}_B(0, 0, 1, \theta) >
\tilde{p}_B(0, -1, 0, \theta)\, \tilde{p}_A(0, 0, 1, \theta)$. -/
theorem evolvedGSVDPoly_simA_cross_gt {θ : ℝ} (hθ : 0 < θ) :
    (evolvedGSVDPoly simB1 simB2 θ).eval 0 * (evolvedGSVDPoly simA1 simA2 θ).eval 1 <
      (evolvedGSVDPoly simA1 simA2 θ).eval 0 * (evolvedGSVDPoly simB1 simB2 θ).eval 1 := by
  let sA := (simTraceAParam 10)⁻¹
  let sB := (simTraceBParam 10)⁻¹
  have hsA_val : sA = (31250333 : ℝ)⁻¹ := by
    dsimp [sA, simTraceAParam]; norm_num
  have hsB_val : sB = (26000354 : ℝ)⁻¹ := by
    dsimp [sB, simTraceBParam]; norm_num
  have huA : simA1ᵀ * simA1 = Matrix.diagonal ![sA * 4, sA * 4, sA * 25, sA * 6250000] := by
    rw [simA1Param_gram]; ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sA, Matrix.smul_apply, Matrix.diagonal_apply]
  have hvA : simA2ᵀ * simA2 =
      Matrix.diagonal ![sA * 100, sA * 100, sA * 100, sA * 25000000] := by
    rw [simA2Param_gram]; ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sA, Matrix.smul_apply, Matrix.diagonal_apply]
  have huB : simB1ᵀ * simB1 = Matrix.diagonal ![sB * 1000000, sB * 4, sB * 25, sB * 25] := by
    rw [simB1Param_gram]; ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sB, Matrix.smul_apply, Matrix.diagonal_apply]
  have hvB : simB2ᵀ * simB2 =
      Matrix.diagonal ![sB * 25000000, sB * 100, sB * 100, sB * 100] := by
    rw [simB2Param_gram]; ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sB, Matrix.smul_apply, Matrix.diagonal_apply]
  have hev0 : ∀ (M₁ : Matrix (Fin 5) (Fin 4) ℝ) (M₂ : Matrix (Fin 10) (Fin 4) ℝ),
      (evolvedGSVDPoly M₁ M₂ θ).eval 0 =
        MvPolynomial.eval ![0, -1, 0] (qThetaOper 5 10 θ (genCharPoly M₁ M₂)) := fun M₁ M₂ ↦ by
    rw [eval_evolvedGSVDPoly]; norm_num
  have hev1 : ∀ (M₁ : Matrix (Fin 5) (Fin 4) ℝ) (M₂ : Matrix (Fin 10) (Fin 4) ℝ),
      (evolvedGSVDPoly M₁ M₂ θ).eval 1 =
        MvPolynomial.eval ![0, 0, 1] (qThetaOper 5 10 θ (genCharPoly M₁ M₂)) := fun M₁ M₂ ↦ by
    rw [eval_evolvedGSVDPoly]; norm_num
  rw [hev0, hev1, hev0, hev1,
    eval_zero_neg_one_zero_qThetaOper_homogeneous (by omega)
      (isHomogeneous_genCharPoly simA1 simA2),
    eval_zero_zero_one_qThetaOper_homogeneous (by omega) (isHomogeneous_genCharPoly simA1 simA2),
    eval_zero_neg_one_zero_qThetaOper_homogeneous (by omega)
      (isHomogeneous_genCharPoly simB1 simB2),
    eval_zero_zero_one_qThetaOper_homogeneous (by omega) (isHomogeneous_genCharPoly simB1 simB2),
    aeval_neg_one_zero_genCharPoly_diag huA, aeval_zero_one_genCharPoly_diag hvA,
    aeval_neg_one_zero_genCharPoly_diag huB, aeval_zero_one_genCharPoly_diag hvB]
  have hv3 : ∀ x y z w : ℝ, (![x, y, z, w] : Fin 4 → ℝ) 3 = w := fun _ _ _ _ ↦ rfl
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, hv3, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  rcases coeff_four_prod_sub (sA * 4) (sA * 4) (sA * 25) (sA * 6250000) with
    ⟨hA0_0, hA0_1, hA0_2, hA0_3, hA0_4⟩
  rcases coeff_four_prod_add (sA * 100) (sA * 100) (sA * 100) (sA * 25000000) with
    ⟨hA1_0, hA1_1, hA1_2, hA1_3, hA1_4⟩
  rcases coeff_four_prod_sub (sB * 1000000) (sB * 4) (sB * 25) (sB * 25) with
    ⟨hB0_0, hB0_1, hB0_2, hB0_3, hB0_4⟩
  rcases coeff_four_prod_add (sB * 25000000) (sB * 100) (sB * 100) (sB * 100) with
    ⟨hB1_0, hB1_1, hB1_2, hB1_3, hB1_4⟩
  rw [hA0_0, hA0_1, hA0_2, hA0_3, hA0_4, hA1_0, hA1_1, hA1_2, hA1_3, hA1_4,
    hB0_0, hB0_1, hB0_2, hB0_3, hB0_4, hB1_0, hB1_1, hB1_2, hB1_3, hB1_4, hsA_val, hsB_val]
  norm_num only [Nat.reduceSub, Nat.choose, Nat.factorial, Nat.cast_one, Nat.cast_ofNat]
  rw [← sub_pos]
  ring_nf
  positivity

/-- Although $A$ and $B$ have unit Frobenius norm and identical initial generalized singular
values, for every variance parameter $\theta > 0$ the evolved expected GSVD polynomial of $A$ is
not a scalar multiple of that of $B$ (and therefore cannot share the same multiset of roots). -/
theorem evolvedGSVDPoly_simA_not_smul_simB {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    evolvedGSVDPoly simA1 simA2 θ ≠ c • evolvedGSVDPoly simB1 simB2 θ := by
  intro heq
  have h0 := congrArg (fun p : ℝ[X] ↦ p.eval 0) heq
  have h1 := congrArg (fun p : ℝ[X] ↦ p.eval 1) heq
  simp only [Polynomial.eval_smul, smul_eq_mul] at h0 h1
  have hlt := evolvedGSVDPoly_simA_cross_gt hθ
  rw [h0, h1] at hlt
  linarith

/-- For every $\theta > 0$, `evolvedGSVDPoly simA1 simA2 θ ≠ evolvedGSVDPoly simB1 simB2 θ`. -/
theorem evolvedGSVDPoly_simA_ne_simB {θ : ℝ} (hθ : 0 < θ) :
    evolvedGSVDPoly simA1 simA2 θ ≠ evolvedGSVDPoly simB1 simB2 θ := by
  simpa using evolvedGSVDPoly_simA_not_smul_simB hθ 1

end EvolvedDivergence

end Papers.arxiv_2205_00495
