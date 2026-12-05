/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2210_08222.YangMills
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Polar

/-!
# Cartan-Type Gauge Fixing and Shape Gauge

This module formalizes Cartan-decomposition gauge fixing (Section 3, Eqs. (15)–(16)) and
Section 3.1 (*Shape gauge*, Eqs. (17)–(18)) of Zatloukal and Vedl (`arXiv:2210.08222`).

* **Cartan-type gauge fixing (Section 3, Eqs. (15)–(16))**: writing $V = U V_0$ with
  $V_0 = (I_n, 0)^T$ and decomposing $U = U_1 U_2$ with $U_2 R_0 = R_0 U_2$ and
  $U_1 R_0 = R_0 U_1^\dagger$ gives $V = U_1 V_0 U'_2$ where $U'_2 = V_0^\dagger U_2 V_0 \in U(n)$
  (Eq. (15)), invariance of the rotating blade $R$ under $U_2$, and the gauge-fixed potential
  $i A_\mu = V_0^\dagger (U_1^\dagger \partial_\mu U_1) V_0$ (Eq. (16)). We prove the sharp
  existence and uniqueness theorem when the upper-left $n \times n$ block of $U$ is invertible
  and the diagonal blocks of $U_1$ are positive semidefinite (hence positive definite), via polar
  decomposition, and also provide explicit counterexamples showing non-uniqueness when either
  positivity or diagonal-block invertibility is omitted.
* **Shape gauge (Section 3.1, Eqs. (17)–(18))**: extending $V$ to a unitary block matrix
  $U = (V, W) \in U(N)$ with complementary connection $i C_\mu = W^\dagger \partial_\mu W$
  shows that $S_\mu = U \mathrm{diag}(A_\mu, C_\mu) U^\dagger - i U \partial_\mu U^\dagger$
  (Eq. (17)), $\Omega_{\mu\nu} = U \mathrm{diag}(F_{\mu\nu}, G_{\mu\nu}) U^\dagger$ (Eq. (18)),
  $F_{\mu\nu} = V^\dagger \Omega_{\mu\nu} V$, $G_{\mu\nu} = W^\dagger \Omega_{\mu\nu} W$,
  and characterizes the non-uniqueness of the shape gauge under left multiplication $V \mapsto
  U_1 V$ when $V^\dagger (U_1^\dagger \partial_\mu U_1) V = 0$ (with an explicit $d = 1, n = 1,
  N = 2$ witness producing distinct shape operators for the same potential).

## Main declarations

* `Papers.arxiv_2210_08222.YangMills.stdFrame`,
  `Papers.arxiv_2210_08222.YangMills.stdBlade`,
  `Papers.arxiv_2210_08222.YangMills.cartan_frame_factorization`,
  `Papers.arxiv_2210_08222.YangMills.cartan_rotatingBlade_indep`,
  `Papers.arxiv_2210_08222.YangMills.cartan_gaugeFixed_pot`: Eqs. (15)–(16).
* `Papers.arxiv_2210_08222.YangMills.cartan_decomposition_existsUnique`,
  `Papers.arxiv_2210_08222.YangMills.cartan_unitary_not_unique`,
  `Papers.arxiv_2210_08222.YangMills.cartan_unitary_posSemidef_not_unique`: sharp Cartan
  existence-and-uniqueness theorem and counterexamples to unconditioned uniqueness.
* `Papers.arxiv_2210_08222.YangMills.joinCols`,
  `Papers.arxiv_2210_08222.YangMills.shapeGauge_eq`,
  `Papers.arxiv_2210_08222.YangMills.ambientCurvature_blockDiag`,
  `Papers.arxiv_2210_08222.YangMills.fieldStrength_eq_conj_ambientCurvature`,
  `Papers.arxiv_2210_08222.YangMills.ambientCurvature_compl_eq`,
  `Papers.arxiv_2210_08222.YangMills.frame_leftMul_pot_eq`,
  `Papers.arxiv_2210_08222.YangMills.shapeGauge_nonunique_witness`: Section 3.1, Eqs. (17)–(18).

## Source correspondence

* `ShapeOp.tex` (Section 3 `\label{sec:ShapeOpYM}`, Eqs. (15)–(16);
  Section 3.1 `\label{sec:ShapeGauge}`, Eqs. (17)).

## Formalization Notes

* Section 3 (p. 4, Eqs. (15)–(16), `ShapeOp.tex` lines 273–275): the stated uniqueness of the
  factorization $U = U_1 U_2$ with $U_2 R_0 = R_0 U_2$ and $U_1 R_0 = R_0 U_1^\dagger$ requires
  both positive semidefiniteness (or definiteness) of the diagonal blocks of $U_1$ and
  invertibility of the upper-left $n \times n$ block of $U$ (failing already at $U = I$ without
  positivity, and at $U = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ even with
  positive-semidefinite diagonal blocks). See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix Complex
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff

namespace Papers.arxiv_2210_08222.YangMills

/-! ### Cartan-decomposition gauge fixing (Section 3, Eqs. 15–16) -/

section CartanGaugeFixing

variable {d n m : ℕ}

/-- Standard reference frame `V_0 = (I_n, 0)^T : Matrix (Fin n ⊕ Fin m) (Fin n) ℂ`. -/
def stdFrame (n m : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    match i with
    | Sum.inl k => (1 : Matrix (Fin n) (Fin n) ℂ) k j
    | Sum.inr _ => 0

/-- Standard reference reflection `R_0 = 2 V_0 V_0† - I = diag(I_n, -I_m)`. -/
def stdBlade (n m : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix (Fin m) (Fin m) ℂ)

theorem stdFrame_def (n m : ℕ) :
    stdFrame n m = Matrix.of fun i j ↦
      match i with
      | Sum.inl k => (1 : Matrix (Fin n) (Fin n) ℂ) k j
      | Sum.inr _ => 0 := rfl

theorem stdBlade_def (n m : ℕ) :
    stdBlade n m =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix (Fin m) (Fin m) ℂ) := rfl

/-- `V_0† V_0 = I_n`. -/
theorem stdFrame_iso (n m : ℕ) : (stdFrame n m)ᴴ * stdFrame n m = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stdFrame, Matrix.of_apply,
    Fintype.sum_sum_type, star_zero, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, eq_comm]

/-- `2 V_0 V_0† - I = R_0`. -/
theorem stdBlade_eq (n m : ℕ) :
    (2 : ℂ) • (stdFrame n m * (stdFrame n m)ᴴ) - 1 = stdBlade n m := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      stdFrame, stdBlade, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
      norm_num
    · simp [hij]
  · simp [stdFrame, stdBlade, Matrix.mul_apply, Matrix.one_apply]
  · simp [stdFrame, stdBlade, Matrix.mul_apply, Matrix.one_apply]
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      stdFrame, stdBlade, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
      Matrix.neg_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub]
    by_cases hij : i = j <;> simp [hij]

/-- `R_0 V_0 = V_0`. -/
theorem stdBlade_mul_stdFrame (n m : ℕ) : stdBlade n m * stdFrame n m = stdFrame n m := by
  ext i j
  rcases i with i | i
  · simp [stdBlade, stdFrame, Matrix.mul_apply, Matrix.one_apply]
  · simp [stdBlade, stdFrame, Matrix.mul_apply]

private theorem stdBlade_conjTranspose (n m : ℕ) : (stdBlade n m)ᴴ = stdBlade n m := by
  rw [← stdBlade_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
  simp

private theorem blockDiag_of_comm_stdBlade {U₂ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
    (hcomm : U₂ * stdBlade n m = stdBlade n m * U₂) :
    U₂.toBlocks₁₂ = 0 ∧ U₂.toBlocks₂₁ = 0 := by
  constructor
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ ↦
      M (Sum.inl i) (Sum.inr j)) hcomm
    simp only [Matrix.mul_apply, stdBlade, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one,
      ite_mul, one_mul, mul_neg, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_eq] at hij
    have h2 : (2 : ℂ) * U₂ (Sum.inl i) (Sum.inr j) = 0 := by linear_combination -hij
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ ↦
      M (Sum.inr i) (Sum.inl j)) hcomm
    simp only [Matrix.mul_apply, stdBlade, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one,
      ite_mul, one_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_neg_distrib, Finset.sum_ite_eq] at hij
    have h2 : (2 : ℂ) * U₂ (Sum.inr i) (Sum.inl j) = 0 := by linear_combination hij
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- A matrix `U_2` commuting with `R_0 = diag(I_n, -I_m)` is block diagonal:
its off-diagonal blocks vanish, so `U_2 V_0 = V_0 (V_0† U_2 V_0)`. -/
theorem block_comm_stdBlade_mul_stdFrame {U₂ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
    (hcomm : U₂ * stdBlade n m = stdBlade n m * U₂) :
    U₂ * stdFrame n m = stdFrame n m * ((stdFrame n m)ᴴ * U₂ * stdFrame n m) := by
  have h21 : ∀ (i : Fin m) (j : Fin n), U₂ (Sum.inr i) (Sum.inl j) = 0 := fun i j ↦
    congrArg (fun M : Matrix (Fin m) (Fin n) ℂ ↦ M i j) (blockDiag_of_comm_stdBlade hcomm).2
  ext i j
  rcases i with i | i
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stdFrame, Matrix.of_apply,
      Fintype.sum_sum_type, mul_zero, Finset.sum_const_zero, add_zero,
      Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [Matrix.mul_apply, stdFrame, Matrix.of_apply, Fintype.sum_sum_type,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h21 i j

/-- Eq. (15): if `V = U V_0` with `U = U_1 U_2` satisfying `U_2 R_0 = R_0 U_2`, then
`V = U_1 V_0 U'_2` where `U'_2 = V_0† U_2 V_0`. -/
theorem cartan_frame_factorization {U₁ U₂ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
    (hcomm : U₂ * stdBlade n m = stdBlade n m * U₂) :
    (U₁ * U₂) * stdFrame n m =
      U₁ * stdFrame n m * ((stdFrame n m)ᴴ * U₂ * stdFrame n m) := by
  rw [Matrix.mul_assoc U₁ U₂, block_comm_stdBlade_mul_stdFrame hcomm, ← Matrix.mul_assoc]

/-- The upper-left block `U'_2 = V_0† U_2 V_0` of a unitary matrix commuting with `R_0`
is unitary. -/
theorem cartan_block_unitary {U₂ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
    (hUnit : U₂ * U₂ᴴ = 1) (hcomm : U₂ * stdBlade n m = stdBlade n m * U₂) :
    ((stdFrame n m)ᴴ * U₂ * stdFrame n m) * ((stdFrame n m)ᴴ * U₂ * stdFrame n m)ᴴ = 1 := by
  have hcommH : U₂ᴴ * stdBlade n m = stdBlade n m * U₂ᴴ := by
    have := congrArg Matrix.conjTranspose hcomm
    simpa only [Matrix.conjTranspose_mul, stdBlade_conjTranspose] using this.symm
  have h2 := block_comm_stdBlade_mul_stdFrame hcommH
  calc ((stdFrame n m)ᴴ * U₂ * stdFrame n m) * ((stdFrame n m)ᴴ * U₂ * stdFrame n m)ᴴ
      = (stdFrame n m)ᴴ * U₂ * (stdFrame n m * ((stdFrame n m)ᴴ * U₂ᴴ * stdFrame n m)) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (stdFrame n m)ᴴ * U₂ * (U₂ᴴ * stdFrame n m) := by rw [← h2]
    _ = (stdFrame n m)ᴴ * (U₂ * U₂ᴴ) * stdFrame n m := by simp only [Matrix.mul_assoc]
    _ = (stdFrame n m)ᴴ * stdFrame n m := by rw [hUnit, Matrix.mul_one]
    _ = 1 := stdFrame_iso n m

/-- Eq. (15) (second statement): the rotating blade `R = 2 V V† - I` for `V = U_1 U_2 V_0` is
independent of the block-diagonal factor `U_2`. -/
theorem cartan_rotatingBlade_indep
    {U₁ U₂ : (Fin d → ℝ) → Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ} {x : Fin d → ℝ}
    (hUnit : U₂ x * (U₂ x)ᴴ = 1) (hcomm : U₂ x * stdBlade n m = stdBlade n m * U₂ x) :
    rotatingBlade (fun y ↦ U₁ y * U₂ y * stdFrame n m) x =
      rotatingBlade (fun y ↦ U₁ y * stdFrame n m) x := by
  let U₂' : Matrix (Fin n) (Fin n) ℂ := (stdFrame n m)ᴴ * U₂ x * stdFrame n m
  have hU₂'_unit : U₂' * U₂'ᴴ = 1 := cartan_block_unitary hUnit hcomm
  have hfac : U₁ x * U₂ x * stdFrame n m = U₁ x * stdFrame n m * U₂' :=
    cartan_frame_factorization hcomm
  rw [rotatingBlade_def, rotatingBlade_def, proj_def, proj_def]
  rw [hfac, Matrix.conjTranspose_mul, Matrix.mul_assoc (U₁ x * stdFrame n m) U₂',
    ← Matrix.mul_assoc U₂' U₂'ᴴ, hU₂'_unit, Matrix.one_mul]

/-- Eq. (16): fixing `U_2 = I` gives `V = U_1 V_0`, whose gauge potential satisfies
`i A_μ = V_0† (U_1† ∂_μ U_1) V_0`. -/
theorem cartan_gaugeFixed_pot {U₁ : (Fin d → ℝ) → Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
    {x : Fin d → ℝ} (hU₁ : DifferentiableAt ℝ U₁ x) (μ : Fin d) :
    (I : ℂ) • potOfFrame (fun y ↦ U₁ y * stdFrame n m) μ x =
      (stdFrame n m)ᴴ * ((U₁ x)ᴴ * partialDeriv μ U₁ x) * stdFrame n m := by
  rw [potOfFrame_def, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    partialDeriv_matrix_mul_const (stdFrame n m) hU₁ μ, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma eq_zero_of_posDef_mul_add_mul_posDef {P : Matrix (Fin n) (Fin n) ℂ}
    {S : Matrix (Fin m) (Fin m) ℂ} {Y : Matrix (Fin n) (Fin m) ℂ}
    (hP : P.PosDef) (hS : S.PosDef) (hPY : P * Y + Y * S = 0) : Y = 0 := by
  have htr : (Yᴴ * P * Y).trace.re + (Yᴴ * Y * S).trace.re = 0 := by
    have h0 : ((Yᴴ * (P * Y + Y * S)).trace).re = 0 := by
      rw [hPY, Matrix.mul_zero, trace_zero]; rfl
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc] at h0
    exact h0
  have hterm1 : (Yᴴ * P * Y).trace.re =
      ∑ j : Fin m, (star (fun i ↦ Y i j) ⬝ᵥ (P *ᵥ fun i ↦ Y i j)).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, dotProduct, Matrix.mulVec, Complex.star_def, Pi.star_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ring
  have hterm2 : (Yᴴ * Y * S).trace.re =
      ∑ i : Fin n, (star (fun a ↦ star (Y i a)) ⬝ᵥ (S *ᵥ fun a ↦ star (Y i a))).re := by
    have hcyc : (Yᴴ * Y * S).trace = (Y * S * Yᴴ).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm Yᴴ (Y * S), Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, dotProduct, Matrix.mulVec, Pi.star_apply, star_star,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; ring
  have hnn1 : 0 ≤ (Yᴴ * P * Y).trace.re := by
    rw [hterm1]
    exact Finset.sum_nonneg fun j _ ↦ hP.posSemidef.re_dotProduct_nonneg _
  have hnn2 : 0 ≤ (Yᴴ * Y * S).trace.re := by
    rw [hterm2]
    exact Finset.sum_nonneg fun i _ ↦ hS.posSemidef.re_dotProduct_nonneg _
  have hzero1 : (Yᴴ * P * Y).trace.re = 0 := by linarith
  rw [hterm1] at hzero1
  have hcol : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (star (fun i ↦ Y i j) ⬝ᵥ (P *ᵥ fun i ↦ Y i j)).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      hP.posSemidef.re_dotProduct_nonneg _).mp hzero1
  ext i j
  by_contra hij
  have hne : (fun k ↦ Y k j) ≠ 0 := fun h0 ↦ hij (congrFun h0 i)
  exact (hcol j (Finset.mem_univ j)).not_gt (hP.re_dotProduct_pos hne)

private lemma isUnit_toBlocks₂₂_of_unitary {U : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
    (hU : U * Uᴴ = 1) (hA : IsUnit U.toBlocks₁₁) : IsUnit U.toBlocks₂₂ := by
  let A := U.toBlocks₁₁
  let B := U.toBlocks₁₂
  let C := U.toBlocks₂₁
  let D := U.toBlocks₂₂
  have hblk : fromBlocks (A * Aᴴ + B * Bᴴ) (A * Cᴴ + B * Dᴴ)
      (C * Aᴴ + D * Bᴴ) (C * Cᴴ + D * Dᴴ) = fromBlocks 1 0 0 1 := by
    have h1 := hU
    conv_lhs at h1 => rw [← Matrix.fromBlocks_toBlocks U, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply]
    simpa only [Matrix.fromBlocks_one] using h1
  have h12 : A * Cᴴ + B * Dᴴ = 0 := (Matrix.fromBlocks_inj.mp hblk).2.1
  have h22 : C * Cᴴ + D * Dᴴ = 1 := (Matrix.fromBlocks_inj.mp hblk).2.2.2
  have hDH : IsUnit Dᴴ := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have hsub : Dᴴ *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have hAC : A *ᵥ (Cᴴ *ᵥ (v - w)) = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin n) (Fin m) ℂ ↦ M *ᵥ (v - w)) h12
      simp only [Matrix.add_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hsub,
        Matrix.mulVec_zero, add_zero] at h0
      exact h0
    have hC : Cᴴ *ᵥ (v - w) = 0 :=
      (Matrix.mulVec_injective_iff_isUnit.mpr hA) (by simpa only [Matrix.mulVec_zero] using hAC)
    have hvw0 : v - w = 0 := by
      calc v - w = (1 : Matrix (Fin m) (Fin m) ℂ) *ᵥ (v - w) := (Matrix.one_mulVec _).symm
        _ = (C * Cᴴ + D * Dᴴ) *ᵥ (v - w) := by rw [h22]
        _ = C *ᵥ (Cᴴ *ᵥ (v - w)) + D *ᵥ (Dᴴ *ᵥ (v - w)) := by
              rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hC, hsub, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    exact sub_eq_zero.mp hvw0
  have hdet : D.det ≠ 0 := by
    intro h0
    have hdetH : Dᴴ.det = 0 := by rw [Matrix.det_conjTranspose, h0, star_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hDH).ne_zero hdetH
  exact (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Repaired Cartan-decomposition existence and uniqueness theorem (Section 3, Eqs. (15)–(16)):
if `U ∈ U(n + m)` has invertible upper-left `n × n` block, then `U` admits a **unique**
factorization `U = U₁ U₂` with `U₁, U₂ ∈ U(n + m)` such that `U₂ R₀ = R₀ U₂`,
`U₁ R₀ = R₀ U₁†`, and both diagonal blocks `U₁.toBlocks₁₁` and `U₁.toBlocks₂₂` are positive
semidefinite (in fact positive definite). -/
theorem cartan_decomposition_existsUnique
    {U : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
    (hU : U ∈ unitaryGroup (Fin n ⊕ Fin m) ℂ) (hA : IsUnit U.toBlocks₁₁) :
    ∃! p : unitaryGroup (Fin n ⊕ Fin m) ℂ × unitaryGroup (Fin n ⊕ Fin m) ℂ,
      (p.2 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * stdBlade n m =
        stdBlade n m * (p.2 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) ∧
      (p.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * stdBlade n m =
        stdBlade n m * (p.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)ᴴ ∧
      (p.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ).toBlocks₁₁.PosSemidef ∧
      (p.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ).toBlocks₂₂.PosSemidef ∧
      (p.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) *
        (p.2 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) = U := by
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hU_mul' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU_mul
  have hD : IsUnit U.toBlocks₂₂ := isUnit_toBlocks₂₂_of_unitary hU_mul hA
  let gA : GL (Fin n) ℂ := hA.unit
  let gD : GL (Fin m) ℂ := hD.unit
  let P : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt ((gA : Matrix (Fin n) (Fin n) ℂ) * star gA)
  let K₁ : unitaryGroup (Fin n) ℂ := Units.polarUnitary gA
  let S : Matrix (Fin m) (Fin m) ℂ := CFC.sqrt ((gD : Matrix (Fin m) (Fin m) ℂ) * star gD)
  let K₂ : unitaryGroup (Fin m) ℂ := Units.polarUnitary gD
  have hP : P.PosDef := Matrix.GeneralLinearGroup.posDef_sqrt_mul_star gA
  have hS : S.PosDef := Matrix.GeneralLinearGroup.posDef_sqrt_mul_star gD
  have hPK₁ : P * (K₁ : Matrix (Fin n) (Fin n) ℂ) = U.toBlocks₁₁ :=
    Units.sqrt_mul_star_mul_polarUnitary gA
  have hSK₂ : S * (K₂ : Matrix (Fin m) (Fin m) ℂ) = U.toBlocks₂₂ :=
    Units.sqrt_mul_star_mul_polarUnitary gD
  have hK₁_mul : (K₁ : Matrix (Fin n) (Fin n) ℂ) * (K₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp K₁.2
  have hK₂_mul : (K₂ : Matrix (Fin m) (Fin m) ℂ) * (K₂ : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp K₂.2
  have hK₁_mul' : (K₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (K₁ : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    mul_eq_one_comm.mp hK₁_mul
  have hK₂_mul' : (K₂ : Matrix (Fin m) (Fin m) ℂ)ᴴ * (K₂ : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    mul_eq_one_comm.mp hK₂_mul
  let U₂m : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
    Matrix.fromBlocks (K₁ : Matrix (Fin n) (Fin n) ℂ) 0 0 (K₂ : Matrix (Fin m) (Fin m) ℂ)
  have hU₂_mem : U₂m ∈ unitaryGroup (Fin n ⊕ Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [U₂m, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hK₁_mul, hK₂_mul, Matrix.fromBlocks_one]
  let U₂ : unitaryGroup (Fin n ⊕ Fin m) ℂ := ⟨U₂m, hU₂_mem⟩
  let U₁m : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ := U * U₂mᴴ
  have hU₂_mul' : U₂mᴴ * U₂m = 1 := by
    have h1 : U₂m * U₂mᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₂_mem
    exact mul_eq_one_comm.mp h1
  have hU₁_mem : U₁m ∈ unitaryGroup (Fin n ⊕ Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    calc U₁m * U₁mᴴ = U * (U₂mᴴ * U₂m) * Uᴴ := by
          simp only [U₁m, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = 1 := by rw [hU₂_mul', Matrix.mul_one, hU_mul]
  let U₁ : unitaryGroup (Fin n ⊕ Fin m) ℂ := ⟨U₁m, hU₁_mem⟩
  have hU₂_comm : U₂m * stdBlade n m = stdBlade n m * U₂m := by
    simp only [U₂m, stdBlade_def, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_zero, add_zero, zero_add]
  have hU₁U₂ : U₁m * U₂m = U := by
    rw [Matrix.mul_assoc U U₂mᴴ U₂m, hU₂_mul', Matrix.mul_one]
  have hU₁_blk : U₁m = Matrix.fromBlocks P (U.toBlocks₁₂ * (K₂ : Matrix _ _ ℂ)ᴴ)
      (U.toBlocks₂₁ * (K₁ : Matrix _ _ ℂ)ᴴ) S := by
    have hPeq : U.toBlocks₁₁ * (K₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ = P := by
      rw [← hPK₁, Matrix.mul_assoc, hK₁_mul, Matrix.mul_one]
    have hSeq : U.toBlocks₂₂ * (K₂ : Matrix (Fin m) (Fin m) ℂ)ᴴ = S := by
      rw [← hSK₂, Matrix.mul_assoc, hK₂_mul, Matrix.mul_one]
    conv_lhs =>
      rw [show U₁m = U * U₂mᴴ from rfl, ← Matrix.fromBlocks_toBlocks U]
    simp only [U₂m, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, hPeq, hSeq]
  have hU₁_11 : U₁m.toBlocks₁₁ = P := by rw [hU₁_blk, Matrix.toBlocks_fromBlocks₁₁]
  have hU₁_22 : U₁m.toBlocks₂₂ = S := by rw [hU₁_blk, Matrix.toBlocks_fromBlocks₂₂]
  have hU₁_anti : U₁m * stdBlade n m = stdBlade n m * U₁mᴴ := by
    let Q := U.toBlocks₁₂ * (K₂ : Matrix (Fin m) (Fin m) ℂ)ᴴ
    let R := U.toBlocks₂₁ * (K₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ
    have hU₁_mul : U₁m * U₁mᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₁_mem
    have hU₁_mul' : U₁mᴴ * U₁m = 1 := mul_eq_one_comm.mp hU₁_mul
    have hb1 : Matrix.fromBlocks P Q R S * (Matrix.fromBlocks P Q R S)ᴴ =
        Matrix.fromBlocks 1 0 0 1 := by
      simpa only [hU₁_blk, Matrix.fromBlocks_one] using hU₁_mul
    have hb2 : (Matrix.fromBlocks P Q R S)ᴴ * Matrix.fromBlocks P Q R S =
        Matrix.fromBlocks 1 0 0 1 := by
      simpa only [hU₁_blk, Matrix.fromBlocks_one] using hU₁_mul'
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hP.isHermitian.eq,
      hS.isHermitian.eq] at hb1 hb2
    have he12 : P * Rᴴ + Q * S = 0 := (Matrix.fromBlocks_inj.mp hb1).2.1
    have he12' : P * Q + Rᴴ * S = 0 := (Matrix.fromBlocks_inj.mp hb2).2.1
    have hPY : P * (Q + Rᴴ) + (Q + Rᴴ) * S = 0 := by
      calc P * (Q + Rᴴ) + (Q + Rᴴ) * S
          = (P * Rᴴ + Q * S) + (P * Q + Rᴴ * S) := by
              simp only [Matrix.mul_add, Matrix.add_mul]; abel
        _ = 0 := by rw [he12, he12', add_zero]
    have hY0 : Q + Rᴴ = 0 := eq_zero_of_posDef_mul_add_mul_posDef hP hS hPY
    have hQ : Rᴴ = -Q := eq_neg_of_add_eq_zero_right hY0
    have hR : Qᴴ = -R := by
      have := congrArg Matrix.conjTranspose hQ
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_neg,
        neg_eq_iff_eq_neg] using this.symm
    rw [hU₁_blk, stdBlade_def, Matrix.fromBlocks_conjTranspose,
      hP.isHermitian.eq, hS.isHermitian.eq]
    change Matrix.fromBlocks P Q R S * Matrix.fromBlocks 1 0 0 (-1) =
      Matrix.fromBlocks 1 0 0 (-1) * Matrix.fromBlocks P Rᴴ Qᴴ S
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hQ, hR]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero, neg_neg, add_zero, zero_add]
  refine ⟨(U₁, U₂), ⟨hU₂_comm, hU₁_anti, hU₁_11 ▸ hP.posSemidef, hU₁_22 ▸ hS.posSemidef, hU₁U₂⟩,
    ?_⟩
  rintro ⟨U₁', U₂'⟩ ⟨h2c, _, h1p, h2p, hprod⟩
  let M₁ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ := U₁'
  let M₂ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ := U₂'
  have h2_off := blockDiag_of_comm_stdBlade h2c
  have h2_blk : M₂ = Matrix.fromBlocks M₂.toBlocks₁₁ 0 0 M₂.toBlocks₂₂ := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks M₂, h2_off.1, h2_off.2]
  have hU₂'_mul : M₂ * M₂ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₂'.2
  have hU₂'_blk_mul : Matrix.fromBlocks (M₂.toBlocks₁₁ * M₂.toBlocks₁₁ᴴ) 0 0
      (M₂.toBlocks₂₂ * M₂.toBlocks₂₂ᴴ) = Matrix.fromBlocks 1 0 0 1 := by
    have h1 := hU₂'_mul
    conv_lhs at h1 =>
      rw [h2_blk, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.fromBlocks_multiply]
    simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.conjTranspose_zero, add_zero,
      zero_add, Matrix.fromBlocks_one] using h1
  have hK₁'_mem : M₂.toBlocks₁₁ ∈ unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact (Matrix.fromBlocks_inj.mp hU₂'_blk_mul).1
  have hK₂'_mem : M₂.toBlocks₂₂ ∈ unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact (Matrix.fromBlocks_inj.mp hU₂'_blk_mul).2.2.2
  have hprod_blk : M₁.toBlocks₁₁ * M₂.toBlocks₁₁ = U.toBlocks₁₁ ∧
      M₁.toBlocks₂₂ * M₂.toBlocks₂₂ = U.toBlocks₂₂ := by
    have h1 : M₁ * M₂ = U := hprod
    conv_lhs at h1 =>
      rw [← Matrix.fromBlocks_toBlocks M₁, h2_blk, Matrix.fromBlocks_multiply]
    conv_rhs at h1 => rw [← Matrix.fromBlocks_toBlocks U]
    simp only [Matrix.mul_zero, add_zero, zero_add] at h1
    exact ⟨(Matrix.fromBlocks_inj.mp h1).1, (Matrix.fromBlocks_inj.mp h1).2.2.2⟩
  have hK₁'_eq : (⟨M₂.toBlocks₁₁, hK₁'_mem⟩ : unitaryGroup (Fin n) ℂ) = K₁ :=
    (Units.polarUnitary_eq_of_mul_eq gA h1p.nonneg hprod_blk.1).symm
  have hK₂'_eq : (⟨M₂.toBlocks₂₂, hK₂'_mem⟩ : unitaryGroup (Fin m) ℂ) = K₂ :=
    (Units.polarUnitary_eq_of_mul_eq gD h2p.nonneg hprod_blk.2).symm
  have hU₂'_eq : U₂' = U₂ := by
    apply Subtype.ext
    change M₂ = U₂m
    rw [h2_blk]
    congr 1
    · exact congrArg Subtype.val hK₁'_eq
    · exact congrArg Subtype.val hK₂'_eq
  have hM₂ : M₂ = U₂m := congrArg Subtype.val hU₂'_eq
  have hU₁'_eq : U₁' = U₁ := by
    apply Subtype.ext
    change M₁ = U₁m
    calc M₁ = M₁ * (M₂ * M₂ᴴ) := by rw [hU₂'_mul, Matrix.mul_one]
      _ = (M₁ * M₂) * M₂ᴴ := by rw [Matrix.mul_assoc]
      _ = U * U₂mᴴ := by rw [show M₁ * M₂ = U from hprod, hM₂]
  exact Prod.ext hU₁'_eq hU₂'_eq

/-- Counterexample for `README.md#formalization-notes` (Section 3, `ShapeOp.tex` lines 273–275):
without positivity on the diagonal blocks of `U₁`, uniqueness of the factorization `U = U₁ U₂`
satisfying `U₂ R₀ = R₀ U₂` and `U₁ R₀ = R₀ U₁†` fails already at the identity matrix `U = I`
for every `(n, m)` with `1 ≤ n ∨ 1 ≤ m` (both `(1, 1)` and `(-1, -1)` satisfy the conditions). -/
theorem cartan_unitary_not_unique (hnm : 1 ≤ n ∨ 1 ≤ m) :
    ∃ p q : unitaryGroup (Fin n ⊕ Fin m) ℂ × unitaryGroup (Fin n ⊕ Fin m) ℂ,
      p ≠ q ∧
      ((p.2 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * stdBlade n m =
        stdBlade n m * p.2) ∧
      ((p.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * stdBlade n m =
        stdBlade n m * (p.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)ᴴ) ∧
      ((p.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * p.2 = 1) ∧
      ((q.2 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * stdBlade n m =
        stdBlade n m * q.2) ∧
      ((q.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * stdBlade n m =
        stdBlade n m * (q.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)ᴴ) ∧
      ((q.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * q.2 = 1) := by
  let I_u : unitaryGroup (Fin n ⊕ Fin m) ℂ := 1
  let negI_u : unitaryGroup (Fin n ⊕ Fin m) ℂ :=
    ⟨-1, by rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul_neg, one_mul]⟩
  have hne : (I_u, I_u) ≠ (negI_u, negI_u) := by
    intro h
    have hmat : (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) = -1 :=
      congrArg (fun x ↦ (x.1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)) h
    rcases hnm with hn | hm
    · have h00 := congrArg (fun M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ ↦
        M (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩)) hmat
      simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h00
      norm_num at h00
    · have h00 := congrArg (fun M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ ↦
        M (Sum.inr ⟨0, hm⟩) (Sum.inr ⟨0, hm⟩)) hmat
      simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h00
      norm_num at h00
  refine ⟨(I_u, I_u), (negI_u, negI_u), hne, ?_⟩
  simp [I_u, negI_u]

/-- Counterexample for `README.md#formalization-notes` (Section 3, `ShapeOp.tex` lines 273–275):
even with positive-semidefinite diagonal blocks `U₁.toBlocks₁₁.PosSemidef` and
`U₁.toBlocks₂₂.PosSemidef`, uniqueness fails when the upper-left block of `U` is singular: for
`n = m = 1`, `U = [[0, 1], [-1, 0]] ∈ U(2)` admits a continuum of distinct factorizations
`(U₁(θ), U₂(θ))` with `U₁(θ) = [[0, e^{iθ}], [-e^{-iθ}, 0]]` and `U₂(θ) = diag(e^{iθ}, e^{-iθ})`. -/
theorem cartan_unitary_posSemidef_not_unique :
    let U : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks 0 1 (-1) 0
    ∃ p q : unitaryGroup (Fin 1 ⊕ Fin 1) ℂ × unitaryGroup (Fin 1 ⊕ Fin 1) ℂ,
      p ≠ q ∧
      ((p.2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * stdBlade 1 1 = stdBlade 1 1 * p.2) ∧
      ((p.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * stdBlade 1 1 =
        stdBlade 1 1 * (p.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ᴴ) ∧
      (p.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).toBlocks₁₁.PosSemidef ∧
      (p.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).toBlocks₂₂.PosSemidef ∧
      ((p.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * p.2 = U) ∧
      ((q.2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * stdBlade 1 1 = stdBlade 1 1 * q.2) ∧
      ((q.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * stdBlade 1 1 =
        stdBlade 1 1 * (q.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ᴴ) ∧
      (q.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).toBlocks₁₁.PosSemidef ∧
      (q.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).toBlocks₂₂.PosSemidef ∧
      ((q.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * q.2 = U) := by
  intro U
  let family : ℝ → unitaryGroup (Fin 1 ⊕ Fin 1) ℂ × unitaryGroup (Fin 1 ⊕ Fin 1) ℂ := fun θ ↦
    let eP : Matrix (Fin 1) (Fin 1) ℂ := Complex.exp ((I : ℂ) * (θ : ℂ)) • 1
    let eM : Matrix (Fin 1) (Fin 1) ℂ := Complex.exp (-(I : ℂ) * (θ : ℂ)) • 1
    have hePH : ePᴴ = eM := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_def, ← Complex.exp_conj]
      simp [eM, mul_comm]
    have heMH : eMᴴ = eP := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_def, ← Complex.exp_conj]
      simp [eP, mul_comm]
    have hePM : eP * eM = 1 := by
      simp only [eP, eM, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.exp_add]
      simp
    have heMP : eM * eP = 1 := by
      simp only [eP, eM, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.exp_add]
      simp
    let U₁m : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 0 eP (-eM) 0
    let U₂m : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks eP 0 0 eM
    have hU₁ : U₁m ∈ unitaryGroup (Fin 1 ⊕ Fin 1) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp only [U₁m, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_neg, hePH, heMH, Matrix.fromBlocks_multiply, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, add_zero, zero_add,
        hePM, heMP, Matrix.fromBlocks_one]
    have hU₂ : U₂m ∈ unitaryGroup (Fin 1 ⊕ Fin 1) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp only [U₂m, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        hePH, heMH, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
        add_zero, zero_add, hePM, heMP, Matrix.fromBlocks_one]
    (⟨U₁m, hU₁⟩, ⟨U₂m, hU₂⟩)
  have hvalid : ∀ θ : ℝ,
      ((family θ).2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * stdBlade 1 1 =
        stdBlade 1 1 * (family θ).2 ∧
      ((family θ).1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * stdBlade 1 1 =
        stdBlade 1 1 * ((family θ).1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ᴴ ∧
      ((family θ).1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).toBlocks₁₁.PosSemidef ∧
      ((family θ).1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).toBlocks₂₂.PosSemidef ∧
      ((family θ).1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) * (family θ).2 = U := by
    intro θ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [family, stdBlade_def, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
        neg_zero, add_zero, zero_add]
    · simp only [family, stdBlade_def, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_def,
        ← Complex.exp_conj]
      simp [Matrix.fromBlocks_multiply, mul_comm]
    · simp only [family, Matrix.toBlocks_fromBlocks₁₁]
      exact Matrix.PosSemidef.zero
    · simp only [family, Matrix.toBlocks_fromBlocks₂₂]
      exact Matrix.PosSemidef.zero
    · simp only [family, U]
      have hePM : (Complex.exp ((I : ℂ) * (θ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          (Complex.exp (-(I : ℂ) * (θ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [← Complex.exp_add]
      have heMP : (Complex.exp (-(I : ℂ) * (θ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          (Complex.exp ((I : ℂ) * (θ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [← Complex.exp_add]
      simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.neg_mul, add_zero, zero_add, hePM, heMP]
  have hne : family 0 ≠ family (Real.pi / 2) := by
    intro heq
    have h01 := congrArg (fun p ↦ (p.1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)
      (Sum.inl 0) (Sum.inr 0)) heq
    simp only [family, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm (I : ℂ)] at h01
    rw [Complex.exp_pi_div_two_mul_I] at h01
    have hre := congrArg Complex.re h01
    norm_num at hre
  have h0 := hvalid 0
  have hpi := hvalid (Real.pi / 2)
  exact ⟨family 0, family (Real.pi / 2), hne, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2,
    hpi.1, hpi.2.1, hpi.2.2.1, hpi.2.2.2.1, hpi.2.2.2.2⟩

end CartanGaugeFixing

/-! ### Section 3.1: Shape gauge (Eqs. 17–18) -/

section ShapeGauge

variable {d n m N : ℕ}

/-- Assemble `U = (V, W) : Matrix (Fin N) (Fin n ⊕ Fin m) ℂ` from column blocks `V` and `W`. -/
def joinCols (V : Matrix (Fin N) (Fin n) ℂ) (W : Matrix (Fin N) (Fin m) ℂ) :
    Matrix (Fin N) (Fin n ⊕ Fin m) ℂ :=
  Matrix.of fun i j ↦
    match j with
    | Sum.inl k => V i k
    | Sum.inr l => W i l

theorem joinCols_def (V : Matrix (Fin N) (Fin n) ℂ) (W : Matrix (Fin N) (Fin m) ℂ) :
    joinCols V W = Matrix.of fun i j ↦
      match j with
      | Sum.inl k => V i k
      | Sum.inr l => W i l := rfl

theorem joinCols_mul_conjTranspose (V : Matrix (Fin N) (Fin n) ℂ) (W : Matrix (Fin N) (Fin m) ℂ) :
    joinCols V W * (joinCols V W)ᴴ = V * Vᴴ + W * Wᴴ := by
  ext i j
  simp [joinCols, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]

theorem joinCols_mul_blockDiag_mul_conjTranspose (V : Matrix (Fin N) (Fin n) ℂ)
    (W : Matrix (Fin N) (Fin m) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ) :
    joinCols V W * Matrix.fromBlocks A 0 0 C * (joinCols V W)ᴴ =
      V * A * Vᴴ + W * C * Wᴴ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, joinCols,
    Matrix.of_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

theorem joinCols_differentiableAt {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {W : (Fin d → ℝ) → Matrix (Fin N) (Fin m) ℂ} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    DifferentiableAt ℝ (fun y ↦ joinCols (V y) (W y)) x := by
  rw [differentiableAt_matrix_iff]
  intro i j
  rcases j with k | l
  · exact (differentiableAt_matrix_iff.mp hV) i k
  · exact (differentiableAt_matrix_iff.mp hW) i l

theorem partialDeriv_joinCols {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {W : (Fin d → ℝ) → Matrix (Fin N) (Fin m) ℂ} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ joinCols (V y) (W y)) x =
      joinCols (partialDeriv μ V x) (partialDeriv μ W x) := by
  have hU := joinCols_differentiableAt hV hW
  ext i j
  rw [partialDeriv_matrix_apply hU μ i j]
  rcases j with k | l
  · exact (partialDeriv_matrix_apply hV μ i k).symm
  · exact (partialDeriv_matrix_apply hW μ i l).symm

/-- Eq. (17) (Section 3.1): extending `V` to a unitary matrix `U = (V, W)` (so `V† V = I_n`,
`W† W = I_m`, `V V† + W W† = I_N`), the shape operator is the `U(N)` gauge transform
of the block-diagonal connection `A_μ ⊕ C_μ`:
`S_μ = U diag(A_μ, C_μ) U† - i U ∂_μ U†`, where `i A_μ = V† ∂_μ V` and `i C_μ = W† ∂_μ W`. -/
theorem shapeGauge_eq {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {W : (Fin d → ℝ) → Matrix (Fin N) (Fin m) ℂ} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hIsoV : (V x)ᴴ * V x = 1) (hIsoW : (W x)ᴴ * W x = 1)
    (hComp : ∀ᶠ y in nhds x, V y * (V y)ᴴ + W y * (W y)ᴴ = 1) (μ : Fin d) :
    shapeOp V μ x =
      joinCols (V x) (W x) * Matrix.fromBlocks (potOfFrame V μ x) 0 0 (potOfFrame W μ x) *
          (joinCols (V x) (W x))ᴴ -
        (I : ℂ) • (joinCols (V x) (W x) * partialDeriv μ (fun y ↦ (joinCols (V y) (W y))ᴴ) x) := by
  have hU := joinCols_differentiableAt hV hW
  have hCompx : V x * (V x)ᴴ + W x * (W x)ᴴ = 1 := hComp.self_of_nhds
  have hPperp : normalProj V x = proj W x := by
    rw [normalProj_def, proj_def, proj_def]
    exact (eq_sub_of_add_eq' hCompx).symm
  have hPperp_ev : ∀ᶠ y in nhds x, normalProj V y = proj W y :=
    hComp.mono fun y hy ↦ by
      rw [normalProj_def, proj_def, proj_def]
      exact (eq_sub_of_add_eq' hy).symm
  have hIS : (I : ℂ) • shapeOp V μ x =
      V x * (V x)ᴴ * partialDeriv μ V x * (V x)ᴴ + V x * (partialDeriv μ V x)ᴴ +
      W x * (W x)ᴴ * partialDeriv μ W x * (W x)ᴴ + W x * (partialDeriv μ W x)ᴴ := by
    rw [I_smul_shapeOp_eq_proj_formula hV μ, hPperp,
      partialDeriv_congr_of_eventuallyEq hPperp_ev μ]
    have hPV : proj V x * partialDeriv μ (proj V) x =
        V x * (V x)ᴴ * partialDeriv μ V x * (V x)ᴴ + V x * (partialDeriv μ V x)ᴴ := by
      change proj V x * partialDeriv μ (fun y ↦ V y * (V y)ᴴ) x = _
      rw [proj_def, partialDeriv_matrix_mul hV (differentiableAt_conjTranspose hV) μ,
        partialDeriv_conjTranspose hV μ, mul_add]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V x)ᴴ (V x), hIsoV, Matrix.one_mul]
    have hPW : proj W x * partialDeriv μ (proj W) x =
        W x * (W x)ᴴ * partialDeriv μ W x * (W x)ᴴ + W x * (partialDeriv μ W x)ᴴ := by
      change proj W x * partialDeriv μ (fun y ↦ W y * (W y)ᴴ) x = _
      rw [proj_def, partialDeriv_matrix_mul hW (differentiableAt_conjTranspose hW) μ,
        partialDeriv_conjTranspose hW μ, mul_add]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (W x)ᴴ (W x), hIsoW, Matrix.one_mul]
    rw [hPV, hPW]
    abel
  have hRHS : (I : ℂ) • (joinCols (V x) (W x) *
      Matrix.fromBlocks (potOfFrame V μ x) 0 0 (potOfFrame W μ x) * (joinCols (V x) (W x))ᴴ -
      (I : ℂ) • (joinCols (V x) (W x) * partialDeriv μ (fun y ↦ (joinCols (V y) (W y))ᴴ) x)) =
      V x * (V x)ᴴ * partialDeriv μ V x * (V x)ᴴ + V x * (partialDeriv μ V x)ᴴ +
      W x * (W x)ᴴ * partialDeriv μ W x * (W x)ᴴ + W x * (partialDeriv μ W x)ᴴ := by
    rw [joinCols_mul_blockDiag_mul_conjTranspose, partialDeriv_conjTranspose hU μ,
      partialDeriv_joinCols hV hW μ, smul_sub, smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_neg_eq_add]
    have hA : (I : ℂ) • (V x * potOfFrame V μ x * (V x)ᴴ) =
        V x * (V x)ᴴ * partialDeriv μ V x * (V x)ᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, I_smul_potOfFrame]
      simp only [Matrix.mul_assoc]
    have hC : (I : ℂ) • (W x * potOfFrame W μ x * (W x)ᴴ) =
        W x * (W x)ᴴ * partialDeriv μ W x * (W x)ᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, I_smul_potOfFrame]
      simp only [Matrix.mul_assoc]
    have hUdU : joinCols (V x) (W x) * (joinCols (partialDeriv μ V x) (partialDeriv μ W x))ᴴ =
        V x * (partialDeriv μ V x)ᴴ + W x * (partialDeriv μ W x)ᴴ := by
      ext i j
      simp [joinCols, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
    rw [hA, hC, hUdU]
    abel
  have hmulI : (I : ℂ) • shapeOp V μ x =
      (I : ℂ) • (joinCols (V x) (W x) *
        Matrix.fromBlocks (potOfFrame V μ x) 0 0 (potOfFrame W μ x) * (joinCols (V x) (W x))ᴴ -
        (I : ℂ) • (joinCols (V x) (W x) * partialDeriv μ (fun y ↦ (joinCols (V y) (W y))ᴴ) x)) :=
    hIS.trans hRHS.symm
  have := congrArg (fun M ↦ (-I : ℂ) • M) hmulI
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using this

/-- Algebraic curvature formula for the frame potential:
`F_{μν} = V† Ω_{μν} V` (Section 3.1, after Eq. 18). -/
theorem fieldStrength_eq_conj_ambientCurvature {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {x : Fin d → ℝ} (hV : ContDiffAt ℝ 2 V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ ν : Fin d) :
    fieldStrength (potOfFrame V) μ ν x = (V x)ᴴ * ambientCurvature V μ ν x * V x := by
  have hVd : DifferentiableAt ℝ V x := hV.differentiableAt (by simp)
  have hVHd : DifferentiableAt ℝ (fun y ↦ (V y)ᴴ) x := differentiableAt_conjTranspose hVd
  have hdV : ∀ α : Fin d, DifferentiableAt ℝ (partialDeriv α V) x := fun α ↦
    differentiableAt_partialDeriv hV α
  have hIsox : (V x)ᴴ * V x = 1 := hIso.self_of_nhds
  have hdA : ∀ α β : Fin d,
      partialDeriv α (potOfFrame V β) x =
        (-I : ℂ) • ((partialDeriv α V x)ᴴ * partialDeriv β V x +
          (V x)ᴴ * partialDeriv α (partialDeriv β V) x) := fun α β ↦ by
    change partialDeriv α (fun y ↦ (-I : ℂ) • ((V y)ᴴ * partialDeriv β V y)) x = _
    rw [partialDeriv_const_smul (-I : ℂ) (differentiableAt_matrix_mul hVHd (hdV β)) α,
      partialDeriv_matrix_mul hVHd (hdV β) α, partialDeriv_conjTranspose hVd α]
  have hF : fieldStrength (potOfFrame V) μ ν x =
      (-I : ℂ) • ((partialDeriv μ V x)ᴴ * (1 - proj V x) * partialDeriv ν V x -
        (partialDeriv ν V x)ᴴ * (1 - proj V x) * partialDeriv μ V x) := by
    rw [fieldStrength_def, hdA μ ν, hdA ν μ, partialDeriv_comm hV μ ν, matComm_def,
      potOfFrame_def, potOfFrame_def]
    have h0μ : (V x)ᴴ * partialDeriv μ V x = -((partialDeriv μ V x)ᴴ * V x) :=
      eq_neg_of_add_eq_zero_right (partialDeriv_conjTranspose_mul_self_of_unitary hVd hIso μ)
    have h0ν : (V x)ᴴ * partialDeriv ν V x = -((partialDeriv ν V x)ᴴ * V x) :=
      eq_neg_of_add_eq_zero_right (partialDeriv_conjTranspose_mul_self_of_unitary hVd hIso ν)
    have h1 : (V x)ᴴ * partialDeriv μ V x * ((V x)ᴴ * partialDeriv ν V x) =
        -((partialDeriv μ V x)ᴴ * proj V x * partialDeriv ν V x) := by
      rw [h0μ, Matrix.neg_mul, proj_def]
      simp only [Matrix.mul_assoc]
    have h2 : (V x)ᴴ * partialDeriv ν V x * ((V x)ᴴ * partialDeriv μ V x) =
        -((partialDeriv ν V x)ᴴ * proj V x * partialDeriv μ V x) := by
      rw [h0ν, Matrix.neg_mul, proj_def]
      simp only [Matrix.mul_assoc]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, h1, h2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_add, smul_sub, smul_neg,
      neg_smul, one_smul]
    abel
  rw [ambientCurvature_eq_comm_proj hV hIso μ ν, hF, matComm_def, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hdP : ∀ α : Fin d,
      partialDeriv α (proj V) x =
        partialDeriv α V x * (V x)ᴴ + V x * (partialDeriv α V x)ᴴ := fun α ↦ by
    change partialDeriv α (fun y ↦ V y * (V y)ᴴ) x = _
    rw [partialDeriv_matrix_mul hVd hVHd α, partialDeriv_conjTranspose hVd α]
  have hterm' : ∀ α β : Fin d,
      (V x)ᴴ * (partialDeriv α (proj V) x * partialDeriv β (proj V) x) * V x =
        (partialDeriv α V x)ᴴ * (1 - proj V x) * partialDeriv β V x := by
    intro α β
    have h0α : (V x)ᴴ * partialDeriv α V x = -((partialDeriv α V x)ᴴ * V x) :=
      eq_neg_of_add_eq_zero_right (partialDeriv_conjTranspose_mul_self_of_unitary hVd hIso α)
    have h0β : (partialDeriv β V x)ᴴ * V x = -((V x)ᴴ * partialDeriv β V x) :=
      eq_neg_of_add_eq_zero_left (partialDeriv_conjTranspose_mul_self_of_unitary hVd hIso β)
    rw [hdP α, hdP β]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have t1 : (V x)ᴴ * (partialDeriv α V x * ((V x)ᴴ * (partialDeriv β V x * ((V x)ᴴ * V x)))) =
        -((partialDeriv α V x)ᴴ * (V x * ((V x)ᴴ * partialDeriv β V x))) := by
      rw [hIsox, Matrix.mul_one, ← Matrix.mul_assoc (V x)ᴴ (partialDeriv α V x), h0α,
        Matrix.neg_mul]
      simp only [Matrix.mul_assoc]
    have t2 : (V x)ᴴ * (partialDeriv α V x * ((V x)ᴴ * (V x * ((partialDeriv β V x)ᴴ * V x)))) =
        (partialDeriv α V x)ᴴ * (V x * ((V x)ᴴ * partialDeriv β V x)) := by
      rw [← Matrix.mul_assoc (V x)ᴴ (V x), hIsox, Matrix.one_mul, h0β, Matrix.mul_neg,
        Matrix.mul_neg, ← Matrix.mul_assoc (V x)ᴴ (partialDeriv α V x), h0α, Matrix.neg_mul,
        neg_neg]
      simp only [Matrix.mul_assoc]
    have t3 : (V x)ᴴ * (V x * ((partialDeriv α V x)ᴴ * (partialDeriv β V x * ((V x)ᴴ * V x)))) =
        (partialDeriv α V x)ᴴ * partialDeriv β V x := by
      rw [hIsox, Matrix.mul_one, ← Matrix.mul_assoc (V x)ᴴ (V x), hIsox, Matrix.one_mul]
    have t4 : (V x)ᴴ * (V x * ((partialDeriv α V x)ᴴ * (V x * ((partialDeriv β V x)ᴴ * V x)))) =
        -((partialDeriv α V x)ᴴ * (V x * ((V x)ᴴ * partialDeriv β V x))) := by
      rw [← Matrix.mul_assoc (V x)ᴴ (V x), hIsox, Matrix.one_mul, h0β, Matrix.mul_neg,
        Matrix.mul_neg]
    rw [t1, t2, t3, t4, proj_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [Matrix.mul_sub (V x)ᴴ, Matrix.sub_mul _ _ (V x), hterm' μ ν, hterm' ν μ]

/-- Complementary curvature identity (Section 3.1, after Eq. 18):
`G_{μν} = W† Ω_{μν} W` where `G_{μν}` is the field strength of `i C_μ = W† ∂_μ W`
and `Ω_{μν}` is the ambient curvature of `V`. -/
theorem ambientCurvature_compl_eq {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {W : (Fin d → ℝ) → Matrix (Fin N) (Fin m) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x) (hW : ContDiffAt ℝ 2 W x)
    (hIsoV : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1)
    (hIsoW : ∀ᶠ y in nhds x, (W y)ᴴ * W y = 1)
    (hComp : ∀ᶠ y in nhds x, V y * (V y)ᴴ + W y * (W y)ᴴ = 1) (μ ν : Fin d) :
    fieldStrength (potOfFrame W) μ ν x = (W x)ᴴ * ambientCurvature V μ ν x * W x := by
  have hPsum : ∀ᶠ y in nhds x, proj W y = 1 - proj V y :=
    hComp.mono fun y hy ↦ by
      rw [proj_def, proj_def]
      exact eq_sub_of_add_eq' hy
  have hOmegaW : ambientCurvature W μ ν x = ambientCurvature V μ ν x := by
    rw [ambientCurvature_eq_comm_proj hW hIsoW μ ν, ambientCurvature_eq_comm_proj hV hIsoV μ ν]
    have hdW : ∀ α : Fin d, partialDeriv α (proj W) x = -partialDeriv α (proj V) x := fun α ↦ by
      rw [partialDeriv_congr_of_eventuallyEq hPsum α,
        partialDeriv_sub (differentiableAt_const 1)
          (differentiableAt_proj (hV.differentiableAt (by simp))) α,
        partialDeriv_const, zero_sub]
    rw [hdW μ, hdW ν, matComm_neg_left, matComm_neg_right, neg_neg]
  rw [fieldStrength_eq_conj_ambientCurvature hW hIsoW μ ν, hOmegaW]

/-- Eq. (18): for a unitary completion `U = (V, W)`,
`Ω_{μν} = U diag(F_{μν}, G_{μν}) U†`, combining `F_{μν} = V† Ω_{μν} V` and
`G_{μν} = W† Ω_{μν} W`. -/
theorem ambientCurvature_blockDiag {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {W : (Fin d → ℝ) → Matrix (Fin N) (Fin m) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x) (hW : ContDiffAt ℝ 2 W x)
    (hIsoV : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1)
    (hIsoW : ∀ᶠ y in nhds x, (W y)ᴴ * W y = 1)
    (hOrth : ∀ᶠ y in nhds x, (V y)ᴴ * W y = 0)
    (hComp : ∀ᶠ y in nhds x, V y * (V y)ᴴ + W y * (W y)ᴴ = 1) (μ ν : Fin d) :
    ambientCurvature V μ ν x =
      joinCols (V x) (W x) *
        Matrix.fromBlocks (fieldStrength (potOfFrame V) μ ν x) 0 0
          (fieldStrength (potOfFrame W) μ ν x) *
        (joinCols (V x) (W x))ᴴ := by
  have hCompx : V x * (V x)ᴴ + W x * (W x)ᴴ = 1 := hComp.self_of_nhds
  have hRcomm : rotatingBlade V x * ambientCurvature V μ ν x =
      ambientCurvature V μ ν x * rotatingBlade V x := by
    have hVd := hV.differentiableAt (by simp)
    rw [ambientCurvature_eq_neg_I_comm_shapeOp hV hIsoV μ ν, matComm_def,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [mul_sub, sub_mul, ← Matrix.mul_assoc]
    rw [rotatingBlade_mul_shapeOp hVd hIsoV μ, rotatingBlade_mul_shapeOp hVd hIsoV ν]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [rotatingBlade_mul_shapeOp hVd hIsoV ν, rotatingBlade_mul_shapeOp hVd hIsoV μ]
    simp only [Matrix.mul_neg, neg_neg]
  have hPcomm : proj V x * ambientCurvature V μ ν x =
      ambientCurvature V μ ν x * proj V x := by
    rw [proj_eq_of_rotatingBlade, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, hRcomm]
  have hPV_PW : proj V x * proj W x = 0 := by
    rw [proj_def, proj_def, Matrix.mul_assoc (V x), ← Matrix.mul_assoc (V x)ᴴ (W x),
      hOrth.self_of_nhds, Matrix.zero_mul, Matrix.mul_zero]
  have hPW_PV : proj W x * proj V x = 0 := by
    have hOrthH : (W x)ᴴ * V x = 0 := by
      have := congrArg Matrix.conjTranspose hOrth.self_of_nhds
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero] using this
    rw [proj_def, proj_def, Matrix.mul_assoc (W x), ← Matrix.mul_assoc (W x)ᴴ (V x),
      hOrthH, Matrix.zero_mul, Matrix.mul_zero]
  have hCrossVW : proj V x * ambientCurvature V μ ν x * proj W x = 0 := by
    rw [hPcomm, Matrix.mul_assoc, hPV_PW, Matrix.mul_zero]
  have hCrossWV : proj W x * ambientCurvature V μ ν x * proj V x = 0 := by
    rw [Matrix.mul_assoc, ← hPcomm, ← Matrix.mul_assoc, hPW_PV, Matrix.zero_mul]
  rw [joinCols_mul_blockDiag_mul_conjTranspose,
    fieldStrength_eq_conj_ambientCurvature hV hIsoV μ ν,
    ambientCurvature_compl_eq hV hW hIsoV hIsoW hComp μ ν]
  have hdecomp : ambientCurvature V μ ν x =
      (proj V x + proj W x) * ambientCurvature V μ ν x * (proj V x + proj W x) := by
    rw [proj_def, proj_def, hCompx, Matrix.one_mul, Matrix.mul_one]
  calc ambientCurvature V μ ν x
      = (proj V x + proj W x) * ambientCurvature V μ ν x * (proj V x + proj W x) := hdecomp
    _ = proj V x * ambientCurvature V μ ν x * proj V x +
        proj V x * ambientCurvature V μ ν x * proj W x +
        proj W x * ambientCurvature V μ ν x * proj V x +
        proj W x * ambientCurvature V μ ν x * proj W x := by
          simp only [add_mul, mul_add]
          abel
    _ = proj V x * ambientCurvature V μ ν x * proj V x +
        proj W x * ambientCurvature V μ ν x * proj W x := by
          rw [hCrossVW, hCrossWV, add_zero, add_zero]
    _ = V x * ((V x)ᴴ * ambientCurvature V μ ν x * V x) * (V x)ᴴ +
        W x * ((W x)ᴴ * ambientCurvature V μ ν x * W x) * (W x)ᴴ := by
          simp only [proj_def, Matrix.mul_assoc]

/-- Non-uniqueness of the shape gauge (end of Section 3.1): if `U_1` is a `U(N)`-valued field
satisfying `V† (U_1† ∂_μ U_1) V = 0`, then `U_1 V` is another isometric frame solving Eq. (3)
for the exact same gauge potential `A_μ`. -/
theorem frame_leftMul_pot_eq {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {U₁ : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ} {μ : Fin d}
    (hV : DifferentiableAt ℝ V x) (hU₁ : DifferentiableAt ℝ U₁ x)
    (hUnit : (U₁ x)ᴴ * U₁ x = 1)
    (hVanish : (V x)ᴴ * ((U₁ x)ᴴ * partialDeriv μ U₁ x) * V x = 0) :
    potOfFrame (fun y ↦ U₁ y * V y) μ x = potOfFrame V μ x := by
  rw [potOfFrame_def, potOfFrame_def, partialDeriv_matrix_mul hU₁ hV μ,
    Matrix.conjTranspose_mul, Matrix.mul_add]
  have h1 : (V x)ᴴ * (U₁ x)ᴴ * (partialDeriv μ U₁ x * V x) = 0 := by
    simpa only [Matrix.mul_assoc] using hVanish
  have h2 : (V x)ᴴ * (U₁ x)ᴴ * (U₁ x * partialDeriv μ V x) = (V x)ᴴ * partialDeriv μ V x := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U₁ x)ᴴ (U₁ x), hUnit, Matrix.one_mul]
  rw [h1, h2, zero_add]

/-- Left-multiplying an isometric frame `V` by a unitary matrix `U_1` preserves `V† V = I`. -/
theorem frame_leftMul_iso {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {U₁ : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hIso : (V x)ᴴ * V x = 1) (hUnit : (U₁ x)ᴴ * U₁ x = 1) :
    (U₁ x * V x)ᴴ * (U₁ x * V x) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U₁ x)ᴴ (U₁ x),
    hUnit, Matrix.one_mul, hIso]

/-- Concrete witness of shape-gauge non-uniqueness (Section 3.1, end):
for `d = 1, n = 1, N = 2`, `V₁(x) = (1, 0)^T` and `V₂(x) = U₁(x) V₁(x) = (cos x₀, sin x₀)^T`
(with `U₁(x) ∈ U(2)` satisfying `V₁† (U₁† ∂₀ U₁) V₁ = 0`) are both isometric frames inducing
the exact same zero potential `A₀ = 0`, yet have distinct shape operators
(`S₀[V₁] = 0 ≠ S₀[V₂]`). -/
theorem shapeGauge_nonunique_witness :
    let V₁ : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 1) ℂ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let U₁ : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun y ↦ Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (Real.cos (y 0) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ => -(Real.sin (y 0) : ℂ)
        | ⟨1, _⟩, ⟨0, _⟩ => (Real.sin (y 0) : ℂ)
        | ⟨1, _⟩, ⟨1, _⟩ => (Real.cos (y 0) : ℂ)
    let V₂ : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 1) ℂ := fun y ↦ U₁ y * V₁ y
    (∀ x, (V₁ x)ᴴ * V₁ x = 1 ∧ (U₁ x)ᴴ * U₁ x = 1 ∧ (V₂ x)ᴴ * V₂ x = 1) ∧
    (∀ x, (V₁ x)ᴴ * ((U₁ x)ᴴ * partialDeriv 0 U₁ x) * V₁ x = 0) ∧
    (∀ x, potOfFrame V₂ 0 x = potOfFrame V₁ 0 x) ∧
    shapeOp V₂ 0 0 ≠ shapeOp V₁ 0 0 := by
  intro V₁ U₁ V₂
  have hp0 : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ y 0) x := fun x ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
  have hcosR : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ Real.cos (y 0)) x :=
    fun x ↦ (hp0 x).cos
  have hsinR : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ Real.sin (y 0)) x :=
    fun x ↦ (hp0 x).sin
  have hcos_d : ∀ x : Fin 1 → ℝ,
      DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ (Real.cos (y 0) : ℂ)) x := fun x ↦
    Complex.ofRealCLM.differentiableAt.comp x (hcosR x)
  have hsin_d : ∀ x : Fin 1 → ℝ,
      DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ (Real.sin (y 0) : ℂ)) x := fun x ↦
    Complex.ofRealCLM.differentiableAt.comp x (hsinR x)
  have hU₁d : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ U₁ x := fun x ↦ by
    rw [differentiableAt_matrix_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hcos_d x
    · exact (hsin_d x).neg
    · exact hsin_d x
    · exact hcos_d x
  have hV₁d : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ V₁ x := fun x ↦ differentiableAt_const _
  have hd_cos : ∀ x : Fin 1 → ℝ,
      partialDeriv 0 (fun y : Fin 1 → ℝ ↦ (Real.cos (y 0) : ℂ)) x =
        -((Real.sin (x 0) : ℂ)) := fun x ↦ by
    change partialDeriv 0 (fun y ↦ Complex.ofRealCLM (Real.cos (y 0))) x = _
    rw [partialDeriv_comp_clm Complex.ofRealCLM (hcosR x) 0,
      partialDeriv_comp_real (Real.hasDerivAt_cos (x 0)) (hp0 x) 0, partialDeriv_coord]
    simp
  have hd_sin : ∀ x : Fin 1 → ℝ,
      partialDeriv 0 (fun y : Fin 1 → ℝ ↦ (Real.sin (y 0) : ℂ)) x = (Real.cos (x 0) : ℂ) :=
    fun x ↦ by
      change partialDeriv 0 (fun y ↦ Complex.ofRealCLM (Real.sin (y 0))) x = _
      rw [partialDeriv_comp_clm Complex.ofRealCLM (hsinR x) 0,
        partialDeriv_comp_real (Real.hasDerivAt_sin (x 0)) (hp0 x) 0, partialDeriv_coord]
      simp
  have hV₁_iso : ∀ x : Fin 1 → ℝ, (V₁ x)ᴴ * V₁ x = 1 := fun x ↦ by
    ext i j; fin_cases i; fin_cases j
    simp [V₁, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hU₁_unit : ∀ x : Fin 1 → ℝ, (U₁ x)ᴴ * U₁ x = 1 := fun x ↦ by
    have hcs : (Real.cos (x 0) : ℂ) ^ 2 + (Real.sin (x 0) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (x 0)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, U₁,
        Matrix.of_apply, Complex.star_def, map_neg, Complex.conj_ofReal, Matrix.one_apply]
    · simp only [ite_true]; linear_combination hcs
    · simp only [show ¬((⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩) by decide, ite_false]; ring
    · simp only [show ¬((⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) by decide, ite_false]; ring
    · simp only [ite_true]; linear_combination hcs
  have hVanish : ∀ x : Fin 1 → ℝ,
      (V₁ x)ᴴ * ((U₁ x)ᴴ * partialDeriv 0 U₁ x) * V₁ x = 0 := fun x ↦ by
    ext i j; fin_cases i; fin_cases j
    have hd00 : partialDeriv 0 U₁ x 0 0 = -((Real.sin (x 0) : ℂ)) := by
      rw [partialDeriv_matrix_apply (hU₁d x) 0 0 0]; exact hd_cos x
    have hd10 : partialDeriv 0 U₁ x 1 0 = (Real.cos (x 0) : ℂ) := by
      rw [partialDeriv_matrix_apply (hU₁d x) 0 1 0]; exact hd_sin x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, V₁, Matrix.of_apply,
      Matrix.zero_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false, star_one, star_zero,
      mul_one, mul_zero, zero_mul, add_zero]
    rw [hd00, hd10]
    simp only [U₁, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    ring
  have hpot : ∀ x : Fin 1 → ℝ, potOfFrame V₂ 0 x = potOfFrame V₁ 0 x := fun x ↦
    frame_leftMul_pot_eq (hV₁d x) (hU₁d x) (hU₁_unit x) (hVanish x)
  refine ⟨fun x ↦ ⟨hV₁_iso x, hU₁_unit x, frame_leftMul_iso (hV₁_iso x) (hU₁_unit x)⟩,
    hVanish, hpot, ?_⟩
  have hS₁ : shapeOp V₁ 0 0 = 0 := by
    have hRconst : rotatingBlade V₁ = fun _ ↦ rotatingBlade V₁ 0 := by
      funext y; simp [rotatingBlade_def, proj_def, V₁]
    rw [shapeOp_def, hRconst, partialDeriv_const, Matrix.mul_zero, smul_zero]
  have hR₂ : rotatingBlade V₂ = fun y ↦ Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (Real.cos (2 * y 0) : ℂ)
      | ⟨0, _⟩, ⟨1, _⟩ => (Real.sin (2 * y 0) : ℂ)
      | ⟨1, _⟩, ⟨0, _⟩ => (Real.sin (2 * y 0) : ℂ)
      | ⟨1, _⟩, ⟨1, _⟩ => -(Real.cos (2 * y 0) : ℂ) := by
    funext y
    rw [rotatingBlade_def, proj_def]
    have hV₂y : V₂ y = Matrix.of fun i _ ↦
        match i with
        | ⟨0, _⟩ => (Real.cos (y 0) : ℂ)
        | ⟨1, _⟩ => (Real.sin (y 0) : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [V₂, U₁, V₁, Matrix.mul_apply]
    rw [hV₂y]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_one, Complex.star_def, Complex.conj_ofReal,
        smul_eq_mul]
    · simp only [ite_true]
      rw [show (2 : ℂ) * ((Real.cos (y 0) : ℂ) * (Real.cos (y 0) : ℂ)) - 1 =
        ((2 * Real.cos (y 0) ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring, ← Real.cos_two_mul]
    · simp only [show ¬((⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩) by decide, ite_false,
        sub_zero]
      rw [show (2 : ℂ) * ((Real.cos (y 0) : ℂ) * (Real.sin (y 0) : ℂ)) =
        ((2 * Real.sin (y 0) * Real.cos (y 0) : ℝ) : ℂ) by push_cast; ring, ← Real.sin_two_mul]
    · simp only [show ¬((⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) by decide, ite_false,
        sub_zero]
      rw [show (2 : ℂ) * ((Real.sin (y 0) : ℂ) * (Real.cos (y 0) : ℂ)) =
        ((2 * Real.sin (y 0) * Real.cos (y 0) : ℝ) : ℂ) by push_cast; ring, ← Real.sin_two_mul]
    · simp only [ite_true]
      have hcos2 : 1 - 2 * Real.sin (y 0) ^ 2 = Real.cos (2 * y 0) := by
        rw [Real.cos_two_mul']
        linear_combination -(Real.cos_sq_add_sin_sq (y 0))
      rw [show (2 : ℂ) * ((Real.sin (y 0) : ℂ) * (Real.sin (y 0) : ℂ)) - 1 =
        -((1 - 2 * Real.sin (y 0) ^ 2 : ℝ) : ℂ) by push_cast; ring, hcos2]
  have hR₂d : DifferentiableAt ℝ (rotatingBlade V₂) 0 := by
    have hV₂d : DifferentiableAt ℝ V₂ 0 := differentiableAt_matrix_mul (hU₁d 0) (hV₁d 0)
    exact differentiableAt_rotatingBlade hV₂d
  have h2_0 : DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ 2 * y 0) 0 := (hp0 0).const_mul 2
  have hdR₂01 : partialDeriv 0 (rotatingBlade V₂) 0 0 1 = 2 := by
    rw [partialDeriv_matrix_apply hR₂d 0 0 1]
    have hfn : (fun y : Fin 1 → ℝ ↦ rotatingBlade V₂ y 0 1) =
        fun y ↦ Complex.ofRealCLM (Real.sin (2 * y 0)) := funext fun y ↦ by rw [hR₂]; rfl
    have hsin2 : DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ Real.sin (2 * y 0)) 0 :=
      h2_0.sin
    have hd2 : partialDeriv 0 (fun y : Fin 1 → ℝ ↦ 2 * y 0) 0 = 2 := by
      simpa only [smul_eq_mul, partialDeriv_coord, ite_true, mul_one] using
        partialDeriv_const_smul (2 : ℝ) (hp0 0) 0
    rw [hfn, partialDeriv_comp_clm Complex.ofRealCLM hsin2 0,
      partialDeriv_comp_real (Real.hasDerivAt_sin (2 * (0 : Fin 1 → ℝ) 0)) h2_0 0, hd2]
    simp
  have hR₂0 : rotatingBlade V₂ 0 0 0 = 1 ∧ rotatingBlade V₂ 0 0 1 = 0 := by
    rw [hR₂]; simp
  have hdR₂11 : partialDeriv 0 (rotatingBlade V₂) 0 1 1 = 0 := by
    rw [partialDeriv_matrix_apply hR₂d 0 1 1]
    have hfn : (fun y : Fin 1 → ℝ ↦ rotatingBlade V₂ y 1 1) =
        fun y ↦ -(Complex.ofRealCLM (Real.cos (2 * y 0))) := funext fun y ↦ by rw [hR₂]; rfl
    have hcos2 : DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ Real.cos (2 * y 0)) 0 :=
      h2_0.cos
    rw [hfn, partialDeriv_neg, partialDeriv_comp_clm Complex.ofRealCLM hcos2 0,
      partialDeriv_comp_real (Real.hasDerivAt_cos (2 * (0 : Fin 1 → ℝ) 0)) h2_0 0]
    simp
  intro heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
  rw [hS₁, shapeOp_def, Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    hR₂0.1, hR₂0.2, hdR₂01, hdR₂11] at h01
  simp only [smul_eq_mul, one_mul, mul_zero, add_zero] at h01
  have hI : (-I : ℂ) = 0 := by linear_combination h01
  exact Complex.I_ne_zero (neg_eq_zero.mp hI)

end ShapeGauge

end Papers.arxiv_2210_08222.YangMills
