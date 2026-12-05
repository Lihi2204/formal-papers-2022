module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.ScalarQCQP

/-!
# Semidefinite Relaxations and Exactness for Scalar QCQP (S-QCQP)

Formulation and exactness proofs for the semidefinite (Shor) relaxation `(SDP)` and the
Ben-Tal–den Hertog convex quadratic relaxation `(SDP2)` of diagonal and scalar QCQP problems from
Sections 1 and 5.1–5.2 of Bednarczuk and Bruccola (`arXiv:2206.00618v1`):

1. **Shor SDP relaxation (`SDPRelaxation`) and diagonal reduction
   (`Theorem 10`)**:
   - Canonical Shor block matrix `shorMatrix X x = [1, xᵀ; x, X]` and `IsDiagMatrix`.
   - Equivalence `posSemidef_shorMatrix_iff`:
     `(shorMatrix X x).PosSemidef ↔ (X - vecMulVec x x).PosSemidef`.
   - Lower-bound property of `(SDP)` for general QCQP (`QCQP.sdp_lower_bound`, Introduction
     line 197): any Shor global minimum gives a lower bound on every feasible primal objective
     value.
   - Exact equivalence between the Shor `(SDP)` relaxation and the `(x, y)` quadratic relaxation
     `\eqref{benSDP}` for diagonal QCQPs (`DiagQCQP.exists_sdpFeasible_of_benSDPFeasible`,
     `DiagQCQP.toBenSDP_feasible_of_sdpFeasible`,
     `DiagQCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin`,
     `QCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin_of_isDiagonal`, and
     `QCQP.exists_isSDPGlobalMin_iff_exists_isBenSDPGlobalMin_of_isDiagonal`), and the
     resulting Remark 4 implication that exactness of `(SDP2)` implies exactness of `(SDP)`
     for any diagonal QCQP (`DiagQCQP.sdp_exact_of_benSDP_exact`,
     `QCQP.sdp_exact_of_isDiagonal_benSDP_exact`).
2. **Exactness of `(SDP2)` and `(SDP)` for S-QCQP** (`Theorem 11`,
   Remarks 4 & 5):
   - Convexity and KKT optimality sufficiency for `\eqref{benSDP}` (`ScalarQCQP.IsBenSDPKKT`,
     `ScalarQCQP.isBenSDPGlobalMin_of_isBenSDPKKT`).
   - Exactness of `(SDP2)` for S-QCQP under `m + 1 < n` and Slater's condition
     (`ScalarQCQP.benSDP_exact`): if `xStar` is a global minimizer of `P : ScalarQCQP n m`, then
     `(xStar, fun i ↦ xStar i ^ 2)` is a global minimizer of `P`'s `(SDP2)` relaxation with equal
     objective value.
   - Exactness of the Shor `(SDP)` relaxation (`ScalarQCQP.sdp_exact`, Remark 4; see also
     `DiagQCQP.sdp_exact_of_benSDP_exact` and `QCQP.sdp_exact_of_isDiagonal_benSDP_exact` for
     general diagonal QCQPs): `(xStar * xStarᵀ, xStar)` is a global minimizer of `P`'s Shor
     `(SDP)` relaxation with equal objective value.
   - Rank-one recovery from a positive multiplier (`ScalarQCQP.benSDP_exact_of_isBenSDPKKT_pos`
     and the general `ν : n → ℝ` version `ScalarQCQP.benSDP_exact_of_isBenSDPKKT_exists_pos`,
     Remark 5 `\label{feasibsol}`): if `(xBar, yBar)` satisfies the `(SDP2)` KKT conditions with
     `0 < ν i₀` for some `i₀`, then all `ν i` are equal and positive, `yBar i = xBar i ^ 2`, and
     `xBar` is feasible and globally optimal for the original S-QCQP.
   - Section 5 objective-constant counterexample (`exists_written_benSDP_obj_ne_sqcqp_obj`) and
     unconditional non-degenerate exactness witness (`exists_benSDP_exact_witness`).

## Main declarations

- `Papers.arxiv_2206_00618.IsDiagMatrix`, `Papers.arxiv_2206_00618.shorMatrix`,
  `Papers.arxiv_2206_00618.isSymm_shorMatrix_iff`,
  `Papers.arxiv_2206_00618.posSemidef_shorMatrix_iff`.
- `Papers.arxiv_2206_00618.QCQP.IsDiagonal`,
  `Papers.arxiv_2206_00618.QCQP.IsSDPFeasible`, `Papers.arxiv_2206_00618.QCQP.sdpObj`,
  `Papers.arxiv_2206_00618.QCQP.IsSDPGlobalMin`,
  `Papers.arxiv_2206_00618.QCQP.sdp_lower_bound`,
  `Papers.arxiv_2206_00618.QCQP.toDiagQCQP`,
  `Papers.arxiv_2206_00618.QCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin_of_isDiagonal`,
  `Papers.arxiv_2206_00618.QCQP.exists_isSDPGlobalMin_iff_exists_isBenSDPGlobalMin_of_isDiagonal`,
  `Papers.arxiv_2206_00618.QCQP.sdp_exact_of_isDiagonal_benSDP_exact`.
- `Papers.arxiv_2206_00618.DiagQuadFunc`, `Papers.arxiv_2206_00618.DiagQCQP`,
  `Papers.arxiv_2206_00618.DiagQCQP.IsBenSDPFeasible`,
  `Papers.arxiv_2206_00618.DiagQCQP.benSDPObj`,
  `Papers.arxiv_2206_00618.DiagQCQP.IsBenSDPGlobalMin`,
  `Papers.arxiv_2206_00618.DiagQCQP.exists_sdpFeasible_of_benSDPFeasible`,
  `Papers.arxiv_2206_00618.DiagQCQP.toBenSDP_feasible_of_sdpFeasible`,
  `Papers.arxiv_2206_00618.DiagQCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin`,
  `Papers.arxiv_2206_00618.DiagQCQP.sdp_exact_of_benSDP_exact`.
- `Papers.arxiv_2206_00618.ScalarQCQP.IsBenSDPKKT`,
  `Papers.arxiv_2206_00618.ScalarQCQP.isBenSDPGlobalMin_of_isBenSDPKKT`,
  `Papers.arxiv_2206_00618.ScalarQCQP.benSDP_exact`,
  `Papers.arxiv_2206_00618.ScalarQCQP.sdp_exact`,
  `Papers.arxiv_2206_00618.ScalarQCQP.benSDP_exact_of_isBenSDPKKT_pos`,
  `Papers.arxiv_2206_00618.ScalarQCQP.benSDP_exact_of_isBenSDPKKT_exists_pos`.
- `Papers.arxiv_2206_00618.exists_written_benSDP_obj_ne_sqcqp_obj`,
  `Papers.arxiv_2206_00618.exists_benSDP_exact_witness`.

## Source correspondence

`BednarczukBruccola.tex` (`arXiv:2206.00618v1`), Sections 1 and 5:
- Introduction (line 197): `QCQP.sdp_lower_bound`.
- `\eqref{SDP}`, `\eqref{benSDP}`, `\label{sdpsocp}` (Theorem 10) and Remark 4 (diagonal QCQP):
  `shorMatrix`, `QCQP.IsSDPGlobalMin`, `DiagQCQP.IsBenSDPGlobalMin`,
  `DiagQCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin`,
  `QCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin_of_isDiagonal`,
  `QCQP.exists_isSDPGlobalMin_iff_exists_isBenSDPGlobalMin_of_isDiagonal`,
  `DiagQCQP.sdp_exact_of_benSDP_exact`, `QCQP.sdp_exact_of_isDiagonal_benSDP_exact`.
- `\eqref{kktoap21}`–`\eqref{kktoap26}`, `\label{exactness}` (Theorem 11), Remark 4 (S-QCQP):
  `ScalarQCQP.IsBenSDPKKT`, `ScalarQCQP.benSDP_exact`, `ScalarQCQP.sdp_exact`.
- `\label{feasibsol}` (Remark 5): `ScalarQCQP.benSDP_exact_of_isBenSDPKKT_pos`,
  `ScalarQCQP.benSDP_exact_of_isBenSDPKKT_exists_pos`.

## Formalization notes

- In `\eqref{SDP}` and `\eqref{benSDP}` (lines 796 and 809–821), the paper omits the objective
  constant `c_J` from the written relaxation objectives while stating in Theorem 11 (line 885) that
  the objective values match `J(x*)`; see `Papers/arxiv_2206_00618/README.md`
  (`## Formalization Notes`) and `exists_written_benSDP_obj_ne_sqcqp_obj`.
- As in Theorem 9 (`ScalarQCQP.lean`), Assumption 2 stated in
  Theorem 11 is not required in the proof.
-/

public section

noncomputable section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2206_00618

/-! ### Shor Matrix and Schur-Complement Equivalence -/

section Shor

/-- Predicate characterizing diagonal square matrices (`A i j = 0` for `i ≠ j`). -/
@[expose]
def IsDiagMatrix {n : Type*} (A : Matrix n n ℝ) : Prop :=
  ∀ ⦃i j : n⦄, i ≠ j → A i j = 0

/-- Definitional unfolding of `IsDiagMatrix`. -/
lemma isDiagMatrix_def {n : Type*} (A : Matrix n n ℝ) :
    IsDiagMatrix A = ∀ ⦃i j : n⦄, i ≠ j → A i j = 0 :=
  rfl

/-- Characterization of `IsDiagMatrix`. -/
@[simp, grind =]
lemma isDiagMatrix_iff {n : Type*} (A : Matrix n n ℝ) :
    IsDiagMatrix A ↔ ∀ ⦃i j : n⦄, i ≠ j → A i j = 0 :=
  Iff.rfl

/-- `Matrix.diagonal d` satisfies `IsDiagMatrix`. -/
lemma isDiagMatrix_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    IsDiagMatrix (Matrix.diagonal d) := fun i j hij ↦ by
  simp [Matrix.diagonal_apply_ne d hij]

/-- The Shor lifted symmetric block matrix `[[1, xᵀ], [x, X]]` on `Unit ⊕ n`. -/
@[expose]
def shorMatrix {n : Type*} (X : Matrix n n ℝ) (x : n → ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ j ↦ x j)
    (Matrix.of fun i _ ↦ x i) X

/-- Definitional unfolding of `shorMatrix`. -/
lemma shorMatrix_def {n : Type*} (X : Matrix n n ℝ) (x : n → ℝ) :
    shorMatrix X x =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ j ↦ x j)
        (Matrix.of fun i _ ↦ x i) X :=
  rfl

/-- Entrywise evaluation of `shorMatrix`. -/
@[simp, grind =]
lemma shorMatrix_inl_inl {n : Type*} (X : Matrix n n ℝ) (x : n → ℝ) (u v : Unit) :
    shorMatrix X x (Sum.inl u) (Sum.inl v) = 1 :=
  rfl

@[simp, grind =]
lemma shorMatrix_inl_inr {n : Type*} (X : Matrix n n ℝ) (x : n → ℝ) (u : Unit) (j : n) :
    shorMatrix X x (Sum.inl u) (Sum.inr j) = x j :=
  rfl

@[simp, grind =]
lemma shorMatrix_inr_inl {n : Type*} (X : Matrix n n ℝ) (x : n → ℝ) (i : n) (v : Unit) :
    shorMatrix X x (Sum.inr i) (Sum.inl v) = x i :=
  rfl

@[simp, grind =]
lemma shorMatrix_inr_inr {n : Type*} (X : Matrix n n ℝ) (x : n → ℝ) (i j : n) :
    shorMatrix X x (Sum.inr i) (Sum.inr j) = X i j :=
  rfl

/-- `shorMatrix X x` is symmetric if and only if `X` is symmetric. -/
lemma isSymm_shorMatrix_iff {n : Type*} (X : Matrix n n ℝ) (x : n → ℝ) :
    (shorMatrix X x).IsSymm ↔ X.IsSymm := by
  constructor
  · intro h
    ext i j
    exact h.apply (Sum.inr i) (Sum.inr j)
  · intro h
    ext (u | i) (v | j) <;> simp [h.apply]

/-- Quadratic-form Schur identity for `shorMatrix X x`:
`(t ⊕ᵥ y) ⬝ᵥ shorMatrix X x *ᵥ (t ⊕ᵥ y) = (t () + x ⬝ᵥ y)² + y ⬝ᵥ (X - vecMulVec x x) *ᵥ y`. -/
private lemma sumElim_dotProduct_shorMatrix_mulVec {n : Type*} [Fintype n]
    (X : Matrix n n ℝ) (x : n → ℝ) (t : Unit → ℝ) (y : n → ℝ) :
    (t ⊕ᵥ y) ⬝ᵥ shorMatrix X x *ᵥ (t ⊕ᵥ y) =
      (t () + x ⬝ᵥ y) ^ 2 + y ⬝ᵥ (X - Matrix.vecMulVec x x) *ᵥ y := by
  rw [shorMatrix_def, Matrix.fromBlocks_mulVec]
  have hsum_elim : ∀ (a c : Unit → ℝ) (b d : n → ℝ),
      (a ⊕ᵥ b) ⬝ᵥ (c ⊕ᵥ d) = a ⬝ᵥ c + b ⬝ᵥ d := fun a c b d ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hsum_elim]
  have h1 : (1 : Matrix Unit Unit ℝ) *ᵥ t = t := Matrix.one_mulVec t
  have h2 : (Matrix.of fun (_ : Unit) j ↦ x j) *ᵥ y = fun _ ↦ x ⬝ᵥ y := by
    ext u; simp [Matrix.mulVec, dotProduct]
  have h3 : (Matrix.of fun i (_ : Unit) ↦ x i) *ᵥ t = t () • x := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  have h4 : y ⬝ᵥ (Matrix.vecMulVec x x) *ᵥ y = (x ⬝ᵥ y) ^ 2 := by
    simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
    have hs : ∑ i : n, y i * ∑ j : n, x i * x j * y j =
        (∑ i : n, x i * y i) * ∑ j : n, x j * y j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hs, sq]
  have hcomp_l : (t ⊕ᵥ y) ∘ Sum.inl = t := rfl
  have hcomp_r : (t ⊕ᵥ y) ∘ Sum.inr = y := rfl
  rw [hcomp_l, hcomp_r, h1, h2, h3, dotProduct_add, dotProduct_add, Matrix.sub_mulVec,
    dotProduct_sub, h4]
  have hd_u : t ⬝ᵥ t = t () * t () := by
    simp [dotProduct]
  have hd_xy : t ⬝ᵥ (fun _ : Unit ↦ x ⬝ᵥ y) = t () * (x ⬝ᵥ y) := by
    simp [dotProduct]
  have hd_yx : y ⬝ᵥ (t () • x) = t () * (x ⬝ᵥ y) := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm y x]
  rw [hd_u, hd_xy, hd_yx]
  ring

/-- **Shor Schur-complement equivalence**: `shorMatrix X x` is positive semidefinite if and only if
`X - x xᵀ` is positive semidefinite (hence symmetric). -/
theorem posSemidef_shorMatrix_iff {n : Type*} [Finite n] (X : Matrix n n ℝ) (x : n → ℝ) :
    (shorMatrix X x).PosSemidef ↔ (X - Matrix.vecMulVec x x).PosSemidef := by
  have := Fintype.ofFinite n
  have hvec_symm : (Matrix.vecMulVec x x).IsSymm := by
    ext i j; simp [Matrix.vecMulVec, mul_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hHerm, hquad⟩
    have hX : X.IsSymm := (isSymm_shorMatrix_iff X x).mp (Matrix.isHermitian_iff_isSymm.mp hHerm)
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hX.sub hvec_symm), fun y ↦ ?_⟩
    have htest := hquad ((fun _ ↦ -(x ⬝ᵥ y)) ⊕ᵥ y)
    simp only [star_trivial] at htest ⊢
    rw [sumElim_dotProduct_shorMatrix_mulVec] at htest
    simpa [add_neg_cancel] using htest
  · rintro ⟨hHerm, hquad⟩
    have hsub_symm : (X - Matrix.vecMulVec x x).IsSymm := Matrix.isHermitian_iff_isSymm.mp hHerm
    have hX : X.IsSymm := by
      have : X = (X - Matrix.vecMulVec x x) + Matrix.vecMulVec x x := by abel
      rw [this]
      exact hsub_symm.add hvec_symm
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((isSymm_shorMatrix_iff X x).mpr hX), fun z ↦ ?_⟩
    rw [← Sum.elim_comp_inl_inr z]
    simp only [star_trivial]
    rw [sumElim_dotProduct_shorMatrix_mulVec]
    exact add_nonneg (sq_nonneg _) (by simpa using hquad (z ∘ Sum.inr))

/-- Every diagonal entry satisfies `xᵢ² ≤ Xᵢᵢ` when `(shorMatrix X x).PosSemidef`. -/
lemma sq_le_diag_of_posSemidef_shorMatrix {n : Type*} [Finite n] {X : Matrix n n ℝ} {x : n → ℝ}
    (hpsd : (shorMatrix X x).PosSemidef) (i : n) :
    x i ^ 2 ≤ X i i := by
  classical
  have := Fintype.ofFinite n
  have hsub := (posSemidef_shorMatrix_iff X x).mp hpsd
  have hi := hsub.dotProduct_mulVec_nonneg (Pi.single i 1)
  have heval : Pi.single i (1 : ℝ) ⬝ᵥ (X - Matrix.vecMulVec x x) *ᵥ Pi.single i 1 =
      X i i - x i ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec, Pi.single_apply, sq]
  have hi' : 0 ≤ Pi.single i (1 : ℝ) ⬝ᵥ (X - Matrix.vecMulVec x x) *ᵥ Pi.single i 1 := by
    simpa only [star_trivial] using hi
  linarith

/-- Rank-one matrix `x xᵀ = vecMulVec x x` gives a positive semidefinite `shorMatrix (x xᵀ) x`. -/
lemma posSemidef_shorMatrix_vecMulVec {n : Type*} [Finite n] (x : n → ℝ) :
    (shorMatrix (Matrix.vecMulVec x x) x).PosSemidef := by
  rw [posSemidef_shorMatrix_iff, sub_self]
  exact Matrix.PosSemidef.zero

/-- Trace inner product `Tr(A X)` for a diagonal matrix `A` equals `∑ i, A i i * X i i`. -/
lemma trace_mul_of_isDiag {n : Type*} [Fintype n] {A X : Matrix n n ℝ} (hA : IsDiagMatrix A) :
    Matrix.trace (A * X) = ∑ i : n, A i i * X i i := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rw [hA hj.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Trace inner product `Tr(A (x xᵀ))` equals `x ⬝ᵥ A *ᵥ x` when `A` is symmetric. -/
lemma trace_mul_vecMulVec {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm) (x : n → ℝ) :
    Matrix.trace (A * Matrix.vecMulVec x x) = x ⬝ᵥ A *ᵥ x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply j i]
  ring

end Shor

/-! ### General Shor SDP Relaxation and Diagonal `(SDP2)` Equivalence (Theorem 10) -/

section SDPRelaxation

variable {n m : Type*}

/-- Feasibility for the Shor SDP relaxation `\eqref{SDP}` of `P : QCQP n m`. -/
@[expose]
def QCQP.IsSDPFeasible [Fintype n] (P : QCQP n m) (X : Matrix n n ℝ) (x : n → ℝ) : Prop :=
  (shorMatrix X x).PosSemidef ∧
    ∀ k : m, Matrix.trace ((P.con k).quad * X) + 2 * ((P.con k).lin ⬝ᵥ x) + (P.con k).const ≤ 0

/-- Definitional unfolding of `QCQP.IsSDPFeasible`. -/
lemma QCQP.isSDPFeasible_def [Fintype n] (P : QCQP n m) (X : Matrix n n ℝ) (x : n → ℝ) :
    P.IsSDPFeasible X x =
      ((shorMatrix X x).PosSemidef ∧
        ∀ k : m,
          Matrix.trace ((P.con k).quad * X) + 2 * ((P.con k).lin ⬝ᵥ x) + (P.con k).const ≤ 0) :=
  rfl

/-- Characterization of `QCQP.IsSDPFeasible`. -/
@[simp, grind =]
lemma QCQP.isSDPFeasible_iff [Fintype n] (P : QCQP n m) (X : Matrix n n ℝ) (x : n → ℝ) :
    P.IsSDPFeasible X x ↔
      (shorMatrix X x).PosSemidef ∧
        ∀ k : m,
          Matrix.trace ((P.con k).quad * X) + 2 * ((P.con k).lin ⬝ᵥ x) + (P.con k).const ≤ 0 :=
  Iff.rfl

/-- Objective value `Tr(A_J X) + 2 b_Jᵀ x + c_J` of the Shor SDP relaxation `\eqref{SDP}`. -/
@[expose]
def QCQP.sdpObj [Fintype n] (P : QCQP n m) (X : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  Matrix.trace (P.obj.quad * X) + 2 * (P.obj.lin ⬝ᵥ x) + P.obj.const

/-- Definitional unfolding of `QCQP.sdpObj`. -/
lemma QCQP.sdpObj_def [Fintype n] (P : QCQP n m) :
    P.sdpObj = fun X x ↦ Matrix.trace (P.obj.quad * X) + 2 * (P.obj.lin ⬝ᵥ x) + P.obj.const :=
  rfl

/-- Evaluation of `QCQP.sdpObj`. -/
@[simp, grind =]
lemma QCQP.sdpObj_apply [Fintype n] (P : QCQP n m) (X : Matrix n n ℝ) (x : n → ℝ) :
    P.sdpObj X x = Matrix.trace (P.obj.quad * X) + 2 * (P.obj.lin ⬝ᵥ x) + P.obj.const :=
  rfl

/-- Rank-one lifting `(x xᵀ, x)` has exact objective value `P.obj.eval x`. -/
lemma QCQP.sdpObj_vecMulVec [Fintype n] (P : QCQP n m) (x : n → ℝ) :
    P.sdpObj (Matrix.vecMulVec x x) x = P.obj.eval x := by
  rw [QCQP.sdpObj_apply, trace_mul_vecMulVec P.obj.isSymm, QuadFunc.eval_apply]

/-- Any primal-feasible `x` lifts to an SDP-feasible pair `(x xᵀ, x)`. -/
lemma QCQP.isSDPFeasible_vecMulVec_of_isFeasible [Fintype n] (P : QCQP n m) {x : n → ℝ}
    (hx : P.IsFeasible x) :
    P.IsSDPFeasible (Matrix.vecMulVec x x) x := by
  refine ⟨posSemidef_shorMatrix_vecMulVec x, fun k ↦ ?_⟩
  rw [trace_mul_vecMulVec (P.con k).isSymm, ← QuadFunc.eval_apply]
  exact hx k

/-- Global optimality for the Shor SDP relaxation `\eqref{SDP}`. -/
@[expose]
def QCQP.IsSDPGlobalMin [Fintype n] (P : QCQP n m) (XStar : Matrix n n ℝ) (xStar : n → ℝ) : Prop :=
  P.IsSDPFeasible XStar xStar ∧
    ∀ (X : Matrix n n ℝ) (x : n → ℝ), P.IsSDPFeasible X x → P.sdpObj XStar xStar ≤ P.sdpObj X x

/-- Definitional unfolding of `QCQP.IsSDPGlobalMin`. -/
lemma QCQP.isSDPGlobalMin_def [Fintype n] (P : QCQP n m) (XStar : Matrix n n ℝ) (xStar : n → ℝ) :
    P.IsSDPGlobalMin XStar xStar =
      (P.IsSDPFeasible XStar xStar ∧
        ∀ (X : Matrix n n ℝ) (x : n → ℝ),
          P.IsSDPFeasible X x → P.sdpObj XStar xStar ≤ P.sdpObj X x) :=
  rfl

/-- Characterization of `QCQP.IsSDPGlobalMin`. -/
@[simp, grind =]
lemma QCQP.isSDPGlobalMin_iff [Fintype n] (P : QCQP n m) (XStar : Matrix n n ℝ) (xStar : n → ℝ) :
    P.IsSDPGlobalMin XStar xStar ↔
      P.IsSDPFeasible XStar xStar ∧
        ∀ (X : Matrix n n ℝ) (x : n → ℝ),
          P.IsSDPFeasible X x → P.sdpObj XStar xStar ≤ P.sdpObj X x :=
  Iff.rfl

/-- **Lower-bound property of the Shor `(SDP)` relaxation** (`BednarczukBruccola.tex`,
Introduction, line 197): even when `(SDP)` is not exact, any global minimizer `(X*, x*)` of
`\eqref{SDP}` satisfies `P.sdpObj X* x* ≤ P.obj.eval x` for every feasible primal point `x`. -/
theorem QCQP.sdp_lower_bound [Fintype n] (P : QCQP n m)
    {XStar : Matrix n n ℝ} {xStar x : n → ℝ}
    (hmin : P.IsSDPGlobalMin XStar xStar) (hx : P.IsFeasible x) :
    P.sdpObj XStar xStar ≤ P.obj.eval x := by
  calc
    P.sdpObj XStar xStar
        ≤ P.sdpObj (Matrix.vecMulVec x x) x :=
          hmin.2 _ _ (P.isSDPFeasible_vecMulVec_of_isFeasible hx)
    _ = P.obj.eval x := P.sdpObj_vecMulVec x

/-- A QCQP problem is diagonal if `A_J` and every `A_k` are diagonal matrices. -/
@[expose]
def QCQP.IsDiagonal (P : QCQP n m) : Prop :=
  IsDiagMatrix P.obj.quad ∧ ∀ k : m, IsDiagMatrix (P.con k).quad

/-- Definitional unfolding of `QCQP.IsDiagonal`. -/
lemma QCQP.isDiagonal_def (P : QCQP n m) :
    P.IsDiagonal = (IsDiagMatrix P.obj.quad ∧ ∀ k : m, IsDiagMatrix (P.con k).quad) :=
  rfl

/-- Characterization of `QCQP.IsDiagonal`. -/
@[simp, grind =]
lemma QCQP.isDiagonal_iff (P : QCQP n m) :
    P.IsDiagonal ↔ IsDiagMatrix P.obj.quad ∧ ∀ k : m, IsDiagMatrix (P.con k).quad :=
  Iff.rfl

/-- A diagonal quadratic functional `f(x) = ∑ i, α_i x_i² + 2 bᵀ x + c`. -/
@[ext]
structure DiagQuadFunc (n : Type*) where
  /-- The diagonal entries `α ∈ ℝⁿ`. -/
  diagCoeff : n → ℝ
  /-- The linear coefficient vector `b ∈ ℝⁿ`. -/
  lin : n → ℝ
  /-- The constant term `c ∈ ℝ`. -/
  const : ℝ

/-- Conversion of a `DiagQuadFunc` to a `QuadFunc` with matrix `Matrix.diagonal diagCoeff`. -/
@[expose]
def DiagQuadFunc.toQuadFunc [DecidableEq n] (f : DiagQuadFunc n) : QuadFunc n where
  quad := Matrix.diagonal f.diagCoeff
  isSymm := Matrix.isSymm_diagonal f.diagCoeff
  lin := f.lin
  const := f.const

@[simp, grind =]
lemma DiagQuadFunc.toQuadFunc_quad [DecidableEq n] (f : DiagQuadFunc n) :
    f.toQuadFunc.quad = Matrix.diagonal f.diagCoeff := rfl

@[simp, grind =]
lemma DiagQuadFunc.toQuadFunc_lin [DecidableEq n] (f : DiagQuadFunc n) :
    f.toQuadFunc.lin = f.lin := rfl

@[simp, grind =]
lemma DiagQuadFunc.toQuadFunc_const [DecidableEq n] (f : DiagQuadFunc n) :
    f.toQuadFunc.const = f.const := rfl

/-- A diagonal QCQP problem (`\eqref{benP1}`): objective and constraints have diagonal matrices. -/
@[ext]
structure DiagQCQP (n m : Type*) where
  /-- The diagonal quadratic objective. -/
  obj : DiagQuadFunc n
  /-- The family of diagonal quadratic constraints. -/
  con : m → DiagQuadFunc n

/-- Embedding of `DiagQCQP` into `QCQP`. -/
@[expose]
def DiagQCQP.toQCQP [DecidableEq n] (P : DiagQCQP n m) : QCQP n m where
  obj := P.obj.toQuadFunc
  con := fun k ↦ (P.con k).toQuadFunc

@[simp, grind =]
lemma DiagQCQP.toQCQP_obj [DecidableEq n] (P : DiagQCQP n m) :
    P.toQCQP.obj = P.obj.toQuadFunc := rfl

@[simp, grind =]
lemma DiagQCQP.toQCQP_con [DecidableEq n] (P : DiagQCQP n m) (k : m) :
    P.toQCQP.con k = (P.con k).toQuadFunc := rfl

/-- Every `DiagQCQP` converted to `QCQP` is diagonal. -/
lemma DiagQCQP.isDiagonal_toQCQP [DecidableEq n] (P : DiagQCQP n m) :
    P.toQCQP.IsDiagonal :=
  ⟨isDiagMatrix_diagonal _, fun _ ↦ isDiagMatrix_diagonal _⟩

/-- Extract the diagonal data of a `QuadFunc` as a `DiagQuadFunc`. -/
@[expose]
def QuadFunc.toDiagQuadFunc (f : QuadFunc n) : DiagQuadFunc n where
  diagCoeff := Matrix.diag f.quad
  lin := f.lin
  const := f.const

@[simp, grind =]
lemma QuadFunc.toDiagQuadFunc_diagCoeff (f : QuadFunc n) :
    f.toDiagQuadFunc.diagCoeff = Matrix.diag f.quad := rfl

@[simp, grind =]
lemma QuadFunc.toDiagQuadFunc_lin (f : QuadFunc n) :
    f.toDiagQuadFunc.lin = f.lin := rfl

@[simp, grind =]
lemma QuadFunc.toDiagQuadFunc_const (f : QuadFunc n) :
    f.toDiagQuadFunc.const = f.const := rfl

/-- Extract the diagonal part of a general `QCQP` as a `DiagQCQP`. -/
@[expose]
def QCQP.toDiagQCQP (P : QCQP n m) : DiagQCQP n m where
  obj := P.obj.toDiagQuadFunc
  con := fun k ↦ (P.con k).toDiagQuadFunc

@[simp, grind =]
lemma QCQP.toDiagQCQP_obj (P : QCQP n m) :
    P.toDiagQCQP.obj = P.obj.toDiagQuadFunc := rfl

@[simp, grind =]
lemma QCQP.toDiagQCQP_con (P : QCQP n m) (k : m) :
    P.toDiagQCQP.con k = (P.con k).toDiagQuadFunc := rfl

/-- If `P : QCQP n m` is diagonal, then `P.toDiagQCQP.toQCQP = P`. -/
lemma QCQP.toDiagQCQP_toQCQP_of_isDiagonal [DecidableEq n] (P : QCQP n m)
    (hdiag : P.IsDiagonal) :
    P.toDiagQCQP.toQCQP = P := by
  have hq : ∀ f : QuadFunc n, IsDiagMatrix f.quad → f.toDiagQuadFunc.toQuadFunc = f := by
    intro f hf
    ext i j
    · by_cases hij : i = j
      · subst hij; simp [QuadFunc.toDiagQuadFunc]
      · simp [QuadFunc.toDiagQuadFunc, Matrix.diagonal_apply_ne _ hij, hf hij]
    · rfl
    · rfl
  exact QCQP.ext (hq P.obj hdiag.1) (funext fun k ↦ hq (P.con k) (hdiag.2 k))

section

variable [Fintype n]

/-- Feasibility for the Ben-Tal–den Hertog relaxation `\eqref{benSDP}` of a `DiagQCQP`:
`α_k ⬝ᵥ y + 2 (b_k ⬝ᵥ x) + c_k ≤ 0` for all `k` and `x_i² - y_i ≤ 0` for all `i`. -/
@[expose]
def DiagQCQP.IsBenSDPFeasible (P : DiagQCQP n m) (x y : n → ℝ) : Prop :=
  (∀ k : m, (P.con k).diagCoeff ⬝ᵥ y + 2 * ((P.con k).lin ⬝ᵥ x) + (P.con k).const ≤ 0) ∧
    ∀ i : n, x i ^ 2 - y i ≤ 0

/-- Definitional unfolding of `DiagQCQP.IsBenSDPFeasible`. -/
lemma DiagQCQP.isBenSDPFeasible_def (P : DiagQCQP n m) (x y : n → ℝ) :
    P.IsBenSDPFeasible x y =
      ((∀ k : m, (P.con k).diagCoeff ⬝ᵥ y + 2 * ((P.con k).lin ⬝ᵥ x) + (P.con k).const ≤ 0) ∧
        ∀ i : n, x i ^ 2 - y i ≤ 0) :=
  rfl

/-- Characterization of `DiagQCQP.IsBenSDPFeasible`. -/
@[simp, grind =]
lemma DiagQCQP.isBenSDPFeasible_iff (P : DiagQCQP n m) (x y : n → ℝ) :
    P.IsBenSDPFeasible x y ↔
      (∀ k : m, (P.con k).diagCoeff ⬝ᵥ y + 2 * ((P.con k).lin ⬝ᵥ x) + (P.con k).const ≤ 0) ∧
        ∀ i : n, x i ^ 2 - y i ≤ 0 :=
  Iff.rfl

/-- Objective value `α_J ⬝ᵥ y + 2 (b_J ⬝ᵥ x) + c_J` of `\eqref{benSDP}`. -/
@[expose]
def DiagQCQP.benSDPObj (P : DiagQCQP n m) (x y : n → ℝ) : ℝ :=
  P.obj.diagCoeff ⬝ᵥ y + 2 * (P.obj.lin ⬝ᵥ x) + P.obj.const

/-- Definitional unfolding of `DiagQCQP.benSDPObj`. -/
lemma DiagQCQP.benSDPObj_def (P : DiagQCQP n m) :
    P.benSDPObj = fun x y ↦ P.obj.diagCoeff ⬝ᵥ y + 2 * (P.obj.lin ⬝ᵥ x) + P.obj.const :=
  rfl

/-- Evaluation of `DiagQCQP.benSDPObj`. -/
@[grind =]
lemma DiagQCQP.benSDPObj_apply (P : DiagQCQP n m) (x y : n → ℝ) :
    P.benSDPObj x y = P.obj.diagCoeff ⬝ᵥ y + 2 * (P.obj.lin ⬝ᵥ x) + P.obj.const :=
  rfl

/-- Global optimality for `\eqref{benSDP}`. -/
@[expose]
def DiagQCQP.IsBenSDPGlobalMin (P : DiagQCQP n m) (xStar yStar : n → ℝ) : Prop :=
  P.IsBenSDPFeasible xStar yStar ∧
    ∀ x y : n → ℝ, P.IsBenSDPFeasible x y → P.benSDPObj xStar yStar ≤ P.benSDPObj x y

/-- Definitional unfolding of `DiagQCQP.IsBenSDPGlobalMin`. -/
lemma DiagQCQP.isBenSDPGlobalMin_def (P : DiagQCQP n m) (xStar yStar : n → ℝ) :
    P.IsBenSDPGlobalMin xStar yStar =
      (P.IsBenSDPFeasible xStar yStar ∧
        ∀ x y : n → ℝ, P.IsBenSDPFeasible x y → P.benSDPObj xStar yStar ≤ P.benSDPObj x y) :=
  rfl

/-- Characterization of `DiagQCQP.IsBenSDPGlobalMin`. -/
@[simp, grind =]
lemma DiagQCQP.isBenSDPGlobalMin_iff (P : DiagQCQP n m) (xStar yStar : n → ℝ) :
    P.IsBenSDPGlobalMin xStar yStar ↔
      P.IsBenSDPFeasible xStar yStar ∧
        ∀ x y : n → ℝ, P.IsBenSDPFeasible x y → P.benSDPObj xStar yStar ≤ P.benSDPObj x y :=
  Iff.rfl

/-- Lifting a feasible `(x, y)` of `\eqref{benSDP}` to a feasible `(X, x)` of `\eqref{SDP}`
with identical objective value:
take `X = diag(y - x²) + x xᵀ`, so `X - x xᵀ = diag(y - x²) ⪰ 0` and `diag X = y`. -/
theorem DiagQCQP.exists_sdpFeasible_of_benSDPFeasible [DecidableEq n] (P : DiagQCQP n m)
    {x y : n → ℝ} (hben : P.IsBenSDPFeasible x y) :
    ∃ X : Matrix n n ℝ,
      P.toQCQP.IsSDPFeasible X x ∧ Matrix.diag X = y ∧ P.toQCQP.sdpObj X x = P.benSDPObj x y := by
  let X : Matrix n n ℝ := Matrix.diagonal (fun i ↦ y i - x i ^ 2) + Matrix.vecMulVec x x
  have hdiag : Matrix.diag X = y := by
    ext i
    simp [X, Matrix.vecMulVec, sq]
  have hpsd : (shorMatrix X x).PosSemidef := by
    rw [posSemidef_shorMatrix_iff]
    have hdiff : X - Matrix.vecMulVec x x = Matrix.diagonal (fun i ↦ y i - x i ^ 2) := by
      dsimp [X]; abel
    rw [hdiff, Matrix.posSemidef_diagonal_iff]
    intro i
    linarith [hben.2 i]
  have htr_obj : Matrix.trace (P.toQCQP.obj.quad * X) = P.obj.diagCoeff ⬝ᵥ y := by
    rw [trace_mul_of_isDiag P.isDiagonal_toQCQP.1]
    simp only [DiagQCQP.toQCQP_obj, DiagQuadFunc.toQuadFunc_quad, Matrix.diagonal_apply_eq,
      dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXi : X i i = y i := congr_fun hdiag i
    rw [hXi]
  have htr_con : ∀ k : m,
      Matrix.trace ((P.toQCQP.con k).quad * X) = (P.con k).diagCoeff ⬝ᵥ y := by
    intro k
    rw [trace_mul_of_isDiag (P.isDiagonal_toQCQP.2 k)]
    simp only [DiagQCQP.toQCQP_con, DiagQuadFunc.toQuadFunc_quad, Matrix.diagonal_apply_eq,
      dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXi : X i i = y i := congr_fun hdiag i
    rw [hXi]
  refine ⟨X, ⟨hpsd, fun k ↦ ?_⟩, hdiag, ?_⟩
  · rw [htr_con k]
    exact hben.1 k
  · simp only [QCQP.sdpObj_apply, DiagQCQP.benSDPObj_apply, htr_obj]
    rfl

/-- Projecting a feasible `(X, x)` of `\eqref{SDP}` to `y = diag X` gives a feasible `(x, y)` of
`\eqref{benSDP}` with identical objective value. -/
theorem DiagQCQP.toBenSDP_feasible_of_sdpFeasible [DecidableEq n] (P : DiagQCQP n m)
    {X : Matrix n n ℝ} {x : n → ℝ} (hsdp : P.toQCQP.IsSDPFeasible X x) :
    P.IsBenSDPFeasible x (Matrix.diag X) ∧ P.benSDPObj x (Matrix.diag X) = P.toQCQP.sdpObj X x := by
  have htr_obj : Matrix.trace (P.toQCQP.obj.quad * X) = P.obj.diagCoeff ⬝ᵥ Matrix.diag X := by
    rw [trace_mul_of_isDiag P.isDiagonal_toQCQP.1]
    simp [DiagQCQP.toQCQP_obj, DiagQuadFunc.toQuadFunc_quad, dotProduct]
  have htr_con : ∀ k : m,
      Matrix.trace ((P.toQCQP.con k).quad * X) = (P.con k).diagCoeff ⬝ᵥ Matrix.diag X := by
    intro k
    rw [trace_mul_of_isDiag (P.isDiagonal_toQCQP.2 k)]
    simp [DiagQCQP.toQCQP_con, DiagQuadFunc.toQuadFunc_quad, dotProduct]
  refine ⟨⟨fun k ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · have hk := hsdp.2 k
    rw [htr_con k] at hk
    exact hk
  · have hle := sq_le_diag_of_posSemidef_shorMatrix hsdp.1 i
    change x i ^ 2 - X i i ≤ 0
    linarith
  · simp only [QCQP.sdpObj_apply, DiagQCQP.benSDPObj_apply, htr_obj]
    rfl

/-- **Exact equivalence of global minima between `(SDP)` and `(SDP2)` for diagonal QCQP**:
`(x*, y*)` is a global minimizer of `\eqref{benSDP}` if and only if there exists `X*` with
`diag X* = y*` that is a global minimizer of `\eqref{SDP}`. -/
theorem DiagQCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin [DecidableEq n] (P : DiagQCQP n m)
    (xStar yStar : n → ℝ) :
    P.IsBenSDPGlobalMin xStar yStar ↔
      ∃ XStar : Matrix n n ℝ, Matrix.diag XStar = yStar ∧ P.toQCQP.IsSDPGlobalMin XStar xStar := by
  constructor
  · rintro ⟨hfeas_ben, hmin_ben⟩
    obtain ⟨XStar, hfeas_sdp, hdiag, hobj⟩ := P.exists_sdpFeasible_of_benSDPFeasible hfeas_ben
    refine ⟨XStar, hdiag, hfeas_sdp, fun X x hsdp ↦ ?_⟩
    obtain ⟨hben_xy, hobj_xy⟩ := P.toBenSDP_feasible_of_sdpFeasible hsdp
    rw [hobj, ← hobj_xy]
    exact hmin_ben x (Matrix.diag X) hben_xy
  · rintro ⟨XStar, rfl, hfeas_sdp, hmin_sdp⟩
    obtain ⟨hfeas_ben, hobj⟩ := P.toBenSDP_feasible_of_sdpFeasible hfeas_sdp
    refine ⟨hfeas_ben, fun x y hben ↦ ?_⟩
    obtain ⟨X, hX_sdp, _, hX_obj⟩ := P.exists_sdpFeasible_of_benSDPFeasible hben
    rw [hobj, ← hX_obj]
    exact hmin_sdp X x hX_sdp

/-- **Direct equivalence of global minima between `(SDP)` and `(SDP2)` for any diagonal `QCQP`**:
for `P : QCQP n m` satisfying `P.IsDiagonal`, `(x*, y*)` is a global minimizer of
`P.toDiagQCQP` if and only if there exists `X*` with `diag X* = y*` that is a global minimizer
of `P`'s Shor `(SDP)` relaxation. -/
theorem QCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin_of_isDiagonal
    (P : QCQP n m) (hdiag : P.IsDiagonal) (xStar yStar : n → ℝ) :
    P.toDiagQCQP.IsBenSDPGlobalMin xStar yStar ↔
      ∃ XStar : Matrix n n ℝ, Matrix.diag XStar = yStar ∧ P.IsSDPGlobalMin XStar xStar := by
  classical
  have heq : P.toDiagQCQP.toQCQP = P := P.toDiagQCQP_toQCQP_of_isDiagonal hdiag
  simpa only [heq] using P.toDiagQCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin xStar yStar

/-- **Existential equivalence of global minima between `(SDP)` and `(SDP2)` for diagonal `QCQP`**:
a diagonal `P : QCQP n m` admits an `(SDP)` global minimizer `(X*, x*)` if and only if
`P.toDiagQCQP` admits an `(SDP2)` global minimizer `(x*, y*)`. -/
theorem QCQP.exists_isSDPGlobalMin_iff_exists_isBenSDPGlobalMin_of_isDiagonal
    (P : QCQP n m) (hdiag : P.IsDiagonal) :
    (∃ (XStar : Matrix n n ℝ) (xStar : n → ℝ), P.IsSDPGlobalMin XStar xStar) ↔
      ∃ (xStar yStar : n → ℝ), P.toDiagQCQP.IsBenSDPGlobalMin xStar yStar := by
  constructor
  · rintro ⟨XStar, xStar, hmin⟩
    refine ⟨xStar, Matrix.diag XStar, ?_⟩
    exact (P.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin_of_isDiagonal
      hdiag xStar (Matrix.diag XStar)).mpr ⟨XStar, rfl, hmin⟩
  · rintro ⟨xStar, yStar, hmin⟩
    obtain ⟨XStar, _, hmin_sdp⟩ :=
      (P.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin_of_isDiagonal hdiag xStar yStar).mp hmin
    exact ⟨XStar, xStar, hmin_sdp⟩

end

/-- **Exactness of `(SDP)` from exactness of `(SDP2)` for diagonal QCQPs** (Remark 4):
if `xStar` is primal-feasible for `P.toQCQP` and `(xBar, yBar)` is a global minimizer of
`\eqref{benSDP}` whose objective value matches `P.toQCQP.obj.eval xStar`, then `xStar` is a
global minimizer of `P.toQCQP` and there exists `XBar` with `diag XBar = yBar` that is a global
minimizer of `\eqref{SDP}` with the same objective value. -/
theorem DiagQCQP.sdp_exact_of_benSDP_exact [DecidableEq n] [Fintype n] (P : DiagQCQP n m)
    {xStar xBar yBar : n → ℝ} (hfeas : P.toQCQP.IsFeasible xStar)
    (hben : P.IsBenSDPGlobalMin xBar yBar)
    (hval : P.benSDPObj xBar yBar = P.toQCQP.obj.eval xStar) :
    P.toQCQP.IsGlobalMin xStar ∧
      ∃ XBar : Matrix n n ℝ,
        Matrix.diag XBar = yBar ∧
          P.toQCQP.IsSDPGlobalMin XBar xBar ∧
            P.toQCQP.sdpObj XBar xBar = P.toQCQP.obj.eval xStar := by
  obtain ⟨XBar, hdiagX, hsdp⟩ :=
    (P.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin xBar yBar).mp hben
  have hobj : P.toQCQP.sdpObj XBar xBar = P.toQCQP.obj.eval xStar := by
    obtain ⟨_, hproj⟩ := P.toBenSDP_feasible_of_sdpFeasible hsdp.1
    rw [← hproj, hdiagX, hval]
  refine ⟨⟨hfeas, fun x hx ↦ ?_⟩, XBar, hdiagX, hsdp, hobj⟩
  rw [← hobj]
  exact P.toQCQP.sdp_lower_bound hsdp hx

/-- **Exactness of `(SDP)` from exactness of `(SDP2)` for any diagonal `QCQP`** (Remark 4):
for `P : QCQP n m` with `P.IsDiagonal`, if `xStar` is primal-feasible and `(xBar, yBar)` is a
global minimizer of `P.toDiagQCQP`'s `\eqref{benSDP}` relaxation with objective value equal to
`P.obj.eval xStar`, then `xStar` is a global minimizer of `P` and there exists `XBar` with
`diag XBar = yBar` that is a global minimizer of `P`'s Shor `(SDP)` relaxation with the same
objective value. -/
theorem QCQP.sdp_exact_of_isDiagonal_benSDP_exact [Fintype n] (P : QCQP n m)
    (hdiag : P.IsDiagonal) {xStar xBar yBar : n → ℝ} (hfeas : P.IsFeasible xStar)
    (hben : P.toDiagQCQP.IsBenSDPGlobalMin xBar yBar)
    (hval : P.toDiagQCQP.benSDPObj xBar yBar = P.obj.eval xStar) :
    P.IsGlobalMin xStar ∧
      ∃ XBar : Matrix n n ℝ,
        Matrix.diag XBar = yBar ∧
          P.IsSDPGlobalMin XBar xBar ∧ P.sdpObj XBar xBar = P.obj.eval xStar := by
  classical
  have heq : P.toDiagQCQP.toQCQP = P := P.toDiagQCQP_toQCQP_of_isDiagonal hdiag
  have hfeas' : P.toDiagQCQP.toQCQP.IsFeasible xStar := by rwa [heq]
  have hval' : P.toDiagQCQP.benSDPObj xBar yBar = P.toDiagQCQP.toQCQP.obj.eval xStar := by
    rwa [heq]
  obtain ⟨hmin, XBar, hdiagX, hsdp, hobj⟩ :=
    P.toDiagQCQP.sdp_exact_of_benSDP_exact hfeas' hben hval'
  rw [heq] at hmin hsdp hobj
  exact ⟨hmin, XBar, hdiagX, hsdp, hobj⟩

end SDPRelaxation

/-! ### Exactness of `(SDP2)` and `(SDP)` for S-QCQP -/

section Exactness

variable {n m : Type*}

/-- Convert a `ScalarQuadFunc` to a `DiagQuadFunc` with constant diagonal `fun _ ↦ a`. -/
@[expose]
def ScalarQuadFunc.toDiagQuadFunc (f : ScalarQuadFunc n) : DiagQuadFunc n where
  diagCoeff := fun _ ↦ f.quadCoeff
  lin := f.lin
  const := f.const

@[simp, grind =]
lemma ScalarQuadFunc.toDiagQuadFunc_diagCoeff (f : ScalarQuadFunc n) :
    f.toDiagQuadFunc.diagCoeff = fun _ ↦ f.quadCoeff := rfl

@[simp, grind =]
lemma ScalarQuadFunc.toDiagQuadFunc_lin (f : ScalarQuadFunc n) :
    f.toDiagQuadFunc.lin = f.lin := rfl

@[simp, grind =]
lemma ScalarQuadFunc.toDiagQuadFunc_const (f : ScalarQuadFunc n) :
    f.toDiagQuadFunc.const = f.const := rfl

/-- Convert a `ScalarQCQP` to a `DiagQCQP`. -/
@[expose]
def ScalarQCQP.toDiagQCQP (P : ScalarQCQP n m) : DiagQCQP n m where
  obj := P.obj.toDiagQuadFunc
  con := fun k ↦ (P.con k).toDiagQuadFunc

@[simp, grind =]
lemma ScalarQCQP.toDiagQCQP_obj (P : ScalarQCQP n m) :
    P.toDiagQCQP.obj = P.obj.toDiagQuadFunc := rfl

@[simp, grind =]
lemma ScalarQCQP.toDiagQCQP_con (P : ScalarQCQP n m) (k : m) :
    P.toDiagQCQP.con k = (P.con k).toDiagQuadFunc := rfl

/-- `P.toDiagQCQP.toQCQP = P.toQCQP`. -/
lemma ScalarQCQP.toDiagQCQP_toQCQP [DecidableEq n] (P : ScalarQCQP n m) :
    P.toDiagQCQP.toQCQP = P.toQCQP := by
  refine QCQP.ext ?_ (funext fun k ↦ ?_) <;>
    ext1 <;>
    simp [ScalarQCQP.toDiagQCQP_obj, ScalarQCQP.toDiagQCQP_con,
      DiagQCQP.toQCQP_obj, DiagQCQP.toQCQP_con,
      ScalarQCQP.toQCQP_obj, ScalarQCQP.toQCQP_con,
      DiagQuadFunc.toQuadFunc_quad, DiagQuadFunc.toQuadFunc_lin, DiagQuadFunc.toQuadFunc_const,
      ScalarQuadFunc.toQuadFunc_quad, ScalarQuadFunc.toQuadFunc_lin,
      ScalarQuadFunc.toQuadFunc_const, ScalarQuadFunc.toDiagQuadFunc_diagCoeff,
      ScalarQuadFunc.toDiagQuadFunc_lin, ScalarQuadFunc.toDiagQuadFunc_const,
      Matrix.smul_one_eq_diagonal]

section

variable [Fintype n]

/-- Explicit form of `P.toDiagQCQP.benSDPObj` for `P : ScalarQCQP n m`. -/
@[grind =]
lemma ScalarQCQP.benSDPObj_apply (P : ScalarQCQP n m) (x y : n → ℝ) :
    P.toDiagQCQP.benSDPObj x y =
      P.obj.quadCoeff * (∑ i : n, y i) + 2 * (P.obj.lin ⬝ᵥ x) + P.obj.const := by
  rw [DiagQCQP.benSDPObj_apply]
  simp only [ScalarQCQP.toDiagQCQP_obj, ScalarQuadFunc.toDiagQuadFunc_diagCoeff,
    ScalarQuadFunc.toDiagQuadFunc_lin, ScalarQuadFunc.toDiagQuadFunc_const,
    dotProduct, Finset.mul_sum]

/-- At `y_i = x_i²`, `P.toDiagQCQP.benSDPObj x (fun i ↦ x i ^ 2) = P.obj.eval x`. -/
@[simp, grind =]
lemma ScalarQCQP.benSDPObj_sq (P : ScalarQCQP n m) (x : n → ℝ) :
    P.toDiagQCQP.benSDPObj x (fun i ↦ x i ^ 2) = P.obj.eval x := by
  simp only [ScalarQCQP.benSDPObj_apply, ScalarQuadFunc.eval_apply, dotProduct, sq]

/-- At `y_i = x_i²`, `(SDP2)` feasibility reduces to primal S-QCQP feasibility. -/
lemma ScalarQCQP.isBenSDPFeasible_sq_iff (P : ScalarQCQP n m) (x : n → ℝ) :
    P.toDiagQCQP.IsBenSDPFeasible x (fun i ↦ x i ^ 2) ↔ P.IsFeasible x := by
  rw [DiagQCQP.isBenSDPFeasible_iff, ScalarQCQP.isFeasible_def]
  simp only [ScalarQCQP.toDiagQCQP_con, ScalarQuadFunc.toDiagQuadFunc_diagCoeff,
    ScalarQuadFunc.toDiagQuadFunc_lin, ScalarQuadFunc.toDiagQuadFunc_const,
    ScalarQuadFunc.eval_apply, dotProduct, sq]
  refine ⟨fun ⟨hc, _⟩ k ↦ ?_, fun h ↦ ⟨fun k ↦ ?_, fun _ ↦ sub_self _ |>.le⟩⟩
  · have hk := hc k
    rwa [Finset.mul_sum]
  · have hk := h k
    rwa [← Finset.mul_sum]

variable [Fintype m]

/-- KKT conditions `\eqref{kktoap21}`–`\eqref{kktoap26}` for the `(SDP2)` relaxation of
`P : ScalarQCQP n m` at `(x, y)` with multipliers `ν : n → ℝ` and `γ : m → ℝ`. -/
@[expose]
def ScalarQCQP.IsBenSDPKKT (P : ScalarQCQP n m) (x y ν : n → ℝ) (γ : m → ℝ) : Prop :=
  (∀ i : n, 0 ≤ ν i) ∧ (∀ k : m, 0 ≤ γ k) ∧
    (∀ i : n, P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff - ν i = 0) ∧
    (∀ i : n, 2 * P.obj.lin i + 2 * ∑ k : m, γ k * (P.con k).lin i + 2 * ν i * x i = 0) ∧
    (∀ k : m,
      γ k * ((P.con k).quadCoeff * (∑ i : n, y i) + 2 * ((P.con k).lin ⬝ᵥ x) +
        (P.con k).const) = 0) ∧
    (∀ i : n, ν i * (x i ^ 2 - y i) = 0) ∧
    P.toDiagQCQP.IsBenSDPFeasible x y

/-- Definitional unfolding of `ScalarQCQP.IsBenSDPKKT`. -/
lemma ScalarQCQP.isBenSDPKKT_def (P : ScalarQCQP n m) (x y ν : n → ℝ) (γ : m → ℝ) :
    P.IsBenSDPKKT x y ν γ =
      ((∀ i : n, 0 ≤ ν i) ∧ (∀ k : m, 0 ≤ γ k) ∧
        (∀ i : n, P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff - ν i = 0) ∧
        (∀ i : n, 2 * P.obj.lin i + 2 * ∑ k : m, γ k * (P.con k).lin i + 2 * ν i * x i = 0) ∧
        (∀ k : m,
          γ k * ((P.con k).quadCoeff * (∑ i : n, y i) + 2 * ((P.con k).lin ⬝ᵥ x) +
            (P.con k).const) = 0) ∧
        (∀ i : n, ν i * (x i ^ 2 - y i) = 0) ∧
        P.toDiagQCQP.IsBenSDPFeasible x y) :=
  rfl

/-- Characterization of `ScalarQCQP.IsBenSDPKKT`. -/
@[simp, grind =]
lemma ScalarQCQP.isBenSDPKKT_iff (P : ScalarQCQP n m) (x y ν : n → ℝ) (γ : m → ℝ) :
    P.IsBenSDPKKT x y ν γ ↔
      (∀ i : n, 0 ≤ ν i) ∧ (∀ k : m, 0 ≤ γ k) ∧
        (∀ i : n, P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff - ν i = 0) ∧
        (∀ i : n, 2 * P.obj.lin i + 2 * ∑ k : m, γ k * (P.con k).lin i + 2 * ν i * x i = 0) ∧
        (∀ k : m,
          γ k * ((P.con k).quadCoeff * (∑ i : n, y i) + 2 * ((P.con k).lin ⬝ᵥ x) +
            (P.con k).const) = 0) ∧
        (∀ i : n, ν i * (x i ^ 2 - y i) = 0) ∧
        P.toDiagQCQP.IsBenSDPFeasible x y :=
  Iff.rfl

/-- **Sufficiency of `(SDP2)` KKT conditions for global optimality of `(SDP2)`**:
the `(SDP2)` Lagrangian is convex quadratic in `(x, y)` whenever `ν ≥ 0`,
so any KKT point `(xStar, yStar)` is a global minimizer of `\eqref{benSDP}`. -/
theorem ScalarQCQP.isBenSDPGlobalMin_of_isBenSDPKKT (P : ScalarQCQP n m)
    {xStar yStar ν : n → ℝ} {γ : m → ℝ} (hkkt : P.IsBenSDPKKT xStar yStar ν γ) :
    P.toDiagQCQP.IsBenSDPGlobalMin xStar yStar := by
  obtain ⟨hν_nn, hγ_nn, hstat_y, hstat_x, hcomp_c, hcomp_q, hfeas⟩ := hkkt
  refine ⟨hfeas, fun x y hxy ↦ ?_⟩
  -- Exact Lagrangian convexity identity: `L(x, y) - L(x*, y*) = ∑ i, ν_i (x_i - x*_i)² ≥ 0`.
  have hlag_diff :
      (P.toDiagQCQP.benSDPObj x y +
        ∑ k : m, γ k * ((P.con k).quadCoeff * (∑ i : n, y i) + 2 * ((P.con k).lin ⬝ᵥ x) +
          (P.con k).const) +
        ∑ i : n, ν i * (x i ^ 2 - y i)) -
      (P.toDiagQCQP.benSDPObj xStar yStar +
        ∑ k : m, γ k * ((P.con k).quadCoeff * (∑ i : n, yStar i) +
          2 * ((P.con k).lin ⬝ᵥ xStar) + (P.con k).const) +
        ∑ i : n, ν i * (xStar i ^ 2 - yStar i)) =
      ∑ i : n, ν i * (x i - xStar i) ^ 2 := by
    have hcoeff_y : ∀ i : n, P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff - ν i = 0 :=
      hstat_y
    have hcoeff_x : ∀ i : n,
        2 * P.obj.lin i + 2 * ∑ k : m, γ k * (P.con k).lin i = -(2 * ν i * xStar i) := fun i ↦ by
      linarith [hstat_x i]
    have hsplit (u v : n → ℝ) :
        P.toDiagQCQP.benSDPObj u v +
          ∑ k : m, γ k * ((P.con k).quadCoeff * (∑ i : n, v i) +
            2 * ((P.con k).lin ⬝ᵥ u) + (P.con k).const) +
          ∑ i : n, ν i * (u i ^ 2 - v i) =
        ∑ i : n, (P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff - ν i) * v i +
        ∑ i : n, (2 * P.obj.lin i + 2 * ∑ k : m, γ k * (P.con k).lin i) * u i +
        ∑ i : n, ν i * u i ^ 2 +
        (P.obj.const + ∑ k : m, γ k * (P.con k).const) := by
      simp only [ScalarQCQP.benSDPObj_apply, dotProduct, Finset.mul_sum, mul_add]
      have hcomm1 : ∑ k : m, ∑ i : n, γ k * ((P.con k).quadCoeff * v i) =
          ∑ i : n, ∑ k : m, γ k * ((P.con k).quadCoeff * v i) := Finset.sum_comm
      have hcomm2 : ∑ k : m, ∑ i : n, γ k * (2 * ((P.con k).lin i * u i)) =
          ∑ i : n, ∑ k : m, γ k * (2 * ((P.con k).lin i * u i)) := Finset.sum_comm
      simp only [Finset.sum_add_distrib, hcomm1, hcomm2]
      have ha1 : ∑ i : n, ∑ k : m, γ k * ((P.con k).quadCoeff * v i) =
          ∑ i : n, (∑ k : m, γ k * (P.con k).quadCoeff) * v i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have ha2 : ∑ i : n, ∑ k : m, γ k * (2 * ((P.con k).lin i * u i)) =
          ∑ i : n, (2 * ∑ k : m, γ k * (P.con k).lin i) * u i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have ha3 : ∑ i : n, ν i * (u i ^ 2 - v i) = ∑ i : n, ν i * u i ^ 2 - ∑ i : n, ν i * v i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have ha4 : ∑ i : n, 2 * (P.obj.lin i * u i) = ∑ i : n, (2 * P.obj.lin i) * u i :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have ha5 : ∑ i : n, (P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff - ν i) * v i =
          ∑ i : n, P.obj.quadCoeff * v i +
            ∑ i : n, (∑ k : m, γ k * (P.con k).quadCoeff) * v i - ∑ i : n, ν i * v i := by
        simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have ha6 : ∑ i : n, (2 * P.obj.lin i + 2 * ∑ k : m, γ k * (P.con k).lin i) * u i =
          ∑ i : n, 2 * P.obj.lin i * u i +
            ∑ i : n, (2 * ∑ k : m, γ k * (P.con k).lin i) * u i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hmul_sum : ∑ x : n, (2 * P.obj.lin x + ∑ i : m, 2 * (γ i * (P.con i).lin x)) * u x =
          ∑ i : n, (2 * P.obj.lin i + 2 * ∑ k : m, γ k * (P.con k).lin i) * u i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      rw [ha1, ha2, ha3, ha4, ha5, hmul_sum, ha6]
      ring
    rw [hsplit x y, hsplit xStar yStar]
    have hy0 : ∀ u v : n → ℝ,
        ∑ i : n, (P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff - ν i) * v i = 0 :=
      fun _ v ↦ Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff_y i, zero_mul]
    rw [hy0 x y, hy0 xStar yStar, zero_add, zero_add]
    have hx_eq : ∀ u : n → ℝ,
        ∑ i : n, (2 * P.obj.lin i + 2 * ∑ k : m, γ k * (P.con k).lin i) * u i =
          ∑ i : n, -(2 * ν i * xStar i * u i) := fun u ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff_x i]; ring
    rw [hx_eq x, hx_eq xStar]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcomp_c_sum : ∑ k : m, γ k * ((P.con k).quadCoeff * (∑ i : n, yStar i) +
      2 * ((P.con k).lin ⬝ᵥ xStar) + (P.con k).const) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hcomp_c k
  have hcomp_q_sum : ∑ i : n, ν i * (xStar i ^ 2 - yStar i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hcomp_q i
  have hcon_le : ∑ k : m, γ k * ((P.con k).quadCoeff * (∑ i : n, y i) +
      2 * ((P.con k).lin ⬝ᵥ x) + (P.con k).const) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ by
      refine mul_nonpos_of_nonneg_of_nonpos (hγ_nn k) ?_
      simpa [ScalarQCQP.toDiagQCQP, ScalarQuadFunc.toDiagQuadFunc, dotProduct, Finset.mul_sum]
        using hxy.1 k
  have hq_le : ∑ i : n, ν i * (x i ^ 2 - y i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hν_nn i) (hxy.2 i)
  have hsq_nn : 0 ≤ ∑ i : n, ν i * (x i - xStar i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν_nn i) (sq_nonneg _)
  linarith

/-- **Exactness of `(SDP2)` for S-QCQP** (`Theorem 11`):
for `P : ScalarQCQP n m` with `m + 1 < n` satisfying Slater's condition, if `xStar` is a global
minimizer of `P`, then `(xStar, fun i ↦ xStar i ^ 2)` is a global minimizer of `\eqref{benSDP}`
and the optimal objective values coincide. -/
theorem ScalarQCQP.benSDP_exact (P : ScalarQCQP n m)
    (hdim : Fintype.card m + 1 < Fintype.card n) (hSlater : P.HasSlater)
    {xStar : n → ℝ} (hmin : P.IsGlobalMin xStar) :
    P.toDiagQCQP.IsBenSDPGlobalMin xStar (fun i ↦ xStar i ^ 2) ∧
      P.toDiagQCQP.benSDPObj xStar (fun i ↦ xStar i ^ 2) = P.obj.eval xStar := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨γ, hkkt⟩ := (P.isGlobalMin_iff_exists_isScalarKKT hdim hSlater hmin.1).mp hmin
  obtain ⟨hγ_nn, hnu_nn, hstat, hcomp⟩ := hkkt
  let ν0 : ℝ := P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff
  let ν : n → ℝ := fun _ ↦ ν0
  have hben_kkt : P.IsBenSDPKKT xStar (fun i ↦ xStar i ^ 2) ν γ := by
    refine ⟨fun _ ↦ hnu_nn, hγ_nn, fun _ ↦ sub_self ν0, fun i ↦ ?_, fun k ↦ ?_,
      fun _ ↦ by ring, (P.isBenSDPFeasible_sq_iff xStar).mpr hmin.1⟩
    · have hi := congr_fun hstat i
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
        Pi.zero_apply] at hi
      have h2l : (2 * P.obj.lin) i = 2 * P.obj.lin i := rfl
      have h2c : (2 * ∑ k : m, γ k • (P.con k).lin) i = 2 * ∑ k : m, γ k * (P.con k).lin i := by
        simp only [Pi.mul_apply, Pi.ofNat_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h2l, h2c] at hi
      dsimp [ν, ν0]
      linarith
    · have hk := hcomp k
      simp only [ScalarQuadFunc.eval_apply, dotProduct, Finset.mul_sum, sq] at hk ⊢
      exact hk
  exact ⟨P.isBenSDPGlobalMin_of_isBenSDPKKT hben_kkt, P.benSDPObj_sq xStar⟩

/-- **Exactness of the Shor `(SDP)` relaxation for S-QCQP** (Remark 4):
under `m + 1 < n` and Slater's condition, `(xStar xStarᵀ, xStar)` is a global minimizer of
`\eqref{SDP}` with objective value `P.obj.eval xStar`. -/
theorem ScalarQCQP.sdp_exact [DecidableEq n] (P : ScalarQCQP n m)
    (hdim : Fintype.card m + 1 < Fintype.card n) (hSlater : P.HasSlater)
    {xStar : n → ℝ} (hmin : P.IsGlobalMin xStar) :
    P.toQCQP.IsSDPGlobalMin (Matrix.vecMulVec xStar xStar) xStar ∧
      P.toQCQP.sdpObj (Matrix.vecMulVec xStar xStar) xStar = P.obj.eval xStar := by
  obtain ⟨hben, hval⟩ := P.benSDP_exact hdim hSlater hmin
  have hfeas_sdp : P.toQCQP.IsSDPFeasible (Matrix.vecMulVec xStar xStar) xStar :=
    P.toQCQP.isSDPFeasible_vecMulVec_of_isFeasible
      ((P.toQCQP_isFeasible_iff xStar).mpr hmin.1)
  have hobj_eq : P.toQCQP.sdpObj (Matrix.vecMulVec xStar xStar) xStar = P.obj.eval xStar := by
    rw [P.toQCQP.sdpObj_vecMulVec]
    exact ScalarQuadFunc.toQuadFunc_eval P.obj xStar
  refine ⟨⟨hfeas_sdp, fun X x hsdp ↦ ?_⟩, hobj_eq⟩
  have hsdp' : P.toDiagQCQP.toQCQP.IsSDPFeasible X x := by
    rwa [P.toDiagQCQP_toQCQP]
  obtain ⟨hben_xy, hobj_xy⟩ := P.toDiagQCQP.toBenSDP_feasible_of_sdpFeasible hsdp'
  have hmin_le := hben.2 x (Matrix.diag X) hben_xy
  rw [hval] at hmin_le
  have hobj_x' : P.toDiagQCQP.toQCQP.sdpObj X x = P.toQCQP.sdpObj X x := by
    rw [P.toDiagQCQP_toQCQP]
  linarith

/-- **Rank-one exactness recovery from a uniform positive `(SDP2)` multiplier `ν > 0`**:
if `(xBar, yBar)` satisfies the KKT conditions `\eqref{kktoap21}`–`\eqref{kktoap26}` with a uniform
positive multiplier `0 < νVal`, then `yBar i = xBar i ^ 2` for all `i`, `xBar` is globally optimal
for `P`, and `(SDP2)` is exact. -/
theorem ScalarQCQP.benSDP_exact_of_isBenSDPKKT_pos (P : ScalarQCQP n m)
    {xBar yBar : n → ℝ} {νVal : ℝ} {γ : m → ℝ} (hν : 0 < νVal)
    (hkkt : P.IsBenSDPKKT xBar yBar (fun _ ↦ νVal) γ) :
    (∀ i : n, yBar i = xBar i ^ 2) ∧
      P.IsGlobalMin xBar ∧
      P.toDiagQCQP.IsBenSDPGlobalMin xBar yBar ∧
      P.toDiagQCQP.benSDPObj xBar yBar = P.obj.eval xBar := by
  have hy_eq : ∀ i : n, yBar i = xBar i ^ 2 := fun i ↦ by
    have hci := hkkt.2.2.2.2.2.1 i
    have hsub : xBar i ^ 2 - yBar i = 0 := (mul_eq_zero.mp hci).resolve_left (ne_of_gt hν)
    linarith
  have hben_min := P.isBenSDPGlobalMin_of_isBenSDPKKT hkkt
  have hfeas_xBar : P.IsFeasible xBar := fun k ↦ by
    have hk := hben_min.1.1 k
    have hsum : ∑ i : n, yBar i = xBar ⬝ᵥ xBar := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hy_eq i, sq]
    have hcon_eq : (P.toDiagQCQP.con k).diagCoeff ⬝ᵥ yBar =
        (P.con k).quadCoeff * (xBar ⬝ᵥ xBar) := by
      simp only [ScalarQCQP.toDiagQCQP_con, ScalarQuadFunc.toDiagQuadFunc_diagCoeff, dotProduct]
      rw [← Finset.mul_sum]
      exact congrArg ((P.con k).quadCoeff * ·) hsum
    rw [ScalarQuadFunc.eval_apply, ← hcon_eq]
    exact hk
  have hobj_eq : P.toDiagQCQP.benSDPObj xBar yBar = P.obj.eval xBar := by
    have hy_fun : yBar = fun i ↦ xBar i ^ 2 := funext hy_eq
    rw [hy_fun, P.benSDPObj_sq]
  refine ⟨hy_eq, ⟨hfeas_xBar, fun x hx ↦ ?_⟩, hben_min, hobj_eq⟩
  have hben_x := (P.isBenSDPFeasible_sq_iff x).mpr hx
  have hle := hben_min.2 x (fun i ↦ x i ^ 2) hben_x
  rw [hobj_eq, P.benSDPObj_sq] at hle
  exact hle

/-- **General rank-one exactness recovery from a positive `(SDP2)` multiplier**
(`BednarczukBruccola.tex`, Remark 5):
if `(xBar, yBar)` satisfies the KKT conditions `\eqref{kktoap21}`–`\eqref{kktoap26}` with some
multiplier vector `ν : n → ℝ` having `0 < ν i₀` for at least one `i₀ : n`, then all `ν i` coincide
and are positive, `yBar i = xBar i ^ 2` for all `i`, `xBar` is globally optimal for `P`, and
`(SDP2)` is exact. -/
theorem ScalarQCQP.benSDP_exact_of_isBenSDPKKT_exists_pos (P : ScalarQCQP n m)
    {xBar yBar ν : n → ℝ} {γ : m → ℝ} (hν : ∃ i₀ : n, 0 < ν i₀)
    (hkkt : P.IsBenSDPKKT xBar yBar ν γ) :
    (∀ i j : n, ν i = ν j) ∧
      (∀ i : n, 0 < ν i) ∧
      (∀ i : n, yBar i = xBar i ^ 2) ∧
      P.IsGlobalMin xBar ∧
      P.toDiagQCQP.IsBenSDPGlobalMin xBar yBar ∧
      P.toDiagQCQP.benSDPObj xBar yBar = P.obj.eval xBar := by
  obtain ⟨i₀, hi₀⟩ := hν
  have hconst : ∀ i j : n, ν i = ν j := fun i j ↦ by
    have hi := hkkt.2.2.1 i
    have hj := hkkt.2.2.1 j
    linarith
  have hν_eq : ν = fun _ ↦ ν i₀ := funext fun i ↦ hconst i i₀
  have hν_pos : ∀ i : n, 0 < ν i := fun i ↦ by
    simpa [hconst i i₀] using hi₀
  obtain ⟨hy, hmin, hben, hobj⟩ :=
    P.benSDP_exact_of_isBenSDPKKT_pos hi₀ (hν_eq ▸ hkkt)
  exact ⟨hconst, hν_pos, hy, hmin, hben, hobj⟩

end

end Exactness

/-! ### Section 5 Objective-Constant Counterexample and Non-Degenerate Exactness Witnesses -/

section Section5Counterexamples

/-- **Counterexample to omitting `c_J` in the written `\eqref{SDP}` and `\eqref{benSDP}`
objectives**: for `J(x) = ‖x‖² + 1` and `f₁(x) = ‖x‖² - 1 ≤ 0` on `ℝ³` (`m + 1 = 2 < 3`),
Slater holds at `0`, `a_J + 1 · a₁ = 2 ≥ 0`, `x* = 0` is the unique global minimizer with
`J(x*) = 1`, yet the written `(SDP2)` / `(SDP)` objective without `+ c_J` evaluates to `0 ≠ 1`. -/
theorem exists_written_benSDP_obj_ne_sqcqp_obj :
    ∃ (P : ScalarQCQP (Fin 3) (Fin 1)) (xStar : Fin 3 → ℝ),
      P.HasSlater ∧
      (∃ γ : Fin 1 → ℝ, (∀ k, 0 ≤ γ k) ∧ γ ≠ 0 ∧
        0 ≤ P.obj.quadCoeff + ∑ k, γ k * (P.con k).quadCoeff) ∧
      P.IsGlobalMin xStar ∧
      P.obj.eval xStar = 1 ∧
      (P.toDiagQCQP.obj.diagCoeff ⬝ᵥ (fun i ↦ xStar i ^ 2) +
        2 * (P.toDiagQCQP.obj.lin ⬝ᵥ xStar)) ≠ P.obj.eval xStar := by
  let P : ScalarQCQP (Fin 3) (Fin 1) :=
    { obj := { quadCoeff := 1, lin := 0, const := 1 }
      con := fun _ ↦ { quadCoeff := 1, lin := 0, const := -1 } }
  refine ⟨P, 0, ⟨0, fun _ ↦ by simp [P, ScalarQuadFunc.eval_apply]⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun h ↦ by simpa using congr_fun h 0, ?_⟩
    simp [P]
  · refine ⟨fun _ ↦ by simp [P, ScalarQuadFunc.eval_apply], fun x _ ↦ ?_⟩
    simpa [P, ScalarQuadFunc.eval_apply] using dotProduct_self_star_nonneg x
  · simp [P, ScalarQuadFunc.eval_apply]
  · simp [P, ScalarQuadFunc.eval_apply]

/-- **Unconditional non-degenerate witness for `(SDP2)` and `(SDP)` exactness**:
on `Fin 3` with `m = 1` (`m + 1 = 2 < 3`), minimizing `J(x) = -‖x‖² + 2 x₀ + 4` subject to
`f₁(x) = ‖x‖² - 1 ≤ 0`, `x* = (-1, 0, 0) ≠ 0` is a global minimizer with `P.obj.lin ≠ 0`,
`P.obj.const ≠ 0`, `P.HasSlater`, and both `(SDP2)` and `(SDP)` are exact at `x*` with common
optimal value `1`. -/
theorem exists_benSDP_exact_witness :
    ∃ (P : ScalarQCQP (Fin 3) (Fin 1)) (xStar : Fin 3 → ℝ),
      xStar ≠ 0 ∧
      P.obj.lin ≠ 0 ∧
      P.obj.const ≠ 0 ∧
      P.HasSlater ∧
      P.IsGlobalMin xStar ∧
      P.toDiagQCQP.IsBenSDPGlobalMin xStar (fun i ↦ xStar i ^ 2) ∧
      P.toQCQP.IsSDPGlobalMin (Matrix.vecMulVec xStar xStar) xStar ∧
      P.toDiagQCQP.benSDPObj xStar (fun i ↦ xStar i ^ 2) = P.obj.eval xStar ∧
      P.toQCQP.sdpObj (Matrix.vecMulVec xStar xStar) xStar = P.obj.eval xStar := by
  let P : ScalarQCQP (Fin 3) (Fin 1) :=
    { obj := { quadCoeff := -1, lin := ![1, 0, 0], const := 4 }
      con := fun _ ↦ { quadCoeff := 1, lin := 0, const := -1 } }
  let xStar : Fin 3 → ℝ := ![-1, 0, 0]
  let γ : Fin 1 → ℝ := fun _ ↦ 2
  have hx_ne : xStar ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [xStar] at h0
  have hlin_ne : P.obj.lin ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [P] at h0
  have hconst_ne : P.obj.const ≠ 0 := by
    simp [P]
  have hSlater : P.HasSlater := ⟨0, fun _ ↦ by
    simp [P, ScalarQuadFunc.eval_apply]⟩
  have hactive : (P.con 0).eval xStar = 0 := by
    simp only [P, xStar, ScalarQuadFunc.eval_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    norm_num
  have hfeas : P.IsFeasible xStar := fun k ↦ by
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    exact le_of_eq hactive
  have hkkt : P.IsScalarKKT xStar γ := by
    refine ⟨fun _ ↦ by norm_num [γ], ?_, ?_, ?_⟩
    · simp [P, γ]
    · ext i
      fin_cases i
      · simp [P, xStar, γ]
        norm_num
      · simp [P, xStar, γ]
      · simp [P, xStar, γ]
    · intro k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [hactive, mul_zero]
  have hmin : P.IsGlobalMin xStar := P.isGlobalMin_of_isScalarKKT hfeas hkkt
  have hdim : Fintype.card (Fin 1) + 1 < Fintype.card (Fin 3) := by decide
  obtain ⟨hben, hben_val⟩ := P.benSDP_exact hdim hSlater hmin
  obtain ⟨hsdp, hsdp_val⟩ := P.sdp_exact hdim hSlater hmin
  exact ⟨P, xStar, hx_ne, hlin_ne, hconst_ne, hSlater, hmin, hben, hsdp, hben_val, hsdp_val⟩

/-- **Non-degenerate witness for `(SDP2)` KKT optimality and rank-one recovery**:
on `Fin 3` with `m = 1`, `P` with `J(x) = -‖x‖² + 2 x₀ + 4` and `f₁(x) = ‖x‖² - 1 ≤ 0`,
`x* = (-1, 0, 0)`, `y* = (1, 0, 0)`, `ν = (1, 1, 1)`, and `γ = 2` satisfy `P.IsBenSDPKKT`,
recovering `y*ᵢ = x*ᵢ²` and exact global optimality of `x*`. -/
theorem exists_benSDPKKT_witness :
    ∃ (P : ScalarQCQP (Fin 3) (Fin 1)) (xBar yBar ν : Fin 3 → ℝ) (γ : Fin 1 → ℝ),
      xBar ≠ 0 ∧
      (∀ i, 0 < ν i) ∧
      γ ≠ 0 ∧
      P.IsBenSDPKKT xBar yBar ν γ ∧
      (∀ i, yBar i = xBar i ^ 2) ∧
      P.IsGlobalMin xBar := by
  let P : ScalarQCQP (Fin 3) (Fin 1) :=
    { obj := { quadCoeff := -1, lin := ![1, 0, 0], const := 4 }
      con := fun _ ↦ { quadCoeff := 1, lin := 0, const := -1 } }
  let xBar : Fin 3 → ℝ := ![-1, 0, 0]
  let yBar : Fin 3 → ℝ := ![1, 0, 0]
  let ν : Fin 3 → ℝ := fun _ ↦ 1
  let γ : Fin 1 → ℝ := fun _ ↦ 2
  have hx_ne : xBar ≠ 0 := fun h ↦ by simpa [xBar] using congrFun h 0
  have hγ_ne : γ ≠ 0 := fun h ↦ by simpa [γ] using congrFun h 0
  have hfeas : P.toDiagQCQP.IsBenSDPFeasible xBar yBar := by
    rw [DiagQCQP.isBenSDPFeasible_iff]
    refine ⟨fun k ↦ ?_, fun i ↦ ?_⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      simp [P, xBar, yBar, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [xBar, yBar]
  have hkkt : P.IsBenSDPKKT xBar yBar ν γ := by
    rw [ScalarQCQP.isBenSDPKKT_iff]
    refine ⟨fun _ ↦ zero_le_one, fun _ ↦ by norm_num [γ], fun _ ↦ ?_, fun i ↦ ?_,
      fun k ↦ ?_, fun i ↦ ?_, hfeas⟩
    · simp [P, ν, γ]; norm_num
    · fin_cases i <;> simp [P, xBar, ν, γ]
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      simp [P, xBar, yBar, γ, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [xBar, yBar, ν]
  obtain ⟨_, _, hy, hmin, _⟩ :=
    P.benSDP_exact_of_isBenSDPKKT_exists_pos ⟨0, by simp [ν]⟩ hkkt
  exact ⟨P, xBar, yBar, ν, γ, hx_ne, fun _ ↦ by simp [ν], hγ_ne, hkkt, hy, hmin⟩

end Section5Counterexamples

end Papers.arxiv_2206_00618
