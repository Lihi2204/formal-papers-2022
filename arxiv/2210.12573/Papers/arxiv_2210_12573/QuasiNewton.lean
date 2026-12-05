module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2210_12573.Defs

/-!
# Multi-Secant Symmetry, Linearized Equivalence, and Inexact/Quasi-Newton Optimality

Multi-secant quasi-Newton theory, linearized `nlTGCR(m)` equivalence, inexact-Newton residual
optimality and descent properties, Frobenius-norm quasi-Newton optimality, and `β = 0` Anderson
Acceleration comparison from `arXiv:2210.12573v1`, formalized under standard Lean axioms:

1. **Anderson multi-secant updates and Hessian symmetry**: normal-equation unique least-squares
   weight `θStar`, iterate equivalence `x - G_j F(x)`, Type-II multi-secant and Frobenius
   minimum-norm optimality, Schnabel's symmetry criterion, and Hessian symmetry of `X_j^T F_j`.
2. **Linearized-update `nlTGCR(m)` equivalence**: state-by-state equality of `linNlTgcrHistory`
   with `tgcrHistory` (at `x₀` and shifted from `0`), banded image orthogonality, residual
   orthogonality, single-nonzero final coordinate of `V_j^T r_j`, and span membership of `x_k - x₀`.
3. **Inexact-Newton viewpoint**: window image-matrix orthonormality, Petrov–Galerkin orthogonality
   and least-squares optimality of `V_j y_j`, merit gradient `∇φ(x) = J(x)^T F(x)`, descent of
   `μ_j p_j` under `v_j = J(x_j) p_j` (automatic at `j = 0`), and explicit smooth counterexamples
   for source discrepancies.
4. **Quasi-Newton optimality and `β = 0` Anderson comparison**: secant and no-change identities of
   `G_j = P_j V_j^T`, row-space/no-change uniqueness and Frobenius optimality, minimum-norm and
   projected inverse-Jacobian optimality over `{G | G V_j = P_j}`, `Fin 2` counterexamples, and
   exact `β = 0` Anderson Acceleration reduction.

## Main declarations

- `Papers.«arxiv-2210.12573».andersonTheta_isLeast_norm_sub`,
  `Papers.«arxiv-2210.12573».andersonTheta_unique_minimizer`,
  `Papers.«arxiv-2210.12573».andersonIterFromTheta_eq_sub_quasiNewton`,
  `Papers.«arxiv-2210.12573».andersonQuasiNewtonMatrix_mul_eq`,
  `Papers.«arxiv-2210.12573».andersonQuasiNewtonMatrix_isLeast_frobenius`,
  `Papers.«arxiv-2210.12573».andersonQuasiNewtonMatrix_unique_minimizer`,
  `Papers.«arxiv-2210.12573».multiSecant_symm_iff_transpose_mul_isSymm`,
  `Papers.«arxiv-2210.12573».hessian_secant_transpose_mul_isSymm`
- `Papers.«arxiv-2210.12573».linNlTgcrHistory_eq_tgcrHistory`,
  `Papers.«arxiv-2210.12573».linNlTgcrX_eq_tgcrX`,
  `Papers.«arxiv-2210.12573».linNlTgcrR_eq_tgcrR`,
  `Papers.«arxiv-2210.12573».linNlTgcrP_eq_tgcrP`,
  `Papers.«arxiv-2210.12573».linNlTgcrV_eq_tgcrV`,
  `Papers.«arxiv-2210.12573».linNlTgcrHistory_eq_shift_zero_tgcrHistory`,
  `Papers.«arxiv-2210.12573».linNlTgcr_window_coeff_eq_zero_of_lt`,
  `Papers.«arxiv-2210.12573».linNlTgcr_window_coeff_last`,
  `Papers.«arxiv-2210.12573».linNlTgcrX_sub_mem_span`
- `Papers.«arxiv-2210.12573».nlTgcrWindowMat_v_orthonormal`,
  `Papers.«arxiv-2210.12573».nlTgcr_petrovGalerkin_orthogonality`,
  `Papers.«arxiv-2210.12573».nlTgcr_prop1_isLeast`,
  `Papers.«arxiv-2210.12573».nlTgcr_prop1_step_vs_image_counterexample`,
  `Papers.«arxiv-2210.12573».hasGradientAt_meritPhi`,
  `Papers.«arxiv-2210.12573».nlTgcr_prop2_isDescentDirection`,
  `Papers.«arxiv-2210.12573».nlTgcr_prop2_zero_isDescentDirection`,
  `Papers.«arxiv-2210.12573».nlTgcr_prop2_nonlinear_ascent_counterexample`
- `Papers.«arxiv-2210.12573».nlTgcrQuasiNewtonG_mul_eq`,
  `Papers.«arxiv-2210.12573».nlTgcrQuasiNewtonG_apply_eq_zero_of_ortho`,
  `Papers.«arxiv-2210.12573».nlTgcrQuasiNewtonG_eq_of_secant_and_rowRange`,
  `Papers.«arxiv-2210.12573».nlTgcrQuasiNewtonG_isLeast_invJacobian_on_rowRange`,
  `Papers.«arxiv-2210.12573».nlTgcrQuasiNewtonG_isLeast_frobenius_norm`,
  `Papers.«arxiv-2210.12573».nlTgcrQuasiNewtonG_invJacobian_le_of_colRange`,
  `Papers.«arxiv-2210.12573».nlTgcr_quasiNewton_range_and_unprojected_counterexample`,
  `Papers.«arxiv-2210.12573».andersonZeroInitMatrix_eq_nlTgcrQuasiNewtonG`,
  `Papers.«arxiv-2210.12573».andersonIterFromTheta_zero_eq_nlTgcrX_succ`,
  `Papers.«arxiv-2210.12573».andersonZeroInitMatrix_isLeast_frobenius_norm`

## Source correspondence

- `background.tex`, lines 38–66 (`\label{eq:AA}`–`\label{eq:mscond}`) and `method.tex`, lines 3–36:
  Section 1 declarations.
- `method.tex`, lines 192–194 and 277–307 (Section 3.2.1): Section 2 declarations.
- `method.tex`, lines 182–190 and 415–433, and `supplement.tex`, lines 518–533: Section 3
  declarations on Proposition 1, `meritPhi`, and Proposition 2.
- `method.tex`, lines 442–595 (`\label{eq:Gj}`–`\label{eq:AAb0}`), and `supplement.tex`,
  lines 535–568: Section 4 declarations on Theorem 3.5 / Theorem B.6 and Anderson `β = 0`.

## Formalization notes

- In `method.tex` Proposition 1 (lines 415–421), `δ_j = P y_j` is named while minimizing
  `‖F(x_j) + δ‖` over `δ = V_j y`; `nlTgcr_prop1_isLeast` and
  `nlTgcr_prop1_step_vs_image_counterexample` establish that `V_j y_j` (not `P_j y_j`) is optimal.
- In `method.tex` Proposition 2 (lines 429–433) and `supplement.tex` (lines 518–533), line 530 uses
  `J(x_j) p_j = v_j`; `nlTgcr_prop2_nonlinear_ascent_counterexample` exhibits a smooth cubic
  potential with SPD Hessians where `μ_1 p_1` is a strict ascent direction at `j = 1`.
- In `method.tex` Theorem 3.5 (lines 513–524) and `supplement.tex` Theorem B.6 (lines 535–568),
  `Range(G) = Span{V_j}` means `Range(G^T) ⊆ Span{V_j}` (`q ⊥ V_j ⇒ G q = 0` on line 565), and
  `\label{eq: Hessian-optimality}` (line 539) omits that constraint;
  `nlTgcr_quasiNewton_range_and_unprojected_counterexample` witnesses both points on `Fin 2`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12573

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 0. Internal Unfolding, Euclidean, and Frobenius Helpers -/

section InternalHelpers

private lemma mul_inv_of_isUnit {K : Type*} [Fintype K] [DecidableEq K] {M : Matrix K K ℝ}
    (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma inv_mul_of_isUnit {K : Type*} [Fintype K] [DecidableEq K] {M : Matrix K K ℝ}
    (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

@[local simp]
private lemma ofLp_toEuclideanLin {I J : Type*} [Fintype J] [DecidableEq J] (A : Matrix I J ℝ)
    (x : EuclideanSpace ℝ J) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp :=
  rfl

@[local simp]
private lemma ofLp_toEuclideanLin_apply {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (x : EuclideanSpace ℝ J) (i : I) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i :=
  rfl

private lemma toEuclideanLin_mul_apply {I J K : Type*} [Fintype J] [DecidableEq J] [Fintype K]
    [DecidableEq K] (A : Matrix I J ℝ) (B : Matrix J K ℝ) (x : EuclideanSpace ℝ K) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℝ I) : (1 : Matrix I I ℝ).toEuclideanLin x = x := by
  ext i; simp

private lemma ext_toEuclideanLin {I J : Type*} [Fintype J] [DecidableEq J] {A B : Matrix I J ℝ}
    (h : ∀ x : EuclideanSpace ℝ J, A.toEuclideanLin x = B.toEuclideanLin x) : A = B :=
  Matrix.toEuclideanLin.injective (LinearMap.ext h)

private lemma inner_toEuclideanLin_right {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (A : Matrix I J ℝ) (u : EuclideanSpace ℝ I) (w : EuclideanSpace ℝ J) :
    ⟪u, A.toEuclideanLin w⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofLp_toEuclideanLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have h0 : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_two, ← Real.rpow_mul h0, one_div_mul_cancel two_ne_zero, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_add_sq_of_mul_transpose_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} (h : A * Bᵀ = 0) : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  have htr : ∑ i : m, ∑ j : n, A i j * B i j = 0 := by
    simpa [Matrix.trace, Matrix.mul_apply] using congrArg Matrix.trace h
  simp only [frobenius_norm_sq, Matrix.add_apply]
  have hlin : ∀ i : m, ∑ j : n, (A i j + B i j) ^ 2 =
      (∑ j : n, A i j ^ 2) + 2 * (∑ j : n, A i j * B i j) + (∑ j : n, B i j ^ 2) := fun i ↦ by
    have hf : (fun j : n ↦ (A i j + B i j) ^ 2) =
        fun j ↦ A i j ^ 2 + (2 * (A i j * B i j) + B i j ^ 2) := by ext j; ring
    simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, htr, mul_zero, add_zero]

private lemma norm_le_of_sq_eq_add_sq {a c d : ℝ} (hc : 0 ≤ c)
    (h : c ^ 2 = a ^ 2 + d ^ 2) : a ≤ c := by
  nlinarith [sq_nonneg d]

private lemma norm_le_iff_sub_zero_of_sq_eq_add {E : Type*} [NormedAddCommGroup E] {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) {w : E} (h : c ^ 2 = a ^ 2 + ‖w‖ ^ 2) : c ≤ a ↔ w = 0 := by
  refine ⟨fun hle ↦ norm_eq_zero.mp (by nlinarith [norm_nonneg w]), ?_⟩
  rintro rfl; rw [norm_zero] at h; nlinarith

section HistoryEqns

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma tgcrHistory_zero_eq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    tgcrHistory A b x₀ m 0 =
      let r₀ := A.linearResidual b x₀
      let vInit := A.toEuclideanLin r₀
      { x := x₀
        r := r₀
        p := fun k ↦ if k = 0 then ‖vInit‖⁻¹ • r₀ else 0
        v := fun k ↦ if k = 0 then ‖vInit‖⁻¹ • vInit else 0 } := rfl

private lemma tgcrHistory_succ_eq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrHistory A b x₀ m (j + 1) =
      let st := tgcrHistory A b x₀ m j
      let α := ⟪st.r, st.v j⟫_ℝ
      let rNext := st.r - α • st.v j
      let i₀ := (j + 1) - m
      let pv := tgcrMGSLoop st.p st.v (fun i ↦ A.toEuclideanLin (st.p i)) i₀ ((j + 1) - i₀)
        (rNext, A.toEuclideanLin rNext)
      { x := st.x + α • st.p j
        r := rNext
        p := fun k ↦ if k = j + 1 then ‖pv.2‖⁻¹ • pv.1 else st.p k
        v := fun k ↦ if k = j + 1 then ‖pv.2‖⁻¹ • pv.2 else st.v k } := rfl

private lemma linNlTgcrHistory_zero_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    linNlTgcrHistory F J₀ x₀ m 0 =
      let r₀ := -F x₀
      let vInit := J₀.toEuclideanLin r₀
      { x := x₀
        r := r₀
        p := fun k ↦ if k = 0 then ‖vInit‖⁻¹ • r₀ else 0
        v := fun k ↦ if k = 0 then ‖vInit‖⁻¹ • vInit else 0 } := rfl

private lemma linNlTgcrHistory_succ_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    linNlTgcrHistory F J₀ x₀ m (j + 1) =
      let st := linNlTgcrHistory F J₀ x₀ m j
      let PMat := nlTgcrWindowMat st.p m j
      let VMat := nlTgcrWindowMat st.v m j
      let y := VMatᵀ.toEuclideanLin st.r
      let rNext := st.r - VMat.toEuclideanLin y
      let pv := tgcrMGSLoop st.p st.v st.v (nlTgcrWinStart m j) (nlTgcrWinLen m j)
        (rNext, J₀.toEuclideanLin rNext)
      { x := st.x + PMat.toEuclideanLin y
        r := rNext
        p := fun k ↦ if k = j + 1 then ‖pv.2‖⁻¹ • pv.1 else st.p k
        v := fun k ↦ if k = j + 1 then ‖pv.2‖⁻¹ • pv.2 else st.v k } := rfl

private lemma nlTgcrHistory_zero_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    nlTgcrHistory F J x₀ m 0 =
      let r₀ := -F x₀
      let vInit := (J x₀).toEuclideanLin r₀
      { x := x₀
        r := r₀
        p := fun k ↦ if k = 0 then ‖vInit‖⁻¹ • r₀ else 0
        v := fun k ↦ if k = 0 then ‖vInit‖⁻¹ • vInit else 0 } := rfl

private lemma nlTgcrHistory_succ_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    nlTgcrHistory F J x₀ m (j + 1) =
      let st := nlTgcrHistory F J x₀ m j
      let PMat := nlTgcrWindowMat st.p m j
      let VMat := nlTgcrWindowMat st.v m j
      let y := VMatᵀ.toEuclideanLin st.r
      let xNext := st.x + PMat.toEuclideanLin y
      let rNext := -F xNext
      let pv := tgcrMGSLoop st.p st.v st.v (nlTgcrWinStart m j) (nlTgcrWinLen m j)
        (rNext, (J xNext).toEuclideanLin rNext)
      { x := xNext
        r := rNext
        p := fun k ↦ if k = j + 1 then ‖pv.2‖⁻¹ • pv.1 else st.p k
        v := fun k ↦ if k = j + 1 then ‖pv.2‖⁻¹ • pv.2 else st.v k } := rfl

private lemma nlTgcrX_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    nlTgcrX F J x₀ m j = (nlTgcrHistory F J x₀ m j).x := rfl

private lemma nlTgcrP_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    nlTgcrP F J x₀ m j = (nlTgcrHistory F J x₀ m j).p j := rfl

private lemma nlTgcrV_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    nlTgcrV F J x₀ m j = (nlTgcrHistory F J x₀ m j).v j := rfl

private lemma nlTgcrY_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    nlTgcrY F J x₀ m j =
      (nlTgcrWindowMat (nlTgcrHistory F J x₀ m j).v m j)ᵀ.toEuclideanLin
        (nlTgcrR F J x₀ m j) := rfl

private lemma linNlTgcrX_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    linNlTgcrX F J₀ x₀ m j = (linNlTgcrHistory F J₀ x₀ m j).x := rfl

private lemma linNlTgcrR_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    linNlTgcrR F J₀ x₀ m j = (linNlTgcrHistory F J₀ x₀ m j).r := rfl

private lemma linNlTgcrV_eq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    linNlTgcrV F J₀ x₀ m j = (linNlTgcrHistory F J₀ x₀ m j).v j := rfl

end HistoryEqns
end InternalHelpers

/-! ### 1. Anderson Multi-Secant Least-Squares and Hessian Symmetry -/

private lemma anderson_ls_pythagoras {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {FMat : Matrix I (Fin m) ℝ} (hInv : IsUnit (FMatᵀ * FMat)) (r : EuclideanSpace ℝ I)
    (θ : EuclideanSpace ℝ (Fin m)) :
    let θStar := ((FMatᵀ * FMat)⁻¹ * FMatᵀ).toEuclideanLin r
    ‖r - FMat.toEuclideanLin θ‖ ^ 2 =
      ‖r - FMat.toEuclideanLin θStar‖ ^ 2 + ‖FMat.toEuclideanLin (θStar - θ)‖ ^ 2 := by
  intro θStar
  have hortho : ⟪r - FMat.toEuclideanLin θStar, FMat.toEuclideanLin (θStar - θ)⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_right, map_sub, ← toEuclideanLin_mul_apply FMatᵀ FMat,
      ← toEuclideanLin_mul_apply (FMatᵀ * FMat), ← Matrix.mul_assoc, mul_inv_of_isUnit hInv,
      Matrix.one_mul, sub_self, inner_zero_left]
  have hsplit : r - FMat.toEuclideanLin θ =
      (r - FMat.toEuclideanLin θStar) + FMat.toEuclideanLin (θStar - θ) := by rw [map_sub]; abel
  rw [hsplit, norm_add_sq_real, hortho, mul_zero, add_zero]

/-- When `FMatᵀ * FMat` is invertible, `θStar = ((FMatᵀ * FMat)⁻¹ * FMatᵀ) F(x)` minimizes
`‖F(x) - FMat θ‖` over `θ ∈ ℝ^m`. -/
theorem andersonTheta_isLeast_norm_sub {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (x : EuclideanSpace ℝ I)
    {FMat : Matrix I (Fin m) ℝ} (hInv : IsUnit (FMatᵀ * FMat)) :
    let θStar := ((FMatᵀ * FMat)⁻¹ * FMatᵀ).toEuclideanLin (F x)
    IsLeast (Set.range fun θ : EuclideanSpace ℝ (Fin m) ↦ ‖F x - FMat.toEuclideanLin θ‖)
      ‖F x - FMat.toEuclideanLin θStar‖ := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact norm_le_of_sq_eq_add_sq (norm_nonneg _)
    (anderson_ls_pythagoras hInv (F x) θ)

/-- Uniqueness of the Anderson least-squares weight vector `θStar` when `FMatᵀ * FMat` is
invertible. -/
theorem andersonTheta_unique_minimizer {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (x : EuclideanSpace ℝ I)
    {FMat : Matrix I (Fin m) ℝ} (hInv : IsUnit (FMatᵀ * FMat)) (θ : EuclideanSpace ℝ (Fin m)) :
    let θStar := ((FMatᵀ * FMat)⁻¹ * FMatᵀ).toEuclideanLin (F x)
    ‖F x - FMat.toEuclideanLin θ‖ ≤ ‖F x - FMat.toEuclideanLin θStar‖ ↔ θ = θStar := by
  intro θStar
  rw [norm_le_iff_sub_zero_of_sq_eq_add (norm_nonneg _) (norm_nonneg _)
    (anderson_ls_pythagoras hInv (F x) θ)]
  refine ⟨fun hz ↦ ?_, fun h ↦ by rw [h, sub_self, map_zero]⟩
  have h1 := congrArg (((FMatᵀ * FMat)⁻¹ * FMatᵀ).toEuclideanLin) hz
  rw [map_zero, ← toEuclideanLin_mul_apply, Matrix.mul_assoc, inv_mul_of_isUnit hInv,
    toEuclideanLin_one_apply] at h1
  exact (sub_eq_zero.mp h1).symm

/-- Rewriting the Anderson Acceleration iterate from `θStar` into the quasi-Newton form
`x - G_j F(x)` with `G_{prev} = -β I`. -/
theorem andersonIterFromTheta_eq_sub_quasiNewton {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (β : ℝ) (x : EuclideanSpace ℝ I)
    (XMat FMat : Matrix I (Fin m) ℝ) :
    let θStar := ((FMatᵀ * FMat)⁻¹ * FMatᵀ).toEuclideanLin (F x)
    andersonIterFromTheta F β x XMat FMat θStar =
      x - (andersonQuasiNewtonMatrix (-β • (1 : Matrix I I ℝ)) XMat FMat).toEuclideanLin (F x) := by
  intro θStar
  have hmat : andersonQuasiNewtonMatrix (-β • (1 : Matrix I I ℝ)) XMat FMat =
      -(β • (1 : Matrix I I ℝ)) + (XMat + β • FMat) * ((FMatᵀ * FMat)⁻¹ * FMatᵀ) := by
    simp [andersonQuasiNewtonMatrix_def, Matrix.mul_assoc, sub_neg_eq_add]
  rw [andersonIterFromTheta_def, hmat]
  dsimp only [θStar]
  simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
  abel

/-- Type-II Broyden multi-secant equation `G_j FMat = XMat` when `FMatᵀ * FMat` is invertible. -/
theorem andersonQuasiNewtonMatrix_mul_eq {I : Type*} [Fintype I] {m : ℕ} (GPrev : Matrix I I ℝ)
    (XMat : Matrix I (Fin m) ℝ) {FMat : Matrix I (Fin m) ℝ} (hInv : IsUnit (FMatᵀ * FMat)) :
    andersonQuasiNewtonMatrix GPrev XMat FMat * FMat = XMat := by
  rw [andersonQuasiNewtonMatrix_def, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    inv_mul_of_isUnit hInv, Matrix.mul_one, add_sub_cancel]

private lemma andersonQuasiNewtonMatrix_ortho_sub {I : Type*} [Fintype I] {m : ℕ}
    (GPrev : Matrix I I ℝ) (XMat : Matrix I (Fin m) ℝ) {FMat : Matrix I (Fin m) ℝ}
    (hInv : IsUnit (FMatᵀ * FMat)) {G : Matrix I I ℝ} (hG : G * FMat = XMat) :
    let G_j := andersonQuasiNewtonMatrix GPrev XMat FMat
    (G_j - GPrev) * (G - G_j)ᵀ = 0 := by
  intro G_j
  have hdiff : G_j - GPrev = (XMat - GPrev * FMat) * (FMatᵀ * FMat)⁻¹ * FMatᵀ := by
    simp [G_j, andersonQuasiNewtonMatrix_def]
  have hsec : FMatᵀ * (G - G_j)ᵀ = 0 := by
    rw [← Matrix.transpose_mul, Matrix.sub_mul, hG,
      andersonQuasiNewtonMatrix_mul_eq GPrev XMat hInv, sub_self, Matrix.transpose_zero]
  rw [hdiff, Matrix.mul_assoc, Matrix.mul_assoc, hsec, Matrix.mul_zero, Matrix.mul_zero]

/-- Frobenius-norm Pythagorean identity `‖G - GPrev‖^2 = ‖G_j - GPrev‖^2 + ‖G - G_j‖^2` for every
`G` satisfying `G FMat = XMat`. -/
theorem andersonQuasiNewtonMatrix_frobenius_sq_eq {I : Type*} [Fintype I] {m : ℕ}
    (GPrev : Matrix I I ℝ) (XMat : Matrix I (Fin m) ℝ) {FMat : Matrix I (Fin m) ℝ}
    (hInv : IsUnit (FMatᵀ * FMat)) {G : Matrix I I ℝ} (hG : G * FMat = XMat) :
    let G_j := andersonQuasiNewtonMatrix GPrev XMat FMat
    ‖G - GPrev‖ ^ 2 = ‖G_j - GPrev‖ ^ 2 + ‖G - G_j‖ ^ 2 := by
  intro G_j
  rw [show G - GPrev = (G_j - GPrev) + (G - G_j) by abel]
  exact frobenius_norm_add_sq_of_mul_transpose_eq_zero
    (andersonQuasiNewtonMatrix_ortho_sub GPrev XMat hInv hG)

/-- `andersonQuasiNewtonMatrix GPrev XMat FMat` minimizes `‖G - GPrev‖` in Frobenius norm over
`{G | G FMat = XMat}`. -/
theorem andersonQuasiNewtonMatrix_isLeast_frobenius {I : Type*} [Fintype I] {m : ℕ}
    (GPrev : Matrix I I ℝ) (XMat : Matrix I (Fin m) ℝ) {FMat : Matrix I (Fin m) ℝ}
    (hInv : IsUnit (FMatᵀ * FMat)) :
    let G_j := andersonQuasiNewtonMatrix GPrev XMat FMat
    IsLeast ((fun G : Matrix I I ℝ ↦ ‖G - GPrev‖) '' {G | G * FMat = XMat}) ‖G_j - GPrev‖ := by
  refine ⟨⟨_, andersonQuasiNewtonMatrix_mul_eq GPrev XMat hInv, rfl⟩, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  exact norm_le_of_sq_eq_add_sq (norm_nonneg _)
    (andersonQuasiNewtonMatrix_frobenius_sq_eq GPrev XMat hInv hG)

/-- Unique Frobenius minimum-norm property of `andersonQuasiNewtonMatrix` over
`{G | G FMat = XMat}`. -/
theorem andersonQuasiNewtonMatrix_unique_minimizer {I : Type*} [Fintype I] {m : ℕ}
    (GPrev : Matrix I I ℝ) (XMat : Matrix I (Fin m) ℝ) {FMat : Matrix I (Fin m) ℝ}
    (hInv : IsUnit (FMatᵀ * FMat)) {G : Matrix I I ℝ} (hG : G * FMat = XMat) :
    let G_j := andersonQuasiNewtonMatrix GPrev XMat FMat
    ‖G - GPrev‖ ≤ ‖G_j - GPrev‖ ↔ G = G_j := by
  intro G_j
  rw [norm_le_iff_sub_zero_of_sq_eq_add (norm_nonneg _) (norm_nonneg _)
    (andersonQuasiNewtonMatrix_frobenius_sq_eq GPrev XMat hInv hG), sub_eq_zero]

/-- Specialization to `GPrev = -β • 1`: unique minimization of `‖G + β • 1‖` over
`{G | G FMat = XMat}`. -/
theorem andersonQuasiNewtonMatrix_neg_smul_one_isLeast {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} (β : ℝ) (XMat : Matrix I (Fin m) ℝ) {FMat : Matrix I (Fin m) ℝ}
    (hInv : IsUnit (FMatᵀ * FMat)) :
    let G_j := andersonQuasiNewtonMatrix (-β • (1 : Matrix I I ℝ)) XMat FMat
    IsLeast ((fun G : Matrix I I ℝ ↦ ‖G + β • (1 : Matrix I I ℝ)‖) '' {G | G * FMat = XMat})
      ‖G_j + β • (1 : Matrix I I ℝ)‖ ∧
      ∀ G : Matrix I I ℝ, G * FMat = XMat →
        (‖G + β • (1 : Matrix I I ℝ)‖ ≤ ‖G_j + β • (1 : Matrix I I ℝ)‖ ↔ G = G_j) := by
  have hsub : ∀ M : Matrix I I ℝ, M + β • (1 : Matrix I I ℝ) = M - (-β • (1 : Matrix I I ℝ)) :=
    fun M ↦ by simp [sub_neg_eq_add]
  simp_rw [hsub]
  exact ⟨andersonQuasiNewtonMatrix_isLeast_frobenius (-β • 1) XMat hInv,
    fun _ hG ↦ andersonQuasiNewtonMatrix_unique_minimizer (-β • 1) XMat hInv hG⟩

/-- Necessity in Schnabel's multi-secant symmetry criterion: if `G * FMat = XMat` and `G` is
symmetric, then `XMatᵀ * FMat` is symmetric (`XMatᵀ * FMat = FMatᵀ * XMat`). -/
theorem multiSecant_transpose_mul_isSymm_of_isSymm {I K : Type*} [Fintype I] {G : Matrix I I ℝ}
    {XMat FMat : Matrix I K ℝ} (hSec : G * FMat = XMat) (hSymm : G.IsSymm) :
    (XMatᵀ * FMat).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, ← hSec,
    Matrix.transpose_mul, hSymm.eq, Matrix.mul_assoc]

/-- Schnabel's multi-secant symmetry equivalence: when `FMatᵀ * FMat` is invertible, a symmetric
matrix `G` satisfies `G * FMat = XMat` if and only if `XMatᵀ * FMat` is symmetric. -/
theorem multiSecant_symm_iff_transpose_mul_isSymm {I : Type*} [Fintype I] {m : ℕ}
    (XMat : Matrix I (Fin m) ℝ) {FMat : Matrix I (Fin m) ℝ} (hInv : IsUnit (FMatᵀ * FMat)) :
    (∃ G : Matrix I I ℝ, G.IsSymm ∧ G * FMat = XMat) ↔ (XMatᵀ * FMat).IsSymm := by
  refine ⟨fun ⟨_, hS, hSec⟩ ↦ multiSecant_transpose_mul_isSymm_of_isSymm hSec hS, fun hXFSymm ↦ ?_⟩
  have hInvSymm : ((FMatᵀ * FMat)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  let M : Matrix I (Fin m) ℝ := FMat * (FMatᵀ * FMat)⁻¹
  let G : Matrix I I ℝ := XMat * Mᵀ + M * XMatᵀ - M * (FMatᵀ * XMat) * Mᵀ
  have hMF : Mᵀ * FMat = 1 := by
    simp only [M, Matrix.transpose_mul, hInvSymm.eq, Matrix.mul_assoc, inv_mul_of_isUnit hInv]
  have hXF : FMatᵀ * XMat = XMatᵀ * FMat := by
    simpa [Matrix.IsSymm, Matrix.transpose_mul] using hXFSymm
  refine ⟨G, ?_, ?_⟩
  · simp only [G, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, hXF]
    ext i j; simp [Matrix.mul_assoc]; ring
  · calc G * FMat
      _ = XMat * (Mᵀ * FMat) + M * (XMatᵀ * FMat) - M * (FMatᵀ * XMat) * (Mᵀ * FMat) := by
        simp [G, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
      _ = XMat := by rw [hMF, hXF, Matrix.mul_one, Matrix.mul_one, add_sub_cancel_right]

/-- Exact Hessian symmetry identity: if `FMat = H * XMat` for a symmetric matrix `H`, then
`XMatᵀ * FMat = XMatᵀ * H * XMat` is symmetric (`XMatᵀ * FMat = FMatᵀ * XMat`). -/
theorem hessian_secant_transpose_mul_isSymm {I K : Type*} [Fintype I] {H : Matrix I I ℝ}
    {XMat FMat : Matrix I K ℝ} (hH : H.IsSymm) (hF : FMat = H * XMat) :
    (XMatᵀ * FMat).IsSymm ∧ XMatᵀ * FMat = FMatᵀ * XMat := by
  have hsymm : (XMatᵀ * FMat).IsSymm := by
    rw [hF, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH.eq, Matrix.mul_assoc]
  exact ⟨hsymm, by simpa [Matrix.IsSymm, Matrix.transpose_mul] using hsymm.symm⟩

/-! ### 2. Linearized-Update `nlTGCR(m)` Equivalence and Window Orthogonality -/

section LinearizedNlTGCR

private lemma inner_sub_proj_self_norm_inv {I : Type*} [Fintype I] (w u : EuclideanSpace ℝ I) :
    ⟪u - ⟪u, ‖w‖⁻¹ • w⟫_ℝ • (‖w‖⁻¹ • w), ‖w‖⁻¹ • w⟫_ℝ = 0 := by
  by_cases hw : w = 0
  · simp [hw]
  · have hv : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hvv : ⟪‖w‖⁻¹ • w, ‖w‖⁻¹ • w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hvv, mul_one, sub_self]

private lemma mgs_congr {I : Type*} [Fintype I] (p₁ p₂ v₁ v₂ w₁ w₂ : ℕ → EuclideanSpace ℝ I)
    (i₀ cnt : ℕ) (hp : ∀ i, i₀ ≤ i → i < i₀ + cnt → p₁ i = p₂ i)
    (hv : ∀ i, i₀ ≤ i → i < i₀ + cnt → v₁ i = v₂ i)
    (hw : ∀ i, i₀ ≤ i → i < i₀ + cnt → w₁ i = w₂ i)
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) :
    tgcrMGSLoop p₁ v₁ w₁ i₀ cnt pv = tgcrMGSLoop p₂ v₂ w₂ i₀ cnt pv := by
  induction cnt with
  | zero => rfl
  | succ cnt ih =>
    have hprev := ih (fun i h1 h2 ↦ hp i h1 (by omega)) (fun i h1 h2 ↦ hv i h1 (by omega))
      (fun i h1 h2 ↦ hw i h1 (by omega))
    simp only [tgcrMGSLoop_succ, hprev, hp (i₀ + cnt) (by omega) (by omega),
      hv (i₀ + cnt) (by omega) (by omega), hw (i₀ + cnt) (by omega) (by omega)]

private lemma tgcrMGSLoop_ortho {I : Type*} [Fintype I] (pHist vHist : ℕ → EuclideanSpace ℝ I)
    (i₀ cnt : ℕ) (hUnit : ∀ a, i₀ ≤ a → a < i₀ + cnt → ∃ w, vHist a = ‖w‖⁻¹ • w)
    (hPair : ∀ a b, i₀ ≤ a → a < b → b < i₀ + cnt → ⟪vHist b, vHist a⟫_ℝ = 0)
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) :
    ∀ a, i₀ ≤ a → a < i₀ + cnt → ⟪(tgcrMGSLoop pHist vHist vHist i₀ cnt pv).2, vHist a⟫_ℝ = 0 := by
  induction cnt with
  | zero => intro a h1 h2; omega
  | succ cnt ih =>
    intro a ha1 ha2
    simp only [tgcrMGSLoop_succ]
    rcases eq_or_lt_of_le (by omega : a ≤ i₀ + cnt) with rfl | halt
    · rcases hUnit (i₀ + cnt) ha1 ha2 with ⟨w, hw⟩
      rw [hw]; exact inner_sub_proj_self_norm_inv w _
    · have hprev := ih (fun x hx1 hx2 ↦ hUnit x hx1 (by omega))
        (fun x y hx1 hxy hy2 ↦ hPair x y hx1 hxy (by omega)) a ha1 halt
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hprev,
        hPair a (i₀ + cnt) ha1 halt (by omega), mul_zero, sub_zero]

private lemma nlTgcrWindowMat_toEuclideanLin_eq_sum {I : Type*} (u : ℕ → EuclideanSpace ℝ I)
    (m j : ℕ) (y : EuclideanSpace ℝ (Fin (nlTgcrWinLen m j))) :
    (nlTgcrWindowMat u m j).toEuclideanLin y =
      ∑ col : Fin (nlTgcrWinLen m j), y.ofLp col • u (nlTgcrWinStart m j + col.1) := by
  ext row
  rw [ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  rw [show nlTgcrWindowMat u m j row col = (u (nlTgcrWinStart m j + col.1)).ofLp row from rfl,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma nlTgcrWindowMat_transpose_apply {I : Type*} [Fintype I] [DecidableEq I]
    (v : ℕ → EuclideanSpace ℝ I) (m j : ℕ) (r : EuclideanSpace ℝ I)
    (col : Fin (nlTgcrWinLen m j)) :
    ((nlTgcrWindowMat v m j)ᵀ.toEuclideanLin r).ofLp col =
      ⟪r, v (nlTgcrWinStart m j + col.1)⟫_ℝ := by
  rw [ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  rw [show (nlTgcrWindowMat v m j)ᵀ col row = (v (nlTgcrWinStart m j + col.1)).ofLp row from rfl]
  simp

section WithDecEq

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma tgcrMGSLoop_map_eq (A : Matrix I I ℝ) (pHist vHist wHist : ℕ → EuclideanSpace ℝ I)
    (i₀ cnt : ℕ) (hpv : ∀ i, i₀ ≤ i → i < i₀ + cnt → A.toEuclideanLin (pHist i) = vHist i)
    (pv : EuclideanSpace ℝ I × EuclideanSpace ℝ I) (hInit : A.toEuclideanLin pv.1 = pv.2) :
    A.toEuclideanLin (tgcrMGSLoop pHist vHist wHist i₀ cnt pv).1 =
      (tgcrMGSLoop pHist vHist wHist i₀ cnt pv).2 := by
  induction cnt with
  | zero => exact hInit
  | succ cnt ih =>
    simp only [tgcrMGSLoop_succ, map_sub, map_smul, ih fun i h1 h2 ↦ hpv i h1 (by omega),
      hpv (i₀ + cnt) (by omega) (by omega)]

private lemma tgcrV_eq_apply_tgcrP (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m k : ℕ) :
    A.toEuclideanLin (tgcrP A b x₀ m k) = tgcrV A b x₀ m k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [tgcrP_zero, tgcrV_zero, map_smul]
    | succ j =>
      rw [tgcrP_succ, tgcrV_succ, map_smul]; congr 1
      exact tgcrMGSLoop_map_eq A _ _ _ _ _ (fun i _ hi2 ↦ ih i (by omega)) _ rfl

private lemma tgcrV_exists_norm_inv (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m k : ℕ) :
    ∃ w : EuclideanSpace ℝ I, tgcrV A b x₀ m k = ‖w‖⁻¹ • w := by
  cases k with
  | zero => exact ⟨_, tgcrV_zero A b x₀ m⟩
  | succ j => exact ⟨_, tgcrV_succ A b x₀ m j⟩

private lemma tgcrV_banded_ortho (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m k i : ℕ)
    (hik : i < k) (hkim : k ≤ i + m) : ⟪tgcrV A b x₀ m k, tgcrV A b x₀ m i⟫_ℝ = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    cases k with
    | zero => omega
    | succ j =>
      rw [tgcrV_succ, inner_smul_left, RCLike.conj_to_real, tgcrPreVec_def,
        mgs_congr _ _ _ _ _ _ _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
          (fun x _ _ ↦ tgcrV_eq_apply_tgcrP A b x₀ m x)]
      rw [tgcrMGSLoop_ortho _ _ _ _ (fun a _ _ ↦ tgcrV_exists_norm_inv A b x₀ m a)
        (fun a c ha1 hac hc2 ↦ ih c (by omega) a hac (by omega)) _ i (by omega) (by omega),
        mul_zero]

private lemma tgcrR_ortho_window (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m j i : ℕ)
    (hi1 : j - m ≤ i) (hi2 : i < j) : ⟪tgcrR A b x₀ m j, tgcrV A b x₀ m i⟫_ℝ = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [tgcrR_succ, tgcrAlpha_def]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi2) with rfl | hilt
    · rcases tgcrV_exists_norm_inv A b x₀ m i with ⟨w, hw⟩
      rw [hw]; exact inner_sub_proj_self_norm_inv w _
    · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, ih (by omega) hilt,
        tgcrV_banded_ortho A b x₀ m j i hilt (by omega), mul_zero, sub_zero]

private lemma tgcrHistory_pv_eq_le (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (m : ℕ)
    {k j : ℕ} (hkj : k ≤ j) :
    (tgcrHistory A b x₀ m j).p k = tgcrP A b x₀ m k ∧
      (tgcrHistory A b x₀ m j).v k = tgcrV A b x₀ m k := by
  induction j, hkj using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ j _ ih =>
    rw [tgcrHistory_succ_eq]; dsimp only
    split_ifs with h
    · omega
    · exact ih

/-- For `0 < m`, `linNlTgcrHistory F J₀ x₀ m` coincides at every iteration `j` with `tgcrHistory`
applied to `J₀ x = J₀ x₀ - F(x₀)` from initial guess `x₀`. -/
theorem linNlTgcrHistory_eq_tgcrHistory (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    linNlTgcrHistory F J₀ x₀ m j = tgcrHistory J₀ (J₀.toEuclideanLin x₀ - F x₀) x₀ m j := by
  set b := J₀.toEuclideanLin x₀ - F x₀
  induction j with
  | zero =>
    have hr₀ : J₀.linearResidual b x₀ = -F x₀ := by simp [b, Matrix.linearResidual_def]
    rw [linNlTgcrHistory_zero_eq, tgcrHistory_zero_eq]; simp [hr₀]
  | succ j ih =>
    rw [linNlTgcrHistory_succ_eq, tgcrHistory_succ_eq]
    dsimp only
    rw [ih]
    set st := tgcrHistory J₀ b x₀ m j
    set y := (nlTgcrWindowMat st.v m j)ᵀ.toEuclideanLin st.r
    have hlen : 0 < nlTgcrWinLen m j := by rw [nlTgcrWinLen_def]; omega
    let lastCol : Fin (nlTgcrWinLen m j) := ⟨nlTgcrWinLen m j - 1, Nat.sub_lt hlen zero_lt_one⟩
    have hlastIdx : nlTgcrWinStart m j + lastCol.1 = j := by
      simp only [lastCol, nlTgcrWinLen_def, nlTgcrWinStart_def]; omega
    have hy_single : ∀ u : ℕ → EuclideanSpace ℝ I,
        (nlTgcrWindowMat u m j).toEuclideanLin y = ⟪st.r, st.v j⟫_ℝ • u j := by
      intro u
      rw [nlTgcrWindowMat_toEuclideanLin_eq_sum, Finset.sum_eq_single lastCol]
      · rw [nlTgcrWindowMat_transpose_apply, hlastIdx]
      · intro col _ hne
        have hlt : nlTgcrWinStart m j + col.1 < j := by
          have hne' : col.1 ≠ nlTgcrWinLen m j - 1 := fun h ↦ hne (Fin.ext h)
          have := col.2; have := nlTgcrWinLen_def m j; have := nlTgcrWinStart_def m j; omega
        have hy0 : y.ofLp col = 0 := by
          rw [nlTgcrWindowMat_transpose_apply, (tgcrHistory_pv_eq_le J₀ b x₀ m (le_of_lt hlt)).2]
          exact tgcrR_ortho_window J₀ b x₀ m j _ (by rw [nlTgcrWinStart_def]; omega) hlt
        rw [hy0, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ lastCol) hmem
    have hmgs : tgcrMGSLoop st.p st.v st.v (nlTgcrWinStart m j) (nlTgcrWinLen m j)
        (st.r - ⟪st.r, st.v j⟫_ℝ • st.v j, J₀.toEuclideanLin (st.r - ⟪st.r, st.v j⟫_ℝ • st.v j)) =
        tgcrMGSLoop st.p st.v (fun i ↦ J₀.toEuclideanLin (st.p i)) ((j + 1) - m)
          ((j + 1) - ((j + 1) - m))
          (st.r - ⟪st.r, st.v j⟫_ℝ • st.v j,
            J₀.toEuclideanLin (st.r - ⟪st.r, st.v j⟫_ℝ • st.v j)) := by
      rw [nlTgcrWinLen_def, nlTgcrWinStart_def]
      refine mgs_congr _ _ _ _ _ _ _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun i _ hi2 ↦ ?_) _
      have hij : i ≤ j := by omega
      rw [(tgcrHistory_pv_eq_le J₀ b x₀ m hij).1, (tgcrHistory_pv_eq_le J₀ b x₀ m hij).2,
        tgcrV_eq_apply_tgcrP]
    simp only [hy_single st.p, hy_single st.v, hmgs]

/-- Iterate equivalence between `linNlTgcrX` and `tgcrX` for `0 < m`. -/
theorem linNlTgcrX_eq_tgcrX (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (J₀ : Matrix I I ℝ)
    (x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    linNlTgcrX F J₀ x₀ m j = tgcrX J₀ (J₀.toEuclideanLin x₀ - F x₀) x₀ m j :=
  congrArg TGCRHistory.x (linNlTgcrHistory_eq_tgcrHistory F J₀ x₀ hm j)

/-- Residual equivalence between `linNlTgcrR` and `tgcrR` for `0 < m`. -/
theorem linNlTgcrR_eq_tgcrR (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (J₀ : Matrix I I ℝ)
    (x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    linNlTgcrR F J₀ x₀ m j = tgcrR J₀ (J₀.toEuclideanLin x₀ - F x₀) x₀ m j :=
  congrArg TGCRHistory.r (linNlTgcrHistory_eq_tgcrHistory F J₀ x₀ hm j)

/-- Search-direction equivalence between `linNlTgcrP` and `tgcrP` for `0 < m`. -/
theorem linNlTgcrP_eq_tgcrP (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (J₀ : Matrix I I ℝ)
    (x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    linNlTgcrP F J₀ x₀ m j = tgcrP J₀ (J₀.toEuclideanLin x₀ - F x₀) x₀ m j :=
  congrArg (·.p j) (linNlTgcrHistory_eq_tgcrHistory F J₀ x₀ hm j)

/-- Image-direction equivalence between `linNlTgcrV` and `tgcrV` for `0 < m`. -/
theorem linNlTgcrV_eq_tgcrV (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (J₀ : Matrix I I ℝ)
    (x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    linNlTgcrV F J₀ x₀ m j = tgcrV J₀ (J₀.toEuclideanLin x₀ - F x₀) x₀ m j :=
  congrArg (·.v j) (linNlTgcrHistory_eq_tgcrHistory F J₀ x₀ hm j)

private lemma tgcrHistory_shift_zero (A : Matrix I I ℝ) (r₀ x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    tgcrHistory A (A.toEuclideanLin x₀ + r₀) x₀ m j =
      { (tgcrHistory A r₀ 0 m j) with x := x₀ + (tgcrHistory A r₀ 0 m j).x } := by
  induction j with
  | zero =>
    have hr : A.linearResidual (A.toEuclideanLin x₀ + r₀) x₀ = r₀ := by
      simp [Matrix.linearResidual_def]
    rw [tgcrHistory_zero_eq, tgcrHistory_zero_eq]; simp [hr]
  | succ j ih =>
    rw [tgcrHistory_succ_eq, tgcrHistory_succ_eq]; dsimp only; rw [ih]; ext <;> simp [add_assoc]

/-- Equivalence of `linNlTgcrHistory` with `TGCR(m)` solving `J₀ δ = -F(x₀)` from `δ₀ = 0` and
shifting iterates by `x₀ + δ_j`. -/
theorem linNlTgcrHistory_eq_shift_zero_tgcrHistory (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    linNlTgcrHistory F J₀ x₀ m j =
      { (tgcrHistory J₀ (-F x₀) 0 m j) with x := x₀ + tgcrX J₀ (-F x₀) 0 m j } := by
  rw [linNlTgcrHistory_eq_tgcrHistory F J₀ x₀ hm j, sub_eq_add_neg, tgcrHistory_shift_zero]; rfl

/-- Banded orthogonality of image directions `linNlTgcrV` within truncation distance `m`. -/
theorem linNlTgcrV_orthogonal (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (J₀ : Matrix I I ℝ)
    (x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) {i k : ℕ} (hne : i ≠ k)
    (hdist : Nat.dist i k ≤ m) :
    ⟪linNlTgcrV F J₀ x₀ m i, linNlTgcrV F J₀ x₀ m k⟫_ℝ = 0 := by
  rw [linNlTgcrV_eq_tgcrV F J₀ x₀ hm i, linNlTgcrV_eq_tgcrV F J₀ x₀ hm k]
  unfold Nat.dist at hdist
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [real_inner_comm]; exact tgcrV_banded_ortho J₀ _ x₀ m k i hlt (by omega)
  · exact tgcrV_banded_ortho J₀ _ x₀ m i k hgt (by omega)

/-- Residual orthogonality `⟪r_j, v_i⟫_ℝ = 0` in `linNlTgcrHistory` when
`nlTgcrWinStart m (j - 1) ≤ i < j`. -/
theorem linNlTgcrR_orthogonal_prev (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) {j i : ℕ}
    (hlo : nlTgcrWinStart m (j - 1) ≤ i) (hhi : i < j) :
    ⟪linNlTgcrR F J₀ x₀ m j, linNlTgcrV F J₀ x₀ m i⟫_ℝ = 0 := by
  rw [linNlTgcrR_eq_tgcrR F J₀ x₀ hm j, linNlTgcrV_eq_tgcrV F J₀ x₀ hm i]
  rw [nlTgcrWinStart_def] at hlo
  exact tgcrR_ortho_window J₀ _ x₀ m j i (by omega) hhi

/-- In `linNlTgcrHistory` (`0 < m`), all non-final entries `col.1 + 1 < nlTgcrWinLen m j` of
`y_j = V_j^T r_j` vanish. -/
theorem linNlTgcr_window_coeff_eq_zero_of_lt (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (j : ℕ)
    (col : Fin (nlTgcrWinLen m j)) (hcol : col.1 + 1 < nlTgcrWinLen m j) :
    ((nlTgcrWindowMat (linNlTgcrHistory F J₀ x₀ m j).v m j)ᵀ.toEuclideanLin
      (linNlTgcrR F J₀ x₀ m j)).ofLp col = 0 := by
  rw [linNlTgcrHistory_eq_tgcrHistory F J₀ x₀ hm j, linNlTgcrR_eq_tgcrR F J₀ x₀ hm j,
    nlTgcrWindowMat_transpose_apply]
  have hlt : nlTgcrWinStart m j + col.1 < j := by
    have := nlTgcrWinLen_def m j; have := nlTgcrWinStart_def m j; omega
  rw [(tgcrHistory_pv_eq_le _ _ _ _ (le_of_lt hlt)).2]
  exact tgcrR_ortho_window J₀ _ x₀ m j _ (by rw [nlTgcrWinStart_def]; omega) hlt

/-- In `linNlTgcrHistory`, the final entry `col.1 + 1 = nlTgcrWinLen m j` of `y_j = V_j^T r_j`
equals `⟪r_j, v_j⟫_ℝ`. -/
theorem linNlTgcr_window_coeff_last (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ)
    (col : Fin (nlTgcrWinLen m j)) (hcol : col.1 + 1 = nlTgcrWinLen m j) :
    ((nlTgcrWindowMat (linNlTgcrHistory F J₀ x₀ m j).v m j)ᵀ.toEuclideanLin
      (linNlTgcrR F J₀ x₀ m j)).ofLp col =
        ⟪linNlTgcrR F J₀ x₀ m j, linNlTgcrV F J₀ x₀ m j⟫_ℝ := by
  have hidx : nlTgcrWinStart m j + col.1 = j := by
    have := nlTgcrWinLen_def m j; have := nlTgcrWinStart_def m j; omega
  rw [nlTgcrWindowMat_transpose_apply, hidx, linNlTgcrV_eq]

private lemma linNlTgcrHistory_p_eq_le (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m : ℕ) {k j : ℕ} (hkj : k ≤ j) :
    (linNlTgcrHistory F J₀ x₀ m j).p k = linNlTgcrP F J₀ x₀ m k := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [linNlTgcrHistory_succ_eq]; dsimp only
    split_ifs with h
    · omega
    · exact ih

/-- The displacement `linNlTgcrX F J₀ x₀ m k - x₀` lies in the span of `{p_0, ..., p_{k-1}}`. -/
theorem linNlTgcrX_sub_mem_span (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J₀ : Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m k : ℕ) :
    linNlTgcrX F J₀ x₀ m k - x₀ ∈ Submodule.span ℝ (linNlTgcrP F J₀ x₀ m '' Set.Iio k) := by
  induction k with
  | zero => rw [linNlTgcrX_eq, linNlTgcrHistory_zero_eq]; simp
  | succ k ih =>
    have hmono : Submodule.span ℝ (linNlTgcrP F J₀ x₀ m '' Set.Iio k) ≤
        Submodule.span ℝ (linNlTgcrP F J₀ x₀ m '' Set.Iio (k + 1)) :=
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k)))
    have hstep : linNlTgcrX F J₀ x₀ m (k + 1) - x₀ = (linNlTgcrX F J₀ x₀ m k - x₀) +
        (nlTgcrWindowMat (linNlTgcrHistory F J₀ x₀ m k).p m k).toEuclideanLin
          ((nlTgcrWindowMat (linNlTgcrHistory F J₀ x₀ m k).v m k)ᵀ.toEuclideanLin
            (linNlTgcrR F J₀ x₀ m k)) := by
      rw [linNlTgcrX_eq, linNlTgcrHistory_succ_eq, linNlTgcrX_eq, linNlTgcrR_eq]; dsimp only; abel
    rw [hstep]
    refine Submodule.add_mem _ (hmono ih) ?_
    rw [nlTgcrWindowMat_toEuclideanLin_eq_sum]
    refine Submodule.sum_mem _ fun col _ ↦ Submodule.smul_mem _ _ ?_
    have hlt : nlTgcrWinStart m k + col.1 < k + 1 := by
      have := col.2; have := nlTgcrWinLen_def m k; have := nlTgcrWinStart_def m k; omega
    rw [linNlTgcrHistory_p_eq_le F J₀ x₀ m (Nat.le_of_lt_succ hlt)]
    exact Submodule.subset_span ⟨_, hlt, rfl⟩

end WithDecEq
end LinearizedNlTGCR

/-! ### 3. Inexact-Newton Viewpoint: Residual Projection and Merit Descent -/

section InexactNewtonViewpoint

section GeneralIndex

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- In nonlinear `nlTGCR(m)`, the stored residual at every iteration `j` equals `-F(x_j)`. -/
@[simp, grind =]
theorem nlTgcrR_eq_neg_apply (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    nlTgcrR F J x₀ m j = -F (nlTgcrX F J x₀ m j) := by
  cases j <;> rfl

private lemma nlTgcrHistory_pv_eq_le (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m : ℕ) {k j : ℕ}
    (hkj : k ≤ j) :
    (nlTgcrHistory F J x₀ m j).p k = nlTgcrP F J x₀ m k ∧
      (nlTgcrHistory F J x₀ m j).v k = nlTgcrV F J x₀ m k := by
  induction j, hkj using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ j _ ih =>
    rw [nlTgcrHistory_succ_eq]; dsimp only; split_ifs with h
    · omega
    · exact ih

private lemma nlTgcrV_exists_norm_inv (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m k : ℕ) :
    ∃ w : EuclideanSpace ℝ I, nlTgcrV F J x₀ m k = ‖w‖⁻¹ • w := by
  cases k with
  | zero =>
    rw [nlTgcrV_eq, nlTgcrHistory_zero_eq]; dsimp only; simp only [↓reduceIte]; exact ⟨_, rfl⟩
  | succ s =>
    rw [nlTgcrV_eq, nlTgcrHistory_succ_eq]; dsimp only; simp only [↓reduceIte]; exact ⟨_, rfl⟩

private lemma norm_nlTgcrV_eq_one_of_ne_zero (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m k : ℕ)
    (hvk : nlTgcrV F J x₀ m k ≠ 0) : ‖nlTgcrV F J x₀ m k‖ = 1 := by
  rcases nlTgcrV_exists_norm_inv F J x₀ m k with ⟨w, hw⟩
  have hw0 : w ≠ 0 := fun h0 ↦ hvk (by simp [hw, h0])
  rw [hw, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]

private lemma nlTgcrV_banded_ortho (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m k i : ℕ)
    (hik : i < k) (hkim : k ≤ i + m) : ⟪nlTgcrV F J x₀ m k, nlTgcrV F J x₀ m i⟫_ℝ = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    cases k with
    | zero => omega
    | succ s =>
      have hpv : ∀ x, x < nlTgcrWinStart m s + nlTgcrWinLen m s → x ≤ s := fun x hx ↦ by
        rw [nlTgcrWinStart_def, nlTgcrWinLen_def] at hx; omega
      rw [nlTgcrV_eq, nlTgcrHistory_succ_eq]; dsimp only
      simp only [↓reduceIte, inner_smul_left, RCLike.conj_to_real]
      rw [mgs_congr _ (nlTgcrP F J x₀ m) _ (nlTgcrV F J x₀ m) _ (nlTgcrV F J x₀ m) _ _
          (fun x _ hx2 ↦ (nlTgcrHistory_pv_eq_le F J x₀ m (hpv x hx2)).1)
          (fun x _ hx2 ↦ (nlTgcrHistory_pv_eq_le F J x₀ m (hpv x hx2)).2)
          (fun x _ hx2 ↦ (nlTgcrHistory_pv_eq_le F J x₀ m (hpv x hx2)).2),
        tgcrMGSLoop_ortho (nlTgcrP F J x₀ m) (nlTgcrV F J x₀ m) _ _
          (fun a _ _ ↦ nlTgcrV_exists_norm_inv F J x₀ m a)
          (fun a c ha1 hac hc2 ↦ ih c (by have := hpv c hc2; omega) a hac
            (by have := hpv c hc2; rw [nlTgcrWinStart_def] at ha1; omega))
          _ i (by rw [nlTgcrWinStart_def]; omega)
          (by rw [nlTgcrWinStart_def, nlTgcrWinLen_def]; omega), mul_zero]

/-- Orthonormality `V_jᵀ * V_j = 1` of the sliding-window image matrix in nonlinear `nlTGCR(m)`
whenever all window directions `v_i` (`nlTgcrWinStart m j ≤ i ≤ j`) are nonzero. -/
theorem nlTgcrWindowMat_v_orthonormal (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ)
    (hnb : ∀ i, nlTgcrWinStart m j ≤ i → i ≤ j → nlTgcrV F J x₀ m i ≠ 0) :
    (nlTgcrWindowMat (nlTgcrHistory F J x₀ m j).v m j)ᵀ *
      nlTgcrWindowMat (nlTgcrHistory F J x₀ m j).v m j = 1 := by
  ext r c
  have hr_lt : r.1 < (j + 1) - ((j + 1) - m) := r.2
  have hc_lt : c.1 < (j + 1) - ((j + 1) - m) := c.2
  have hr_le : nlTgcrWinStart m j + r.1 ≤ j := by rw [nlTgcrWinStart_def]; omega
  have hc_le : nlTgcrWinStart m j + c.1 ≤ j := by rw [nlTgcrWinStart_def]; omega
  have entry_eq : ((nlTgcrWindowMat (nlTgcrHistory F J x₀ m j).v m j)ᵀ *
      nlTgcrWindowMat (nlTgcrHistory F J x₀ m j).v m j) r c =
      ⟪nlTgcrV F J x₀ m (nlTgcrWinStart m j + r.1),
        nlTgcrV F J x₀ m (nlTgcrWinStart m j + c.1)⟫_ℝ := by
    rw [Matrix.mul_apply, PiLp.inner_apply, ← (nlTgcrHistory_pv_eq_le F J x₀ m hr_le).2,
      ← (nlTgcrHistory_pv_eq_le F J x₀ m hc_le).2]
    refine Finset.sum_congr rfl fun row _ ↦ ?_
    change ((nlTgcrHistory F J x₀ m j).v (nlTgcrWinStart m j + r.1)).ofLp row *
      ((nlTgcrHistory F J x₀ m j).v (nlTgcrWinStart m j + c.1)).ofLp row = _
    simp [mul_comm]
  rw [entry_eq]
  by_cases hrc : r = c
  · subst hrc
    rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq,
      norm_nlTgcrV_eq_one_of_ne_zero F J x₀ m _ (hnb _ (Nat.le_add_right _ _) hr_le), one_pow]
  · rw [Matrix.one_apply_ne hrc]
    have hne : nlTgcrWinStart m j + r.1 ≠ nlTgcrWinStart m j + c.1 := fun h ↦
      hrc (Fin.ext (Nat.add_left_cancel h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [real_inner_comm]
      exact nlTgcrV_banded_ortho F J x₀ m _ _ hlt (by rw [nlTgcrWinStart_def]; omega)
    · exact nlTgcrV_banded_ortho F J x₀ m _ _ hgt (by rw [nlTgcrWinStart_def]; omega)

/-- Petrov–Galerkin orthogonality: when all active window directions `v_i` are nonzero,
`F(x_j) + VMat y_j` lies in `ker(VMatᵀ)` and is orthogonal to `Range(VMat)`. -/
theorem nlTgcr_petrovGalerkin_orthogonality (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ)
    (hnb : ∀ i, nlTgcrWinStart m j ≤ i → i ≤ j → nlTgcrV F J x₀ m i ≠ 0) :
    let VMat := nlTgcrWindowMat (nlTgcrHistory F J x₀ m j).v m j
    VMatᵀ.toEuclideanLin (F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin (nlTgcrY F J x₀ m j)) = 0 ∧
      ∀ y : EuclideanSpace ℝ (Fin (nlTgcrWinLen m j)),
        ⟪F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin (nlTgcrY F J x₀ m j),
          VMat.toEuclideanLin y⟫_ℝ = 0 := by
  intro VMat
  have hOrtho := nlTgcrWindowMat_v_orthonormal F J x₀ m j hnb
  have hker : VMatᵀ.toEuclideanLin
      (F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin (nlTgcrY F J x₀ m j)) = 0 := by
    rw [map_add, ← toEuclideanLin_mul_apply VMatᵀ VMat, hOrtho, toEuclideanLin_one_apply,
      nlTgcrY_eq, nlTgcrR_eq_neg_apply, map_neg, add_neg_cancel]
  exact ⟨hker, fun y ↦ by rw [inner_toEuclideanLin_right, hker, inner_zero_left]⟩

private lemma nlTgcr_prop1_pythagoras (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ)
    (hnb : ∀ i, nlTgcrWinStart m j ≤ i → i ≤ j → nlTgcrV F J x₀ m i ≠ 0)
    (y : EuclideanSpace ℝ (Fin (nlTgcrWinLen m j))) :
    let VMat := nlTgcrWindowMat (nlTgcrHistory F J x₀ m j).v m j
    let y_j := nlTgcrY F J x₀ m j
    ‖F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin y‖ ^ 2 =
      ‖F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin y_j‖ ^ 2 + ‖y - y_j‖ ^ 2 := by
  intro VMat y_j
  have hOrtho := nlTgcrWindowMat_v_orthonormal F J x₀ m j hnb
  have hsplit : F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin y =
      (F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin y_j) + VMat.toEuclideanLin (y - y_j) := by
    rw [map_sub]; abel
  have hortho := (nlTgcr_petrovGalerkin_orthogonality F J x₀ m j hnb).2 (y - y_j)
  have hiso : ‖VMat.toEuclideanLin (y - y_j)‖ ^ 2 = ‖y - y_j‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_right,
      ← toEuclideanLin_mul_apply VMatᵀ VMat, hOrtho, toEuclideanLin_one_apply,
      real_inner_self_eq_norm_sq]
  rw [hsplit, norm_add_sq_real, hortho, mul_zero, add_zero, hiso]

/-- Residual least-squares optimality: when all active window directions `v_i` are nonzero,
`δ = VMat y_j` uniquely minimizes `‖F(x_j) + δ‖` over `δ ∈ Range(VMat)`. -/
theorem nlTgcr_prop1_isLeast (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m j : ℕ)
    (hnb : ∀ i, nlTgcrWinStart m j ≤ i → i ≤ j → nlTgcrV F J x₀ m i ≠ 0) :
    let VMat := nlTgcrWindowMat (nlTgcrHistory F J x₀ m j).v m j
    let y_j := nlTgcrY F J x₀ m j
    IsLeast ((fun δ ↦ ‖F (nlTgcrX F J x₀ m j) + δ‖) '' Set.range VMat.toEuclideanLin)
      ‖F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin y_j‖ ∧
      ∀ y : EuclideanSpace ℝ (Fin (nlTgcrWinLen m j)),
        (‖F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin y‖ ≤
          ‖F (nlTgcrX F J x₀ m j) + VMat.toEuclideanLin y_j‖ ↔ y = y_j) := by
  intro VMat y_j
  refine ⟨⟨⟨VMat.toEuclideanLin y_j, ⟨y_j, rfl⟩, rfl⟩, ?_⟩, fun y ↦ ?_⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact norm_le_of_sq_eq_add_sq (norm_nonneg _) (nlTgcr_prop1_pythagoras F J x₀ m j hnb y)
  · rw [norm_le_iff_sub_zero_of_sq_eq_add (norm_nonneg _) (norm_nonneg _)
      (nlTgcr_prop1_pythagoras F J x₀ m j hnb y), sub_eq_zero]

/-- Gradient formula `∇φ(x) = J(x)ᵀ F(x)` for `meritPhi F` when `F` has Fréchet derivative
`J(x)`. -/
theorem hasGradientAt_meritPhi {F : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    {J : EuclideanSpace ℝ I → Matrix I I ℝ} {x : EuclideanSpace ℝ I}
    (hF : HasFDerivAt F (J x).toEuclideanLin.toContinuousLinearMap x) :
    HasGradientAt (meritPhi F) ((J x)ᵀ.toEuclideanLin (F x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : meritPhi F = fun y ↦ (1 / 2 : ℝ) * ⟪F y, F y⟫_ℝ := by
    ext y; rw [meritPhi_def, real_inner_self_eq_norm_sq]
  rw [heq]
  refine ((hF.inner ℝ hF).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, LinearMap.coe_toContinuousLinearMap',
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [real_inner_comm (F x) ((J x).toEuclideanLin h), inner_toEuclideanLin_right]
  ring

/-- Exact directional-derivative identity `⟪J_jᵀ F(x_j), μ_j p_j⟫_ℝ = -μ_j^2` when
`v_j = J_j p_j` and `μ_j = ⟪v_j, -F(x_j)⟫_ℝ`. -/
theorem nlTgcr_prop2_inner_eq_neg_sq (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J_j : Matrix I I ℝ) (x_j p_j v_j : EuclideanSpace ℝ I) (hv : v_j = J_j.toEuclideanLin p_j) :
    let μ_j := ⟪v_j, -F x_j⟫_ℝ
    ⟪J_jᵀ.toEuclideanLin (F x_j), μ_j • p_j⟫_ℝ = -μ_j ^ 2 := by
  intro μ_j
  rw [inner_smul_right, ← inner_toEuclideanLin_right, ← hv,
    show F x_j = -(-F x_j) by abel, inner_neg_left, real_inner_comm v_j (-F x_j)]
  ring

/-- When `v_j = J(x_j) p_j` and `μ_j = ⟪v_j, -F(x_j)⟫_ℝ ≠ 0`, `μ_j p_j` is a strict descent
direction for `meritPhi F` at `x_j`. -/
theorem nlTgcr_prop2_isDescentDirection (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J_j : Matrix I I ℝ) (x_j p_j v_j : EuclideanSpace ℝ I)
    (hv : v_j = J_j.toEuclideanLin p_j) (hμ : ⟪v_j, -F x_j⟫_ℝ ≠ 0) :
    IsDescentDirection (J_jᵀ.toEuclideanLin (F x_j)) (⟪v_j, -F x_j⟫_ℝ • p_j) := by
  rw [isDescentDirection_iff, nlTgcr_prop2_inner_eq_neg_sq F J_j x_j p_j v_j hv]
  linarith [sq_pos_of_ne_zero hμ]

/-- At iteration `j = 0` of nonlinear `nlTGCR(m)`, `v_0 = J(x_0) p_0` holds automatically, so
`μ_0 p_0` is unconditionally a strict descent direction whenever `μ_0 = ⟪v_0, r_0⟫_ℝ ≠ 0`. -/
theorem nlTgcr_prop2_zero_isDescentDirection (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (J : EuclideanSpace ℝ I → Matrix I I ℝ) (x₀ : EuclideanSpace ℝ I) (m : ℕ)
    (hμ : ⟪nlTgcrV F J x₀ m 0, nlTgcrR F J x₀ m 0⟫_ℝ ≠ 0) :
    IsDescentDirection ((J x₀)ᵀ.toEuclideanLin (F x₀))
      (⟪nlTgcrV F J x₀ m 0, nlTgcrR F J x₀ m 0⟫_ℝ • nlTgcrP F J x₀ m 0) := by
  have hv₀ : nlTgcrV F J x₀ m 0 = (J x₀).toEuclideanLin (nlTgcrP F J x₀ m 0) := by
    rw [nlTgcrV_eq, nlTgcrP_eq, nlTgcrHistory_zero_eq]; simp [map_smul]
  rw [nlTgcrR_eq_neg_apply] at hμ ⊢
  exact nlTgcr_prop2_isDescentDirection F (J x₀) x₀ _ _ hv₀ hμ

end GeneralIndex

/-- Counterexample on `Fin 2` (`J = diag(3, 4)`, `F(x) = J x - (1, 1)`, `x₀ = 0`, `m = 1`,
`j = 0`): the iterate step `δ₀ = x₁ - x₀ = P₀ y₀` lies outside `Range(V₀)` and satisfies
`‖F(x₀) + V₀ y₀‖ < ‖F(x₀) + δ₀‖`, witnessing that the image combination `V_j y_j` (not the step
`δ_j = P_j y_j`) solves `min_{δ ∈ Range(V_j)} ‖F(x_j) + δ‖`. -/
theorem nlTgcr_prop1_step_vs_image_counterexample :
    let J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![3, 4]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (J x).toEuclideanLin x - WithLp.toLp 2 ![1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let V₀ := nlTgcrWindowMat (nlTgcrHistory F J x₀ 1 0).v 1 0
    let y₀ := nlTgcrY F J x₀ 1 0
    let δ₀ := nlTgcrX F J x₀ 1 1 - x₀
    (∀ x, HasFDerivAt F (J x).toEuclideanLin.toContinuousLinearMap x) ∧
      (J x₀).PosDef ∧ V₀ᵀ * V₀ = 1 ∧
      δ₀ ∉ LinearMap.range V₀.toEuclideanLin ∧
      ‖F x₀ + V₀.toEuclideanLin y₀‖ < ‖F x₀ + δ₀‖ := by
  intro J F x₀ V₀ y₀ δ₀
  have hFx₀ : F x₀ = WithLp.toLp 2 ![-1, -1] := by ext i; fin_cases i <;> simp [F, J, x₀]
  have hr₀ : -F x₀ = WithLp.toLp 2 ![1, 1] := by rw [hFx₀]; ext i; fin_cases i <;> simp
  have hvInit : (J x₀).toEuclideanLin (-F x₀) = WithLp.toLp 2 ![3, 4] := by
    rw [hr₀]; ext i; fin_cases i <;> simp [J, Matrix.mulVec_diagonal]
  have hvInit_norm : ‖(J x₀).toEuclideanLin (-F x₀)‖ = 5 := by
    rw [hvInit, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp₀ : (nlTgcrHistory F J x₀ 1 0).p 0 = WithLp.toLp 2 ![1 / 5, 1 / 5] := by
    rw [nlTgcrHistory_zero_eq]; dsimp only; simp only [↓reduceIte]
    rw [hvInit_norm, hr₀]; ext i; fin_cases i <;> simp
  have hv₀ : (nlTgcrHistory F J x₀ 1 0).v 0 = WithLp.toLp 2 ![3 / 5, 4 / 5] := by
    rw [nlTgcrHistory_zero_eq]; dsimp only; simp only [↓reduceIte]
    rw [hvInit_norm, hvInit]; ext i; fin_cases i <;> simp <;> ring
  have hlen1 : (Finset.univ : Finset (Fin (nlTgcrWinLen 1 0))) = {⟨0, by decide⟩} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Fin.ext; have := c.2; have : nlTgcrWinLen 1 0 = 1 := rfl; omega
  have hV₀_apply : ∀ y : EuclideanSpace ℝ (Fin (nlTgcrWinLen 1 0)),
      V₀.toEuclideanLin y = (y.ofLp ⟨0, by decide⟩) • WithLp.toLp 2 ![3 / 5, 4 / 5] := fun y ↦ by
    rw [nlTgcrWindowMat_toEuclideanLin_eq_sum, hlen1, Finset.sum_singleton,
      nlTgcrWinStart_def, Nat.sub_self, Nat.add_zero, hv₀]
  have hy₀ : y₀.ofLp ⟨0, by decide⟩ = 7 / 5 := by
    rw [show y₀ = _ from nlTgcrY_eq F J x₀ 1 0, nlTgcrWindowMat_transpose_apply,
      nlTgcrWinStart_def, Nat.sub_self, Nat.add_zero, hv₀,
      show nlTgcrR F J x₀ 1 0 = -F x₀ from rfl, hr₀, PiLp.inner_apply, Fin.sum_univ_two]
    simp; norm_num
  have hδ₀ : δ₀ = WithLp.toLp 2 ![7 / 25, 7 / 25] := by
    dsimp only [δ₀]; rw [nlTgcrX_eq, nlTgcrHistory_succ_eq]; dsimp only
    rw [nlTgcrWindowMat_toEuclideanLin_eq_sum, hlen1, Finset.sum_singleton,
      nlTgcrWinStart_def, Nat.sub_self, Nat.add_zero, hp₀]
    have hy0_val : ((nlTgcrWindowMat (nlTgcrHistory F J x₀ 1 0).v 1 0)ᵀ.toEuclideanLin
        (nlTgcrHistory F J x₀ 1 0).r).ofLp ⟨0, by decide⟩ = 7 / 5 := hy₀
    have hx0_st : (nlTgcrHistory F J x₀ 1 0).x = x₀ := rfl
    rw [hy0_val, hx0_st]; ext i; fin_cases i <;> simp [x₀] <;> norm_num
  refine ⟨fun x ↦ (((Matrix.diagonal ![(3 : ℝ), 4]).toEuclideanLin.toContinuousLinearMap.hasFDerivAt
      (x := x)).sub_const (WithLp.toLp 2 ![1, 1])), ?_, ?_, ?_, ?_⟩
  · exact Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _), fun v hv ↦ by
        simp only [J, star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        by_contra hle
        have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        exact hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])⟩
  · refine nlTgcrWindowMat_v_orthonormal F J x₀ 1 0 fun i _ hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [nlTgcrV_eq, hv₀]; intro h0
    have hc := congrFun (congrArg WithLp.ofLp h0) 0; norm_num at hc
  · rintro ⟨y, hy⟩
    rw [hV₀_apply, hδ₀] at hy
    have h0 := congrFun (congrArg WithLp.ofLp hy) 0
    have h1 := congrFun (congrArg WithLp.ofLp hy) 1
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    linarith
  · have hFVy : F x₀ + V₀.toEuclideanLin y₀ = WithLp.toLp 2 ![-4 / 25, 3 / 25] := by
      rw [hFx₀, hV₀_apply, hy₀]; ext i; fin_cases i <;> simp <;> norm_num
    have hFδ : F x₀ + δ₀ = WithLp.toLp 2 ![-18 / 25, -18 / 25] := by
      rw [hFx₀, hδ₀]; ext i; fin_cases i <;> simp <;> norm_num
    rw [hFVy, hFδ, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Smooth cubic potential `ψ(u, w) = -u + (1/2)(u^2 + w^2) + (1/3) u^3 - u^2 w + u w^2` on
`EuclideanSpace ℝ (Fin 2)` with `F = ∇ψ`, symmetric positive-definite Hessians `J(x₀)` and `J(x₁)`,
and `μ_1 = ⟪v_1, r_1⟫_ℝ = 1 ≠ 0` at step `j = 1` of `nlTGCR(1)` from `x₀ = 0`, where
`⟪J(x₁)ᵀ F(x₁), μ_1 • p_1⟫_ℝ = 3 > 0` (strict ascent rather than descent). -/
theorem nlTgcr_prop2_nonlinear_ascent_counterexample :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      -x.ofLp 0 + (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) +
        (1 / 3 : ℝ) * x.ofLp 0 ^ 3 - x.ofLp 0 ^ 2 * x.ofLp 1 + x.ofLp 0 * x.ofLp 1 ^ 2
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      WithLp.toLp 2 ![-1 + x.ofLp 0 + x.ofLp 0 ^ 2 - 2 * x.ofLp 0 * x.ofLp 1 + x.ofLp 1 ^ 2,
        x.ofLp 1 - x.ofLp 0 ^ 2 + 2 * x.ofLp 0 * x.ofLp 1]
    let J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      Matrix.of ![![1 + 2 * x.ofLp 0 - 2 * x.ofLp 1, -2 * x.ofLp 0 + 2 * x.ofLp 1],
        ![-2 * x.ofLp 0 + 2 * x.ofLp 1, 1 + 2 * x.ofLp 0]]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ := nlTgcrX F J x₀ 1 1
    let r₁ := nlTgcrR F J x₀ 1 1
    let p₁ := nlTgcrP F J x₀ 1 1
    let v₁ := nlTgcrV F J x₀ 1 1
    let μ₁ := ⟪v₁, r₁⟫_ℝ
    (∀ x, HasGradientAt ψ (F x) x) ∧
      (∀ x, HasFDerivAt F (J x).toEuclideanLin.toContinuousLinearMap x) ∧
      (∀ x, (J x).IsSymm) ∧ (J x₀).PosDef ∧ (J x₁).PosDef ∧ IsUnit (J x₁) ∧ μ₁ ≠ 0 ∧
      ⟪(J x₁)ᵀ.toEuclideanLin (F x₁), μ₁ • p₁⟫_ℝ = 3 ∧
      ¬ IsDescentDirection ((J x₁)ᵀ.toEuclideanLin (F x₁)) (μ₁ • p₁) := by
  intro ψ F J x₀ x₁ r₁ p₁ v₁ μ₁
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦
    (LinearMap.proj i ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toContinuousLinearMap
  have hGrad : ∀ x, HasGradientAt ψ (F x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) (e 0) x :=
      (e 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) (e 1) x :=
      (e 1).hasFDerivAt
    have hd := ((((h0.neg.add (((h0.pow 2).add (h1.pow 2)).const_mul (1 / 2 : ℝ))).add
      ((h0.pow 3).const_mul (1 / 3 : ℝ))).sub ((h0.pow 2).mul h1)).add (h0.mul (h1.pow 2)))
    exact (hd : HasFDerivAt ψ _ x).congr_fderiv (by
      ext h; simp [e, F, PiLp.inner_apply, Fin.sum_univ_two, smul_eq_mul, nsmul_eq_mul]; ring)
  have hFDeriv : ∀ x, HasFDerivAt F (J x).toEuclideanLin.toContinuousLinearMap x := fun x ↦ by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) (e 0) x :=
      (e 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) (e 1) x :=
      (e 1).hasFDerivAt
    have hf0 := ((((hasFDerivAt_const (-1 : ℝ) x).add h0).add (h0.pow 2)).sub
      ((h0.const_mul 2).mul h1)).add (h1.pow 2)
    have hf1 := (h1.sub (h0.pow 2)).add ((h0.const_mul 2).mul h1)
    let e0Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hsum := (hf0.smul_const e0Vec).add (hf1.smul_const e1Vec)
    have hFeq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (-1 + y.ofLp 0 + y.ofLp 0 ^ 2 - 2 * y.ofLp 0 * y.ofLp 1 + y.ofLp 1 ^ 2) • e0Vec +
        (y.ofLp 1 - y.ofLp 0 ^ 2 + 2 * y.ofLp 0 * y.ofLp 1) • e1Vec) = F := by
      ext y i; fin_cases i <;> simp [F, e0Vec, e1Vec]
    rw [← hFeq]
    exact (hsum : HasFDerivAt _ _ x).congr_fderiv (by
      ext h i; fin_cases i <;>
        (simp [e, e0Vec, e1Vec, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, nsmul_eq_mul]
         ring))
  have hr₀ : -F x₀ = EuclideanSpace.single 0 1 := by ext i; fin_cases i <;> simp [F, x₀]
  have hvInit : (J x₀).toEuclideanLin (-F x₀) = EuclideanSpace.single 0 1 := by
    rw [hr₀]; ext i; change (J x₀ *ᵥ _) i = _
    fin_cases i <;> simp [J, x₀, Matrix.mulVec, dotProduct]
  have hvInit_norm : ‖(J x₀).toEuclideanLin (-F x₀)‖ = 1 := by rw [hvInit]; simp
  have hp₀ : (nlTgcrHistory F J x₀ 1 0).p 0 = EuclideanSpace.single 0 1 := by
    rw [nlTgcrHistory_zero_eq]; simp only [↓reduceIte]
    rw [hvInit_norm, hr₀, inv_one, one_smul]
  have hv₀ : (nlTgcrHistory F J x₀ 1 0).v 0 = EuclideanSpace.single 0 1 := by
    rw [nlTgcrHistory_zero_eq]; simp only [↓reduceIte]
    rw [hvInit_norm, hvInit, inv_one, one_smul]
  have hlen1 : (Finset.univ : Finset (Fin (nlTgcrWinLen 1 0))) = {⟨0, by decide⟩} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Fin.ext; have := c.2; have : nlTgcrWinLen 1 0 = 1 := rfl; omega
  have hx₁ : x₁ = EuclideanSpace.single 0 1 := by
    dsimp only [x₁]; rw [nlTgcrX_eq, nlTgcrHistory_succ_eq]; dsimp only
    rw [nlTgcrWindowMat_toEuclideanLin_eq_sum, hlen1, Finset.sum_singleton]
    have hy0 : ((nlTgcrWindowMat (nlTgcrHistory F J x₀ 1 0).v 1 0)ᵀ.toEuclideanLin
        (nlTgcrHistory F J x₀ 1 0).r).ofLp ⟨0, by decide⟩ = 1 := by
      rw [nlTgcrWindowMat_transpose_apply]
      have h_r : (nlTgcrHistory F J x₀ 1 0).r = EuclideanSpace.single 0 1 := hr₀
      simp [hv₀, h_r]
    have hx0_st : (nlTgcrHistory F J x₀ 1 0).x = x₀ := rfl
    rw [hy0, hx0_st]; simp [hp₀, x₀]
  have hFx₁ : F x₁ = WithLp.toLp 2 ![1, -1] := by rw [hx₁]; ext i; fin_cases i <;> simp [F]
  have hr₁ : r₁ = WithLp.toLp 2 ![-1, 1] := by
    change -F x₁ = _; rw [hFx₁]; ext i; fin_cases i <;> simp
  have hJx₁ : J x₁ = Matrix.of ![![(3 : ℝ), -2], ![-2, 3]] := by
    rw [hx₁]; ext i j; fin_cases i <;> fin_cases j <;> simp [J] <;> norm_num
  have hJr₁ : (J x₁).toEuclideanLin r₁ = WithLp.toLp 2 ![-5, 5] := by
    ext i; change (J x₁ *ᵥ r₁.ofLp) i = _
    rw [hJx₁, hr₁]; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  have hpv : tgcrMGSLoop (nlTgcrHistory F J x₀ 1 0).p (nlTgcrHistory F J x₀ 1 0).v
      (nlTgcrHistory F J x₀ 1 0).v (nlTgcrWinStart 1 0) (nlTgcrWinLen 1 0)
      (r₁, (J x₁).toEuclideanLin r₁) =
        (WithLp.toLp 2 ![4, 1], (5 : ℝ) • EuclideanSpace.single 1 1) := by
    have hwinL : nlTgcrWinLen 1 0 = 1 := by simp
    have hwinS : nlTgcrWinStart 1 0 = 0 := by simp
    rw [hwinL, hwinS, tgcrMGSLoop_succ, tgcrMGSLoop_zero]
    dsimp only [Nat.add_zero]
    rw [hp₀, hv₀, hJr₁, hr₁]
    have hbeta : ⟪WithLp.toLp 2 ![-5, 5], (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))⟫_ℝ
        = -5 := by simp [PiLp.inner_apply]
    rw [hbeta]; ext i : 2
    · fin_cases i <;> simp; norm_num
    · fin_cases i <;> simp
  have hpv2_norm : ‖((5 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)))‖ = 5 := by
    simp [PiLp.norm_eq_of_L2]
  have hp₁ : p₁ = WithLp.toLp 2 ![4 / 5, 1 / 5] := by
    have hstep : p₁ = ‖(tgcrMGSLoop (nlTgcrHistory F J x₀ 1 0).p (nlTgcrHistory F J x₀ 1 0).v
        (nlTgcrHistory F J x₀ 1 0).v (nlTgcrWinStart 1 0) (nlTgcrWinLen 1 0)
        (r₁, (J x₁).toEuclideanLin r₁)).2‖⁻¹ •
        (tgcrMGSLoop (nlTgcrHistory F J x₀ 1 0).p (nlTgcrHistory F J x₀ 1 0).v
        (nlTgcrHistory F J x₀ 1 0).v (nlTgcrWinStart 1 0) (nlTgcrWinLen 1 0)
        (r₁, (J x₁).toEuclideanLin r₁)).1 := by
      dsimp only [p₁]; rw [nlTgcrP_eq, nlTgcrHistory_succ_eq]; simp only [↓reduceIte]; rfl
    rw [hstep, hpv, hpv2_norm]; ext i; fin_cases i <;> simp; ring
  have hv₁ : v₁ = EuclideanSpace.single 1 1 := by
    have hstep : v₁ = ‖(tgcrMGSLoop (nlTgcrHistory F J x₀ 1 0).p (nlTgcrHistory F J x₀ 1 0).v
        (nlTgcrHistory F J x₀ 1 0).v (nlTgcrWinStart 1 0) (nlTgcrWinLen 1 0)
        (r₁, (J x₁).toEuclideanLin r₁)).2‖⁻¹ •
        (tgcrMGSLoop (nlTgcrHistory F J x₀ 1 0).p (nlTgcrHistory F J x₀ 1 0).v
        (nlTgcrHistory F J x₀ 1 0).v (nlTgcrWinStart 1 0) (nlTgcrWinLen 1 0)
        (r₁, (J x₁).toEuclideanLin r₁)).2 := by
      dsimp only [v₁]; rw [nlTgcrV_eq, nlTgcrHistory_succ_eq]; simp only [↓reduceIte]; rfl
    rw [hstep, hpv, hpv2_norm]; ext i; fin_cases i <;> simp
  have hμ₁ : μ₁ = 1 := by simp [μ₁, hv₁, hr₁, PiLp.inner_apply]
  have hInner : ⟪(J x₁)ᵀ.toEuclideanLin (F x₁), μ₁ • p₁⟫_ℝ = 3 := by
    rw [hJx₁, hFx₁, hμ₁, one_smul, hp₁]
    simp [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hSymm : ∀ x, (J x).IsSymm := fun x ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsq : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v 0 ^ 2 + v 1 ^ 2 := fun v hv ↦
    lt_of_le_of_ne (by positivity) fun h ↦ hv (funext fun i ↦ sq_eq_zero_iff.mp (by
      fin_cases i <;> dsimp <;> linarith [sq_nonneg (v 0), sq_nonneg (v 1)]))
  have hPD₁ : (J x₁).PosDef := .of_dotProduct_mulVec_pos (hSymm x₁) fun v hv ↦ by
    simp only [hJx₁, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show v 0 * (3 * v 0 + -2 * v 1) + v 1 * (-2 * v 0 + 3 * v 1) =
      v 0 ^ 2 + v 1 ^ 2 + 2 * (v 0 - v 1) ^ 2 by ring]
    linarith [hsq v hv, sq_nonneg (v 0 - v 1)]
  refine ⟨hGrad, hFDeriv, hSymm, .of_dotProduct_mulVec_pos (hSymm x₀) fun v hv ↦ by
    simpa [J, x₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sq] using hsq v hv,
    hPD₁, hPD₁.isUnit, hμ₁.symm ▸ one_ne_zero, hInner,
    by rw [isDescentDirection_iff, hInner]; norm_num⟩

end InexactNewtonViewpoint

/-! ### 4. Quasi-Newton Optimality and Comparison with `β = 0` Anderson Acceleration -/

section QuasiNewtonAndAndersonZero

/-- Multi-secant matrix identity `G_j VMat = PMat` when `VMatᵀ * VMat = 1`. -/
theorem nlTgcrQuasiNewtonG_mul_eq {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (PMat : Matrix I K ℝ) {VMat : Matrix I K ℝ} (hOrtho : VMatᵀ * VMat = 1) :
    nlTgcrQuasiNewtonG PMat VMat * VMat = PMat := by
  rw [nlTgcrQuasiNewtonG_def, Matrix.mul_assoc, hOrtho, Matrix.mul_one]

/-- Columnwise secant action `G_j (col_k VMat) = col_k PMat` when `VMatᵀ * VMat = 1`. -/
theorem nlTgcrQuasiNewtonG_apply_col {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    [DecidableEq K] (PMat : Matrix I K ℝ) {VMat : Matrix I K ℝ} (hOrtho : VMatᵀ * VMat = 1)
    (k : K) :
    (nlTgcrQuasiNewtonG PMat VMat).toEuclideanLin (WithLp.toLp 2 fun row ↦ VMat row k) =
      WithLp.toLp 2 fun row ↦ PMat row k := by
  have hcol : ∀ M : Matrix I K ℝ,
      (WithLp.toLp 2 fun row ↦ M row k) = M.toEuclideanLin (EuclideanSpace.single k 1) :=
    fun M ↦ by ext row; change M row k = (M *ᵥ _) row; simp [Matrix.mulVec, dotProduct]
  rw [hcol VMat, hcol PMat, ← toEuclideanLin_mul_apply, nlTgcrQuasiNewtonG_mul_eq PMat hOrtho]

private lemma toEuclideanLin_transpose_eq_zero_iff_ortho {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (VMat : Matrix I K ℝ) (q : EuclideanSpace ℝ I) :
    VMatᵀ.toEuclideanLin q = 0 ↔ ∀ y : EuclideanSpace ℝ K, ⟪VMat.toEuclideanLin y, q⟫_ℝ = 0 := by
  refine ⟨fun h y ↦ by rw [real_inner_comm, inner_toEuclideanLin_right, h, inner_zero_left],
    fun h ↦ ?_⟩
  have h0 : ⟪VMatᵀ.toEuclideanLin q, VMatᵀ.toEuclideanLin q⟫_ℝ = 0 := by
    rw [← inner_toEuclideanLin_right, real_inner_comm]; exact h _
  exact inner_self_eq_zero.mp h0

/-- Multi-secant no-change condition: `nlTgcrQuasiNewtonG PMat VMat` annihilates every vector `q`
orthogonal to `Range(VMat)`. -/
theorem nlTgcrQuasiNewtonG_apply_eq_zero_of_ortho {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (PMat VMat : Matrix I K ℝ) {q : EuclideanSpace ℝ I}
    (hq : ∀ y : EuclideanSpace ℝ K, ⟪VMat.toEuclideanLin y, q⟫_ℝ = 0) :
    (nlTgcrQuasiNewtonG PMat VMat).toEuclideanLin q = 0 := by
  have hq0 : VMatᵀ.toEuclideanLin q = 0 :=
    (toEuclideanLin_transpose_eq_zero_iff_ortho VMat q).mpr hq
  have hmul : VMatᵀ *ᵥ q.ofLp = 0 := congrArg WithLp.ofLp hq0
  ext i
  rw [ofLp_toEuclideanLin_apply, nlTgcrQuasiNewtonG_def, ← Matrix.mulVec_mulVec, hmul,
    Matrix.mulVec_zero]
  rfl

/-- Row-space containment `Range(G_jᵀ) ≤ Range(VMat)` for `G_j = nlTgcrQuasiNewtonG PMat VMat`. -/
theorem nlTgcrQuasiNewtonG_rowRange_le {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    [DecidableEq K] (PMat VMat : Matrix I K ℝ) :
    LinearMap.range (nlTgcrQuasiNewtonG PMat VMat)ᵀ.toEuclideanLin ≤
      LinearMap.range VMat.toEuclideanLin := by
  rintro _ ⟨u, rfl⟩
  rw [nlTgcrQuasiNewtonG_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    toEuclideanLin_mul_apply]
  exact ⟨PMatᵀ.toEuclideanLin u, rfl⟩

/-- When `VMatᵀ * VMat = 1`, row-space containment `Range(Gᵀ) ≤ Range(VMat)` is equivalent to the
no-change condition `∀ q, VMatᵀ q = 0 → G q = 0`. -/
theorem rowRange_le_iff_noChange {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    [DecidableEq K] (G : Matrix I I ℝ) {VMat : Matrix I K ℝ} (hOrtho : VMatᵀ * VMat = 1) :
    LinearMap.range Gᵀ.toEuclideanLin ≤ LinearMap.range VMat.toEuclideanLin ↔
      ∀ q : EuclideanSpace ℝ I, VMatᵀ.toEuclideanLin q = 0 → G.toEuclideanLin q = 0 := by
  constructor
  · intro hRange q hq
    have h0 : ⟪G.toEuclideanLin q, G.toEuclideanLin q⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_right]
      rcases hRange ⟨G.toEuclideanLin q, rfl⟩ with ⟨y, hy⟩
      rw [← hy, real_inner_comm, inner_toEuclideanLin_right, hq, inner_zero_left]
    exact inner_self_eq_zero.mp h0
  · intro hNoChange
    have hproj : G = G * VMat * VMatᵀ := ext_toEuclideanLin fun q ↦ by
      have hker : VMatᵀ.toEuclideanLin (q - (VMat * VMatᵀ).toEuclideanLin q) = 0 := by
        rw [map_sub, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hOrtho, Matrix.one_mul,
          sub_self]
      have h0 := sub_eq_zero.mp (by simpa only [map_sub] using hNoChange _ hker)
      rw [h0, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    rintro _ ⟨u, rfl⟩
    rw [hproj, Matrix.transpose_mul, Matrix.transpose_transpose, toEuclideanLin_mul_apply]
    exact ⟨(G * VMat)ᵀ.toEuclideanLin u, rfl⟩

/-- Uniqueness under secant and row-space/no-change conditions when `VMatᵀ * VMat = 1`. -/
theorem nlTgcrQuasiNewtonG_eq_of_secant_and_rowRange {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (PMat : Matrix I K ℝ) {VMat : Matrix I K ℝ}
    (hOrtho : VMatᵀ * VMat = 1) {G : Matrix I I ℝ} (hSec : G * VMat = PMat)
    (hRow : LinearMap.range Gᵀ.toEuclideanLin ≤ LinearMap.range VMat.toEuclideanLin) :
    G = nlTgcrQuasiNewtonG PMat VMat := by
  have hNoChange := (rowRange_le_iff_noChange G hOrtho).mp hRow
  refine ext_toEuclideanLin fun q ↦ ?_
  have hker : VMatᵀ.toEuclideanLin (q - (VMat * VMatᵀ).toEuclideanLin q) = 0 := by
    rw [map_sub, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hOrtho, Matrix.one_mul, sub_self]
  have h0 := sub_eq_zero.mp (by simpa only [map_sub] using hNoChange _ hker)
  rw [h0, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hSec, ← nlTgcrQuasiNewtonG_def]

/-- Inverse-Jacobian Frobenius optimality on `{G | G * VMat = PMat ∧ Range(Gᵀ) ≤ Range(VMat)}`. -/
theorem nlTgcrQuasiNewtonG_isLeast_invJacobian_on_rowRange {I K : Type*} [Fintype I]
    [DecidableEq I] [Fintype K] [DecidableEq K] (PMat : Matrix I K ℝ) {VMat : Matrix I K ℝ}
    (hOrtho : VMatᵀ * VMat = 1) (J_i : Matrix I I ℝ) :
    let G_j := nlTgcrQuasiNewtonG PMat VMat
    let S := {G : Matrix I I ℝ |
      G * VMat = PMat ∧ LinearMap.range Gᵀ.toEuclideanLin ≤ LinearMap.range VMat.toEuclideanLin}
    IsLeast ((fun G ↦ ‖G * J_i - 1‖) '' S) ‖G_j * J_i - 1‖ ∧
      ∀ G ∈ S, ‖G * J_i - 1‖ ≤ ‖G_j * J_i - 1‖ → G = G_j := by
  intro G_j S
  refine ⟨⟨⟨G_j, ⟨nlTgcrQuasiNewtonG_mul_eq PMat hOrtho, nlTgcrQuasiNewtonG_rowRange_le PMat VMat⟩,
    rfl⟩, ?_⟩, fun G ⟨hSec, hRow⟩ _ ↦
      nlTgcrQuasiNewtonG_eq_of_secant_and_rowRange PMat hOrtho hSec hRow⟩
  rintro _ ⟨G, ⟨hSec, hRow⟩, rfl⟩
  rw [nlTgcrQuasiNewtonG_eq_of_secant_and_rowRange PMat hOrtho hSec hRow]

/-- Over all `G` satisfying `G * VMat = PMat`, `G_j * (G - G_j)ᵀ = 0` and
`‖G‖^2 = ‖G_j‖^2 + ‖G - G_j‖^2` when `VMatᵀ * VMat = 1`. -/
theorem nlTgcrQuasiNewtonG_ortho_and_norm_sq {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (PMat : Matrix I K ℝ) {VMat : Matrix I K ℝ} (hOrtho : VMatᵀ * VMat = 1) {G : Matrix I I ℝ}
    (hSec : G * VMat = PMat) :
    let G_j := nlTgcrQuasiNewtonG PMat VMat
    G_j * (G - G_j)ᵀ = 0 ∧ ‖G‖ ^ 2 = ‖G_j‖ ^ 2 + ‖G - G_j‖ ^ 2 := by
  intro G_j
  have hortho : G_j * (G - G_j)ᵀ = 0 := by
    dsimp only [G_j]
    rw [nlTgcrQuasiNewtonG_def, Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.sub_mul, hSec,
      Matrix.mul_assoc PMat VMatᵀ VMat, hOrtho, Matrix.mul_one, sub_self, Matrix.transpose_zero,
      Matrix.mul_zero]
  refine ⟨hortho, ?_⟩
  conv_lhs => rw [show G = G_j + (G - G_j) by abel]
  exact frobenius_norm_add_sq_of_mul_transpose_eq_zero hortho

/-- Minimum-Frobenius-norm optimality of `nlTgcrQuasiNewtonG` over `{G | G * VMat = PMat}`. -/
theorem nlTgcrQuasiNewtonG_isLeast_frobenius_norm {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq K] (PMat : Matrix I K ℝ) {VMat : Matrix I K ℝ} (hOrtho : VMatᵀ * VMat = 1) :
    let G_j := nlTgcrQuasiNewtonG PMat VMat
    IsLeast ((fun G : Matrix I I ℝ ↦ ‖G‖) '' {G | G * VMat = PMat}) ‖G_j‖ ∧
      ∀ G : Matrix I I ℝ, G * VMat = PMat → (‖G‖ ≤ ‖G_j‖ ↔ G = G_j) := by
  refine ⟨⟨⟨_, nlTgcrQuasiNewtonG_mul_eq PMat hOrtho, rfl⟩, ?_⟩, fun G hSec ↦ ?_⟩
  · rintro _ ⟨G, hSec, rfl⟩
    exact norm_le_of_sq_eq_add_sq (norm_nonneg _)
      (nlTgcrQuasiNewtonG_ortho_and_norm_sq PMat hOrtho hSec).2
  · rw [norm_le_iff_sub_zero_of_sq_eq_add (norm_nonneg _) (norm_nonneg _)
      (nlTgcrQuasiNewtonG_ortho_and_norm_sq PMat hOrtho hSec).2, sub_eq_zero]

/-- Projected inverse-Jacobian optimality over `{G | G * VMat = PMat}` when `VMatᵀ * VMat = 1`. -/
theorem nlTgcrQuasiNewtonG_invJacobian_le_of_colRange {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (PMat : Matrix I K ℝ) {VMat : Matrix I K ℝ}
    (hOrtho : VMatᵀ * VMat = 1) {G : Matrix I I ℝ} (hSec : G * VMat = PMat) (J_i : Matrix I I ℝ) :
    let G_j := nlTgcrQuasiNewtonG PMat VMat
    ‖(G - G_j) * VMat‖ = 0 ∧
      G * (VMat * VMatᵀ * J_i) - 1 = G_j * (VMat * VMatᵀ * J_i) - 1 ∧
      (LinearMap.range J_i.toEuclideanLin ≤ LinearMap.range VMat.toEuclideanLin →
        G * J_i = G_j * J_i ∧ ‖G_j * J_i - 1‖ ≤ ‖G * J_i - 1‖) := by
  intro G_j
  have hdiff : (G - G_j) * VMat = 0 := by
    rw [Matrix.sub_mul, hSec, nlTgcrQuasiNewtonG_mul_eq PMat hOrtho, sub_self]
  have hproj : G * (VMat * VMatᵀ * J_i) = G_j * (VMat * VMatᵀ * J_i) := by
    rw [← sub_eq_zero, ← Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hdiff,
      Matrix.zero_mul, Matrix.zero_mul]
  refine ⟨by rw [hdiff, norm_zero], by rw [hproj], fun hRange ↦ ?_⟩
  have hVJ : VMat * VMatᵀ * J_i = J_i := ext_toEuclideanLin fun x ↦ by
    rcases hRange ⟨x, rfl⟩ with ⟨y, hy⟩
    rw [toEuclideanLin_mul_apply, ← hy, ← toEuclideanLin_mul_apply, Matrix.mul_assoc, hOrtho,
      Matrix.mul_one]
  rw [hVJ] at hproj
  exact ⟨hproj, by rw [hproj]⟩

/-- Two-part counterexample on `Fin 2` (`m = 1`): (1) for invertible symmetric permutation matrix
`JSwap` with `JSwap * PSwap = V₀`, no matrix `G` satisfies both `G * V₀ = PSwap` and
`Range(G) = Range(V₀)` (in particular `Range(GSwap) ≠ Range(V₀)`); and (2) for invertible symmetric
`JDiag = diag(2, 3)` with `JDiag * PDiag = V₀`, `GInv = JDiag⁻¹` satisfies `GInv * V₀ = PDiag` with
`‖GInv * JDiag - 1‖ = 0 < 1 = ‖GDiag * JDiag - 1‖`. -/
theorem nlTgcr_quasiNewton_range_and_unprojected_counterexample :
    let JSwap : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let PSwap : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(0 : ℝ), 1] i
    let V₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(1 : ℝ), 0] i
    let GSwap := nlTgcrQuasiNewtonG PSwap V₀
    let JDiag : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
    let PDiag : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(1 / 2 : ℝ), 0] i
    let GDiag := nlTgcrQuasiNewtonG PDiag V₀
    let GInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1 / 3]
    JSwap.IsSymm ∧ IsUnit JSwap ∧ JSwap * PSwap = V₀ ∧ V₀ᵀ * V₀ = 1 ∧
      LinearMap.range GSwap.toEuclideanLin ≠ LinearMap.range V₀.toEuclideanLin ∧
      (∀ G : Matrix (Fin 2) (Fin 2) ℝ, G * V₀ = PSwap →
        LinearMap.range G.toEuclideanLin ≠ LinearMap.range V₀.toEuclideanLin) ∧
      JDiag.IsSymm ∧ IsUnit JDiag ∧ JDiag * PDiag = V₀ ∧ GInv * V₀ = PDiag ∧
      ‖GInv * JDiag - 1‖ = 0 ∧ ‖GDiag * JDiag - 1‖ = 1 := by
  intro JSwap PSwap V₀ GSwap JDiag PDiag GDiag GInv
  have hV₀Ortho : V₀ᵀ * V₀ = 1 := by
    ext r c; fin_cases r; fin_cases c; simp [V₀, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hNoColRange : ∀ G : Matrix (Fin 2) (Fin 2) ℝ, G * V₀ = PSwap →
      LinearMap.range G.toEuclideanLin ≠ LinearMap.range V₀.toEuclideanLin := by
    intro G hSec hEq
    have hmemG : EuclideanSpace.single 1 (1 : ℝ) ∈ LinearMap.range G.toEuclideanLin := by
      refine ⟨V₀.toEuclideanLin (EuclideanSpace.single 0 1), ?_⟩
      rw [← toEuclideanLin_mul_apply, hSec]
      ext i; fin_cases i <;> simp [PSwap, Matrix.mulVec, dotProduct]
    rw [hEq] at hmemG
    rcases hmemG with ⟨y, hy⟩
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hy
    simp [V₀, Matrix.mulVec, dotProduct] at h1
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_, ?_, hV₀Ortho,
    hNoColRange GSwap (nlTgcrQuasiNewtonG_mul_eq PSwap hV₀Ortho), hNoColRange,
    Matrix.isSymm_diagonal _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [JSwap]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [JSwap, PSwap, V₀, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.isUnit_iff_isUnit_det]; simp [JDiag, Fin.prod_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [JDiag, PDiag, V₀, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [GInv, PDiag, V₀, Matrix.mul_apply, Fin.sum_univ_two]
  · have hGJ : GInv * JDiag - 1 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [GInv, JDiag]
    rw [hGJ, norm_zero]
  · have hG₀J : GDiag * JDiag - 1 = Matrix.diagonal ![(0 : ℝ), -1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [GDiag, nlTgcrQuasiNewtonG_def, PDiag, V₀, JDiag, Matrix.mul_apply, Function.swap]
    rw [hG₀J, Matrix.frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_two]

/-- At `β = 0`, when `VMatᵀ * VMat = 1`, `andersonZeroInitMatrix PMat VMat` equals
`nlTgcrQuasiNewtonG PMat VMat = PMat * VMatᵀ`. -/
theorem andersonZeroInitMatrix_eq_nlTgcrQuasiNewtonG {I : Type*} [Fintype I] {m : ℕ}
    (PMat : Matrix I (Fin m) ℝ) {VMat : Matrix I (Fin m) ℝ} (hOrtho : VMatᵀ * VMat = 1) :
    andersonZeroInitMatrix PMat VMat = nlTgcrQuasiNewtonG PMat VMat := by
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ = 1 := by simp
  rw [andersonZeroInitMatrix_def, nlTgcrQuasiNewtonG_def, hOrtho, h1, Matrix.mul_one]

/-- At `β = 0`, `andersonIterFromTheta F 0 x PMat VMat (-VMatᵀ (-F(x)))` reduces to
`x + PMat (VMatᵀ (-F(x)))`. -/
theorem andersonIterFromTheta_zero_eq_step {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (x : EuclideanSpace ℝ I)
    (PMat VMat : Matrix I (Fin m) ℝ) :
    andersonIterFromTheta F 0 x PMat VMat (-VMatᵀ.toEuclideanLin (-F x)) =
      x + PMat.toEuclideanLin (VMatᵀ.toEuclideanLin (-F x)) := by
  simp [andersonIterFromTheta_def]; abel

/-- Exact match between the `β = 0` Anderson step and `nlTgcrX F J x₀ m (j + 1)` under
`(XMat, FMat, θ) = (P_j, V_j, -y_j)`. -/
theorem andersonIterFromTheta_zero_eq_nlTgcrX_succ {I : Type*} [Fintype I] [DecidableEq I]
    (F : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (J : EuclideanSpace ℝ I → Matrix I I ℝ)
    (x₀ : EuclideanSpace ℝ I) (m j : ℕ) :
    let st := nlTgcrHistory F J x₀ m j
    andersonIterFromTheta F 0 (nlTgcrX F J x₀ m j)
      (nlTgcrWindowMat st.p m j) (nlTgcrWindowMat st.v m j) (-nlTgcrY F J x₀ m j) =
      nlTgcrX F J x₀ m (j + 1) := by
  intro st
  rw [nlTgcrY_eq, nlTgcrR_eq_neg_apply, andersonIterFromTheta_zero_eq_step,
    nlTgcrX_eq F J x₀ m (j + 1), nlTgcrHistory_succ_eq]
  dsimp only [st]
  rw [← nlTgcrR_eq_neg_apply, nlTgcrX_eq]
  rfl

/-- For general full-column-rank `FMat` (`IsUnit (FMatᵀ * FMat)`),
`G_0 = andersonZeroInitMatrix XMat FMat` satisfies `G_0 * FMat = XMat`,
`G_0 * (G - G_0)ᵀ = 0`, `‖G‖^2 = ‖G_0‖^2 + ‖G - G_0‖^2`, and uniquely minimizes `‖G‖` over
`{G | G * FMat = XMat}`. -/
theorem andersonZeroInitMatrix_isLeast_frobenius_norm {I : Type*} [Fintype I] {m : ℕ}
    (XMat : Matrix I (Fin m) ℝ) {FMat : Matrix I (Fin m) ℝ} (hInv : IsUnit (FMatᵀ * FMat)) :
    let G_0 := andersonZeroInitMatrix XMat FMat
    G_0 * FMat = XMat ∧
      (∀ G : Matrix I I ℝ, G * FMat = XMat →
        G_0 * (G - G_0)ᵀ = 0 ∧ ‖G‖ ^ 2 = ‖G_0‖ ^ 2 + ‖G - G_0‖ ^ 2) ∧
      IsLeast ((fun G : Matrix I I ℝ ↦ ‖G‖) '' {G | G * FMat = XMat}) ‖G_0‖ ∧
      ∀ G : Matrix I I ℝ, G * FMat = XMat → (‖G‖ ≤ ‖G_0‖ ↔ G = G_0) := by
  intro G_0
  have hG0 : G_0 = andersonQuasiNewtonMatrix 0 XMat FMat :=
    (andersonQuasiNewtonMatrix_zero XMat FMat).symm
  refine ⟨hG0 ▸ andersonQuasiNewtonMatrix_mul_eq 0 XMat hInv, fun G hG ↦ ?_, ?_, fun G hG ↦ ?_⟩
  · have hortho := andersonQuasiNewtonMatrix_ortho_sub 0 XMat hInv hG
    have hsq := andersonQuasiNewtonMatrix_frobenius_sq_eq 0 XMat hInv hG
    simp only [sub_zero, ← hG0] at hortho hsq
    exact ⟨hortho, hsq⟩
  · simpa only [sub_zero, ← hG0] using andersonQuasiNewtonMatrix_isLeast_frobenius 0 XMat hInv
  · simpa only [sub_zero, ← hG0] using andersonQuasiNewtonMatrix_unique_minimizer 0 XMat hInv hG

end QuasiNewtonAndAndersonZero

end Papers.arxiv_2210_12573
