module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02954.TwoDimLWFR
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Fourier Stability Analysis in 2-D for LWFR (`D2`)

2D-to-1D nodal index renumbering $k = i + (N + 1) j$ and Kronecker product operators
$R_1(\mathbf{A}) = \mathbf{I} \otimes \mathbf{A}$ and
$R_2(\mathbf{A}) = \mathbf{A}^\top \otimes \mathbf{I}$; renumbered 2D approximate Lax–Wendroff
operator $\mathbf{H}_1$ and time-average matrix $\mathbf{T}$; upwind (`D2`) coefficient matrices
$\mathbf{A}_l, \mathbf{A}_b, \mathbf{A}_e$ and exact equivalence with `twoDimLWFRUpdateMatrix`;
complex amplification matrix $H(\sigma_1, \sigma_2; \kappa_1, \kappa_2)$, 2D Fourier mode
evolution, spectral stability `IsFourierStable2D`, coordinate-axis Kronecker decoupling to 1D, the
exact 2D CFL domain $|\sigma_1| + |\sigma_2| \le 1$ at $N = 0$ (Gauss–Legendre + Radau), and a
concrete $N = 1$ Gauss–Legendre + Radau witness.

## Main declarations

* `Papers.«arxiv-2207.02954».renumEquiv`, `Papers.«arxiv-2207.02954».renumMat`,
  `Papers.«arxiv-2207.02954».renumLeft`, `Papers.«arxiv-2207.02954».renumRight`,
  `Papers.«arxiv-2207.02954».renumLeft_mulVec`, `Papers.«arxiv-2207.02954».renumRight_mulVec`:
  2D-to-1D nodal renumbering and Kronecker left/right multiplication operators.
* `Papers.«arxiv-2207.02954».lw2DH1`, `Papers.«arxiv-2207.02954».lw2DTimeAvgMat`,
  `Papers.«arxiv-2207.02954».lw2DH1_mulVec_renumMat`,
  `Papers.«arxiv-2207.02954».lw2DH1_pow_mulVec_renumMat`,
  `Papers.«arxiv-2207.02954».lw2DTimeAvgMat_mulVec_renumMat`: renumbered 2D ALW derivative and
  time-average matrices and correspondence with `TwoDimLWFR`.
* `Papers.«arxiv-2207.02954».lw2DMatLeft`, `Papers.«arxiv-2207.02954».lw2DMatBottom`,
  `Papers.«arxiv-2207.02954».lw2DMatCenter`,
  `Papers.«arxiv-2207.02954».lw2DMatCenter_eq_upwind`,
  `Papers.«arxiv-2207.02954».renumMat_twoDimLWFRUpdateMatrix_upwind_eq`,
  `Papers.«arxiv-2207.02954».lw2DMat_sum_mulVec_const`: upwind `D2` stencil matrices,
  cancellation of `gR`, equivalence with `twoDimLWFRUpdateMatrix`, and constant preservation.
* `Papers.«arxiv-2207.02954».fourierAmpMatrix2D`,
  `Papers.«arxiv-2207.02954».twoDim_stencil_fourier_mode`,
  `Papers.«arxiv-2207.02954».IsFourierStable2D`,
  `Papers.«arxiv-2207.02954».lw2DAxisAmpMatrix`,
  `Papers.«arxiv-2207.02954».fourierAmpMatrix2D_sigma2_zero`,
  `Papers.«arxiv-2207.02954».fourierAmpMatrix2D_sigma1_zero`,
  `Papers.«arxiv-2207.02954».spectrum_fourierAmpMatrix2D_sigma2_zero`,
  `Papers.«arxiv-2207.02954».spectrum_fourierAmpMatrix2D_sigma1_zero`: 2D amplification matrix,
  plane-wave evolution, spectral stability, and coordinate-axis Kronecker decoupling.
* `Papers.«arxiv-2207.02954».fourierAmpMatrix2D_gl0_radau_apply`,
  `Papers.«arxiv-2207.02954».isFourierStable2D_gl0_radau_iff`,
  `Papers.«arxiv-2207.02954».isFourierStable2D_gl0_radau_diag_iff`,
  `Papers.«arxiv-2207.02954».twoDim_fourier_gl1_radau_witness`: exact $N = 0$ 2D CFL domain and
  $N = 1$ Gauss–Legendre + Radau non-vacuity witness.

## Source correspondence

* `paper.tex` (`arXiv:2207.02954`, Appendix B,
  `\label{sec:fourier2d}`, `\label{eq:2dadv}`, `\label{eq:2dcfldom}`): `renumEquiv`, `renumMat`,
  `renumLeft`, `renumRight`, `lw2DH1`, `lw2DTimeAvgMat`, `lw2DMatLeft`, `lw2DMatBottom`,
  `lw2DMatCenter`, `renumMat_twoDimLWFRUpdateMatrix_upwind_eq`, `fourierAmpMatrix2D`,
  `twoDim_stencil_fourier_mode`, `IsFourierStable2D`, `fourierAmpMatrix2D_sigma2_zero`,
  `fourierAmpMatrix2D_sigma1_zero`, `isFourierStable2D_gl0_radau_iff`,
  `isFourierStable2D_gl0_radau_diag_iff`.
-/

@[expose] public section

open scoped Polynomial Matrix Kronecker

namespace Papers.arxiv_2207_02954

/-! ### 1. 2D-to-1D Index Renumbering and Kronecker Operators `R₁`, `R₂` -/

section Renumbering

/-- 2D-to-1D index bijection mapping `(j, i)` (outer $y$-index `j`, inner $x$-index `i`) to
$k = i + (N + 1) j \in \{0, \dots, (N + 1)^2 - 1\}$. -/
def renumEquiv (N : ℕ) : Fin (N + 1) × Fin (N + 1) ≃ Fin ((N + 1) * (N + 1)) :=
  finProdFinEquiv

theorem renumEquiv_def (N : ℕ) : renumEquiv N = finProdFinEquiv := rfl

@[simp, grind =] theorem renumEquiv_val (N : ℕ) (j i : Fin (N + 1)) :
    (renumEquiv N (j, i)).val = i.val + (N + 1) * j.val := rfl

/-- Vectorization $\mathcal{R}(\Phi) \in \mathbb{R}^{(N + 1)^2}$ of a nodal matrix
$\Phi \in \mathbb{R}^{(N + 1) \times (N + 1)}$ under $k = i + (N + 1) j$. -/
def renumMat {N : ℕ} (Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Fin ((N + 1) * (N + 1)) → ℝ :=
  fun k ↦ Φ ((renumEquiv N).symm k).2 ((renumEquiv N).symm k).1

theorem renumMat_def {N : ℕ} (Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumMat Φ = fun k ↦ Φ ((renumEquiv N).symm k).2 ((renumEquiv N).symm k).1 := rfl

@[simp, grind =] theorem renumMat_renumEquiv {N : ℕ}
    (Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i j : Fin (N + 1)) :
    renumMat Φ (renumEquiv N (j, i)) = Φ i j := by
  simp [renumMat]

@[simp] theorem renumMat_zero {N : ℕ} :
    renumMat (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = 0 := rfl

/-- Additivity of `renumMat`. -/
theorem renumMat_add {N : ℕ} (Φ Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumMat (Φ + Ψ) = renumMat Φ + renumMat Ψ := rfl

/-- Subtraction compatibility of `renumMat`. -/
theorem renumMat_sub {N : ℕ} (Φ Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumMat (Φ - Ψ) = renumMat Φ - renumMat Ψ := rfl

/-- Negation compatibility of `renumMat`. -/
theorem renumMat_neg {N : ℕ} (Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumMat (-Φ) = -renumMat Φ := rfl

/-- Scalar-multiplication compatibility of `renumMat`. -/
theorem renumMat_smul {N : ℕ} (c : ℝ) (Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumMat (c • Φ) = c • renumMat Φ := rfl

/-- Finite-sum compatibility of `renumMat`. -/
theorem renumMat_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (Φ : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumMat (∑ a ∈ s, Φ a) = ∑ a ∈ s, renumMat (Φ a) := by
  ext k; simp [renumMat, Matrix.sum_apply]

/-- Constant matrices map to constant vectors under `renumMat`. -/
@[simp] theorem renumMat_const {N : ℕ} (c : ℝ) :
    renumMat (Matrix.of fun _ _ : Fin (N + 1) ↦ c) = fun _ ↦ c := rfl

/-- Injectivity of the 2D-to-1D vectorization `renumMat`. -/
theorem renumMat_injective {N : ℕ} : Function.Injective (renumMat (N := N)) := by
  intro Φ Ψ h; ext i j; simpa using congrFun h (renumEquiv N (j, i))

/-- Kronecker left-multiplication operator $R_1(\mathbf{A}) = \mathbf{I} \otimes \mathbf{A}$
reindexed by `renumEquiv N`. -/
def renumLeft {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ :=
  Matrix.reindex (renumEquiv N) (renumEquiv N) ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ A)

theorem renumLeft_def {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumLeft A = Matrix.reindex (renumEquiv N) (renumEquiv N)
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ A) := rfl

/-- Kronecker right-multiplication operator
$R_2(\mathbf{A}) = \mathbf{A}^\top \otimes \mathbf{I}$ reindexed by `renumEquiv N`. -/
def renumRight {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ :=
  Matrix.reindex (renumEquiv N) (renumEquiv N) (Aᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))

theorem renumRight_def {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumRight A = Matrix.reindex (renumEquiv N) (renumEquiv N)
      (Aᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) := rfl

/-- Left matrix-product renumbering identity $\mathcal{R}(\mathbf{A}\Phi) = R_1(\mathbf{A})
\mathcal{R}(\Phi)$. -/
theorem renumLeft_mulVec {N : ℕ} (A Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumLeft A *ᵥ renumMat Φ = renumMat (A * Φ) := by
  ext k; obtain ⟨⟨j, i⟩, rfl⟩ := (renumEquiv N).surjective k
  rw [renumMat_renumEquiv, Matrix.mulVec, dotProduct, ← (renumEquiv N).sum_comp,
    Fintype.sum_prod_type]
  have houter : ∀ j' ∈ (Finset.univ : Finset (Fin (N + 1))), j' ≠ j →
      (∑ i' : Fin (N + 1), renumLeft A (renumEquiv N (j, i)) (renumEquiv N (j', i')) *
        renumMat Φ (renumEquiv N (j', i'))) = 0 :=
    fun j' _ hjj' ↦ Finset.sum_eq_zero fun i' _ ↦ by simp [renumLeft_def, hjj'.symm]
  rw [Finset.sum_eq_single j houter (by simp)]
  simp [renumLeft_def, Matrix.mul_apply]

/-- Right matrix-product renumbering identity $\mathcal{R}(\Phi\mathbf{A}) = R_2(\mathbf{A})
\mathcal{R}(\Phi)$. -/
theorem renumRight_mulVec {N : ℕ} (A Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumRight A *ᵥ renumMat Φ = renumMat (Φ * A) := by
  ext k; obtain ⟨⟨j, i⟩, rfl⟩ := (renumEquiv N).surjective k
  rw [renumMat_renumEquiv, Matrix.mulVec, dotProduct, ← (renumEquiv N).sum_comp,
    Fintype.sum_prod_type]
  have hinner (j' : Fin (N + 1)) :
      (∑ i' : Fin (N + 1), renumRight A (renumEquiv N (j, i)) (renumEquiv N (j', i')) *
        renumMat Φ (renumEquiv N (j', i'))) = Φ i j' * A j' j := by
    rw [Finset.sum_eq_single i
      (fun i' _ hii' ↦ by simp [renumRight_def, hii'.symm]) (by simp)]
    simp [renumRight_def, mul_comm]
  simp_rw [hinner, Matrix.mul_apply]

@[simp] theorem renumLeft_zero {N : ℕ} :
    renumLeft (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = 0 := by
  ext k l; simp [renumLeft]

@[simp] theorem renumRight_zero {N : ℕ} :
    renumRight (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = 0 := by
  ext k l; simp [renumRight]

/-- Identity preservation $R_1(\mathbf{I}) = \mathbf{I}$. -/
@[simp] theorem renumLeft_one {N : ℕ} :
    renumLeft (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = 1 := by
  ext k l; simp [renumLeft, Matrix.one_apply]

/-- Identity preservation $R_2(\mathbf{I}) = \mathbf{I}$. -/
@[simp] theorem renumRight_one {N : ℕ} :
    renumRight (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = 1 := by
  ext k l; simp [renumRight, Matrix.one_apply]

/-- Additivity $R_1(\mathbf{A} + \mathbf{B}) = R_1(\mathbf{A}) + R_1(\mathbf{B})$. -/
theorem renumLeft_add {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumLeft (A + B) = renumLeft A + renumLeft B := by
  ext k l; simp [renumLeft, Matrix.kronecker_add]

/-- Additivity $R_2(\mathbf{A} + \mathbf{B}) = R_2(\mathbf{A}) + R_2(\mathbf{B})$. -/
theorem renumRight_add {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumRight (A + B) = renumRight A + renumRight B := by
  ext k l; simp [renumRight, Matrix.add_kronecker]

/-- Subtraction compatibility for `renumLeft`. -/
theorem renumLeft_sub {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumLeft (A - B) = renumLeft A - renumLeft B := by
  ext k l; simp [renumLeft, sub_eq_add_neg, Matrix.kronecker_add]

/-- Subtraction compatibility for `renumRight`. -/
theorem renumRight_sub {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumRight (A - B) = renumRight A - renumRight B := by
  ext k l; simp [renumRight, sub_eq_add_neg, Matrix.add_kronecker]

/-- Scalar multiplication $R_1(c \mathbf{A}) = c R_1(\mathbf{A})$. -/
theorem renumLeft_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumLeft (c • A) = c • renumLeft A := by
  ext k l; simp [renumLeft, Matrix.kronecker_smul]

/-- Scalar multiplication $R_2(c \mathbf{A}) = c R_2(\mathbf{A})$. -/
theorem renumRight_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumRight (c • A) = c • renumRight A := by
  ext k l; simp [renumRight, Matrix.smul_kronecker]

/-- Multiplicativity $R_1(\mathbf{A}\mathbf{B}) = R_1(\mathbf{A}) R_1(\mathbf{B})$. -/
theorem renumLeft_mul {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumLeft (A * B) = renumLeft A * renumLeft B := by
  dsimp only [renumLeft, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ (renumEquiv N).symm _, ← Matrix.mul_kronecker_mul, one_mul]

/-- Anti-multiplicativity $R_2(\mathbf{A}\mathbf{B}) = R_2(\mathbf{B}) R_2(\mathbf{A})$. -/
theorem renumRight_mul {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumRight (A * B) = renumRight B * renumRight A := by
  dsimp only [renumRight, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ (renumEquiv N).symm _, ← Matrix.mul_kronecker_mul,
    one_mul, Matrix.transpose_mul]

/-- Commutativity $R_1(\mathbf{A}) R_2(\mathbf{B}) = R_2(\mathbf{B}) R_1(\mathbf{A})$ of left and
right Kronecker operators. -/
theorem renumLeft_mul_renumRight_comm {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumLeft A * renumRight B = renumRight B * renumLeft A := by
  dsimp only [renumLeft, renumRight, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ (renumEquiv N).symm _,
    Matrix.submatrix_mul_equiv _ _ _ (renumEquiv N).symm _,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, mul_one, one_mul]

/-- Power compatibility $R_1(\mathbf{A})^m = R_1(\mathbf{A}^m)$. -/
theorem renumLeft_pow {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (m : ℕ) :
    (renumLeft A) ^ m = renumLeft (A ^ m) := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, renumLeft_mul]

end Renumbering

/-! ### 2. Renumbered 2D ALW Derivative Matrix `H₁` and Time-Average Matrix `T` -/

section TimeAverage2D

/-- Renumbered 2D linear-advection single-derivative operator
$\mathbf{H}_1 = -\sigma_1 R_1(\mathbf{D}) - \sigma_2 R_2(\mathbf{D}^\top)$. -/
noncomputable def lw2DH1 {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ₁ σ₂ : ℝ) :
    Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ :=
  -σ₁ • renumLeft (Lagrange.derivMatrix ξ) - σ₂ • renumRight (Lagrange.derivMatrix ξ)ᵀ

theorem lw2DH1_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ₁ σ₂ : ℝ) :
    lw2DH1 ξ σ₁ σ₂ =
      -σ₁ • renumLeft (Lagrange.derivMatrix ξ) - σ₂ • renumRight (Lagrange.derivMatrix ξ)ᵀ := rfl

@[simp] theorem lw2DH1_zero_cfl {N : ℕ} (ξ : Fin (N + 1) → ℝ) : lw2DH1 ξ 0 0 = 0 := by
  simp [lw2DH1_def]

/-- Renumbered 2D time-average operator
$\mathbf{T} = \sum_{m=0}^N \frac{1}{(m + 1)!} \mathbf{H}_1^m$. -/
noncomputable def lw2DTimeAvgMat {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ₁ σ₂ : ℝ) :
    Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ :=
  ∑ m ∈ Finset.range (N + 1), (((m + 1).factorial : ℝ)⁻¹) • (lw2DH1 ξ σ₁ σ₂) ^ m

theorem lw2DTimeAvgMat_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ₁ σ₂ : ℝ) :
    lw2DTimeAvgMat ξ σ₁ σ₂ =
      ∑ m ∈ Finset.range (N + 1), (((m + 1).factorial : ℝ)⁻¹) • (lw2DH1 ξ σ₁ σ₂) ^ m := rfl

@[simp] theorem lw2DTimeAvgMat_zero_cfl {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    lw2DTimeAvgMat ξ 0 0 = 1 := by
  rw [lw2DTimeAvgMat_def, Finset.sum_range_succ']; simp

@[simp] theorem lw2DTimeAvgMat_zero_deg (ξ : Fin 1 → ℝ) (σ₁ σ₂ : ℝ) :
    lw2DTimeAvgMat (N := 0) ξ σ₁ σ₂ = 1 := by
  simp [lw2DTimeAvgMat_def]

/-- Action of `lw2DH1` on `renumMat U` matches `twoDimALWLinearOp` under renumbering. -/
theorem lw2DH1_mulVec_renumMat {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ₁ σ₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    lw2DH1 ξ σ₁ σ₂ *ᵥ renumMat U =
      renumMat (twoDimALWLinearOp (Lagrange.derivMatrix ξ) σ₁ σ₂ U) := by
  rw [lw2DH1_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    renumLeft_mulVec, renumRight_mulVec, neg_smul]
  rfl

/-- Iterated powers `(lw2DH1 ξ σ₁ σ₂) ^ m` match `twoDimALWLinearSeq` under renumbering. -/
theorem lw2DH1_pow_mulVec_renumMat {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ₁ σ₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (m : ℕ) :
    (lw2DH1 ξ σ₁ σ₂) ^ m *ᵥ renumMat U =
      renumMat (twoDimALWLinearSeq (Lagrange.derivMatrix ξ) σ₁ σ₂ U m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, lw2DH1_mulVec_renumMat, twoDimALWLinearSeq_succ]

/-- Action of `lw2DTimeAvgMat` on `renumMat U` matches `twoDimALWTimeAvgLinear` under
renumbering. -/
theorem lw2DTimeAvgMat_mulVec_renumMat {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ₁ σ₂ : ℝ)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    lw2DTimeAvgMat ξ σ₁ σ₂ *ᵥ renumMat U =
      renumMat (twoDimALWTimeAvgLinear N (Lagrange.derivMatrix ξ) σ₁ σ₂ U) := by
  rw [lw2DTimeAvgMat_def, twoDimALWTimeAvgLinear_def, Matrix.sum_mulVec, renumMat_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Matrix.smul_mulVec, lw2DH1_pow_mulVec_renumMat, renumMat_smul]

private lemma derivMatrix_mul_constMat {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (c : ℝ) : Lagrange.derivMatrix ξ * (Matrix.of fun _ _ : Fin (N + 1) ↦ c) = 0 := by
  ext i j
  have hi := congrFun (Lagrange.derivMatrix_mulVec_const hξ c) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi

private lemma constMat_mul_derivMatrix_transpose {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (c : ℝ) :
    (Matrix.of fun _ _ : Fin (N + 1) ↦ c) * (Lagrange.derivMatrix ξ)ᵀ = 0 := by
  ext i j
  have hj := congrFun (Lagrange.derivMatrix_mulVec_const hξ c) j
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hj
  rw [Matrix.mul_apply, Matrix.zero_apply, ← hj]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.of_apply, Matrix.transpose_apply, mul_comm]

/-- Constant states lie in the kernel of `lw2DH1` when `ξ` is injective. -/
theorem lw2DH1_mulVec_const {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (σ₁ σ₂ c : ℝ) : lw2DH1 ξ σ₁ σ₂ *ᵥ (fun _ ↦ c) = 0 := by
  rw [← renumMat_const c, lw2DH1_mulVec_renumMat, twoDimALWLinearOp_def,
    derivMatrix_mul_constMat hξ c, constMat_mul_derivMatrix_transpose hξ c]
  simp

/-- Constant states are fixed by `lw2DTimeAvgMat` when `ξ` is injective. -/
theorem lw2DTimeAvgMat_mulVec_const {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (σ₁ σ₂ c : ℝ) : lw2DTimeAvgMat ξ σ₁ σ₂ *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  have hpow (m : ℕ) : (lw2DH1 ξ σ₁ σ₂) ^ (m + 1) *ᵥ (fun _ ↦ c) = 0 := by
    rw [pow_succ, ← Matrix.mulVec_mulVec, lw2DH1_mulVec_const hξ σ₁ σ₂ c, Matrix.mulVec_zero]
  rw [lw2DTimeAvgMat_def, Matrix.sum_mulVec, Finset.sum_range_succ']
  simp_rw [Matrix.smul_mulVec, hpow, smul_zero, Finset.sum_const_zero, zero_add]
  simp

end TimeAverage2D

/-! ### 3. Renumbered 2D `D2` Upwind Matrices `A_l, A_b, A_e` and Update Equivalence -/

section UpwindMatrices2D

/-- Left-element upwind (`D2`) update matrix
$\mathbf{A}_l = -\sigma_1 R_1(\mathbf{b}_L \mathbf{V}_R^\top) \mathbf{T}$. -/
noncomputable def lw2DMatLeft {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X]) (σ₁ σ₂ : ℝ) :
    Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ :=
  -σ₁ • (renumLeft (Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ)) *
    lw2DTimeAvgMat ξ σ₁ σ₂)

theorem lw2DMatLeft_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X]) (σ₁ σ₂ : ℝ) :
    lw2DMatLeft ξ gL σ₁ σ₂ =
      -σ₁ • (renumLeft (Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ)) *
        lw2DTimeAvgMat ξ σ₁ σ₂) := rfl

/-- Bottom-element upwind (`D2`) update matrix
$\mathbf{A}_b = -\sigma_2 R_2(\mathbf{V}_R \mathbf{b}_L^\top) \mathbf{T}$. -/
noncomputable def lw2DMatBottom {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X]) (σ₁ σ₂ : ℝ) :
    Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ :=
  -σ₂ • (renumRight (Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gL)) *
    lw2DTimeAvgMat ξ σ₁ σ₂)

theorem lw2DMatBottom_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X]) (σ₁ σ₂ : ℝ) :
    lw2DMatBottom ξ gL σ₁ σ₂ =
      -σ₂ • (renumRight (Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gL)) *
        lw2DTimeAvgMat ξ σ₁ σ₂) := rfl

/-- Center-element upwind (`D2`) update matrix
$\mathbf{A}_e = \mathbf{I} - \sigma_1 R_1(\mathbf{D}_1)\mathbf{T} -
\sigma_2 R_2(\mathbf{D}_1^\top)\mathbf{T} -
\sigma_1 R_1(\mathbf{b}_R \mathbf{V}_R^\top)\mathbf{T} -
\sigma_2 R_2(\mathbf{V}_R \mathbf{b}_R^\top)\mathbf{T}$. -/
noncomputable def lw2DMatCenter {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (σ₁ σ₂ : ℝ) :
    Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ :=
  1 - σ₁ • (renumLeft (frDiffMatrix ξ gL gR) * lw2DTimeAvgMat ξ σ₁ σ₂) -
    σ₂ • (renumRight (frDiffMatrix ξ gL gR)ᵀ * lw2DTimeAvgMat ξ σ₁ σ₂) -
    σ₁ • (renumLeft (Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeRight ξ)) *
      lw2DTimeAvgMat ξ σ₁ σ₂) -
    σ₂ • (renumRight (Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gR)) *
      lw2DTimeAvgMat ξ σ₁ σ₂)

theorem lw2DMatCenter_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (σ₁ σ₂ : ℝ) :
    lw2DMatCenter ξ gL gR σ₁ σ₂ =
      1 - σ₁ • (renumLeft (frDiffMatrix ξ gL gR) * lw2DTimeAvgMat ξ σ₁ σ₂) -
        σ₂ • (renumRight (frDiffMatrix ξ gL gR)ᵀ * lw2DTimeAvgMat ξ σ₁ σ₂) -
        σ₁ • (renumLeft (Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeRight ξ)) *
          lw2DTimeAvgMat ξ σ₁ σ₂) -
        σ₂ • (renumRight (Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gR)) *
          lw2DTimeAvgMat ξ σ₁ σ₂) := rfl

/-- Upwind cancellation of the right correction polynomial `gR` in `lw2DMatCenter`:
$\mathbf{D}_1 + \mathbf{b}_R \mathbf{V}_R^\top = \mathbf{D} - \mathbf{b}_L \mathbf{V}_L^\top$. -/
theorem lw2DMatCenter_eq_upwind {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (σ₁ σ₂ : ℝ) :
    lw2DMatCenter ξ gL gR σ₁ σ₂ =
      1 - σ₁ • (renumLeft (Lagrange.derivMatrix ξ -
          Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ)) * lw2DTimeAvgMat ξ σ₁ σ₂) -
        σ₂ • (renumRight ((Lagrange.derivMatrix ξ)ᵀ -
          Matrix.vecMulVec (vandermondeLeft ξ) (corrDerivVec ξ gL)) * lw2DTimeAvgMat ξ σ₁ σ₂) := by
  have hx : renumLeft (Lagrange.derivMatrix ξ -
        Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ)) * lw2DTimeAvgMat ξ σ₁ σ₂ =
      renumLeft (frDiffMatrix ξ gL gR) * lw2DTimeAvgMat ξ σ₁ σ₂ +
        renumLeft (Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeRight ξ)) *
          lw2DTimeAvgMat ξ σ₁ σ₂ := by
    rw [← add_mul, ← renumLeft_add, frDiffMatrix_def, sub_add_cancel]
  have hy_mat :
      (frDiffMatrix ξ gL gR)ᵀ + Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gR) =
        (Lagrange.derivMatrix ξ)ᵀ - Matrix.vecMulVec (vandermondeLeft ξ) (corrDerivVec ξ gL) := by
    ext i j; simp [frDiffMatrix_apply, Matrix.vecMulVec_apply, mul_comm]
  have hy : renumRight ((Lagrange.derivMatrix ξ)ᵀ -
        Matrix.vecMulVec (vandermondeLeft ξ) (corrDerivVec ξ gL)) * lw2DTimeAvgMat ξ σ₁ σ₂ =
      renumRight (frDiffMatrix ξ gL gR)ᵀ * lw2DTimeAvgMat ξ σ₁ σ₂ +
        renumRight (Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gR)) *
          lw2DTimeAvgMat ξ σ₁ σ₂ := by
    rw [← add_mul, ← renumRight_add, hy_mat]
  rw [lw2DMatCenter_def, hx, hy, smul_add, smul_add]
  abel

private lemma vecMulVec_x_upwind {N : ℕ} (ξ : Fin (N + 1) → ℝ) (b : Fin (N + 1) → ℝ) (a : ℝ)
    (Uavg : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix.vecMulVec b (fun j ↦ a * (vandermondeRight ξ ⬝ᵥ fun i ↦ Uavg i j)) =
      a • (Matrix.vecMulVec b (vandermondeRight ξ) * Uavg) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_y_upwind {N : ℕ} (ξ : Fin (N + 1) → ℝ) (b : Fin (N + 1) → ℝ) (a : ℝ)
    (Uavg : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix.vecMulVec (fun i ↦ a * (vandermondeRight ξ ⬝ᵥ fun j ↦ Uavg i j)) b =
      a • (Uavg * Matrix.vecMulVec (vandermondeRight ξ) b) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Exact equivalence of `twoDimLWFRUpdateMatrix` with the renumbered 3-cell upwind (`D2`)
update** $\mathcal{R}(\mathbf{u}_e^{n+1}) = \mathbf{A}_l \mathcal{R}(\mathbf{u}_l^n) +
\mathbf{A}_e \mathcal{R}(\mathbf{u}_e^n) + \mathbf{A}_b \mathcal{R}(\mathbf{u}_b^n)$. -/
theorem renumMat_twoDimLWFRUpdateMatrix_upwind_eq {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (dx dy dt a₁ a₂ : ℝ) (U_l U_e U_b : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    let σ₁ := a₁ * dt / dx
    let σ₂ := a₂ * dt / dy
    let D := Lagrange.derivMatrix ξ
    let Uavg_l := twoDimALWTimeAvgLinear N D σ₁ σ₂ U_l
    let Uavg_e := twoDimALWTimeAvgLinear N D σ₁ σ₂ U_e
    let Uavg_b := twoDimALWTimeAvgLinear N D σ₁ σ₂ U_b
    let F_e := a₁ • Uavg_e
    let G_e := a₂ • Uavg_e
    let fL : Fin (N + 1) → ℝ := fun j ↦ a₁ * (vandermondeRight ξ ⬝ᵥ fun i ↦ Uavg_l i j)
    let fR : Fin (N + 1) → ℝ := fun j ↦ a₁ * (vandermondeRight ξ ⬝ᵥ fun i ↦ Uavg_e i j)
    let gB : Fin (N + 1) → ℝ := fun i ↦ a₂ * (vandermondeRight ξ ⬝ᵥ fun j ↦ Uavg_b i j)
    let gT : Fin (N + 1) → ℝ := fun i ↦ a₂ * (vandermondeRight ξ ⬝ᵥ fun j ↦ Uavg_e i j)
    renumMat (twoDimLWFRUpdateMatrix ξ gL gR dx dy dt fL fR gB gT F_e G_e U_e) =
      lw2DMatLeft ξ gL σ₁ σ₂ *ᵥ renumMat U_l +
        lw2DMatCenter ξ gL gR σ₁ σ₂ *ᵥ renumMat U_e +
        lw2DMatBottom ξ gL σ₁ σ₂ *ᵥ renumMat U_b := by
  intro σ₁ σ₂ D Uavg_l Uavg_e Uavg_b F_e G_e fL fR gB gT
  have hTl : renumMat Uavg_l = lw2DTimeAvgMat ξ σ₁ σ₂ *ᵥ renumMat U_l :=
    (lw2DTimeAvgMat_mulVec_renumMat ξ σ₁ σ₂ U_l).symm
  have hTe : renumMat Uavg_e = lw2DTimeAvgMat ξ σ₁ σ₂ *ᵥ renumMat U_e :=
    (lw2DTimeAvgMat_mulVec_renumMat ξ σ₁ σ₂ U_e).symm
  have hTb : renumMat Uavg_b = lw2DTimeAvgMat ξ σ₁ σ₂ *ᵥ renumMat U_b :=
    (lw2DTimeAvgMat_mulVec_renumMat ξ σ₁ σ₂ U_b).symm
  rw [twoDimLWFRUpdateMatrix_def]
  dsimp only [F_e, G_e, fL, fR, gB, gT]
  rw [vecMulVec_x_upwind ξ _ a₁ Uavg_l, vecMulVec_x_upwind ξ _ a₁ Uavg_e,
    vecMulVec_y_upwind ξ _ a₂ Uavg_b, vecMulVec_y_upwind ξ _ a₂ Uavg_e]
  simp only [Matrix.mul_smul, Matrix.smul_mul, renumMat_sub, renumMat_add, renumMat_smul]
  rw [← renumLeft_mulVec (frDiffMatrix ξ gL gR),
    ← renumRight_mulVec (frDiffMatrix ξ gL gR)ᵀ,
    ← renumLeft_mulVec (Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ)),
    ← renumLeft_mulVec (Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeRight ξ)),
    ← renumRight_mulVec (Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gL)),
    ← renumRight_mulVec (Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gR)),
    hTl, hTe, hTb]
  simp only [lw2DMatLeft_def, lw2DMatBottom_def, lw2DMatCenter_def, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, σ₁, σ₂]
  ring

/-- **Constant-state consistency** of the 2D upwind (`D2`) coefficient matrices:
$(\mathbf{A}_l + \mathbf{A}_e + \mathbf{A}_b)\mathbf{1} = \mathbf{1}$ when `ξ` is injective. -/
theorem lw2DMat_sum_mulVec_const {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (gL gR : ℝ[X]) (σ₁ σ₂ c : ℝ) :
    (lw2DMatLeft ξ gL σ₁ σ₂ + lw2DMatCenter ξ gL gR σ₁ σ₂ + lw2DMatBottom ξ gL σ₁ σ₂) *ᵥ
      (fun _ ↦ c) = fun _ ↦ c := by
  have hVL : vandermondeLeft ξ ⬝ᵥ (fun _ ↦ c) = c := by
    rw [dotProduct_vandermondeLeft_eq_nodalReconstruct, Lagrange.nodalReconstruct_const hξ]
  have hVR : vandermondeRight ξ ⬝ᵥ (fun _ ↦ c) = c := by
    rw [dotProduct_vandermondeRight_eq_nodalReconstruct, Lagrange.nodalReconstruct_const hξ]
  have hvecX (v : Fin (N + 1) → ℝ) :
      Matrix.vecMulVec (corrDerivVec ξ gL) v * (Matrix.of fun _ _ : Fin (N + 1) ↦ c) =
        Matrix.of fun i _ ↦ corrDerivVec ξ gL i * (v ⬝ᵥ fun _ ↦ c) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.of_apply, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hvecY (v : Fin (N + 1) → ℝ) :
      (Matrix.of fun _ _ : Fin (N + 1) ↦ c) * Matrix.vecMulVec v (corrDerivVec ξ gL) =
        Matrix.of fun _ j ↦ (v ⬝ᵥ fun _ ↦ c) * corrDerivVec ξ gL j := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.of_apply, dotProduct,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hx : Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) *
        (Matrix.of fun _ _ : Fin (N + 1) ↦ c) +
      (Lagrange.derivMatrix ξ - Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ)) *
        (Matrix.of fun _ _ : Fin (N + 1) ↦ c) = 0 := by
    rw [sub_mul, derivMatrix_mul_constMat hξ c, zero_sub, hvecX, hvecX, hVL, hVR, add_neg_cancel]
  have hy : (Matrix.of fun _ _ : Fin (N + 1) ↦ c) *
        Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gL) +
      (Matrix.of fun _ _ : Fin (N + 1) ↦ c) * ((Lagrange.derivMatrix ξ)ᵀ -
        Matrix.vecMulVec (vandermondeLeft ξ) (corrDerivVec ξ gL)) = 0 := by
    rw [mul_sub, constMat_mul_derivMatrix_transpose hξ c, zero_sub, hvecY, hvecY, hVL, hVR,
      add_neg_cancel]
  rw [lw2DMatCenter_eq_upwind, lw2DMatLeft_def, lw2DMatBottom_def]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, lw2DTimeAvgMat_mulVec_const hξ σ₁ σ₂ c]
  rw [← renumMat_const c, renumLeft_mulVec, renumLeft_mulVec, renumRight_mulVec,
    renumRight_mulVec]
  have hx' : renumMat (Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) *
        (Matrix.of fun _ _ : Fin (N + 1) ↦ c)) +
      renumMat ((Lagrange.derivMatrix ξ -
        Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ)) *
        (Matrix.of fun _ _ : Fin (N + 1) ↦ c)) = 0 := by
    rw [← renumMat_add, hx, renumMat_zero]
  have hy' : renumMat ((Matrix.of fun _ _ : Fin (N + 1) ↦ c) *
        Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gL)) +
      renumMat ((Matrix.of fun _ _ : Fin (N + 1) ↦ c) * ((Lagrange.derivMatrix ξ)ᵀ -
        Matrix.vecMulVec (vandermondeLeft ξ) (corrDerivVec ξ gL))) = 0 := by
    rw [← renumMat_add, hy, renumMat_zero]
  ext k
  have hxk := congrFun hx' k
  have hyk := congrFun hy' k
  simp only [Pi.add_apply, Pi.zero_apply] at hxk hyk
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, renumMat_const]
  linear_combination -σ₁ * hxk - σ₂ * hyk

end UpwindMatrices2D

/-! ### 4. 2D Fourier Amplification Matrix `H(σ₁, σ₂; κ₁, κ₂)`, Stability, and Axis Decoupling -/

section Amplification2D

/-- 2D Fourier amplification matrix
$H(\sigma_1, \sigma_2; \kappa_1, \kappa_2) = e^{-i\kappa_1}\mathbf{A}_l + \mathbf{A}_e +
e^{-i\kappa_2}\mathbf{A}_b \in \mathbb{C}^{(N + 1)^2 \times (N + 1)^2}$. -/
noncomputable def fourierAmpMatrix2D {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₁ σ₂ κ₁ κ₂ : ℝ) : Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℂ :=
  Complex.exp (-Complex.I * (κ₁ : ℂ)) • (lw2DMatLeft ξ gL σ₁ σ₂).map (algebraMap ℝ ℂ) +
    (lw2DMatCenter ξ gL gR σ₁ σ₂).map (algebraMap ℝ ℂ) +
    Complex.exp (-Complex.I * (κ₂ : ℂ)) • (lw2DMatBottom ξ gL σ₁ σ₂).map (algebraMap ℝ ℂ)

theorem fourierAmpMatrix2D_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₁ σ₂ κ₁ κ₂ : ℝ) :
    fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂ =
      Complex.exp (-Complex.I * (κ₁ : ℂ)) • (lw2DMatLeft ξ gL σ₁ σ₂).map (algebraMap ℝ ℂ) +
        (lw2DMatCenter ξ gL gR σ₁ σ₂).map (algebraMap ℝ ℂ) +
        Complex.exp (-Complex.I * (κ₂ : ℂ)) •
          (lw2DMatBottom ξ gL σ₁ σ₂).map (algebraMap ℝ ℂ) := rfl

/-- At zero wave numbers `(κ₁, κ₂) = (0, 0)`, `fourierAmpMatrix2D` equals the complexified sum
$\mathbf{A}_l + \mathbf{A}_e + \mathbf{A}_b$. -/
theorem fourierAmpMatrix2D_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (σ₁ σ₂ : ℝ) :
    fourierAmpMatrix2D ξ gL gR σ₁ σ₂ 0 0 =
      (lw2DMatLeft ξ gL σ₁ σ₂ + lw2DMatCenter ξ gL gR σ₁ σ₂ +
        lw2DMatBottom ξ gL σ₁ σ₂).map (algebraMap ℝ ℂ) := by
  ext k l; simp [fourierAmpMatrix2D_def]

/-- **2D Fourier mode evolution**: a plane wave
$u(e_x, e_y) = e^{i(\kappa_1 e_x + \kappa_2 e_y)} \hat{u}$ evolves in one time step by
`fourierAmpMatrix2D`. -/
theorem twoDim_stencil_fourier_mode {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₁ σ₂ κ₁ κ₂ : ℝ) (uHat : Fin ((N + 1) * (N + 1)) → ℂ)
    (u : ℤ → ℤ → Fin ((N + 1) * (N + 1)) → ℂ)
    (hu : ∀ ex ey : ℤ,
      u ex ey = Complex.exp (Complex.I * ((κ₁ : ℂ) * (ex : ℂ) + (κ₂ : ℂ) * (ey : ℂ))) • uHat)
    (ex ey : ℤ) :
    (lw2DMatLeft ξ gL σ₁ σ₂).map (algebraMap ℝ ℂ) *ᵥ u (ex - 1) ey +
        (lw2DMatCenter ξ gL gR σ₁ σ₂).map (algebraMap ℝ ℂ) *ᵥ u ex ey +
        (lw2DMatBottom ξ gL σ₁ σ₂).map (algebraMap ℝ ℂ) *ᵥ u ex (ey - 1) =
      Complex.exp (Complex.I * ((κ₁ : ℂ) * (ex : ℂ) + (κ₂ : ℂ) * (ey : ℂ))) •
        (fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂ *ᵥ uHat) := by
  have hx : Complex.exp (Complex.I * ((κ₁ : ℂ) * ((ex - 1 : ℤ) : ℂ) + (κ₂ : ℂ) * (ey : ℂ))) =
      Complex.exp (Complex.I * ((κ₁ : ℂ) * (ex : ℂ) + (κ₂ : ℂ) * (ey : ℂ))) *
        Complex.exp (-Complex.I * (κ₁ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hy : Complex.exp (Complex.I * ((κ₁ : ℂ) * (ex : ℂ) + (κ₂ : ℂ) * ((ey - 1 : ℤ) : ℂ))) =
      Complex.exp (Complex.I * ((κ₁ : ℂ) * (ex : ℂ) + (κ₂ : ℂ) * (ey : ℂ))) *
        Complex.exp (-Complex.I * (κ₂ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hu (ex - 1) ey, hu ex ey, hu ex (ey - 1), hx, hy, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, fourierAmpMatrix2D_def]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul, mul_comm]

private lemma exp_neg_I_add_two_pi (κ : ℝ) :
    Complex.exp (-Complex.I * ((κ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (κ : ℂ)) := by
  have hp : Complex.exp (Complex.I * ((κ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (κ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [neg_mul, Complex.exp_neg, neg_mul, Complex.exp_neg, hp]

/-- `2π`-periodicity of `fourierAmpMatrix2D` in the horizontal wavenumber `κ₁`. -/
theorem fourierAmpMatrix2D_add_two_pi_left {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₁ σ₂ κ₁ κ₂ : ℝ) :
    fourierAmpMatrix2D ξ gL gR σ₁ σ₂ (κ₁ + 2 * Real.pi) κ₂ =
      fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂ := by
  simp only [fourierAmpMatrix2D_def, exp_neg_I_add_two_pi]

/-- `2π`-periodicity of `fourierAmpMatrix2D` in the vertical wavenumber `κ₂`. -/
theorem fourierAmpMatrix2D_add_two_pi_right {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₁ σ₂ κ₁ κ₂ : ℝ) :
    fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ (κ₂ + 2 * Real.pi) =
      fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂ := by
  simp only [fourierAmpMatrix2D_def, exp_neg_I_add_two_pi]

private lemma exp_neg_I_add_int_mul_two_pi (κ : ℝ) (m : ℤ) :
    Complex.exp (-Complex.I * ((κ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (κ : ℂ)) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, exp_neg_I_add_two_pi, ih]
  | pred k ih =>
    have h := exp_neg_I_add_two_pi (κ + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [show κ + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
      κ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring] at h
    exact h.symm.trans ih

/-- Zero-wavenumber consistency: `1 ∈ spectrum ℂ (fourierAmpMatrix2D ξ gL gR σ₁ σ₂ 0 0)`
whenever `ξ` is injective. -/
theorem one_mem_spectrum_fourierAmpMatrix2D_zero {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (gL gR : ℝ[X]) (σ₁ σ₂ : ℝ) :
    (1 : ℂ) ∈ spectrum ℂ (fourierAmpMatrix2D ξ gL gR σ₁ σ₂ 0 0) := by
  rw [spectrum.mem_iff]; intro hunit; obtain ⟨B, hB⟩ := hunit.exists_left_inv
  rw [Algebra.algebraMap_eq_smul_one, one_smul] at hB
  have hsum := lw2DMat_sum_mulVec_const hξ gL gR σ₁ σ₂ 1
  have hmap : (fourierAmpMatrix2D ξ gL gR σ₁ σ₂ 0 0) *ᵥ (fun _ ↦ (1 : ℂ)) =
      fun _ ↦ (1 : ℂ) := by
    rw [fourierAmpMatrix2D_zero]
    ext k; have hk := congrFun hsum k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, mul_one] at hk ⊢
    exact_mod_cast hk
  have h0 : (1 - fourierAmpMatrix2D ξ gL gR σ₁ σ₂ 0 0) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hmap, sub_self]
  let k0 : Fin ((N + 1) * (N + 1)) := renumEquiv N (0, 0)
  have h1 : (B *ᵥ ((1 - fourierAmpMatrix2D ξ gL gR σ₁ σ₂ 0 0) *ᵥ (fun _ ↦ (1 : ℂ)))) k0 = 1 := by
    rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  rw [h0, Matrix.mulVec_zero] at h1; exact one_ne_zero h1.symm

/-- Spectral 2D Fourier stability: every eigenvalue of `fourierAmpMatrix2D` for wave numbers
`(κ₁, κ₂) ∈ [0, 2π] × [0, 2π]` has modulus at most `1`. -/
def IsFourierStable2D {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (σ₁ σ₂ : ℝ) : Prop :=
  ∀ κ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ κ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
    ∀ μ ∈ spectrum ℂ (fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂), ‖μ‖ ≤ 1

theorem isFourierStable2D_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (σ₁ σ₂ : ℝ) :
    IsFourierStable2D ξ gL gR σ₁ σ₂ =
      (∀ κ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ κ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∀ μ ∈ spectrum ℂ (fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂), ‖μ‖ ≤ 1) := rfl

@[simp, grind =] theorem isFourierStable2D_iff {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₁ σ₂ : ℝ) :
    IsFourierStable2D ξ gL gR σ₁ σ₂ ↔
      ∀ κ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ κ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∀ μ ∈ spectrum ℂ (fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂), ‖μ‖ ≤ 1 := Iff.rfl

/-- By `2π`-periodicity in `(κ₁, κ₂)`, `IsFourierStable2D` is equivalent to spectral stability
over all `(κ₁, κ₂) ∈ ℝ × ℝ`. -/
theorem isFourierStable2D_iff_forall {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (σ₁ σ₂ : ℝ) :
    IsFourierStable2D ξ gL gR σ₁ σ₂ ↔
      ∀ κ₁ κ₂ : ℝ, ∀ μ ∈ spectrum ℂ (fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂), ‖μ‖ ≤ 1 := by
  refine ⟨fun h κ₁ κ₂ μ hμ ↦ ?_, fun h κ₁ _ κ₂ _ μ hμ ↦ h κ₁ κ₂ μ hμ⟩
  set p := 2 * Real.pi
  set m₁ : ℤ := ⌊κ₁ / p⌋; set κ₁₀ : ℝ := κ₁ - (m₁ : ℝ) * p
  set m₂ : ℤ := ⌊κ₂ / p⌋; set κ₂₀ : ℝ := κ₂ - (m₂ : ℝ) * p
  have heq : fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂ =
      fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁₀ κ₂₀ := by
    have h1 := exp_neg_I_add_int_mul_two_pi κ₁₀ m₁
    have h2 := exp_neg_I_add_int_mul_two_pi κ₂₀ m₂
    rw [show κ₁₀ + (m₁ : ℝ) * p = κ₁ by ring] at h1
    rw [show κ₂₀ + (m₂ : ℝ) * p = κ₂ by ring] at h2
    simp only [fourierAmpMatrix2D_def, h1, h2]
  rw [heq] at hμ
  exact h κ₁₀ ⟨by linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (κ₁ / p))],
    by linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (κ₁ / p))]⟩
    κ₂₀ ⟨by linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (κ₂ / p))],
      by linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (κ₂ / p))]⟩ μ hμ

/-- 1D upwind (`D2`) Fourier amplification matrix along a coordinate axis:
$H_{\mathrm{1D}}(\sigma, \kappa) = I - \sigma (\mathbf{D} - \mathbf{b}_L \mathbf{V}_L^\top)
\mathbf{T}_{\mathrm{1D}}(\sigma) - \sigma e^{-i\kappa} \mathbf{b}_L \mathbf{V}_R^\top
\mathbf{T}_{\mathrm{1D}}(\sigma)$, where
$\mathbf{T}_{\mathrm{1D}}(\sigma) = \sum_{m=0}^N \frac{1}{(m+1)!}(-\sigma \mathbf{D})^m$. -/
noncomputable def lw2DAxisAmpMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X]) (σ κ : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  let D := Lagrange.derivMatrix ξ
  let T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    ∑ m ∈ Finset.range (N + 1), (((m + 1).factorial : ℝ)⁻¹) • (-σ • D) ^ m
  let Al := -σ • (Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) * T)
  let Ae := 1 - σ • ((D - Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ)) * T)
  Complex.exp (-Complex.I * (κ : ℂ)) • Al.map (algebraMap ℝ ℂ) + Ae.map (algebraMap ℝ ℂ)

private def renumOuter {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ :=
  Matrix.reindex (renumEquiv N) (renumEquiv N) (A ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))

private lemma renumRight_eq_renumOuter_transpose {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : renumRight A = renumOuter Aᵀ := rfl

private lemma renumOuter_one {N : ℕ} :
    renumOuter (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = 1 := by
  ext k l; simp [renumOuter, Matrix.one_apply]

private lemma renumOuter_add {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumOuter (A + B) = renumOuter A + renumOuter B := by
  ext k l; simp [renumOuter, Matrix.add_kronecker]

private lemma renumOuter_sub {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumOuter (A - B) = renumOuter A - renumOuter B := by
  ext k l; simp [renumOuter, sub_eq_add_neg, Matrix.add_kronecker]

private lemma renumOuter_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumOuter (c • A) = c • renumOuter A := by
  ext k l; simp [renumOuter, Matrix.smul_kronecker]

private lemma renumOuter_mul {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumOuter (A * B) = renumOuter A * renumOuter B := by
  dsimp only [renumOuter, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ (renumEquiv N).symm _, ← Matrix.mul_kronecker_mul, one_mul]

private lemma renumOuter_pow {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (m : ℕ) :
    (renumOuter A) ^ m = renumOuter (A ^ m) := by
  induction m with
  | zero => simp [renumOuter_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, renumOuter_mul]

private lemma renumLeft_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumLeft (∑ a ∈ s, A a) = ∑ a ∈ s, renumLeft (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, renumLeft_add, ih]

private lemma renumOuter_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    renumOuter (∑ a ∈ s, A a) = ∑ a ∈ s, renumOuter (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k l; simp [renumOuter]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, renumOuter_add, ih]

private lemma renumLeft_amp_eq {N : ℕ} (Al Ae : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (z w : ℂ) :
    z • (renumLeft Al).map (algebraMap ℝ ℂ) + (renumLeft Ae).map (algebraMap ℝ ℂ) +
        w • (0 : Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ).map
          (algebraMap ℝ ℂ) =
      Matrix.reindex (renumEquiv N) (renumEquiv N)
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) ⊗ₖ
          (z • Al.map (algebraMap ℝ ℂ) + Ae.map (algebraMap ℝ ℂ))) := by
  ext k l
  obtain ⟨⟨j₁, i₁⟩, rfl⟩ := (renumEquiv N).surjective k
  obtain ⟨⟨j₂, i₂⟩, rfl⟩ := (renumEquiv N).surjective l
  by_cases hj : j₁ = j₂ <;> simp [renumLeft_def, hj]

private lemma renumOuter_amp_eq {N : ℕ} (Al Ae : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (z w : ℂ) :
    z • (0 : Matrix (Fin ((N + 1) * (N + 1))) (Fin ((N + 1) * (N + 1))) ℝ).map (algebraMap ℝ ℂ) +
        (renumOuter Ae).map (algebraMap ℝ ℂ) + w • (renumOuter Al).map (algebraMap ℝ ℂ) =
      Matrix.reindex (renumEquiv N) (renumEquiv N)
        ((w • Al.map (algebraMap ℝ ℂ) + Ae.map (algebraMap ℝ ℂ)) ⊗ₖ
          (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) := by
  ext k l
  obtain ⟨⟨j₁, i₁⟩, rfl⟩ := (renumEquiv N).surjective k
  obtain ⟨⟨j₂, i₂⟩, rfl⟩ := (renumEquiv N).surjective l
  by_cases hi : i₁ = i₂ <;> simp [renumOuter, hi, add_comm]

/-- **Horizontal axis decoupling (`σ₂ = 0`)**: when advection is purely along the $x$-axis,
`fourierAmpMatrix2D` is independent of `κ₂` and equals the reindexed Kronecker product
$\mathbf{I} \otimes H_{\mathrm{1D}}(\sigma_1, \kappa_1)$. -/
theorem fourierAmpMatrix2D_sigma2_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₁ κ₁ κ₂ : ℝ) :
    fourierAmpMatrix2D ξ gL gR σ₁ 0 κ₁ κ₂ =
      Matrix.reindex (renumEquiv N) (renumEquiv N)
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) ⊗ₖ lw2DAxisAmpMatrix ξ gL σ₁ κ₁) := by
  let D := Lagrange.derivMatrix ξ
  let T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    ∑ m ∈ Finset.range (N + 1), (((m + 1).factorial : ℝ)⁻¹) • (-σ₁ • D) ^ m
  let Al := -σ₁ • (Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) * T)
  let Ae := 1 - σ₁ • ((D - Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ)) * T)
  have hH1 : lw2DH1 ξ σ₁ 0 = renumLeft (-σ₁ • D) := by
    rw [lw2DH1_def, zero_smul, sub_zero, ← renumLeft_smul]
  have hT : lw2DTimeAvgMat ξ σ₁ 0 = renumLeft T := by
    rw [lw2DTimeAvgMat_def, hH1, renumLeft_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [renumLeft_pow, ← renumLeft_smul]
  have hL : lw2DMatLeft ξ gL σ₁ 0 = renumLeft Al := by
    rw [lw2DMatLeft_def, hT, ← renumLeft_mul, ← renumLeft_smul]
  have hB : lw2DMatBottom ξ gL σ₁ 0 = 0 := by simp [lw2DMatBottom_def]
  have hC : lw2DMatCenter ξ gL gR σ₁ 0 = renumLeft Ae := by
    rw [lw2DMatCenter_eq_upwind, zero_smul, sub_zero, hT, ← renumLeft_mul, ← renumLeft_smul,
      ← renumLeft_one, ← renumLeft_sub]
  rw [fourierAmpMatrix2D_def, hL, hB, hC]
  exact renumLeft_amp_eq Al Ae _ _

/-- **Vertical axis decoupling (`σ₁ = 0`)**: when advection is purely along the $y$-axis,
`fourierAmpMatrix2D` is independent of `κ₁` and equals the reindexed Kronecker product
$H_{\mathrm{1D}}(\sigma_2, \kappa_2) \otimes \mathbf{I}$. -/
theorem fourierAmpMatrix2D_sigma1_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₂ κ₁ κ₂ : ℝ) :
    fourierAmpMatrix2D ξ gL gR 0 σ₂ κ₁ κ₂ =
      Matrix.reindex (renumEquiv N) (renumEquiv N)
        (lw2DAxisAmpMatrix ξ gL σ₂ κ₂ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) := by
  let D := Lagrange.derivMatrix ξ
  let T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    ∑ m ∈ Finset.range (N + 1), (((m + 1).factorial : ℝ)⁻¹) • (-σ₂ • D) ^ m
  let Al := -σ₂ • (Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) * T)
  let Ae := 1 - σ₂ • ((D - Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ)) * T)
  have hvR : (Matrix.vecMulVec (vandermondeRight ξ) (corrDerivVec ξ gL))ᵀ =
      Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have hvL : (Dᵀ - Matrix.vecMulVec (vandermondeLeft ξ) (corrDerivVec ξ gL))ᵀ =
      D - Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ) := by
    ext i j; simp [D, Matrix.vecMulVec_apply, mul_comm]
  have hH1 : lw2DH1 ξ 0 σ₂ = renumOuter (-σ₂ • D) := by
    rw [lw2DH1_def, neg_zero, zero_smul, zero_sub, renumRight_eq_renumOuter_transpose,
      Matrix.transpose_transpose, ← neg_smul, ← renumOuter_smul]
  have hT : lw2DTimeAvgMat ξ 0 σ₂ = renumOuter T := by
    rw [lw2DTimeAvgMat_def, hH1, renumOuter_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [renumOuter_pow, ← renumOuter_smul]
  have hL : lw2DMatLeft ξ gL 0 σ₂ = 0 := by simp [lw2DMatLeft_def]
  have hB : lw2DMatBottom ξ gL 0 σ₂ = renumOuter Al := by
    rw [lw2DMatBottom_def, renumRight_eq_renumOuter_transpose, hvR, hT, ← renumOuter_mul,
      ← renumOuter_smul]
  have hC : lw2DMatCenter ξ gL gR 0 σ₂ = renumOuter Ae := by
    rw [lw2DMatCenter_eq_upwind, zero_smul, sub_zero, renumRight_eq_renumOuter_transpose, hvL, hT,
      ← renumOuter_mul, ← renumOuter_smul, ← renumOuter_one, ← renumOuter_sub]
  rw [fourierAmpMatrix2D_def, hL, hB, hC]
  exact renumOuter_amp_eq Al Ae _ _

private lemma spectrum_reindex_one_kronecker {N : ℕ}
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    spectrum ℂ (Matrix.reindex (renumEquiv N) (renumEquiv N)
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) ⊗ₖ M)) = spectrum ℂ M := by
  ext μ
  rw [spectrum.mem_iff, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero, not_not, not_not]
  have hsub : algebraMap ℂ _ μ - Matrix.reindex (renumEquiv N) (renumEquiv N)
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) ⊗ₖ M) =
      Matrix.reindex (renumEquiv N) (renumEquiv N)
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) ⊗ₖ (algebraMap ℂ _ μ - M)) := by
    ext k l
    obtain ⟨⟨j₁, i₁⟩, rfl⟩ := (renumEquiv N).surjective k
    obtain ⟨⟨j₂, i₂⟩, rfl⟩ := (renumEquiv N).surjective l
    by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
      simp [Algebra.algebraMap_eq_smul_one, hj, hi]
  rw [hsub, Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul,
    Fintype.card_fin, pow_eq_zero_iff (Nat.succ_ne_zero N)]

private lemma spectrum_reindex_kronecker_one {N : ℕ}
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    spectrum ℂ (Matrix.reindex (renumEquiv N) (renumEquiv N)
      (M ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))) = spectrum ℂ M := by
  ext μ
  rw [spectrum.mem_iff, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero, not_not, not_not]
  have hsub : algebraMap ℂ _ μ - Matrix.reindex (renumEquiv N) (renumEquiv N)
        (M ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) =
      Matrix.reindex (renumEquiv N) (renumEquiv N)
        ((algebraMap ℂ _ μ - M) ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) := by
    ext k l
    obtain ⟨⟨j₁, i₁⟩, rfl⟩ := (renumEquiv N).surjective k
    obtain ⟨⟨j₂, i₂⟩, rfl⟩ := (renumEquiv N).surjective l
    by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
      simp [Algebra.algebraMap_eq_smul_one, hj, hi]
  rw [hsub, Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin, pow_eq_zero_iff (Nat.succ_ne_zero N)]

/-- Spectrum identity for horizontal advection (`σ₂ = 0`): the 2D amplification spectrum equals the
1D axis amplification spectrum. -/
theorem spectrum_fourierAmpMatrix2D_sigma2_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₁ κ₁ κ₂ : ℝ) :
    spectrum ℂ (fourierAmpMatrix2D ξ gL gR σ₁ 0 κ₁ κ₂) =
      spectrum ℂ (lw2DAxisAmpMatrix ξ gL σ₁ κ₁) := by
  rw [fourierAmpMatrix2D_sigma2_zero, spectrum_reindex_one_kronecker]

/-- Spectrum identity for vertical advection (`σ₁ = 0`): the 2D amplification spectrum equals the
1D axis amplification spectrum. -/
theorem spectrum_fourierAmpMatrix2D_sigma1_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (σ₂ κ₁ κ₂ : ℝ) :
    spectrum ℂ (fourierAmpMatrix2D ξ gL gR 0 σ₂ κ₁ κ₂) =
      spectrum ℂ (lw2DAxisAmpMatrix ξ gL σ₂ κ₂) := by
  rw [fourierAmpMatrix2D_sigma1_zero, spectrum_reindex_kronecker_one]

/-- When `σ₂ = 0`, 2D Fourier stability reduces to 1D spectral stability of `lw2DAxisAmpMatrix`
along the $x$-axis. -/
theorem isFourierStable2D_sigma2_zero_iff {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (σ₁ : ℝ) :
    IsFourierStable2D ξ gL gR σ₁ 0 ↔
      ∀ κ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∀ μ ∈ spectrum ℂ (lw2DAxisAmpMatrix ξ gL σ₁ κ₁), ‖μ‖ ≤ 1 := by
  refine ⟨fun h κ₁ hκ₁ μ hμ ↦ ?_, fun h κ₁ hκ₁ κ₂ _ μ hμ ↦ ?_⟩
  · exact h κ₁ hκ₁ 0 ⟨le_rfl, Real.two_pi_pos.le⟩ μ
      ((spectrum_fourierAmpMatrix2D_sigma2_zero ξ gL gR σ₁ κ₁ 0).symm ▸ hμ)
  · exact h κ₁ hκ₁ μ ((spectrum_fourierAmpMatrix2D_sigma2_zero ξ gL gR σ₁ κ₁ κ₂) ▸ hμ)

/-- When `σ₁ = 0`, 2D Fourier stability reduces to 1D spectral stability of `lw2DAxisAmpMatrix`
along the $y$-axis. -/
theorem isFourierStable2D_sigma1_zero_iff {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (σ₂ : ℝ) :
    IsFourierStable2D ξ gL gR 0 σ₂ ↔
      ∀ κ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∀ μ ∈ spectrum ℂ (lw2DAxisAmpMatrix ξ gL σ₂ κ₂), ‖μ‖ ≤ 1 := by
  refine ⟨fun h κ₂ hκ₂ μ hμ ↦ ?_, fun h _ _ κ₂ hκ₂ μ hμ ↦ ?_⟩
  · exact h 0 ⟨le_rfl, Real.two_pi_pos.le⟩ κ₂ hκ₂ μ
      ((spectrum_fourierAmpMatrix2D_sigma1_zero ξ gL gR σ₂ 0 κ₂).symm ▸ hμ)
  · exact h κ₂ hκ₂ μ ((spectrum_fourierAmpMatrix2D_sigma1_zero ξ gL gR σ₂ _ κ₂) ▸ hμ)

end Amplification2D

/-! ### 5. Exact 2D CFL Domain at `N = 0` and Concrete `N = 1` Witness -/

section ConcreteCFL2D

private lemma mem_spectrum_fin_one_iff_2d {M : Matrix (Fin 1) (Fin 1) ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ M ↔ μ = M 0 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_unique]
  simp [Algebra.algebraMap_eq_smul_one, sub_eq_zero]

/-- Explicit `(0, 0)` entry of `fourierAmpMatrix2D` at degree `N = 0` (Gauss–Legendre + Radau):
$1 - \sigma_1 (1 - e^{-i\kappa_1}) - \sigma_2 (1 - e^{-i\kappa_2})$. -/
theorem fourierAmpMatrix2D_gl0_radau_apply (σ₁ σ₂ κ₁ κ₂ : ℝ) :
    fourierAmpMatrix2D (Quadrature.gaussLegendreUnitNodes 0) (radauLeftPoly 0) (radauRightPoly 0)
        σ₁ σ₂ κ₁ κ₂ 0 0 =
      1 - (σ₁ : ℂ) * (1 - Complex.exp (-Complex.I * (κ₁ : ℂ))) -
        (σ₂ : ℂ) * (1 - Complex.exp (-Complex.I * (κ₂ : ℂ))) := by
  let ξ := Quadrature.gaussLegendreUnitNodes 0
  let gL := radauLeftPoly 0
  have hT : lw2DTimeAvgMat ξ σ₁ σ₂ = 1 := lw2DTimeAvgMat_zero_deg ξ σ₁ σ₂
  have hVL : vandermondeLeft ξ = fun _ ↦ 1 := by ext j; fin_cases j; simp [Lagrange.basis]
  have hVR : vandermondeRight ξ = fun _ ↦ 1 := by ext j; fin_cases j; simp [Lagrange.basis]
  have hD : Lagrange.derivMatrix ξ = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [Lagrange.basis]
  have hbL : corrDerivVec ξ gL = fun _ ↦ -1 := by
    have hg : gL = 1 - Polynomial.X :=
      Polynomial.funext fun t ↦ by simp [gL, radauLeftPoly_eval]; ring
    ext i; simp [corrDerivVec_apply, hg]
  rw [fourierAmpMatrix2D_def, lw2DMatCenter_eq_upwind, lw2DMatLeft_def, lw2DMatBottom_def, hT]
  simp [ξ, gL, hD, hbL, hVL, hVR, renumLeft_def, renumRight_def, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply]
  ring

private lemma exp_neg_I_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- **Exact 2D Fourier stability domain at `N = 0` (Gauss–Legendre + Radau)**:
`IsFourierStable2D` holds if and only if `0 ≤ σ₁`, `0 ≤ σ₂`, and `σ₁ + σ₂ ≤ 1`. -/
theorem isFourierStable2D_gl0_radau_iff (σ₁ σ₂ : ℝ) :
    IsFourierStable2D (Quadrature.gaussLegendreUnitNodes 0) (radauLeftPoly 0) (radauRightPoly 0)
        σ₁ σ₂ ↔
      0 ≤ σ₁ ∧ 0 ≤ σ₂ ∧ σ₁ + σ₂ ≤ 1 := by
  let ξ := Quadrature.gaussLegendreUnitNodes 0
  let gL := radauLeftPoly 0; let gR := radauRightPoly 0
  constructor
  · intro hstab
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
    have hpi_mem : Real.pi ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have heval (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
        (h₂ : κ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
        ‖fourierAmpMatrix2D ξ gL gR σ₁ σ₂ κ₁ κ₂ 0 0‖ ≤ 1 :=
      hstab κ₁ h₁ κ₂ h₂ _ (mem_spectrum_fin_one_iff_2d.mpr rfl)
    have h1 := heval Real.pi 0 hpi_mem h0_mem
    have h2 := heval 0 Real.pi h0_mem hpi_mem
    have h3 := heval Real.pi Real.pi hpi_mem hpi_mem
    rw [fourierAmpMatrix2D_gl0_radau_apply, exp_neg_I_pi, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, mul_zero, sub_zero,
      show (1 : ℂ) - (σ₁ : ℂ) * (1 - -1) = ((1 - 2 * σ₁ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
    rw [fourierAmpMatrix2D_gl0_radau_apply, exp_neg_I_pi, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, mul_zero, sub_zero,
      show (1 : ℂ) - (σ₂ : ℂ) * (1 - -1) = ((1 - 2 * σ₂ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
    rw [fourierAmpMatrix2D_gl0_radau_apply, exp_neg_I_pi,
      show (1 : ℂ) - (σ₁ : ℂ) * (1 - -1) - (σ₂ : ℂ) * (1 - -1) =
        ((1 - 2 * (σ₁ + σ₂) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le] at h3
    exact ⟨by linarith [h1.2], by linarith [h2.2], by linarith [h3.1]⟩
  · rintro ⟨hσ₁, hσ₂, hsum⟩ κ₁ _ κ₂ _ μ hμ
    rw [mem_spectrum_fin_one_iff_2d.mp hμ, fourierAmpMatrix2D_gl0_radau_apply]
    have hrew : (1 : ℂ) - (σ₁ : ℂ) * (1 - Complex.exp (-Complex.I * (κ₁ : ℂ))) -
          (σ₂ : ℂ) * (1 - Complex.exp (-Complex.I * (κ₂ : ℂ))) =
        ((1 - σ₁ - σ₂ : ℝ) : ℂ) + (σ₁ : ℂ) * Complex.exp (-Complex.I * (κ₁ : ℂ)) +
          (σ₂ : ℂ) * Complex.exp (-Complex.I * (κ₂ : ℂ)) := by push_cast; ring
    have hnorm_exp (κ : ℝ) : ‖Complex.exp (-Complex.I * (κ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (κ : ℂ) = Complex.I * ((-κ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal]
    rw [hrew]
    calc
      ‖((1 - σ₁ - σ₂ : ℝ) : ℂ) + (σ₁ : ℂ) * Complex.exp (-Complex.I * (κ₁ : ℂ)) +
          (σ₂ : ℂ) * Complex.exp (-Complex.I * (κ₂ : ℂ))‖
        ≤ ‖((1 - σ₁ - σ₂ : ℝ) : ℂ) + (σ₁ : ℂ) * Complex.exp (-Complex.I * (κ₁ : ℂ))‖ +
            ‖(σ₂ : ℂ) * Complex.exp (-Complex.I * (κ₂ : ℂ))‖ := norm_add_le _ _
      _ ≤ ‖((1 - σ₁ - σ₂ : ℝ) : ℂ)‖ + ‖(σ₁ : ℂ) * Complex.exp (-Complex.I * (κ₁ : ℂ))‖ +
            ‖(σ₂ : ℂ) * Complex.exp (-Complex.I * (κ₂ : ℂ))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = |1 - σ₁ - σ₂| + |σ₁| + |σ₂| := by
          rw [norm_mul, norm_mul, hnorm_exp, hnorm_exp, mul_one, mul_one,
            Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = 1 := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hσ₁, abs_of_nonneg hσ₂]; ring

/-- Diagonal CFL characterization `(σ, σ)` at `N = 0` (Gauss–Legendre + Radau): stable iff
`0 ≤ σ ≤ 1 / 2`, giving diagonal CFL number `2 * (1 / 2) = 1`. -/
theorem isFourierStable2D_gl0_radau_diag_iff (σ : ℝ) :
    IsFourierStable2D (Quadrature.gaussLegendreUnitNodes 0) (radauLeftPoly 0) (radauRightPoly 0)
        σ σ ↔
      0 ≤ σ ∧ σ ≤ 1 / 2 := by
  rw [isFourierStable2D_gl0_radau_iff]
  exact ⟨fun ⟨h0, _, hsum⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, hhalf⟩ ↦ ⟨h0, h0, by linarith⟩⟩

/-- On the upwind quadrant `0 ≤ σ₁`, `0 ≤ σ₂`, `N = 0` stability coincides with the `ℓ¹` CFL bound
`|\sigma_1| + |\sigma_2| ≤ 1` (`\label{eq:2dcfldom}` with `CFL = 1`). -/
theorem isFourierStable2D_gl0_radau_l1_iff {σ₁ σ₂ : ℝ} (h₁ : 0 ≤ σ₁) (h₂ : 0 ≤ σ₂) :
    IsFourierStable2D (Quadrature.gaussLegendreUnitNodes 0) (radauLeftPoly 0) (radauRightPoly 0)
        σ₁ σ₂ ↔
      |σ₁| + |σ₂| ≤ 1 := by
  rw [isFourierStable2D_gl0_radau_iff, abs_of_nonneg h₁, abs_of_nonneg h₂]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨h₁, h₂, h⟩⟩

/-- Concrete non-vacuity witness on `2 × 2` Gauss–Legendre nodes (`N = 1`) with Radau correction:
verifies Kronecker left/right products, equivalence with `twoDimLWFRUpdateMatrix`, constant-state
preservation, zero-wavenumber unit eigenvalue, and coordinate-axis spectral decoupling. -/
theorem twoDim_fourier_gl1_radau_witness (A U_l U_e U_b : Matrix (Fin 2) (Fin 2) ℝ)
    (dx dy dt a₁ a₂ c : ℝ) :
    let ξ := Quadrature.gaussLegendreUnitNodes 1
    let gL := radauLeftPoly 1; let gR := radauRightPoly 1
    let σ₁ := a₁ * dt / dx; let σ₂ := a₂ * dt / dy
    let D := Lagrange.derivMatrix ξ
    let Uavg_l := twoDimALWTimeAvgLinear 1 D σ₁ σ₂ U_l
    let Uavg_e := twoDimALWTimeAvgLinear 1 D σ₁ σ₂ U_e
    let Uavg_b := twoDimALWTimeAvgLinear 1 D σ₁ σ₂ U_b
    let fL : Fin 2 → ℝ := fun j ↦ a₁ * (vandermondeRight ξ ⬝ᵥ fun i ↦ Uavg_l i j)
    let fR : Fin 2 → ℝ := fun j ↦ a₁ * (vandermondeRight ξ ⬝ᵥ fun i ↦ Uavg_e i j)
    let gB : Fin 2 → ℝ := fun i ↦ a₂ * (vandermondeRight ξ ⬝ᵥ fun j ↦ Uavg_b i j)
    let gT : Fin 2 → ℝ := fun i ↦ a₂ * (vandermondeRight ξ ⬝ᵥ fun j ↦ Uavg_e i j)
    renumLeft A *ᵥ renumMat U_e = renumMat (A * U_e) ∧
      renumRight A *ᵥ renumMat U_e = renumMat (U_e * A) ∧
      renumMat (twoDimLWFRUpdateMatrix ξ gL gR dx dy dt fL fR gB gT (a₁ • Uavg_e)
          (a₂ • Uavg_e) U_e) =
        lw2DMatLeft ξ gL σ₁ σ₂ *ᵥ renumMat U_l +
          lw2DMatCenter ξ gL gR σ₁ σ₂ *ᵥ renumMat U_e +
          lw2DMatBottom ξ gL σ₁ σ₂ *ᵥ renumMat U_b ∧
      (lw2DMatLeft ξ gL σ₁ σ₂ + lw2DMatCenter ξ gL gR σ₁ σ₂ + lw2DMatBottom ξ gL σ₁ σ₂) *ᵥ
          (fun _ ↦ c) = (fun _ ↦ c) ∧
      (1 : ℂ) ∈ spectrum ℂ (fourierAmpMatrix2D ξ gL gR σ₁ σ₂ 0 0) ∧
      spectrum ℂ (fourierAmpMatrix2D ξ gL gR σ₁ 0 0 0) =
        spectrum ℂ (lw2DAxisAmpMatrix ξ gL σ₁ 0) := by
  have hξ : Function.Injective (Quadrature.gaussLegendreUnitNodes 1) :=
    Quadrature.injective_gaussLegendreUnitNodes 1
  exact ⟨renumLeft_mulVec A U_e, renumRight_mulVec A U_e,
    renumMat_twoDimLWFRUpdateMatrix_upwind_eq _ _ _ dx dy dt a₁ a₂ U_l U_e U_b,
    lw2DMat_sum_mulVec_const hξ _ _ _ _ c,
    one_mem_spectrum_fourierAmpMatrix2D_zero hξ _ _ _ _,
    spectrum_fourierAmpMatrix2D_sigma2_zero _ _ _ _ 0 0⟩

end ConcreteCFL2D

end Papers.arxiv_2207_02954
