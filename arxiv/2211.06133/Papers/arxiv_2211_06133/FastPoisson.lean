module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Local-basis Difference
   Potentials Method for elliptic PDEs in complex geometry", arXiv:2211.06133 (v1),
   https://arxiv.org/abs/2211.06133, DOI: https://doi.org/10.1016/j.jcp.2023.112246. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian

import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Fast Poisson Solvers and Uniform `ℓ^∞` Stability for O2 and O4 Operators

Section 2.3 (Fast Poisson solvers) and uniform `ℓ^∞` inverse stability bounds for `O2` and `O4`
centered finite-difference Poisson and modified-Helmholtz operators (`\Delta_h u - \sigma u`) from
Qing Xia, *Local-basis Difference Potentials Method for elliptic PDEs in complex geometry*
(`arXiv:2211.06133v1`, `schemes.tex`), proved under standard Lean axioms.

## Main declarations

* **1D O2 & DST-I**: `Papers.arxiv_2211_06133.dirichletExt`,
  `Papers.arxiv_2211_06133.k1d2h`, `Papers.arxiv_2211_06133.k1d2h_mulVec`,
  `Papers.arxiv_2211_06133.sineMat`,
  `Papers.arxiv_2211_06133.sineMat_eq_smul_dstOneMatrix`,
  `Papers.arxiv_2211_06133.sineMat_mul_self`, `Papers.arxiv_2211_06133.isUnit_sineMat`,
  `Papers.arxiv_2211_06133.sineMat_inv`, `Papers.arxiv_2211_06133.eig2h`,
  `Papers.arxiv_2211_06133.eig2h_eq_neg_poissonTridiagEig`,
  `Papers.arxiv_2211_06133.eig2h_neg`,
  `Papers.arxiv_2211_06133.k1d2h_eq_sineMat_inv_mul_diagonal_mul_sineMat`,
  `Papers.arxiv_2211_06133.fst1d2hSolve`,
  `Papers.arxiv_2211_06133.k1d2h_mulVec_fst1d2hSolve`,
  `Papers.arxiv_2211_06133.eq_fst1d2hSolve_of_k1d2h_mulVec`,
  `Papers.arxiv_2211_06133.existsUnique_k1d2h_mulVec`.
* **2D/3D O2 & Algorithm 2**: `Papers.arxiv_2211_06133.k2d2h`,
  `Papers.arxiv_2211_06133.k2d2h_eq_sine_diag`, `Papers.arxiv_2211_06133.fst2d2hSolve`,
  `Papers.arxiv_2211_06133.k2d2h_mulVec_fst2d2hSolve`, `Papers.arxiv_2211_06133.k3d2h`,
  `Papers.arxiv_2211_06133.k3d2h_eq_sine_diag`, `Papers.arxiv_2211_06133.fst3d2hSolve`,
  `Papers.arxiv_2211_06133.k3d2h_mulVec_fst3d2hSolve`.
* **1D/2D O4 antisymmetric+Dirichlet**: `Papers.arxiv_2211_06133.antisymDirichletExt`,
  `Papers.arxiv_2211_06133.k1d4h`, `Papers.arxiv_2211_06133.k1d4h_eq_sub_sq`,
  `Papers.arxiv_2211_06133.k1d4h_mulVec_antisym`, `Papers.arxiv_2211_06133.eig4h`,
  `Papers.arxiv_2211_06133.eig4h_eq_eig2h`, `Papers.arxiv_2211_06133.eig4h_neg`,
  `Papers.arxiv_2211_06133.k1d4h_mul_sineMat`,
  `Papers.arxiv_2211_06133.k1d4h_eq_sineMat_inv_mul_diagonal_mul_sineMat`,
  `Papers.arxiv_2211_06133.fst1d4hSolve`,
  `Papers.arxiv_2211_06133.k1d4h_mulVec_fst1d4hSolve`, `Papers.arxiv_2211_06133.k2d4h`,
  `Papers.arxiv_2211_06133.k2d4h_eq_sine_diag`, `Papers.arxiv_2211_06133.fst2d4hSolve`,
  `Papers.arxiv_2211_06133.k2d4h_mulVec_fst2d4hSolve`.
* **Positivity & uniform `ℓ^∞` stability**: `Papers.arxiv_2211_06133.l1d2h`,
  `Papers.arxiv_2211_06133.l2d2h`, `Papers.arxiv_2211_06133.l1d4h`,
  `Papers.arxiv_2211_06133.l2d4h`, `Papers.arxiv_2211_06133.posDef_neg_l1d2h`,
  `Papers.arxiv_2211_06133.posDef_neg_l2d2h`,
  `Papers.arxiv_2211_06133.posDef_neg_l1d4h`,
  `Papers.arxiv_2211_06133.posDef_neg_l2d4h`, `Papers.arxiv_2211_06133.isUnit_l1d2h`,
  `Papers.arxiv_2211_06133.isUnit_l2d2h`, `Papers.arxiv_2211_06133.isUnit_l1d4h`,
  `Papers.arxiv_2211_06133.isUnit_l2d4h`, `Papers.arxiv_2211_06133.quadBarrier`,
  `Papers.arxiv_2211_06133.l1d2h_linf_bound`, `Papers.arxiv_2211_06133.l2d2h_linf_bound`,
  `Papers.arxiv_2211_06133.l1d4h_linf_bound`.

## Source correspondence & errata

* `schemes.tex` Section 2.3 (lines 1074–1180) and `theory.tex` Section 3 (`arXiv:2211.06133v1`).
  Typographical notes: `schemes.tex:1122` prints `\Lambda^{(2h)} \otimes I \otimes S` for
  `\Lambda^{(2h)} \otimes I \otimes I`, and line `1147` prints lowercase `\lambda^{(2h)}_{jj}`.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_06133

/-! ### 1. 1D Second-Order Matrix, Sine Transform, and DST-I Diagonalization -/

section O2OneDim

/-- Homogeneous zero-Dirichlet extension of `u : Fin N → ℝ` to `ℤ` (`0` outside `[0, N)`). -/
def dirichletExt {N : ℕ} (u : Fin N → ℝ) (k : ℤ) : ℝ :=
  if hk : 0 ≤ k ∧ k < N then u ⟨k.toNat, by omega⟩ else 0
theorem dirichletExt_def {N : ℕ} (u : Fin N → ℝ) (k : ℤ) :
    dirichletExt u k = if hk : 0 ≤ k ∧ k < N then u ⟨k.toNat, by omega⟩ else 0 := rfl
@[simp, grind =] theorem dirichletExt_cast {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    dirichletExt u (j.1 : ℤ) = u j := by
  rw [dirichletExt_def, dite_eq_left ⟨Int.natCast_nonneg j.1, Int.ofNat_lt.mpr j.isLt⟩]; congr 1
@[simp] theorem dirichletExt_neg_one {N : ℕ} (u : Fin N → ℝ) : dirichletExt u (-1) = 0 :=
  dite_eq_right (by omega)
@[simp] theorem dirichletExt_length {N : ℕ} (u : Fin N → ℝ) : dirichletExt u (N : ℤ) = 0 :=
  dite_eq_right (by omega)
private lemma dirichletExt_pred {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    dirichletExt u ((j.1 : ℤ) - 1) = if h : 0 < j.1 then u ⟨j.1 - 1, by omega⟩ else 0 := by
  rw [dirichletExt_def]; split_ifs <;> first | omega | rfl | (congr 1; ext; simp)
private lemma dirichletExt_succ {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    dirichletExt u ((j.1 : ℤ) + 1) = if h : j.1 + 1 < N then u ⟨j.1 + 1, h⟩ else 0 := by
  rw [dirichletExt_def]; split_ifs <;> first | omega | rfl
private lemma abs_dirichletExt_le {N : ℕ} (u : Fin N → ℝ) {M : ℝ}
    (hM : ∀ j : Fin N, |u j| ≤ M) (hM0 : 0 ≤ M) (k : ℤ) : |dirichletExt u k| ≤ M := by
  rw [dirichletExt_def]; split_ifs <;> [exact hM _; simpa using hM0]

/-- Unscaled 1D second-order Dirichlet Laplacian matrix `K_{1d,2h} = -Matrix.poissonTridiag N`. -/
def k1d2h (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := -Matrix.poissonTridiag N
theorem k1d2h_def (N : ℕ) : k1d2h N = -Matrix.poissonTridiag N := rfl
@[simp, grind =] theorem k1d2h_apply (N : ℕ) (i j : Fin N) : k1d2h N i j =
    if i.1 = j.1 then -2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by
  rw [k1d2h_def, Matrix.neg_apply, Matrix.poissonTridiag_apply]; split_ifs <;> norm_num
/-- `Papers.arxiv_2211_06133.k1d2h N` is symmetric. -/
theorem isSymm_k1d2h (N : ℕ) : (k1d2h N).IsSymm := by
  rw [k1d2h_def, Matrix.IsSymm, Matrix.transpose_neg, (Matrix.isSymm_poissonTridiag N).eq]

private lemma sum_fin_eq_val (N m : ℕ) (hm : m < N) (g : Fin N → ℝ) :
    (∑ k : Fin N, if k.1 = m then g k else 0) = g ⟨m, hm⟩ := by
  simp_rw [show ∀ k : Fin N, (k.1 = m ↔ k = ⟨m, hm⟩) from fun k ↦ by simp [Fin.ext_iff]]; simp

/-- Action `(k1d2h N *ᵥ u) j` equals `u_{j-1} - 2 u_j + u_{j+1}` with zero Dirichlet BC. -/
theorem k1d2h_mulVec (N : ℕ) (u : Fin N → ℝ) (j : Fin N) : (k1d2h N *ᵥ u) j =
    dirichletExt u ((j.1 : ℤ) - 1) - 2 * u j + dirichletExt u ((j.1 : ℤ) + 1) := by
  simp only [Matrix.mulVec, dotProduct]; rw [dirichletExt_pred, dirichletExt_succ]
  simp_rw [show ∀ k : Fin N, k1d2h N j k * u k = (if k.1 = j.1 then -2 * u k else 0) +
      (if 0 < j.1 ∧ k.1 = j.1 - 1 then u k else 0) + (if k.1 = j.1 + 1 then u k else 0) from
    fun k ↦ by rw [k1d2h_apply]; split_ifs <;> first | omega | ring, Finset.sum_add_distrib]
  rw [show (∑ k : Fin N, if k.1 = j.1 then -2 * u k else 0) = -2 * u j by
      simpa using sum_fin_eq_val N j.1 j.isLt (fun k ↦ -2 * u k),
    show (∑ k : Fin N, if 0 < j.1 ∧ k.1 = j.1 - 1 then u k else 0) =
      if h : 0 < j.1 then u ⟨j.1 - 1, by omega⟩ else 0 by
        by_cases hj : 0 < j.1
        · rw [dite_eq_left hj]; simpa [hj] using sum_fin_eq_val N (j.1 - 1) (by omega) u
        · rw [dite_eq_right hj]; simp [hj],
    show (∑ k : Fin N, if k.1 = j.1 + 1 then u k else 0) =
      if h : j.1 + 1 < N then u ⟨j.1 + 1, h⟩ else 0 by
        by_cases hj : j.1 + 1 < N
        · rw [dite_eq_left hj]; exact sum_fin_eq_val N (j.1 + 1) hj u
        · rw [dite_eq_right hj]; simp [show ∀ k : Fin N, k.1 ≠ j.1 + 1 from fun k ↦ by omega]]
  ring

/-- Unnormalized symmetric discrete sine matrix `S_{jk} = sin((j + 1)(k + 1) π / (N + 1))`. -/
noncomputable def sineMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1))
theorem sineMat_def (N : ℕ) : sineMat N = Matrix.of fun j k ↦
    Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) := rfl
@[simp, grind =] theorem sineMat_apply (N : ℕ) (j k : Fin N) :
    sineMat N j k = Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) := rfl
/-- `Papers.arxiv_2211_06133.sineMat N` is symmetric. -/
theorem isSymm_sineMat (N : ℕ) : (sineMat N).IsSymm :=
  Matrix.IsSymm.ext fun j k ↦ by simp only [sineMat_apply, mul_comm (k.1 + 1 : ℝ)]
/-- Relation `S = √((N + 1) / 2) • Q_N` with `Matrix.dstOneMatrix`. -/
theorem sineMat_eq_smul_dstOneMatrix (N : ℕ) :
    sineMat N = Real.sqrt (((N : ℝ) + 1) / 2) • Matrix.dstOneMatrix N := by
  ext j k; rw [sineMat_apply, Matrix.smul_apply, smul_eq_mul, Matrix.dstOneMatrix_apply,
    Matrix.discreteSineMode_apply, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [show (((N : ℝ) + 1) / 2) * (2 / ((N : ℝ) + 1)) = 1 by field_simp, Real.sqrt_one, one_mul]
  congr 2; push_cast; ring
/-- Involution scaling `S * S = ((N + 1) / 2) • 1`. -/
theorem sineMat_mul_self (N : ℕ) :
    sineMat N * sineMat N = (((N : ℝ) + 1) / 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [sineMat_eq_smul_dstOneMatrix, smul_mul_assoc, mul_smul_comm, smul_smul,
    Matrix.dstOneMatrix_mul_self, Real.mul_self_sqrt (by positivity)]
/-- `Papers.arxiv_2211_06133.sineMat N` is invertible for every `N : ℕ`. -/
theorem isUnit_sineMat (N : ℕ) : IsUnit (sineMat N) := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have hc : (2 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) / 2) = 1 := by field_simp
  exact ⟨⟨sineMat N, (2 / ((N : ℝ) + 1)) • sineMat N,
    by rw [mul_smul_comm, sineMat_mul_self, smul_smul, hc, one_smul],
    by rw [smul_mul_assoc, sineMat_mul_self, smul_smul, hc, one_smul]⟩, rfl⟩
/-- Explicit inverse `S⁻¹ = (2 / (N + 1)) • S`. -/
@[simp] theorem sineMat_inv (N : ℕ) : (sineMat N)⁻¹ = (2 / ((N : ℝ) + 1)) • sineMat N := by
  refine Matrix.inv_eq_right_inv ?_; have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_smul_comm, sineMat_mul_self, smul_smul,
    show (2 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) / 2) = 1 by field_simp, one_smul]

/-- Eigenvalues `Λ^{(2h)}_{jj} = 2 * (cos((j + 1) π / (N + 1)) - 1)` of `k1d2h N`. -/
noncomputable def eig2h (N : ℕ) (j : Fin N) : ℝ :=
  2 * (Real.cos (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) - 1)
theorem eig2h_def (N : ℕ) (j : Fin N) :
    eig2h N j = 2 * (Real.cos (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) - 1) := rfl
/-- `Papers.arxiv_2211_06133.eig2h` is the negation of `Matrix.poissonTridiagEig`. -/
theorem eig2h_eq_neg_poissonTridiagEig (N : ℕ) (j : Fin N) :
    eig2h N j = -Matrix.poissonTridiagEig N j := by
  rw [eig2h_def, Matrix.poissonTridiagEig_eq_two_sub_two_cos]; ring
/-- Every eigenvalue `eig2h N j` is strictly negative. -/
theorem eig2h_neg (N : ℕ) (j : Fin N) : eig2h N j < 0 := by
  rw [eig2h_eq_neg_poissonTridiagEig]; exact neg_lt_zero.mpr (Matrix.poissonTridiagEig_pos N j)
/-- Exact DST-I diagonalization `K_{1d,2h} = S⁻¹ Λ^{(2h)} S`. -/
theorem k1d2h_eq_sineMat_inv_mul_diagonal_mul_sineMat (N : ℕ) :
    k1d2h N = (sineMat N)⁻¹ * Matrix.diagonal (eig2h N) * sineMat N := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have hdiag : Matrix.diagonal (eig2h N) = -Matrix.diagonal (Matrix.poissonTridiagEig N) := by
    ext i j; by_cases hij : i = j <;> simp [hij, eig2h_eq_neg_poissonTridiagEig]
  rw [k1d2h_def, Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal, sineMat_inv,
    sineMat_eq_smul_dstOneMatrix, hdiag]
  simp only [Matrix.neg_mul, Matrix.mul_neg, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show Real.sqrt (((N : ℝ) + 1) / 2) * (2 / ((N : ℝ) + 1) *
      Real.sqrt (((N : ℝ) + 1) / 2)) = 1 by
    rw [mul_left_comm, Real.mul_self_sqrt (by positivity)]; field_simp, one_smul]
private lemma mul_sineMat_of_diag {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    (hA : A = (sineMat N)⁻¹ * Matrix.diagonal μ * sineMat N) :
    A * sineMat N = sineMat N * Matrix.diagonal μ := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [hA, Matrix.mul_assoc, sineMat_mul_self, sineMat_inv, mul_smul_comm, Matrix.mul_one,
    smul_mul_assoc, smul_smul, show ((N : ℝ) + 1) / 2 * (2 / ((N : ℝ) + 1)) = 1 by field_simp,
    one_smul]
/-- Eigenvector identity `K_{1d,2h} S = S Λ^{(2h)}`. -/
theorem k1d2h_mul_sineMat (N : ℕ) :
    k1d2h N * sineMat N = sineMat N * Matrix.diagonal (eig2h N) :=
  mul_sineMat_of_diag (k1d2h_eq_sineMat_inv_mul_diagonal_mul_sineMat N)

private lemma sine_diag_solve_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A S : Matrix ι ι ℝ} {c : ℝ} {μ : ι → ℝ} (hA : A = c • (S * Matrix.diagonal μ * S))
    (hS : S * (c • S) = 1) (hμ : ∀ j, μ j ≠ 0) (f : ι → ℝ) :
    let u := S *ᵥ fun j ↦ c * (S *ᵥ f) j / μ j; A *ᵥ u = f ∧ ∀ v, A *ᵥ v = f → v = u := by
  intro u
  have hS' : (c • S) * S = 1 := by rw [smul_mul_assoc, ← mul_smul_comm, hS]
  have hA' : A = (c • S) * Matrix.diagonal μ * S := by rw [hA, ← smul_mul_assoc, ← smul_mul_assoc]
  let g : ι → ℝ := fun j ↦ (S *ᵥ f) j / μ j
  have hu : u = (c • S) *ᵥ g := by
    dsimp only [u]; rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul]; congr 1; ext j
    simp only [Pi.smul_apply, smul_eq_mul, g]; ring
  refine ⟨?_, fun v hv ↦ ?_⟩
  · have hdiag : Matrix.diagonal μ *ᵥ g = S *ᵥ f := by
      ext j; rw [Matrix.mulVec_diagonal, mul_div_cancel₀ _ (hμ j)]
    rw [hA', hu, ← Matrix.mulVec_mulVec ((c • S) *ᵥ g) ((c • S) * Matrix.diagonal μ) S,
      Matrix.mulVec_mulVec g S (c • S), hS, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec g (c • S) (Matrix.diagonal μ), hdiag,
      Matrix.mulVec_mulVec f (c • S) S, hS', Matrix.one_mulVec]
  · have hSv : Matrix.diagonal μ *ᵥ (S *ᵥ v) = S *ᵥ f := by
      calc Matrix.diagonal μ *ᵥ (S *ᵥ v)
          = (S * (c • S)) *ᵥ (Matrix.diagonal μ *ᵥ (S *ᵥ v)) := by rw [hS, Matrix.one_mulVec]
        _ = S *ᵥ ((c • S) *ᵥ (Matrix.diagonal μ *ᵥ (S *ᵥ v))) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = S *ᵥ (A *ᵥ v) := by
            rw [hA', ← Matrix.mulVec_mulVec v ((c • S) * Matrix.diagonal μ) S,
              ← Matrix.mulVec_mulVec (S *ᵥ v) (c • S) (Matrix.diagonal μ)]
        _ = S *ᵥ f := congrArg (S *ᵥ ·) hv
    have hdiv : S *ᵥ v = g := by
      ext j; have hj := congr_fun hSv j; rw [Matrix.mulVec_diagonal] at hj
      exact (eq_div_iff (hμ j)).mpr (by linarith)
    rw [← Matrix.one_mulVec v, ← hS', ← Matrix.mulVec_mulVec v (c • S) S, hdiv, ← hu]

private lemma isUnit_of_sine_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A S : Matrix ι ι ℝ} {c : ℝ} {μ : ι → ℝ} (hA : A = c • (S * Matrix.diagonal μ * S))
    (hS : S * (c • S) = 1) (hμ : ∀ j, μ j ≠ 0) : IsUnit A := by
  have hS' : (c • S) * S = 1 := by rw [smul_mul_assoc, ← mul_smul_comm, hS]
  have h1 : IsUnit S := ⟨⟨S, c • S, hS, hS'⟩, rfl⟩
  have h2 : IsUnit (c • S) := ⟨⟨c • S, S, hS', hS⟩, rfl⟩
  have h3 : IsUnit (Matrix.diagonal μ) := ⟨⟨Matrix.diagonal μ, Matrix.diagonal (fun j ↦ (μ j)⁻¹),
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
       · subst hij; simp [hμ]
       · simp [hij],
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
       · subst hij; simp [hμ]
       · simp [hij]⟩, rfl⟩
  rw [hA, ← smul_mul_assoc, ← smul_mul_assoc]; exact (h2.mul h3).mul h1

/-- Algorithm 2 in 1D for `K_{1d,2h} u = f`. -/
noncomputable def fst1d2hSolve (N : ℕ) (f : Fin N → ℝ) : Fin N → ℝ :=
  sineMat N *ᵥ fun j : Fin N ↦ (2 / ((N : ℝ) + 1)) * (sineMat N *ᵥ f) j / eig2h N j
theorem fst1d2hSolve_def (N : ℕ) (f : Fin N → ℝ) : fst1d2hSolve N f =
    sineMat N *ᵥ fun j : Fin N ↦ (2 / ((N : ℝ) + 1)) * (sineMat N *ᵥ f) j / eig2h N j := rfl
private lemma k1d2h_eq_smul_sine_diag (N : ℕ) :
    k1d2h N = (2 / ((N : ℝ) + 1)) • (sineMat N * Matrix.diagonal (eig2h N) * sineMat N) := by
  rw [k1d2h_eq_sineMat_inv_mul_diagonal_mul_sineMat, sineMat_inv, smul_mul_assoc, smul_mul_assoc]
private lemma sineMat_mul_inv_smul (N : ℕ) :
    sineMat N * ((2 / ((N : ℝ) + 1)) • sineMat N) = 1 := by
  rw [← sineMat_inv]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sineMat N))
/-- `Papers.arxiv_2211_06133.k1d2h N` is invertible for every `N : ℕ`. -/
theorem isUnit_k1d2h (N : ℕ) : IsUnit (k1d2h N) :=
  isUnit_of_sine_diag (k1d2h_eq_smul_sine_diag N) (sineMat_mul_inv_smul N)
    fun j ↦ (eig2h_neg N j).ne
/-- Correctness of 1D Algorithm 2: `K_{1d,2h} *ᵥ fst1d2hSolve N f = f`. -/
theorem k1d2h_mulVec_fst1d2hSolve (N : ℕ) (f : Fin N → ℝ) : k1d2h N *ᵥ fst1d2hSolve N f = f :=
  (sine_diag_solve_spec (k1d2h_eq_smul_sine_diag N) (sineMat_mul_inv_smul N)
    (fun j ↦ (eig2h_neg N j).ne) f).1
/-- Uniqueness of the 1D `K_{1d,2h}` solution. -/
theorem eq_fst1d2hSolve_of_k1d2h_mulVec {N : ℕ} {u f : Fin N → ℝ} (h : k1d2h N *ᵥ u = f) :
    u = fst1d2hSolve N f :=
  (sine_diag_solve_spec (k1d2h_eq_smul_sine_diag N) (sineMat_mul_inv_smul N)
    (fun j ↦ (eig2h_neg N j).ne) f).2 u h
/-- Existence and uniqueness for `K_{1d,2h} *ᵥ u = f`. -/
theorem existsUnique_k1d2h_mulVec (N : ℕ) (f : Fin N → ℝ) : ∃! u : Fin N → ℝ, k1d2h N *ᵥ u = f :=
  ⟨fst1d2hSolve N f, k1d2h_mulVec_fst1d2hSolve N f, fun _ hu ↦ eq_fst1d2hSolve_of_k1d2h_mulVec hu⟩

end O2OneDim

/-! ### 2. 2D and 3D O2 Kronecker Diagonalization and Algorithm 2 -/

section O2HigherDim

private lemma kroneckerSum_eq_sine_diag {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ}
    (hA : A = (sineMat N)⁻¹ * Matrix.diagonal μ * sineMat N) :
    A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) + (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A =
      (2 / ((N : ℝ) + 1)) ^ 2 • ((sineMat N ⊗ₖ sineMat N) *
        Matrix.diagonal (fun jk : Fin N × Fin N ↦ μ jk.1 + μ jk.2) *
        (sineMat N ⊗ₖ sineMat N)) := by
  have hSdet : IsUnit (sineMat N).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sineMat N)
  have hI : (1 : Matrix (Fin N) (Fin N) ℝ) = (sineMat N)⁻¹ * 1 * sineMat N := by
    rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hSdet]
  have hL : A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) = ((sineMat N)⁻¹ ⊗ₖ (sineMat N)⁻¹) *
      (Matrix.diagonal μ ⊗ₖ 1) * (sineMat N ⊗ₖ sineMat N) := by
    conv_lhs => rw [hA, hI]; simp only [Matrix.mul_kronecker_mul]
  have hR : (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A = ((sineMat N)⁻¹ ⊗ₖ (sineMat N)⁻¹) *
      (1 ⊗ₖ Matrix.diagonal μ) * (sineMat N ⊗ₖ sineMat N) := by
    conv_lhs => rw [hI, hA]; simp only [Matrix.mul_kronecker_mul]
  have hD : Matrix.diagonal μ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Matrix.diagonal μ =
      Matrix.diagonal (fun jk : Fin N × Fin N ↦ μ jk.1 + μ jk.2) := by
    rw [← Matrix.diagonal_one (n := Fin N) (α := ℝ), Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_kronecker_diagonal, ← Matrix.diagonal_add]; simp only [one_mul, mul_one]
  rw [hL, hR, ← Matrix.add_mul, ← Matrix.mul_add, hD, sineMat_inv, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    smul_smul, ← sq]
private lemma sineMat2_mul_inv_smul (N : ℕ) :
    (sineMat N ⊗ₖ sineMat N) * ((2 / ((N : ℝ) + 1)) ^ 2 • (sineMat N ⊗ₖ sineMat N)) = 1 := by
  rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, sineMat_mul_self, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, smul_smul]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [show (2 / ((N : ℝ) + 1)) ^ 2 * (((N : ℝ) + 1) / 2) * (((N : ℝ) + 1) / 2) = 1 by
    field_simp, one_smul]

/-- Unscaled 2D O2 Dirichlet Laplacian `K_{2d,2h} = K_{1d,2h} \otimes I + I \otimes K_{1d,2h}`. -/
def k2d2h (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ := k1d2h N ⊗ₖ 1 + 1 ⊗ₖ k1d2h N
theorem k2d2h_def (N : ℕ) : k2d2h N = k1d2h N ⊗ₖ 1 + 1 ⊗ₖ k1d2h N := rfl
@[simp, grind =] theorem k2d2h_apply (N : ℕ) (i j : Fin N × Fin N) : k2d2h N i j =
    (if i.2 = j.2 then k1d2h N i.1 j.1 else 0) + (if i.1 = j.1 then k1d2h N i.2 j.2 else 0) := by
  rw [k2d2h_def, ← Matrix.kroneckerSum_def, Matrix.kroneckerSum_apply]
/-- `Papers.arxiv_2211_06133.k2d2h N` is symmetric. -/
theorem isSymm_k2d2h (N : ℕ) : (k2d2h N).IsSymm := by
  rw [k2d2h_def, ← Matrix.kroneckerSum_def]; exact (isSymm_k1d2h N).kroneckerSum (isSymm_k1d2h N)
/-- Exact 2D Kronecker-sine diagonalization of `Papers.arxiv_2211_06133.k2d2h`. -/
theorem k2d2h_eq_sine_diag (N : ℕ) :
    k2d2h N = (2 / ((N : ℝ) + 1)) ^ 2 • ((sineMat N ⊗ₖ sineMat N) *
      Matrix.diagonal (fun jk : Fin N × Fin N ↦ eig2h N jk.1 + eig2h N jk.2) *
      (sineMat N ⊗ₖ sineMat N)) :=
  kroneckerSum_eq_sine_diag (k1d2h_eq_sineMat_inv_mul_diagonal_mul_sineMat N)
/-- Algorithm 2 in 2D for `K_{2d,2h} u = f`. -/
noncomputable def fst2d2hSolve (N : ℕ) (f : Fin N × Fin N → ℝ) : Fin N × Fin N → ℝ :=
  (sineMat N ⊗ₖ sineMat N) *ᵥ fun jk : Fin N × Fin N ↦
    (2 / ((N : ℝ) + 1)) ^ 2 * ((sineMat N ⊗ₖ sineMat N) *ᵥ f) jk / (eig2h N jk.1 + eig2h N jk.2)
theorem fst2d2hSolve_def (N : ℕ) (f : Fin N × Fin N → ℝ) : fst2d2hSolve N f =
    (sineMat N ⊗ₖ sineMat N) *ᵥ fun jk : Fin N × Fin N ↦ (2 / ((N : ℝ) + 1)) ^ 2 *
      ((sineMat N ⊗ₖ sineMat N) *ᵥ f) jk / (eig2h N jk.1 + eig2h N jk.2) := rfl
/-- `Papers.arxiv_2211_06133.k2d2h N` is invertible for every `N : ℕ`. -/
theorem isUnit_k2d2h (N : ℕ) : IsUnit (k2d2h N) :=
  isUnit_of_sine_diag (k2d2h_eq_sine_diag N) (sineMat2_mul_inv_smul N)
    fun jk ↦ (add_neg (eig2h_neg N jk.1) (eig2h_neg N jk.2)).ne
/-- Correctness of 2D Algorithm 2: `K_{2d,2h} *ᵥ fst2d2hSolve N f = f`. -/
theorem k2d2h_mulVec_fst2d2hSolve (N : ℕ) (f : Fin N × Fin N → ℝ) :
    k2d2h N *ᵥ fst2d2hSolve N f = f :=
  (sine_diag_solve_spec (k2d2h_eq_sine_diag N) (sineMat2_mul_inv_smul N)
    (fun jk ↦ (add_neg (eig2h_neg N jk.1) (eig2h_neg N jk.2)).ne) f).1
/-- Uniqueness of the 2D `K_{2d,2h}` solution. -/
theorem eq_fst2d2hSolve_of_k2d2h_mulVec {N : ℕ} {u f : Fin N × Fin N → ℝ}
    (h : k2d2h N *ᵥ u = f) : u = fst2d2hSolve N f :=
  (sine_diag_solve_spec (k2d2h_eq_sine_diag N) (sineMat2_mul_inv_smul N)
    (fun jk ↦ (add_neg (eig2h_neg N jk.1) (eig2h_neg N jk.2)).ne) f).2 u h

/-- Unscaled 3D O2 Dirichlet Laplacian `K_{3d,2h}` on `Fin N × Fin N × Fin N`. -/
def k3d2h (N : ℕ) : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℝ :=
  k1d2h N ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ 1) +
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (k1d2h N ⊗ₖ 1) +
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 ⊗ₖ k1d2h N)
theorem k3d2h_def (N : ℕ) : k3d2h N = k1d2h N ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ 1) +
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (k1d2h N ⊗ₖ 1) +
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (1 ⊗ₖ k1d2h N) := rfl
/-- `Papers.arxiv_2211_06133.k3d2h N` coincides with
`Matrix.kroneckerSum (k1d2h N) (k2d2h N)`. -/
theorem k3d2h_eq_kroneckerSum (N : ℕ) : k3d2h N = Matrix.kroneckerSum (k1d2h N) (k2d2h N) := by
  rw [k3d2h_def, Matrix.kroneckerSum_def, k2d2h_def, Matrix.kronecker_add,
    Matrix.one_kronecker_one, add_assoc]
@[simp, grind =] theorem k3d2h_apply (N : ℕ) (i j : Fin N × Fin N × Fin N) :
    k3d2h N i j = (if i.2 = j.2 then k1d2h N i.1 j.1 else 0) +
      (if i.1 = j.1 then k2d2h N i.2 j.2 else 0) := by
  rw [k3d2h_eq_kroneckerSum, Matrix.kroneckerSum_apply]
/-- `Papers.arxiv_2211_06133.k3d2h N` is symmetric. -/
theorem isSymm_k3d2h (N : ℕ) : (k3d2h N).IsSymm := by
  rw [k3d2h_eq_kroneckerSum]; exact (isSymm_k1d2h N).kroneckerSum (isSymm_k2d2h N)
private lemma sineMat3_mul_inv_smul (N : ℕ) :
    (sineMat N ⊗ₖ (sineMat N ⊗ₖ sineMat N)) *
      ((2 / ((N : ℝ) + 1)) ^ 3 • (sineMat N ⊗ₖ (sineMat N ⊗ₖ sineMat N))) = 1 := by
  rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, sineMat_mul_self,
    Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker,
    Matrix.one_kronecker_one, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    smul_smul, smul_smul, smul_smul]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [show (2 / ((N : ℝ) + 1)) ^ 3 * (((N : ℝ) + 1) / 2) * (((N : ℝ) + 1) / 2) *
      (((N : ℝ) + 1) / 2) = 1 by field_simp, one_smul]
/-- Exact 3D Kronecker-sine diagonalization of `Papers.arxiv_2211_06133.k3d2h`. -/
theorem k3d2h_eq_sine_diag (N : ℕ) :
    k3d2h N = (2 / ((N : ℝ) + 1)) ^ 3 • ((sineMat N ⊗ₖ (sineMat N ⊗ₖ sineMat N)) *
      Matrix.diagonal (fun jkl : Fin N × Fin N × Fin N ↦
        eig2h N jkl.1 + eig2h N jkl.2.1 + eig2h N jkl.2.2) *
      (sineMat N ⊗ₖ (sineMat N ⊗ₖ sineMat N))) := by
  let S2 := sineMat N ⊗ₖ sineMat N; let c : ℝ := 2 / ((N : ℝ) + 1)
  have hSdet : IsUnit (sineMat N).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sineMat N)
  have hI1 : (1 : Matrix (Fin N) (Fin N) ℝ) = (sineMat N)⁻¹ * 1 * sineMat N := by
    rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hSdet]
  have hI2 : (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) = (c ^ 2 • S2) * 1 * S2 := by
    rw [Matrix.mul_one, smul_mul_assoc, ← mul_smul_comm, sineMat2_mul_inv_smul]
  have hL : k1d2h N ⊗ₖ (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) =
      ((sineMat N)⁻¹ ⊗ₖ (c ^ 2 • S2)) * (Matrix.diagonal (eig2h N) ⊗ₖ 1) * (sineMat N ⊗ₖ S2) := by
    conv_lhs => rw [k1d2h_eq_sineMat_inv_mul_diagonal_mul_sineMat N, hI2]
    simp only [Matrix.mul_kronecker_mul]
  have hK2 : k2d2h N = (c ^ 2 • S2) *
      Matrix.diagonal (fun jk ↦ eig2h N jk.1 + eig2h N jk.2) * S2 := by
    rw [k2d2h_eq_sine_diag, smul_mul_assoc, smul_mul_assoc]
  have hR : (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ k2d2h N = ((sineMat N)⁻¹ ⊗ₖ (c ^ 2 • S2)) *
      (1 ⊗ₖ Matrix.diagonal (fun jk ↦ eig2h N jk.1 + eig2h N jk.2)) * (sineMat N ⊗ₖ S2) := by
    conv_lhs => rw [hI1, hK2]; simp only [Matrix.mul_kronecker_mul]
  have hD : Matrix.diagonal (eig2h N) ⊗ₖ (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) +
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ
        Matrix.diagonal (fun jk : Fin N × Fin N ↦ eig2h N jk.1 + eig2h N jk.2) =
      Matrix.diagonal (fun jkl : Fin N × Fin N × Fin N ↦
        eig2h N jkl.1 + eig2h N jkl.2.1 + eig2h N jkl.2.2) := by
    ext ⟨i1, i2, i3⟩ ⟨j1, j2, j3⟩
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> by_cases h3 : i3 = j3 <;>
      simp [h1, h2, h3, add_assoc]
  rw [k3d2h_eq_kroneckerSum, Matrix.kroneckerSum_def, hL, hR, ← Matrix.add_mul, ← Matrix.mul_add,
    hD, sineMat_inv, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, smul_mul_assoc, smul_smul, show c * c ^ 2 = c ^ 3 by ring]
/-- Algorithm 2 in 3D for `K_{3d,2h} u = f`. -/
noncomputable def fst3d2hSolve (N : ℕ) (f : Fin N × Fin N × Fin N → ℝ) :
    Fin N × Fin N × Fin N → ℝ :=
  (sineMat N ⊗ₖ (sineMat N ⊗ₖ sineMat N)) *ᵥ fun jkl : Fin N × Fin N × Fin N ↦
    (2 / ((N : ℝ) + 1)) ^ 3 * ((sineMat N ⊗ₖ (sineMat N ⊗ₖ sineMat N)) *ᵥ f) jkl /
      (eig2h N jkl.1 + eig2h N jkl.2.1 + eig2h N jkl.2.2)
theorem fst3d2hSolve_def (N : ℕ) (f : Fin N × Fin N × Fin N → ℝ) : fst3d2hSolve N f =
    (sineMat N ⊗ₖ (sineMat N ⊗ₖ sineMat N)) *ᵥ fun jkl : Fin N × Fin N × Fin N ↦
      (2 / ((N : ℝ) + 1)) ^ 3 * ((sineMat N ⊗ₖ (sineMat N ⊗ₖ sineMat N)) *ᵥ f) jkl /
        (eig2h N jkl.1 + eig2h N jkl.2.1 + eig2h N jkl.2.2) := rfl
/-- `Papers.arxiv_2211_06133.k3d2h N` is invertible for every `N : ℕ`. -/
theorem isUnit_k3d2h (N : ℕ) : IsUnit (k3d2h N) :=
  isUnit_of_sine_diag (k3d2h_eq_sine_diag N) (sineMat3_mul_inv_smul N)
    fun jkl ↦ (add_neg (add_neg (eig2h_neg N jkl.1) (eig2h_neg N jkl.2.1))
      (eig2h_neg N jkl.2.2)).ne
/-- Correctness of 3D Algorithm 2: `K_{3d,2h} *ᵥ fst3d2hSolve N f = f`. -/
theorem k3d2h_mulVec_fst3d2hSolve (N : ℕ) (f : Fin N × Fin N × Fin N → ℝ) :
    k3d2h N *ᵥ fst3d2hSolve N f = f :=
  (sine_diag_solve_spec (k3d2h_eq_sine_diag N) (sineMat3_mul_inv_smul N)
    (fun jkl ↦ (add_neg (add_neg (eig2h_neg N jkl.1)
      (eig2h_neg N jkl.2.1)) (eig2h_neg N jkl.2.2)).ne) f).1
/-- Uniqueness of the 3D `K_{3d,2h}` solution. -/
theorem eq_fst3d2hSolve_of_k3d2h_mulVec {N : ℕ} {u f : Fin N × Fin N × Fin N → ℝ}
    (h : k3d2h N *ᵥ u = f) : u = fst3d2hSolve N f :=
  (sine_diag_solve_spec (k3d2h_eq_sine_diag N) (sineMat3_mul_inv_smul N)
    (fun jkl ↦ (add_neg (add_neg (eig2h_neg N jkl.1)
      (eig2h_neg N jkl.2.1)) (eig2h_neg N jkl.2.2)).ne) f).2 u h

end O2HigherDim

/-! ### 3. 1D and 2D Fourth-Order Antisymmetric + Dirichlet Fast Poisson Operators -/

section O4Operators

/-- Antisymmetric + homogeneous Dirichlet extension of `u : Fin N → ℝ` to `ℤ`:
`u(-1) = u(N) = 0`, `u(-2) = -u(0)`, `u(N + 1) = -u(N - 1)`. -/
def antisymDirichletExt {N : ℕ} (u : Fin N → ℝ) (k : ℤ) : ℝ :=
  if hk : 0 ≤ k ∧ k < N then u ⟨k.toNat, by omega⟩
  else if k = -2 then if h : 0 < N then -u ⟨0, h⟩ else 0
  else if k = (N : ℤ) + 1 then if h : 0 < N then -u ⟨N - 1, Nat.sub_lt h one_pos⟩ else 0
  else 0
theorem antisymDirichletExt_def {N : ℕ} (u : Fin N → ℝ) (k : ℤ) : antisymDirichletExt u k =
    if hk : 0 ≤ k ∧ k < N then u ⟨k.toNat, by omega⟩
    else if k = -2 then if h : 0 < N then -u ⟨0, h⟩ else 0
    else if k = (N : ℤ) + 1 then if h : 0 < N then -u ⟨N - 1, Nat.sub_lt h one_pos⟩ else 0
    else 0 := rfl
@[simp, grind =] theorem antisymDirichletExt_cast {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    antisymDirichletExt u (j.1 : ℤ) = u j := by
  rw [antisymDirichletExt_def, dite_eq_left ⟨Int.natCast_nonneg j.1, Int.ofNat_lt.mpr j.isLt⟩]
  congr 1
@[simp] theorem antisymDirichletExt_neg_one {N : ℕ} (u : Fin N → ℝ) :
    antisymDirichletExt u (-1) = 0 := by
  rw [antisymDirichletExt_def, dite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
@[simp] theorem antisymDirichletExt_length {N : ℕ} (u : Fin N → ℝ) :
    antisymDirichletExt u (N : ℤ) = 0 := by
  rw [antisymDirichletExt_def, dite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
@[simp] theorem antisymDirichletExt_neg_two {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    antisymDirichletExt u (-2) = -u ⟨0, hN⟩ := by
  rw [antisymDirichletExt_def, dite_eq_right (by omega), ite_eq_left rfl, dite_eq_left hN]
@[simp] theorem antisymDirichletExt_length_add_one {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    antisymDirichletExt u ((N : ℤ) + 1) = -u ⟨N - 1, Nat.sub_lt hN one_pos⟩ := by
  rw [antisymDirichletExt_def, dite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl, dite_eq_left hN]
private lemma antisymDirichletExt_eq_dirichletExt {N : ℕ} (u : Fin N → ℝ) {k : ℤ}
    (hk0 : -1 ≤ k) (hkN : k ≤ N) : antisymDirichletExt u k = dirichletExt u k := by
  rw [antisymDirichletExt_def, dirichletExt_def]; split_ifs <;> first | rfl | omega

/-- Unscaled 1D fourth-order antisymmetric+Dirichlet Laplacian matrix
`K_{1d,4h} = \mathrm{diag}(-1/12, 4/3, -5/2, 4/3, -1/12) + (1/12) E_1 + (1/12) E_N`. -/
noncomputable def k1d4h (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
  (if i.1 = j.1 then -(5 / 2 : ℝ) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (4 / 3 : ℝ)
    else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then -(1 / 12 : ℝ) else 0) +
  (if i.1 = 0 ∧ j.1 = 0 then (1 / 12 : ℝ) else 0) +
  (if i.1 + 1 = N ∧ j.1 + 1 = N then (1 / 12 : ℝ) else 0)
theorem k1d4h_def (N : ℕ) : k1d4h N = Matrix.of fun i j ↦
    (if i.1 = j.1 then -(5 / 2 : ℝ) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (4 / 3 : ℝ)
      else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then -(1 / 12 : ℝ) else 0) +
    (if i.1 = 0 ∧ j.1 = 0 then (1 / 12 : ℝ) else 0) +
    (if i.1 + 1 = N ∧ j.1 + 1 = N then (1 / 12 : ℝ) else 0) := rfl
@[simp, grind =] theorem k1d4h_apply (N : ℕ) (i j : Fin N) : k1d4h N i j =
    (if i.1 = j.1 then -(5 / 2 : ℝ) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (4 / 3 : ℝ)
      else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then -(1 / 12 : ℝ) else 0) +
    (if i.1 = 0 ∧ j.1 = 0 then (1 / 12 : ℝ) else 0) +
    (if i.1 + 1 = N ∧ j.1 + 1 = N then (1 / 12 : ℝ) else 0) := rfl
/-- `Papers.arxiv_2211_06133.k1d4h N` is symmetric. -/
theorem isSymm_k1d4h (N : ℕ) : (k1d4h N).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [k1d4h_apply, eq_comm, or_comm, and_comm]

private lemma k1d2h_eq_neg_two {N : ℕ} {i j : Fin N} (h : i.1 = j.1) : k1d2h N i j = -2 := by
  rw [k1d2h_apply, ite_eq_left h]
private lemma k1d2h_eq_one {N : ℕ} {i j : Fin N} (h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    k1d2h N i j = 1 := by rw [k1d2h_apply, ite_eq_right (by omega), ite_eq_left h]
private lemma k1d2h_eq_zero {N : ℕ} {i j : Fin N} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    k1d2h N i j = 0 := by rw [k1d2h_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
private lemma ite_k1d2h_zero {N : ℕ} {P : Prop} [Decidable P] {f : P → Fin N} {j : Fin N}
    (h : ∀ hp, (f hp).1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ (f hp).1) :
    (if hp : P then k1d2h N (f hp) j else 0) = 0 := by
  split_ifs with hp
  · exact k1d2h_eq_zero (h hp)
  · rfl
private lemma k1d4h_offDiag {N : ℕ} {i j : Fin N} (h0 : i.1 ≠ j.1) :
    k1d4h N i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (4 / 3 : ℝ)
      else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then -(1 / 12 : ℝ) else 0 := by
  have h1 : ¬(i.1 = 0 ∧ j.1 = 0) := fun ⟨ha, hb⟩ ↦ h0 (ha.trans hb.symm)
  have h2 : ¬(i.1 + 1 = N ∧ j.1 + 1 = N) := fun ⟨ha, hb⟩ ↦ h0 (by omega)
  rw [k1d4h_apply, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]

/-- Polynomial identity `K_{1d,4h} = K_{1d,2h} - (1 / 12) • K_{1d,2h}²` for ALL `N : ℕ`. -/
theorem k1d4h_eq_sub_sq (N : ℕ) : k1d4h N = k1d2h N - (1 / 12 : ℝ) • (k1d2h N * k1d2h N) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hmul : (k1d2h N * k1d2h N) ⟨i, hi⟩ ⟨j, hj⟩ =
      (if hi0 : 0 < i then k1d2h N ⟨i - 1, by omega⟩ ⟨j, hj⟩ else 0) -
        2 * k1d2h N ⟨i, hi⟩ ⟨j, hj⟩ +
        (if hiN : i + 1 < N then k1d2h N ⟨i + 1, hiN⟩ ⟨j, hj⟩ else 0) := by
    change (k1d2h N *ᵥ fun r ↦ k1d2h N r ⟨j, hj⟩) ⟨i, hi⟩ = _
    rw [k1d2h_mulVec, dirichletExt_pred, dirichletExt_succ]
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]
  by_cases h0 : i = j
  · subst h0; rw [k1d4h_apply, k1d2h_eq_neg_two rfl]; dsimp only; rw [ite_eq_left rfl]
    by_cases hi0 : 0 < i <;> by_cases hiN : i + 1 < N
    · rw [dite_eq_left hi0, dite_eq_left hiN, k1d2h_eq_one (Or.inl (by simp; omega)),
        k1d2h_eq_one (Or.inr (by simp)), ite_eq_right (fun ⟨h, _⟩ ↦ by omega),
        ite_eq_right (fun ⟨h, _⟩ ↦ by omega)]; norm_num
    · rw [dite_eq_left hi0, dite_eq_right hiN, k1d2h_eq_one (Or.inl (by simp; omega)),
        ite_eq_right (fun ⟨h, _⟩ ↦ by omega), ite_eq_left ⟨by omega, by omega⟩]; norm_num
    · rw [dite_eq_right hi0, dite_eq_left hiN, k1d2h_eq_one (Or.inr (by simp)),
        ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (fun ⟨h, _⟩ ↦ by omega)]; norm_num
    · rw [dite_eq_right hi0, dite_eq_right hiN, ite_eq_left ⟨by omega, by omega⟩,
        ite_eq_left ⟨by omega, by omega⟩]; norm_num
  · rw [k1d4h_offDiag h0]; dsimp only
    by_cases h1a : i + 1 = j
    · rw [ite_eq_left (Or.inl h1a), dite_eq_left (show i + 1 < N by omega),
        k1d2h_eq_one (Or.inl h1a), k1d2h_eq_neg_two (by simp; omega),
        ite_k1d2h_zero (fun _ ↦ by simp; omega)]; norm_num
    · by_cases h1b : j + 1 = i
      · rw [ite_eq_left (Or.inr h1b), dite_eq_left (show 0 < i by omega),
          k1d2h_eq_one (Or.inr h1b), k1d2h_eq_neg_two (by simp; omega),
          ite_k1d2h_zero (fun _ ↦ by simp; omega)]; norm_num
      · rw [ite_eq_right (by omega), k1d2h_eq_zero (by simp; omega)]
        by_cases h2a : i + 2 = j
        · rw [ite_eq_left (Or.inl h2a), dite_eq_left (show i + 1 < N by omega),
            k1d2h_eq_one (Or.inl (by simp; omega)), ite_k1d2h_zero (fun _ ↦ by simp; omega)]
          norm_num
        · by_cases h2b : j + 2 = i
          · rw [ite_eq_left (Or.inr h2b), dite_eq_left (show 0 < i by omega),
              k1d2h_eq_one (Or.inr (by simp; omega)), ite_k1d2h_zero (fun _ ↦ by simp; omega)]
            norm_num
          · rw [ite_eq_right (by omega), ite_k1d2h_zero (fun _ ↦ by simp; omega),
              ite_k1d2h_zero (fun _ ↦ by simp; omega)]; norm_num

private lemma dirichletExt_k1d2h_mulVec {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) {k : ℤ}
    (hk0 : -1 ≤ k) (hkN : k ≤ N) :
    dirichletExt (k1d2h N *ᵥ u) k =
      antisymDirichletExt u (k - 1) - 2 * antisymDirichletExt u k +
        antisymDirichletExt u (k + 1) := by
  by_cases hm1 : k = -1
  · subst hm1
    rw [dirichletExt_neg_one, show (-1 : ℤ) - 1 = -2 by norm_num, antisymDirichletExt_neg_two hN,
      antisymDirichletExt_neg_one, show (-1 : ℤ) + 1 = (⟨0, hN⟩ : Fin N).1 by simp,
      antisymDirichletExt_cast]; ring
  · by_cases hmN : k = N
    · subst hmN
      rw [dirichletExt_length, show (N : ℤ) - 1 = (⟨N - 1, Nat.sub_lt hN one_pos⟩ : Fin N).1 by
        simp; omega, antisymDirichletExt_cast, antisymDirichletExt_length,
        antisymDirichletExt_length_add_one hN]; ring
    · let r : Fin N := ⟨k.toNat, by omega⟩
      rw [← show (r.1 : ℤ) = k by dsimp [r]; omega, dirichletExt_cast, k1d2h_mulVec,
        antisymDirichletExt_cast, antisymDirichletExt_eq_dirichletExt u (by omega) (by omega),
        antisymDirichletExt_eq_dirichletExt u (by omega) (by omega)]

/-- Action of `k1d4h N` agrees with the 5-point fourth-order stencil on `antisymDirichletExt`. -/
theorem k1d4h_mulVec_antisym (N : ℕ) (u : Fin N → ℝ) (j : Fin N) :
    (k1d4h N *ᵥ u) j = -(1 / 12 : ℝ) * antisymDirichletExt u ((j.1 : ℤ) - 2) +
      (4 / 3 : ℝ) * antisymDirichletExt u ((j.1 : ℤ) - 1) - (5 / 2 : ℝ) * u j +
      (4 / 3 : ℝ) * antisymDirichletExt u ((j.1 : ℤ) + 1) -
      (1 / 12 : ℝ) * antisymDirichletExt u ((j.1 : ℤ) + 2) := by
  have hN : 0 < N := Nat.zero_lt_of_lt j.isLt
  have hjN : (j.1 : ℤ) ≤ N := Int.ofNat_le.mpr j.isLt.le
  rw [k1d4h_eq_sub_sq, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec u (k1d2h N) (k1d2h N), Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    k1d2h_mulVec N (k1d2h N *ᵥ u) j, dirichletExt_k1d2h_mulVec hN u (by omega) (by omega),
    dirichletExt_k1d2h_mulVec hN u (by omega) (by omega), k1d2h_mulVec N u j,
    ← antisymDirichletExt_eq_dirichletExt u (by omega) (by omega),
    ← antisymDirichletExt_eq_dirichletExt u (by omega) (by omega), ← antisymDirichletExt_cast u j,
    show ((j.1 : ℤ) - 1) - 1 = (j.1 : ℤ) - 2 by omega,
    show ((j.1 : ℤ) - 1) + 1 = (j.1 : ℤ) by omega,
    show ((j.1 : ℤ) + 1) - 1 = (j.1 : ℤ) by omega,
    show ((j.1 : ℤ) + 1) + 1 = (j.1 : ℤ) + 2 by omega]
  ring

/-- Eigenvalues `Λ^{(4h)}_{jj} = -((cos((j+1)π/(N+1)) - 1)(cos((j+1)π/(N+1)) - 7)) / 3`. -/
noncomputable def eig4h (N : ℕ) (j : Fin N) : ℝ :=
  -((Real.cos (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) - 1) *
    (Real.cos (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) - 7)) / 3
theorem eig4h_def (N : ℕ) (j : Fin N) : eig4h N j =
    -((Real.cos (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) - 1) *
      (Real.cos (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) - 7)) / 3 := rfl
/-- Polynomial relation `Λ^{(4h)}_{jj} = Λ^{(2h)}_{jj} - (1 / 12) * (Λ^{(2h)}_{jj})²`. -/
theorem eig4h_eq_eig2h (N : ℕ) (j : Fin N) :
    eig4h N j = eig2h N j - (1 / 12 : ℝ) * eig2h N j ^ 2 := by rw [eig4h_def, eig2h_def]; ring
/-- Every O4 eigenvalue `eig4h N j` is strictly negative. -/
theorem eig4h_neg (N : ℕ) (j : Fin N) : eig4h N j < 0 := by
  rw [eig4h_eq_eig2h]; nlinarith [eig2h_neg N j, sq_nonneg (eig2h N j)]
/-- Exact DST-I diagonalization `K_{1d,4h} = S⁻¹ Λ^{(4h)} S`. -/
theorem k1d4h_eq_sineMat_inv_mul_diagonal_mul_sineMat (N : ℕ) :
    k1d4h N = (sineMat N)⁻¹ * Matrix.diagonal (eig4h N) * sineMat N := by
  have hSdet : IsUnit (sineMat N).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sineMat N)
  have hsq : k1d2h N * k1d2h N =
      (sineMat N)⁻¹ * (Matrix.diagonal (eig2h N) * Matrix.diagonal (eig2h N)) * sineMat N := by
    rw [k1d2h_eq_sineMat_inv_mul_diagonal_mul_sineMat]
    calc ((sineMat N)⁻¹ * Matrix.diagonal (eig2h N) * sineMat N) *
          ((sineMat N)⁻¹ * Matrix.diagonal (eig2h N) * sineMat N)
        = (sineMat N)⁻¹ * Matrix.diagonal (eig2h N) *
            ((sineMat N * (sineMat N)⁻¹) * (Matrix.diagonal (eig2h N) * sineMat N)) := by
            simp only [Matrix.mul_assoc]
      _ = (sineMat N)⁻¹ *
            (Matrix.diagonal (eig2h N) * Matrix.diagonal (eig2h N)) * sineMat N := by
            rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hD : Matrix.diagonal (eig2h N) -
      (1 / 12 : ℝ) • (Matrix.diagonal (eig2h N) * Matrix.diagonal (eig2h N)) =
      Matrix.diagonal (eig4h N) := by
    ext i j; by_cases hij : i = j <;> simp [hij, eig4h_eq_eig2h, sq]
  rw [k1d4h_eq_sub_sq, hsq]
  conv_lhs => rw [k1d2h_eq_sineMat_inv_mul_diagonal_mul_sineMat]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.sub_mul, ← Matrix.mul_sub, hD]
/-- Eigenvector identity `K_{1d,4h} S = S Λ^{(4h)}`. -/
theorem k1d4h_mul_sineMat (N : ℕ) :
    k1d4h N * sineMat N = sineMat N * Matrix.diagonal (eig4h N) :=
  mul_sineMat_of_diag (k1d4h_eq_sineMat_inv_mul_diagonal_mul_sineMat N)

/-- Algorithm 2 in 1D for the fourth-order system `K_{1d,4h} u = f`. -/
noncomputable def fst1d4hSolve (N : ℕ) (f : Fin N → ℝ) : Fin N → ℝ :=
  sineMat N *ᵥ fun j : Fin N ↦ (2 / ((N : ℝ) + 1)) * (sineMat N *ᵥ f) j / eig4h N j
theorem fst1d4hSolve_def (N : ℕ) (f : Fin N → ℝ) : fst1d4hSolve N f =
    sineMat N *ᵥ fun j : Fin N ↦ (2 / ((N : ℝ) + 1)) * (sineMat N *ᵥ f) j / eig4h N j := rfl
private lemma k1d4h_eq_smul_sine_diag (N : ℕ) :
    k1d4h N = (2 / ((N : ℝ) + 1)) • (sineMat N * Matrix.diagonal (eig4h N) * sineMat N) := by
  rw [k1d4h_eq_sineMat_inv_mul_diagonal_mul_sineMat, sineMat_inv, smul_mul_assoc, smul_mul_assoc]
/-- `Papers.arxiv_2211_06133.k1d4h N` is invertible for every `N : ℕ`. -/
theorem isUnit_k1d4h (N : ℕ) : IsUnit (k1d4h N) :=
  isUnit_of_sine_diag (k1d4h_eq_smul_sine_diag N) (sineMat_mul_inv_smul N)
    fun j ↦ (eig4h_neg N j).ne
/-- Correctness of 1D O4 Algorithm 2: `K_{1d,4h} *ᵥ fst1d4hSolve N f = f`. -/
theorem k1d4h_mulVec_fst1d4hSolve (N : ℕ) (f : Fin N → ℝ) : k1d4h N *ᵥ fst1d4hSolve N f = f :=
  (sine_diag_solve_spec (k1d4h_eq_smul_sine_diag N) (sineMat_mul_inv_smul N)
    (fun j ↦ (eig4h_neg N j).ne) f).1
/-- Uniqueness of the 1D `K_{1d,4h}` solution. -/
theorem eq_fst1d4hSolve_of_k1d4h_mulVec {N : ℕ} {u f : Fin N → ℝ} (h : k1d4h N *ᵥ u = f) :
    u = fst1d4hSolve N f :=
  (sine_diag_solve_spec (k1d4h_eq_smul_sine_diag N) (sineMat_mul_inv_smul N)
    (fun j ↦ (eig4h_neg N j).ne) f).2 u h

/-- Unscaled 2D O4 Laplacian `K_{2d,4h} = K_{1d,4h} \otimes I + I \otimes K_{1d,4h}`. -/
noncomputable def k2d4h (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  k1d4h N ⊗ₖ 1 + 1 ⊗ₖ k1d4h N
theorem k2d4h_def (N : ℕ) : k2d4h N = k1d4h N ⊗ₖ 1 + 1 ⊗ₖ k1d4h N := rfl
@[simp, grind =] theorem k2d4h_apply (N : ℕ) (i j : Fin N × Fin N) : k2d4h N i j =
    (if i.2 = j.2 then k1d4h N i.1 j.1 else 0) + (if i.1 = j.1 then k1d4h N i.2 j.2 else 0) := by
  rw [k2d4h_def, ← Matrix.kroneckerSum_def, Matrix.kroneckerSum_apply]
/-- `Papers.arxiv_2211_06133.k2d4h N` is symmetric. -/
theorem isSymm_k2d4h (N : ℕ) : (k2d4h N).IsSymm := by
  rw [k2d4h_def, ← Matrix.kroneckerSum_def]; exact (isSymm_k1d4h N).kroneckerSum (isSymm_k1d4h N)
/-- Exact 2D Kronecker-sine diagonalization of `Papers.arxiv_2211_06133.k2d4h`. -/
theorem k2d4h_eq_sine_diag (N : ℕ) :
    k2d4h N = (2 / ((N : ℝ) + 1)) ^ 2 • ((sineMat N ⊗ₖ sineMat N) *
      Matrix.diagonal (fun jk : Fin N × Fin N ↦ eig4h N jk.1 + eig4h N jk.2) *
      (sineMat N ⊗ₖ sineMat N)) :=
  kroneckerSum_eq_sine_diag (k1d4h_eq_sineMat_inv_mul_diagonal_mul_sineMat N)
/-- Algorithm 2 in 2D for the fourth-order system `K_{2d,4h} u = f`. -/
noncomputable def fst2d4hSolve (N : ℕ) (f : Fin N × Fin N → ℝ) : Fin N × Fin N → ℝ :=
  (sineMat N ⊗ₖ sineMat N) *ᵥ fun jk : Fin N × Fin N ↦
    (2 / ((N : ℝ) + 1)) ^ 2 * ((sineMat N ⊗ₖ sineMat N) *ᵥ f) jk / (eig4h N jk.1 + eig4h N jk.2)
theorem fst2d4hSolve_def (N : ℕ) (f : Fin N × Fin N → ℝ) : fst2d4hSolve N f =
    (sineMat N ⊗ₖ sineMat N) *ᵥ fun jk : Fin N × Fin N ↦ (2 / ((N : ℝ) + 1)) ^ 2 *
      ((sineMat N ⊗ₖ sineMat N) *ᵥ f) jk / (eig4h N jk.1 + eig4h N jk.2) := rfl
/-- `Papers.arxiv_2211_06133.k2d4h N` is invertible for every `N : ℕ`. -/
theorem isUnit_k2d4h (N : ℕ) : IsUnit (k2d4h N) :=
  isUnit_of_sine_diag (k2d4h_eq_sine_diag N) (sineMat2_mul_inv_smul N)
    fun jk ↦ (add_neg (eig4h_neg N jk.1) (eig4h_neg N jk.2)).ne
/-- Correctness of 2D O4 Algorithm 2: `K_{2d,4h} *ᵥ fst2d4hSolve N f = f`. -/
theorem k2d4h_mulVec_fst2d4hSolve (N : ℕ) (f : Fin N × Fin N → ℝ) :
    k2d4h N *ᵥ fst2d4hSolve N f = f :=
  (sine_diag_solve_spec (k2d4h_eq_sine_diag N) (sineMat2_mul_inv_smul N)
    (fun jk ↦ (add_neg (eig4h_neg N jk.1) (eig4h_neg N jk.2)).ne) f).1
/-- Uniqueness of the 2D `K_{2d,4h}` solution. -/
theorem eq_fst2d4hSolve_of_k2d4h_mulVec {N : ℕ} {u f : Fin N × Fin N → ℝ}
    (h : k2d4h N *ᵥ u = f) : u = fst2d4hSolve N f :=
  (sine_diag_solve_spec (k2d4h_eq_sine_diag N) (sineMat2_mul_inv_smul N)
    (fun jk ↦ (add_neg (eig4h_neg N jk.1) (eig4h_neg N jk.2)).ne) f).2 u h

end O4Operators

/-! ### 4. Positive Definiteness and Uniform `ℓ^∞` Stability -/

section Stability

/-- Scaled 1D O2 modified-Helmholtz operator `L_{1d,2h} = (1 / h²) K_{1d,2h} - σ I`. -/
noncomputable def l1d2h (N : ℕ) (h σ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / h ^ 2) • k1d2h N - σ • 1
theorem l1d2h_def (N : ℕ) (h σ : ℝ) : l1d2h N h σ = (1 / h ^ 2) • k1d2h N - σ • 1 := rfl
@[simp, grind =] theorem l1d2h_apply (N : ℕ) (h σ : ℝ) (i j : Fin N) :
    l1d2h N h σ i j = (1 / h ^ 2) * k1d2h N i j - (if i = j then σ else 0) := by
  simp [l1d2h_def, Matrix.one_apply]
/-- Scaled 2D O2 modified-Helmholtz operator
`L_{2d,2h} = (1 / h²) (K_{1d,2h}(Ny) \otimes I + I \otimes K_{1d,2h}(Nx)) - σ I`. -/
noncomputable def l2d2h (Nx Ny : ℕ) (h σ : ℝ) :
    Matrix (Fin Ny × Fin Nx) (Fin Ny × Fin Nx) ℝ :=
  (1 / h ^ 2) • (k1d2h Ny ⊗ₖ 1 + 1 ⊗ₖ k1d2h Nx) - σ • 1
theorem l2d2h_def (Nx Ny : ℕ) (h σ : ℝ) :
    l2d2h Nx Ny h σ = (1 / h ^ 2) • (k1d2h Ny ⊗ₖ 1 + 1 ⊗ₖ k1d2h Nx) - σ • 1 := rfl
@[simp, grind =] theorem l2d2h_apply (Nx Ny : ℕ) (h σ : ℝ) (i j : Fin Ny × Fin Nx) :
    l2d2h Nx Ny h σ i j = (1 / h ^ 2) * ((if i.2 = j.2 then k1d2h Ny i.1 j.1 else 0) +
      (if i.1 = j.1 then k1d2h Nx i.2 j.2 else 0)) - (if i = j then σ else 0) := by
  rw [l2d2h_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← Matrix.kroneckerSum_def,
    Matrix.kroneckerSum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
/-- Scaled 1D O4 modified-Helmholtz operator `L_{1d,4h} = (1 / h²) K_{1d,4h} - σ I`. -/
noncomputable def l1d4h (N : ℕ) (h σ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / h ^ 2) • k1d4h N - σ • 1
theorem l1d4h_def (N : ℕ) (h σ : ℝ) : l1d4h N h σ = (1 / h ^ 2) • k1d4h N - σ • 1 := rfl
@[simp, grind =] theorem l1d4h_apply (N : ℕ) (h σ : ℝ) (i j : Fin N) :
    l1d4h N h σ i j = (1 / h ^ 2) * k1d4h N i j - (if i = j then σ else 0) := by
  simp [l1d4h_def, Matrix.one_apply]
/-- Scaled 2D O4 modified-Helmholtz operator `L_{2d,4h} = (1 / h²) K_{2d,4h} - σ I`. -/
noncomputable def l2d4h (N : ℕ) (h σ : ℝ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  (1 / h ^ 2) • k2d4h N - σ • 1
theorem l2d4h_def (N : ℕ) (h σ : ℝ) : l2d4h N h σ = (1 / h ^ 2) • k2d4h N - σ • 1 := rfl
@[simp, grind =] theorem l2d4h_apply (N : ℕ) (h σ : ℝ) (i j : Fin N × Fin N) :
    l2d4h N h σ i j = (1 / h ^ 2) * k2d4h N i j - (if i = j then σ else 0) := by
  simp [l2d4h_def, Matrix.one_apply]

private lemma posDef_neg_k1d2h (N : ℕ) : (-k1d2h N).PosDef := by
  rw [k1d2h_def, neg_neg]; exact Matrix.posDef_poissonTridiag N
private lemma posDef_neg_k1d4h (N : ℕ) : (-k1d4h N).PosDef := by
  rw [k1d4h_eq_sub_sq, neg_sub, k1d2h_def, _root_.neg_mul_neg, sub_neg_eq_add, add_comm]
  have hH : (Matrix.poissonTridiag N)ᴴ = Matrix.poissonTridiag N :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_poissonTridiag N)
  have hsq : (Matrix.poissonTridiag N * Matrix.poissonTridiag N).PosSemidef := by
    nth_rw 1 [← hH]; exact Matrix.posSemidef_conjTranspose_mul_self (Matrix.poissonTridiag N)
  exact (Matrix.posDef_poissonTridiag N).add_posSemidef (hsq.smul (by positivity))
private lemma posDef_kronecker_one {m n : Type*} [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.PosDef) : (A ⊗ₖ (1 : Matrix n n ℝ)).PosDef := by
  classical
  have h1 := Matrix.PosDef.one_kronecker (m := n) hA
  rw [← Matrix.submatrix_swap_kronecker]; exact h1.submatrix Prod.swap_injective
private lemma posDef_neg_helmholtz_of_posDef {ι : Type*} [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : (-K).PosDef) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) :
    (-((1 / h ^ 2) • K - σ • (1 : Matrix ι ι ℝ))).PosDef := by
  rw [show -((1 / h ^ 2) • K - σ • (1 : Matrix ι ι ℝ)) = (1 / h ^ 2) • (-K) +
      σ • (1 : Matrix ι ι ℝ) by rw [neg_sub, sub_eq_add_neg, add_comm, ← smul_neg]]
  exact (hK.smul (by positivity : 0 < 1 / h ^ 2)).add_posSemidef (Matrix.PosSemidef.one.smul hσ)
private lemma posDef_neg_kroneckerSum {m n : Type*} [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : (-A).PosDef) (hB : (-B).PosDef) :
    (-(A ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ B)).PosDef := by
  rw [neg_add, show -(A ⊗ₖ (1 : Matrix n n ℝ)) = (-A) ⊗ₖ 1 by ext; simp,
    show -((1 : Matrix m m ℝ) ⊗ₖ B) = 1 ⊗ₖ (-B) by ext; simp]
  exact (posDef_kronecker_one hA).add (Matrix.PosDef.one_kronecker hB)

/-- `-l1d2h N h σ` is symmetric positive definite for all `h ≠ 0` and `σ ≥ 0`. -/
theorem posDef_neg_l1d2h (N : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) : (-l1d2h N h σ).PosDef :=
  posDef_neg_helmholtz_of_posDef (posDef_neg_k1d2h N) hh hσ
/-- `-l2d2h Nx Ny h σ` is symmetric positive definite for all `h ≠ 0` and `σ ≥ 0`. -/
theorem posDef_neg_l2d2h (Nx Ny : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) :
    (-l2d2h Nx Ny h σ).PosDef :=
  posDef_neg_helmholtz_of_posDef
    (posDef_neg_kroneckerSum (posDef_neg_k1d2h Ny) (posDef_neg_k1d2h Nx)) hh hσ
/-- `-l1d4h N h σ` is symmetric positive definite for all `h ≠ 0` and `σ ≥ 0`. -/
theorem posDef_neg_l1d4h (N : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) : (-l1d4h N h σ).PosDef :=
  posDef_neg_helmholtz_of_posDef (posDef_neg_k1d4h N) hh hσ
/-- `-l2d4h N h σ` is symmetric positive definite for all `h ≠ 0` and `σ ≥ 0`. -/
theorem posDef_neg_l2d4h (N : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) : (-l2d4h N h σ).PosDef :=
  posDef_neg_helmholtz_of_posDef
    (posDef_neg_kroneckerSum (posDef_neg_k1d4h N) (posDef_neg_k1d4h N)) hh hσ
/-- `Papers.arxiv_2211_06133.l1d2h N h σ` is invertible for all `h ≠ 0` and `σ ≥ 0`. -/
theorem isUnit_l1d2h (N : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) : IsUnit (l1d2h N h σ) := by
  simpa only [neg_neg] using (posDef_neg_l1d2h N hh hσ).isUnit.neg
/-- `Papers.arxiv_2211_06133.l2d2h Nx Ny h σ` is invertible for all `h ≠ 0` and `σ ≥ 0`. -/
theorem isUnit_l2d2h (Nx Ny : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) :
    IsUnit (l2d2h Nx Ny h σ) := by
  simpa only [neg_neg] using (posDef_neg_l2d2h Nx Ny hh hσ).isUnit.neg
/-- `Papers.arxiv_2211_06133.l1d4h N h σ` is invertible for all `h ≠ 0` and `σ ≥ 0`. -/
theorem isUnit_l1d4h (N : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) : IsUnit (l1d4h N h σ) := by
  simpa only [neg_neg] using (posDef_neg_l1d4h N hh hσ).isUnit.neg
/-- `Papers.arxiv_2211_06133.l2d4h N h σ` is invertible for all `h ≠ 0` and `σ ≥ 0`. -/
theorem isUnit_l2d4h (N : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) : IsUnit (l2d4h N h σ) := by
  simpa only [neg_neg] using (posDef_neg_l2d4h N hh hσ).isUnit.neg

/-- Discrete quadratic barrier `b_i = (i + 1)(N - i) h² / 2`. -/
noncomputable def quadBarrier (N : ℕ) (h : ℝ) (i : Fin N) : ℝ :=
  ((i.1 + 1 : ℝ) * ((N - i.1 : ℕ) : ℝ) * h ^ 2) / 2
theorem quadBarrier_def (N : ℕ) (h : ℝ) (i : Fin N) :
    quadBarrier N h i = ((i.1 + 1 : ℝ) * ((N - i.1 : ℕ) : ℝ) * h ^ 2) / 2 := rfl
private lemma quadBarrier_pos {N : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin N) :
    0 < quadBarrier N h i := by
  rw [quadBarrier_def]; have h1 : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < ((N - i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
  positivity
private lemma quadBarrier_le {N : ℕ} (h : ℝ) (i : Fin N) :
    quadBarrier N h i ≤ (((N : ℝ) + 1) * h) ^ 2 / 8 := by
  rw [quadBarrier_def]; let a : ℝ := (i.1 : ℝ) + 1; let c : ℝ := ((N - i.1 : ℕ) : ℝ)
  have hsum : a + c = (N : ℝ) + 1 := by
    have hc : ((i.1 + 1 + (N - i.1) : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i.1 + 1 + (N - i.1) = N + 1)
    push_cast at hc; exact hc
  have hamgm := mul_le_mul_of_nonneg_right (show 4 * (a * c) ≤ (a + c) ^ 2 by
    nlinarith [sq_nonneg (a - c)]) (sq_nonneg h)
  rw [show (((N : ℝ) + 1) * h) ^ 2 / 8 = (a + c) ^ 2 * h ^ 2 / 8 by rw [hsum]; ring]
  change a * c * h ^ 2 / 2 ≤ _; linarith
private lemma dirichletExt_quadBarrier {N : ℕ} (h : ℝ) {k : ℤ} (hk0 : -1 ≤ k) (hkN : k ≤ N) :
    dirichletExt (quadBarrier N h) k = (((k : ℝ) + 1) * ((N : ℝ) - k) * h ^ 2) / 2 := by
  rw [dirichletExt_def]; split_ifs with hk
  · rw [quadBarrier_def]
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk.1
    rw [hcast, show ((N - k.toNat : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) by
      rw [Nat.cast_sub (by omega), hcast]]
  · rcases (by omega : k = -1 ∨ k = N) with rfl | rfl <;> simp
private lemma k1d2h_mulVec_quadBarrier (N : ℕ) (h : ℝ) (i : Fin N) :
    (k1d2h N *ᵥ quadBarrier N h) i = -h ^ 2 := by
  rw [k1d2h_mulVec, dirichletExt_quadBarrier h (by omega) (by omega),
    dirichletExt_quadBarrier h (by omega) (by omega), quadBarrier_def,
    show ((N - i.1 : ℕ) : ℝ) = (N : ℝ) - i.1 by exact_mod_cast Nat.cast_sub i.isLt.le]
  push_cast; ring

private lemma linf_bound_of_barrier {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {M C : ℝ} (hA_off : ∀ i j, i ≠ j → A i j ≤ 0)
    (hb_pos : ∀ i, 0 < b i) (hb_le : ∀ i, b i ≤ M) (hAb : ∀ i, 1 ≤ (A *ᵥ b) i)
    (u : ι → ℝ) (hAu : ∀ i, |(A *ᵥ u) i| ≤ C) : ∀ i, |u i| ≤ M * C := by
  classical
  have hM : 0 ≤ M := by obtain ⟨i0⟩ := ‹Nonempty ι›; exact (hb_pos i0).le.trans (hb_le i0)
  have hC : 0 ≤ C := by obtain ⟨i0⟩ := ‹Nonempty ι›; exact (abs_nonneg _).trans (hAu i0)
  have hupper : ∀ w : ι → ℝ, (∀ i, |(A *ᵥ w) i| ≤ C) → ∀ i, w i ≤ M * C := by
    intro w hAw i; by_cases hpos : ∃ j, 0 < w j
    · obtain ⟨j0, hj0⟩ := hpos
      obtain ⟨i0, _, hi0⟩ :=
        Finset.exists_max_image Finset.univ (fun j ↦ w j / b j) Finset.univ_nonempty
      let lam : ℝ := w i0 / b i0; let v : ι → ℝ := fun j ↦ lam * b j - w j
      have hv_nn : ∀ j, 0 ≤ v j := fun j ↦ by
        linarith [(div_le_iff₀ (hb_pos j)).mp (hi0 j (Finset.mem_univ j))]
      have hvi0 : v i0 = 0 := by dsimp [v, lam]; rw [div_mul_cancel₀ _ (hb_pos i0).ne']; ring
      have hAv_le : (A *ᵥ v) i0 ≤ 0 := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
          hvi0, mul_zero, zero_add]
        exact Finset.sum_nonpos fun j hj ↦
          mul_nonpos_of_nonpos_of_nonneg (hA_off i0 j (Finset.ne_of_mem_erase hj).symm) (hv_nn j)
      have hAv_ge : lam - C ≤ (A *ᵥ v) i0 := by
        rw [show v = lam • b - w from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        have hlam_pos : 0 < lam :=
          lt_of_lt_of_le (div_pos hj0 (hb_pos j0)) (hi0 j0 (Finset.mem_univ j0))
        nlinarith [hAb i0, (le_abs_self _).trans (hAw i0)]
      calc w i ≤ lam * b i := (div_le_iff₀ (hb_pos i)).mp (hi0 i (Finset.mem_univ i))
        _ ≤ C * M := mul_le_mul (by linarith) (hb_le i) (hb_pos i).le hC
        _ = M * C := mul_comm C M
    · push Not at hpos; exact (hpos i).trans (mul_nonneg hM hC)
  intro i; refine abs_le.mpr ⟨?_, hupper u hAu i⟩
  linarith [hupper (-u) (fun j ↦ by rw [Matrix.mulVec_neg, Pi.neg_apply, abs_neg]; exact hAu j) i,
    show (-u) i = -u i from rfl]

private lemma neg_l1d2h_offDiag_nonpos {N : ℕ} {h σ : ℝ} {i j : Fin N} (hij : i ≠ j) :
    (-l1d2h N h σ) i j ≤ 0 := by
  rw [Matrix.neg_apply, l1d2h_apply, ite_eq_right hij, sub_zero, k1d2h_apply,
    ite_eq_right (fun hv ↦ hij (Fin.ext hv))]
  exact neg_nonpos.mpr (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
private lemma neg_l1d2h_mulVec_quadBarrier {N : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : 0 ≤ σ)
    (i : Fin N) : 1 ≤ ((-l1d2h N h σ) *ᵥ quadBarrier N h) i := by
  rw [Matrix.neg_mulVec, l1d2h_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, k1d2h_mulVec_quadBarrier]
  have hh_ne : h ≠ 0 := hh.ne'; have hdiv : -(1 / h ^ 2 * -h ^ 2) = 1 := by field_simp
  linarith [mul_nonneg hσ (quadBarrier_pos hh i).le]

/-- Uniform `ℓ^∞` inverse stability bound for `Papers.arxiv_2211_06133.l1d2h`
(`0 ≤ σ`, `0 < h`, `0 < N`). -/
theorem l1d2h_linf_bound {N : ℕ} (hN : 0 < N) {h σ : ℝ} (hh : 0 < h) (hσ : 0 ≤ σ)
    (u : Fin N → ℝ) (i : Fin N) : |u i| ≤ (((N : ℝ) + 1) * h) ^ 2 / 8 *
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ |(l1d2h N h σ *ᵥ u) j|) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine linf_bound_of_barrier (A := -l1d2h N h σ) (b := quadBarrier N h)
    (fun _ _ hne ↦ neg_l1d2h_offDiag_nonpos hne) (quadBarrier_pos hh) (quadBarrier_le h)
    (neg_l1d2h_mulVec_quadBarrier hh hσ) u (fun j ↦ ?_) i
  rw [Matrix.neg_mulVec, Pi.neg_apply, abs_neg]
  exact Finset.le_sup' (f := fun k ↦ |(l1d2h N h σ *ᵥ u) k|) (Finset.mem_univ j)

private lemma neg_l2d2h_offDiag_nonpos {Nx Ny : ℕ} {h σ : ℝ} {i j : Fin Ny × Fin Nx}
    (hij : i ≠ j) : (-l2d2h Nx Ny h σ) i j ≤ 0 := by
  rw [Matrix.neg_apply, l2d2h_apply, ite_eq_right hij, sub_zero]
  have h1 : 0 ≤ (if i.2 = j.2 then k1d2h Ny i.1 j.1 else 0) := by
    by_cases h2 : i.2 = j.2
    · rw [ite_eq_left h2, k1d2h_apply, ite_eq_right (fun hv ↦ hij (Prod.ext (Fin.ext hv) h2))]
      split_ifs <;> norm_num
    · rw [ite_eq_right h2]
  have h2 : 0 ≤ (if i.1 = j.1 then k1d2h Nx i.2 j.2 else 0) := by
    by_cases h1' : i.1 = j.1
    · rw [ite_eq_left h1', k1d2h_apply, ite_eq_right (fun hv ↦ hij (Prod.ext h1' (Fin.ext hv)))]
      split_ifs <;> norm_num
    · rw [ite_eq_right h1']
  exact neg_nonpos.mpr (mul_nonneg (by positivity) (add_nonneg h1 h2))
private lemma neg_k1d2h_mulVec_one_nonneg (N : ℕ) (i : Fin N) :
    0 ≤ (-k1d2h N *ᵥ fun _ ↦ (1 : ℝ)) i := by
  rw [Matrix.neg_mulVec, Pi.neg_apply, k1d2h_mulVec, dirichletExt_pred, dirichletExt_succ]
  split_ifs <;> norm_num

/-- Uniform `ℓ^∞` inverse stability bound for `Papers.arxiv_2211_06133.l2d2h`
(`0 ≤ σ`, `0 < h`, `0 < Nx`, `0 < Ny`). -/
theorem l2d2h_linf_bound {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) {h σ : ℝ}
    (hh : 0 < h) (hσ : 0 ≤ σ) (u : Fin Ny × Fin Nx → ℝ) (i : Fin Ny × Fin Nx) :
    |u i| ≤ (((Nx : ℝ) + 1) * h) ^ 2 / 8 *
      Finset.univ.sup' ⟨(⟨0, hNy⟩, ⟨0, hNx⟩), Finset.mem_univ _⟩
        (fun j ↦ |(l2d2h Nx Ny h σ *ᵥ u) j|) := by
  have : Nonempty (Fin Ny × Fin Nx) := ⟨(⟨0, hNy⟩, ⟨0, hNx⟩)⟩
  let b : Fin Ny × Fin Nx → ℝ := fun yx ↦ quadBarrier Nx h yx.2
  have hb_mul : ∀ yx : Fin Ny × Fin Nx, 1 ≤ ((-l2d2h Nx Ny h σ) *ᵥ b) yx := fun yx ↦ by
    have hsum : (Matrix.kroneckerSum (k1d2h Ny) (k1d2h Nx) *ᵥ b) yx =
        (k1d2h Ny *ᵥ fun _ ↦ (1 : ℝ)) yx.1 * quadBarrier Nx h yx.2 +
          (k1d2h Nx *ᵥ quadBarrier Nx h) yx.2 := by
      simpa [b] using congr_fun (Matrix.kroneckerSum_mulVec_mul
        (k1d2h Ny) (k1d2h Nx) (fun _ ↦ (1 : ℝ)) (quadBarrier Nx h)) yx
    rw [Matrix.neg_mulVec, l2d2h_def, ← Matrix.kroneckerSum_def, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hsum, k1d2h_mulVec_quadBarrier]
    have h1 := neg_k1d2h_mulVec_one_nonneg Ny yx.1; rw [Matrix.neg_mulVec, Pi.neg_apply] at h1
    have hy_term : 0 ≤ (1 / h ^ 2) *
        (-(k1d2h Ny *ᵥ fun _ ↦ (1 : ℝ)) yx.1 * quadBarrier Nx h yx.2) :=
      mul_nonneg (by positivity) (mul_nonneg h1 (quadBarrier_pos hh yx.2).le)
    have hh_ne : h ≠ 0 := hh.ne'
    have hdiv : -(1 / h ^ 2 * ((k1d2h Ny *ᵥ fun _ ↦ (1 : ℝ)) yx.1 * quadBarrier Nx h yx.2 +
        -h ^ 2)) = 1 + (1 / h ^ 2) *
        (-(k1d2h Ny *ᵥ fun _ ↦ (1 : ℝ)) yx.1 * quadBarrier Nx h yx.2) := by field_simp; ring
    linarith [mul_nonneg hσ (quadBarrier_pos hh yx.2).le]
  refine linf_bound_of_barrier (A := -l2d2h Nx Ny h σ) (b := b)
    (fun _ _ hne ↦ neg_l2d2h_offDiag_nonpos hne) (fun yx ↦ quadBarrier_pos hh yx.2)
    (fun yx ↦ quadBarrier_le h yx.2) hb_mul u (fun j ↦ ?_) i
  rw [Matrix.neg_mulVec, Pi.neg_apply, abs_neg]
  exact Finset.le_sup' (f := fun k ↦ |(l2d2h Nx Ny h σ *ᵥ u) k|) (Finset.mem_univ j)

/-- Factorization `l1d4h N h 0 = l1d2h N h 0 * (1 - (1 / 12) • k1d2h N)`. -/
theorem l1d4h_zero_eq_l1d2h_mul (N : ℕ) (h : ℝ) :
    l1d4h N h 0 = l1d2h N h 0 * (1 - (1 / 12 : ℝ) • k1d2h N) := by
  rw [l1d4h_def, l1d2h_def, zero_smul, sub_zero, sub_zero, Matrix.mul_sub, Matrix.mul_one,
    smul_mul_assoc, mul_smul_comm, ← smul_sub, ← k1d4h_eq_sub_sq]
/-- Diagonal-dominance `ℓ^∞` stability `‖u‖ ≤ ‖(1 - (1 / 12) • k1d2h N) *ᵥ u‖`. -/
theorem norm_le_norm_one_sub_smul_k1d2h_mulVec (N : ℕ) (u : Fin N → ℝ) :
    ‖u‖ ≤ ‖(1 - (1 / 12 : ℝ) • k1d2h N) *ᵥ u‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hu : u = 0 := Subsingleton.elim u 0; rw [hu, Matrix.mulVec_zero, norm_zero]
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    obtain ⟨i0, _, hi0⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin N ↦ |u i|) Finset.univ_nonempty
    have hL := abs_dirichletExt_le u (fun j ↦ hi0 j (Finset.mem_univ j)) (abs_nonneg _)
      ((i0.1 : ℤ) - 1)
    have hR := abs_dirichletExt_le u (fun j ↦ hi0 j (Finset.mem_univ j)) (abs_nonneg _)
      ((i0.1 : ℤ) + 1)
    have hv : ((1 - (1 / 12 : ℝ) • k1d2h N) *ᵥ u) i0 = (7 / 6 : ℝ) * u i0 -
        (1 / 12 : ℝ) * (dirichletExt u ((i0.1 : ℤ) - 1) + dirichletExt u ((i0.1 : ℤ) + 1)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, k1d2h_mulVec]; ring
    have htri : |u i0| ≤ |((1 - (1 / 12 : ℝ) • k1d2h N) *ᵥ u) i0| := by
      rw [hv]
      have h1 : |(1 / 12 : ℝ) * (dirichletExt u ((i0.1 : ℤ) - 1) +
          dirichletExt u ((i0.1 : ℤ) + 1))| ≤ (1 / 6 : ℝ) * |u i0| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
        linarith [abs_add_le (dirichletExt u ((i0.1 : ℤ) - 1)) (dirichletExt u ((i0.1 : ℤ) + 1))]
      have h2 := abs_sub_abs_le_abs_sub ((7 / 6 : ℝ) * u i0)
        ((1 / 12 : ℝ) * (dirichletExt u ((i0.1 : ℤ) - 1) + dirichletExt u ((i0.1 : ℤ) + 1)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 6)] at h2; linarith
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_; rw [Real.norm_eq_abs]
    calc |u i| ≤ |u i0| := hi0 i (Finset.mem_univ i)
      _ ≤ |((1 - (1 / 12 : ℝ) • k1d2h N) *ᵥ u) i0| := htri
      _ ≤ ‖(1 - (1 / 12 : ℝ) • k1d2h N) *ᵥ u‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_le_pi_norm ((1 - (1 / 12 : ℝ) • k1d2h N) *ᵥ u) i0
/-- Uniform `ℓ^∞` inverse stability bound for `Papers.arxiv_2211_06133.l1d4h N h 0`
(`0 < h`, `0 < N`). -/
theorem l1d4h_linf_bound {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    (u : Fin N → ℝ) (i : Fin N) : |u i| ≤ (((N : ℝ) + 1) * h) ^ 2 / 8 *
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ |(l1d4h N h 0 *ᵥ u) j|) := by
  let w := (1 - (1 / 12 : ℝ) • k1d2h N) *ᵥ u
  have hw_eq : l1d2h N h 0 *ᵥ w = l1d4h N h 0 *ᵥ u := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, ← l1d4h_zero_eq_l1d2h_mul]
  have hw_bound : ‖w‖ ≤ (((N : ℝ) + 1) * h) ^ 2 / 8 *
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ |(l1d4h N h 0 *ᵥ u) j|) :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) ((abs_nonneg _).trans
      (Finset.le_sup' (f := fun j ↦ |(l1d4h N h 0 *ᵥ u) j|) (Finset.mem_univ ⟨0, hN⟩))))).mpr
      fun j ↦ by rw [Real.norm_eq_abs, ← hw_eq]; exact l1d2h_linf_bound hN hh le_rfl w j
  calc |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
    _ ≤ ‖w‖ := norm_le_norm_one_sub_smul_k1d2h_mulVec N u
    _ ≤ _ := hw_bound

end Stability

end Papers.arxiv_2211_06133
