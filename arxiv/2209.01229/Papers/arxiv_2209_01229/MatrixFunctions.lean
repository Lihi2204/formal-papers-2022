module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Gilad Lerman, Shuzhong Zhang,
   "Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and its Application to
   Fairness", arXiv:2209.01229 (v1), https://arxiv.org/abs/2209.01229. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01229.MatrixCalculus
public import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Matrix Functions and Divided-Difference Derivatives

This module formalizes under standard Lean axioms the primary spectral matrix function calculus
and divided-difference directional derivative formulas on the real symmetric matrix subspace
$\mathcal{S}^{n \times n}$ (`Papers.arxiv_2209_01229.symmSubmodule n`) equipped with the
Frobenius norm and trace inner product:
1. Nonincreasingly ordered eigenvalues `symmEigenvalues X` and the primary symmetric matrix
   function `matrixFun F X`, proving $F(X) = Q \, \mathrm{Diag}(F \circ \lambda) \, Q^\top$ in any
   orthogonal eigenbasis, basis independence, and algebraic/exponential specializations.
2. Divided differences `firstDividedDiff` and `secondDividedDiff`, plus diagonal derivative
   operators `diagFirstDeriv` and `diagSecondDeriv`.
3. Global $C^2$ smoothness `ContDiff ℝ 2 (matrixFun F)` for $F \in C^2(\mathbb{R})$ and the
   Brinkhuis–Luo–Zhang first- and second-order Fréchet and directional derivative formulas.

## Main declarations
- `Papers.arxiv_2209_01229.symmEigenvalues`, `Papers.arxiv_2209_01229.antitone_symmEigenvalues`,
  `Papers.arxiv_2209_01229.range_symmEigenvalues_eq_spectrum`,
  `Papers.arxiv_2209_01229.forall_symmEigenvalues_mem_iff_spectrum_subset`.
- `Papers.arxiv_2209_01229.matrixFun`, `Papers.arxiv_2209_01229.spectrum_matrixFun`,
  `Papers.arxiv_2209_01229.matrixFun_eq_orthogonal_conj_diagonal`,
  `Papers.arxiv_2209_01229.matrixFun_orthogonal_conj_indep`,
  `Papers.arxiv_2209_01229.exists_orthogonal_conj_symmEigenvalues`,
  `Papers.arxiv_2209_01229.matrixFun_id`, `Papers.arxiv_2209_01229.matrixFun_const`,
  `Papers.arxiv_2209_01229.matrixFun_add`, `Papers.arxiv_2209_01229.matrixFun_smul`,
  `Papers.arxiv_2209_01229.matrixFun_pow`, `Papers.arxiv_2209_01229.matrixFun_exp`.
- `Papers.arxiv_2209_01229.firstDividedDiff`, `Papers.arxiv_2209_01229.secondDividedDiff`,
  `Papers.arxiv_2209_01229.sub_mul_secondDividedDiff`,
  `Papers.arxiv_2209_01229.diagFirstDeriv`, `Papers.arxiv_2209_01229.diagSecondDeriv`.
- `Papers.arxiv_2209_01229.contDiff_two_matrixFun`,
  `Papers.arxiv_2209_01229.fderiv_matrixFun_apply`,
  `Papers.arxiv_2209_01229.matDirDeriv_matrixFun`,
  `Papers.arxiv_2209_01229.iteratedFDeriv_two_matrixFun_apply_self`,
  `Papers.arxiv_2209_01229.vecDirDeriv2_matrixFun`,
  `Papers.arxiv_2209_01229.primary_matrix_func_deriv`.

## Source correspondence
Anchored to `arxiv_main.tex` (`arXiv:2209.01229v1`):
- Section 2 (Definition 1, Equation (3), lines 196–204):
  `symmEigenvalues`, `matrixFun`, `matrixFun_eq_orthogonal_conj_diagonal`,
  `matrixFun_orthogonal_conj_indep`, `exists_orthogonal_conj_symmEigenvalues`.
- Section 2 (Theorem 1, lines 206–219):
  `firstDividedDiff`, `secondDividedDiff`, `diagFirstDeriv`, `diagSecondDeriv`,
  `contDiff_two_matrixFun`, `fderiv_matrixFun_apply`, `matDirDeriv_matrixFun`,
  `iteratedFDeriv_two_matrixFun_apply_self`, `vecDirDeriv2_matrixFun`, `primary_matrix_func_deriv`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter MeasureTheory Polynomial Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2209_01229

/-! ### Private Orthogonal, Norm, and Subspace Helpers -/

private lemma isHermitian_coe_symm {n : ℕ} (X : symmSubmodule n) :
    (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2
private lemma transpose_coe_symm {n : ℕ} (X : symmSubmodule n) :
    (X : Matrix (Fin n) (Fin n) ℝ)ᵀ = (X : Matrix (Fin n) (Fin n) ℝ) :=
  mem_symmSubmodule_iff.mp X.2
private lemma mem_orthogonalGroup_real_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma orthogonal_transpose_mul_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 :=
  (mem_orthogonalGroup_real_iff.mp hQ).1
private lemma orthogonal_mul_transpose_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 :=
  (mem_orthogonalGroup_real_iff.mp hQ).2
private lemma eigUnitary_conj_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    Function.id_comp] using hA.spectral_theorem
private lemma cfc_hermitian_eq_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (F : ℝ → ℝ) :
    hA.cfc F = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (F ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
private lemma frobenius_norm_sq_eq_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  have h := frobenius_real_inner_eq_trace A A; rwa [real_inner_self_eq_norm_sq] at h
private lemma frobenius_norm_conj_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Q * A * Qᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
  have hmul : (Q * A * Qᵀ)ᵀ * (Q * A * Qᵀ) = Q * (Aᵀ * A) * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, orthogonal_transpose_mul_self hQ, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, orthogonal_transpose_mul_self hQ, Matrix.one_mul]
private lemma frobenius_norm_conj_transpose_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Qᵀ * A * Q‖ = ‖A‖ := by
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    mem_orthogonalGroup_real_iff.mpr ⟨by simpa using orthogonal_mul_transpose_self hQ,
      by simpa using orthogonal_transpose_mul_self hQ⟩
  simpa only [Matrix.transpose_transpose] using frobenius_norm_conj_orthogonal hQt A
private lemma frobenius_norm_le_card_mul_of_entry_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) : ‖A‖ ≤ (n : ℝ) * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  calc ∑ i : Fin n, ∑ j : Fin n, A i j * A i j ≤ ∑ _i : Fin n, ∑ _j : Fin n, C ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
    _ = ((n : ℝ) * C) ^ 2 := by simp; ring
private def symmPartCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] symmSubmodule n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ⟨(1 / 2 : ℝ) • (M + Mᵀ), by
        rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
          Matrix.transpose_transpose, add_comm]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, Matrix.transpose_add]; module
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [Submodule.coe_smul, RingHom.id_apply, Matrix.transpose_smul]; module }
private lemma coe_symmPartCLM_of_mem {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ symmSubmodule n) : (symmPartCLM n M : Matrix (Fin n) (Fin n) ℝ) = M := by
  change (1 / 2 : ℝ) • (M + Mᵀ) = M; rw [mem_symmSubmodule_iff.mp hM, ← two_smul ℝ M, smul_smul]
  norm_num
private lemma orthogonal_conj_pow {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (m : ℕ) :
    (Q * Matrix.diagonal lam * Qᵀ) ^ m = Q * Matrix.diagonal (lam ^ m) * Qᵀ := by
  induction m with
  | zero => simp [orthogonal_mul_transpose_self hQ]
  | succ m ih =>
    have hdiag : Matrix.diagonal (lam ^ m) * Matrix.diagonal lam =
        Matrix.diagonal (lam ^ (m + 1)) := by ext i j; by_cases hij : i = j <;> simp [hij, pow_succ]
    rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, orthogonal_transpose_mul_self hQ, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), hdiag]
private lemma aeval_orthogonal_conj_diagonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (d : Fin n → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Q * Matrix.diagonal d * Qᵀ) p = Q * Matrix.diagonal (p.eval ∘ d) * Qᵀ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, hp₁, hp₂, ← add_mul, ← mul_add]; congr 2; ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
      orthogonal_conj_pow hQ d k, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

/-! ### Ordered Eigenvalues and Primary Spectral Matrix Functions -/

/-- Nonincreasingly ordered eigenvalues $\lambda_1(X) \ge \dots \ge \lambda_n(X)$ of an
$n \times n$ real symmetric matrix $X \in \mathcal{S}^{n \times n}$. -/
@[expose, nolint defsWithUnderscore]
def symmEigenvalues {n : ℕ} (X : symmSubmodule n) : Fin n → ℝ :=
  (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm

/-- Unfolding identity for `symmEigenvalues`. -/
theorem symmEigenvalues_def {n : ℕ} (X : symmSubmodule n) :
    symmEigenvalues X = (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).eigenvalues₀ ∘
      Fin.cast (Fintype.card_fin n).symm := rfl

@[simp, grind =]
theorem symmEigenvalues_apply {n : ℕ} (X : symmSubmodule n) (j : Fin n) :
    symmEigenvalues X j = (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm j) := rfl

/-- The ordered eigenvalues `symmEigenvalues X` are nonincreasing (`Antitone`). -/
theorem antitone_symmEigenvalues {n : ℕ} (X : symmSubmodule n) : Antitone (symmEigenvalues X) :=
  fun _ _ hij ↦ (isHermitian_coe_symm X).eigenvalues₀_antitone (by simpa using hij)

/-- The range of `symmEigenvalues X` coincides with the real spectrum of $X$. -/
theorem range_symmEigenvalues_eq_spectrum {n : ℕ} (X : symmSubmodule n) :
    Set.range (symmEigenvalues X) = spectrum ℝ (X : Matrix (Fin n) (Fin n) ℝ) := by
  set hX : (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := isHermitian_coe_symm X
  rw [hX.spectrum_real_eq_range_eigenvalues]
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  have hcomp : symmEigenvalues X = hX.eigenvalues ∘ e := by
    ext j; simp [symmEigenvalues_apply, e, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  rw [hcomp, Set.range_comp, Equiv.range_eq_univ e, Set.image_univ]

/-- All ordered eigenvalues of $X$ lie in $I$ if and only if $\mathrm{spectrum}_{\mathbb{R}}(X)
\subseteq I$. -/
theorem forall_symmEigenvalues_mem_iff_spectrum_subset {n : ℕ}
    (X : symmSubmodule n) (I : Set ℝ) :
    (∀ j : Fin n, symmEigenvalues X j ∈ I) ↔ spectrum ℝ (X : Matrix (Fin n) (Fin n) ℝ) ⊆ I := by
  rw [← Set.range_subset_iff, range_symmEigenvalues_eq_spectrum]

/-- The Hermitian continuous functional calculus `(X : Matrix (Fin n) (Fin n) ℝ).cfc F` of a real
symmetric matrix $X$ under any real-valued function $F : \mathbb{R} \to \mathbb{R}$ is symmetric. -/
theorem mem_symmSubmodule_cfc {n : ℕ} (F : ℝ → ℝ) (X : symmSubmodule n) :
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).cfc F ∈ symmSubmodule n := by
  rw [mem_symmSubmodule_iff, Matrix.IsSymm]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc]

/-- The primary symmetric matrix function $F(X) \in \mathcal{S}^{n \times n}$ associated with a
scalar map $F : \mathbb{R} \to \mathbb{R}$ on `symmSubmodule n`. -/
@[expose, nolint defsWithUnderscore]
def matrixFun {n : ℕ} (F : ℝ → ℝ) (X : symmSubmodule n) : symmSubmodule n :=
  ⟨(Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).cfc F, mem_symmSubmodule_cfc F X⟩

/-- Unfolding identity for `matrixFun`. -/
theorem matrixFun_def {n : ℕ} (F : ℝ → ℝ) (X : symmSubmodule n) :
    matrixFun F X =
      ⟨(Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).cfc F, mem_symmSubmodule_cfc F X⟩ := rfl

@[simp, grind =]
theorem coe_matrixFun {n : ℕ} (F : ℝ → ℝ) (X : symmSubmodule n) :
    (matrixFun F X : Matrix (Fin n) (Fin n) ℝ) =
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).cfc F := rfl

/-- Spectral decomposition formula for `matrixFun`: for every orthogonal matrix $Q$ and diagonal
vector $d$ satisfying $X = Q \, \mathrm{Diag}(d) \, Q^\top$, the matrix function evaluates to
$F(X) = Q \, \mathrm{Diag}(F \circ d) \, Q^\top$. -/
theorem matrixFun_eq_orthogonal_conj_diagonal {n : ℕ} (F : ℝ → ℝ) (X : symmSubmodule n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin n → ℝ) (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal d * Qᵀ) :
    (matrixFun F X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal (F ∘ d) * Qᵀ := by
  classical set hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2
  let s : Finset ℝ := Finset.univ.image d ∪ Finset.univ.image hA.eigenvalues
  let q : ℝ[X] := Lagrange.interpolate s id F; have hq : ∀ t ∈ s, q.eval t = F t := fun t ht ↦
    Lagrange.eval_interpolate_at_node F (Set.injOn_id (s : Set ℝ)) ht
  have hd_eq : F ∘ d = q.eval ∘ d := funext fun i ↦
    (hq (d i) (Finset.mem_union_left _ (Finset.mem_image_of_mem d (Finset.mem_univ i)))).symm
  have he_eq : F ∘ hA.eigenvalues = q.eval ∘ hA.eigenvalues := funext fun i ↦
    (hq (hA.eigenvalues i)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem hA.eigenvalues (Finset.mem_univ i)))).symm
  rw [coe_matrixFun, cfc_hermitian_eq_conj, he_eq,
    ← aeval_orthogonal_conj_diagonal hA.eigenvectorUnitary.2 hA.eigenvalues q,
    ← eigUnitary_conj_diagonal hA, hX, aeval_orthogonal_conj_diagonal hQ d q, hd_eq]

/-- Independence of `matrixFun` from the chosen orthogonal spectral decomposition: any two
orthogonal diagonalizations of $X$ produce the exact same matrix $F(X)$. -/
theorem matrixFun_orthogonal_conj_indep {n : ℕ} (F : ℝ → ℝ) (X : symmSubmodule n)
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (d₁ d₂ : Fin n → ℝ) (hX₁ : (X : Matrix (Fin n) (Fin n) ℝ) = Q₁ * Matrix.diagonal d₁ * Q₁ᵀ)
    (hX₂ : (X : Matrix (Fin n) (Fin n) ℝ) = Q₂ * Matrix.diagonal d₂ * Q₂ᵀ) :
    Q₁ * Matrix.diagonal (F ∘ d₁) * Q₁ᵀ = Q₂ * Matrix.diagonal (F ∘ d₂) * Q₂ᵀ :=
  (matrixFun_eq_orthogonal_conj_diagonal F X hQ₁ d₁ hX₁).symm.trans
    (matrixFun_eq_orthogonal_conj_diagonal F X hQ₂ d₂ hX₂)

/-- Every real symmetric matrix $X \in \mathcal{S}^{n \times n}$ admits an orthogonal
diagonalization $X = Q \, \mathrm{Diag}(\lambda_1(X), \dots, \lambda_n(X)) \, Q^\top$ with its
nonincreasingly ordered eigenvalues `symmEigenvalues X`. -/
theorem exists_orthogonal_conj_symmEigenvalues {n : ℕ} (X : symmSubmodule n) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal (symmEigenvalues X) * Qᵀ := by
  set hX : (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := isHermitian_coe_symm X
  let U : Matrix (Fin n) (Fin n) ℝ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := hX.eigenvectorUnitary.2
  let σ : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  have hσ_eig : ∀ i : Fin n, hX.eigenvalues (σ i) = symmEigenvalues X i := fun i ↦ by
    simp [σ, symmEigenvalues_apply, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  let Q : Matrix (Fin n) (Fin n) ℝ := U.submatrix id σ; have hQtQ : Qᵀ * Q = 1 := by
    ext i j; simpa [Q, Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] using
      congrFun (congrFun (orthogonal_transpose_mul_self hU) (σ i)) (σ j)
  refine ⟨Q, mem_orthogonalGroup_real_iff.mpr ⟨hQtQ, mul_eq_one_comm.mpr hQtQ⟩, ?_⟩
  rw [eigUnitary_conj_diagonal hX]; ext r s; rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Q, U, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    ← hσ_eig]
  exact (Equiv.sum_comp σ fun k ↦ (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) r k *
    hX.eigenvalues k * (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) s k).symm

/-- Spectral mapping identity for `matrixFun`: the real spectrum of `matrixFun F X` equals the
image of `Set.range (symmEigenvalues X)` under $F$. -/
theorem spectrum_matrixFun {n : ℕ} (F : ℝ → ℝ) (X : symmSubmodule n) :
    spectrum ℝ (matrixFun F X : Matrix (Fin n) (Fin n) ℝ) = F '' Set.range (symmEigenvalues X) := by
  obtain ⟨Q, hQ, hX⟩ := exists_orthogonal_conj_symmEigenvalues X
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨Q, Qᵀ, orthogonal_mul_transpose_self hQ, orthogonal_transpose_mul_self hQ⟩
  have hconj : Q * Matrix.diagonal (F ∘ symmEigenvalues X) * Qᵀ =
      u.val * Matrix.diagonal (F ∘ symmEigenvalues X) * (u⁻¹).val := rfl
  rw [matrixFun_eq_orthogonal_conj_diagonal F X hQ (symmEigenvalues X) hX, hconj,
    spectrum.units_conjugate, spectrum_diagonal, Set.range_comp]

/-- Every ordered eigenvalue of `matrixFun F X` belongs to `F '' Set.range (symmEigenvalues X)`. -/
theorem symmEigenvalues_matrixFun_mem_image {n : ℕ} (F : ℝ → ℝ) (X : symmSubmodule n) (j : Fin n) :
    symmEigenvalues (matrixFun F X) j ∈ F '' Set.range (symmEigenvalues X) := by
  rw [← spectrum_matrixFun, ← range_symmEigenvalues_eq_spectrum]; exact Set.mem_range_self j

/-- If $F$ maps all real numbers into $I$, then every ordered eigenvalue of `matrixFun F X` lies
in $I$. -/
theorem symmEigenvalues_matrixFun_mem_of_forall {n : ℕ} {F : ℝ → ℝ} {I : Set ℝ}
    (hF : ∀ x : ℝ, F x ∈ I) (X : symmSubmodule n) (j : Fin n) :
    symmEigenvalues (matrixFun F X) j ∈ I := by
  rcases symmEigenvalues_matrixFun_mem_image F X j with ⟨_, ⟨i, rfl⟩, heq⟩
  exact heq ▸ hF (symmEigenvalues X i)

/-! ### Algebraic Specializations of `matrixFun` -/

/-- The matrix function associated with the identity map fixes every symmetric matrix. -/
@[simp, grind =]
theorem matrixFun_id {n : ℕ} (X : symmSubmodule n) : matrixFun (fun x ↦ x) X = X := by
  obtain ⟨Q, hQ, hX⟩ := exists_orthogonal_conj_symmEigenvalues X; refine Subtype.ext ?_
  rw [matrixFun_eq_orthogonal_conj_diagonal (fun x ↦ x) X hQ (symmEigenvalues X) hX, hX]; rfl

/-- The matrix function associated with a constant scalar $c$ evaluates to $c I_n$. -/
theorem matrixFun_const {n : ℕ} (c : ℝ) (X : symmSubmodule n) :
    (matrixFun (fun _ ↦ c) X : Matrix (Fin n) (Fin n) ℝ) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨Q, hQ, hX⟩ := exists_orthogonal_conj_symmEigenvalues X
  rw [matrixFun_eq_orthogonal_conj_diagonal (fun _ ↦ c) X hQ (symmEigenvalues X) hX]
  have hdiag : Matrix.diagonal ((fun _ : ℝ ↦ c) ∘ symmEigenvalues X) =
      c • (1 : Matrix (Fin n) (Fin n) ℝ) := by ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, orthogonal_mul_transpose_self hQ]

/-- Pointwise addition of scalar functions induces addition of `matrixFun`. -/
theorem matrixFun_add {n : ℕ} (F G : ℝ → ℝ) (X : symmSubmodule n) :
    matrixFun (fun x ↦ F x + G x) X = matrixFun F X + matrixFun G X := by
  obtain ⟨Q, hQ, hX⟩ := exists_orthogonal_conj_symmEigenvalues X; refine Subtype.ext ?_
  rw [Submodule.coe_add,
    matrixFun_eq_orthogonal_conj_diagonal (fun x ↦ F x + G x) X hQ (symmEigenvalues X) hX,
    matrixFun_eq_orthogonal_conj_diagonal F X hQ (symmEigenvalues X) hX,
    matrixFun_eq_orthogonal_conj_diagonal G X hQ (symmEigenvalues X) hX]
  have hdiag : Matrix.diagonal ((fun x ↦ F x + G x) ∘ symmEigenvalues X) =
      Matrix.diagonal (F ∘ symmEigenvalues X) + Matrix.diagonal (G ∘ symmEigenvalues X) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, mul_add, add_mul]

/-- Scalar multiplication of a scalar function induces scalar multiplication of `matrixFun`. -/
theorem matrixFun_smul {n : ℕ} (c : ℝ) (F : ℝ → ℝ) (X : symmSubmodule n) :
    matrixFun (fun x ↦ c * F x) X = c • matrixFun F X := by
  obtain ⟨Q, hQ, hX⟩ := exists_orthogonal_conj_symmEigenvalues X; refine Subtype.ext ?_
  rw [Submodule.coe_smul,
    matrixFun_eq_orthogonal_conj_diagonal (fun x ↦ c * F x) X hQ (symmEigenvalues X) hX,
    matrixFun_eq_orthogonal_conj_diagonal F X hQ (symmEigenvalues X) hX]
  have hdiag : Matrix.diagonal ((fun x ↦ c * F x) ∘ symmEigenvalues X) =
      c • Matrix.diagonal (F ∘ symmEigenvalues X) := by ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, mul_smul_comm, smul_mul_assoc]

/-- The matrix function associated with $x \mapsto x^k$ agrees with the matrix power $X^k$. -/
theorem matrixFun_pow {n : ℕ} (k : ℕ) (X : symmSubmodule n) :
    (matrixFun (fun x ↦ x ^ k) X : Matrix (Fin n) (Fin n) ℝ) =
      (X : Matrix (Fin n) (Fin n) ℝ) ^ k := by
  obtain ⟨Q, hQ, hX⟩ := exists_orthogonal_conj_symmEigenvalues X
  rw [matrixFun_eq_orthogonal_conj_diagonal (fun x ↦ x ^ k) X hQ (symmEigenvalues X) hX,
    hX, orthogonal_conj_pow hQ (symmEigenvalues X) k]; rfl

/-- The matrix function associated with `Real.exp` agrees with the matrix exponential
`NormedSpace.exp`. -/
theorem matrixFun_exp {n : ℕ} (X : symmSubmodule n) :
    (matrixFun Real.exp X : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨Q, hQ, hX⟩ := exists_orthogonal_conj_symmEigenvalues X
  let φ : (Fin n → ℝ) →+* Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun v ↦ Q * Matrix.diagonal v * Qᵀ
      map_one' := by simp [orthogonal_mul_transpose_self hQ]
      map_mul' := fun v w ↦ by
        have hdiag : Matrix.diagonal (v * w) = Matrix.diagonal v * Matrix.diagonal w := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        simp only [hdiag, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Qᵀ Q, orthogonal_transpose_mul_self hQ, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun v w ↦ by
        have hdiag : Matrix.diagonal (v + w) = Matrix.diagonal v + Matrix.diagonal w := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, mul_add, add_mul] }
  have hφ_cont : Continuous φ := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun v : Fin n → ℝ ↦ (Q * Matrix.diagonal v * Qᵀ) i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; fun_prop
  have hexp : Real.exp ∘ symmEigenvalues X = NormedSpace.exp (symmEigenvalues X) := by
    ext i; rw [Pi.exp_def, Function.comp_apply, Real.exp_eq_exp_ℝ]
  rw [matrixFun_eq_orthogonal_conj_diagonal Real.exp X hQ (symmEigenvalues X) hX, hexp, hX]
  exact NormedSpace.map_exp φ hφ_cont (symmEigenvalues X)

/-! ### Divided Differences and Diagonal Derivative Operators -/

/-- The first-order divided difference $F^{[1]}(a, b)$ of $F : \mathbb{R} \to \mathbb{R}$, equal to
$(F(b) - F(a)) / (b - a)$ for $a \ne b$ and $F'(a)$ for $a = b$. -/
@[expose, nolint defsWithUnderscore]
def firstDividedDiff (F : ℝ → ℝ) (a b : ℝ) : ℝ := dslope F a b

/-- Unfolding identity for `firstDividedDiff`. -/
@[grind =]
theorem firstDividedDiff_def (F : ℝ → ℝ) (a b : ℝ) : firstDividedDiff F a b = dslope F a b := rfl

/-- Coincident-node value of `firstDividedDiff`: $F^{[1]}(a, a) = F'(a)$. -/
@[simp]
theorem firstDividedDiff_same (F : ℝ → ℝ) (a : ℝ) : firstDividedDiff F a a = deriv F a :=
  dslope_same F a

/-- Distinct-node value of `firstDividedDiff`: $F^{[1]}(a, b) = (F(b) - F(a)) / (b - a)$. -/
theorem firstDividedDiff_of_ne (F : ℝ → ℝ) {a b : ℝ} (h : a ≠ b) :
    firstDividedDiff F a b = (F b - F a) / (b - a) := by
  rw [firstDividedDiff_def, dslope_of_ne F h.symm, slope_def_field]

/-- Symmetry of `firstDividedDiff` in its two arguments. -/
theorem firstDividedDiff_comm (F : ℝ → ℝ) (a b : ℝ) :
    firstDividedDiff F a b = firstDividedDiff F b a := by
  rcases eq_or_ne b a with rfl | h
  · rfl
  · rw [firstDividedDiff_def, firstDividedDiff_def, dslope_of_ne F h, dslope_of_ne F h.symm,
      slope_comm]

/-- The second-order divided difference $F^{[2]}(a, b, c)$ of $F : \mathbb{R} \to \mathbb{R}$,
defined for all $(a, b, c) \in \mathbb{R}^3$ via the Hermite–Genocchi simplex integral
`Lagrange.hermiteGenocchi 2 F ![a, b, c]`. -/
@[expose, nolint defsWithUnderscore]
def secondDividedDiff (F : ℝ → ℝ) (a b c : ℝ) : ℝ := Lagrange.hermiteGenocchi 2 F ![a, b, c]

/-- Unfolding identity for `secondDividedDiff`. -/
@[grind =]
theorem secondDividedDiff_def (F : ℝ → ℝ) (a b c : ℝ) :
    secondDividedDiff F a b c = Lagrange.hermiteGenocchi 2 F ![a, b, c] := rfl

/-- Coincident-node collapse of `secondDividedDiff`: $F^{[2]}(a, a, a) = \tfrac{1}{2} F''(a)$. -/
@[simp]
theorem secondDividedDiff_same (F : ℝ → ℝ) (a : ℝ) :
    secondDividedDiff F a a a = (1 / 2 : ℝ) * iteratedDeriv 2 F a := by
  have hconst : (![a, a, a] : Fin 3 → ℝ) = fun _ ↦ a := by ext i; fin_cases i <;> rfl
  rw [secondDividedDiff_def, hconst, Lagrange.hermiteGenocchi_const_nodes]; norm_num [Nat.factorial]

/-- Symmetry of `secondDividedDiff` under swapping the first two nodes. -/
theorem secondDividedDiff_comm₁₂ (F : ℝ → ℝ) (a b c : ℝ) :
    secondDividedDiff F a b c = secondDividedDiff F b a c := by
  have hperm : (![b, a, c] : Fin 3 → ℝ) = ![a, b, c] ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [secondDividedDiff_def, secondDividedDiff_def, hperm, Lagrange.hermiteGenocchi_comp_perm]

/-- Symmetry of `secondDividedDiff` under swapping the last two nodes. -/
theorem secondDividedDiff_comm₂₃ (F : ℝ → ℝ) (a b c : ℝ) :
    secondDividedDiff F a b c = secondDividedDiff F a c b := by
  have hperm : (![a, c, b] : Fin 3 → ℝ) = ![a, b, c] ∘ Equiv.swap 1 2 := by
    ext i; fin_cases i <;> rfl
  rw [secondDividedDiff_def, secondDividedDiff_def, hperm, Lagrange.hermiteGenocchi_comp_perm]

/-- Symmetry of `secondDividedDiff` under swapping the first and third nodes. -/
theorem secondDividedDiff_comm₁₃ (F : ℝ → ℝ) (a b c : ℝ) :
    secondDividedDiff F a b c = secondDividedDiff F c b a := by
  have hperm : (![c, b, a] : Fin 3 → ℝ) = ![a, b, c] ∘ Equiv.swap 0 2 := by
    ext i; fin_cases i <;> rfl
  rw [secondDividedDiff_def, secondDividedDiff_def, hperm, Lagrange.hermiteGenocchi_comp_perm]

/-- For $F \in C^2(\mathbb{R})$ and pairwise distinct nodes $a, b, c$, `secondDividedDiff F a b c`
coincides with the classical Lagrange divided difference `Lagrange.dividedDiff ![a, b, c] F`. -/
theorem secondDividedDiff_eq_dividedDiff {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    secondDividedDiff F a b c = Lagrange.dividedDiff ![a, b, c] F := by
  have hinj : Function.Injective (![a, b, c] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  exact (Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff hF hinj).symm

private lemma hermiteGenocchi_one_eq_firstDividedDiff {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (a b : ℝ) : Lagrange.hermiteGenocchi 1 F ![a, b] = firstDividedDiff F a b := by
  rcases eq_or_ne a b with rfl | hne
  · have hconst : (![a, a] : Fin 2 → ℝ) = fun _ ↦ a := by ext i; fin_cases i <;> rfl
    rw [hconst, Lagrange.hermiteGenocchi_const_nodes, firstDividedDiff_same, iteratedDeriv_one]
    simp
  · have hinj : Function.Injective (![a, b] : Fin 2 → ℝ) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    rw [← Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff hF hinj,
      firstDividedDiff_of_ne F hne, ← Lagrange.dividedDiffVec_eq_dividedDiff,
      Lagrange.dividedDiffVec_apply, Fin.sum_univ_two]
    have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [her0, her1, Finset.prod_singleton, Finset.prod_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hne.symm, sub_ne_zero.mpr hne]; ring

/-- Divided-difference recurrence $(c - a) \, F^{[2]}(a, b, c) = F^{[1]}(b, c) - F^{[1]}(a, b)$
holding for all $a, b, c \in \mathbb{R}$ whenever $F \in C^2(\mathbb{R})$. -/
theorem sub_mul_secondDividedDiff {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (a b c : ℝ) :
    (c - a) * secondDividedDiff F a b c = firstDividedDiff F b c - firstDividedDiff F a b := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hderiv_diff : Differentiable ℝ (deriv F) := by
    simpa only [iteratedDeriv_one] using
      hF.differentiable_iteratedDeriv 1 (by norm_num : (1 : WithTop ℕ∞) < 2)
  have hstep := Lagrange.sub_smul_simplexAverage_deriv_tail_init (m := 1) (U := Set.univ)
    convex_univ (x := ![a, b, c]) (fun _ ↦ Set.mem_univ _) (h := deriv F) (h' := iteratedDeriv 2 F)
    (fun t _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hderiv_diff t).hasDerivAt.hasDerivWithinAt)
    (hF.continuous_iteratedDeriv 2 le_rfl).continuousOn
  have htail : Fin.tail (![a, b, c] : Fin 3 → ℝ) = ![b, c] := by ext i; fin_cases i <;> rfl
  have hinit : Fin.init (![a, b, c] : Fin 3 → ℝ) = ![a, b] := by ext i; fin_cases i <;> rfl
  have hlast : (![a, b, c] : Fin 3 → ℝ) (Fin.last (1 + 1)) = c := rfl
  rw [hlast] at hstep
  simpa only [Nat.reduceAdd, Matrix.cons_val_zero, smul_eq_mul, secondDividedDiff_def,
    Lagrange.hermiteGenocchi_apply, htail, hinit, ← iteratedDeriv_one,
    ← Lagrange.hermiteGenocchi_apply, hermiteGenocchi_one_eq_firstDividedDiff hF1] using hstep

/-- Diagonal first-order directional derivative operator
$DF(\Lambda)[K] = \sum_{i, j} F^{[1]}(\lambda_i, \lambda_j) E_{ii} K E_{jj}$. -/
@[expose, nolint defsWithUnderscore]
def diagFirstDeriv {n : ℕ} (F : ℝ → ℝ) (lam : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    firstDividedDiff F (lam i) (lam j) • (Matrix.single i i 1 * K * Matrix.single j j 1)

/-- Unfolding identity for `diagFirstDeriv`. -/
theorem diagFirstDeriv_def {n : ℕ} (F : ℝ → ℝ) (lam : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : diagFirstDeriv F lam K = ∑ i : Fin n, ∑ j : Fin n,
      firstDividedDiff F (lam i) (lam j) • (Matrix.single i i 1 * K * Matrix.single j j 1) := rfl

@[simp, grind =]
theorem diagFirstDeriv_apply {n : ℕ} (F : ℝ → ℝ) (lam : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    diagFirstDeriv F lam K i j = firstDividedDiff F (lam i) (lam j) * K i j := by
  rw [diagFirstDeriv_def, Matrix.sum_apply, Finset.sum_eq_single i]
  · rw [Matrix.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · simp
  · intro a _ hai; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
  · simp

/-- Diagonal second-order directional derivative operator
$D^2 F(\Lambda)[K, K] = \sum_{i, j, k} F^{[2]}(\lambda_i, \lambda_j, \lambda_k)
E_{ii} K E_{jj} K E_{kk}$. -/
@[expose, nolint defsWithUnderscore]
def diagSecondDeriv {n : ℕ} (F : ℝ → ℝ) (lam : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, secondDividedDiff F (lam i) (lam j) (lam k) •
    (Matrix.single i i 1 * K * Matrix.single j j 1 * K * Matrix.single k k 1)

/-- Unfolding identity for `diagSecondDeriv`. -/
theorem diagSecondDeriv_def {n : ℕ} (F : ℝ → ℝ) (lam : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : diagSecondDeriv F lam K =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, secondDividedDiff F (lam i) (lam j) (lam k) •
        (Matrix.single i i 1 * K * Matrix.single j j 1 * K * Matrix.single k k 1) := rfl

@[simp, grind =]
theorem diagSecondDeriv_apply {n : ℕ} (F : ℝ → ℝ) (lam : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    diagSecondDeriv F lam K i k =
      ∑ j : Fin n, secondDividedDiff F (lam i) (lam j) (lam k) * K i j * K j k := by
  rw [diagSecondDeriv_def, Matrix.sum_apply, Finset.sum_eq_single i]
  · rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sum_apply, Finset.sum_eq_single k]
    · simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_assoc]
    · intro c _ hck; simp [hck]
    · simp
  · intro a _ hai; rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hai]
  · simp

/-! ### Private Second-Order Fréchet Calculus Machinery for `matrixFun` -/

private lemma contDiff_poly_eval (p : ℝ[X]) {k : WithTop ℕ∞} : ContDiff ℝ k p.eval := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => convert hp₁.add hp₂ using 1; ext x; simp
  | monomial r c => convert (contDiff_const (c := c)).mul (contDiff_id.pow r) using 1; ext x; simp
private lemma dslope_pow_real (r : ℕ) (a b : ℝ) :
    dslope (fun x : ℝ ↦ x ^ r) a b = ∑ k ∈ Finset.range r, a ^ k * b ^ (r - 1 - k) := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same, deriv_pow_field]
    rcases r with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl fun k hk ↦ (pow_add b k (m - k)).symm.trans
        (by rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))])]; simp
  · rw [dslope_of_ne _ hne, slope_def_field, div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination geom_sum₂_mul a b r
private lemma tendsto_secondDividedDiff_mid {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (u w : ℝ) :
    Tendsto (fun m : ℕ ↦ secondDividedDiff F u (u + 1 / ((m : ℝ) + 1)) w) atTop
      (𝓝 (secondDividedDiff F u u w)) := by
  have h2_cont : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 le_rfl
  let lo : ℝ := min u w - 1; let hi : ℝ := max (u + 1) w + 1
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    h2_cont.continuousOn
  have hmem_Icc (m : ℕ) (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ TauCeti.fullSimplex 2) :
      Lagrange.simplexBarycenter ![u, u + 1 / ((m : ℝ) + 1), w] z ∈ Set.Icc lo hi := by
    refine (convex_Icc lo hi).convexHull_subset_iff.mpr ?_
      (Lagrange.simplexBarycenter_mem_convexHull ![u, u + 1 / ((m : ℝ) + 1), w] hz)
    rintro _ ⟨i, rfl⟩; have hfrac0 : 0 ≤ (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    have hfrac1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hu : lo ≤ u ∧ u + (1 : ℝ) / ((m : ℝ) + 1) ≤ hi ∧ lo ≤ w ∧ w ≤ hi :=
      ⟨by linarith [min_le_left u w], by linarith [le_max_left (u + 1) w],
        by linarith [min_le_right u w], by linarith [le_max_right (u + 1) w]⟩
    fin_cases i <;> dsimp
    · exact ⟨hu.1, by linarith [hu.2.1]⟩
    · exact ⟨by linarith [hu.1], hu.2.1⟩
    · exact ⟨hu.2.2.1, hu.2.2.2⟩
  simp only [secondDividedDiff_def, Lagrange.hermiteGenocchi_apply, Lagrange.simplexAverage_apply]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun _ ↦
    (Lagrange.integrableOn_comp_simplexBarycenter h2_cont.continuousOn).aestronglyMeasurable)
    (integrableOn_const (TauCeti.isCompact_fullSimplex 2).measure_lt_top.ne) ?_ ?_
  · intro m; filter_upwards [ae_restrict_mem (TauCeti.isClosed_fullSimplex 2).measurableSet] with
      z hz; exact hB _ (hmem_Icc m z hz)
  · filter_upwards [ae_restrict_mem (TauCeti.isClosed_fullSimplex 2).measurableSet] with z _
    have hvm : Tendsto (fun m : ℕ ↦ u + 1 / ((m : ℝ) + 1)) atTop (𝓝 u) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hbary : Tendsto (fun m : ℕ ↦ Lagrange.simplexBarycenter ![u, u + 1 / ((m : ℝ) + 1), w] z)
        atTop (𝓝 (Lagrange.simplexBarycenter ![u, u, w] z)) := by
      simp only [Lagrange.simplexBarycenter_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_two,
        smul_eq_mul]
      exact tendsto_const_nhds.add ((tendsto_const_nhds.mul hvm).add tendsto_const_nhds)
    exact (h2_cont.tendsto _).comp hbary
private lemma sum_dslope_pow_mul_pow (r : ℕ) (u v w : ℝ) :
    ∑ k ∈ Finset.range r, dslope (fun x : ℝ ↦ x ^ k) u v * w ^ (r - 1 - k) =
      secondDividedDiff (fun x : ℝ ↦ x ^ r) u v w := by
  have hmul_sub (a b c : ℝ) :
      (b - a) * (∑ k ∈ Finset.range r, dslope (fun x : ℝ ↦ x ^ k) a b * c ^ (r - 1 - k)) =
        (b - a) * secondDividedDiff (fun x : ℝ ↦ x ^ r) a b c := by
    have hterm : ∀ k ∈ Finset.range r,
        (b - a) * (dslope (fun x : ℝ ↦ x ^ k) a b * c ^ (r - 1 - k)) =
          b ^ k * c ^ (r - 1 - k) - a ^ k * c ^ (r - 1 - k) := fun k _ ↦ by
      have hd : (b - a) * dslope (fun x : ℝ ↦ x ^ k) a b = b ^ k - a ^ k := by
        rcases eq_or_ne b a with rfl | hne; · simp
        rw [dslope_of_ne _ hne, slope_def_field, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
      rw [← mul_assoc, hd, sub_mul]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      ← dslope_pow_real r b c, ← dslope_pow_real r a c, ← firstDividedDiff_def,
      ← firstDividedDiff_def, firstDividedDiff_comm _ b c,
      ← sub_mul_secondDividedDiff (contDiff_fun_id.pow r) a c b, secondDividedDiff_comm₂₃]
  have hne_case : ∀ {a b : ℝ} (c : ℝ), a ≠ b →
      ∑ k ∈ Finset.range r, dslope (fun x : ℝ ↦ x ^ k) a b * c ^ (r - 1 - k) =
        secondDividedDiff (fun x : ℝ ↦ x ^ r) a b c := fun c hne ↦
    mul_left_cancel₀ (sub_ne_zero.mpr hne.symm) (hmul_sub _ _ c)
  rcases ne_or_eq u v with hne | rfl; · exact hne_case w hne
  have hvm : Tendsto (fun m : ℕ ↦ u + 1 / ((m : ℝ) + 1)) atTop (𝓝 u) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim1 : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range r,
        dslope (fun x : ℝ ↦ x ^ k) u (u + 1 / ((m : ℝ) + 1)) * w ^ (r - 1 - k))
      atTop (𝓝 (∑ k ∈ Finset.range r, dslope (fun x : ℝ ↦ x ^ k) u u * w ^ (r - 1 - k))) := by
    simp_rw [dslope_pow_real]; have hcont : Continuous (fun v : ℝ ↦ ∑ k ∈ Finset.range r,
      (∑ j ∈ Finset.range k, u ^ j * v ^ (k - 1 - j)) * w ^ (r - 1 - k)) := by fun_prop
    exact (hcont.tendsto u).comp hvm
  have heq : (fun m : ℕ ↦ ∑ k ∈ Finset.range r,
      dslope (fun x : ℝ ↦ x ^ k) u (u + 1 / ((m : ℝ) + 1)) * w ^ (r - 1 - k)) =
      fun m : ℕ ↦ secondDividedDiff (fun x : ℝ ↦ x ^ r) u (u + 1 / ((m : ℝ) + 1)) w :=
    funext fun m ↦ hne_case w (ne_of_lt (lt_add_of_pos_right u (by positivity)))
  exact tendsto_nhds_unique hlim1 (heq ▸ tendsto_secondDividedDiff_mid (contDiff_fun_id.pow r) u w)
private lemma sum_pow_mul_dslope_pow (r : ℕ) (u v w : ℝ) :
    ∑ k ∈ Finset.range r, u ^ k * dslope (fun x : ℝ ↦ x ^ (r - 1 - k)) v w =
      secondDividedDiff (fun x : ℝ ↦ x ^ r) u v w := by
  rcases r with _ | m
  · simp [secondDividedDiff_def, Lagrange.hermiteGenocchi_apply, iteratedDeriv_succ]
  simp only [Nat.add_sub_cancel]
  rw [← Finset.sum_range_reflect (fun k ↦ u ^ k * dslope (fun x : ℝ ↦ x ^ (m - k)) v w) (m + 1)]
  simp only [Nat.add_sub_cancel]; have hcongr : ∑ j ∈ Finset.range (m + 1),
      u ^ (m - j) * dslope (fun x : ℝ ↦ x ^ (m - (m - j))) v w =
      ∑ j ∈ Finset.range (m + 1), dslope (fun x : ℝ ↦ x ^ j) v w * u ^ (m - j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm]
  have hprev : ∑ j ∈ Finset.range (m + 1), dslope (fun x : ℝ ↦ x ^ j) v w * u ^ (m - j) =
      secondDividedDiff (fun x : ℝ ↦ x ^ (m + 1)) v w u := by
    simpa only [Nat.add_sub_cancel] using sum_dslope_pow_mul_pow (m + 1) v w u
  rw [hcongr, hprev, secondDividedDiff_comm₂₃, secondDividedDiff_comm₁₂]
private def diagSecondDerivBilin {n : ℕ} (F : ℝ → ℝ) (lam : Fin n → ℝ)
    (K₁ K₂ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦
  ∑ j : Fin n, secondDividedDiff F (lam i) (lam j) (lam k) * (K₁ i j * K₂ j k + K₂ i j * K₁ j k)
@[simp] private lemma diagSecondDerivBilin_apply {n : ℕ} (F : ℝ → ℝ) (lam : Fin n → ℝ)
    (K₁ K₂ : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    diagSecondDerivBilin F lam K₁ K₂ i k = ∑ j : Fin n,
      secondDividedDiff F (lam i) (lam j) (lam k) * (K₁ i j * K₂ j k + K₂ i j * K₁ j k) := rfl
private lemma diagSecondDerivBilin_self {n : ℕ} (F : ℝ → ℝ) (lam : Fin n → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    diagSecondDerivBilin F lam K K = (2 : ℝ) • diagSecondDeriv F lam K := by
  ext i k; simp only [diagSecondDerivBilin_apply, diagSecondDeriv_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma conj_transpose_symm_entry {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (H : symmSubmodule n) (i j : Fin n) :
    (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) i j =
      (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) j i := by
  have h : (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q)ᵀ = Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q :=
    by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_coe_symm,
      Matrix.mul_assoc]
  rw [← Matrix.transpose_apply (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) j i, h]
private lemma mem_symmSubmodule_conj_diagFirstDeriv {n : ℕ} (F : ℝ → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (lam : Fin n → ℝ) (H : symmSubmodule n) :
    Q * diagFirstDeriv F lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ ∈ symmSubmodule n := by
  rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mul_assoc]
  congr 2; ext i j; simp only [Matrix.transpose_apply, diagFirstDeriv_apply]
  rw [firstDividedDiff_comm, conj_transpose_symm_entry Q H j i]
private lemma mem_symmSubmodule_conj_diagSecondDerivBilin {n : ℕ} (F : ℝ → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (lam : Fin n → ℝ) (H₁ H₂ : symmSubmodule n) :
    Q * diagSecondDerivBilin F lam (Qᵀ * (H₁ : Matrix (Fin n) (Fin n) ℝ) * Q)
      (Qᵀ * (H₂ : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ ∈ symmSubmodule n := by
  rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mul_assoc]; congr 2; ext i k
  simp only [Matrix.transpose_apply, diagSecondDerivBilin_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [secondDividedDiff_comm₁₃,
    conj_transpose_symm_entry Q H₁ k j, conj_transpose_symm_entry Q H₁ j i,
    conj_transpose_symm_entry Q H₂ k j, conj_transpose_symm_entry Q H₂ j i]; ring
private def matrixFirstDerivCLM {n : ℕ} (F : ℝ → ℝ) (Y : symmSubmodule n) :
    symmSubmodule n →L[ℝ] symmSubmodule n :=
  let hY := isHermitian_coe_symm Y; let U : Matrix (Fin n) (Fin n) ℝ := hY.eigenvectorUnitary
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦
        ⟨U * diagFirstDeriv F hY.eigenvalues (Uᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * U) * Uᵀ,
         mem_symmSubmodule_conj_diagFirstDeriv F hY.eigenvalues H⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add]; rw [← add_mul, ← mul_add]; congr 2; ext i j
        simp only [diagFirstDeriv_apply, mul_add, add_mul, Matrix.add_apply]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [Submodule.coe_smul, RingHom.id_apply]; rw [← smul_mul_assoc, ← mul_smul_comm]
        congr 2; ext i j; simp only [diagFirstDeriv_apply, mul_smul_comm, smul_mul_assoc,
          Matrix.smul_apply, smul_eq_mul]; ring }
private lemma coe_matrixFirstDerivCLM_apply {n : ℕ} (F : ℝ → ℝ) (Y H : symmSubmodule n) :
    (matrixFirstDerivCLM F Y H : Matrix (Fin n) (Fin n) ℝ) =
      let hY := isHermitian_coe_symm Y; let U : Matrix (Fin n) (Fin n) ℝ := hY.eigenvectorUnitary
      U * diagFirstDeriv F hY.eigenvalues (Uᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * U) * Uᵀ := rfl
private def matrixSecondDerivCLM {n : ℕ} (F : ℝ → ℝ) (Y : symmSubmodule n) :
    symmSubmodule n →L[ℝ] (symmSubmodule n →L[ℝ] symmSubmodule n) :=
  let hY := isHermitian_coe_symm Y; let U : Matrix (Fin n) (Fin n) ℝ := hY.eigenvectorUnitary
  LinearMap.toContinuousLinearMap
    { toFun := fun H₁ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun H₂ ↦
            ⟨U * diagSecondDerivBilin F hY.eigenvalues (Uᵀ * (H₁ : Matrix (Fin n) (Fin n) ℝ) * U)
              (Uᵀ * (H₂ : Matrix (Fin n) (Fin n) ℝ) * U) * Uᵀ,
             mem_symmSubmodule_conj_diagSecondDerivBilin F hY.eigenvalues H₁ H₂⟩
          map_add' := fun _ _ ↦ Subtype.ext <| by
            simp only [Submodule.coe_add]; rw [← add_mul, ← mul_add]; congr 2; ext i k
            simp only [diagSecondDerivBilin_apply, mul_add, add_mul, Matrix.add_apply,
              ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          map_smul' := fun _ _ ↦ Subtype.ext <| by
            simp only [Submodule.coe_smul, RingHom.id_apply]; rw [← smul_mul_assoc,
              ← mul_smul_comm]; congr 2; ext i k; simp only [diagSecondDerivBilin_apply,
              mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ Subtype.ext <| by
        change U * _ * Uᵀ = U * _ * Uᵀ + U * _ * Uᵀ
        simp only [Submodule.coe_add]; rw [← add_mul, ← mul_add]; congr 2; ext i k
        simp only [diagSecondDerivBilin_apply, mul_add, add_mul, Matrix.add_apply,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' := fun r _ ↦ ContinuousLinearMap.ext fun _ ↦ Subtype.ext <| by
        change U * _ * Uᵀ = r • (U * _ * Uᵀ); simp only [Submodule.coe_smul]
        rw [← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext i k
        simp only [diagSecondDerivBilin_apply, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
private lemma coe_matrixSecondDerivCLM_apply {n : ℕ} (F : ℝ → ℝ) (Y H₁ H₂ : symmSubmodule n) :
    (matrixSecondDerivCLM F Y H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) =
      let hY := isHermitian_coe_symm Y; let U : Matrix (Fin n) (Fin n) ℝ := hY.eigenvectorUnitary
      U * diagSecondDerivBilin F hY.eigenvalues (Uᵀ * (H₁ : Matrix (Fin n) (Fin n) ℝ) * U)
        (Uᵀ * (H₂ : Matrix (Fin n) (Fin n) ℝ) * U) * Uᵀ := rfl
private lemma orthogonal_intertwiner_eigenvalues {n : ℕ} {U Q : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {μ lam : Fin n → ℝ} (hUQ : U * Matrix.diagonal μ * Uᵀ = Q * Matrix.diagonal lam * Qᵀ)
    {a i : Fin n} (hWai : (Uᵀ * Q) a i ≠ 0) : μ a = lam i := by
  have hcomm : Matrix.diagonal μ * (Uᵀ * Q) = (Uᵀ * Q) * Matrix.diagonal lam := by
    have h1 : Uᵀ * (U * Matrix.diagonal μ * Uᵀ) * Q = Matrix.diagonal μ * (Uᵀ * Q) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, orthogonal_transpose_mul_self hU, Matrix.one_mul]
    have h2 : Uᵀ * (Q * Matrix.diagonal lam * Qᵀ) * Q = (Uᵀ * Q) * Matrix.diagonal lam := by
      simp only [Matrix.mul_assoc]; rw [orthogonal_transpose_mul_self hQ, Matrix.mul_one]
    rw [← h1, hUQ, h2]
  have h := congrFun (congrFun hcomm a) i; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h)).resolve_right hWai)
private lemma matrixFirstDerivCLM_eq_conj {n : ℕ} (F : ℝ → ℝ) (X H : symmSubmodule n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (hX_eq : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    (matrixFirstDerivCLM F X H : Matrix (Fin n) (Fin n) ℝ) =
      Q * diagFirstDeriv F lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ := by
  set hX := isHermitian_coe_symm X; let U : Matrix (Fin n) (Fin n) ℝ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := hX.eigenvectorUnitary.2
  have hUQ := (eigUnitary_conj_diagonal hX).symm.trans hX_eq
  set W : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Q with hW_def
  set K : Matrix (Fin n) (Fin n) ℝ := Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q
  have hUW : U * W = Q := by
    rw [hW_def, ← Matrix.mul_assoc, orthogonal_mul_transpose_self hU, Matrix.one_mul]
  have hWtUt : Wᵀ * Uᵀ = Qᵀ := by rw [← Matrix.transpose_mul, hUW]
  have hK_rel : Uᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * U = W * K * Wᵀ := by
    dsimp only [K]; rw [hW_def]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q Qᵀ, orthogonal_mul_transpose_self hQ,
      Matrix.one_mul, ← Matrix.mul_assoc Q Qᵀ, orthogonal_mul_transpose_self hQ, Matrix.one_mul]
  have hD : diagFirstDeriv F hX.eigenvalues (W * K * Wᵀ) = W * diagFirstDeriv F lam K * Wᵀ := by
    ext a b; simp only [diagFirstDeriv_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases haj : W a j = 0; · simp [haj]
    by_cases hbi : W b i = 0; · simp [hbi]
    rw [orthogonal_intertwiner_eigenvalues hU hQ hUQ haj,
      orthogonal_intertwiner_eigenvalues hU hQ hUQ hbi]; ring
  rw [coe_matrixFirstDerivCLM_apply]; dsimp only; change U * diagFirstDeriv F _ _ * Uᵀ = _
  rw [hK_rel, hD]; simp only [← Matrix.mul_assoc]; rw [hUW]; simp only [Matrix.mul_assoc, hWtUt]
private lemma matrixSecondDerivCLM_eq_conj {n : ℕ} (F : ℝ → ℝ) (X H₁ H₂ : symmSubmodule n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (hX_eq : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    (matrixSecondDerivCLM F X H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) =
      Q * diagSecondDerivBilin F lam (Qᵀ * (H₁ : Matrix (Fin n) (Fin n) ℝ) * Q)
        (Qᵀ * (H₂ : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ := by
  set hX := isHermitian_coe_symm X; let U : Matrix (Fin n) (Fin n) ℝ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := hX.eigenvectorUnitary.2
  have hUQ := (eigUnitary_conj_diagonal hX).symm.trans hX_eq
  set W : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Q with hW_def
  have hUW : U * W = Q := by
    rw [hW_def, ← Matrix.mul_assoc, orthogonal_mul_transpose_self hU, Matrix.one_mul]
  have hWtUt : Wᵀ * Uᵀ = Qᵀ := by rw [← Matrix.transpose_mul, hUW]
  have hWtW : Wᵀ * W = 1 := by
    rw [hW_def]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ Q, orthogonal_mul_transpose_self hU, Matrix.one_mul,
      orthogonal_transpose_mul_self hQ]
  have hK_rel (M : Matrix (Fin n) (Fin n) ℝ) : Uᵀ * M * U = W * (Qᵀ * M * Q) * Wᵀ := by
    rw [hW_def]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, orthogonal_mul_transpose_self hQ, Matrix.one_mul,
      ← Matrix.mul_assoc Q Qᵀ, orthogonal_mul_transpose_self hQ, Matrix.one_mul]
  have hprod (A B : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) :
      ∑ b : Fin n, secondDividedDiff F (hX.eigenvalues a) (hX.eigenvalues b) (hX.eigenvalues c) *
        ((W * A * Wᵀ) a b * (W * B * Wᵀ) b c) = ∑ k : Fin n, (∑ i : Fin n, W a i *
        (∑ j : Fin n, secondDividedDiff F (lam i) (lam j) (lam k) * (A i j * B j k))) * W c k := by
    have h1 (b : Fin n) :
        secondDividedDiff F (hX.eigenvalues a) (hX.eigenvalues b) (hX.eigenvalues c) *
          ((W * A * Wᵀ) a b * (W * B * Wᵀ) b c) = ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (secondDividedDiff F (hX.eigenvalues a) (lam j₁) (hX.eigenvalues c) *
            ((W * A) a j₁ * (B * Wᵀ) j₂ c)) * (W b j₁ * W b j₂) := by
      rw [Matrix.mul_assoc W B Wᵀ, Matrix.mul_apply (M := W * A) (N := Wᵀ),
        Matrix.mul_apply (M := W) (N := B * Wᵀ)]
      simp only [Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      by_cases hbj : W b j₁ = 0; · simp [hbj]
      rw [orthogonal_intertwiner_eigenvalues hU hQ hUQ hbj]; ring
    simp_rw [h1]; rw [Finset.sum_comm]; have h2 : ∑ j₁ : Fin n, ∑ b : Fin n, ∑ j₂ : Fin n,
          (secondDividedDiff F (hX.eigenvalues a) (lam j₁) (hX.eigenvalues c) *
            ((W * A) a j₁ * (B * Wᵀ) j₂ c)) * (W b j₁ * W b j₂) =
        ∑ j : Fin n, secondDividedDiff F (hX.eigenvalues a) (lam j) (hX.eigenvalues c) *
          ((W * A) a j * (B * Wᵀ) j c) := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; rw [Finset.sum_comm]
      have horth (j₂ : Fin n) :
          ∑ b : Fin n, W b j₁ * W b j₂ = (1 : Matrix (Fin n) (Fin n) ℝ) j₁ j₂ := by
        rw [← hWtW, Matrix.mul_apply]; simp [Matrix.transpose_apply]
      simp_rw [← Finset.mul_sum, horth]; rw [Finset.sum_eq_single j₁]
      · simp
      · intro j₂ _ hj₂; simp [Matrix.one_apply_ne' hj₂]
      · simp
    rw [h2]
    have h3 (j : Fin n) : secondDividedDiff F (hX.eigenvalues a) (lam j) (hX.eigenvalues c) *
          ((W * A) a j * (B * Wᵀ) j c) = ∑ k : Fin n, ∑ i : Fin n,
          W a i * (secondDividedDiff F (lam i) (lam j) (lam k) * (A i j * B j k)) * W c k := by
      rw [Matrix.mul_apply (M := W) (N := A), Matrix.mul_apply (M := B) (N := Wᵀ)]
      simp only [Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hai : W a i = 0; · simp [hai]
      by_cases hck : W c k = 0; · simp [hck]
      rw [orthogonal_intertwiner_eigenvalues hU hQ hUQ hai,
        orthogonal_intertwiner_eigenvalues hU hQ hUQ hck]; ring
    simp_rw [h3]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  set K₁ := Qᵀ * (H₁ : Matrix (Fin n) (Fin n) ℝ) * Q
  set K₂ := Qᵀ * (H₂ : Matrix (Fin n) (Fin n) ℝ) * Q
  have hD : diagSecondDerivBilin F hX.eigenvalues (W * K₁ * Wᵀ) (W * K₂ * Wᵀ) =
      W * diagSecondDerivBilin F lam K₁ K₂ * Wᵀ := by
    ext a c; rw [diagSecondDerivBilin_apply]; simp_rw [mul_add]
    rw [Finset.sum_add_distrib, hprod K₁ K₂ a c, hprod K₂ K₁ a c, ← Finset.sum_add_distrib,
      Matrix.mul_apply (M := W * diagSecondDerivBilin F lam K₁ K₂) (N := Wᵀ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply, ← add_mul, Matrix.mul_apply (M := W), ← Finset.sum_add_distrib]
    refine congrArg (· * W c k) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← mul_add, diagSecondDerivBilin_apply, ← Finset.sum_add_distrib]
    exact congrArg (W a i * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [coe_matrixSecondDerivCLM_apply]; dsimp only
  change U * diagSecondDerivBilin F hX.eigenvalues (Uᵀ * (H₁ : Matrix (Fin n) (Fin n) ℝ) * U)
    (Uᵀ * (H₂ : Matrix (Fin n) (Fin n) ℝ) * U) * Uᵀ = _
  rw [hK_rel, hK_rel, hD]; simp only [← Matrix.mul_assoc]; rw [hUW]
  simp only [Matrix.mul_assoc, hWtUt]
private lemma norm_matrixFirstDerivCLM_sub_le {n : ℕ} (F G : ℝ → ℝ) (Y : symmSubmodule n)
    {C : ℝ} (hC : 0 ≤ C) (hFG : ∀ i j : Fin n, let hY := isHermitian_coe_symm Y
      |firstDividedDiff F (hY.eigenvalues i) (hY.eigenvalues j) -
        firstDividedDiff G (hY.eigenvalues i) (hY.eigenvalues j)| ≤ C) :
    ‖matrixFirstDerivCLM F Y - matrixFirstDerivCLM G Y‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun H ↦ ?_
  set hY := isHermitian_coe_symm Y; let Q : Matrix (Fin n) (Fin n) ℝ := hY.eigenvectorUnitary
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := hY.eigenvectorUnitary.2
  set K := Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q
  change ‖Q * diagFirstDeriv F hY.eigenvalues K * Qᵀ -
    Q * diagFirstDeriv G hY.eigenvalues K * Qᵀ‖ ≤ C * ‖(H : Matrix (Fin n) (Fin n) ℝ)‖
  rw [show Q * diagFirstDeriv F hY.eigenvalues K * Qᵀ - Q * diagFirstDeriv G hY.eigenvalues K * Qᵀ =
      Q * (diagFirstDeriv F hY.eigenvalues K - diagFirstDeriv G hY.eigenvalues K) * Qᵀ by
        rw [← sub_mul, ← mul_sub], frobenius_norm_conj_orthogonal hQ]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, mul_pow,
    ← frobenius_norm_conj_transpose_orthogonal hQ (H : Matrix (Fin n) (Fin n) ℝ),
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, diagFirstDeriv_apply, ← sub_mul]
  let d := firstDividedDiff F (hY.eigenvalues i) (hY.eigenvalues j) -
    firstDividedDiff G (hY.eigenvalues i) (hY.eigenvalues j)
  have hsq : d ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hFG i j) 2
  exact (show (d * K i j) * (d * K i j) = d ^ 2 * (K i j * K i j) by ring).trans_le
    (mul_le_mul_of_nonneg_right hsq (mul_self_nonneg _))
private lemma norm_matrixSecondDerivCLM_sub_le {n : ℕ} (F G : ℝ → ℝ) (Y : symmSubmodule n)
    {C : ℝ} (hC : 0 ≤ C) (hFG : ∀ i j k : Fin n, let hY := isHermitian_coe_symm Y
      |secondDividedDiff F (hY.eigenvalues i) (hY.eigenvalues j) (hY.eigenvalues k) -
        secondDividedDiff G (hY.eigenvalues i) (hY.eigenvalues j) (hY.eigenvalues k)| ≤ C) :
    ‖matrixSecondDerivCLM F Y - matrixSecondDerivCLM G Y‖ ≤ 2 * (n : ℝ) ^ 2 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H₂ ↦ ?_
  set hY := isHermitian_coe_symm Y; let Q : Matrix (Fin n) (Fin n) ℝ := hY.eigenvectorUnitary
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := hY.eigenvectorUnitary.2
  set K₁ := Qᵀ * (H₁ : Matrix (Fin n) (Fin n) ℝ) * Q
  set K₂ := Qᵀ * (H₂ : Matrix (Fin n) (Fin n) ℝ) * Q
  let n₁ := ‖H₁‖; let n₂ := ‖H₂‖
  have hK₁_norm : ‖K₁‖ = n₁ := frobenius_norm_conj_transpose_orthogonal hQ _
  have hK₂_norm : ‖K₂‖ = n₂ := frobenius_norm_conj_transpose_orthogonal hQ _
  rw [sub_apply, sub_apply, ← Submodule.norm_coe (_ - _), Submodule.coe_sub,
    coe_matrixSecondDerivCLM_apply, coe_matrixSecondDerivCLM_apply]; dsimp only
  rw [show Q * diagSecondDerivBilin F hY.eigenvalues K₁ K₂ * Qᵀ -
        Q * diagSecondDerivBilin G hY.eigenvalues K₁ K₂ * Qᵀ =
      Q * (diagSecondDerivBilin F hY.eigenvalues K₁ K₂ -
        diagSecondDerivBilin G hY.eigenvalues K₁ K₂) * Qᵀ by rw [← sub_mul, ← mul_sub],
    frobenius_norm_conj_orthogonal hQ]
  refine (frobenius_norm_le_card_mul_of_entry_le _
    (by positivity : 0 ≤ 2 * (n : ℝ) * C * n₁ * n₂) fun i k ↦ ?_).trans_eq (by ring)
  simp only [Matrix.sub_apply, diagSecondDerivBilin_apply, ← Finset.sum_sub_distrib, ← sub_mul]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum
    (g := fun _ ↦ C * (2 * n₁ * n₂)) fun j _ ↦ ?_).trans_eq (by simp; ring); rw [abs_mul]
  have h1 : |K₁ i j| ≤ n₁ := hK₁_norm ▸ Matrix.norm_apply_le_frobenius_norm K₁ i j
  have h2 : |K₂ j k| ≤ n₂ := hK₂_norm ▸ Matrix.norm_apply_le_frobenius_norm K₂ j k
  have h3 : |K₂ i j| ≤ n₂ := hK₂_norm ▸ Matrix.norm_apply_le_frobenius_norm K₂ i j
  have h4 : |K₁ j k| ≤ n₁ := hK₁_norm ▸ Matrix.norm_apply_le_frobenius_norm K₁ j k
  have hb : |K₁ i j * K₂ j k + K₂ i j * K₁ j k| ≤ 2 * n₁ * n₂ := (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_mul]; linarith [mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _),
      mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _)]
  exact mul_le_mul (hFG i j k) hb (abs_nonneg _) hC
private def powDeriv1CLM {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ Finset.range r, (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (A ^ k)).comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (A ^ (r - 1 - k)))
private lemma powDeriv1CLM_apply {n : ℕ} (r : ℕ) (A H : Matrix (Fin n) (Fin n) ℝ) :
    powDeriv1CLM r A H = ∑ k ∈ Finset.range r, A ^ k * H * A ^ (r - 1 - k) := by
  simp [powDeriv1CLM, Matrix.mul_assoc]
private lemma hasFDerivAt_pow_frobenius {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ^ r) (powDeriv1CLM r A) A := by
  induction r with
  | zero => simpa only [pow_zero, powDeriv1CLM, Finset.range_zero, Finset.sum_empty] using
      hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) A
  | succ r ih =>
    convert ih.mul' (hasFDerivAt_id (𝕜 := ℝ) A) using 1
    · funext M; exact pow_succ M r
    · refine ContinuousLinearMap.ext fun H ↦ ?_
      rw [powDeriv1CLM_apply, Finset.sum_range_succ, add_comm]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.id_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        id_eq, powDeriv1CLM_apply, Finset.sum_mul, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        Matrix.mul_one]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : 1 ≤ r - k := by have := Finset.mem_range.mp hk; omega
      rw [Matrix.mul_assoc (A ^ k * H), ← pow_succ, Nat.sub_sub, Nat.add_comm 1 k,
        ← Nat.sub_sub, Nat.sub_add_cancel hkr]
private lemma powDeriv1CLM_eq_conj_diagFirstDeriv {n : ℕ} (r : ℕ)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (hA : A = Q * Matrix.diagonal lam * Qᵀ) (H : Matrix (Fin n) (Fin n) ℝ) :
    powDeriv1CLM r A H = Q * diagFirstDeriv (fun x : ℝ ↦ x ^ r) lam (Qᵀ * H * Q) * Qᵀ := by
  have hpow (m) : A ^ m = Q * Matrix.diagonal (lam ^ m) * Qᵀ := hA ▸ orthogonal_conj_pow hQ lam m
  rw [powDeriv1CLM_apply, show ∑ k ∈ Finset.range r, A ^ k * H * A ^ (r - 1 - k) =
      Q * (∑ k ∈ Finset.range r,
        Matrix.diagonal (lam ^ k) * (Qᵀ * H * Q) * Matrix.diagonal (lam ^ (r - 1 - k))) * Qᵀ by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hpow k, hpow (r - 1 - k)]; simp only [Matrix.mul_assoc]]; congr 2; ext i j
  simp only [Matrix.sum_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.pow_apply,
    diagFirstDeriv_apply, firstDividedDiff_def, dslope_pow_real, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma hasFDerivAt_powDeriv1CLM {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ),
      HasFDerivAt (powDeriv1CLM r) B A ∧ ∀ H₁ H₂, B H₁ H₂ = ∑ k ∈ Finset.range r,
        ((powDeriv1CLM k A H₁) * H₂ * A ^ (r - 1 - k) +
          A ^ k * H₂ * (powDeriv1CLM (r - 1 - k) A H₁)) := by
  let mulL := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)
  have hterm (k : ℕ) : ∃ B_k : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ),
      HasFDerivAt (fun M ↦ (mulL (M ^ k)).comp (mulL.flip (M ^ (r - 1 - k)))) B_k A ∧
      ∀ H₁ H₂, B_k H₁ H₂ = (powDeriv1CLM k A H₁) * H₂ * A ^ (r - 1 - k) +
        A ^ k * H₂ * (powDeriv1CLM (r - 1 - k) A H₁) := by
    have hf : HasFDerivAt (fun M ↦ mulL (M ^ k)) (mulL.comp (powDeriv1CLM k A)) A :=
      mulL.hasFDerivAt.comp A (hasFDerivAt_pow_frobenius k A)
    have hg : HasFDerivAt (fun M ↦ mulL.flip (M ^ (r - 1 - k)))
        (mulL.flip.comp (powDeriv1CLM (r - 1 - k) A)) A :=
      mulL.flip.hasFDerivAt.comp A (hasFDerivAt_pow_frobenius (r - 1 - k) A)
    refine ⟨_, hf.clm_comp hg, fun H₁ H₂ ↦ ?_⟩
    change ((mulL (A ^ k)).comp (mulL.flip (powDeriv1CLM (r - 1 - k) A H₁)) +
      (mulL (powDeriv1CLM k A H₁)).comp (mulL.flip (A ^ (r - 1 - k)))) H₂ = _
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, mulL, Matrix.mul_assoc]
    exact add_comm _ _
  choose B hB hB_app using hterm
  refine ⟨∑ k ∈ Finset.range r, B k, ?_, fun H₁ H₂ ↦ by simp [hB_app]⟩
  convert HasFDerivAt.sum (u := Finset.range r) (fun k _ ↦ hB k) using 1
  funext M; simp [powDeriv1CLM, mulL]
private lemma powDeriv2_eq_conj_diagSecondDerivBilin {n : ℕ} (r : ℕ)
    {A Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (hA : A = Q * Matrix.diagonal lam * Qᵀ) (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) :
    (∑ k ∈ Finset.range r, ((powDeriv1CLM k A H₁) * H₂ * A ^ (r - 1 - k) +
      A ^ k * H₂ * (powDeriv1CLM (r - 1 - k) A H₁))) =
      Q * diagSecondDerivBilin (fun x : ℝ ↦ x ^ r) lam (Qᵀ * H₁ * Q) (Qᵀ * H₂ * Q) * Qᵀ := by
  set K₁ : Matrix (Fin n) (Fin n) ℝ := Qᵀ * H₁ * Q with hK₁_def
  set K₂ : Matrix (Fin n) (Fin n) ℝ := Qᵀ * H₂ * Q with hK₂_def; have hH₂ : H₂ = Q * K₂ * Qᵀ := by
    rw [hK₂_def]; simp only [Matrix.mul_assoc]
    rw [orthogonal_mul_transpose_self hQ, Matrix.mul_one, ← Matrix.mul_assoc Q Qᵀ H₂,
      orthogonal_mul_transpose_self hQ, Matrix.one_mul]
  have hpow (m) : A ^ m = Q * Matrix.diagonal (lam ^ m) * Qᵀ := hA ▸ orthogonal_conj_pow hQ lam m
  have hterm : ∀ k ∈ Finset.range r, (powDeriv1CLM k A H₁) * H₂ * A ^ (r - 1 - k) +
      A ^ k * H₂ * (powDeriv1CLM (r - 1 - k) A H₁) =
      Q * (diagFirstDeriv (fun x : ℝ ↦ x ^ k) lam K₁ * K₂ * Matrix.diagonal (lam ^ (r - 1 - k)) +
        Matrix.diagonal (lam ^ k) * (K₂ * diagFirstDeriv (fun x : ℝ ↦ x ^ (r - 1 - k)) lam K₁)) *
          Qᵀ := fun k _ ↦ by
    rw [powDeriv1CLM_eq_conj_diagFirstDeriv k hQ lam hA H₁,
      powDeriv1CLM_eq_conj_diagFirstDeriv (r - 1 - k) hQ lam hA H₁, ← hK₁_def,
      hpow k, hpow (r - 1 - k)]; conv_lhs => rw [hH₂]
    rw [mul_add, add_mul]; congr 1 <;>
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ Q, orthogonal_transpose_mul_self hQ, Matrix.one_mul]
      simp only [← Matrix.mul_assoc]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ Q, orthogonal_transpose_mul_self hQ, Matrix.one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]; congr 2; ext i l
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.pow_apply]; simp only [Matrix.mul_apply, diagFirstDeriv_apply, firstDividedDiff_def,
    diagSecondDerivBilin_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range r),
    Finset.sum_comm (s := Finset.range r), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; have h1 : ∑ k ∈ Finset.range r,
      dslope (fun x : ℝ ↦ x ^ k) (lam i) (lam j) * K₁ i j * K₂ j l * lam l ^ (r - 1 - k) =
      secondDividedDiff (fun x : ℝ ↦ x ^ r) (lam i) (lam j) (lam l) * (K₁ i j * K₂ j l) := by
    rw [← sum_dslope_pow_mul_pow r (lam i) (lam j) (lam l), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ k ∈ Finset.range r,
      lam i ^ k * (K₂ i j * (dslope (fun x : ℝ ↦ x ^ (r - 1 - k)) (lam j) (lam l) * K₁ j l)) =
      secondDividedDiff (fun x : ℝ ↦ x ^ r) (lam i) (lam j) (lam l) * (K₂ i j * K₁ j l) := by
    rw [← sum_pow_mul_dslope_pow r (lam i) (lam j) (lam l), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring
private lemma diagFirstDeriv_linear {n : ℕ} (a b : ℝ) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (lam : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    diagFirstDeriv (fun x ↦ a * f x + b * g x) lam K =
      a • diagFirstDeriv f lam K + b • diagFirstDeriv g lam K := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, diagFirstDeriv_apply, smul_eq_mul]
  rcases eq_or_ne (lam i) (lam j) with hij | hij
  · rw [hij, firstDividedDiff_same, firstDividedDiff_same, firstDividedDiff_same,
      deriv_fun_add ((hf _).const_mul a) ((hg _).const_mul b),
      deriv_const_mul _ (hf _), deriv_const_mul _ (hg _)]; ring
  · simp only [firstDividedDiff_of_ne _ hij]; ring
private lemma secondDividedDiff_linear (a b : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (u v w : ℝ) :
    secondDividedDiff (fun x ↦ a * f x + b * g x) u v w =
      a * secondDividedDiff f u v w + b * secondDividedDiff g u v w := by
  have heq : (fun x ↦ a * f x + b * g x) = (fun x ↦ a • f x) + (fun x ↦ b • g x) := rfl
  rw [secondDividedDiff_def, heq,
    Lagrange.hermiteGenocchi_add isOpen_univ convex_univ (hf.const_smul a).contDiffOn
      (hg.const_smul b).contDiffOn (fun _ ↦ Set.mem_univ _),
    Lagrange.hermiteGenocchi_const_smul, Lagrange.hermiteGenocchi_const_smul]; rfl
private lemma diagSecondDerivBilin_linear {n : ℕ} (a b : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (lam : Fin n → ℝ) (K₁ K₂ : Matrix (Fin n) (Fin n) ℝ) :
    diagSecondDerivBilin (fun x ↦ a * f x + b * g x) lam K₁ K₂ =
      a • diagSecondDerivBilin f lam K₁ K₂ + b • diagSecondDerivBilin g lam K₁ K₂ := by
  ext i k; simp only [diagSecondDerivBilin_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [secondDividedDiff_linear a b hf hg]; ring
private lemma matrixFirstDerivCLM_poly_add {n : ℕ} (p₁ p₂ : ℝ[X]) (Y : symmSubmodule n) :
    matrixFirstDerivCLM (p₁ + p₂).eval Y =
      matrixFirstDerivCLM p₁.eval Y + matrixFirstDerivCLM p₂.eval Y := by
  refine ContinuousLinearMap.ext fun H ↦ Subtype.ext ?_
  have hfun : (p₁ + p₂).eval = fun x ↦ 1 * p₁.eval x + 1 * p₂.eval x := by ext x; simp
  simp only [FunLike.coe_add, Pi.add_apply, Submodule.coe_add, coe_matrixFirstDerivCLM_apply]
  rw [hfun, diagFirstDeriv_linear 1 1 p₁.differentiable p₂.differentiable]
  simp only [one_smul, mul_add, add_mul]
private lemma matrixFirstDerivCLM_monomial {n : ℕ} (r : ℕ) (c : ℝ) (Y : symmSubmodule n) :
    matrixFirstDerivCLM (Polynomial.monomial r c).eval Y =
      c • matrixFirstDerivCLM (fun x ↦ x ^ r) Y := by
  refine ContinuousLinearMap.ext fun H ↦ Subtype.ext ?_
  have hfun : (Polynomial.monomial r c).eval = fun x ↦ c * x ^ r + 0 * (0 : ℝ) := by ext x; simp
  simp only [FunLike.coe_smul, Pi.smul_apply, Submodule.coe_smul, coe_matrixFirstDerivCLM_apply]
  rw [hfun, diagFirstDeriv_linear c 0 (differentiable_pow r) (differentiable_const 0)]
  simp only [zero_smul, add_zero, mul_smul_comm, smul_mul_assoc]
private lemma matrixSecondDerivCLM_poly_add {n : ℕ} (p₁ p₂ : ℝ[X]) (Y : symmSubmodule n) :
    matrixSecondDerivCLM (p₁ + p₂).eval Y =
      matrixSecondDerivCLM p₁.eval Y + matrixSecondDerivCLM p₂.eval Y := by
  refine ContinuousLinearMap.ext fun H₁ ↦ ContinuousLinearMap.ext fun H₂ ↦ Subtype.ext ?_
  have hfun : (p₁ + p₂).eval = fun x ↦ 1 * p₁.eval x + 1 * p₂.eval x := by ext x; simp
  simp only [FunLike.coe_add, Pi.add_apply, Submodule.coe_add, coe_matrixSecondDerivCLM_apply]
  rw [hfun, diagSecondDerivBilin_linear 1 1 (contDiff_poly_eval p₁) (contDiff_poly_eval p₂)]
  simp only [one_smul, mul_add, add_mul]
private lemma matrixSecondDerivCLM_monomial {n : ℕ} (r : ℕ) (c : ℝ) (Y : symmSubmodule n) :
    matrixSecondDerivCLM (Polynomial.monomial r c).eval Y =
      c • matrixSecondDerivCLM (fun x ↦ x ^ r) Y := by
  refine ContinuousLinearMap.ext fun H₁ ↦ ContinuousLinearMap.ext fun H₂ ↦ Subtype.ext ?_
  have hfun : (Polynomial.monomial r c).eval = fun x ↦ c * x ^ r + 0 * (0 : ℝ) := by ext x; simp
  simp only [FunLike.coe_smul, Pi.smul_apply, Submodule.coe_smul, coe_matrixSecondDerivCLM_apply]
  rw [hfun, diagSecondDerivBilin_linear c 0 (contDiff_fun_id.pow r) contDiff_const]
  simp only [zero_smul, add_zero, mul_smul_comm, smul_mul_assoc]
private lemma hasFDerivAt_matrixFun_polynomial {n : ℕ} (p : ℝ[X]) (Y : symmSubmodule n) :
    HasFDerivAt (matrixFun (n := n) p.eval) (matrixFirstDerivCLM p.eval Y) Y := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    convert hp₁.add hp₂ using 1
    · funext X; have hfun : (p₁ + p₂).eval = fun x ↦ p₁.eval x + p₂.eval x := by ext x; simp
      rw [hfun, matrixFun_add]; rfl
    · exact matrixFirstDerivCLM_poly_add p₁ p₂ Y
  | monomial r c =>
    have hpow : HasFDerivAt (matrixFun (n := n) (fun x : ℝ ↦ x ^ r))
        (matrixFirstDerivCLM (fun x : ℝ ↦ x ^ r) Y) Y := by
      convert (symmPartCLM n).hasFDerivAt.comp Y
        ((hasFDerivAt_pow_frobenius r (Y : Matrix (Fin n) (Fin n) ℝ)).comp Y
          (symmSubmodule n).subtypeL.hasFDerivAt) using 1
      · funext X; refine Subtype.ext ?_; rw [matrixFun_pow]
        exact (coe_symmPartCLM_of_mem (matrixFun_pow r X ▸ (matrixFun _ X).2)).symm
      · refine ContinuousLinearMap.ext fun H ↦ Subtype.ext ?_
        set hY := isHermitian_coe_symm Y; have hY_U := eigUnitary_conj_diagonal hY
        rw [coe_matrixFirstDerivCLM_apply]; dsimp only
        rw [← powDeriv1CLM_eq_conj_diagFirstDeriv r hY.eigenvectorUnitary.2 hY.eigenvalues hY_U]
        exact (coe_symmPartCLM_of_mem <| by
          rw [powDeriv1CLM_eq_conj_diagFirstDeriv r hY.eigenvectorUnitary.2 hY.eigenvalues hY_U]
          exact mem_symmSubmodule_conj_diagFirstDeriv _ _ H).symm
    convert hpow.const_smul c using 1
    · funext X; have hfun : (Polynomial.monomial r c).eval = fun x ↦ c * x ^ r := by ext x; simp
      rw [hfun, matrixFun_smul]; rfl
    · exact matrixFirstDerivCLM_monomial r c Y
private lemma hasFDerivAt_matrixFirstDerivCLM_polynomial {n : ℕ} (p : ℝ[X]) (Y : symmSubmodule n) :
    HasFDerivAt (matrixFirstDerivCLM (n := n) p.eval) (matrixSecondDerivCLM p.eval Y) Y := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    convert hp₁.add hp₂ using 1
    · funext X; exact matrixFirstDerivCLM_poly_add p₁ p₂ X
    · exact matrixSecondDerivCLM_poly_add p₁ p₂ Y
  | monomial r c =>
    obtain ⟨B, hB, hB_app⟩ := hasFDerivAt_powDeriv1CLM r (Y : Matrix (Fin n) (Fin n) ℝ)
    let postL : (Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) →L[ℝ]
        (symmSubmodule n →L[ℝ] symmSubmodule n) :=
      (ContinuousLinearMap.compL ℝ (symmSubmodule n) (Matrix (Fin n) (Fin n) ℝ)
        (symmSubmodule n) (symmPartCLM n)).comp ((ContinuousLinearMap.compL ℝ (symmSubmodule n)
          (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)).flip (symmSubmodule n).subtypeL)
    have hpow : HasFDerivAt (matrixFirstDerivCLM (n := n) (fun x : ℝ ↦ x ^ r))
        (matrixSecondDerivCLM (fun x : ℝ ↦ x ^ r) Y) Y := by
      convert postL.hasFDerivAt.comp Y (hB.comp Y (symmSubmodule n).subtypeL.hasFDerivAt) using 1
      · funext X; refine ContinuousLinearMap.ext fun H ↦ Subtype.ext ?_
        set hX := isHermitian_coe_symm X; have hX_U := eigUnitary_conj_diagonal hX
        rw [coe_matrixFirstDerivCLM_apply]; dsimp only
        rw [← powDeriv1CLM_eq_conj_diagFirstDeriv r hX.eigenvectorUnitary.2 hX.eigenvalues hX_U]
        exact (coe_symmPartCLM_of_mem <| by
          rw [powDeriv1CLM_eq_conj_diagFirstDeriv r hX.eigenvectorUnitary.2 hX.eigenvalues hX_U]
          exact mem_symmSubmodule_conj_diagFirstDeriv _ _ H).symm
      · refine ContinuousLinearMap.ext fun H₁ ↦ ContinuousLinearMap.ext fun H₂ ↦ Subtype.ext ?_
        set hY := isHermitian_coe_symm Y; have hY_U := eigUnitary_conj_diagonal hY
        rw [coe_matrixSecondDerivCLM_apply]; dsimp only
        rw [← powDeriv2_eq_conj_diagSecondDerivBilin r hY.eigenvectorUnitary.2 hY.eigenvalues hY_U]
        change _ = (symmPartCLM n (B (H₁ : Matrix (Fin n) (Fin n) ℝ)
          (H₂ : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)
        rw [hB_app]; exact (coe_symmPartCLM_of_mem <| by
          rw [powDeriv2_eq_conj_diagSecondDerivBilin r hY.eigenvectorUnitary.2 hY.eigenvalues hY_U]
          exact mem_symmSubmodule_conj_diagSecondDerivBilin _ _ H₁ H₂).symm
    convert hpow.const_smul c using 1
    · funext X; exact matrixFirstDerivCLM_monomial r c X
    · exact matrixSecondDerivCLM_monomial r c Y
private lemma continuous_matrixSecondDerivCLM_polynomial {n : ℕ} (p : ℝ[X]) :
    Continuous (matrixSecondDerivCLM (n := n) p.eval) := by
  have hpoly : ContDiff ℝ ⊤ (matrixFun (n := n) p.eval) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      convert hp₁.add hp₂ using 1; funext X
      have hfun : (p₁ + p₂).eval = fun x ↦ p₁.eval x + p₂.eval x := by ext x; simp
      rw [hfun, matrixFun_add]
    | monomial r c =>
      have hpow : ContDiff ℝ ⊤ (fun X : symmSubmodule n ↦
          symmPartCLM n (((symmSubmodule n).subtypeL X) ^ r)) :=
        (symmPartCLM n).contDiff.comp ((symmSubmodule n).subtypeL.contDiff.pow r)
      convert hpow.const_smul c using 1; funext X; refine Subtype.ext ?_
      have hfun : (Polynomial.monomial r c).eval = fun x ↦ c * x ^ r := by ext x; simp
      have hmem : (X : Matrix (Fin n) (Fin n) ℝ) ^ r ∈ symmSubmodule n :=
        matrixFun_pow r X ▸ (matrixFun _ X).2
      rw [hfun, matrixFun_smul, Submodule.coe_smul, matrixFun_pow]
      simp only [Submodule.coe_smul, Submodule.subtypeL_apply, coe_symmPartCLM_of_mem hmem]
  have hf1 : fderiv ℝ (matrixFun (n := n) p.eval) = matrixFirstDerivCLM p.eval :=
    funext fun Y ↦ (hasFDerivAt_matrixFun_polynomial p Y).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (matrixFun (n := n) p.eval)) = matrixSecondDerivCLM p.eval :=
    funext fun Y ↦ by rw [hf1]; exact (hasFDerivAt_matrixFirstDerivCLM_polynomial p Y).fderiv
  rw [← hf2]; exact ((hpoly.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).fderiv_right
    (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
private lemma antideriv_poly_approx {g : ℝ → ℝ} {a b ε : ℝ} (hg : ContDiff ℝ 1 g)
    (q : ℝ[X]) (hε : 0 ≤ ε) (hq : ∀ x ∈ Set.Icc a b, |q.eval x - deriv g x| ≤ ε) :
    ∃ P : ℝ[X], P.derivative = q ∧ ∀ x ∈ Set.Icc a b, |P.eval x - g x| ≤ (b - a) * ε := by
  let P₀ : ℝ[X] := q.sum fun k c ↦ Polynomial.C (c / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
  let P : ℝ[X] := P₀ + Polynomial.C (g a - P₀.eval a)
  have hPd : P.derivative = q := by
    rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero]
    dsimp only [P₀]; rw [Polynomial.sum_def, map_sum]; conv_rhs => rw [q.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Polynomial.derivative_C_mul_X_pow]
    simp [div_mul_cancel₀ _ (show ((k : ℝ) + 1) ≠ 0 by positivity)]
  refine ⟨P, hPd, fun x hx ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
    (f := fun u ↦ P.eval u - g u)
    (fun t _ ↦ (hPd ▸ P.hasDerivAt t).sub ((hg.differentiable one_ne_zero) t).hasDerivAt)
    ((q.continuous.sub (hg.continuous_deriv le_rfl)).intervalIntegrable a x)
  rw [show P.eval a = g a by simp [P], sub_self, sub_zero] at hftc; rw [← hftc, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
    rw [Set.uIoc_of_le hx.1] at ht; rw [Real.norm_eq_abs]
    exact hq t ⟨ht.1.le, ht.2.trans hx.2⟩).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1), mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) hε
private lemma exists_poly_c2_approx_Icc {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {a b : ℝ}
    (hab : a ≤ b) (m : ℕ) : ∃ p : ℝ[X],
      (∀ x ∈ Set.Icc a b,
        |p.derivative.derivative.eval x - iteratedDeriv 2 F x| ≤ 1 / ((m : ℝ) + 1)) ∧
      (∀ x ∈ Set.Icc a b, |p.derivative.eval x - deriv F x| ≤ (b - a) * (1 / ((m : ℝ) + 1))) ∧
      (∀ x ∈ Set.Icc a b, |p.eval x - F x| ≤ (b - a) * ((b - a) * (1 / ((m : ℝ) + 1)))) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hdF1 : ContDiff ℝ 1 (deriv F) := by
    simpa only [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] using hF.deriv'
  obtain ⟨q₂, hq₂⟩ := exists_polynomial_near_of_continuousOn a b (deriv (deriv F))
    (hdF1.continuous_deriv le_rfl).continuousOn (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨q₁, hq₁_d, hq₁_val⟩ := antideriv_poly_approx hdF1 q₂ (by positivity)
    (fun x hx ↦ (hq₂ x hx).le)
  obtain ⟨p, hp_d, hp_val⟩ := antideriv_poly_approx hF1 q₁
    (mul_nonneg (sub_nonneg.mpr hab) (by positivity)) hq₁_val
  refine ⟨p, fun x hx ↦ ?_, fun x hx ↦ hp_d ▸ hq₁_val x hx, hp_val⟩
  rw [hp_d, hq₁_d, iteratedDeriv_succ, iteratedDeriv_one]; exact (hq₂ x hx).le
private lemma exists_nat_mul_inv_lt {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ m ≥ N, C * (1 / ((m : ℝ) + 1)) < ε := by
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hC1); refine ⟨N, fun m hm ↦ ?_⟩
  have h1m : (1 : ℝ) / ((m : ℝ) + 1) < ε / (C + 1) := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hm 1)).trans_lt hN
  calc C * (1 / ((m : ℝ) + 1)) ≤ (C + 1) * (1 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h1m hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'
private lemma firstDividedDiff_eq_integral {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Continuous (deriv f)) (a b : ℝ) :
    firstDividedDiff f a b = ∫ t in (0 : ℝ)..1, deriv f ((1 - t) * a + t * b) := by
  simp_rw [show ∀ t : ℝ, (1 - t) * a + t * b = a + t * (b - a) by intro; ring]
  have hcont : ContinuousOn (fun t : ℝ ↦ deriv f (a + t * (b - a))) (Set.Icc 0 1) :=
    (hf'.comp (by fun_prop)).continuousOn
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub hcont
    (fun t _ ↦ (hf _).hasDerivAt)
  simp only [smul_eq_mul, add_sub_cancel] at hftc
  rcases eq_or_ne b a with rfl | hne; · simp [firstDividedDiff_same]
  rw [firstDividedDiff_of_ne f hne.symm, div_eq_iff (sub_ne_zero.mpr hne)]
  simpa only [mul_comm] using hftc.symm
private lemma dslope_sub_le_of_deriv_le {f g : ℝ → ℝ} {a b C : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Continuous (deriv f)) (hg' : Continuous (deriv g))
    (hC : ∀ t ∈ Set.uIcc a b, |deriv f t - deriv g t| ≤ C) :
    |firstDividedDiff f a b - firstDividedDiff g a b| ≤ C := by
  have hi_f : IntervalIntegrable (fun t : ℝ ↦ deriv f ((1 - t) * a + t * b)) volume 0 1 :=
    (hf'.comp (by fun_prop)).intervalIntegrable 0 1
  have hi_g : IntervalIntegrable (fun t : ℝ ↦ deriv g ((1 - t) * a + t * b)) volume 0 1 :=
    (hg'.comp (by fun_prop)).intervalIntegrable 0 1
  rw [firstDividedDiff_eq_integral hf hf' a b, firstDividedDiff_eq_integral hg hg' a b,
    ← intervalIntegral.integral_sub hi_f hi_g, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht ↦ ?_).trans_eq
    (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs]
  exact hC ((1 - t) * a + t * b) ((convex_uIcc a b) Set.left_mem_uIcc Set.right_mem_uIcc
    (sub_nonneg.mpr ht.2) ht.1.le (by ring))
private lemma secondDividedDiff_sub_le_of_iteratedDeriv_le {f g : ℝ → ℝ} {a b c C : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hC : ∀ t ∈ convexHull ℝ (Set.range ![a, b, c]),
      |iteratedDeriv 2 f t - iteratedDeriv 2 g t| ≤ C) :
    |secondDividedDiff f a b c - secondDividedDiff g a b c| ≤ C / 2 := by
  have heq : secondDividedDiff f a b c - secondDividedDiff g a b c =
      secondDividedDiff (fun x ↦ 1 * f x + (-1) * g x) a b c := by
    rw [secondDividedDiff_linear 1 (-1) hf hg]; ring
  rw [heq, secondDividedDiff_def, ← Real.norm_eq_abs]
  refine (Lagrange.norm_hermiteGenocchi_le (f := fun x ↦ 1 * f x + (-1) * g x)
    (x := ![a, b, c]) (M := C) fun t ht ↦ ?_).trans_eq (by norm_num [Nat.factorial])
  have hfun : (fun x ↦ 1 * f x + (-1) * g x) = f - g := by ext x; simp only [Pi.sub_apply]; ring
  have hd1 : deriv (f - g) = fun u ↦ deriv f u - deriv g u :=
    funext fun u ↦ deriv_sub (hf.differentiable (by decide) u) (hg.differentiable (by decide) u)
  have hd1f : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using
      hf.differentiable_iteratedDeriv 1 (by norm_num : (1 : WithTop ℕ∞) < 2)
  have hd1g : Differentiable ℝ (deriv g) := by
    simpa only [iteratedDeriv_one] using
      hg.differentiable_iteratedDeriv 1 (by norm_num : (1 : WithTop ℕ∞) < 2)
  rw [Real.norm_eq_abs, hfun, iteratedDeriv_succ, iteratedDeriv_one, hd1,
    deriv_fun_sub (hd1f t) (hd1g t), ← iteratedDeriv_one (f := f), ← iteratedDeriv_succ,
    ← iteratedDeriv_one (f := g), ← iteratedDeriv_succ]; exact hC t ht
private lemma abs_eigenvalues_sub_le_mul_frobenius {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    |hB.eigenvalues i - hA.eigenvalues i| ≤ (n : ℝ) * ‖B - A‖ := by
  have hentry : ∀ r s : Fin n, ‖B r s - A r s‖ ≤ ‖B - A‖ := fun r s ↦
    Matrix.norm_apply_le_frobenius_norm (B - A) r s
  let k : Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i
  have hweyl := hB.abs_eigenvalues₀_sub_le_of_entry_le hA hentry k
  have hkB : hB.eigenvalues₀ k = hB.eigenvalues i := by
    rw [← hB.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]
  have hkA : hA.eigenvalues₀ k = hA.eigenvalues i := by
    rw [← hA.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]
  simpa only [hkB, hkA, Fintype.card_fin] using hweyl
private lemma hasFDerivAt_matrixFun_and_firstDeriv_of_contDiff_two {n : ℕ} {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (X : symmSubmodule n) :
    HasFDerivAt (matrixFun (n := n) F) (matrixFirstDerivCLM F X) X ∧
      HasFDerivAt (matrixFirstDerivCLM (n := n) F) (matrixSecondDerivCLM F X) X ∧
      ContinuousAt (matrixSecondDerivCLM (n := n) F) X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hf_eq : matrixFun (n := 0) F = fun _ ↦ 0 :=
      funext fun _ ↦ Subtype.ext (Matrix.ext fun i ↦ i.elim0)
    have hd1_eq : matrixFirstDerivCLM (n := 0) F = fun _ ↦ 0 :=
      funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Subtype.ext (Matrix.ext fun i ↦ i.elim0)
    have hd2_eq : matrixSecondDerivCLM (n := 0) F = fun _ ↦ 0 :=
      funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
        Subtype.ext (Matrix.ext fun i ↦ i.elim0)
    rw [hf_eq, hd1_eq, hd2_eq]
    exact ⟨hasFDerivAt_const _ X, hasFDerivAt_const _ X, continuousAt_const⟩
  let i0 : Fin n := ⟨0, hn⟩; have : Nonempty (Fin n) := ⟨i0⟩; set hX := isHermitian_coe_symm X
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty hX.eigenvalues - 1
  let b : ℝ := Finset.univ.sup' Finset.univ_nonempty hX.eigenvalues + 1
  have hab : a ≤ b := by
    linarith [Finset.inf'_le hX.eigenvalues (Finset.mem_univ i0),
      Finset.le_sup' hX.eigenvalues (Finset.mem_univ i0)]
  choose p hp2 hp1 hp0 using exists_poly_c2_approx_Icc hF hab
  let δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hx_mem : X ∈ Metric.ball X δ := Metric.mem_ball_self (by positivity)
  have heig_mem : ∀ Y ∈ Metric.ball X δ, ∀ i : Fin n,
      (isHermitian_coe_symm Y).eigenvalues i ∈ Set.Icc a b := by
    intro Y hY i; rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hY
    let dYX := ‖(Y : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ)‖
    have h1 : (n : ℝ) * dYX ≤ ((n : ℝ) + 1) * δ :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hY.le (by positivity))
    have h2 : ((n : ℝ) + 1) * δ = 1 / 2 := by
      dsimp [δ]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    have hweyl := abs_lt.mp <| (abs_eigenvalues_sub_le_mul_frobenius hX (isHermitian_coe_symm Y)
      i).trans_lt (by linarith : (n : ℝ) * dYX < 1)
    exact ⟨by linarith [Finset.inf'_le hX.eigenvalues (Finset.mem_univ i)],
      by linarith [Finset.le_sup' hX.eigenvalues (Finset.mem_univ i)]⟩
  have hpd1 (m : ℕ) : deriv (p m).eval = (p m).derivative.eval := funext fun _ ↦ (p m).deriv
  have hpd2 (m : ℕ) : iteratedDeriv 2 (p m).eval = (p m).derivative.derivative.eval := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hpd1 m, (p m).derivative.deriv]
  have htend0 : ∀ Y ∈ Metric.ball X δ,
      Tendsto (fun m ↦ matrixFun (n := n) (p m).eval Y) atTop (𝓝 (matrixFun F Y)) := by
    intro Y hY; set hY' := isHermitian_coe_symm Y
    let U : Matrix (Fin n) (Fin n) ℝ := hY'.eigenvectorUnitary
    have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := hY'.eigenvectorUnitary.2
    have hY_eq := eigUnitary_conj_diagonal hY'; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_mul_inv_lt hε (by positivity : 0 ≤ (n : ℝ) * ((b - a) * (b - a)))
    refine ⟨N, fun m hm ↦ ?_⟩; rw [Subtype.dist_eq, dist_eq_norm]
    change ‖(matrixFun (p m).eval Y : Matrix (Fin n) (Fin n) ℝ) -
      (matrixFun F Y : Matrix (Fin n) (Fin n) ℝ)‖ < ε
    have hsub : U * Matrix.diagonal ((p m).eval ∘ hY'.eigenvalues) * Uᵀ -
        U * Matrix.diagonal (F ∘ hY'.eigenvalues) * Uᵀ =
        U * Matrix.diagonal (fun i ↦ (p m).eval (hY'.eigenvalues i) - F (hY'.eigenvalues i)) * Uᵀ :=
      by rw [← sub_mul, ← mul_sub]; congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [matrixFun_eq_orthogonal_conj_diagonal (p m).eval Y hU hY'.eigenvalues hY_eq,
      matrixFun_eq_orthogonal_conj_diagonal F Y hU hY'.eigenvalues hY_eq, hsub,
      frobenius_norm_conj_orthogonal hU]
    have hC_nn : 0 ≤ (b - a) * ((b - a) * (1 / ((m : ℝ) + 1))) :=
      mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg (sub_nonneg.mpr hab) (by positivity))
    refine ((frobenius_norm_le_card_mul_of_entry_le _ hC_nn fun i j ↦ ?_).trans_eq
      (by ring)).trans_lt (hN m hm)
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]; exact hp0 m (hY'.eigenvalues i) (heig_mem Y hY i)
    · rw [Matrix.diagonal_apply_ne _ hij, abs_zero]; exact hC_nn
  have hunif1 : TendstoUniformlyOn (fun m Y ↦ matrixFirstDerivCLM (n := n) (p m).eval Y)
      (matrixFirstDerivCLM F) atTop (Metric.ball X δ) := by
    have hf_diff : Differentiable ℝ F := hF.differentiable (by decide)
    have hf'_cont : Continuous (deriv F) := (hF.of_le (by norm_num)).continuous_deriv le_rfl
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_mul_inv_lt hε (sub_nonneg.mpr hab)
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm Y hY ↦ ?_⟩; rw [dist_comm, dist_eq_norm]
    refine (norm_matrixFirstDerivCLM_sub_le (p m).eval F Y (C := (b - a) * (1 / ((m : ℝ) + 1)))
      (mul_nonneg (sub_nonneg.mpr hab) (by positivity)) fun i j ↦ ?_).trans_lt (hN m hm)
    refine dslope_sub_le_of_deriv_le (p m).differentiable hf_diff
      (hpd1 m ▸ (p m).derivative.continuous) hf'_cont fun t ht ↦ ?_
    rw [hpd1 m]
    exact hp1 m t ((Set.ordConnected_Icc.uIcc_subset (heig_mem Y hY i) (heig_mem Y hY j)) ht)
  have hunif2 : TendstoUniformlyOn (fun m Y ↦ matrixSecondDerivCLM (n := n) (p m).eval Y)
      (matrixSecondDerivCLM F) atTop (Metric.ball X δ) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_mul_inv_lt hε (by positivity : 0 ≤ (n : ℝ) ^ 2)
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm Y hY ↦ ?_⟩; rw [dist_comm, dist_eq_norm]
    refine ((norm_matrixSecondDerivCLM_sub_le (p m).eval F Y (C := (1 / ((m : ℝ) + 1)) / 2)
      (by positivity) fun i j k ↦ ?_).trans_eq (by ring)).trans_lt (hN m hm)
    refine secondDividedDiff_sub_le_of_iteratedDeriv_le (contDiff_poly_eval (p m)) hF fun t ht ↦ ?_
    rw [hpd2 m]; refine hp2 m t ((convex_Icc a b).convexHull_subset_iff.mpr ?_ ht)
    rintro _ ⟨idx, rfl⟩; fin_cases idx
    · exact heig_mem Y hY i
    · exact heig_mem Y hY j
    · exact heig_mem Y hY k
  exact ⟨hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif1
      (fun m Z _ ↦ hasFDerivAt_matrixFun_polynomial (p m) Z) htend0 hx_mem,
    hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif2
      (fun m Z _ ↦ hasFDerivAt_matrixFirstDerivCLM_polynomial (p m) Z)
      (fun Z hZ ↦ hunif1.tendsto_at hZ) hx_mem,
    (hunif2.continuousOn <| (Filter.Eventually.of_forall fun m ↦
      (continuous_matrixSecondDerivCLM_polynomial (p m)).continuousOn).frequently).continuousAt
      (Metric.isOpen_ball.mem_nhds hx_mem)⟩

/-! ### Global $C^2$ Smoothness and Divided-Difference Derivative Formulas -/

/-- If $F \in C^2(\mathbb{R})$, then the induced primary matrix function
`matrixFun F : symmSubmodule n → symmSubmodule n` is $C^2$ on $\mathcal{S}^{n \times n}$. -/
theorem contDiff_two_matrixFun {n : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (matrixFun (n := n) F) := by
  have h := fun X ↦ hasFDerivAt_matrixFun_and_firstDeriv_of_contDiff_two (n := n) hF X
  refine (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr ⟨matrixFirstDerivCLM F, ?_, fun X ↦ (h X).1⟩
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨matrixSecondDerivCLM F, continuous_iff_continuousAt.mpr fun X ↦ (h X).2.2, fun X ↦ (h X).2.1⟩

/-- First-order Fréchet derivative formula for `matrixFun F` in any orthogonal eigenbasis
$X = Q \, \mathrm{Diag}(\lambda_1, \dots, \lambda_n) \, Q^\top$ when $F \in C^2(\mathbb{R})$. -/
theorem fderiv_matrixFun_apply {n : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (X H : symmSubmodule n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    (fderiv ℝ (matrixFun F) X H : Matrix (Fin n) (Fin n) ℝ) =
      Q * diagFirstDeriv F lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ := by
  rw [(hasFDerivAt_matrixFun_and_firstDeriv_of_contDiff_two (n := n) hF X).1.fderiv]
  exact matrixFirstDerivCLM_eq_conj F X H hQ lam hX

/-- First-order directional derivative formula for `matrixFun F`:
$DF(X)[H] = Q \, DF(\Lambda)[Q^\top H Q] \, Q^\top$ whenever $F \in C^2(\mathbb{R})$ and
$X = Q \Lambda Q^\top$ with $Q$ orthogonal and $\Lambda = \mathrm{Diag}(\lambda_1, \dots,
\lambda_n)$. -/
theorem matDirDeriv_matrixFun {n : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (X H : symmSubmodule n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    ((matDirDeriv (matrixFun F) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      Q * diagFirstDeriv F lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ := by
  rw [matDirDeriv_eq_fderiv ((contDiff_two_matrixFun hF).differentiable (by decide) X) H]
  exact fderiv_matrixFun_apply hF X H hQ lam hX

/-- Diagonal second-order Fréchet derivative formula for `matrixFun F` in any orthogonal
eigenbasis $X = Q \, \mathrm{Diag}(\lambda_1, \dots, \lambda_n) \, Q^\top$ when
$F \in C^2(\mathbb{R})$. -/
theorem iteratedFDeriv_two_matrixFun_apply_self {n : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (X H : symmSubmodule n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    (iteratedFDeriv ℝ 2 (matrixFun F) X ![H, H] : Matrix (Fin n) (Fin n) ℝ) =
      (2 : ℝ) • (Q * diagSecondDeriv F lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ) := by
  have hf1 : fderiv ℝ (matrixFun (n := n) F) = matrixFirstDerivCLM F :=
    funext fun Y ↦ (hasFDerivAt_matrixFun_and_firstDeriv_of_contDiff_two hF Y).1.fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (matrixFun (n := n) F)) X = matrixSecondDerivCLM F X := by
    rw [hf1]; exact (hasFDerivAt_matrixFun_and_firstDeriv_of_contDiff_two hF X).2.1.fderiv
  rw [iteratedFDeriv_two_apply, hf2]
  change (matrixSecondDerivCLM F X H H : Matrix (Fin n) (Fin n) ℝ) = _
  rw [matrixSecondDerivCLM_eq_conj F X H H hQ lam hX, diagSecondDerivBilin_self,
    mul_smul_comm, smul_mul_assoc]

/-- Diagonal second-order directional derivative formula for `matrixFun F`:
$D^2 F(X)[H, H] = 2 Q \, D^2 F(\Lambda)[Q^\top H Q, Q^\top H Q] \, Q^\top$ whenever
$F \in C^2(\mathbb{R})$ and $X = Q \Lambda Q^\top$ with $Q$ orthogonal and
$\Lambda = \mathrm{Diag}(\lambda_1, \dots, \lambda_n)$. -/
theorem vecDirDeriv2_matrixFun {n : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (X H : symmSubmodule n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    ((vecDirDeriv2 (matrixFun F) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      (2 : ℝ) • (Q * diagSecondDeriv F lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ) := by
  rw [vecDirDeriv2_eq_iteratedFDeriv (contDiff_two_matrixFun hF) X H]
  exact iteratedFDeriv_two_matrixFun_apply_self hF X H hQ lam hX

/-- Brinkhuis–Luo–Zhang first- and second-order directional derivative formulas for primary
symmetric matrix functions: for $F \in C^2(\mathbb{R})$, $X, H \in \mathcal{S}^{n \times n}$,
orthogonal $Q$, and $X = Q \, \mathrm{Diag}(\lambda_1, \dots, \lambda_n) \, Q^\top$ with
$K := Q^\top H Q$, both $DF(X)[H] = Q \, DF(\Lambda)[K] \, Q^\top$ and
$D^2 F(X)[H, H] = 2 Q \, D^2 F(\Lambda)[K, K] \, Q^\top$ hold simultaneously. -/
theorem primary_matrix_func_deriv {n : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (X H : symmSubmodule n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    ((matDirDeriv (matrixFun F) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
        Q * diagFirstDeriv F lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ ∧
      ((vecDirDeriv2 (matrixFun F) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
        (2 : ℝ) • (Q * diagSecondDeriv F lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ) :=
  ⟨matDirDeriv_matrixFun hF X H hQ lam hX, vecDirDeriv2_matrixFun hF X H hQ lam hX⟩

end Papers.arxiv_2209_01229

end
end
