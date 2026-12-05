module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Linders, "On an eigenvalue property
   of Summation-By-Parts operators", arXiv:2201.01193v1, https://arxiv.org/abs/2201.01193v1.
   Original paper copyright (c) 2022 Viktor Linders, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Summation-by-Parts Operators, Nullspace Consistency, and the Eigenvalue Property

Core algebraic framework and spectral definitions from Section 2 (together with the fundamental
penalty-operator identities of Section 3 and bridges to `PaperLib` FSBP/Hurwitz theory)
of V. Linders, *On an eigenvalue property of Summation-By-Parts operators* (`arXiv:2201.01193v1`).

1. **Complex eigenpairs of real square matrices**:
   `IsComplexEigenpair`, conjugation symmetry `IsComplexEigenpair.conj`, real
   eigenpair lifting `IsComplexEigenpair.of_real`, sign negation
   `isComplexEigenpair_neg_iff`, nonvanishing of eigenvalues of invertible matrices
   `ne_zero_of_isUnit_of_isComplexEigenpair`, and equivalences with
   `Module.End.HasEigenvector`, `Module.End.HasEigenvalue`, and characteristic polynomial roots
   `Polynomial.aeval`.
2. **Generalized upwind SBP operators** (`\label{def:SBP}`):
   bundled structure `SBPOperator` on $[a, b]$ ($a < b$) of order $q \ge 1$ on $n + 1$ distinct
   nodes avoiding natural-number subtraction hazards, literal unbundled pair predicate
   `IsSBPOperatorPair` matching items (A)–(E) of Definition 1, and exact equivalence
   `isSBPOperatorPair_iff_exists_sbpOperator`.
3. **Derived Section 2 algebraic identities** (`\label{eq:S_conditions}`):
   symmetry and invertibility of $H$ and $H^{-1}$, symmetry of $S$, unit boundary interpolation
   $p_0^\top \mathbf{1} = p_n^\top \mathbf{1} = 1$, nontriviality $1 \le n$, order monotonicity
   `SBPOperator.monoOrder`, dissipation recovery $H(D_+ - D_-) = S$ and $D_- = D_+ - H^{-1} S$,
   and polynomial annihilation $S \mathbf{x}^j = \mathbf{0}$ for $0 \le j \le q$.
4. **Penalty-modified operator $\tilde{D}_+$, SBP-SAT solvability, and Lemma 1**
   (`\label{eq:sample_equation}`, `\label{def:D_tilde}`, `\label{def:nullspace_consistent}`,
   `\label{lemma:nullspace_consistency}`, `\label{eq:D_tilde}`, `\label{eq:D_tilde_D}`):
   `SBPOperator.tildeDPlus`, equivalence of the $\sigma = 1$ SBP-SAT discretization with
   $\tilde{D}_+ u = f + u_0 H^{-1} p_0$, unique solvability iff `IsUnit op.tildeDPlus`, symmetric
   part identity $H \tilde{D}_+ + \tilde{D}_+^\top H = p_0 p_0^\top + p_n p_n^\top + S$, skew-dual
   identity $H \tilde{D}_+ = p_n p_n^\top - D_-^\top H$, nullspace consistency
   `SBPOperator.IsNullspaceConsistent`, and a complete proof of Lemma 1
   (`SBPOperator.isUnit_tildeDPlus_iff_isNullspaceConsistent`).
5. **The eigenvalue property and `PaperLib` bridges** (`\label{def:eigenvalue_property}`):
   `SBPOperator.HasEigenvalueProperty`, equivalences with characteristic polynomial roots,
   `Module.End.HasEigenvalue`, and `Matrix.IsHurwitzStable (-op.tildeDPlus)`, necessity of
   invertibility and nullspace consistency, general constructor `SBPOperator.ofFSBP` lifting
   diagonal-norm `IsFSBPOperator`s on closed grids, and concrete GLL and two-node trapezoidal
   witnesses (including verification of the eigenvalue property on the trapezoidal SBP operator).

## Main declarations

- `Papers.arxiv_2201_01193` (complex eigenpairs):
  `IsComplexEigenpair`, `isComplexEigenpair_def`, `isComplexEigenpair_iff`,
  `IsComplexEigenpair.ne_zero`, `IsComplexEigenpair.mulVec_eq`,
  `IsComplexEigenpair.conj`, `IsComplexEigenpair.of_real`,
  `isComplexEigenpair_neg_iff`, `isComplexEigenpair_iff_hasEigenvector`,
  `exists_isComplexEigenpair_iff_hasEigenvalue`,
  `exists_isComplexEigenpair_iff_aeval_charpoly`,
  `hasEigenvalue_mulVecLin_iff_aeval_charpoly`,
  `ne_zero_of_isUnit_of_isComplexEigenpair`.
- `Papers.arxiv_2201_01193` (`SBPOperator` & `IsSBPOperatorPair`):
  `SBPOperator`, `IsSBPOperatorPair`, `isSBPOperatorPair_def`, `isSBPOperatorPair_iff`,
  `SBPOperator.isSBPOperatorPair`, `isSBPOperatorPair_iff_exists_sbpOperator`,
  `SBPOperator.transpose_H`, `SBPOperator.transpose_S`, `SBPOperator.isUnit_H`,
  `SBPOperator.isUnit_det_H`, `SBPOperator.mul_inv_H`, `SBPOperator.inv_H_mul`,
  `SBPOperator.posDef_inv_H`, `SBPOperator.transpose_inv_H`, `SBPOperator.dotProduct_p₀_one`,
  `SBPOperator.dotProduct_pₙ_one`, `SBPOperator.one_le_n`, `SBPOperator.monoOrder`,
  `SBPOperator.H_mul_sub_DMinus`, `SBPOperator.DMinus_eq`, `SBPOperator.mulVec_S_pow`,
  `SBPOperator.mulVec_S_one`, `SBPOperator.tildeDPlus`, `SBPOperator.mulVec_tildeDPlus`,
  `SBPOperator.sbp_sat_iff_mulVec_tildeDPlus`,
  `SBPOperator.forall_existsUnique_tildeDPlus_iff_isUnit_tildeDPlus`,
  `SBPOperator.forall_existsUnique_sbp_sat_iff_isUnit_tildeDPlus`,
  `SBPOperator.H_mul_tildeDPlus`, `SBPOperator.H_mul_tildeDPlus_add_transpose`,
  `SBPOperator.posSemidef_H_mul_tildeDPlus_add_transpose`, `SBPOperator.H_mul_tildeDPlus_eq`,
  `SBPOperator.IsNullspaceConsistent`, `SBPOperator.isNullspaceConsistent_iff_forall`,
  `SBPOperator.isUnit_tildeDPlus_iff_isNullspaceConsistent`,
  `SBPOperator.isUnit_det_tildeDPlus_iff_isNullspaceConsistent`,
  `SBPOperator.bijective_mulVec_tildeDPlus_iff_isNullspaceConsistent`,
  `SBPOperator.IsNullspaceConsistent.eigenvalue_ne_zero`,
  `SBPOperator.HasEigenvalueProperty`, `SBPOperator.hasEigenvalueProperty_iff_charpoly`,
  `SBPOperator.hasEigenvalueProperty_iff_hasEigenvalue`,
  `SBPOperator.hasEigenvalueProperty_iff_isHurwitzStable_neg`,
  `SBPOperator.HasEigenvalueProperty.isUnit_tildeDPlus`,
  `SBPOperator.HasEigenvalueProperty.isNullspaceConsistent`, `SBPOperator.ofFSBP`,
  `gllSBPOperator`, `trapezoidalSBPOperator`, `isSBPOperatorPair_trapezoidalDiff`,
  `hasEigenvalueProperty_trapezoidalSBPOperator`,
  `isNullspaceConsistent_trapezoidalSBPOperator`, `not_isSBPOperatorPair_zero`.

## Source correspondence

- `SBPeig.tex` (`\label{sec:SBP}`, Section 2, and Section 3):
  - `\label{def:SBP}` (Definition 1, lines 76–91): `SBPOperator`, `IsSBPOperatorPair`,
    `isSBPOperatorPair_iff`, `SBPOperator.isSBPOperatorPair`,
    `isSBPOperatorPair_iff_exists_sbpOperator`.
  - Line 96 & `\label{eq:S_conditions}` (Equation (1), line 99): `SBPOperator.H_mul_sub_DMinus`,
    `SBPOperator.DMinus_eq`, `SBPOperator.mulVec_S_pow`, `SBPOperator.mulVec_S_one`.
  - `\label{eq:sample_equation}` & `\label{def:D_tilde}` (Equations (3)–(4), lines 113–130):
    `SBPOperator.tildeDPlus`, `SBPOperator.mulVec_tildeDPlus`,
    `SBPOperator.sbp_sat_iff_mulVec_tildeDPlus`,
    `SBPOperator.forall_existsUnique_tildeDPlus_iff_isUnit_tildeDPlus`,
    `SBPOperator.forall_existsUnique_sbp_sat_iff_isUnit_tildeDPlus`.
  - `\label{def:nullspace_consistent}` (Definition 2, lines 133–138):
    `SBPOperator.IsNullspaceConsistent`, `SBPOperator.isNullspaceConsistent_iff_forall`.
  - `\label{lemma:nullspace_consistency}` (Lemma 1, lines 143–145):
    `SBPOperator.isUnit_tildeDPlus_iff_isNullspaceConsistent`,
    `SBPOperator.isUnit_det_tildeDPlus_iff_isNullspaceConsistent`,
    `SBPOperator.bijective_mulVec_tildeDPlus_iff_isNullspaceConsistent`.
  - `\label{def:eigenvalue_property}` (Definition 3, lines 151–153, and line 167):
    `IsComplexEigenpair`, `SBPOperator.HasEigenvalueProperty`,
    `SBPOperator.hasEigenvalueProperty_iff_charpoly`,
    `SBPOperator.hasEigenvalueProperty_iff_hasEigenvalue`,
    `SBPOperator.hasEigenvalueProperty_iff_isHurwitzStable_neg`,
    `SBPOperator.HasEigenvalueProperty.isUnit_tildeDPlus`,
    `SBPOperator.HasEigenvalueProperty.isNullspaceConsistent`.
  - Line 217, `\label{eq:D_tilde}` (Equation (5), line 245), & `\label{eq:D_tilde_D}`
    (Equation (6), line 273): `IsComplexEigenpair.conj`,
    `SBPOperator.IsNullspaceConsistent.eigenvalue_ne_zero`,
    `SBPOperator.H_mul_tildeDPlus_add_transpose`,
    `SBPOperator.posSemidef_H_mul_tildeDPlus_add_transpose`,
    `SBPOperator.H_mul_tildeDPlus_eq`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2201_01193

open NumericalAnalysis.SummationByParts

/-! ### 1. Complex Eigenpairs of Real Square Matrices -/

section ComplexEigenpair

variable {ι : Type*} [Fintype ι]

/-- Complex eigenpair predicate `(lam, w)` for a real square matrix `M : Matrix ι ι ℝ`:
`w ≠ 0` and `(M.map (algebraMap ℝ ℂ)) *ᵥ w = lam • w`. -/
def IsComplexEigenpair (M : Matrix ι ι ℝ) (lam : ℂ) (w : ι → ℂ) : Prop :=
  w ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ w = lam • w

theorem isComplexEigenpair_def (M : Matrix ι ι ℝ) (lam : ℂ) (w : ι → ℂ) :
    IsComplexEigenpair M lam w = (w ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ w = lam • w) := rfl

@[simp, grind =]
theorem isComplexEigenpair_iff {M : Matrix ι ι ℝ} {lam : ℂ} {w : ι → ℂ} :
    IsComplexEigenpair M lam w ↔ w ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ w = lam • w := Iff.rfl

/-- An eigenvector in a complex eigenpair is nonzero. -/
theorem IsComplexEigenpair.ne_zero {M : Matrix ι ι ℝ} {lam : ℂ} {w : ι → ℂ}
    (h : IsComplexEigenpair M lam w) : w ≠ 0 := h.1

/-- Matrix-vector eigenvalue equation for a complex eigenpair. -/
theorem IsComplexEigenpair.mulVec_eq {M : Matrix ι ι ℝ} {lam : ℂ} {w : ι → ℂ}
    (h : IsComplexEigenpair M lam w) : M.map (algebraMap ℝ ℂ) *ᵥ w = lam • w := h.2

/-- Complex conjugation preserves eigenpairs of a real matrix: if `(lam, w)` is a complex eigenpair
of `M`, then `(star lam, star w)` is also a complex eigenpair of `M`. -/
theorem IsComplexEigenpair.conj {M : Matrix ι ι ℝ} {lam : ℂ} {w : ι → ℂ}
    (h : IsComplexEigenpair M lam w) : IsComplexEigenpair M (star lam) (star w) := by
  refine ⟨star_ne_zero.mpr h.ne_zero, ?_⟩
  have hcongr := congrArg star h.mulVec_eq
  rw [star_smul] at hcongr
  rw [← hcongr]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.conj_ofReal]

/-- Lifting a real eigenpair `(lam, v)` of `M` to a complex eigenpair of `M`. -/
theorem IsComplexEigenpair.of_real {M : Matrix ι ι ℝ} {lam : ℝ} {v : ι → ℝ}
    (hv : v ≠ 0) (hmul : M *ᵥ v = lam • v) :
    IsComplexEigenpair M (lam : ℂ) (fun i ↦ (v i : ℂ)) := by
  refine ⟨?_, ?_⟩
  · intro h0
    apply hv
    ext i
    exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
  · ext i
    have hi := congrArg (algebraMap ℝ ℂ) (congrFun hmul i)
    simpa [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] using hi

/-- Negating a real matrix negates the eigenvalue of any complex eigenpair. -/
theorem isComplexEigenpair_neg_iff (M : Matrix ι ι ℝ) (lam : ℂ) (w : ι → ℂ) :
    IsComplexEigenpair (-M) lam w ↔ IsComplexEigenpair M (-lam) w := by
  rw [isComplexEigenpair_iff, isComplexEigenpair_iff]
  refine and_congr_right fun _ ↦ ?_
  have hneg : (-M).map (algebraMap ℝ ℂ) = -M.map (algebraMap ℝ ℂ) := by
    ext i j; simp
  rw [hneg, Matrix.neg_mulVec, neg_eq_iff_eq_neg, neg_smul]

/-- Equivalence between `IsComplexEigenpair` and `Module.End.HasEigenvector` for the
complexified linear endomorphism `(M.map (algebraMap ℝ ℂ)).mulVecLin`. -/
theorem isComplexEigenpair_iff_hasEigenvector (M : Matrix ι ι ℝ) (lam : ℂ) (w : ι → ℂ) :
    IsComplexEigenpair M lam w ↔
      Module.End.HasEigenvector (M.map (algebraMap ℝ ℂ)).mulVecLin lam w := by
  rw [isComplexEigenpair_iff, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    Matrix.mulVecLin_apply, and_comm]

/-- Existence of a complex eigenpair `(lam, w)` is equivalent to `Module.End.HasEigenvalue` for
`(M.map (algebraMap ℝ ℂ)).mulVecLin`. -/
theorem exists_isComplexEigenpair_iff_hasEigenvalue (M : Matrix ι ι ℝ) (lam : ℂ) :
    (∃ w : ι → ℂ, IsComplexEigenpair M lam w) ↔
      Module.End.HasEigenvalue (M.map (algebraMap ℝ ℂ)).mulVecLin lam := by
  constructor
  · rintro ⟨w, hw⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ((isComplexEigenpair_iff_hasEigenvector M lam w).mp hw)
  · intro h
    obtain ⟨w, hw⟩ := h.exists_hasEigenvector
    exact ⟨w, (isComplexEigenpair_iff_hasEigenvector M lam w).mpr hw⟩

/-- Existence of a complex eigenpair `(lam, w)` is equivalent to `lam` being a complex root of
the characteristic polynomial `M.charpoly`. -/
theorem exists_isComplexEigenpair_iff_aeval_charpoly [DecidableEq ι]
    (M : Matrix ι ι ℝ) (lam : ℂ) :
    (∃ w : ι → ℂ, IsComplexEigenpair M lam w) ↔ Polynomial.aeval lam M.charpoly = 0 := by
  have haeval : Polynomial.aeval lam M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval lam := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun w ↦ ?_
  simp [isComplexEigenpair_iff, Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

/-- `Module.End.HasEigenvalue` for `(M.map (algebraMap ℝ ℂ)).mulVecLin` is equivalent to `lam`
being a root of `M.charpoly`. -/
theorem hasEigenvalue_mulVecLin_iff_aeval_charpoly [DecidableEq ι]
    (M : Matrix ι ι ℝ) (lam : ℂ) :
    Module.End.HasEigenvalue (M.map (algebraMap ℝ ℂ)).mulVecLin lam ↔
      Polynomial.aeval lam M.charpoly = 0 := by
  rw [← exists_isComplexEigenpair_iff_hasEigenvalue, exists_isComplexEigenpair_iff_aeval_charpoly]

/-- Every complex eigenvalue of an invertible real square matrix is nonzero. -/
theorem ne_zero_of_isUnit_of_isComplexEigenpair [DecidableEq ι] {M : Matrix ι ι ℝ}
    {lam : ℂ} {w : ι → ℂ} (hM : IsUnit M) (heig : IsComplexEigenpair M lam w) : lam ≠ 0 := by
  rintro rfl
  have hdet_real : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  have hdet_cplx : (M.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hdet_real
  have hmul : M.map (algebraMap ℝ ℂ) *ᵥ w = 0 := by
    simpa using heig.mulVec_eq
  exact heig.ne_zero (Matrix.eq_zero_of_mulVec_eq_zero hdet_cplx hmul)

end ComplexEigenpair

/-! ### 2. Generalized Upwind SBP Operators -/

/-- Bundled generalized/upwind Summation-By-Parts (SBP) operator pair `(DPlus, DMinus)` of
polynomial order `q ≥ 1` on `[a, b]` (`a < b`) with `(n + 1)` distinct grid nodes
`x : Fin (n + 1) → ℝ`, symmetric positive definite norm matrix `H`, symmetric positive
semidefinite dissipation matrix `S`, and boundary interpolation vectors `p₀, pₙ`. -/
@[ext]
structure SBPOperator (n q : ℕ) (a b : ℝ) where
  /-- Forward/upwind discrete derivative matrix $D_+ \in \mathbb{R}^{(n+1) \times (n+1)}$. -/
  DPlus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  /-- Backward/downwind discrete derivative matrix $D_- \in \mathbb{R}^{(n+1) \times (n+1)}$. -/
  DMinus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  /-- Symmetric positive definite quadrature/norm matrix $H \in \mathbb{R}^{(n+1) \times (n+1)}$. -/
  H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  /-- Symmetric positive semidefinite dissipation matrix $S \in \mathbb{R}^{(n+1) \times (n+1)}$. -/
  S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  /-- Left-boundary interpolation vector $\mathbf{p}_0 \in \mathbb{R}^{n+1}$. -/
  p₀ : Fin (n + 1) → ℝ
  /-- Right-boundary interpolation vector $\mathbf{p}_n \in \mathbb{R}^{n+1}$. -/
  pₙ : Fin (n + 1) → ℝ
  /-- Nodal coordinate vector $\mathbf{x} = (x_0, \dots, x_n)^\top \in \mathbb{R}^{n+1}$. -/
  x : Fin (n + 1) → ℝ
  /-- Non-degeneracy of the physical interval $[a, b]$: $a < b$. -/
  lt_endpoints : a < b
  /-- Positive polynomial accuracy order: $1 \le q$. -/
  one_le_order : 1 ≤ q
  /-- Exact differentiation of constants by $D_+$ ($j = 0$ in (A)): $D_+ \mathbf{1} = \mathbf{0}$.
  -/
  mulVec_DPlus_one : DPlus *ᵥ 1 = 0
  /-- Monomial differentiation accuracy of $D_+$ ($1 \le j \le q$ in (A)):
  $D_+ \mathbf{x}^{k+1} = (k + 1) \mathbf{x}^k$ for $k + 1 \le q$. -/
  mulVec_DPlus_pow :
    ∀ k : ℕ, k + 1 ≤ q → DPlus *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k)
  /-- Exact differentiation of constants by $D_-$ ($j = 0$ in (A)): $D_- \mathbf{1} = \mathbf{0}$.
  -/
  mulVec_DMinus_one : DMinus *ᵥ 1 = 0
  /-- Monomial differentiation accuracy of $D_-$ ($1 \le j \le q$ in (A)):
  $D_- \mathbf{x}^{k+1} = (k + 1) \mathbf{x}^k$ for $k + 1 \le q$. -/
  mulVec_DMinus_pow :
    ∀ k : ℕ, k + 1 ≤ q → DMinus *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k)
  /-- Left-endpoint monomial interpolation accuracy ($0 \le j \le q$ in (A)):
  $\mathbf{p}_0^\top \mathbf{x}^j = a^j$. -/
  dotProduct_p₀_pow : ∀ j : ℕ, j ≤ q → p₀ ⬝ᵥ (x ^ j) = a ^ j
  /-- Right-endpoint monomial interpolation accuracy ($0 \le j \le q$ in (A)):
  $\mathbf{p}_n^\top \mathbf{x}^j = b^j$. -/
  dotProduct_pₙ_pow : ∀ j : ℕ, j ≤ q → pₙ ⬝ᵥ (x ^ j) = b ^ j
  /-- Symmetry and positive definiteness of $H$ ((B): $H = H^\top > 0$). -/
  posDef_H : H.PosDef
  /-- Symmetry and positive semidefiniteness of $S$ ((C): $S = S^\top \ge 0$). -/
  posSemidef_S : S.PosSemidef
  /-- Upwind self-SBP identity ((C)):
  $H D_+ + D_+^\top H = -\mathbf{p}_0 \mathbf{p}_0^\top + \mathbf{p}_n \mathbf{p}_n^\top + S$. -/
  sbp_DPlus : H * DPlus + DPlusᵀ * H = -Matrix.vecMulVec p₀ p₀ + Matrix.vecMulVec pₙ pₙ + S
  /-- Dual upwind SBP identity ((D)):
  $H D_+ + D_-^\top H = -\mathbf{p}_0 \mathbf{p}_0^\top + \mathbf{p}_n \mathbf{p}_n^\top$. -/
  sbp_DMinus : H * DPlus + DMinusᵀ * H = -Matrix.vecMulVec p₀ p₀ + Matrix.vecMulVec pₙ pₙ
  /-- Pairwise distinctness of the grid nodes ((E): $x_i \neq x_j$ for $i \neq j$). -/
  injective_x : Function.Injective x

/-- Unbundled predicate asserting that `(DPlus, DMinus)` forms a pair of SBP operators of order
`q ≥ 1` on `[a, b]` (`a < b`), matching items (A)–(E) directly via existence of `H, S, p₀, pₙ, x`.
-/
def IsSBPOperatorPair {n : ℕ} (q : ℕ) (a b : ℝ)
    (DPlus DMinus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  a < b ∧ 1 ≤ q ∧
    ∃ (H S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p₀ pₙ x : Fin (n + 1) → ℝ),
      (DPlus *ᵥ 1 = 0 ∧
        (∀ k : ℕ, k + 1 ≤ q → DPlus *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k)) ∧
        DMinus *ᵥ 1 = 0 ∧
        (∀ k : ℕ, k + 1 ≤ q → DMinus *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k)) ∧
        (∀ j : ℕ, j ≤ q → p₀ ⬝ᵥ (x ^ j) = a ^ j) ∧
        (∀ j : ℕ, j ≤ q → pₙ ⬝ᵥ (x ^ j) = b ^ j)) ∧
      H.PosDef ∧
      (H * DPlus + DPlusᵀ * H = -Matrix.vecMulVec p₀ p₀ + Matrix.vecMulVec pₙ pₙ + S ∧
        S.PosSemidef) ∧
      H * DPlus + DMinusᵀ * H = -Matrix.vecMulVec p₀ p₀ + Matrix.vecMulVec pₙ pₙ ∧
      Function.Injective x

theorem isSBPOperatorPair_def {n : ℕ} (q : ℕ) (a b : ℝ)
    (DPlus DMinus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsSBPOperatorPair q a b DPlus DMinus =
      (a < b ∧ 1 ≤ q ∧
        ∃ (H S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p₀ pₙ x : Fin (n + 1) → ℝ),
          (DPlus *ᵥ 1 = 0 ∧
            (∀ k : ℕ, k + 1 ≤ q → DPlus *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k)) ∧
            DMinus *ᵥ 1 = 0 ∧
            (∀ k : ℕ, k + 1 ≤ q → DMinus *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k)) ∧
            (∀ j : ℕ, j ≤ q → p₀ ⬝ᵥ (x ^ j) = a ^ j) ∧
            (∀ j : ℕ, j ≤ q → pₙ ⬝ᵥ (x ^ j) = b ^ j)) ∧
          H.PosDef ∧
          (H * DPlus + DPlusᵀ * H = -Matrix.vecMulVec p₀ p₀ + Matrix.vecMulVec pₙ pₙ + S ∧
            S.PosSemidef) ∧
          H * DPlus + DMinusᵀ * H = -Matrix.vecMulVec p₀ p₀ + Matrix.vecMulVec pₙ pₙ ∧
          Function.Injective x) := rfl

/-- Explicit item-for-item characterization of `IsSBPOperatorPair` matching conditions (A)–(E). -/
@[simp, grind =]
theorem isSBPOperatorPair_iff {n : ℕ} {q : ℕ} {a b : ℝ}
    {DPlus DMinus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    IsSBPOperatorPair q a b DPlus DMinus ↔
      a < b ∧ 1 ≤ q ∧
        ∃ (H S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p₀ pₙ x : Fin (n + 1) → ℝ),
          (DPlus *ᵥ 1 = 0 ∧
            (∀ k : ℕ, k + 1 ≤ q → DPlus *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k)) ∧
            DMinus *ᵥ 1 = 0 ∧
            (∀ k : ℕ, k + 1 ≤ q → DMinus *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k)) ∧
            (∀ j : ℕ, j ≤ q → p₀ ⬝ᵥ (x ^ j) = a ^ j) ∧
            (∀ j : ℕ, j ≤ q → pₙ ⬝ᵥ (x ^ j) = b ^ j)) ∧
          H.PosDef ∧
          (H * DPlus + DPlusᵀ * H = -Matrix.vecMulVec p₀ p₀ + Matrix.vecMulVec pₙ pₙ + S ∧
            S.PosSemidef) ∧
          H * DPlus + DMinusᵀ * H = -Matrix.vecMulVec p₀ p₀ + Matrix.vecMulVec pₙ pₙ ∧
          Function.Injective x := Iff.rfl

/-- Every bundled `SBPOperator` witnesses `IsSBPOperatorPair` on `(op.DPlus, op.DMinus)`. -/
theorem SBPOperator.isSBPOperatorPair {n q : ℕ} {a b : ℝ} (op : SBPOperator n q a b) :
    IsSBPOperatorPair q a b op.DPlus op.DMinus :=
  ⟨op.lt_endpoints, op.one_le_order, op.H, op.S, op.p₀, op.pₙ, op.x,
    ⟨op.mulVec_DPlus_one, op.mulVec_DPlus_pow, op.mulVec_DMinus_one, op.mulVec_DMinus_pow,
      op.dotProduct_p₀_pow, op.dotProduct_pₙ_pow⟩,
    op.posDef_H, ⟨op.sbp_DPlus, op.posSemidef_S⟩, op.sbp_DMinus, op.injective_x⟩

/-- `IsSBPOperatorPair` holds iff `(DPlus, DMinus)` arises from a bundled `SBPOperator`. -/
theorem isSBPOperatorPair_iff_exists_sbpOperator {n q : ℕ} {a b : ℝ}
    {DPlus DMinus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    IsSBPOperatorPair q a b DPlus DMinus ↔
      ∃ op : SBPOperator n q a b, op.DPlus = DPlus ∧ op.DMinus = DMinus := by
  constructor
  · rintro ⟨hab, hq, H, S, p₀, pₙ, x, ⟨hDp1, hDpk, hDm1, hDmk, hp0, hpn⟩,
      hH, ⟨hsbpP, hS⟩, hsbpM, hx⟩
    exact ⟨⟨DPlus, DMinus, H, S, p₀, pₙ, x, hab, hq, hDp1, hDpk, hDm1, hDmk, hp0, hpn,
      hH, hS, hsbpP, hsbpM, hx⟩, rfl, rfl⟩
  · rintro ⟨op, rfl, rfl⟩
    exact op.isSBPOperatorPair

/-! ### 3. Core Algebraic Consequences & Derived Section 2 Identities -/

namespace SBPOperator

section AlgebraicIdentities

variable {n q : ℕ} {a b : ℝ}

/-- Symmetry of the norm matrix $H$: $H^\top = H$. -/
@[simp]
theorem transpose_H (op : SBPOperator n q a b) : op.Hᵀ = op.H :=
  Matrix.isHermitian_iff_isSymm.mp op.posDef_H.isHermitian

/-- Symmetry of the dissipation matrix $S$: $S^\top = S$. -/
@[simp]
theorem transpose_S (op : SBPOperator n q a b) : op.Sᵀ = op.S :=
  Matrix.isHermitian_iff_isSymm.mp op.posSemidef_S.isHermitian

/-- Invertibility of the positive definite norm matrix $H$. -/
theorem isUnit_H (op : SBPOperator n q a b) : IsUnit op.H :=
  op.posDef_H.isUnit

/-- Invertibility of $\det H$. -/
theorem isUnit_det_H (op : SBPOperator n q a b) : IsUnit op.H.det :=
  (Matrix.isUnit_iff_isUnit_det op.H).mp op.isUnit_H

/-- Right inverse identity $H H^{-1} = I$. -/
theorem mul_inv_H (op : SBPOperator n q a b) : op.H * op.H⁻¹ = 1 :=
  Matrix.mul_nonsing_inv op.H op.isUnit_det_H

/-- Left inverse identity $H^{-1} H = I$. -/
theorem inv_H_mul (op : SBPOperator n q a b) : op.H⁻¹ * op.H = 1 :=
  Matrix.nonsing_inv_mul op.H op.isUnit_det_H

/-- Positive definiteness of $H^{-1}$. -/
theorem posDef_inv_H (op : SBPOperator n q a b) : op.H⁻¹.PosDef :=
  op.posDef_H.inv

/-- Symmetry of $H^{-1}$: $(H^{-1})^\top = H^{-1}$. -/
theorem transpose_inv_H (op : SBPOperator n q a b) : (op.H⁻¹)ᵀ = op.H⁻¹ :=
  Matrix.isHermitian_iff_isSymm.mp op.posDef_inv_H.isHermitian

/-- Left-boundary interpolation of $\mathbf{1}$: $\mathbf{p}_0^\top \mathbf{1} = 1$. -/
@[simp]
theorem dotProduct_p₀_one (op : SBPOperator n q a b) : op.p₀ ⬝ᵥ 1 = 1 := by
  simpa using op.dotProduct_p₀_pow 0 (Nat.zero_le q)

/-- Right-boundary interpolation of $\mathbf{1}$: $\mathbf{p}_n^\top \mathbf{1} = 1$. -/
@[simp]
theorem dotProduct_pₙ_one (op : SBPOperator n q a b) : op.pₙ ⬝ᵥ 1 = 1 := by
  simpa using op.dotProduct_pₙ_pow 0 (Nat.zero_le q)

/-- Exact differentiation of the linear coordinate vector $\mathbf{x}$ by $D_+$:
$D_+ \mathbf{x} = \mathbf{1}$. -/
@[simp]
theorem mulVec_DPlus_x (op : SBPOperator n q a b) : op.DPlus *ᵥ op.x = 1 := by
  simpa using op.mulVec_DPlus_pow 0 op.one_le_order

/-- Exact differentiation of the linear coordinate vector $\mathbf{x}$ by $D_-$:
$D_- \mathbf{x} = \mathbf{1}$. -/
@[simp]
theorem mulVec_DMinus_x (op : SBPOperator n q a b) : op.DMinus *ᵥ op.x = 1 := by
  simpa using op.mulVec_DMinus_pow 0 op.one_le_order

/-- Left-endpoint interpolation of the linear coordinate vector $\mathbf{x}$:
$\mathbf{p}_0^\top \mathbf{x} = a$. -/
@[simp]
theorem dotProduct_p₀_x (op : SBPOperator n q a b) : op.p₀ ⬝ᵥ op.x = a := by
  simpa using op.dotProduct_p₀_pow 1 op.one_le_order

/-- Right-endpoint interpolation of the linear coordinate vector $\mathbf{x}$:
$\mathbf{p}_n^\top \mathbf{x} = b$. -/
@[simp]
theorem dotProduct_pₙ_x (op : SBPOperator n q a b) : op.pₙ ⬝ᵥ op.x = b := by
  simpa using op.dotProduct_pₙ_pow 1 op.one_le_order

/-- Any SBP operator (which has order $q \ge 1$) requires at least two grid nodes ($1 \le n$). -/
theorem one_le_n (op : SBPOperator n q a b) : 1 ≤ n := by
  by_contra! hn
  have hn0 : n = 0 := Nat.lt_one_iff.mp hn
  subst hn0
  have hx : op.x = op.x 0 • (1 : Fin 1 → ℝ) := by
    ext i
    fin_cases i
    simp
  have h1 : op.DPlus *ᵥ op.x = 1 := op.mulVec_DPlus_x
  rw [hx, Matrix.mulVec_smul, op.mulVec_DPlus_one, smul_zero] at h1
  exact zero_ne_one (congrFun h1 0)

/-- Restriction of an `SBPOperator` of order `q` to any lower positive order `1 ≤ q' ≤ q`. -/
def monoOrder {q' : ℕ} (op : SBPOperator n q a b) (hq1 : 1 ≤ q') (hq' : q' ≤ q) :
    SBPOperator n q' a b where
  DPlus := op.DPlus
  DMinus := op.DMinus
  H := op.H
  S := op.S
  p₀ := op.p₀
  pₙ := op.pₙ
  x := op.x
  lt_endpoints := op.lt_endpoints
  one_le_order := hq1
  mulVec_DPlus_one := op.mulVec_DPlus_one
  mulVec_DPlus_pow := fun k hk ↦ op.mulVec_DPlus_pow k (hk.trans hq')
  mulVec_DMinus_one := op.mulVec_DMinus_one
  mulVec_DMinus_pow := fun k hk ↦ op.mulVec_DMinus_pow k (hk.trans hq')
  dotProduct_p₀_pow := fun j hj ↦ op.dotProduct_p₀_pow j (hj.trans hq')
  dotProduct_pₙ_pow := fun j hj ↦ op.dotProduct_pₙ_pow j (hj.trans hq')
  posDef_H := op.posDef_H
  posSemidef_S := op.posSemidef_S
  sbp_DPlus := op.sbp_DPlus
  sbp_DMinus := op.sbp_DMinus
  injective_x := op.injective_x

@[simp] theorem monoOrder_DPlus {q' : ℕ} (op : SBPOperator n q a b) (hq1 : 1 ≤ q') (hq' : q' ≤ q) :
    (op.monoOrder hq1 hq').DPlus = op.DPlus := rfl

@[simp] theorem monoOrder_DMinus {q' : ℕ} (op : SBPOperator n q a b) (hq1 : 1 ≤ q') (hq' : q' ≤ q) :
    (op.monoOrder hq1 hq').DMinus = op.DMinus := rfl

@[simp] theorem monoOrder_H {q' : ℕ} (op : SBPOperator n q a b) (hq1 : 1 ≤ q') (hq' : q' ≤ q) :
    (op.monoOrder hq1 hq').H = op.H := rfl

@[simp] theorem monoOrder_S {q' : ℕ} (op : SBPOperator n q a b) (hq1 : 1 ≤ q') (hq' : q' ≤ q) :
    (op.monoOrder hq1 hq').S = op.S := rfl

@[simp] theorem monoOrder_p₀ {q' : ℕ} (op : SBPOperator n q a b) (hq1 : 1 ≤ q') (hq' : q' ≤ q) :
    (op.monoOrder hq1 hq').p₀ = op.p₀ := rfl

@[simp] theorem monoOrder_pₙ {q' : ℕ} (op : SBPOperator n q a b) (hq1 : 1 ≤ q') (hq' : q' ≤ q) :
    (op.monoOrder hq1 hq').pₙ = op.pₙ := rfl

@[simp] theorem monoOrder_x {q' : ℕ} (op : SBPOperator n q a b) (hq1 : 1 ≤ q') (hq' : q' ≤ q) :
    (op.monoOrder hq1 hq').x = op.x := rfl

/-- Upwind-downwind difference relation $H (D_+ - D_-) = S$, obtained by subtracting the dual SBP
relation (D) from (C) and transposing. -/
theorem H_mul_sub_DMinus (op : SBPOperator n q a b) : op.H * (op.DPlus - op.DMinus) = op.S := by
  have hsub : (op.DPlusᵀ - op.DMinusᵀ) * op.H = op.S := by
    calc
      (op.DPlusᵀ - op.DMinusᵀ) * op.H
        = (op.H * op.DPlus + op.DPlusᵀ * op.H) - (op.H * op.DPlus + op.DMinusᵀ * op.H) := by
            rw [Matrix.sub_mul]
            abel
      _ = (-Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.pₙ op.pₙ + op.S) -
            (-Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.pₙ op.pₙ) := by
            rw [op.sbp_DPlus, op.sbp_DMinus]
      _ = op.S := add_sub_cancel_left _ _
  have htr := congrArg Matrix.transpose hsub
  rwa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
    Matrix.transpose_transpose, op.transpose_H, op.transpose_S] at htr

/-- Explicit expression for the downwind operator $D_- = D_+ - H^{-1} S$. -/
theorem DMinus_eq (op : SBPOperator n q a b) : op.DMinus = op.DPlus - op.H⁻¹ * op.S := by
  have hmul : op.DPlus - op.DMinus = op.H⁻¹ * op.S := by
    calc
      op.DPlus - op.DMinus = (op.H⁻¹ * op.H) * (op.DPlus - op.DMinus) := by
        rw [op.inv_H_mul, Matrix.one_mul]
      _ = op.H⁻¹ * (op.H * (op.DPlus - op.DMinus)) := by rw [Matrix.mul_assoc]
      _ = op.H⁻¹ * op.S := by rw [op.H_mul_sub_DMinus]
  rw [← hmul, sub_sub_cancel]

/-- Polynomial dissipation annihilation identity $S \mathbf{x}^j = \mathbf{0}$ for $0 \le j \le q$.
-/
theorem mulVec_S_pow (op : SBPOperator n q a b) {j : ℕ} (hj : j ≤ q) :
    op.S *ᵥ (op.x ^ j) = 0 := by
  rw [← op.H_mul_sub_DMinus, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  rcases j with _ | k
  · simp [op.mulVec_DPlus_one, op.mulVec_DMinus_one]
  · rw [op.mulVec_DPlus_pow k hj, op.mulVec_DMinus_pow k hj, sub_self, Matrix.mulVec_zero]

/-- Constant annihilation identity $S \mathbf{1} = \mathbf{0}$. -/
@[simp]
theorem mulVec_S_one (op : SBPOperator n q a b) : op.S *ᵥ 1 = 0 := by
  simpa using op.mulVec_S_pow (Nat.zero_le q)

end AlgebraicIdentities

/-! ### 4. Penalty-Modified Operator $\tilde{D}_+$ and Nullspace Consistency -/

section TildeDPlusAndNullspace

variable {n q : ℕ} {a b : ℝ}

/-- Penalty-modified forward SBP operator
$\tilde{D}_+ = D_+ + H^{-1} \mathbf{p}_0 \mathbf{p}_0^\top$ arising from the $\sigma = 1$ inflow
SAT boundary penalty at $x = a$. -/
noncomputable def tildeDPlus (op : SBPOperator n q a b) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  op.DPlus + op.H⁻¹ * Matrix.vecMulVec op.p₀ op.p₀

theorem tildeDPlus_def (op : SBPOperator n q a b) :
    op.tildeDPlus = op.DPlus + op.H⁻¹ * Matrix.vecMulVec op.p₀ op.p₀ := rfl

private theorem vecMulVec_mulVec_eq {m : ℕ} (p v u : Fin m → ℝ) :
    Matrix.vecMulVec p v *ᵥ u = (v ⬝ᵥ u) • p := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

private theorem posSemidef_vecMulVec_self {m : ℕ} (p : Fin m → ℝ) :
    (Matrix.vecMulVec p p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.transpose_vecMulVec p p)) fun u ↦ ?_
  have hstar : star u = u := rfl
  rw [hstar, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm u p, ← sq]
  exact sq_nonneg (p ⬝ᵥ u)

/-- Action of $\tilde{D}_+$ on a grid vector $u$:
$\tilde{D}_+ u = D_+ u + (\mathbf{p}_0^\top u) H^{-1} \mathbf{p}_0$. -/
@[simp, grind =]
theorem mulVec_tildeDPlus (op : SBPOperator n q a b) (u : Fin (n + 1) → ℝ) :
    op.tildeDPlus *ᵥ u = op.DPlus *ᵥ u + (op.p₀ ⬝ᵥ u) • (op.H⁻¹ *ᵥ op.p₀) := by
  rw [tildeDPlus_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, vecMulVec_mulVec_eq,
    Matrix.mulVec_smul]

/-- Equivalence of the $\sigma = 1$ SBP-SAT discretization
$D_+ u = f + (u_0 - \mathbf{p}_0^\top u) H^{-1} \mathbf{p}_0$ with the collected linear system
$\tilde{D}_+ u = f + u_0 H^{-1} \mathbf{p}_0$. -/
theorem sbp_sat_iff_mulVec_tildeDPlus (op : SBPOperator n q a b)
    (f : Fin (n + 1) → ℝ) (u₀ : ℝ) (u : Fin (n + 1) → ℝ) :
    op.DPlus *ᵥ u = f + (u₀ - op.p₀ ⬝ᵥ u) • (op.H⁻¹ *ᵥ op.p₀) ↔
      op.tildeDPlus *ᵥ u = f + u₀ • (op.H⁻¹ *ᵥ op.p₀) := by
  rw [op.mulVec_tildeDPlus, sub_smul]
  constructor <;> intro h
  · rw [h]
    abel
  · calc
      op.DPlus *ᵥ u = (op.DPlus *ᵥ u + (op.p₀ ⬝ᵥ u) • (op.H⁻¹ *ᵥ op.p₀)) -
          (op.p₀ ⬝ᵥ u) • (op.H⁻¹ *ᵥ op.p₀) := by abel
      _ = (f + u₀ • (op.H⁻¹ *ᵥ op.p₀)) - (op.p₀ ⬝ᵥ u) • (op.H⁻¹ *ᵥ op.p₀) := by rw [h]
      _ = f + (u₀ • (op.H⁻¹ *ᵥ op.p₀) - (op.p₀ ⬝ᵥ u) • (op.H⁻¹ *ᵥ op.p₀)) := by abel

/-- Every data pair $(f, u_0)$ admits a unique solution $u$ to
$\tilde{D}_+ u = f + u_0 H^{-1} \mathbf{p}_0$ if and only if $\tilde{D}_+$ is invertible. -/
theorem forall_existsUnique_tildeDPlus_iff_isUnit_tildeDPlus (op : SBPOperator n q a b) :
    (∀ (f : Fin (n + 1) → ℝ) (u₀ : ℝ),
      ∃! u : Fin (n + 1) → ℝ, op.tildeDPlus *ᵥ u = f + u₀ • (op.H⁻¹ *ᵥ op.p₀)) ↔
      IsUnit op.tildeDPlus := by
  constructor
  · intro huniq
    rw [← Matrix.mulVec_injective_iff_isUnit]
    have hker : LinearMap.ker op.tildeDPlus.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      obtain ⟨u, _, hu_uniq⟩ := huniq 0 0
      have hv0 : op.tildeDPlus *ᵥ v = 0 + (0 : ℝ) • (op.H⁻¹ *ᵥ op.p₀) := by
        simpa using LinearMap.mem_ker.mp hv
      have h00 : op.tildeDPlus *ᵥ 0 = 0 + (0 : ℝ) • (op.H⁻¹ *ᵥ op.p₀) := by simp
      exact (hu_uniq v hv0).trans (hu_uniq 0 h00).symm
    exact LinearMap.ker_eq_bot.mp hker
  · intro hU f u₀
    have hdet : IsUnit op.tildeDPlus.det := (Matrix.isUnit_iff_isUnit_det _).mp hU
    set rhs := f + u₀ • (op.H⁻¹ *ᵥ op.p₀)
    refine ⟨op.tildeDPlus⁻¹ *ᵥ rhs, ?_, ?_⟩
    · dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    · intro u hu
      calc
        u = (op.tildeDPlus⁻¹ * op.tildeDPlus) *ᵥ u := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = op.tildeDPlus⁻¹ *ᵥ (op.tildeDPlus *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = op.tildeDPlus⁻¹ *ᵥ rhs := by rw [hu]

/-- Every data pair $(f, u_0)$ admits a unique solution $u$ to the $\sigma = 1$ SBP-SAT system
$D_+ u = f + (u_0 - \mathbf{p}_0^\top u) H^{-1} \mathbf{p}_0$ if and only if $\tilde{D}_+$ is
invertible. -/
theorem forall_existsUnique_sbp_sat_iff_isUnit_tildeDPlus (op : SBPOperator n q a b) :
    (∀ (f : Fin (n + 1) → ℝ) (u₀ : ℝ),
      ∃! u : Fin (n + 1) → ℝ, op.DPlus *ᵥ u = f + (u₀ - op.p₀ ⬝ᵥ u) • (op.H⁻¹ *ᵥ op.p₀)) ↔
      IsUnit op.tildeDPlus := by
  simp_rw [op.sbp_sat_iff_mulVec_tildeDPlus]
  exact op.forall_existsUnique_tildeDPlus_iff_isUnit_tildeDPlus

/-- Left-multiplication of $\tilde{D}_+$ by $H$ cancels $H^{-1}$:
$H \tilde{D}_+ = H D_+ + \mathbf{p}_0 \mathbf{p}_0^\top$. -/
theorem H_mul_tildeDPlus (op : SBPOperator n q a b) :
    op.H * op.tildeDPlus = op.H * op.DPlus + Matrix.vecMulVec op.p₀ op.p₀ := by
  rw [tildeDPlus_def, Matrix.mul_add, ← Matrix.mul_assoc, op.mul_inv_H, Matrix.one_mul]

/-- Symmetric-part SBP identity for $\tilde{D}_+$:
$H \tilde{D}_+ + \tilde{D}_+^\top H =
\mathbf{p}_0 \mathbf{p}_0^\top + \mathbf{p}_n \mathbf{p}_n^\top + S$. -/
theorem H_mul_tildeDPlus_add_transpose (op : SBPOperator n q a b) :
    op.H * op.tildeDPlus + op.tildeDPlusᵀ * op.H =
      Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.pₙ op.pₙ + op.S := by
  have htr : op.tildeDPlusᵀ * op.H = op.DPlusᵀ * op.H + Matrix.vecMulVec op.p₀ op.p₀ := by
    have h := congrArg Matrix.transpose op.H_mul_tildeDPlus
    rwa [Matrix.transpose_mul, op.transpose_H, Matrix.transpose_add, Matrix.transpose_mul,
      op.transpose_H, Matrix.transpose_vecMulVec] at h
  calc
    op.H * op.tildeDPlus + op.tildeDPlusᵀ * op.H
      = (op.H * op.DPlus + op.DPlusᵀ * op.H) +
          (Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.p₀ op.p₀) := by
        rw [op.H_mul_tildeDPlus, htr]
        abel
    _ = (-Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.pₙ op.pₙ + op.S) +
          (Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.p₀ op.p₀) := by
        rw [op.sbp_DPlus]
    _ = Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.pₙ op.pₙ + op.S := by abel

/-- Positive semidefiniteness of the symmetric Lyapunov combination
$H \tilde{D}_+ + \tilde{D}_+^\top H \ge 0$. -/
theorem posSemidef_H_mul_tildeDPlus_add_transpose (op : SBPOperator n q a b) :
    (op.H * op.tildeDPlus + op.tildeDPlusᵀ * op.H).PosSemidef := by
  rw [op.H_mul_tildeDPlus_add_transpose]
  exact ((posSemidef_vecMulVec_self op.p₀).add (posSemidef_vecMulVec_self op.pₙ)).add
    op.posSemidef_S

/-- Dual SBP representation of $H \tilde{D}_+$ in terms of $D_-$:
$H \tilde{D}_+ = \mathbf{p}_n \mathbf{p}_n^\top - D_-^\top H$. -/
theorem H_mul_tildeDPlus_eq (op : SBPOperator n q a b) :
    op.H * op.tildeDPlus = Matrix.vecMulVec op.pₙ op.pₙ - op.DMinusᵀ * op.H := by
  rw [op.H_mul_tildeDPlus]
  have hd : op.H * op.DPlus =
      -Matrix.vecMulVec op.p₀ op.p₀ + Matrix.vecMulVec op.pₙ op.pₙ - op.DMinusᵀ * op.H :=
    eq_sub_of_add_eq op.sbp_DMinus
  rw [hd]
  abel

/-- Nullspace consistency of an SBP operator: $\ker(D_+) = \mathrm{span}\{\mathbf{1}\}$. -/
def IsNullspaceConsistent (op : SBPOperator n q a b) : Prop :=
  LinearMap.ker op.DPlus.mulVecLin = Submodule.span ℝ {1}

theorem isNullspaceConsistent_def (op : SBPOperator n q a b) :
    op.IsNullspaceConsistent = (LinearMap.ker op.DPlus.mulVecLin = Submodule.span ℝ {1}) := rfl

@[simp, grind =]
theorem isNullspaceConsistent_iff (op : SBPOperator n q a b) :
    op.IsNullspaceConsistent ↔ LinearMap.ker op.DPlus.mulVecLin = Submodule.span ℝ {1} := Iff.rfl

/-- Elementwise characterization of nullspace consistency: $D_+ v = 0$ iff $v = c \mathbf{1}$
for some scalar $c \in \mathbb{R}$. -/
theorem isNullspaceConsistent_iff_forall (op : SBPOperator n q a b) :
    op.IsNullspaceConsistent ↔
      ∀ v : Fin (n + 1) → ℝ, op.DPlus *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • (1 : Fin (n + 1) → ℝ) := by
  rw [isNullspaceConsistent_iff, Submodule.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  exact iff_congr Iff.rfl (exists_congr fun c ↦ eq_comm)

/-- Since $D_+ \mathbf{1} = 0$ holds automatically for every SBP operator, nullspace consistency is
equivalent to requiring every vector in $\ker(D_+)$ to be a scalar multiple of $\mathbf{1}$. -/
theorem isNullspaceConsistent_iff_eq_smul_one_of_mulVec_eq_zero (op : SBPOperator n q a b) :
    op.IsNullspaceConsistent ↔
      ∀ v : Fin (n + 1) → ℝ, op.DPlus *ᵥ v = 0 → ∃ c : ℝ, v = c • (1 : Fin (n + 1) → ℝ) := by
  rw [op.isNullspaceConsistent_iff_forall]
  refine forall_congr' fun v ↦ ⟨fun h ↦ h.mp, fun h ↦ ⟨h, ?_⟩⟩
  rintro ⟨c, rfl⟩
  rw [Matrix.mulVec_smul, op.mulVec_DPlus_one, smul_zero]

/-- **Nullspace consistency criterion for invertibility of $\tilde{D}_+$**:
$\tilde{D}_+ = D_+ + H^{-1} \mathbf{p}_0 \mathbf{p}_0^\top$ is invertible if and only if $D_+$ is
nullspace consistent ($\ker(D_+) = \mathrm{span}\{\mathbf{1}\}$). -/
theorem isUnit_tildeDPlus_iff_isNullspaceConsistent (op : SBPOperator n q a b) :
    IsUnit op.tildeDPlus ↔ op.IsNullspaceConsistent := by
  rw [← Matrix.mulVec_injective_iff_isUnit,
    op.isNullspaceConsistent_iff_eq_smul_one_of_mulVec_eq_zero]
  constructor
  · intro hinj v hv
    set c : ℝ := op.p₀ ⬝ᵥ v
    set u : Fin (n + 1) → ℝ := v - c • 1
    have hp0u : op.p₀ ⬝ᵥ u = 0 := by
      simp [u, c, dotProduct_sub, dotProduct_smul, op.dotProduct_p₀_one]
    have hDpu : op.DPlus *ᵥ u = 0 := by
      simp [u, Matrix.mulVec_sub, Matrix.mulVec_smul, hv, op.mulVec_DPlus_one]
    have htu : op.tildeDPlus *ᵥ u = op.tildeDPlus *ᵥ 0 := by
      rw [Matrix.mulVec_zero, op.mulVec_tildeDPlus, hDpu, hp0u, zero_smul, add_zero]
    have hu0 : u = 0 := hinj htu
    exact ⟨c, sub_eq_zero.mp hu0⟩
  · intro hnc
    have hker : LinearMap.ker op.tildeDPlus.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
      have hquad_zero : u ⬝ᵥ ((op.H * op.tildeDPlus + op.tildeDPlusᵀ * op.H) *ᵥ u) = 0 := by
        rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu,
          Matrix.mulVec_zero, dotProduct_zero, zero_add, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, hu, zero_dotProduct]
      have hquad_rhs :
          u ⬝ᵥ ((op.H * op.tildeDPlus + op.tildeDPlusᵀ * op.H) *ᵥ u) =
            (op.p₀ ⬝ᵥ u) ^ 2 + (op.pₙ ⬝ᵥ u) ^ 2 + u ⬝ᵥ (op.S *ᵥ u) := by
        rw [op.H_mul_tildeDPlus_add_transpose, Matrix.add_mulVec, Matrix.add_mulVec,
          dotProduct_add, dotProduct_add, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm u op.p₀, dotProduct_comm u op.pₙ, sq, sq]
      have hS_nonneg : 0 ≤ u ⬝ᵥ (op.S *ᵥ u) := by
        simpa using op.posSemidef_S.dotProduct_mulVec_nonneg u
      have hp0_sq_nonneg : 0 ≤ (op.p₀ ⬝ᵥ u) ^ 2 := sq_nonneg _
      have hpn_sq_nonneg : 0 ≤ (op.pₙ ⬝ᵥ u) ^ 2 := sq_nonneg _
      have hp0_sq_zero : (op.p₀ ⬝ᵥ u) ^ 2 = 0 := by linarith [hquad_zero, hquad_rhs]
      have hp0u : op.p₀ ⬝ᵥ u = 0 := sq_eq_zero_iff.mp hp0_sq_zero
      have hDpu : op.DPlus *ᵥ u = 0 := by
        have ht := op.mulVec_tildeDPlus u
        rw [hu, hp0u, zero_smul, add_zero] at ht
        exact ht.symm
      obtain ⟨c, rfl⟩ := hnc u hDpu
      have hc0 : c = 0 := by
        simpa [dotProduct_smul, op.dotProduct_p₀_one] using hp0u
      simp [hc0]
    exact LinearMap.ker_eq_bot.mp hker

/-- Determinant form of the nullspace consistency criterion: $\det \tilde{D}_+$ is a unit in
$\mathbb{R}$ if and only if $D_+$ is nullspace consistent. -/
theorem isUnit_det_tildeDPlus_iff_isNullspaceConsistent (op : SBPOperator n q a b) :
    IsUnit op.tildeDPlus.det ↔ op.IsNullspaceConsistent := by
  rw [← Matrix.isUnit_iff_isUnit_det, op.isUnit_tildeDPlus_iff_isNullspaceConsistent]

/-- Linear-system bijectivity form of the nullspace consistency criterion: `op.tildeDPlus.mulVec` is
bijective on $\mathbb{R}^{n+1}$ if and only if $D_+$ is nullspace consistent. -/
theorem bijective_mulVec_tildeDPlus_iff_isNullspaceConsistent (op : SBPOperator n q a b) :
    Function.Bijective op.tildeDPlus.mulVec ↔ op.IsNullspaceConsistent := by
  have hbij : Function.Bijective op.tildeDPlus.mulVec ↔
      Function.Injective op.tildeDPlus.mulVec := by
    change Function.Bijective op.tildeDPlus.mulVecLin ↔
      Function.Injective op.tildeDPlus.mulVecLin
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
  rw [hbij, Matrix.mulVec_injective_iff_isUnit, op.isUnit_tildeDPlus_iff_isNullspaceConsistent]

/-- For a nullspace consistent SBP operator, every complex eigenvalue of $\tilde{D}_+$ is nonzero.
-/
theorem IsNullspaceConsistent.eigenvalue_ne_zero {op : SBPOperator n q a b}
    {lam : ℂ} {w : Fin (n + 1) → ℂ} (hnc : op.IsNullspaceConsistent)
    (heig : IsComplexEigenpair op.tildeDPlus lam w) : lam ≠ 0 :=
  ne_zero_of_isUnit_of_isComplexEigenpair
    (op.isUnit_tildeDPlus_iff_isNullspaceConsistent.mpr hnc) heig

end TildeDPlusAndNullspace

/-! ### 5. The Eigenvalue Property and `PaperLib` Bridges -/

section EigenvaluePropertyAndFSBP

variable {n q : ℕ} {a b : ℝ}

/-- The SBP **eigenvalue property**: every complex eigenvalue $\lambda$ of $\tilde{D}_+$ has
strictly positive real part ($\mathrm{Re}(\lambda) > 0$). -/
def HasEigenvalueProperty (op : SBPOperator n q a b) : Prop :=
  ∀ (lam : ℂ) (w : Fin (n + 1) → ℂ), IsComplexEigenpair op.tildeDPlus lam w → 0 < lam.re

theorem hasEigenvalueProperty_def (op : SBPOperator n q a b) :
    op.HasEigenvalueProperty =
      (∀ (lam : ℂ) (w : Fin (n + 1) → ℂ), IsComplexEigenpair op.tildeDPlus lam w → 0 < lam.re) :=
  rfl

@[simp, grind =]
theorem hasEigenvalueProperty_iff (op : SBPOperator n q a b) :
    op.HasEigenvalueProperty ↔
      ∀ (lam : ℂ) (w : Fin (n + 1) → ℂ), IsComplexEigenpair op.tildeDPlus lam w → 0 < lam.re :=
  Iff.rfl

/-- Characteristic-polynomial characterization of `HasEigenvalueProperty`: every complex root of
`op.tildeDPlus.charpoly` has strictly positive real part. -/
theorem hasEigenvalueProperty_iff_charpoly (op : SBPOperator n q a b) :
    op.HasEigenvalueProperty ↔
      ∀ lam : ℂ, Polynomial.aeval lam op.tildeDPlus.charpoly = 0 → 0 < lam.re := by
  rw [hasEigenvalueProperty_iff]
  refine forall_congr' fun lam ↦ ?_
  rw [← exists_isComplexEigenpair_iff_aeval_charpoly, forall_exists_index]

/-- `Module.End.HasEigenvalue` characterization of `HasEigenvalueProperty`. -/
theorem hasEigenvalueProperty_iff_hasEigenvalue (op : SBPOperator n q a b) :
    op.HasEigenvalueProperty ↔
      ∀ lam : ℂ,
        Module.End.HasEigenvalue (op.tildeDPlus.map (algebraMap ℝ ℂ)).mulVecLin lam →
          0 < lam.re := by
  rw [hasEigenvalueProperty_iff]
  refine forall_congr' fun lam ↦ ?_
  rw [← exists_isComplexEigenpair_iff_hasEigenvalue, forall_exists_index]

/-- Bridge to `PaperLib` Hurwitz stability: `op` satisfies the SBP eigenvalue property if and
only if
`-op.tildeDPlus` is Hurwitz stable (`Matrix.IsHurwitzStable (-op.tildeDPlus)`). -/
theorem hasEigenvalueProperty_iff_isHurwitzStable_neg (op : SBPOperator n q a b) :
    op.HasEigenvalueProperty ↔ Matrix.IsHurwitzStable (-op.tildeDPlus) := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector, hasEigenvalueProperty_iff]
  constructor
  · intro heig z v hv hmv
    have hpair : IsComplexEigenpair op.tildeDPlus (-z) v :=
      (isComplexEigenpair_neg_iff op.tildeDPlus z v).mp ⟨hv, hmv⟩
    have hpos := heig (-z) v hpair
    simpa using hpos
  · intro hhurw lam w hpair
    have hneg : IsComplexEigenpair (-op.tildeDPlus) (-lam) w :=
      (isComplexEigenpair_neg_iff op.tildeDPlus (-lam) w).mpr (by simpa using hpair)
    have hlt := hhurw (-lam) w hneg.ne_zero hneg.mulVec_eq
    simpa using hlt

/-- Necessity of invertibility: if `op` satisfies the eigenvalue property, then `op.tildeDPlus` is
invertible. -/
theorem HasEigenvalueProperty.isUnit_tildeDPlus {op : SBPOperator n q a b}
    (h : op.HasEigenvalueProperty) : IsUnit op.tildeDPlus := by
  by_contra hnot
  have hnot_inj : ¬ Function.Injective op.tildeDPlus.mulVec :=
    fun hinj ↦ hnot (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  have hker_ne : LinearMap.ker op.tildeDPlus.mulVecLin ≠ ⊥ :=
    fun hbot ↦ hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_mul : op.tildeDPlus *ᵥ v = (0 : ℝ) • v := by
    rw [zero_smul]
    exact LinearMap.mem_ker.mp hv_mem
  have heig : IsComplexEigenpair op.tildeDPlus (0 : ℂ) (fun i ↦ (v i : ℂ)) :=
    IsComplexEigenpair.of_real hv_ne hv_mul
  have hpos := h 0 _ heig
  simp at hpos

/-- Necessity of nullspace consistency: every SBP operator satisfying the eigenvalue property is
nullspace consistent. -/
theorem HasEigenvalueProperty.isNullspaceConsistent {op : SBPOperator n q a b}
    (h : op.HasEigenvalueProperty) : op.IsNullspaceConsistent :=
  op.isUnit_tildeDPlus_iff_isNullspaceConsistent.mp h.isUnit_tildeDPlus

private theorem single_one_dotProduct {m : ℕ} (k : Fin m) (v : Fin m → ℝ) :
    (Pi.single k (1 : ℝ) : Fin m → ℝ) ⬝ᵥ v = v k := by
  rw [dotProduct, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [Pi.single_eq_of_ne hjk, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

private theorem posDef_diagonal_of_pos {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    (Matrix.diagonal p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose p)) fun u hu ↦ ?_
  have hstar : star u = u := rfl
  rw [hstar, dotProduct]
  simp_rw [Matrix.mulVec_diagonal]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, u i₀ ≠ 0 := Function.ne_iff.mp hu
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [show u i * (p i * u i) = p i * (u i * u i) by ring]
    exact mul_nonneg (hp i).le (mul_self_nonneg (u i))
  · rw [show u i₀ * (p i₀ * u i₀) = p i₀ * (u i₀ * u i₀) by ring]
    exact mul_pos (hp i₀) (mul_self_pos.mpr hi₀)

section OfFSBP

variable {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin (n + 1) → ℝ}
  {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

private theorem fsbp_mulVec_pow (hpoly : polySubmodule q ≤ F) (hfsbp : IsFSBPOperator F x p D)
    (k : ℕ) (hk : k + 1 ≤ q) :
    D *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k) := by
  set P : ℝ[X] := Polynomial.X ^ (k + 1)
  have hP_fun : (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ t ^ (k + 1) := by ext t; simp [P]
  have hmem : (fun t : ℝ ↦ t ^ (k + 1)) ∈ F :=
    hpoly ((mem_polySubmodule_iff q _).mpr ⟨P, (Polynomial.natDegree_X_pow_le _).trans hk, hP_fun⟩)
  have hex := hfsbp.exact hmem
  have heval : nodalEval x (fun t : ℝ ↦ t ^ (k + 1)) = x ^ (k + 1) := by
    ext i; rw [nodalEval_apply, Pi.pow_apply]
  have hderiv : nodalDeriv x (fun t : ℝ ↦ t ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k) := by
    ext i
    rw [nodalDeriv_apply, ← hP_fun, (P.hasDerivAt (x i)).deriv]
    simp [P, Pi.smul_apply, Pi.pow_apply]
  rwa [heval, hderiv] at hex

private theorem fsbp_sbp_outer (hx : IsClosedGrid a b x) (hfsbp : IsFSBPOperator F x p D) :
    Matrix.diagonal p * D + Dᵀ * Matrix.diagonal p =
      -Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) +
        Matrix.vecMulVec (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1) := by
  have hn : 1 ≤ n := by have h2 := hx.two_le; omega
  have hQ := hfsbp.sbp_eq
  rw [stiffnessMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
    sbpBoundaryOp_eq_outer_sub hn, sub_eq_neg_add] at hQ
  exact hQ

/-- Bridge constructing a classical diagonal-norm `SBPOperator n q a b` (with `DPlus = D`,
`DMinus = D`, `H = Matrix.diagonal p`, `S = 0`, `p₀ = Pi.single 0 1`, and
`pₙ = Pi.single (Fin.last n) 1`) from any `IsFSBPOperator F x p D` on a closed grid
`hx : IsClosedGrid a b x` whose exactness space `F` contains `polySubmodule q` (`1 ≤ q`). -/
def ofFSBP (hx : IsClosedGrid a b x) (hq : 1 ≤ q) (hpoly : polySubmodule q ≤ F)
    (hfsbp : IsFSBPOperator F x p D) : SBPOperator n q a b where
  DPlus := D
  DMinus := D
  H := Matrix.diagonal p
  S := 0
  p₀ := Pi.single 0 1
  pₙ := Pi.single (Fin.last n) 1
  x := x
  lt_endpoints := hx.lt_endpoints
  one_le_order := hq
  mulVec_DPlus_one := by exact hfsbp.mulVec_one_eq_zero (hpoly (const_mem_polySubmodule q 1))
  mulVec_DPlus_pow := by exact fsbp_mulVec_pow hpoly hfsbp
  mulVec_DMinus_one := by exact hfsbp.mulVec_one_eq_zero (hpoly (const_mem_polySubmodule q 1))
  mulVec_DMinus_pow := by exact fsbp_mulVec_pow hpoly hfsbp
  dotProduct_p₀_pow := fun j _ ↦ by
    have hx0 : x 0 = a := hx.left_eq
    rw [single_one_dotProduct, Pi.pow_apply, hx0]
  dotProduct_pₙ_pow := fun j _ ↦ by
    have hxn : x (Fin.last n) = b := hx.right_eq
    rw [single_one_dotProduct, Pi.pow_apply, hxn]
  posDef_H := by exact posDef_diagonal_of_pos hfsbp.weight_pos
  posSemidef_S := by exact Matrix.PosSemidef.zero
  sbp_DPlus := by rw [fsbp_sbp_outer hx hfsbp, add_zero]
  sbp_DMinus := by exact fsbp_sbp_outer hx hfsbp
  injective_x := hx.strictMono.injective

@[simp] theorem ofFSBP_DPlus (hx : IsClosedGrid a b x) (hq : 1 ≤ q) (hpoly : polySubmodule q ≤ F)
    (hfsbp : IsFSBPOperator F x p D) : (ofFSBP hx hq hpoly hfsbp).DPlus = D := rfl

@[simp] theorem ofFSBP_DMinus (hx : IsClosedGrid a b x) (hq : 1 ≤ q) (hpoly : polySubmodule q ≤ F)
    (hfsbp : IsFSBPOperator F x p D) : (ofFSBP hx hq hpoly hfsbp).DMinus = D := rfl

@[simp] theorem ofFSBP_H (hx : IsClosedGrid a b x) (hq : 1 ≤ q) (hpoly : polySubmodule q ≤ F)
    (hfsbp : IsFSBPOperator F x p D) : (ofFSBP hx hq hpoly hfsbp).H = Matrix.diagonal p := rfl

@[simp] theorem ofFSBP_S (hx : IsClosedGrid a b x) (hq : 1 ≤ q) (hpoly : polySubmodule q ≤ F)
    (hfsbp : IsFSBPOperator F x p D) : (ofFSBP hx hq hpoly hfsbp).S = 0 := rfl

@[simp] theorem ofFSBP_p₀ (hx : IsClosedGrid a b x) (hq : 1 ≤ q) (hpoly : polySubmodule q ≤ F)
    (hfsbp : IsFSBPOperator F x p D) : (ofFSBP hx hq hpoly hfsbp).p₀ = Pi.single 0 1 := rfl

@[simp] theorem ofFSBP_pₙ (hx : IsClosedGrid a b x) (hq : 1 ≤ q) (hpoly : polySubmodule q ≤ F)
    (hfsbp : IsFSBPOperator F x p D) :
    (ofFSBP hx hq hpoly hfsbp).pₙ = Pi.single (Fin.last n) 1 := rfl

@[simp] theorem ofFSBP_x (hx : IsClosedGrid a b x) (hq : 1 ≤ q) (hpoly : polySubmodule q ≤ F)
    (hfsbp : IsFSBPOperator F x p D) : (ofFSBP hx hq hpoly hfsbp).x = x := rfl

end OfFSBP

end EigenvaluePropertyAndFSBP

end SBPOperator

/-! ### 6. Concrete Non-Vacuity & Non-Tautology Witnesses -/

section ConcreteWitnesses

/-- General-degree `(n + 1)`-point Gauss–Lobatto–Legendre (GLL) classical pseudospectral
`SBPOperator n n (-1) 1` on `[-1, 1]` for every `1 ≤ n`, obtained directly via
`SBPOperator.ofFSBP` and `isFSBPOperator_gll`. -/
noncomputable def gllSBPOperator {n : ℕ} (hn : 1 ≤ n) : SBPOperator n n (-1) 1 :=
  SBPOperator.ofFSBP (isClosedGrid_gllRefNodes hn) hn le_rfl (isFSBPOperator_gll hn)

/-- Two-node first-order trapezoidal `SBPOperator 1 1 0 1` on `[0, 1]`, instantiated from
`isFSBPOperator_trapezoidal` via `SBPOperator.ofFSBP`. -/
noncomputable def trapezoidalSBPOperator : SBPOperator 1 1 0 1 :=
  SBPOperator.ofFSBP isClosedGrid_trapezoidalGrid le_rfl
    (by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := (mem_polySubmodule_iff 1 u).mp hu
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
      have hfun : (fun t : ℝ ↦ (Polynomial.C (p.coeff 1) * Polynomial.X +
          Polynomial.C (p.coeff 0)).eval t) =
          p.coeff 0 • (fun _ : ℝ ↦ (1 : ℝ)) + p.coeff 1 • (fun t : ℝ ↦ t) := by
        ext t
        simp [add_comm]
      rw [hfun]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
    isFSBPOperator_trapezoidal

/-- Non-vacuity witness for `IsSBPOperatorPair`: `(trapezoidalDiff, trapezoidalDiff)` is a valid
first-order SBP operator pair on `[0, 1]`. -/
theorem isSBPOperatorPair_trapezoidalDiff :
    IsSBPOperatorPair 1 0 1 trapezoidalDiff trapezoidalDiff :=
  trapezoidalSBPOperator.isSBPOperatorPair

/-- Concrete verification of `HasEigenvalueProperty` on `trapezoidalSBPOperator` (whose modified
matrix $\tilde{D}_+ = \begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$ has complex eigenvalues
$1 \pm i$ with $\mathrm{Re}(1 \pm i) = 1 > 0$). -/
theorem hasEigenvalueProperty_trapezoidalSBPOperator :
    trapezoidalSBPOperator.HasEigenvalueProperty := by
  rw [SBPOperator.hasEigenvalueProperty_iff]
  intro lam w ⟨hw_ne, hw_eq⟩
  have hinv : (Matrix.diagonal trapezoidalWeights)⁻¹ = Matrix.diagonal ![2, 2] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [trapezoidalWeights_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have htilde : trapezoidalSBPOperator.tildeDPlus =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 0 then -1 else 1) := by
    change trapezoidalDiff + (Matrix.diagonal trapezoidalWeights)⁻¹ *
        Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) = _
    rw [trapezoidalDiff_def, hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul, Matrix.vecMulVec_apply]
    norm_num
  rw [htilde] at hw_eq
  have h0 : w 0 + w 1 = lam * w 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw_eq 0
  have h1 : -w 0 + w 1 = lam * w 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw_eq 1
  have hw0_ne : w 0 ≠ 0 := by
    intro hw0
    rw [hw0, zero_add, mul_zero] at h0
    have hw1 : w 1 = 0 := h0
    apply hw_ne
    ext i
    fin_cases i <;> assumption
  have hw1_eq : w 1 = (lam - 1) * w 0 := by linear_combination h0
  rw [hw1_eq] at h1
  have hsq : ((lam - 1) ^ 2 + 1) * w 0 = 0 := by linear_combination -h1
  have hlam_sq : (lam - 1) ^ 2 = -1 :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsq).resolve_right hw0_ne)
  have hre_sq := congrArg Complex.re hlam_sq
  have him_sq := congrArg Complex.im hlam_sq
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, sub_zero] at hre_sq him_sq
  rcases mul_eq_zero.mp (show (lam.re - 1) * lam.im = 0 by linarith) with hre | him
  · linarith
  · exfalso
    rw [him] at hre_sq
    nlinarith

/-- Concrete verification of `IsNullspaceConsistent` on `trapezoidalSBPOperator`. -/
theorem isNullspaceConsistent_trapezoidalSBPOperator :
    trapezoidalSBPOperator.IsNullspaceConsistent :=
  hasEigenvalueProperty_trapezoidalSBPOperator.isNullspaceConsistent

/-- Non-tautology witness: the zero matrix never forms the forward member of an SBP operator pair
of any order `q` on any interval `[a, b]`. -/
theorem not_isSBPOperatorPair_zero {n q : ℕ} (a b : ℝ)
    (DMinus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ¬ IsSBPOperatorPair q a b 0 DMinus := by
  intro h
  obtain ⟨op, hop, _⟩ := isSBPOperatorPair_iff_exists_sbpOperator.mp h
  have h1 := op.mulVec_DPlus_x
  rw [hop, Matrix.zero_mulVec] at h1
  exact zero_ne_one (congrFun h1 0)

end ConcreteWitnesses

end Papers.arxiv_2201_01193
