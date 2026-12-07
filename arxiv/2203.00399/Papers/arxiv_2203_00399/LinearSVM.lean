module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Liu, Ling-Wei Huang, Yuan-Hai Shao,
   Wei-Jie Chen, Chun-Na Li, "Nonlinear Kernel Support Vector Machine with 0-1 Soft Margin
   Loss", arXiv:2203.00399 (v2), https://arxiv.org/abs/2203.00399. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00399.Defs
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Linear $L_{0/1}$-SVM Optimality, Counterexample, and Support Hyperplanes

This module formalizes the linear $L_{0/1}$-SVM theory reviewed in Section 2.1 of
`arXiv:2203.00399v2` under standard Lean axioms:

1. **Full-column-rank left pseudoinverse and spectral positivity**: positive definiteness of
   $M^\top M$, left-inverse and Moore-Penrose pseudoinverse properties of
   $M^+ = (M^\top M)^{-1} M^\top$, symmetry and positive semidefiniteness of $H^\top H$, and
   strict positivity $\lambda_H = \lambda_{\max}(H^\top H) > 0$ via canonical
   `Matrix.IsHermitian.maxEigenvalue` when $\widetilde{A}$ has full column rank.
2. **Global-to-P-stationary optimality (`\label{gol-p0}`, `\label{gol-prox1}`)**:
   - existential-$\gamma$ P-stationarity with $0 < \gamma < 1 / \lambda_H$ for every global
     minimizer under full column rank of $\widetilde{A}$ (`isLinearPStationary_of_isGlobalMin`);
   - universal-$\gamma$ P-stationarity for all $\gamma \in (0, 1 / \lambda_H)$ in the square
     full-column-rank regime $m = n + 1$ (`isLinearPStationaryWith_of_isGlobalMin_of_sq`);
   - an explicit genuine-carrier counterexample in dimension $n = 1, m = 3$ showing that universal
     quantification over all $\gamma \in (0, 1 / \lambda_H)$ fails when $m > n + 1$
     (`not_forall_gamma_isLinearPStationaryWith`).
3. **P-stationary-to-local optimality (`\label{gol-p0}`, `\label{gol-prox2}`)**: every linear
   P-stationary point with $C > 0$ and $\gamma > 0$ is feasible and is a local minimizer of the
   linear $L_{0/1}$-SVM problem (`isLocalMinOn_of_isLinearPStationaryWith`,
   `isLocalMinOn_of_isLinearPStationary`).
4. **Support-vector parallel hyperplanes and global minimizer existence**: support vectors satisfy
   $u_i^* = 0$ and lie on the parallel decision hyperplanes
   $\langle \mathbf{w}^*, \mathbf{x}_i \rangle + b^* = y_i \in \{+1, -1\}$ (inhabited on both
   classes by `exists_linearSVM_globalMin_with_active_support`), and global minimizers (hence
   P-stationary points under full column rank) exist for every dataset.

## Main declarations

* `Papers.arxiv_2203_00399.posDef_transpose_mul_self_of_hasFullColumnRank`,
  `Papers.arxiv_2203_00399.leftPseudoinverse_mul_self`,
  `Papers.arxiv_2203_00399.isMoorePenroseInverse_leftPseudoinverse`,
  `Papers.arxiv_2203_00399.maxEigenvalue_transpose_mul_weightProjMatrix_pos`
* `Papers.arxiv_2203_00399.isLinearPStationary_of_isGlobalMin`,
  `Papers.arxiv_2203_00399.isLinearPStationaryWith_of_isGlobalMin_of_sq`,
  `Papers.arxiv_2203_00399.not_forall_gamma_isLinearPStationaryWith`
* `Papers.arxiv_2203_00399.isLocalMinOn_of_isLinearPStationaryWith`,
  `Papers.arxiv_2203_00399.isLocalMinOn_of_isLinearPStationary`
* `Papers.arxiv_2203_00399.linearDecisionFun_eq_label_of_support`,
  `Papers.arxiv_2203_00399.linearDecisionFun_eq_one_or_neg_one_of_support`,
  `Papers.arxiv_2203_00399.exists_linearSVM_globalMin_with_active_support`,
  `Papers.arxiv_2203_00399.exists_isGlobalMin_linearSVM`,
  `Papers.arxiv_2203_00399.exists_isLinearPStationary`

## Source correspondence

* `L01-KSVM.tex` (`arXiv:2203.00399v2`):
  - Table 1 (`\label{TableUCIInfo}`, `L220-224`): Moore-Penrose left pseudoinverse
    $\widetilde{A}^+$ and projected matrix $H$.
  - Section 2.1 Theorem 1 (`\label{gol-p0}`, `\label{gol-prox1}`, `\label{gol-prox2}`,
    `L270-275`): global minimizers vs. P-stationary points and local optimality.
  - Section 2.1 (`L279`): support vectors on parallel hyperplanes
    $\langle \mathbf{w}, \mathbf{x} \rangle + b = \pm 1$.
  - See `README.md#formalization-notes` for notes on existential vs. universal $\gamma$
    quantification in Theorem 1(i).
-/

public noncomputable section

namespace Papers.arxiv_2203_00399

open Matrix Filter
open scoped InnerProductSpace RealInnerProductSpace Topology ComplexOrder

/-! ### 1. Table 1 full-column-rank, Moore-Penrose pseudoinverse, and spectral positivity -/

/-- `HasFullColumnRank M` is equivalent to $\mathbb{R}$-linear independence of the columns of
$M$. -/
theorem hasFullColumnRank_iff_linearIndependent_col {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ} :
    HasFullColumnRank M ↔ LinearIndependent ℝ M.col :=
  hasFullColumnRank_iff.trans Matrix.mulVec_injective_iff

/-- If a real matrix $M \in \mathbb{R}^{m \times k}$ has full column rank, then its Gram matrix
$M^\top M$ is symmetric positive definite. -/
theorem posDef_transpose_mul_self_of_hasFullColumnRank {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ}
    (hM : HasFullColumnRank M) : (Mᵀ * M).PosDef := by
  rw [hasFullColumnRank_iff] at hM
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_conjTranspose_mul_self M, fun x hx ↦ ?_⟩
  have hMx : M *ᵥ x ≠ 0 := fun h0 ↦ hx (hM (by simpa using h0))
  have hsq : 0 < (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := Matrix.dotProduct_self_star_pos_iff.mpr hMx
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, star_trivial]
  exact hsq

/-- If a real matrix $M \in \mathbb{R}^{m \times k}$ has full column rank, then $\det(M^\top M)$
is a unit in $\mathbb{R}$. -/
theorem isUnit_det_transpose_mul_self_of_hasFullColumnRank {m k : ℕ}
    {M : Matrix (Fin m) (Fin k) ℝ} (hM : HasFullColumnRank M) : IsUnit (Mᵀ * M).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit
    (posDef_transpose_mul_self_of_hasFullColumnRank hM))

/-- Under full column rank, the left pseudoinverse $(M^\top M)^{-1} M^\top$ is a left inverse of
$M$. -/
theorem leftPseudoinverse_mul_self {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ}
    (hM : HasFullColumnRank M) : leftPseudoinverse M * M = 1 := by
  rw [leftPseudoinverse_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_transpose_mul_self_of_hasFullColumnRank hM)]

/-- Under full column rank, `leftPseudoinverse M` coincides with the canonical Moore-Penrose
pseudoinverse `M.pinv`. -/
theorem leftPseudoinverse_eq_pinv {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ}
    (hM : HasFullColumnRank M) : leftPseudoinverse M = M.pinv := by
  rw [leftPseudoinverse_def, Matrix.pinv_eq_of_mulVec_injective (hasFullColumnRank_iff.mp hM)]
  rfl

/-- Under full column rank, `leftPseudoinverse M` satisfies all four Penrose equations for $M$. -/
theorem isMoorePenroseInverse_leftPseudoinverse {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ}
    (hM : HasFullColumnRank M) : M.IsMoorePenroseInverse (leftPseudoinverse M) := by
  rw [leftPseudoinverse_eq_pinv hM]
  exact M.isMoorePenroseInverse_pinv

/-- The matrix $H^\top H$ associated with `weightProjMatrix x y` is real symmetric (Hermitian). -/
theorem isHermitian_transpose_mul_weightProjMatrix {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    ((weightProjMatrix x y)ᵀ * weightProjMatrix x y).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self (weightProjMatrix x y)

/-- The matrix $H^\top H$ associated with `weightProjMatrix x y` is positive semidefinite. -/
theorem posSemidef_transpose_mul_weightProjMatrix {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    ((weightProjMatrix x y)ᵀ * weightProjMatrix x y).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (weightProjMatrix x y)

private theorem maxEigenvalue_le_of_inner_toEuclideanLin_le {k : ℕ} [NeZero k]
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) {L : ℝ}
    (hL : ∀ v : EuclideanSpace ℝ (Fin k), ⟪v, M.toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2) :
    hM.maxEigenvalue ≤ L := by
  obtain ⟨j, hj⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hj]
  have hu := hL (hM.eigenvectorBasis j)
  rw [hM.toEuclideanLin_eigenvectorBasis j, inner_smul_right,
    hM.eigenvectorBasis.orthonormal.1 j, one_pow, mul_one] at hu
  have h1 : ⟪hM.eigenvectorBasis j, hM.eigenvectorBasis j⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 j, one_pow]
  simpa [h1] using hu

private theorem norm_toEuclideanLin_sq_le_maxEigenvalue {r k : ℕ} [NeZero k]
    (A : Matrix (Fin r) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin v‖ ^ 2 ≤
      (Matrix.isHermitian_conjTranspose_mul_self A).maxEigenvalue * ‖v‖ ^ 2 := by
  have hinner : ‖A.toEuclideanLin v‖ ^ 2 = ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin r) (Fin r) ℝ) v
    simpa [real_inner_self_eq_norm_sq] using h
  rw [hinner]
  simpa using
    (Matrix.isHermitian_conjTranspose_mul_self A).re_inner_le_maxEigenvalue_mul_norm_sq v

/-- Under full column rank of $\widetilde{A}$, multiplying `weightProjMatrix x y` on the right by
$\widetilde{A}$ recovers `featureCoordProj n`. -/
theorem weightProjMatrix_mul_augmentedDataMatrix {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ}
    (hA : HasFullColumnRank (augmentedDataMatrix x y)) :
    weightProjMatrix x y * augmentedDataMatrix x y = featureCoordProj n := by
  rw [weightProjMatrix_def, Matrix.mul_assoc, leftPseudoinverse_mul_self hA, Matrix.mul_one]

/-- When $m, n \ge 1$ and $\widetilde{A}$ has full column rank, the maximum eigenvalue
$\lambda_H = \lambda_{\max}(H^\top H)$ is strictly positive. -/
theorem maxEigenvalue_transpose_mul_weightProjMatrix_pos {m n : ℕ} [NeZero m] [NeZero n]
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ}
    (hA : HasFullColumnRank (augmentedDataMatrix x y)) :
    0 < (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue := by
  have hHA := weightProjMatrix_mul_augmentedDataMatrix hA
  have hP00 : featureCoordProj n ((0 : Fin n).castSucc) ((0 : Fin n).castSucc) = 1 := by
    rw [featureCoordProj_def]
    simp
  have hH_ne : weightProjMatrix x y ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_mul] at hHA
    have : (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        ((0 : Fin n).castSucc) ((0 : Fin n).castSucc) = 1 := by
      rw [hHA, hP00]
    norm_num at this
  have hex : ∃ i j, weightProjMatrix x y i j ≠ 0 := by
    by_contra! hall
    exact hH_ne (Matrix.ext fun i j ↦ hall i j)
  rcases hex with ⟨i, j, hij⟩
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  have he_norm : ‖e‖ = 1 := by
    simp [e]
  have hHe_apply : ((weightProjMatrix x y).toEuclideanLin e).ofLp i =
      weightProjMatrix x y i j := by
    change ((weightProjMatrix x y) *ᵥ e.ofLp) i = weightProjMatrix x y i j
    simp [e, Matrix.mulVec, dotProduct]
  have hHe_ne : (weightProjMatrix x y).toEuclideanLin e ≠ 0 := by
    intro h0
    apply hij
    simpa [h0] using hHe_apply.symm
  have hpos : 0 < ‖(weightProjMatrix x y).toEuclideanLin e‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hHe_ne)
  have hle := norm_toEuclideanLin_sq_le_maxEigenvalue (weightProjMatrix x y) e
  rw [he_norm, one_pow, mul_one] at hle
  exact lt_of_lt_of_le hpos hle

/-! ### 2. Feasibility, proximal fixed points, and global-to-P-stationary optimality -/

private theorem augmentedDataMatrix_mulVec_snoc {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    WithLp.toLp 2 (augmentedDataMatrix x y *ᵥ Fin.snoc w.ofLp b) =
      (labelSignedMatrix x y).toEuclideanLin w + b • WithLp.toLp 2 y := by
  ext i
  change (augmentedDataMatrix x y *ᵥ Fin.snoc w.ofLp b) i =
    ((labelSignedMatrix x y) *ᵥ w.ofLp) i + b * y i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, augmentedDataMatrix_castSucc,
    augmentedDataMatrix_last, Fin.snoc_castSucc, Fin.snoc_last, labelSignedMatrix_apply]
  ring

private theorem isLinearSVMFeasible_iff_augmentedDataMatrix_mulVec {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)} :
    IsLinearSVMFeasible x y w b u ↔
      augmentedDataMatrix x y *ᵥ Fin.snoc w.ofLp b = (onesVec m - u).ofLp := by
  rw [isLinearSVMFeasible_iff, add_assoc, ← augmentedDataMatrix_mulVec_snoc]
  constructor
  · intro h
    have hsub : WithLp.toLp 2 (augmentedDataMatrix x y *ᵥ Fin.snoc w.ofLp b) = onesVec m - u :=
      eq_sub_of_add_eq' h
    exact congrArg WithLp.ofLp hsub
  · intro h
    have hlp : WithLp.toLp 2 (augmentedDataMatrix x y *ᵥ Fin.snoc w.ofLp b) = onesVec m - u :=
      congrArg (WithLp.toLp 2) h
    rw [hlp, add_sub_cancel]

private theorem isLinearSVMFeasible_apply_eq {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hfeas : IsLinearSVMFeasible x y w b u) (i : Fin m) :
    u i + y i * linearDecisionFun w b (x i) = 1 := by
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) (isLinearSVMFeasible_iff.mp hfeas)
  change u i + ((labelSignedMatrix x y) *ᵥ w.ofLp) i + b * y i = onesVec m i at hi
  rw [onesVec_apply] at hi
  have hmul : ((labelSignedMatrix x y) *ᵥ w.ofLp) i = y i * ⟪w, x i⟫_ℝ := by
    simp only [Matrix.mulVec, dotProduct, labelSignedMatrix_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [linearDecisionFun_apply, mul_add, ← hmul]
  linarith

private theorem lam_eq_zero_of_proxL01_eq_self_of_ne_zero {m : ℕ} {γ C : ℝ}
    {u lam : EuclideanSpace ℝ (Fin m)} (hγ : 0 < γ)
    (hprox : proxL01 γ C (u - γ • lam) = u) {i : Fin m} (hu : u i ≠ 0) :
    lam i = 0 := by
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hprox
  simp only [proxL01_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi
  rcases proxL01Coord_eq_zero_or_self γ C (u i - γ * lam i) with h0 | hself
  · rw [h0] at hi
    exact absurd hi.symm hu
  · rw [hself] at hi
    have hmul : γ * lam i = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hγ.ne'

private theorem lam_nonpos_of_proxL01_eq_self_of_eq_zero {m : ℕ} {γ C : ℝ}
    {u lam : EuclideanSpace ℝ (Fin m)} (hγ : 0 < γ)
    (hprox : proxL01 γ C (u - γ • lam) = u) {i : Fin m} (hu : u i = 0) :
    lam i ≤ 0 := by
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hprox
  simp only [proxL01_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu, zero_sub] at hi
  by_cases hmem : - (γ * lam i) ∈ Set.Ioc 0 (√(2 * γ * C))
  · have hpos : 0 < -(γ * lam i) := hmem.1
    nlinarith
  · rw [proxL01Coord_of_notMem_Ioc hmem] at hi
    have hmul : γ * lam i = 0 := by linarith
    have hz : lam i = 0 := (mul_eq_zero.mp hmul).resolve_left hγ.ne'
    linarith

private theorem notMem_Ioc_of_proxL01_eq_self {m : ℕ} {γ C : ℝ}
    {u lam : EuclideanSpace ℝ (Fin m)} (hprox : proxL01 γ C (u - γ • lam) = u) (i : Fin m) :
    u i ∉ Set.Ioc 0 (√(2 * γ * C)) := by
  intro hui
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hprox
  simp only [proxL01_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi
  by_cases hmem : u i - γ * lam i ∈ Set.Ioc 0 (√(2 * γ * C))
  · rw [proxL01Coord_of_mem_Ioc hmem] at hi
    exact hui.1.ne' hi.symm
  · rw [proxL01Coord_of_notMem_Ioc hmem] at hi
    rw [hi] at hmem
    exact hmem hui

private theorem exists_multiplier_and_threshold_of_isMinOn {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hC : 0 < C) (hfeas : (w, b, u) ∈ linearSVMFeasibleSet x y)
    (hmin : IsMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u)) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (γ₀ : ℝ),
      0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → IsLinearPStationaryAt x y C γ w b u lam := by
  classical
  let κ := {r : Fin m // u r ≤ 0}
  let H_qp : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := featureCoordProj n
  have hH_symm : H_qp.IsSymm := by
    dsimp only [H_qp]
    rw [featureCoordProj_def]
    exact Matrix.isSymm_diagonal _
  let A_qp : Matrix κ (Fin (n + 1)) ℝ :=
    Matrix.of fun (i : κ) k ↦ -augmentedDataMatrix x y i.1 k
  let b_qp : κ → ℝ := fun _ ↦ -1
  let pStar : Fin (n + 1) → ℝ := Fin.snoc w.ofLp b
  let wOf : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ WithLp.toLp 2 fun j ↦ p j.castSucc
  let bOf : (Fin (n + 1) → ℝ) → ℝ := fun p ↦ p (Fin.last n)
  let uOf : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ onesVec m - WithLp.toLp 2 (augmentedDataMatrix x y *ᵥ p)
  have hsnoc_of : ∀ p : Fin (n + 1) → ℝ, Fin.snoc (wOf p).ofLp (bOf p) = p := by
    intro p
    funext k
    refine Fin.lastCases ?_ ?_ k <;> simp [wOf, bOf]
  have hfeas_of : ∀ p : Fin (n + 1) → ℝ, (wOf p, bOf p, uOf p) ∈ linearSVMFeasibleSet x y := by
    intro p
    rw [mem_linearSVMFeasibleSet_iff, isLinearSVMFeasible_iff_augmentedDataMatrix_mulVec,
      hsnoc_of]
    ext r
    simp [uOf]
  have hw_star : wOf pStar = w := by
    ext j
    simp [wOf, pStar]
  have hu_star : uOf pStar = u := by
    have hf := isLinearSVMFeasible_iff_augmentedDataMatrix_mulVec.mp
      (mem_linearSVMFeasibleSet_iff.mp hfeas)
    ext r
    have hr := congrArg (fun v : Fin m → ℝ ↦ v r) hf
    simp only [uOf, pStar, PiLp.sub_apply]
    change onesVec m r - (augmentedDataMatrix x y *ᵥ Fin.snoc w.ofLp b) r = u r
    change (augmentedDataMatrix x y *ᵥ Fin.snoc w.ofLp b) r = onesVec m r - u r at hr
    linarith
  have hqp_obj : ∀ p : Fin (n + 1) → ℝ,
      Optimization.qpObj H_qp 0 p = (1 / 2 : ℝ) * ‖wOf p‖ ^ 2 := by
    intro p
    rw [Optimization.qpObj_zero_grad, EuclideanSpace.norm_sq_eq]
    congr 1
    dsimp only [H_qp]
    rw [featureCoordProj_def]
    change (∑ k : Fin (n + 1), p k * (diagonal (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) 0) *ᵥ p) k) =
      ∑ j : Fin n, ‖(wOf p).ofLp j‖ ^ 2
    rw [Fin.sum_univ_castSucc]
    simp only [Matrix.mulVec_diagonal, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, mul_zero,
      add_zero, one_mul, wOf, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hAqp_apply : ∀ (p : Fin (n + 1) → ℝ) (i : κ),
      (A_qp *ᵥ p) i = uOf p i.1 - 1 := by
    intro p i
    change (∑ k, -augmentedDataMatrix x y i.1 k * p k) =
      onesVec m i.1 - (augmentedDataMatrix x y *ᵥ p) i.1 - 1
    rw [onesVec_apply, Matrix.mulVec, dotProduct]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  have hprimal : Optimization.IsQPPrimalOpt H_qp 0 A_qp b_qp pStar := by
    rw [Optimization.isQPPrimalOpt_iff]
    refine ⟨Optimization.isQPFeasible_iff.mpr fun i ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hAqp_apply, hu_star]
      have hi : u i.1 ≤ 0 := i.2
      simp only [b_qp]
      linarith
    · rw [hqp_obj, hqp_obj, hw_star]
      have hp_feas := Optimization.isQPFeasible_iff.mp hp
      have hcard_le : l0PosCount (uOf p) ≤ l0PosCount u := by
        rw [l0PosCount_eq_card_pos, l0PosCount_eq_card_pos]
        refine Finset.card_le_card fun r hr ↦ ?_
        simp only [Finset.mem_univ, true_and, Finset.mem_filter] at hr ⊢
        by_contra hnot
        have hur : u r ≤ 0 := not_lt.mp hnot
        have hpr := hp_feas ⟨r, hur⟩
        rw [hAqp_apply] at hpr
        simp only [b_qp] at hpr
        linarith
      have hobj_le := isMinOn_iff.mp hmin (wOf p, bOf p, uOf p) (hfeas_of p)
      rw [linearSVMObjective_mk, linearSVMObjective_mk] at hobj_le
      have hnat : (l0PosCount (uOf p) : ℝ) ≤ (l0PosCount u : ℝ) := Nat.cast_le.mpr hcard_le
      nlinarith
  obtain ⟨μ, hkkt⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt hH_symm hprimal
  let lam : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun r ↦ if hr : u r ≤ 0 then -μ ⟨r, hr⟩ else 0
  have hAt_eq : A_qpᵀ *ᵥ μ = (augmentedDataMatrix x y)ᵀ *ᵥ lam.ofLp := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A_qp, Matrix.of_apply]
    let g : Fin m → ℝ := fun r ↦
      augmentedDataMatrix x y r k * (if hr : u r ≤ 0 then -μ ⟨r, hr⟩ else 0)
    have hsum_full : (∑ r : Fin m, g r) = ∑ r ∈ Finset.univ.filter (fun r ↦ u r ≤ 0), g r := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m ↦ u r ≤ 0) g]
      have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ ¬ u r ≤ 0), g r = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp [g, hr]
      rw [hzero, add_zero]
    have hsub : ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ u r ≤ 0), g r = ∑ i : κ, g i.1 :=
      Finset.sum_subtype (Finset.univ.filter fun r : Fin m ↦ u r ≤ 0) (by simp) g
    change (∑ i : κ, -augmentedDataMatrix x y i.1 k * μ i) = ∑ r : Fin m, g r
    rw [hsum_full, hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [g, i.2, ↓reduceDIte]
    ring
  have hstat_vec : featureCoordProj n *ᵥ pStar + (augmentedDataMatrix x y)ᵀ *ᵥ lam.ofLp = 0 := by
    have hst := hkkt.stationarity
    rw [zero_add, hAt_eq] at hst
    exact hst
  have hw_lam : w + (labelSignedMatrix x y)ᵀ.toEuclideanLin lam = 0 := by
    ext j
    have hj := congrArg (fun v : Fin (n + 1) → ℝ ↦ v j.castSucc) hstat_vec
    rw [Pi.add_apply, Pi.zero_apply, featureCoordProj_def, Matrix.mulVec_diagonal] at hj
    simp only [pStar, Fin.snoc_castSucc, one_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, augmentedDataMatrix_castSucc] at hj
    change w j + ((labelSignedMatrix x y)ᵀ *ᵥ lam.ofLp) j = 0
    simpa [Matrix.mulVec, dotProduct, labelSignedMatrix_apply] using hj
  have hy_lam : ⟪WithLp.toLp 2 y, lam⟫_ℝ = 0 := by
    have hl := congrArg (fun v : Fin (n + 1) → ℝ ↦ v (Fin.last n)) hstat_vec
    rw [Pi.add_apply, Pi.zero_apply, featureCoordProj_def, Matrix.mulVec_diagonal] at hl
    simp only [pStar, Fin.snoc_last, zero_mul, zero_add, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, augmentedDataMatrix_last] at hl
    simpa [PiLp.inner_apply, mul_comm] using hl
  have hlam_pos : ∀ r : Fin m, 0 < u r → lam r = 0 := by
    intro r hr
    have hnot : ¬ u r ≤ 0 := not_le.mpr hr
    simp [lam, hnot]
  have hlam_neg : ∀ r : Fin m, u r < 0 → lam r = 0 := by
    intro r hr
    have hle : u r ≤ 0 := hr.le
    have hcs := hkkt.comp_slack ⟨r, hle⟩
    rw [hAqp_apply, hu_star] at hcs
    simp only [b_qp, sub_neg_eq_add, sub_add_cancel] at hcs
    have hμ0 : μ ⟨r, hle⟩ = 0 := (mul_eq_zero.mp hcs).resolve_right hr.ne
    simp [lam, hle, hμ0]
  have hlam_zero : ∀ r : Fin m, u r = 0 → lam r ≤ 0 := by
    intro r hr
    have hle : u r ≤ 0 := hr.le
    have hnn := hkkt.lam_nonneg ⟨r, hle⟩
    simp only [lam, hle, ↓reduceDIte]
    linarith
  let stepBound : Fin m → ℝ := fun r ↦
    if 0 < u r then (u r) ^ 2 / (4 * C)
    else if lam r < 0 then (2 * C) / (lam r) ^ 2
    else 1
  have hstep_pos : ∀ r : Fin m, 0 < stepBound r := by
    intro r
    dsimp only [stepBound]
    split_ifs with h1 h2
    · positivity
    · have hne : lam r ≠ 0 := h2.ne
      positivity
    · norm_num
  let S_bounds : Finset ℝ := insert 1 (Finset.univ.image stepBound)
  let γ₀ : ℝ := S_bounds.min' (Finset.insert_nonempty _ _)
  have hγ₀_pos : 0 < γ₀ := by
    refine (Finset.lt_min'_iff S_bounds _).mpr fun t ht ↦ ?_
    rcases Finset.mem_insert.mp ht with rfl | hmem
    · norm_num
    · rcases Finset.mem_image.mp hmem with ⟨r, _, rfl⟩
      exact hstep_pos r
  have hγ₀_le : ∀ r : Fin m, γ₀ ≤ stepBound r := fun r ↦
    Finset.min'_le S_bounds _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ r)))
  refine ⟨lam, γ₀, hγ₀_pos, fun γ hγ hγ_le ↦ ?_⟩
  rw [isLinearPStationaryAt_def]
  refine ⟨hγ, hw_lam, hy_lam, mem_linearSVMFeasibleSet_iff.mp hfeas, ?_⟩
  ext r
  rw [proxL01_apply]
  have hbound : γ ≤ stepBound r := hγ_le.trans (hγ₀_le r)
  by_cases hr_pos : 0 < u r
  · have hl0 : lam r = 0 := hlam_pos r hr_pos
    have hsb : stepBound r = (u r) ^ 2 / (4 * C) := by simp [stepBound, hr_pos]
    rw [hsb] at hbound
    have hlt_sq : 2 * γ * C < (u r) ^ 2 := by
      have h4C : 0 < 4 * C := by positivity
      have hmul := (le_div_iff₀ h4C).mp hbound
      have hu2 : 0 < (u r) ^ 2 := sq_pos_of_pos hr_pos
      nlinarith
    have hgt : √(2 * γ * C) < u r := by
      calc
        √(2 * γ * C) < √((u r) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt_sq
        _ = u r := Real.sqrt_sq hr_pos.le
    have hz : (u - γ • lam) r = u r := by simp [hl0]
    rw [hz, proxL01Coord_of_gt hgt]
  · have hur_le : u r ≤ 0 := not_lt.mp hr_pos
    rcases lt_or_eq_of_le hur_le with hr_neg | hr_zero
    · have hl0 : lam r = 0 := hlam_neg r hr_neg
      have hz : (u - γ • lam) r = u r := by simp [hl0]
      rw [hz, proxL01Coord_of_nonpos hur_le]
    · by_cases hl_neg : lam r < 0
      · have hsb : stepBound r = (2 * C) / (lam r) ^ 2 := by simp [stepBound, hr_pos, hl_neg]
        rw [hsb] at hbound
        have hl2_pos : 0 < (lam r) ^ 2 := sq_pos_of_ne_zero hl_neg.ne
        have hmul := (le_div_iff₀ hl2_pos).mp hbound
        have hsq_le : (-γ * lam r) ^ 2 ≤ 2 * γ * C := by nlinarith
        have hpos_z : 0 < -γ * lam r := by nlinarith
        have hle_sqrt : -γ * lam r ≤ √(2 * γ * C) := by
          calc
            -γ * lam r = √((-γ * lam r) ^ 2) := (Real.sqrt_sq hpos_z.le).symm
            _ ≤ √(2 * γ * C) := Real.sqrt_le_sqrt hsq_le
        have hz : (u - γ • lam) r = -γ * lam r := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hr_zero]
          ring
        rw [hz, hr_zero, proxL01Coord_of_mem_Ioc ⟨hpos_z, hle_sqrt⟩]
      · have hl0 : lam r = 0 := le_antisymm (hlam_zero r hr_zero) (not_lt.mp hl_neg)
        have hz : (u - γ • lam) r = 0 := by simp [hr_zero, hl0]
        rw [hz, hr_zero, proxL01Coord_of_nonpos le_rfl]

/-- Every global minimizer of the linear $L_{0/1}$-SVM problem with $C > 0$ is a linear
P-stationary point. -/
theorem isLinearPStationary_of_isMinOn {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hC : 0 < C) (hfeas : (w, b, u) ∈ linearSVMFeasibleSet x y)
    (hmin : IsMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u)) :
    IsLinearPStationary x y C w b u := by
  obtain ⟨lam, γ₀, hγ₀, hstat⟩ := exists_multiplier_and_threshold_of_isMinOn hC hfeas hmin
  rw [isLinearPStationary_def]
  refine ⟨γ₀, ?_⟩
  rw [isLinearPStationaryWith_def]
  exact ⟨lam, hstat γ₀ hγ₀ le_rfl⟩

/-- Under full column rank of $\widetilde{A}$ ($m, n \ge 1$) and $C > 0$, every global minimizer
of the linear $L_{0/1}$-SVM problem is a linear P-stationary point for some parameter
$\gamma \in (0, 1 / \lambda_H)$, where $\lambda_H = \lambda_{\max}(H^\top H)$. -/
theorem isLinearPStationary_of_isGlobalMin {m n : ℕ} [NeZero m] [NeZero n]
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hA : HasFullColumnRank (augmentedDataMatrix x y)) (hC : 0 < C)
    (hfeas : (w, b, u) ∈ linearSVMFeasibleSet x y)
    (hmin : IsMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u)) :
    ∃ γ : ℝ, 0 < γ ∧
      γ < 1 / (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue ∧
      IsLinearPStationaryWith x y C γ w b u := by
  have hlamH : 0 < (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue :=
    maxEigenvalue_transpose_mul_weightProjMatrix_pos hA
  have hinv : 0 < 1 / (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue :=
    div_pos one_pos hlamH
  obtain ⟨lam, γ₀, hγ₀, hstat⟩ := exists_multiplier_and_threshold_of_isMinOn hC hfeas hmin
  let γ : ℝ := min γ₀ ((1 / (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue) / 2)
  have hγ_pos : 0 < γ := lt_min hγ₀ (half_pos hinv)
  have hγ_lt : γ < 1 / (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hinv)
  refine ⟨γ, hγ_pos, hγ_lt, ?_⟩
  rw [isLinearPStationaryWith_def]
  exact ⟨lam, hstat γ hγ_pos (min_le_left _ _)⟩

/-- In the square full-column-rank regime $m = n + 1$ ($m, n \ge 1$) with $C > 0$, every global
minimizer of the linear $L_{0/1}$-SVM problem is a linear P-stationary point for **every**
$\gamma \in (0, 1 / \lambda_H)$. -/
theorem isLinearPStationaryWith_of_isGlobalMin_of_sq {m n : ℕ} [NeZero m] [NeZero n]
    (hm : m = n + 1) {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C γ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hA : HasFullColumnRank (augmentedDataMatrix x y)) (hC : 0 < C)
    (hfeas : (w, b, u) ∈ linearSVMFeasibleSet x y)
    (hmin : IsMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u))
    (hγ : 0 < γ)
    (hγ_lt : γ < 1 / (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue) :
    IsLinearPStationaryWith x y C γ w b u := by
  subst hm
  let A_aug := augmentedDataMatrix x y
  let G := leftPseudoinverse A_aug
  let P := featureCoordProj n
  let H := weightProjMatrix x y
  have hGA : G * A_aug = 1 := leftPseudoinverse_mul_self hA
  have hAG : A_aug * G = 1 := mul_eq_one_comm.mp hGA
  have hPT : Pᵀ = P := by
    dsimp only [P]
    rw [featureCoordProj_def]
    exact Matrix.diagonal_transpose _
  have hPP : P * P = P := by
    dsimp only [P]
    rw [featureCoordProj_def, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    refine Fin.lastCases ?_ ?_ k <;> simp
  have hAT_GT : A_augᵀ * Gᵀ = 1 := by
    have hGT_AT : Gᵀ * A_augᵀ = 1 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAG
    exact mul_eq_one_comm.mp hGT_AT
  have hATH : A_augᵀ * (Hᵀ * H) = H := by
    calc
      A_augᵀ * (Hᵀ * H)
        = A_augᵀ * ((P * G)ᵀ * (P * G)) := by
          dsimp only [H, P, G, A_aug]
          rw [weightProjMatrix_def]
      _ = (A_augᵀ * Gᵀ) * (Pᵀ * P) * G := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = H := by
        rw [hAT_GT, Matrix.one_mul, hPT, hPP]
        exact (weightProjMatrix_def x y).symm
  let pOf : EuclideanSpace ℝ (Fin (n + 1)) → (Fin (n + 1) → ℝ) :=
    fun v ↦ G *ᵥ (onesVec (n + 1) - v).ofLp
  let wOf : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ WithLp.toLp 2 fun j ↦ pOf v j.castSucc
  let bOf : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun v ↦ pOf v (Fin.last n)
  have hsnoc_of : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      Fin.snoc (wOf v).ofLp (bOf v) = pOf v := by
    intro v
    funext k
    refine Fin.lastCases ?_ ?_ k <;> simp [wOf, bOf]
  have hfeas_of : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      (wOf v, bOf v, v) ∈ linearSVMFeasibleSet x y := by
    intro v
    rw [mem_linearSVMFeasibleSet_iff, isLinearSVMFeasible_iff_augmentedDataMatrix_mulVec,
      hsnoc_of]
    change A_aug *ᵥ (G *ᵥ (onesVec (n + 1) - v).ofLp) = (onesVec (n + 1) - v).ofLp
    rw [Matrix.mulVec_mulVec, hAG, Matrix.one_mulVec]
  have hnorm_of : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      ‖wOf v‖ ^ 2 = ‖H.toEuclideanLin (v - onesVec (n + 1))‖ ^ 2 := by
    intro v
    have hHv : (H.toEuclideanLin (onesVec (n + 1) - v)).ofLp = Fin.snoc (wOf v).ofLp 0 := by
      change (H *ᵥ (onesVec (n + 1) - v).ofLp) = Fin.snoc (wOf v).ofLp 0
      rw [show H = P * G from weightProjMatrix_def x y, ← Matrix.mulVec_mulVec]
      change P *ᵥ pOf v = Fin.snoc (wOf v).ofLp 0
      funext k
      rw [show P = featureCoordProj n from rfl, featureCoordProj_def, Matrix.mulVec_diagonal]
      refine Fin.lastCases ?_ ?_ k <;> simp [wOf]
    have hneg : H.toEuclideanLin (v - onesVec (n + 1)) =
        -H.toEuclideanLin (onesVec (n + 1) - v) := by
      rw [← map_neg, neg_sub]
    rw [hneg, norm_neg, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ j : Fin n, ‖(wOf v).ofLp j‖ ^ 2) =
      ∑ k : Fin (n + 1), ‖(H.toEuclideanLin (onesVec (n + 1) - v)).ofLp k‖ ^ 2
    rw [hHv, Fin.sum_univ_castSucc]
    simp
  have hp_u : Fin.snoc w.ofLp b = pOf u := by
    have hf := isLinearSVMFeasible_iff_augmentedDataMatrix_mulVec.mp
      (mem_linearSVMFeasibleSet_iff.mp hfeas)
    calc
      Fin.snoc w.ofLp b = (G * A_aug) *ᵥ Fin.snoc w.ofLp b := by rw [hGA, Matrix.one_mulVec]
      _ = G *ᵥ (A_aug *ᵥ Fin.snoc w.ofLp b) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = pOf u := by rw [hf]
  have hw_u : wOf u = w := by
    ext j
    have hj := congrArg (fun q : Fin (n + 1) → ℝ ↦ q j.castSucc) hp_u
    simpa [wOf] using hj.symm
  have hHu_eq : H *ᵥ (u - onesVec (n + 1)).ofLp = -Fin.snoc w.ofLp 0 := by
    have h1 : H *ᵥ (onesVec (n + 1) - u).ofLp = Fin.snoc w.ofLp 0 := by
      rw [show H = P * G from weightProjMatrix_def x y, ← Matrix.mulVec_mulVec]
      change P *ᵥ pOf u = Fin.snoc w.ofLp 0
      rw [← hp_u, show P = featureCoordProj n from rfl, featureCoordProj_def]
      funext k
      rw [Matrix.mulVec_diagonal]
      refine Fin.lastCases ?_ ?_ k <;> simp
    have hneg : (u - onesVec (n + 1)).ofLp = -(onesVec (n + 1) - u).ofLp := by
      ext k
      simp [neg_sub]
    rw [hneg, Matrix.mulVec_neg, h1]
  let lam : EuclideanSpace ℝ (Fin (n + 1)) := (Hᵀ * H).toEuclideanLin (u - onesVec (n + 1))
  have hAT_lam : A_augᵀ *ᵥ lam.ofLp = -Fin.snoc w.ofLp 0 := by
    change A_augᵀ *ᵥ ((Hᵀ * H) *ᵥ (u - onesVec (n + 1)).ofLp) = -Fin.snoc w.ofLp 0
    rw [Matrix.mulVec_mulVec, hATH, hHu_eq]
  have hw_lam : w + (labelSignedMatrix x y)ᵀ.toEuclideanLin lam = 0 := by
    ext j
    have hj := congrArg (fun q : Fin (n + 1) → ℝ ↦ q j.castSucc) hAT_lam
    simp only [Pi.neg_apply, Fin.snoc_castSucc, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      A_aug, augmentedDataMatrix_castSucc] at hj
    change w j + ((labelSignedMatrix x y)ᵀ *ᵥ lam.ofLp) j = 0
    have hj' : ((labelSignedMatrix x y)ᵀ *ᵥ lam.ofLp) j = -w j := by
      simpa [Matrix.mulVec, dotProduct, labelSignedMatrix_apply] using hj
    linarith
  have hy_lam : ⟪WithLp.toLp 2 y, lam⟫_ℝ = 0 := by
    have hl := congrArg (fun q : Fin (n + 1) → ℝ ↦ q (Fin.last n)) hAT_lam
    simp only [Pi.neg_apply, Fin.snoc_last, neg_zero, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, A_aug, augmentedDataMatrix_last] at hl
    simpa [PiLp.inner_apply, mul_comm] using hl
  let z : EuclideanSpace ℝ (Fin (n + 1)) := proxL01 γ C (u - γ • lam)
  let d : EuclideanSpace ℝ (Fin (n + 1)) := z - u
  have hmin_z := isMinOn_iff.mp hmin (wOf z, bOf z, z) (hfeas_of z)
  rw [linearSVMObjective_mk, linearSVMObjective_mk, ← hw_u, hnorm_of u, hnorm_of z] at hmin_z
  have hexp : ‖H.toEuclideanLin (z - onesVec (n + 1))‖ ^ 2 =
      ‖H.toEuclideanLin (u - onesVec (n + 1))‖ ^ 2 +
        2 * ⟪lam, d⟫_ℝ + ‖H.toEuclideanLin d‖ ^ 2 := by
    have hsplit : z - onesVec (n + 1) = (u - onesVec (n + 1)) + d := by simp [d]
    have hinn : ⟪H.toEuclideanLin (u - onesVec (n + 1)), H.toEuclideanLin d⟫_ℝ = ⟪lam, d⟫_ℝ := by
      have hadj : ⟪H.toEuclideanLin (u - onesVec (n + 1)), H.toEuclideanLin d⟫_ℝ =
          ⟪(LinearMap.adjoint H.toEuclideanLin) (H.toEuclideanLin (u - onesVec (n + 1))),
            d⟫_ℝ := (LinearMap.adjoint_inner_left _ _ _).symm
      rw [hadj, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change ⟪Hᵀ.toEuclideanLin (H.toEuclideanLin (u - onesVec (n + 1))), d⟫_ℝ =
        ⟪(Hᵀ * H).toEuclideanLin (u - onesVec (n + 1)), d⟫_ℝ
      congr 1
      ext k
      change (Hᵀ *ᵥ (H *ᵥ (u - onesVec (n + 1)).ofLp)) k =
        ((Hᵀ * H) *ᵥ (u - onesVec (n + 1)).ofLp) k
      rw [Matrix.mulVec_mulVec]
    rw [hsplit, map_add, norm_add_sq_real, hinn]
  let lamH : ℝ := (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue
  have hlamH_pos : 0 < lamH := maxEigenvalue_transpose_mul_weightProjMatrix_pos hA
  have hHd_le : ‖H.toEuclideanLin d‖ ^ 2 ≤ lamH * ‖d‖ ^ 2 :=
    norm_toEuclideanLin_sq_le_maxEigenvalue H d
  have hprox_min := proxL01_minimal hγ hC (u - γ • lam) u
  have hsub_z : z - (u - γ • lam) = d + γ • lam := by
    simp only [z, d]
    abel
  have hsub_u : u - (u - γ • lam) = γ • lam := by abel
  rw [show proxL01 γ C (u - γ • lam) = z from rfl, hsub_z, hsub_u] at hprox_min
  have hnorm_d_lam : ‖d + γ • lam‖ ^ 2 = ‖d‖ ^ 2 + 2 * γ * ⟪lam, d⟫_ℝ + ‖γ • lam‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm]
    ring
  have hprox_step : C * (l0PosCount z : ℝ) + ⟪lam, d⟫_ℝ + (1 / (2 * γ)) * ‖d‖ ^ 2 ≤
      C * (l0PosCount u : ℝ) := by
    have hsplit_div : (‖d‖ ^ 2 + 2 * γ * ⟪lam, d⟫_ℝ + ‖γ • lam‖ ^ 2) / (2 * γ) =
        (1 / (2 * γ)) * ‖d‖ ^ 2 + ⟪lam, d⟫_ℝ + ‖γ • lam‖ ^ 2 / (2 * γ) := by
      field_simp [hγ.ne']
    rw [hnorm_d_lam, hsplit_div] at hprox_min
    linarith
  have hd_nonpos : (1 / (2 * γ) - lamH / 2) * ‖d‖ ^ 2 ≤ 0 := by
    rw [sub_mul]
    linarith
  have hcoef_pos : 0 < 1 / (2 * γ) - lamH / 2 := by
    have hγlam : γ * lamH < 1 := (lt_div_iff₀ hlamH_pos).mp hγ_lt
    have hlt_div : lamH < 1 / γ := (lt_div_iff₀ hγ).mpr (by linarith)
    have h12 : 1 / (2 * γ) = (1 / γ) / 2 := by ring
    linarith
  have hd_sq_zero : ‖d‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have hd_zero : d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hd_sq_zero)
  have hz_eq : z = u := sub_eq_zero.mp hd_zero
  rw [isLinearPStationaryWith_def]
  refine ⟨lam, ?_⟩
  rw [isLinearPStationaryAt_def]
  exact ⟨hγ, hw_lam, hy_lam, mem_linearSVMFeasibleSet_iff.mp hfeas, hz_eq⟩

/-! #### Counterexample for universal $\gamma \in (0, 1 / \lambda_H)$ when $m > n + 1$ -/

private def ceX : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ WithLp.toLp 2 fun _ ↦ ![-1, 0, 1] i

private def ceY : Fin 3 → ℝ := ![1, -1, 1]

private def ceUStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]

private theorem ce_isBinaryLabelVec : IsBinaryLabelVec ceY := by
  rw [isBinaryLabelVec_iff]
  intro i
  fin_cases i <;> simp [ceY]

private theorem ce_augmentedDataMatrix_eq :
    augmentedDataMatrix ceX ceY = Matrix.of ![![-1, 1], ![0, -1], ![1, 1]] := by
  ext i k
  refine Fin.lastCases ?_ ?_ k
  · rw [augmentedDataMatrix_last]
    fin_cases i <;> simp [ceY]
  · intro j
    fin_cases j
    rw [augmentedDataMatrix_castSucc]
    fin_cases i <;> simp [ceX, ceY]

private theorem ce_featureCoordProj_eq :
    featureCoordProj 1 = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
  rw [featureCoordProj_def]
  ext i k
  refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ k
  · rw [Matrix.diagonal_apply_eq, Fin.snoc_last]
    simp
  · intro j; fin_cases j; simp
  · intro j; fin_cases j; simp
  · intro j₁ j₂; fin_cases j₁; fin_cases j₂; simp

private theorem ce_hasFullColumnRank : HasFullColumnRank (augmentedDataMatrix ceX ceY) := by
  rw [hasFullColumnRank_iff, ce_augmentedDataMatrix_eq]
  intro p q hpq
  have hsub : Matrix.of ![![(-1 : ℝ), 1], ![0, -1], ![1, 1]] *ᵥ (p - q) = 0 := by
    rw [Matrix.mulVec_sub, hpq, sub_self]
  have h1 := congrArg (fun v : Fin 3 → ℝ ↦ v 1) hsub
  have h2 := congrArg (fun v : Fin 3 → ℝ ↦ v 2) hsub
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply,
    Pi.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h1 h2
  funext k
  fin_cases k <;> (dsimp; linarith)

private theorem ce_maxEigenvalue_eq :
    (isHermitian_transpose_mul_weightProjMatrix ceX ceY).maxEigenvalue = 1 / 2 := by
  let A := augmentedDataMatrix ceX ceY
  have hATA_inv : (Aᵀ * A)⁻¹ = Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1 / 3]] := by
    refine Matrix.inv_eq_left_inv ?_
    dsimp only [A]
    rw [ce_augmentedDataMatrix_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_num
  have hH_apply : ∀ v : EuclideanSpace ℝ (Fin 3),
      (weightProjMatrix ceX ceY).toEuclideanLin v =
        WithLp.toLp 2 ![(v 2 - v 0) / 2, 0] := by
    intro v
    ext k
    change (weightProjMatrix ceX ceY *ᵥ v.ofLp) k = ![(v 2 - v 0) / 2, 0] k
    rw [weightProjMatrix_def, leftPseudoinverse_def,
      show augmentedDataMatrix ceX ceY = A from rfl, hATA_inv, ce_featureCoordProj_eq]
    dsimp only [A]
    rw [ce_augmentedDataMatrix_eq]
    fin_cases k <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three, Function.swap, Matrix.vecHead]
    ring
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 3),
      ⟪v, ((weightProjMatrix ceX ceY)ᵀ * weightProjMatrix ceX ceY).toEuclideanLin v⟫_ℝ =
        (v 2 - v 0) ^ 2 / 4 := by
    intro v
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin (weightProjMatrix ceX ceY)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) v
    have hsq : ⟪v, ((weightProjMatrix ceX ceY)ᵀ * weightProjMatrix ceX ceY).toEuclideanLin v⟫_ℝ =
        ‖(weightProjMatrix ceX ceY).toEuclideanLin v‖ ^ 2 := by
      simpa [real_inner_self_eq_norm_sq] using h.symm
    rw [hsq, hH_apply v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    ring
  refine le_antisymm ?_ ?_
  · refine maxEigenvalue_le_of_inner_toEuclideanLin_le
      (isHermitian_transpose_mul_weightProjMatrix ceX ceY) fun v ↦ ?_
    rw [hinner v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0 + v 2), sq_nonneg (v 1)]
  · let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 1]
    have hv₀ :
        ⟪v₀, ((weightProjMatrix ceX ceY)ᵀ * weightProjMatrix ceX ceY).toEuclideanLin v₀⟫_ℝ ≤
          (isHermitian_transpose_mul_weightProjMatrix ceX ceY).maxEigenvalue * ‖v₀‖ ^ 2 := by
      simpa using
        (isHermitian_transpose_mul_weightProjMatrix ceX ceY).re_inner_le_maxEigenvalue_mul_norm_sq
          v₀
    rw [hinner v₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hv₀
    simp only [v₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs] at hv₀
    linarith

/-- Genuine-carrier counterexample ($n = 1, m = 3$) showing that when $m > n + 1$, a global
minimizer of the linear $L_{0/1}$-SVM problem with binary labels and full-column-rank
$\widetilde{A}$ need **not** be P-stationary at every $\gamma \in (0, 1 / \lambda_H)$. -/
theorem not_forall_gamma_isLinearPStationaryWith :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 1)) (y : Fin 3 → ℝ) (C : ℝ)
      (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ) (u : EuclideanSpace ℝ (Fin 3)),
      IsBinaryLabelVec y ∧
      HasFullColumnRank (augmentedDataMatrix x y) ∧
      0 < C ∧
      (w, b, u) ∈ linearSVMFeasibleSet x y ∧
      IsMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u) ∧
      (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue = 1 / 2 ∧
      ∃ γ : ℝ, 0 < γ ∧
        γ < 1 / (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue ∧
        ¬ IsLinearPStationaryWith x y C γ w b u := by
  refine ⟨ceX, ceY, 4, 0, 1, ceUStar, ce_isBinaryLabelVec, ce_hasFullColumnRank, by norm_num,
    ?_, ?_, ce_maxEigenvalue_eq, 1, by norm_num, ?_, ?_⟩
  · rw [mem_linearSVMFeasibleSet_iff, isLinearSVMFeasible_iff]
    ext i
    fin_cases i <;> simp [ceUStar, ceY, onesVec_apply]
    norm_num
  · rw [isMinOn_iff]
    rintro ⟨w, b, u⟩ hfeas
    have hf := mem_linearSVMFeasibleSet_iff.mp hfeas
    have h0 := isLinearSVMFeasible_apply_eq hf 0
    have h1 := isLinearSVMFeasible_apply_eq hf 1
    have h2 := isLinearSVMFeasible_apply_eq hf 2
    simp only [ceX, ceY, linearDecisionFun_apply, PiLp.inner_apply, Fin.sum_univ_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply, conj_trivial] at h0 h1 h2
    have hsum : u 0 + 2 * u 1 + u 2 = 4 := by linarith
    have hpos_ex : ∃ i : Fin 3, 0 < u i := by
      by_contra! hall
      have := hall 0
      have := hall 1
      have := hall 2
      linarith
    have hcount_u : 1 ≤ l0PosCount u := by
      classical
      rw [l0PosCount_eq_card_pos]
      rcases hpos_ex with ⟨i, hi⟩
      exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    have hcount_star : l0PosCount ceUStar = 1 := by
      classical
      rw [l0PosCount_eq_card_pos]
      have hset : (Finset.univ.filter fun i : Fin 3 ↦ 0 < ceUStar i) = {1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        fin_cases i <;> simp [ceUStar]
      rw [hset, Finset.card_singleton]
    rw [linearSVMObjective_mk, linearSVMObjective_mk, norm_zero, hcount_star]
    have hnat : (1 : ℝ) ≤ (l0PosCount u : ℝ) := Nat.one_le_cast.mpr hcount_u
    have hnw : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
    nlinarith
  · rw [ce_maxEigenvalue_eq]
    norm_num
  · intro hstat
    rw [isLinearPStationaryWith_def] at hstat
    rcases hstat with ⟨lam, hlam⟩
    rw [isLinearPStationaryAt_def] at hlam
    have hnot := notMem_Ioc_of_proxL01_eq_self hlam.2.2.2.2 1
    apply hnot
    have hu1 : ceUStar 1 = 2 := by simp [ceUStar]
    rw [hu1]
    refine ⟨by norm_num, ?_⟩
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)

/-! ### 3. P-stationary-to-local optimality -/

/-- Every point satisfying `IsLinearPStationaryAt` with $C > 0$ is feasible and is a local
minimizer of the linear $L_{0/1}$-SVM problem. -/
theorem isLocalMinOn_of_isLinearPStationaryAt {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C γ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u lam : EuclideanSpace ℝ (Fin m)}
    (hC : 0 < C) (hstat : IsLinearPStationaryAt x y C γ w b u lam) :
    (w, b, u) ∈ linearSVMFeasibleSet x y ∧
      IsLocalMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u) := by
  rw [isLinearPStationaryAt_def] at hstat
  rcases hstat with ⟨hγ, hw_lam, hy_lam, hfeas, hprox⟩
  refine ⟨mem_linearSVMFeasibleSet_iff.mpr hfeas, ?_⟩
  let posGap : Fin m → ℝ := fun i ↦ if 0 < u i then u i else 1
  have hgap_pos : ∀ i : Fin m, 0 < posGap i := by
    intro i
    dsimp only [posGap]
    split_ifs with hi
    · exact hi
    · norm_num
  let S_gaps : Finset ℝ := insert 1 (Finset.univ.image posGap)
  let δ₁ : ℝ := S_gaps.min' (Finset.insert_nonempty _ _)
  have hδ₁_pos : 0 < δ₁ := by
    refine (Finset.lt_min'_iff S_gaps _).mpr fun t ht ↦ ?_
    rcases Finset.mem_insert.mp ht with rfl | hmem
    · norm_num
    · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
      exact hgap_pos i
  have hδ₁_le : ∀ i : Fin m, δ₁ ≤ posGap i := fun i ↦
    Finset.min'_le S_gaps _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
  let δ₂ : ℝ := min 1 (C / (‖w‖ + 1))
  have hδ₂_pos : 0 < δ₂ := lt_min one_pos (div_pos hC (by positivity))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨w', b', u'⟩ hdist hfeas'
  have hdist_w : ‖w' - w‖ < δ₂ := by
    have hw : dist w' w ≤ dist (w', b', u') (w, b, u) := le_max_left _ _
    rw [dist_eq_norm] at hw
    exact lt_of_le_of_lt hw (lt_of_lt_of_le hdist (min_le_right _ _))
  have hdist_u : ‖u' - u‖ < δ₁ := by
    have hu1 : dist u' u ≤ dist (b', u') (b, u) := le_max_right _ _
    have hu2 : dist (b', u') (b, u) ≤ dist (w', b', u') (w, b, u) := le_max_right _ _
    rw [dist_eq_norm] at hu1
    exact lt_of_le_of_lt (hu1.trans hu2) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hpos_preserve : ∀ i : Fin m, 0 < u i → 0 < u' i := by
    intro i hui
    have hcoord : |u' i - u i| ≤ ‖u' - u‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u' - u) i
    have hlt_gap : |u' i - u i| < posGap i :=
      lt_of_le_of_lt hcoord (lt_of_lt_of_le hdist_u (hδ₁_le i))
    have hpg : posGap i = u i := by simp [posGap, hui]
    rw [hpg, abs_lt] at hlt_gap
    linarith
  by_cases hθ₁ : ∀ i : Fin m, u i = 0 → u' i ≤ 0
  · have hcount_le : l0PosCount u ≤ l0PosCount u' := by
      classical
      rw [l0PosCount_eq_card_pos, l0PosCount_eq_card_pos]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hpos_preserve i hi
    have hfeas_diff : (labelSignedMatrix x y).toEuclideanLin (w' - w) =
        -(u' - u) - (b' - b) • WithLp.toLp 2 y := by
      have hf1 := isLinearSVMFeasible_iff.mp hfeas
      have hf2 := isLinearSVMFeasible_iff.mp (mem_linearSVMFeasibleSet_iff.mp hfeas')
      ext i
      have hi1 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hf1
      have hi2 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hf2
      simp only [map_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul] at hi1 hi2 ⊢
      linarith
    have hw_eq : w = -(labelSignedMatrix x y)ᵀ.toEuclideanLin lam :=
      eq_neg_of_add_eq_zero_left hw_lam
    have hinner_eq : ⟪w, w' - w⟫_ℝ = ⟪lam, u' - u⟫_ℝ := by
      calc
        ⟪w, w' - w⟫_ℝ = ⟪-(labelSignedMatrix x y)ᵀ.toEuclideanLin lam, w' - w⟫_ℝ := by
          nth_rw 1 [hw_eq]
        _ = -⟪lam, (labelSignedMatrix x y).toEuclideanLin (w' - w)⟫_ℝ := by
          rw [inner_neg_left, show (labelSignedMatrix x y)ᵀ = (labelSignedMatrix x y)ᴴ from rfl,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
        _ = ⟪lam, u' - u⟫_ℝ := by
          rw [hfeas_diff, inner_sub_right, inner_neg_right, inner_smul_right,
            real_inner_comm (WithLp.toLp 2 y) lam, hy_lam, mul_zero, sub_zero, neg_neg]
    have hinner_nonneg : 0 ≤ ⟪lam, u' - u⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      by_cases hui : u i = 0
      · have hli : lam i ≤ 0 := lam_nonpos_of_proxL01_eq_self_of_eq_zero hγ hprox hui
        have hu'i : u' i ≤ 0 := hθ₁ i hui
        rw [hui, sub_zero]
        exact mul_nonneg_of_nonpos_of_nonpos hu'i hli
      · have hli : lam i = 0 := lam_eq_zero_of_proxL01_eq_self_of_ne_zero hγ hprox hui
        simp [hli]
    have hquad_ge : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w'‖ ^ 2 := by
      have hsub : ‖w' - w‖ ^ 2 = ‖w'‖ ^ 2 - 2 * ⟪w', w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real w' w
      have hrew : ⟪w, w' - w⟫_ℝ = ⟪w', w⟫_ℝ - ‖w‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm w w']
      have hnn : 0 ≤ ‖w' - w‖ ^ 2 := sq_nonneg _
      have hw_nn : 0 ≤ ⟪w, w' - w⟫_ℝ := by rwa [hinner_eq]
      linarith
    rw [linearSVMObjective_mk, linearSVMObjective_mk]
    have hnat : (l0PosCount u : ℝ) ≤ (l0PosCount u' : ℝ) := Nat.cast_le.mpr hcount_le
    nlinarith
  · push Not at hθ₁
    rcases hθ₁ with ⟨i₀, hi₀_zero, hi₀_pos⟩
    have hcount_succ : l0PosCount u + 1 ≤ l0PosCount u' := by
      classical
      rw [l0PosCount_eq_card_pos, l0PosCount_eq_card_pos]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hpos_preserve i hi
      · intro heq
        have hmem' : i₀ ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < u' i) := by simp [hi₀_pos]
        rw [← heq] at hmem'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi₀_zero, lt_self_iff_false]
          at hmem'
    have hw_diff : (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * ‖w'‖ ^ 2 ≤ C := by
      have hd1 : ‖w' - w‖ < 1 := lt_of_lt_of_le hdist_w (min_le_left _ _)
      have hdC : ‖w' - w‖ < C / (‖w‖ + 1) := lt_of_lt_of_le hdist_w (min_le_right _ _)
      have htri1 : ‖w‖ - ‖w'‖ ≤ ‖w' - w‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le w w'
      have htri2 : ‖w'‖ ≤ ‖w‖ + ‖w' - w‖ := by
        simpa using norm_add_le w (w' - w)
      have hsum_le : ‖w‖ + ‖w'‖ ≤ 2 * (‖w‖ + 1) := by linarith
      have hprod : (‖w‖ - ‖w'‖) * (‖w‖ + ‖w'‖) ≤ 2 * C := by
        by_cases hle : ‖w‖ - ‖w'‖ ≤ 0
        · have hsum_nn : 0 ≤ ‖w‖ + ‖w'‖ := by positivity
          have : (‖w‖ - ‖w'‖) * (‖w‖ + ‖w'‖) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hsum_nn
          linarith
        · push Not at hle
          have h1 : (‖w‖ - ‖w'‖) * (‖w‖ + ‖w'‖) ≤ ‖w' - w‖ * (2 * (‖w‖ + 1)) :=
            mul_le_mul htri1 hsum_le (by positivity) (by positivity)
          have h2 : ‖w' - w‖ * (‖w‖ + 1) < C := (lt_div_iff₀ (by positivity)).mp hdC
          linarith
      nlinarith
    rw [linearSVMObjective_mk, linearSVMObjective_mk]
    have hnat : (l0PosCount u : ℝ) + 1 ≤ (l0PosCount u' : ℝ) := by exact_mod_cast hcount_succ
    nlinarith

/-- Every linear P-stationary point with parameter $\gamma > 0$ and $C > 0$ is feasible and is a
local minimizer of the linear $L_{0/1}$-SVM problem. -/
theorem isLocalMinOn_of_isLinearPStationaryWith {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C γ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hC : 0 < C) (hstat : IsLinearPStationaryWith x y C γ w b u) :
    (w, b, u) ∈ linearSVMFeasibleSet x y ∧
      IsLocalMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u) := by
  rw [isLinearPStationaryWith_def] at hstat
  rcases hstat with ⟨lam, hlam⟩
  exact isLocalMinOn_of_isLinearPStationaryAt hC hlam

/-- Every linear P-stationary point with $C > 0$ is feasible and is a local minimizer of the
linear $L_{0/1}$-SVM problem. -/
theorem isLocalMinOn_of_isLinearPStationary {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hC : 0 < C) (hstat : IsLinearPStationary x y C w b u) :
    (w, b, u) ∈ linearSVMFeasibleSet x y ∧
      IsLocalMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u) := by
  rw [isLinearPStationary_def] at hstat
  rcases hstat with ⟨γ, hγ⟩
  exact isLocalMinOn_of_isLinearPStationaryWith hC hγ

/-! ### 4. Support-vector parallel hyperplanes and global minimizer existence -/

/-- At a linear P-stationary point, the existence of a support-vector index satisfying
$0 < u_i^* - \gamma \lambda_i^* \le \sqrt{2 \gamma C}$ forces $C > 0$ and $u_i^* = 0$. -/
theorem u_eq_zero_of_support {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C γ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u lam : EuclideanSpace ℝ (Fin m)}
    (hstat : IsLinearPStationaryAt x y C γ w b u lam) {i : Fin m}
    (hsupp : 0 < u i - γ * lam i ∧ u i - γ * lam i ≤ √(2 * γ * C)) :
    0 < C ∧ u i = 0 := by
  rw [isLinearPStationaryAt_def] at hstat
  rcases hstat with ⟨hγ, _, _, _, hprox⟩
  have hsqrt_pos : 0 < √(2 * γ * C) := lt_of_lt_of_le hsupp.1 hsupp.2
  have h2γC_pos : 0 < 2 * γ * C := Real.sqrt_pos.mp hsqrt_pos
  have hC : 0 < C := by nlinarith
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hprox
  simp only [proxL01_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi
  rw [proxL01Coord_of_mem_Ioc hsupp] at hi
  exact ⟨hC, hi.symm⟩

/-- At a linear P-stationary point with binary labels $y_i \in \{+1, -1\}$, every support vector
satisfies $f(\mathbf{x}_i) = \langle \mathbf{w}^*, \mathbf{x}_i \rangle + b^* = y_i$. -/
theorem linearDecisionFun_eq_label_of_support {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C γ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u lam : EuclideanSpace ℝ (Fin m)}
    (hy : IsBinaryLabelVec y)
    (hstat : IsLinearPStationaryAt x y C γ w b u lam) {i : Fin m}
    (hsupp : 0 < u i - γ * lam i ∧ u i - γ * lam i ≤ √(2 * γ * C)) :
    linearDecisionFun w b (x i) = y i := by
  have hu0 : u i = 0 := (u_eq_zero_of_support hstat hsupp).2
  have hfeas : IsLinearSVMFeasible x y w b u := (isLinearPStationaryAt_def x y C γ w b u lam).mp
    hstat |>.2.2.2.1
  have heq := isLinearSVMFeasible_apply_eq hfeas i
  rw [hu0, zero_add] at heq
  have hy2 : y i * y i = 1 := hy.mul_self_eq_one i
  calc
    linearDecisionFun w b (x i) = (y i * y i) * linearDecisionFun w b (x i) := by
      rw [hy2, one_mul]
    _ = y i * (y i * linearDecisionFun w b (x i)) := by ring
    _ = y i := by rw [heq, mul_one]

/-- At a linear P-stationary point with binary labels $y_i \in \{+1, -1\}$, every support vector
lies on one of the two parallel margin hyperplanes
$\langle \mathbf{w}^*, \mathbf{x}_i \rangle + b^* = \pm 1$. -/
theorem linearDecisionFun_eq_one_or_neg_one_of_support {m n : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C γ : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u lam : EuclideanSpace ℝ (Fin m)}
    (hy : IsBinaryLabelVec y)
    (hstat : IsLinearPStationaryAt x y C γ w b u lam) {i : Fin m}
    (hsupp : 0 < u i - γ * lam i ∧ u i - γ * lam i ≤ √(2 * γ * C)) :
    linearDecisionFun w b (x i) = 1 ∨ linearDecisionFun w b (x i) = -1 := by
  rw [linearDecisionFun_eq_label_of_support hy hstat hsupp]
  exact isBinaryLabelVec_iff.mp hy i

private theorem exists_bias_iff_fourierMotzkin {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) (S : Finset (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) :
    (∃ b : ℝ, ∀ i ∈ S, 1 - ((labelSignedMatrix x y).toEuclideanLin w) i - b * y i ≤ 0) ↔
      (∀ i ∈ S, y i = 0 → 1 - ((labelSignedMatrix x y).toEuclideanLin w) i ≤ 0) ∧
        (∀ i ∈ S, 0 < y i → ∀ j ∈ S, y j < 0 →
          (1 - ((labelSignedMatrix x y).toEuclideanLin w) i) / y i ≤
            (1 - ((labelSignedMatrix x y).toEuclideanLin w) j) / y j) := by
  classical
  let r : Fin m → ℝ := fun i ↦ 1 - ((labelSignedMatrix x y).toEuclideanLin w) i
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun i hi hy0 ↦ ?_, fun i hi hyi j hj hyj ↦ ?_⟩
    · have := hb i hi
      rw [hy0, mul_zero, sub_zero] at this
      exact this
    · have hbi : r i ≤ b * y i := sub_nonpos.mp (hb i hi)
      have hbj : r j ≤ b * y j := sub_nonpos.mp (hb j hj)
      have h1 : r i / y i ≤ b := (div_le_iff₀ hyi).mpr hbi
      have h2 : b ≤ r j / y j := (le_div_iff_of_neg hyj).mpr (by linarith)
      exact h1.trans h2
  · rintro ⟨hz, hpn⟩
    let Spos := S.filter fun i ↦ 0 < y i
    let Sneg := S.filter fun j ↦ y j < 0
    have hcheck : ∀ b : ℝ,
        (∀ i ∈ Spos, r i / y i ≤ b) → (∀ j ∈ Sneg, b ≤ r j / y j) →
          ∀ i ∈ S, r i - b * y i ≤ 0 := by
      intro b hpos_le hle_neg i hi
      rcases lt_trichotomy (y i) 0 with hlt | heq | hgt
      · have hb : b ≤ r i / y i := hle_neg i (Finset.mem_filter.mpr ⟨hi, hlt⟩)
        have hmul : b * y i ≥ r i := (le_div_iff_of_neg hlt).mp hb
        linarith
      · have h0 := hz i hi heq
        rw [heq, mul_zero]
        linarith
      · have hb : r i / y i ≤ b := hpos_le i (Finset.mem_filter.mpr ⟨hi, hgt⟩)
        have hmul : r i ≤ b * y i := (div_le_iff₀ hgt).mp hb
        linarith
    by_cases hSp : Spos.Nonempty
    · let b := Spos.sup' hSp fun i ↦ r i / y i
      refine ⟨b, hcheck b (fun i hi ↦ Finset.le_sup' (fun k ↦ r k / y k) hi) fun j hj ↦ ?_⟩
      refine Finset.sup'_le hSp _ fun i hi ↦ ?_
      rcases Finset.mem_filter.mp hi with ⟨hiS, hyi⟩
      rcases Finset.mem_filter.mp hj with ⟨hjS, hyj⟩
      exact hpn i hiS hyi j hjS hyj
    · rw [Finset.not_nonempty_iff_eq_empty] at hSp
      by_cases hSn : Sneg.Nonempty
      · let b := Sneg.inf' hSn fun j ↦ r j / y j
        refine ⟨b, hcheck b (fun i hi ↦ by simp [hSp] at hi) fun j hj ↦
          Finset.inf'_le (fun k ↦ r k / y k) hj⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hSn
        exact ⟨0, hcheck 0 (fun i hi ↦ by simp [hSp] at hi) (fun j hj ↦ by simp [hSn] at hj)⟩

private theorem isClosed_weightProjection {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) (S : Finset (Fin m)) :
    IsClosed {w : EuclideanSpace ℝ (Fin n) |
      ∃ b : ℝ, ∀ i ∈ S, 1 - ((labelSignedMatrix x y).toEuclideanLin w) i - b * y i ≤ 0} := by
  classical
  have hcont_coord : ∀ i : Fin m,
      Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
        1 - ((labelSignedMatrix x y).toEuclideanLin w) i) := by
    intro i
    have hlin : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
        ((labelSignedMatrix x y).toEuclideanLin w) i) := by
      have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦
          ((labelSignedMatrix x y).toEuclideanLin w) i) =
          fun w ↦ ∑ j : Fin n, labelSignedMatrix x y i j * w j := by
        funext w
        rfl
      rw [heq]
      fun_prop
    exact continuous_const.sub hlin
  have hset : {w : EuclideanSpace ℝ (Fin n) |
      ∃ b : ℝ, ∀ i ∈ S, 1 - ((labelSignedMatrix x y).toEuclideanLin w) i - b * y i ≤ 0} =
      (⋂ i ∈ S.filter (fun i ↦ y i = 0),
        {w | 1 - ((labelSignedMatrix x y).toEuclideanLin w) i ≤ 0}) ∩
      (⋂ i ∈ S.filter (fun i ↦ 0 < y i), ⋂ j ∈ S.filter (fun j ↦ y j < 0),
        {w | (1 - ((labelSignedMatrix x y).toEuclideanLin w) i) / y i ≤
          (1 - ((labelSignedMatrix x y).toEuclideanLin w) j) / y j}) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter]
    exact (exists_bias_iff_fourierMotzkin x y S w).trans ⟨fun ⟨h1, h2⟩ ↦
      ⟨fun i ⟨hi, hy0⟩ ↦ h1 i hi hy0,
        fun i ⟨hi, hyi⟩ j ⟨hj, hyj⟩ ↦ h2 i hi hyi j hj hyj⟩,
      fun ⟨h1, h2⟩ ↦
      ⟨fun i hi hy0 ↦ h1 i ⟨hi, hy0⟩,
        fun i hi hyi j hj hyj ↦ h2 i ⟨hi, hyi⟩ j ⟨hj, hyj⟩⟩⟩
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_biInter fun i _ ↦ isClosed_le (hcont_coord i) continuous_const
  · exact isClosed_biInter fun i _ ↦ isClosed_biInter fun j _ ↦
      isClosed_le ((hcont_coord i).div_const (y i)) ((hcont_coord j).div_const (y j))

/-- For every dataset $(x, y)$ and penalty $C \ge 0$, the linear $L_{0/1}$-SVM optimization
problem attains a global minimum on `linearSVMFeasibleSet x y`. -/
theorem exists_isGlobalMin_linearSVM {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ p ∈ linearSVMFeasibleSet x y,
      IsMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) p := by
  classical
  let W : Finset (Fin m) → Set (EuclideanSpace ℝ (Fin n)) := fun S ↦
    {w | ∃ b : ℝ, ∀ i ∈ S, 1 - ((labelSignedMatrix x y).toEuclideanLin w) i - b * y i ≤ 0}
  have hmin_W : ∀ S : Finset (Fin m), (W S).Nonempty →
      ∃ p ∈ linearSVMFeasibleSet x y,
        (∀ i ∈ S, p.2.2 i ≤ 0) ∧ ∀ w ∈ W S, ‖p.1‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    intro S ⟨w₀, hw₀⟩
    let K : Set (EuclideanSpace ℝ (Fin n)) := W S ∩ Metric.closedBall 0 ‖w₀‖
    have hK_ne : K.Nonempty := ⟨w₀, hw₀, by simp⟩
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖w₀‖).inter_left
        (isClosed_weightProjection x y S)
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) := by fun_prop
    obtain ⟨wStar, hwStar_K, hwStar_min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
    obtain ⟨bStar, hbStar⟩ := hwStar_K.1
    let uStar : EuclideanSpace ℝ (Fin m) :=
      onesVec m - (labelSignedMatrix x y).toEuclideanLin wStar - bStar • WithLp.toLp 2 y
    have hfeas_star : (wStar, bStar, uStar) ∈ linearSVMFeasibleSet x y := by
      rw [mem_linearSVMFeasibleSet_iff, isLinearSVMFeasible_iff]
      dsimp only [uStar]
      abel
    have hu_le : ∀ i ∈ S, uStar i ≤ 0 := by
      intro i hi
      simpa [uStar, onesVec_apply] using hbStar i hi
    refine ⟨(wStar, bStar, uStar), hfeas_star, hu_le, fun w hw ↦ ?_⟩
    by_cases hball : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖w₀‖
    · exact isMinOn_iff.mp hwStar_min w ⟨hw, hball⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
      have hle0 : ‖wStar‖ ^ 2 ≤ ‖w₀‖ ^ 2 :=
        isMinOn_iff.mp hwStar_min w₀ ⟨hw₀, by simp⟩
      have h0lt : ‖w₀‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hball.le 2
      exact hle0.trans h0lt
  let F : Finset (Finset (Fin m)) := Finset.univ.filter fun S ↦ (W S).Nonempty
  have hF_ne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, 0, ?_⟩⟩
    intro i hi
    exact absurd hi (Finset.notMem_empty i)
  let cand : {S // S ∈ F} → EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) :=
    fun S ↦ (hmin_W S.1 (Finset.mem_filter.mp S.2).2).choose
  have hcand_spec : ∀ S : {S // S ∈ F},
      cand S ∈ linearSVMFeasibleSet x y ∧
        (∀ i ∈ S.1, (cand S).2.2 i ≤ 0) ∧
        ∀ w ∈ W S.1, ‖(cand S).1‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    fun S ↦ (hmin_W S.1 (Finset.mem_filter.mp S.2).2).choose_spec
  have hsub_ne : (Finset.univ : Finset {S // S ∈ F}).Nonempty := by
    rcases hF_ne with ⟨S₀, hS₀⟩
    exact ⟨⟨S₀, hS₀⟩, Finset.mem_univ _⟩
  obtain ⟨SBest, _, hBest⟩ := Finset.exists_min_image
    (Finset.univ : Finset {S // S ∈ F}) (fun S ↦ linearSVMObjective C (cand S)) hsub_ne
  refine ⟨cand SBest, (hcand_spec SBest).1, isMinOn_iff.mpr ?_⟩
  rintro ⟨w, b, u⟩ hfeas
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ u i ≤ 0
  have hw_S : w ∈ W S := by
    refine ⟨b, fun i hi ↦ ?_⟩
    have hui : u i ≤ 0 := (Finset.mem_filter.mp hi).2
    have hfi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i)
      (isLinearSVMFeasible_iff.mp (mem_linearSVMFeasibleSet_iff.mp hfeas))
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply] at hfi
    linarith
  let S_sub : {T // T ∈ F} := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hw_S⟩⟩⟩
  have hbest_le : linearSVMObjective C (cand SBest) ≤ linearSVMObjective C (cand S_sub) :=
    hBest S_sub (Finset.mem_univ _)
  have hnorm_le : ‖(cand S_sub).1‖ ^ 2 ≤ ‖w‖ ^ 2 := (hcand_spec S_sub).2.2 w hw_S
  have hcount_le : l0PosCount (cand S_sub).2.2 ≤ l0PosCount u := by
    rw [l0PosCount_eq_card_pos, l0PosCount_eq_card_pos]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hnot
    have hui : u i ≤ 0 := not_lt.mp hnot
    have hmemS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩
    have hcand_le := (hcand_spec S_sub).2.1 i hmemS
    linarith
  have hcand_le_p : linearSVMObjective C (cand S_sub) ≤ linearSVMObjective C (w, b, u) := by
    rw [linearSVMObjective_def, linearSVMObjective_mk]
    have hnat : (l0PosCount (cand S_sub).2.2 : ℝ) ≤ (l0PosCount u : ℝ) :=
      Nat.cast_le.mpr hcount_le
    nlinarith
  exact hbest_le.trans hcand_le_p

/-- Under full column rank of $\widetilde{A}$ ($m, n \ge 1$) and $C > 0$, the linear
$L_{0/1}$-SVM problem unconditionally admits a global minimizer that is also a linear P-stationary
point with parameter $\gamma \in (0, 1 / \lambda_H)$. -/
theorem exists_isLinearPStationary {m n : ℕ} [NeZero m] [NeZero n]
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} {C : ℝ}
    (hA : HasFullColumnRank (augmentedDataMatrix x y)) (hC : 0 < C) :
    ∃ (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (u : EuclideanSpace ℝ (Fin m)) (γ : ℝ),
      (w, b, u) ∈ linearSVMFeasibleSet x y ∧
      IsMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u) ∧
      0 < γ ∧
      γ < 1 / (isHermitian_transpose_mul_weightProjMatrix x y).maxEigenvalue ∧
      IsLinearPStationaryWith x y C γ w b u := by
  obtain ⟨⟨w, b, u⟩, hfeas, hmin⟩ := exists_isGlobalMin_linearSVM x y hC.le
  obtain ⟨γ, hγ_pos, hγ_lt, hstat⟩ := isLinearPStationary_of_isGlobalMin hA hC hfeas hmin
  exact ⟨w, b, u, γ, hfeas, hmin, hγ_pos, hγ_lt, hstat⟩

/-- Concrete separable binary-label witness ($n = 1, m = 2$) with full-column-rank $\widetilde{A}$
exhibiting a global minimizer and linear P-stationary point at which **both** training samples
satisfy the active support-vector inequality $0 < u_i - \gamma \lambda_i \le \sqrt{2 \gamma C}$
and lie on the opposite margin hyperplanes $\langle \mathbf{w}, \mathbf{x}_0 \rangle + b = -1$ and
$\langle \mathbf{w}, \mathbf{x}_1 \rangle + b = +1$. -/
theorem exists_linearSVM_globalMin_with_active_support :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (y : Fin 2 → ℝ) (C γ : ℝ)
      (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ) (u lam : EuclideanSpace ℝ (Fin 2)),
      Function.Injective x ∧
      IsBinaryLabelVec y ∧
      HasFullColumnRank (augmentedDataMatrix x y) ∧
      0 < C ∧
      (w, b, u) ∈ linearSVMFeasibleSet x y ∧
      IsMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u) ∧
      IsLinearPStationaryAt x y C γ w b u lam ∧
      (∀ i : Fin 2, 0 < u i - γ * lam i ∧ u i - γ * lam i ≤ √(2 * γ * C)) ∧
      linearDecisionFun w b (x 0) = -1 ∧
      linearDecisionFun w b (x 1) = 1 := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 fun _ ↦ ![-1, 1] i
  let y : Fin 2 → ℝ := ![-1, 1]
  let C : ℝ := 2
  let γ : ℝ := 1
  let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let b : ℝ := 0
  let u : EuclideanSpace ℝ (Fin 2) := 0
  let lam : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -1 / 2]
  have hx : Function.Injective x := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 ⊢
    all_goals norm_num at h0
  have hy : IsBinaryLabelVec y := by
    rw [isBinaryLabelVec_iff]
    intro i
    fin_cases i <;> simp [y]
  have hA_eq : augmentedDataMatrix x y = Matrix.of ![![1, -1], ![1, 1]] := by
    ext i k
    refine Fin.lastCases ?_ ?_ k
    · rw [augmentedDataMatrix_last]
      fin_cases i <;> simp [y]
    · intro j
      fin_cases j
      rw [augmentedDataMatrix_castSucc]
      fin_cases i <;> simp [x, y]
  have hA : HasFullColumnRank (augmentedDataMatrix x y) := by
    rw [hasFullColumnRank_iff, hA_eq]
    intro p q hpq
    have hsub : Matrix.of ![![(1 : ℝ), -1], ![1, 1]] *ᵥ (p - q) = 0 := by
      rw [Matrix.mulVec_sub, hpq, sub_self]
    have h0 := congrArg (fun v : Fin 2 → ℝ ↦ v 0) hsub
    have h1 := congrArg (fun v : Fin 2 → ℝ ↦ v 1) hsub
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply,
      Pi.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    funext k
    fin_cases k <;> (dsimp; linarith)
  have hfeas : (w, b, u) ∈ linearSVMFeasibleSet x y := by
    rw [mem_linearSVMFeasibleSet_iff, isLinearSVMFeasible_iff]
    ext i
    fin_cases i <;>
      simp [w, b, u, x, y, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hmin : IsMinOn (linearSVMObjective C) (linearSVMFeasibleSet x y) (w, b, u) := by
    rw [isMinOn_iff]
    rintro ⟨w', b', u'⟩ hfeas'
    have hf' := mem_linearSVMFeasibleSet_iff.mp hfeas'
    have eq0 := isLinearSVMFeasible_apply_eq hf' 0
    have eq1 := isLinearSVMFeasible_apply_eq hf' 1
    simp only [x, y, linearDecisionFun_apply, PiLp.inner_apply, Fin.sum_univ_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial] at eq0 eq1
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [w]
    have hu_cnt : l0PosCount u = 0 := by
      rw [l0PosCount_eq_card_pos]
      simp [u]
    rw [linearSVMObjective_mk, linearSVMObjective_mk, hw_sq, hu_cnt]
    by_cases hpos : ∃ i : Fin 2, 0 < u' i
    · rcases hpos with ⟨i, hi⟩
      have hcnt : 1 ≤ l0PosCount u' := by
        rw [l0PosCount_eq_card_pos]
        exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
      have hnat : (1 : ℝ) ≤ (l0PosCount u' : ℝ) := Nat.one_le_cast.mpr hcnt
      have hnw : 0 ≤ ‖w'‖ ^ 2 := sq_nonneg ‖w'‖
      dsimp only [C]
      nlinarith
    · push Not at hpos
      have hu0 := hpos 0
      have hu1 := hpos 1
      have hw'0 : 1 ≤ w' 0 := by linarith
      have hw'_sq : 1 ≤ ‖w'‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith
      have hcnt_nn : 0 ≤ (l0PosCount u' : ℝ) := Nat.cast_nonneg _
      dsimp only [C]
      nlinarith
  have hsupp : ∀ i : Fin 2, 0 < u i - γ * lam i ∧ u i - γ * lam i ≤ √(2 * γ * C) := by
    intro i
    have hsqrt : √(2 * γ * C) = 2 := by
      rw [show 2 * γ * C = (2 : ℝ) ^ 2 by norm_num [γ, C], Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    fin_cases i <;> (simp [u, γ, lam]; norm_num)
  have hstat : IsLinearPStationaryAt x y C γ w b u lam := by
    rw [isLinearPStationaryAt_def]
    refine ⟨by norm_num [γ], ?_, ?_, mem_linearSVMFeasibleSet_iff.mp hfeas, ?_⟩
    · ext j
      fin_cases j
      simp [w, lam, x, y, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [PiLp.inner_apply, Fin.sum_univ_two, y, lam]
    · ext i
      rw [proxL01_apply]
      simpa [u] using proxL01Coord_of_mem_Ioc (hsupp i)
  refine ⟨x, y, C, γ, w, b, u, lam, hx, hy, hA, by norm_num [C], hfeas, hmin, hstat, hsupp,
    ?_, ?_⟩
  · simpa [y] using linearDecisionFun_eq_label_of_support hy hstat (hsupp 0)
  · simpa [y] using linearDecisionFun_eq_label_of_support hy hstat (hsupp 1)

end Papers.arxiv_2203_00399

end
