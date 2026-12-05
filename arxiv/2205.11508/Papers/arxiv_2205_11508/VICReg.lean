module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2205_11508.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Closed-Form Optimal VICReg Representation and Sparse Spectral Equivalence

This module formalizes the general non-parametric analysis of VICReg from Randall Balestriero and
Yann LeCun, *Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local
Spectral Embedding Methods* (`arXiv:2205.11508v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».frobenius_gram_sub_one_sq_eq_sum_singularValues`,
  `Papers.«arxiv-2205.11508».csInf_frobenius_gram_sub_diagonal_le_sum_singularValues`:
  singular-value identity and upper bound for the variance-covariance Frobenius penalty.
* `Papers.«arxiv-2205.11508».vicregInvRaw_eq_two_mul_trace_graphLaplacian`,
  `Papers.«arxiv-2205.11508».graphLaplacian_posSemidef`: Dirichlet-energy trace identity and
  positive semidefiniteness of the graph Laplacian.
* `Papers.«arxiv-2205.11508».vicregHingeLoss_add_rowConstMatrix`,
  `Papers.«arxiv-2205.11508».vicregQuadLoss_add_rowConstMatrix`,
  `Papers.«arxiv-2205.11508».vicregQuadLoss_mul_orthogonal`: shift and right-orthogonal
  invariance of VICReg.
* `Papers.«arxiv-2205.11508».vicregOptimalRepr`, `Papers.«arxiv-2205.11508».vicregSubspaceRepr`,
  `Papers.«arxiv-2205.11508».vicregQuadLoss_ge_optimal_value`,
  `Papers.«arxiv-2205.11508».vicregQuadLoss_vicregOptimalRepr`,
  `Papers.«arxiv-2205.11508».vicregSubspaceRepr_stationary_eq`: closed-form global minimizer,
  positive-part spectral threshold formula, and stationary points across arbitrary `K`-subsets of
  eigenvectors.
* `Papers.«arxiv-2205.11508».vicregUnclampedFormula_neg_counterexample`,
  `Papers.«arxiv-2205.11508».vicregSubspaceRepr_not_localMin_counterexample`: genuine-carrier
  counterexamples witnessing the positive-part eigenvalue threshold and saddle-point escape from
  non-top eigenvector selections.
* `Papers.«arxiv-2205.11508».vicregSpectralMatrix_mulVec_iff_vicregSparseAugMatrix`,
  `Papers.«arxiv-2205.11508».vicregSparseAugMatrix_mulVec_zero_inl_iff`: spectral equivalence
  with the sparse `(N + 1) × (N + 1)` Hubbard–Stratonovich augmented matrix.

## Source correspondence

* `content/vicreg.tex` (`\label{sec:vicreg_general}`, `\label{eq:VICReg_trace}`,
  `\label{eq:VICReg_optimal}`, `\label{thm:VICReg_optimal}`, `\label{eq:sparse_J}`).
* `content/proof.tex` (`\label{proof:var_cov}`, `\label{proof:invariance_trace}`,
  `\label{proof:not_unique}`, `\label{proof:VICReg_optimal}`).

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for documented notes on negative
eigenvalues of `vicregSpectralMatrix` and saddle points among non-top `K`-subset eigenvector
selections.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Internal Frobenius, Trace, and Sum Helpers -/

private theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem frobenius_sub_symm_sq {n : Type*} [Fintype n] {S A : Matrix n n ℝ}
    (hS : S.IsSymm) (hA : A.IsSymm) :
    ‖S - A‖ ^ 2 - ‖A‖ ^ 2 = (S * S).trace - 2 * (A * S).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    Matrix.transpose_sub, hS.eq, hA.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm S A]; ring

/-- Trace of `Zᵀ * M * Z` expanded as a sum of column quadratic forms. -/
theorem trace_transpose_mul_mul_self {N K : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    (Zᵀ * M * Z).trace = ∑ k : Fin K, dotProduct (fun i ↦ Z i k) (M *ᵥ fun i ↦ Z i k) := by
  rw [Matrix.trace]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem frobenius_norm_sq_mul_orthogonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖A * Q‖ ^ 2 = ‖A‖ ^ 2 := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc Qᵀ, Matrix.trace_mul_comm Qᵀ, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ Q, hQQt, Matrix.mul_one]

private theorem frobenius_norm_sq_orthogonal_mul {m n : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Q * A‖ ^ 2 = ‖A‖ ^ 2 := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQtQ, Matrix.one_mul]

private theorem frobenius_norm_sq_conj_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Q * A * Qᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := (Matrix.mem_orthogonalGroup_iff _ _).mpr
    (by simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ)
  rw [frobenius_norm_sq_mul_orthogonal _ hQt, frobenius_norm_sq_orthogonal_mul hQ]

/-- Sum over `i : Fin M` with `(i : ℕ) < K` rewritten as a sum over `Fin K`. -/
theorem sum_filter_lt_eq_sum_castLE {M K : ℕ} (hK : K ≤ M) (f : Fin M → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < K), f i =
      ∑ k : Fin K, f (Fin.castLE hK k) :=
  Finset.sum_bij (fun (i : Fin M) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin K))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ ↦ ⟨Fin.castLE hK k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
    fun _ _ ↦ rfl

private theorem isSymmetric_eigenvalues_cast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n₁ n₂ : ℕ} (hn₁ : Module.finrank ℝ E = n₁) (hn₂ : Module.finrank ℝ E = n₂) (i : Fin n₁) :
    hT.eigenvalues hn₁ i = hT.eigenvalues hn₂ (Fin.cast (hn₁.symm.trans hn₂) i) := by
  subst hn₁; subst hn₂; rfl

/-! ### 1. Singular-Value Variance and Covariance Bound -/

private theorem fullSVD_sigmaMatrix_transpose_mul_self {N K : ℕ} (D : Matrix.FullSVD N K) :
    D.sigmaMatrixᵀ * D.sigmaMatrix =
      Matrix.diagonal (fun k : Fin K ↦ if h : k.1 < min N K then D.s ⟨k.1, h⟩ ^ 2 else 0) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; split_ifs with hmin
    · rw [Finset.sum_eq_single ⟨i.1, (Nat.lt_min.mp hmin).1⟩]
      · simp [sq]
      · intro m _ hm; have hne : m.1 ≠ i.1 := fun heq ↦ hm (Fin.ext heq); simp [hne]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : m.1 ≠ i.1 := fun heq ↦ hmin (Nat.lt_min.mpr ⟨heq ▸ m.2, i.2⟩); simp [hne]
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with hmi hmj
    · exact absurd (Fin.ext (hmi.symm.trans hmj)) hij
    all_goals ring

/-- Squared Frobenius distance from `Zᵀ * Z` to the identity matrix in terms of the squared
singular values of a full SVD of `Z`. -/
theorem frobenius_gram_sub_one_sq_eq_sum_singularValues {N K : ℕ}
    (Z : Matrix (Fin N) (Fin K) ℝ) {D : Matrix.FullSVD N K} (hD : D.IsFullSVD Z) :
    ‖Zᵀ * Z - 1‖ ^ 2 =
      ∑ k : Fin K, ((if h : k.1 < min N K then D.s ⟨k.1, h⟩ ^ 2 else 0) - 1) ^ 2 := by
  rcases (Matrix.FullSVD.isFullSVD_iff D Z).mp hD with ⟨hU, hV, _, _, hZ⟩
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hU
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hV
  have hsub : Zᵀ * Z - 1 = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix - 1) * D.Vᵀ := by
    rw [hZ, Matrix.FullSVD.eval_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVVt]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    congr 2; rw [← Matrix.mul_assoc D.Uᵀ, hUtU, Matrix.one_mul]
  rw [hsub, frobenius_norm_sq_conj_orthogonal hV, fullSVD_sigmaMatrix_transpose_mul_self,
    frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro habs; exact absurd (Finset.mem_univ k) habs

/-- Infimum of `‖Zᵀ * Z - diagonal u‖ ^ 2` over `u ≥ 1` is bounded above by `‖Zᵀ * Z - 1‖ ^ 2`. -/
theorem csInf_frobenius_gram_sub_diagonal_le_frobenius_gram_sub_one {N K : ℕ}
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    sInf {r : ℝ | ∃ u : Fin K → ℝ, (∀ k, 1 ≤ u k) ∧ r = ‖Zᵀ * Z - Matrix.diagonal u‖ ^ 2} ≤
      ‖Zᵀ * Z - 1‖ ^ 2 := by
  refine csInf_le ⟨0, fun r ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩
    ⟨fun _ ↦ 1, fun _ ↦ le_rfl, by simp [Matrix.diagonal_one]⟩

/-- Singular-value upper bound for the infimum over `u ≥ 1` of `‖Zᵀ * Z - diagonal u‖ ^ 2`. -/
theorem csInf_frobenius_gram_sub_diagonal_le_sum_singularValues {N K : ℕ}
    (Z : Matrix (Fin N) (Fin K) ℝ) {D : Matrix.FullSVD N K} (hD : D.IsFullSVD Z) :
    sInf {r : ℝ | ∃ u : Fin K → ℝ, (∀ k, 1 ≤ u k) ∧ r = ‖Zᵀ * Z - Matrix.diagonal u‖ ^ 2} ≤
      ∑ k : Fin K, ((if h : k.1 < min N K then D.s ⟨k.1, h⟩ ^ 2 else 0) - 1) ^ 2 := by
  rw [← frobenius_gram_sub_one_sq_eq_sum_singularValues Z hD]
  exact csInf_frobenius_gram_sub_diagonal_le_frobenius_gram_sub_one Z

/-! ### 2. Invariance Equals Dirichlet Energy and Graph Laplacian Positivity -/

/-- For any symmetric relation matrix `G`, the unscaled pairwise squared-distance invariance sum
equals twice the Dirichlet energy `Tr(Zᵀ L Z)`. -/
theorem vicregInvRaw_eq_two_mul_trace_graphLaplacian {N K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregInvRaw G Z = 2 * (Zᵀ * graphLaplacian G * Z).trace := by
  have hcol : ∀ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, G i j * (Z i k - Z j k) ^ 2 =
      2 * dotProduct (fun i ↦ Z i k) (graphLaplacian G *ᵥ fun i ↦ Z i k) := fun k ↦ by
    have hdeg1 : ∑ i : Fin N, ∑ j : Fin N, G i j * Z i k ^ 2 =
        ∑ i : Fin N, Z i k * (degreeMatrix G *ᵥ fun j ↦ Z j k) i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [degreeMatrix_def, Matrix.mulVec_diagonal, degreeVec_apply, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdeg2 : ∑ i : Fin N, ∑ j : Fin N, G i j * Z j k ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, G i j * Z i k ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show G i j = G j i by simpa [Matrix.transpose_apply] using congrFun (congrFun hG j) i]
    have hexp : ∑ i : Fin N, ∑ j : Fin N, G i j * (Z i k - Z j k) ^ 2 =
        (∑ i : Fin N, ∑ j : Fin N, G i j * Z i k ^ 2) +
          (∑ i : Fin N, ∑ j : Fin N, G i j * Z j k ^ 2) -
          2 * ∑ i : Fin N, Z i k * (G *ᵥ fun j ↦ Z j k) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlap : dotProduct (fun i ↦ Z i k) (graphLaplacian G *ᵥ fun i ↦ Z i k) =
        (∑ i : Fin N, Z i k * (degreeMatrix G *ᵥ fun j ↦ Z j k) i) -
          ∑ i : Fin N, Z i k * (G *ᵥ fun j ↦ Z j k) i := by
      simp only [graphLaplacian_def, Matrix.sub_mulVec, dotProduct, Pi.sub_apply, mul_sub,
        Finset.sum_sub_distrib]
    rw [hexp, hdeg2, hdeg1, hlap]; ring
  rw [vicregInvRaw_def, trace_transpose_mul_mul_self, Finset.mul_sum]
  calc ∑ i : Fin N, ∑ j : Fin N, G i j * pairwiseSqDistMatrix Z i j
      = ∑ i : Fin N, ∑ k : Fin K, ∑ j : Fin N, G i j * (Z i k - Z j k) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp_rw [pairwiseSqDistMatrix_apply, Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, G i j * (Z i k - Z j k) ^ 2 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ ↦ hcol k

/-- Normalized VICReg invariance loss expressed via the Dirichlet trace `Tr(Zᵀ L Z)`. -/
theorem vicregInvLoss_eq_two_div_mul_trace_graphLaplacian {N K : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregInvLoss G Z = (2 / (N : ℝ)) * (Zᵀ * graphLaplacian G * Z).trace := by
  rw [vicregInvLoss_def, vicregInvRaw_eq_two_mul_trace_graphLaplacian hG]; ring

/-- Multiplying `Z` on the left by `centeringMatrix N` preserves `vicregInvLoss G Z` for
symmetric `G`. -/
theorem vicregInvLoss_centeringMatrix_mul' {N K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregInvLoss G (centeringMatrix N * Z) = vicregInvLoss G Z := by
  rw [vicregInvLoss_eq_two_div_mul_trace_graphLaplacian hG,
    vicregInvLoss_eq_two_div_mul_trace_graphLaplacian hG]
  have hMLM : centeringMatrix N * graphLaplacian G * centeringMatrix N = graphLaplacian G := by
    rw [centeringMatrix_mul_graphLaplacian hG, graphLaplacian_mul_centeringMatrix]
  rw [show (centeringMatrix N * Z)ᵀ * graphLaplacian G * (centeringMatrix N * Z) =
    Zᵀ * (centeringMatrix N * graphLaplacian G * centeringMatrix N) * Z by
      simp [Matrix.transpose_mul, Matrix.mul_assoc], hMLM]

/-- Quadratic form of the graph Laplacian on a single vector `x : Fin N → ℝ`. -/
theorem dotProduct_mulVec_graphLaplacian {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (x : Fin N → ℝ) :
    dotProduct x (graphLaplacian G *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, G i j * (x i - x j) ^ 2 := by
  let Z : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
  have hraw := vicregInvRaw_eq_two_mul_trace_graphLaplacian hG Z
  rw [trace_transpose_mul_mul_self, Fin.sum_univ_one] at hraw
  have h1 : vicregInvRaw G Z = ∑ i : Fin N, ∑ j : Fin N, G i j * (x i - x j) ^ 2 := by
    simp [vicregInvRaw_def, Z]
  rw [h1, show (fun i ↦ Z i 0) = x from rfl] at hraw; linarith

/-- For any symmetric nonnegative weight matrix `G`, `graphLaplacian G` is positive
semidefinite. -/
theorem graphLaplacian_posSemidef {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hGnn : ∀ i j, 0 ≤ G i j) : (graphLaplacian G).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (graphLaplacian_isSymm hG), fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct_mulVec_graphLaplacian hG]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hGnn i j) (sq_nonneg _))

/-! ### 3. Row-Shift and Right-Orthogonal Invariance -/

/-- Adding a constant row shift leaves all pairwise squared Euclidean distances unchanged. -/
theorem pairwiseSqDistMatrix_add_rowConstMatrix {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ)
    (b : Fin K → ℝ) : pairwiseSqDistMatrix (Z + rowConstMatrix N b) = pairwiseSqDistMatrix Z := by
  ext i j; simp only [pairwiseSqDistMatrix_apply, Matrix.add_apply, rowConstMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Adding a constant row shift leaves `vicregInvRaw` unchanged. -/
theorem vicregInvRaw_add_rowConstMatrix {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (b : Fin K → ℝ) :
    vicregInvRaw G (Z + rowConstMatrix N b) = vicregInvRaw G Z := by
  rw [vicregInvRaw_def, vicregInvRaw_def, pairwiseSqDistMatrix_add_rowConstMatrix]

/-- Adding a constant row shift leaves `vicregInvLoss` unchanged. -/
theorem vicregInvLoss_add_rowConstMatrix {N K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (b : Fin K → ℝ) :
    vicregInvLoss G (Z + rowConstMatrix N b) = vicregInvLoss G Z := by
  rw [vicregInvLoss_def, vicregInvLoss_def, vicregInvRaw_add_rowConstMatrix]

/-- Adding a constant row shift leaves the hinge-variance VICReg objective unchanged. -/
theorem vicregHingeLoss_add_rowConstMatrix {N K : ℕ} (hN : 0 < N) (α β γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) (b : Fin K → ℝ) :
    vicregHingeLoss α β γ G (Z + rowConstMatrix N b) = vicregHingeLoss α β γ G Z := by
  rw [vicregHingeLoss_def, vicregHingeLoss_def, vicregVarHinge_def, vicregVarHinge_def,
    vicregCovLoss_def, vicregCovLoss_def, empiricalCov_add_rowConstMatrix hN,
    vicregInvLoss_add_rowConstMatrix]

/-- Adding a constant row shift leaves the quadratic-variance VICReg objective unchanged. -/
theorem vicregQuadLoss_add_rowConstMatrix {N K : ℕ} (hN : 0 < N) (α β γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) (b : Fin K → ℝ) :
    vicregQuadLoss α β γ G (Z + rowConstMatrix N b) = vicregQuadLoss α β γ G Z := by
  rw [vicregQuadLoss_def, vicregQuadLoss_def, vicregVarSq_def, vicregVarSq_def,
    vicregCovLoss_def, vicregCovLoss_def, empiricalCov_add_rowConstMatrix hN,
    vicregInvLoss_add_rowConstMatrix]

/-- The sum of the quadratic variance and off-diagonal covariance penalties equals
`‖empiricalCov Z - 1‖ ^ 2`. -/
theorem vicregVarSq_add_vicregCovLoss_eq_frobenius {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregVarSq Z + vicregCovLoss Z = ‖empiricalCov Z - 1‖ ^ 2 := by
  rw [vicregVarSq_def, vicregCovLoss_def, frobenius_norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (empiricalCov Z - 1) k j ^ 2)
    (Finset.mem_univ k)]
  congr 1
  · simp only [Matrix.sub_apply, Matrix.one_apply_eq]; ring
  · exact Finset.sum_congr rfl fun j hj ↦ by
      simp [Matrix.sub_apply, Matrix.one_apply_ne (Finset.mem_erase.mp hj).1.symm]

/-- When `α = β`, `vicregQuadLoss` equals
`α * ‖empiricalCov Z - 1‖ ^ 2 + γ * vicregInvLoss G Z`. -/
theorem vicregQuadLoss_eq_frobenius_add_invLoss {N K : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregQuadLoss α α γ G Z = α * ‖empiricalCov Z - 1‖ ^ 2 + γ * vicregInvLoss G Z := by
  rw [vicregQuadLoss_def, ← mul_add, vicregVarSq_add_vicregCovLoss_eq_frobenius]

private theorem pairwiseSqDistMatrix_mul_orthogonal {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ)
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin K) ℝ) :
    pairwiseSqDistMatrix (Z * Q) = pairwiseSqDistMatrix Z := by
  ext i j; let d : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ k ↦ Z i k - Z j k
  have hd : pairwiseSqDistMatrix Z i j = ‖d‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one]; simp [d]
  have hdQ : pairwiseSqDistMatrix (Z * Q) i j = ‖d * Q‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one]
    simp only [pairwiseSqDistMatrix_apply, d, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hd, hdQ, frobenius_norm_sq_mul_orthogonal d hQ]

/-- When `α = β`, `vicregQuadLoss` is invariant under right-multiplication by any orthogonal
`K × K` matrix. -/
theorem vicregQuadLoss_mul_orthogonal {N K : ℕ} (α γ : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin K) ℝ) :
    vicregQuadLoss α α γ G (Z * Q) = vicregQuadLoss α α γ G Z := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hQ
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin K) ℝ :=
    (Matrix.mem_orthogonalGroup_iff _ _).mpr
      (by simpa only [Matrix.transpose_transpose] using hQtQ)
  have hcov : empiricalCov (Z * Q) - 1 = Qᵀ * (empiricalCov Z - 1) * Q := by
    rw [empiricalCov_def, empiricalCov_def, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hQtQ]; congr 1; simp [Matrix.mul_assoc]
  rw [vicregQuadLoss_eq_frobenius_add_invLoss, vicregQuadLoss_eq_frobenius_add_invLoss, hcov,
    show ‖Qᵀ * (empiricalCov Z - 1) * Q‖ ^ 2 = ‖empiricalCov Z - 1‖ ^ 2 by
      simpa only [Matrix.transpose_transpose] using
        frobenius_norm_sq_conj_orthogonal hQt (empiricalCov Z - 1),
    vicregInvLoss_def, vicregInvLoss_def, vicregInvRaw_def, vicregInvRaw_def,
    pairwiseSqDistMatrix_mul_orthogonal Z hQ]

/-! ### 4. Closed-Form Optimal Representation for VICReg -/

/-- Left-multiplying `vicregSpectralMatrix` by `centeringMatrix N` leaves it invariant. -/
theorem centeringMatrix_mul_vicregSpectralMatrix {N : ℕ} (hN : 0 < N) (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) :
    centeringMatrix N * vicregSpectralMatrix α γ G = vicregSpectralMatrix α γ G := by
  rw [vicregSpectralMatrix_def, Matrix.mul_sub, centeringMatrix_mul_self hN, Matrix.mul_smul,
    centeringMatrix_mul_graphLaplacian hG]

/-- Right-multiplying `vicregSpectralMatrix` by `centeringMatrix N` leaves it invariant. -/
theorem vicregSpectralMatrix_mul_centeringMatrix {N : ℕ} (hN : 0 < N) (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) :
    vicregSpectralMatrix α γ G * centeringMatrix N = vicregSpectralMatrix α γ G := by
  rw [vicregSpectralMatrix_def, Matrix.sub_mul, centeringMatrix_mul_self hN, Matrix.smul_mul,
    graphLaplacian_mul_centeringMatrix]

/-- Every eigenvector of `vicregSpectralMatrix α γ G` with nonzero eigenvalue has zero mean. -/
theorem vicregSpectralMatrix_eigenvector_centered {N : ℕ} (hN : 0 < N) (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {v : Fin N → ℝ} {μ : ℝ}
    (hv : vicregSpectralMatrix α γ G *ᵥ v = μ • v) (hμ : μ ≠ 0) : ∑ i : Fin N, v i = 0 := by
  have hones : onesMatrix N * vicregSpectralMatrix α γ G = 0 := by
    rw [← centeringMatrix_mul_vicregSpectralMatrix hN α γ hG, ← Matrix.mul_assoc,
      onesMatrix_mul_centeringMatrix hN, Matrix.zero_mul]
  have h0 : ((onesMatrix N * vicregSpectralMatrix α γ G) *ᵥ v) ⟨0, hN⟩ = 0 := by
    rw [hones, Matrix.zero_mulVec, Pi.zero_apply]
  rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, Pi.smul_apply,
    show (onesMatrix N *ᵥ v) ⟨0, hN⟩ = ∑ i : Fin N, v i by simp [Matrix.mulVec, dotProduct],
    smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left hμ

/-- Exact Frobenius-norm completion of the square for `vicregQuadLoss` at `α = β`. -/
theorem vicregQuadLoss_eq_frobenius_completion {N K : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≠ 0)
    (γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (Z : Matrix (Fin N) (Fin K) ℝ) :
    let Ztilde : Matrix (Fin N) (Fin K) ℝ := ((N : ℝ).sqrt)⁻¹ • (centeringMatrix N * Z)
    let A : Matrix (Fin N) (Fin N) ℝ := vicregSpectralMatrix α γ G
    vicregQuadLoss α α γ G Z = α * (‖Ztilde * Ztildeᵀ - A‖ ^ 2 - ‖A‖ ^ 2 + (K : ℝ)) := by
  intro Ztilde A; have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsq : ((N : ℝ).sqrt)⁻¹ * ((N : ℝ).sqrt)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  have hcov : empiricalCov Z = Ztildeᵀ * Ztilde := by
    simp only [Ztilde, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    exact empiricalCov_eq_centered_gram hN Z
  let S : Matrix (Fin N) (Fin N) ℝ := Ztilde * Ztildeᵀ
  have hSt : S.IsSymm := by simp [Matrix.IsSymm, S, Matrix.transpose_mul]
  have hMS : centeringMatrix N * S = S := by
    simp only [S, Ztilde, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc (centeringMatrix N), ← Matrix.mul_assoc (centeringMatrix N),
      centeringMatrix_mul_self hN]
  have hnorm1 : ‖empiricalCov Z - 1‖ ^ 2 =
      (S * S).trace - 2 * (centeringMatrix N * S).trace + (K : ℝ) := by
    have hZsym : (Ztildeᵀ * Ztilde).IsSymm := by simp [Matrix.IsSymm, Matrix.transpose_mul]
    have hsub := frobenius_sub_symm_sq hZsym (Matrix.transpose_one : (1 : Matrix _ _ ℝ).IsSymm)
    have h1sq : ‖(1 : Matrix (Fin K) (Fin K) ℝ)‖ ^ 2 = (K : ℝ) := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul]; simp [Matrix.trace_one]
    have htr2 : ((Ztildeᵀ * Ztilde) * (Ztildeᵀ * Ztilde)).trace = (S * S).trace := by
      simp only [S]; rw [Matrix.mul_assoc Ztildeᵀ, Matrix.trace_mul_comm Ztildeᵀ,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have htr3 : (1 * (Ztildeᵀ * Ztilde)).trace = (centeringMatrix N * S).trace := by
      rw [Matrix.one_mul, hMS, Matrix.trace_mul_comm]
    rw [hcov]; linarith
  have hinv : γ * vicregInvLoss G Z = 2 * α * (((γ / α) • graphLaplacian G) * S).trace := by
    rw [← vicregInvLoss_centeringMatrix_mul' hG Z,
      vicregInvLoss_eq_two_div_mul_trace_graphLaplacian hG]
    have hL : (centeringMatrix N * Z)ᵀ * graphLaplacian G * (centeringMatrix N * Z) =
        (N : ℝ) • (Ztildeᵀ * graphLaplacian G * Ztilde) := by
      simp only [Ztilde, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
      rw [mul_inv_cancel₀ hNr, one_smul]
    have htrL : (Ztildeᵀ * graphLaplacian G * Ztilde).trace = (graphLaplacian G * S).trace := by
      simp only [S]
      rw [Matrix.mul_assoc Ztildeᵀ, Matrix.trace_mul_comm Ztildeᵀ, ← Matrix.mul_assoc]
    rw [hL, Matrix.trace_smul, smul_eq_mul, htrL, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    field_simp [hNr, hα]
  rw [vicregQuadLoss_eq_frobenius_add_invLoss, hnorm1, hinv]
  change _ = α * (‖S - A‖ ^ 2 - ‖A‖ ^ 2 + (K : ℝ))
  rw [frobenius_sub_symm_sq hSt (vicregSpectralMatrix_isSymm α γ hG),
    show (A * S).trace =
        (centeringMatrix N * S).trace - (((γ / α) • graphLaplacian G) * S).trace by
      simp only [A, vicregSpectralMatrix_def, Matrix.sub_mul, Matrix.trace_sub]]; ring

/-- Descending eigenvalues `λ_0 ≥ λ_1 ≥ … ≥ λ_{N-1}` of `vicregSpectralMatrix α γ G`. -/
noncomputable def vicregEigenvalues {N : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) : Fin N → ℝ :=
  LinearMap.IsSymmetric.eigenvalues
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (vicregSpectralMatrix_isSymm α γ hG)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N))

theorem vicregEigenvalues_def {N : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) :
    vicregEigenvalues α γ hG = LinearMap.IsSymmetric.eigenvalues
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr (vicregSpectralMatrix_isSymm α γ hG)))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) := by rfl

/-- `vicregEigenvalues` agrees with `Matrix.IsHermitian.eigenvalues₀` cast along `card_fin`. -/
theorem vicregEigenvalues_eq_eigenvalues₀ {N : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (i : Fin N) :
    vicregEigenvalues α γ hG i =
      (Matrix.isHermitian_iff_isSymm.mpr (vicregSpectralMatrix_isSymm α γ hG)).eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm i) := isSymmetric_eigenvalues_cast _ _ _ i

/-- `vicregEigenvalues` is sorted in descending (`Antitone`) order. -/
theorem vicregEigenvalues_antitone {N : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) : Antitone (vicregEigenvalues α γ hG) := by
  rw [vicregEigenvalues_def]; exact LinearMap.IsSymmetric.eigenvalues_antitone _ _

/-- Orthonormal basis of eigenvectors of `vicregSpectralMatrix α γ G` ordered to match
`vicregEigenvalues α γ hG`. -/
noncomputable def vicregEigenvectorBasis {N : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
  LinearMap.IsSymmetric.eigenvectorBasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (vicregSpectralMatrix_isSymm α γ hG)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N))

theorem vicregEigenvectorBasis_def {N : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) : vicregEigenvectorBasis α γ hG = LinearMap.IsSymmetric.eigenvectorBasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr (vicregSpectralMatrix_isSymm α γ hG)))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) := by rfl

/-- Matrix-vector eigenvalue equation for `vicregEigenvectorBasis`. -/
theorem vicregSpectralMatrix_mulVec_eigenvectorBasis {N : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (i : Fin N) :
    vicregSpectralMatrix α γ G *ᵥ (vicregEigenvectorBasis α γ hG i).ofLp =
      vicregEigenvalues α γ hG i • (vicregEigenvectorBasis α γ hG i).ofLp :=
  congrArg WithLp.ofLp ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr
      (vicregSpectralMatrix_isSymm α γ hG))).apply_eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i)

private theorem vicregEigenvectorBasis_dotProduct {N : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (i j : Fin N) :
    dotProduct (vicregEigenvectorBasis α γ hG i).ofLp
      (vicregEigenvectorBasis α γ hG j).ofLp = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (vicregEigenvectorBasis α γ hG).orthonormal i j
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h

/-- Candidate `N × K` VICReg representation obtained by selecting `K`-out-of-`N` eigenpairs via
an injection `emb : Fin K ↪ Fin N` and scaling by
$\sqrt{N \max(0, \lambda_{\mathrm{emb}(k)})}$. -/
noncomputable def vicregSubspaceRepr {N K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (emb : Fin K ↪ Fin N) : Matrix (Fin N) (Fin K) ℝ :=
  Matrix.of fun i k ↦ Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb k))) *
    (vicregEigenvectorBasis α γ hG (emb k)).ofLp i

theorem vicregSubspaceRepr_def {N K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (emb : Fin K ↪ Fin N) : vicregSubspaceRepr α γ hG emb = Matrix.of fun i k ↦
      Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb k))) *
        (vicregEigenvectorBasis α γ hG (emb k)).ofLp i := by rfl

@[simp] theorem vicregSubspaceRepr_apply {N K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (emb : Fin K ↪ Fin N) (i : Fin N) (k : Fin K) :
    vicregSubspaceRepr α γ hG emb i k =
      Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb k))) *
        (vicregEigenvectorBasis α γ hG (emb k)).ofLp i := by rfl

/-- Closed-form global optimal `N × K` VICReg representation formed from the top `K` eigenpairs of
`vicregSpectralMatrix α γ G` with positive-part eigenvalue thresholding. -/
noncomputable def vicregOptimalRepr {N K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hK : K ≤ N) : Matrix (Fin N) (Fin K) ℝ :=
  vicregSubspaceRepr α γ hG (Fin.castLEEmb hK)

theorem vicregOptimalRepr_def {N K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hK : K ≤ N) :
    vicregOptimalRepr α γ hG hK = vicregSubspaceRepr α γ hG (Fin.castLEEmb hK) := by rfl

@[simp] theorem vicregOptimalRepr_apply {N K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hK : K ≤ N) (i : Fin N) (k : Fin K) :
    vicregOptimalRepr α γ hG hK i k =
      Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (Fin.castLE hK k))) *
        (vicregEigenvectorBasis α γ hG (Fin.castLE hK k)).ofLp i := by rfl

/-- Every `K`-subset representation `vicregSubspaceRepr` is column-centered when `0 < N`. -/
theorem isColumnCentered_vicregSubspaceRepr {N K : ℕ} (hN : 0 < N) (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (emb : Fin K ↪ Fin N) :
    IsColumnCentered (vicregSubspaceRepr α γ hG emb) := by
  rw [isColumnCentered_iff]; intro k; simp only [vicregSubspaceRepr_apply, ← Finset.mul_sum]
  by_cases hpos : 0 < vicregEigenvalues α γ hG (emb k)
  · rw [vicregSpectralMatrix_eigenvector_centered hN α γ hG
      (vicregSpectralMatrix_mulVec_eigenvectorBasis α γ hG (emb k)) hpos.ne', mul_zero]
  · push Not at hpos; rw [max_eq_left hpos, mul_zero, Real.sqrt_zero, zero_mul]

/-- The optimal representation `vicregOptimalRepr` is column-centered when `0 < N`. -/
theorem isColumnCentered_vicregOptimalRepr {N K : ℕ} (hN : 0 < N) (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hK : K ≤ N) :
    IsColumnCentered (vicregOptimalRepr α γ hG hK) :=
  isColumnCentered_vicregSubspaceRepr hN α γ hG (Fin.castLEEmb hK)

private theorem vicregSubspaceRepr_gram {N K : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (emb : Fin K ↪ Fin N) :
    (vicregSubspaceRepr α γ hG emb)ᵀ * vicregSubspaceRepr α γ hG emb =
      Matrix.diagonal fun k ↦ (N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb k)) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vicregSubspaceRepr_apply,
    Matrix.diagonal_apply]
  have hsum : ∑ i : Fin N,
      Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb j))) *
        (vicregEigenvectorBasis α γ hG (emb j)).ofLp i *
        (Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb k))) *
          (vicregEigenvectorBasis α γ hG (emb k)).ofLp i) =
      Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb j))) *
        Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb k))) *
        dotProduct (vicregEigenvectorBasis α γ hG (emb j)).ofLp
          (vicregEigenvectorBasis α γ hG (emb k)).ofLp := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, vicregEigenvectorBasis_dotProduct]; simp only [emb.injective.eq_iff]
  split_ifs with hjk
  · subst hjk; rw [mul_one, Real.mul_self_sqrt (by positivity)]
  · ring

private theorem spectralMatrix_mul_vicregSubspaceRepr {N K : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (emb : Fin K ↪ Fin N) :
    vicregSpectralMatrix α γ G * vicregSubspaceRepr α γ hG emb =
      vicregSubspaceRepr α γ hG emb *
        Matrix.diagonal (fun k ↦ vicregEigenvalues α γ hG (emb k)) := by
  ext i k; rw [Matrix.mul_diagonal]
  have hcol := congrFun (vicregSpectralMatrix_mulVec_eigenvectorBasis α γ hG (emb k)) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
  simp only [Matrix.mul_apply, vicregSubspaceRepr_apply]
  calc ∑ j : Fin N, vicregSpectralMatrix α γ G i j *
        (Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb k))) *
          (vicregEigenvectorBasis α γ hG (emb k)).ofLp j)
      = Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (emb k))) *
          ∑ j : Fin N, vicregSpectralMatrix α γ G i j *
            (vicregEigenvectorBasis α γ hG (emb k)).ofLp j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [hcol]; ring

/-- Exact quadratic VICReg loss achieved by any `K`-out-of-`N` eigenpair selection `emb`. -/
theorem vicregQuadLoss_vicregSubspaceRepr {N K : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (emb : Fin K ↪ Fin N) :
    vicregQuadLoss α α γ G (vicregSubspaceRepr α γ hG emb) =
      α * ((K : ℝ) - ∑ k : Fin K, max 0 (vicregEigenvalues α γ hG (emb k)) ^ 2) := by
  let Z := vicregSubspaceRepr α γ hG emb
  let A := vicregSpectralMatrix α γ G
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcent : centeringMatrix N * Z = Z :=
    centeringMatrix_mul_eq_self_of_isColumnCentered
      (isColumnCentered_vicregSubspaceRepr hN α γ hG emb)
  let Ztilde : Matrix (Fin N) (Fin K) ℝ := ((N : ℝ).sqrt)⁻¹ • (centeringMatrix N * Z)
  have hZtZ : Ztildeᵀ * Ztilde =
      Matrix.diagonal fun k ↦ max 0 (vicregEigenvalues α γ hG (emb k)) := by
    simp only [Ztilde, hcent, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsq : ((N : ℝ).sqrt)⁻¹ * ((N : ℝ).sqrt)⁻¹ = (N : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    rw [hsq, vicregSubspaceRepr_gram]
    ext j k; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hjk
    · rw [← mul_assoc, inv_mul_cancel₀ hNr, one_mul]
    · simp
  let S : Matrix (Fin N) (Fin N) ℝ := Ztilde * Ztildeᵀ
  have hSS : (S * S).trace = ∑ k : Fin K, max 0 (vicregEigenvalues α γ hG (emb k)) ^ 2 := by
    have htr : (S * S).trace = ((Ztildeᵀ * Ztilde) * (Ztildeᵀ * Ztilde)).trace := by
      simp only [S]; rw [Matrix.mul_assoc Ztilde, Matrix.trace_mul_comm Ztilde,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [htr, hZtZ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hAS : (A * S).trace = ∑ k : Fin K, max 0 (vicregEigenvalues α γ hG (emb k)) ^ 2 := by
    have hAZt : A * Ztilde =
        Ztilde * Matrix.diagonal (fun k ↦ vicregEigenvalues α γ hG (emb k)) := by
      simp only [Ztilde, hcent, Matrix.mul_smul, Matrix.smul_mul, A, Z,
        spectralMatrix_mul_vicregSubspaceRepr]
    calc (A * S).trace = (Ztildeᵀ * (A * Ztilde)).trace := by
          simp only [S]; rw [← Matrix.mul_assoc A, Matrix.trace_mul_comm (A * Ztilde)]
      _ = ((Ztildeᵀ * Ztilde) *
            Matrix.diagonal (fun k ↦ vicregEigenvalues α γ hG (emb k))).trace := by
          rw [hAZt, Matrix.mul_assoc]
      _ = ∑ k : Fin K, max 0 (vicregEigenvalues α γ hG (emb k)) ^ 2 := by
          rw [hZtZ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rcases le_total (vicregEigenvalues α γ hG (emb k)) 0 with hle | hge
          · simp [max_eq_left hle]
          · simp [max_eq_right hge, sq]
  have hcomp := vicregQuadLoss_eq_frobenius_completion hN hα γ hG Z
  dsimp only at hcomp; rw [hcomp]
  have hSt : S.IsSymm := by simp [Matrix.IsSymm, S, Matrix.transpose_mul]
  change α * (‖S - A‖ ^ 2 - ‖A‖ ^ 2 + (K : ℝ)) = _
  rw [frobenius_sub_symm_sq hSt (vicregSpectralMatrix_isSymm α γ hG), hSS, hAS]; ring

/-- First-order matrix stationarity equation satisfied by every `K`-out-of-`N` representation
`vicregSubspaceRepr α γ hG emb`. -/
theorem vicregSubspaceRepr_stationary_eq {N K : ℕ} (hN : 0 < N) (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (emb : Fin K ↪ Fin N) :
    let Z := vicregSubspaceRepr α γ hG emb
    (N : ℝ)⁻¹ • (centeringMatrix N * Z * Zᵀ * centeringMatrix N * Z) =
      vicregSpectralMatrix α γ G * Z := by
  intro Z
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcent := centeringMatrix_mul_eq_self_of_isColumnCentered
    (isColumnCentered_vicregSubspaceRepr hN α γ hG emb)
  have hcentT : Zᵀ * centeringMatrix N = Zᵀ := by
    rw [← centeringMatrix_transpose N, ← Matrix.transpose_mul, hcent]
  rw [hcent, Matrix.mul_assoc Z Zᵀ, hcentT, Matrix.mul_assoc Z, vicregSubspaceRepr_gram,
    spectralMatrix_mul_vicregSubspaceRepr]
  ext i k; rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.mul_diagonal]
  simp only [Z, vicregSubspaceRepr_apply, smul_eq_mul]
  rcases le_total (vicregEigenvalues α γ hG (emb k)) 0 with hle | hge
  · simp [max_eq_left hle]
  · simp only [max_eq_right hge]; field_simp [hNr]

/-- Every `K`-out-of-`N` representation `vicregSubspaceRepr` has zero directional derivative of
`vicregQuadLoss` along every perturbation matrix `Δ`. -/
theorem vicregSubspaceRepr_hasDerivAt_zero {N K : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (emb : Fin K ↪ Fin N)
    (Δ : Matrix (Fin N) (Fin K) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ vicregQuadLoss α α γ G (vicregSubspaceRepr α γ hG emb + t • Δ)) 0 0 := by
  let Z := vicregSubspaceRepr α γ hG emb
  let A := vicregSpectralMatrix α γ G
  have hMZ : centeringMatrix N * Z = Z :=
    centeringMatrix_mul_eq_self_of_isColumnCentered
      (isColumnCentered_vicregSubspaceRepr hN α γ hG emb)
  let MΔ := centeringMatrix N * Δ
  let C0 := Z * Zᵀ; let C1 := Z * MΔᵀ + MΔ * Zᵀ; let C2 := MΔ * MΔᵀ
  have hsq : ((N : ℝ).sqrt)⁻¹ * ((N : ℝ).sqrt)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  have hc1 : (N : ℝ)⁻¹ ^ 2 * ((C0 * C1).trace + (C1 * C0).trace) -
      2 * (N : ℝ)⁻¹ * (A * C1).trace = 0 := by
    have hstat := vicregSubspaceRepr_stationary_eq hN α γ hG emb
    dsimp only at hstat
    have hMZT : Zᵀ * centeringMatrix N = Zᵀ := by
      rw [← centeringMatrix_transpose N, ← Matrix.transpose_mul, hMZ]
    have hstat' : (N : ℝ)⁻¹ • (C0 * Z) = A * Z := by
      rw [hMZ, Matrix.mul_assoc Z Zᵀ, hMZT] at hstat; exact hstat
    have hC0t : C0ᵀ = C0 := by simp [C0, Matrix.transpose_mul]
    have hAt : Aᵀ = A := vicregSpectralMatrix_isSymm α γ hG
    have h1 : (C0 * (MΔ * Zᵀ)).trace = (C0 * (Z * MΔᵀ)).trace := by
      rw [← Matrix.trace_transpose (C0 * (MΔ * Zᵀ)), Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hC0t, Matrix.trace_mul_comm _ C0]
    have h2 : (A * (MΔ * Zᵀ)).trace = (A * (Z * MΔᵀ)).trace := by
      rw [← Matrix.trace_transpose (A * (MΔ * Zᵀ)), Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hAt, Matrix.trace_mul_comm _ A]
    have htr0 : (N : ℝ)⁻¹ * (C0 * (Z * MΔᵀ)).trace = (A * (Z * MΔᵀ)).trace := by
      rw [← Matrix.mul_assoc, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hstat',
        Matrix.mul_assoc]
    have hC1_0 : (C0 * C1).trace = 2 * (C0 * (Z * MΔᵀ)).trace := by
      simp only [C1, Matrix.mul_add, Matrix.trace_add, h1]; ring
    have hC1_A : (A * C1).trace = 2 * (A * (Z * MΔᵀ)).trace := by
      simp only [C1, Matrix.mul_add, Matrix.trace_add, h2]; ring
    rw [Matrix.trace_mul_comm C1 C0, hC1_0, hC1_A]
    linear_combination 4 * (N : ℝ)⁻¹ * htr0
  let c0 := α * ((N : ℝ)⁻¹ ^ 2 * (C0 * C0).trace - 2 * (N : ℝ)⁻¹ * (A * C0).trace + (K : ℝ))
  let c2 := α * ((N : ℝ)⁻¹ ^ 2 * ((C0 * C2).trace + (C1 * C1).trace + (C2 * C0).trace) -
    2 * (N : ℝ)⁻¹ * (A * C2).trace)
  let c3 := α * ((N : ℝ)⁻¹ ^ 2 * ((C1 * C2).trace + (C2 * C1).trace))
  let c4 := α * ((N : ℝ)⁻¹ ^ 2 * (C2 * C2).trace)
  have hfn : (fun t : ℝ ↦ vicregQuadLoss α α γ G (Z + t • Δ)) =
      fun t ↦ c0 + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 := by
    ext t
    have hcomp := vicregQuadLoss_eq_frobenius_completion hN hα γ hG (Z + t • Δ)
    dsimp only at hcomp
    let Zt := ((N : ℝ).sqrt)⁻¹ • (centeringMatrix N * (Z + t • Δ)); let St := Zt * Ztᵀ
    have hSt_eq : St = (N : ℝ)⁻¹ • C0 + ((N : ℝ)⁻¹ * t) • C1 + ((N : ℝ)⁻¹ * t ^ 2) • C2 := by
      simp only [St, Zt, Matrix.mul_add, hMZ, Matrix.mul_smul, smul_add, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul, MΔ, C0, C1, C2]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination ((Z * Zᵀ) i j + t * ((Z * MΔᵀ) i j + (MΔ * Zᵀ) i j) +
        t ^ 2 * (MΔ * MΔᵀ) i j) * hsq
    have hSts : St.IsSymm := by simp [Matrix.IsSymm, St, Matrix.transpose_mul]
    rw [hcomp]; change α * (‖St - A‖ ^ 2 - ‖A‖ ^ 2 + (K : ℝ)) = _
    rw [frobenius_sub_symm_sq hSts (vicregSpectralMatrix_isSymm α γ hG), hSt_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, c0, c2, c3, c4]
    linear_combination α * t * hc1
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ ↦ c0 + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4)
      (0 + c2 * (2 * (0 : ℝ) ^ 1) + c3 * (3 * (0 : ℝ) ^ 2) + c4 * (4 * (0 : ℝ) ^ 3)) 0 :=
    (((hasDerivAt_const 0 c0).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c2)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul c3)).add ((hasDerivAt_pow 4 (0 : ℝ)).const_mul c4)
  convert hd using 1; ring

/-- Vanishing `deriv` at `0` along every direction `Δ` at `vicregSubspaceRepr`. -/
theorem vicregSubspaceRepr_deriv_zero {N K : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (emb : Fin K ↪ Fin N)
    (Δ : Matrix (Fin N) (Fin K) ℝ) :
    deriv (fun t : ℝ ↦ vicregQuadLoss α α γ G (vicregSubspaceRepr α γ hG emb + t • Δ)) 0 = 0 :=
  (vicregSubspaceRepr_hasDerivAt_zero hN hα γ hG emb Δ).deriv

/-- Global spectral lower bound on `vicregQuadLoss α α γ G Z` for all `N × K` matrices `Z`. -/
theorem vicregQuadLoss_ge_optimal_value {N K : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hK : K ≤ N)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    α * ((K : ℝ) - ∑ k : Fin K, max 0 (vicregEigenvalues α γ hG (Fin.castLE hK k)) ^ 2) ≤
      vicregQuadLoss α α γ G Z := by
  let Ztilde : Matrix (Fin N) (Fin K) ℝ := ((N : ℝ).sqrt)⁻¹ • (centeringMatrix N * Z)
  let S : Matrix (Fin N) (Fin N) ℝ := Ztilde * Ztildeᵀ
  let A : Matrix (Fin N) (Fin N) ℝ := vicregSpectralMatrix α γ G
  have hS : S.PosSemidef := by
    have hct : Ztildeᵀᴴ = Ztilde := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    simpa only [S, hct] using Matrix.posSemidef_conjTranspose_mul_self Ztildeᵀ
  have hA : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (vicregSpectralMatrix_isSymm α γ hG)
  have hHW := hS.isHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hA
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
  have hHW' : ∑ i : Fin N, (hS.isHermitian.eigenvalues₀ (e i) - vicregEigenvalues α γ hG i) ^ 2 ≤
      ‖S - A‖ ^ 2 := by
    have hsum : ∑ i : Fin N,
        (hS.isHermitian.eigenvalues₀ (e i) - vicregEigenvalues α γ hG i) ^ 2 =
        ∑ j : Fin (Fintype.card (Fin N)),
          (hS.isHermitian.eigenvalues₀ j - hA.eigenvalues₀ j) ^ 2 := by
      simp_rw [vicregEigenvalues_eq_eigenvalues₀]
      exact Equiv.sum_comp e fun j ↦ (hS.isHermitian.eigenvalues₀ j - hA.eigenvalues₀ j) ^ 2
    rwa [hsum]
  have hnormA : ‖A‖ ^ 2 = ∑ i : Fin N, vicregEigenvalues α γ hG i ^ 2 := by
    have hAt : Aᵀ = A := vicregSpectralMatrix_isSymm α γ hG
    rw [frobenius_norm_sq_eq_trace_transpose_mul, hAt, ← sq]
    have htr := hA.trace_pow_eq_sum_eigenvalues_pow 2
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr; rw [htr]
    let f : Fin (Fintype.card (Fin N)) ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
    rw [show ∑ j : Fin N, hA.eigenvalues j ^ 2 =
      ∑ j : Fin (Fintype.card (Fin N)), hA.eigenvalues₀ j ^ 2 from
      Equiv.sum_comp f.symm fun j ↦ hA.eigenvalues₀ j ^ 2]
    simp_rw [vicregEigenvalues_eq_eigenvalues₀]
    exact (Equiv.sum_comp e fun j ↦ hA.eigenvalues₀ j ^ 2).symm
  have hrankS : S.rank ≤ K := by
    calc S.rank ≤ Ztilde.rank := Matrix.rank_mul_le_left Ztilde Ztildeᵀ
      _ ≤ Fintype.card (Fin K) := Matrix.rank_le_card_width Ztilde
      _ = K := Fintype.card_fin K
  have hterm : ∀ i : Fin N,
      (if i.1 < K then -(max 0 (vicregEigenvalues α γ hG i) ^ 2) else 0) ≤
        (hS.isHermitian.eigenvalues₀ (e i) - vicregEigenvalues α γ hG i) ^ 2 -
          vicregEigenvalues α γ hG i ^ 2 := by
    intro i; split_ifs with hi
    · have hμnn : 0 ≤ hS.isHermitian.eigenvalues₀ (e i) := hS.eigenvalues₀_nonneg (e i)
      rcases le_total (vicregEigenvalues α γ hG i) 0 with hle | hge
      · rw [max_eq_left hle]; nlinarith
      · rw [max_eq_right hge]
        nlinarith [sq_nonneg (hS.isHermitian.eigenvalues₀ (e i) - vicregEigenvalues α γ hG i)]
    · rw [hS.eigenvalues₀_eq_zero_of_rank_le hrankS (e i) (Nat.le_of_not_lt hi)]
      ring_nf; exact le_rfl
  have hsum_term : -∑ k : Fin K, max 0 (vicregEigenvalues α γ hG (Fin.castLE hK k)) ^ 2 =
      ∑ i : Fin N, (if i.1 < K then -(max 0 (vicregEigenvalues α γ hG i) ^ 2) else 0) := by
    rw [← Finset.sum_neg_distrib,
      ← sum_filter_lt_eq_sum_castLE hK (fun i ↦ -(max 0 (vicregEigenvalues α γ hG i) ^ 2))]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.1 < K)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < K),
        (if i.1 < K then -(max 0 (vicregEigenvalues α γ hG i) ^ 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have hcomp := vicregQuadLoss_eq_frobenius_completion hN hα.ne' γ hG Z
  dsimp only at hcomp; rw [hcomp]
  change _ ≤ α * (‖S - A‖ ^ 2 - ‖A‖ ^ 2 + (K : ℝ))
  refine mul_le_mul_of_nonneg_left ?_ hα.le
  have hbound := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [← hsum_term, Finset.sum_sub_distrib] at hbound
  linarith [hHW', hnormA]

/-- Exact optimal loss value attained at `vicregOptimalRepr α γ hG hK`. -/
theorem vicregQuadLoss_vicregOptimalRepr {N K : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≠ 0) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hK : K ≤ N) :
    vicregQuadLoss α α γ G (vicregOptimalRepr α γ hG hK) =
      α * ((K : ℝ) - ∑ k : Fin K, max 0 (vicregEigenvalues α γ hG (Fin.castLE hK k)) ^ 2) :=
  vicregQuadLoss_vicregSubspaceRepr hN hα γ hG (Fin.castLEEmb hK)

/-- `vicregOptimalRepr α γ hG hK` is a global minimizer of `vicregQuadLoss α α γ G` over all
`N × K` representations. -/
theorem isGlobalMin_vicregOptimalRepr {N K : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α) (γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hK : K ≤ N)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    vicregQuadLoss α α γ G (vicregOptimalRepr α γ hG hK) ≤ vicregQuadLoss α α γ G Z := by
  rw [vicregQuadLoss_vicregOptimalRepr hN hα.ne' γ hG hK]
  exact vicregQuadLoss_ge_optimal_value hN hα γ hG hK Z

/-- When `vicregSpectralMatrix α γ G` is positive semidefinite, the positive-part clamp is
redundant and the minimal loss equals `α * (K - ∑_{k < K} λ_k ^ 2)`. -/
theorem vicregQuadLoss_vicregOptimalRepr_of_posSemidef {N K : ℕ} (hN : 0 < N) {α : ℝ}
    (hα : α ≠ 0) (γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (hPSD : (vicregSpectralMatrix α γ G).PosSemidef) (hK : K ≤ N) :
    vicregQuadLoss α α γ G (vicregOptimalRepr α γ hG hK) =
      α * ((K : ℝ) - ∑ k : Fin K, vicregEigenvalues α γ hG (Fin.castLE hK k) ^ 2) := by
  rw [vicregQuadLoss_vicregOptimalRepr hN hα γ hG hK]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnn : 0 ≤ vicregEigenvalues α γ hG (Fin.castLE hK k) := by
    rw [vicregEigenvalues_eq_eigenvalues₀]; exact hPSD.eigenvalues₀_nonneg _
  rw [max_eq_right hnn]

/-! ### 4b. Genuine-Carrier Counterexamples for Optimal VICReg -/

private theorem vicregQuadLoss_single_centered_col {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≠ 0)
    (γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {u : Fin N → ℝ}
    (hu : ∑ i : Fin N, u i = 0) :
    vicregQuadLoss α α γ G (Matrix.of fun i (_ : Fin 1) ↦ u i) =
      α * (((N : ℝ)⁻¹ * dotProduct u u) ^ 2 -
        2 * (N : ℝ)⁻¹ * dotProduct u (vicregSpectralMatrix α γ G *ᵥ u) + 1) := by
  let Z : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun i _ ↦ u i
  have hcent : IsColumnCentered Z := by rw [isColumnCentered_iff]; intro _; exact hu
  have hMZ : centeringMatrix N * Z = Z := centeringMatrix_mul_eq_self_of_isColumnCentered hcent
  have hcov : empiricalCov Z = Matrix.of fun _ _ ↦ (N : ℝ)⁻¹ * dotProduct u u := by
    rw [empiricalCov_def, Matrix.mul_assoc, hMZ]; ext j k; fin_cases j; fin_cases k
    simp [Z, Matrix.mul_apply, dotProduct]
  have hnorm : ‖empiricalCov Z - 1‖ ^ 2 = ((N : ℝ)⁻¹ * dotProduct u u - 1) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one, hcov]; simp
  have hinv : γ * vicregInvLoss G Z =
      2 * α * (N : ℝ)⁻¹ * dotProduct u (((γ / α) • graphLaplacian G) *ᵥ u) := by
    rw [vicregInvLoss_eq_two_div_mul_trace_graphLaplacian hG, trace_transpose_mul_mul_self,
      Fin.sum_univ_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    change γ * (2 / (N : ℝ) * dotProduct u (graphLaplacian G *ᵥ u)) = _; field_simp [hNr, hα]
  have hMu : centeringMatrix N *ᵥ u = u := by
    ext i; rw [centeringMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp [Matrix.mulVec, dotProduct, hu]
  have hAu : dotProduct u (vicregSpectralMatrix α γ G *ᵥ u) =
      dotProduct u u - dotProduct u (((γ / α) • graphLaplacian G) *ᵥ u) := by
    rw [vicregSpectralMatrix_def, Matrix.sub_mulVec, hMu, dotProduct_sub]
  rw [vicregQuadLoss_eq_frobenius_add_invLoss, hnorm, hinv, hAu]; ring

private noncomputable def fin3HelmertVec : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹],
    WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0],
    WithLp.toLp 2 ![(Real.sqrt 6)⁻¹, (Real.sqrt 6)⁻¹, -2 * (Real.sqrt 6)⁻¹]]

private theorem orthonormal_fin3HelmertVec : Orthonormal ℝ fin3HelmertVec := by
  rw [orthonormal_iff_ite]; intro i j; rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    simp [fin3HelmertVec, dotProduct, Fin.sum_univ_three] <;> ring_nf <;> norm_num

/-- Genuine-carrier counterexample on `N = 3, K = 2` (`G = onesMatrix 3 - 1`, `α = 1, γ = 1`):
`G` is a symmetric `{0, 1}`-valued zero-diagonal graph, every representation has nonnegative
`vicregQuadLoss`, yet the unclamped formula `α * (K - ∑_{k < K} λ_k ^ 2)` equals `-2 < 0`. -/
theorem vicregUnclampedFormula_neg_counterexample :
    let G : Matrix (Fin 3) (Fin 3) ℝ := onesMatrix 3 - 1
    ∃ hG : G.IsSymm,
      (∀ i j : Fin 3, G i j = 0 ∨ G i j = 1) ∧
      (∀ i : Fin 3, G i i = 0) ∧
      (∀ Z : Matrix (Fin 3) (Fin 2) ℝ, 0 ≤ vicregQuadLoss 1 1 1 G Z) ∧
      (1 : ℝ) * ((2 : ℝ) -
        ∑ k : Fin 2, vicregEigenvalues 1 1 hG (Fin.castLE (by decide : 2 ≤ 3) k) ^ 2) = -2 := by
  intro G
  have hG : G.IsSymm := by rw [Matrix.IsSymm]; simp [G, Matrix.transpose_sub]
  refine ⟨hG, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G],
    fun i ↦ by fin_cases i <;> simp [G], ?_, ?_⟩
  · intro Z
    have hvar : 0 ≤ vicregVarSq Z := by
      rw [vicregVarSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcov : 0 ≤ vicregCovLoss Z := by
      rw [vicregCovLoss_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hinv : 0 ≤ vicregInvLoss G Z := by
      rw [vicregInvLoss_def, vicregInvRaw_def]
      refine mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      rw [pairwiseSqDistMatrix_apply]
      exact mul_nonneg (by fin_cases i <;> fin_cases j <;> norm_num [G])
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [vicregQuadLoss_def]; linarith
  · have hA : vicregSpectralMatrix 1 1 G = (-2 : ℝ) • centeringMatrix 3 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [vicregSpectralMatrix_def, centeringMatrix_def, graphLaplacian_def,
          degreeMatrix_def, degreeVec_apply, G, Fin.sum_univ_three]
    let b := OrthonormalBasis.mk orthonormal_fin3HelmertVec
      (orthonormal_fin3HelmertVec.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
    have heig : vicregEigenvalues 1 1 hG = ![0, -2, -2] := by
      rw [vicregEigenvalues_def]
      refine LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis _ _ b
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) fun i ↦ ?_
      ext m; have hm : (Matrix.toEuclideanLin (vicregSpectralMatrix 1 1 G) (b i)).ofLp m =
          (vicregSpectralMatrix 1 1 G *ᵥ (fin3HelmertVec i).ofLp) m := by simp [b]
      rw [hm, hA]; fin_cases i <;> fin_cases m <;>
        simp [b, fin3HelmertVec, centeringMatrix_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring
    rw [heig, Fin.sum_univ_two]; norm_num

/-- Genuine-carrier counterexample on `N = 3, K = 1` (`G = ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]`,
`α = 1, γ = 1 / 4`): selecting the second positive eigenpair via `emb : 0 ↦ 1` yields a
stationary point `Z_sub` that is not a local minimum of `vicregQuadLoss`. -/
theorem vicregSubspaceRepr_not_localMin_counterexample :
    let G : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
    let emb : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩
    ∃ hG : G.IsSymm,
      let Z_sub := vicregSubspaceRepr 1 (1 / 4) hG emb
      0 < vicregEigenvalues 1 (1 / 4) hG (emb 0) ∧
      (∀ Δ, deriv (fun t : ℝ ↦ vicregQuadLoss 1 1 (1 / 4) G (Z_sub + t • Δ)) 0 = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Z' : Matrix (Fin 3) (Fin 1) ℝ,
        ‖Z' - Z_sub‖ < ε ∧
        vicregQuadLoss 1 1 (1 / 4) G Z' < vicregQuadLoss 1 1 (1 / 4) G Z_sub := by
  intro G emb
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hG, ?_⟩; dsimp only
  let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ fin3HelmertVec (Fin.rev i)
  have hw_orth : Orthonormal ℝ w := orthonormal_fin3HelmertVec.comp _ Fin.rev_injective
  let b := OrthonormalBasis.mk hw_orth
      (hw_orth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have heig : vicregEigenvalues 1 (1 / 4) hG = ![1, 1 / 2, 0] := by
    rw [vicregEigenvalues_def]
    refine LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis _ _ b
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num) fun i ↦ ?_
    ext m; have hm : (Matrix.toEuclideanLin (vicregSpectralMatrix 1 (1 / 4) G) (b i)).ofLp m =
        (vicregSpectralMatrix 1 (1 / 4) G *ᵥ (w i).ofLp) m := by simp [b]
    rw [hm]; fin_cases i <;> fin_cases m <;>
      simp [b, w, fin3HelmertVec, vicregSpectralMatrix_def, centeringMatrix_def,
        graphLaplacian_def, degreeMatrix_def, degreeVec_apply, G, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring
  have hlam0 : vicregEigenvalues 1 (1 / 4) hG 0 = 1 := by rw [heig]; norm_num
  have hlam1 : vicregEigenvalues 1 (1 / 4) hG 1 = 1 / 2 := by rw [heig]; norm_num
  refine ⟨by change 0 < vicregEigenvalues 1 (1 / 4) hG 1; rw [hlam1]; norm_num,
    fun Δ ↦ vicregSubspaceRepr_deriv_zero (by decide) one_ne_zero (1 / 4) hG emb Δ, fun ε hε ↦ ?_⟩
  let Z_sub := vicregSubspaceRepr 1 (1 / 4) hG emb
  let p0 : Fin 3 → ℝ := (vicregEigenvectorBasis 1 (1 / 4) hG 0).ofLp
  let p1 : Fin 3 → ℝ := (vicregEigenvectorBasis 1 (1 / 4) hG 1).ofLp
  let P0 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ p0 i
  let δ : ℝ := min (ε / 2) 1
  have hδpos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hp00 : dotProduct p0 p0 = 1 := by
    simpa [p0] using vicregEigenvectorBasis_dotProduct 1 (1 / 4) hG 0 0
  have hp11 : dotProduct p1 p1 = 1 := by
    simpa [p1] using vicregEigenvectorBasis_dotProduct 1 (1 / 4) hG 1 1
  have hp01 : dotProduct p0 p1 = 0 := by
    simpa [p0, p1] using vicregEigenvectorBasis_dotProduct 1 (1 / 4) hG 0 1
  have hp10 : dotProduct p1 p0 = 0 := by rwa [dotProduct_comm]
  refine ⟨Z_sub + δ • P0, ?_, ?_⟩
  · have hp0_norm : ‖P0‖ = 1 := by
      have hsq : ‖P0‖ ^ 2 = 1 := by
        rw [frobenius_norm_sq_eq_sum_sq]; simpa [Fin.sum_univ_one, P0, dotProduct, sq] using hp00
      nlinarith [norm_nonneg P0]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδpos.le, hp0_norm, mul_one]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  · have hloss_sub : vicregQuadLoss 1 1 (1 / 4) G Z_sub = 3 / 4 := by
      rw [vicregQuadLoss_vicregSubspaceRepr (by decide) one_ne_zero (1 / 4) hG emb,
        Fin.sum_univ_one, Nat.cast_one, show emb 0 = 1 from rfl, hlam1]; norm_num
    let u : Fin 3 → ℝ := Real.sqrt (3 / 2) • p1 + δ • p0
    have hZ'_eq : Z_sub + δ • P0 = Matrix.of fun i (_ : Fin 1) ↦ u i := by
      ext i k; obtain rfl : k = 0 := Subsingleton.elim k 0
      have hm : (3 : ℝ) * max 0 (1 / 2) = 3 / 2 := by norm_num
      simp only [Z_sub, vicregSubspaceRepr_apply, P0, u, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, show emb 0 = 1 from rfl,
        hlam1, Nat.cast_ofNat, hm, p1]
    have hp0_cent := vicregSpectralMatrix_eigenvector_centered (by decide) 1 (1 / 4) hG
      (vicregSpectralMatrix_mulVec_eigenvectorBasis 1 (1 / 4) hG 0) (by rw [hlam0]; norm_num)
    have hp1_cent := vicregSpectralMatrix_eigenvector_centered (by decide) 1 (1 / 4) hG
      (vicregSpectralMatrix_mulVec_eigenvectorBasis 1 (1 / 4) hG 1) (by rw [hlam1]; norm_num)
    have hu_cent : ∑ i : Fin 3, u i = 0 := by
      simp only [u, p0, p1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp0_cent, hp1_cent, mul_zero, add_zero]
    have h32 : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by positivity)
    have huu : dotProduct u u = 3 / 2 + δ ^ 2 := by
      simp only [u, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hp11, hp10, hp01, hp00]; nlinarith [h32]
    have hAu : dotProduct u (vicregSpectralMatrix 1 (1 / 4) G *ᵥ u) = 3 / 4 + δ ^ 2 := by
      have hAp0 : vicregSpectralMatrix 1 (1 / 4) G *ᵥ p0 = (1 : ℝ) • p0 := by
        simpa only [p0, hlam0] using vicregSpectralMatrix_mulVec_eigenvectorBasis 1 (1 / 4) hG 0
      have hAp1 : vicregSpectralMatrix 1 (1 / 4) G *ᵥ p1 = (1 / 2 : ℝ) • p1 := by
        simpa only [p1, hlam1] using vicregSpectralMatrix_mulVec_eigenvectorBasis 1 (1 / 4) hG 1
      simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, hAp1, hAp0, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hp11, hp10, hp01, hp00]
      nlinarith [h32]
    rw [hZ'_eq, vicregQuadLoss_single_centered_col (by decide) one_ne_zero (1 / 4) hG hu_cent,
      huu, hAu, hloss_sub]
    have hδle : δ ≤ 1 := min_le_right _ _
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδpos
    have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
    have halg :
        (1 : ℝ) * ((((3 : ℕ) : ℝ)⁻¹ * (3 / 2 + δ ^ 2)) ^ 2 -
          2 * ((3 : ℕ) : ℝ)⁻¹ * (3 / 4 + δ ^ 2) + 1) =
          3 / 4 - δ ^ 2 * (3 - δ ^ 2) / 9 := by norm_num; ring
    rw [halg]
    have h3 : 0 < 3 - δ ^ 2 := by linarith
    have hsub : 0 < δ ^ 2 * (3 - δ ^ 2) / 9 := by positivity
    linarith

/-! ### 5. Sparse `(N + 1) × (N + 1)` Hubbard–Stratonovich Augmented Matrix -/

/-- For symmetric `G`, the `(N + 1) × (N + 1)` augmented matrix `vicregSparseAugMatrix α γ G` is
symmetric. -/
theorem vicregSparseAugMatrix_isSymm {N : ℕ} (α γ : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) : (vicregSparseAugMatrix α γ G).IsSymm := by
  rw [Matrix.IsSymm, vicregSparseAugMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    (graphLaplacian_isSymm hG).eq]; rfl

/-- For any zero-mean vector `v : Fin N → ℝ`, `v` is an eigenvector of
`vicregSpectralMatrix α γ G` with eigenvalue `μ` if and only if `Sum.elim 0 v` is an eigenvector
of `vicregSparseAugMatrix α γ G` with the same eigenvalue `μ`. -/
theorem vicregSpectralMatrix_mulVec_iff_vicregSparseAugMatrix {N : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) {v : Fin N → ℝ} (hv : ∑ i : Fin N, v i = 0) (μ : ℝ) :
    vicregSpectralMatrix α γ G *ᵥ v = μ • v ↔
      vicregSparseAugMatrix α γ G *ᵥ Sum.elim (0 : Unit → ℝ) v =
        μ • Sum.elim (0 : Unit → ℝ) v := by
  have hMv : centeringMatrix N *ᵥ v = v := by
    ext i; rw [centeringMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp [Matrix.mulVec, dotProduct, hv]
  have hAv : vicregSpectralMatrix α γ G *ᵥ v = (1 - (γ / α) • graphLaplacian G) *ᵥ v := by
    rw [vicregSpectralMatrix_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hMv]
  constructor
  · intro heig; ext (_ | i)
    · rw [vicregSparseAugMatrix_def, Matrix.fromBlocks_mulVec]
      simp [Matrix.mulVec, dotProduct, hv]
    · rw [hAv] at heig; have hi := congrFun heig i
      rw [vicregSparseAugMatrix_def, Matrix.fromBlocks_mulVec]; simpa using hi
  · intro heig; rw [hAv]; ext i; have hi := congrFun heig (Sum.inr i)
    rw [vicregSparseAugMatrix_def, Matrix.fromBlocks_mulVec] at hi; simpa using hi

/-- `Sum.elim 0 v` is a `μ`-eigenvector of `vicregSparseAugMatrix α γ G` if and only if `v` is
centered and a `μ`-eigenvector of `vicregSpectralMatrix α γ G`. -/
theorem vicregSparseAugMatrix_mulVec_zero_inl_iff {N : ℕ} (α γ : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) (μ : ℝ) :
    vicregSparseAugMatrix α γ G *ᵥ Sum.elim (0 : Unit → ℝ) v =
        μ • Sum.elim (0 : Unit → ℝ) v ↔
      (∑ i : Fin N, v i = 0) ∧ vicregSpectralMatrix α γ G *ᵥ v = μ • v := by
  refine ⟨fun heig ↦ ?_, fun ⟨hv, heig⟩ ↦
    (vicregSpectralMatrix_mulVec_iff_vicregSparseAugMatrix α γ G hv μ).mp heig⟩
  have hinl := congrFun heig (Sum.inl ())
  rw [vicregSparseAugMatrix_def, Matrix.fromBlocks_mulVec] at hinl
  have hv : ∑ i : Fin N, v i = 0 := by simpa [Matrix.mulVec, dotProduct] using hinl
  exact ⟨hv, (vicregSpectralMatrix_mulVec_iff_vicregSparseAugMatrix α γ G hv μ).mpr heig⟩

end Papers.arxiv_2205_11508

