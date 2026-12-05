module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "IID Time Series
   Testing", arXiv:2203.10405, https://arxiv.org/abs/2203.10405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10405.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Empirical Covariance Vectors, Kronecker Matrices, and Test Statistics (`arXiv:2203.10405v1`)

This module formalizes the vector/matrix carriers, Kronecker product identities (Remark 1,
`\label{rmk:Kronecker}`), and omnibus Box–Pierce and Ljung–Box test statistics of Andrey Sarantsev,
*"IID Time Series Testing"* (`arXiv:2203.10405v1`):

1. **Theoretical and Limiting Covariance / Correlation Matrices** (Section 2, lines 142–208):
   * `theoreticalCovMatrix` ($\mathcal{Q}$), `limitingCovMatrix` ($\mathbf{Q}$, eq. (8)
     `\label{eq:cov-matrix}`), `theoreticalCorrMatrix` ($\mathcal{C}$), and `limitingCorrMatrix`
     ($\mathbf{C}$, eq. (14) `\label{eq:corr-matrix}`).
   * Remark 1 (`\label{rmk:Kronecker}`): `limitingCovMatrix_eq_kronecker`
     ($\mathbf{Q} = \mathcal{Q} \otimes \mathcal{Q}$) and `limitingCorrMatrix_eq_kronecker`
     ($\mathbf{C} = \mathcal{C} \otimes \mathcal{C}$).
2. **Empirical Auto- and Cross-Covariance and Correlation Vectors and Zero-Lag Matrices**
   (Section 2, lines 142–261):
   * `empiricalCovVec` ($\hat{\mathbb{Q}}_k$, eq. (6) `\label{eq:cov-vector}`),
     `empiricalCovMultiVec` ($[\hat{\mathbb{Q}}_1, \ldots, \hat{\mathbb{Q}}_K]$),
     `empiricalCorrVec` ($\hat{\mathbb{C}}_k$, eq. (12) `\label{eq:corr-vector}`),
     `empiricalCorrMultiVec` ($[\hat{\mathbb{C}}_1, \ldots, \hat{\mathbb{C}}_K]$),
     `empiricalZeroLagCovMatrix` ($\hat{\mathcal{Q}}$), and `empiricalZeroLagCorrMatrix`
     ($\hat{\mathcal{C}}$).
3. **Statistical Test Statistics** (Section 3, lines 276–378):
   * `boxPierceStat` ($\mathbb{T}_N$, eq. (19) `\label{eq:statistic}`),
     `boxPierceStat_eq_triple_sum`, and `ljungBoxStat` ($\mathbb{L}_N$, eq. (21)
     `\label{eq:statistics-Ljung}`).
   * `empiricalLimitingCorrMatrix`
     ($\hat{\mathbf{C}} := \hat{\mathcal{C}} \otimes \hat{\mathcal{C}}$),
     `empiricalLimitingCovMatrix`
     ($\hat{\mathbf{Q}} := \hat{\mathcal{Q}} \otimes \hat{\mathcal{Q}}$),
     `generalBoxPierceCorrStat`, `generalLjungBoxCorrStat`, `generalBoxPierceCovStat`, and
     `generalLjungBoxCovStat` ($\tilde{\mathbb{T}}_N, \tilde{\mathbb{L}}_N$, eq. (24)
     `\label{eq:functions-general}`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal Kronecker NNReal Topology

namespace Papers.arxiv_2203_10405

/-! ### 1. Theoretical and Limiting Covariance / Correlation Matrices and Remark 1 -/

section TheoreticalMatrices

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $m \times m$ theoretical covariance matrix
$\mathcal{Q} := (Q(f_i, f_j))_{i, j = 1, \ldots, m}$ (`testing.tex:206`). -/
noncomputable def theoreticalCovMatrix (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ theoreticalCov X P (f i) (f j)

lemma theoreticalCovMatrix_def (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) :
    theoreticalCovMatrix X P f = fun i j ↦ theoreticalCov X P (f i) (f j) := by rfl

@[simp]
lemma theoreticalCovMatrix_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (i j : Fin m) :
    theoreticalCovMatrix X P f i j = theoreticalCov X P (f i) (f j) := by rfl

lemma isSymm_theoreticalCovMatrix (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) :
    (theoreticalCovMatrix X P f).IsSymm := by
  ext i j; exact theoreticalCov_comm X P (f j) (f i)

/-- The $m^2 \times m^2$ limiting covariance matrix
$(\mathbf{Q})_{(ij), (i'j')} := Q(f_i, f_{i'}) Q(f_j, f_{j'})$, eq. (8) (`\label{eq:cov-matrix}`,
`testing.tex:155`). -/
noncomputable def limitingCovMatrix (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  fun p q ↦ theoreticalCov X P (f p.1) (f q.1) * theoreticalCov X P (f p.2) (f q.2)

lemma limitingCovMatrix_def (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) :
    limitingCovMatrix X P f =
      fun p q ↦ theoreticalCov X P (f p.1) (f q.1) * theoreticalCov X P (f p.2) (f q.2) := by rfl

@[simp]
lemma limitingCovMatrix_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (p q : Fin m × Fin m) :
    limitingCovMatrix X P f p q =
      theoreticalCov X P (f p.1) (f q.1) * theoreticalCov X P (f p.2) (f q.2) := by rfl

/-- **Remark 1 (covariance part)** (`\label{rmk:Kronecker}`, `testing.tex:205-208`):
$\mathbf{Q} = \mathcal{Q} \otimes \mathcal{Q}$. -/
theorem limitingCovMatrix_eq_kronecker (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) :
    limitingCovMatrix X P f = theoreticalCovMatrix X P f ⊗ₖ theoreticalCovMatrix X P f := by
  ext p q; rfl

/-- The $m \times m$ theoretical correlation matrix
$\mathcal{C} := (C(f_i, f_j))_{i, j = 1, \ldots, m}$ (`testing.tex:206`). -/
noncomputable def theoreticalCorrMatrix (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ theoreticalCorr X P (f i) (f j)

lemma theoreticalCorrMatrix_def (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) :
    theoreticalCorrMatrix X P f = fun i j ↦ theoreticalCorr X P (f i) (f j) := by rfl

@[simp]
lemma theoreticalCorrMatrix_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (i j : Fin m) :
    theoreticalCorrMatrix X P f i j = theoreticalCorr X P (f i) (f j) := by rfl

lemma isSymm_theoreticalCorrMatrix (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) :
    (theoreticalCorrMatrix X P f).IsSymm := by
  ext i j; exact theoreticalCorr_comm X P (f j) (f i)

/-- The $m^2 \times m^2$ limiting correlation matrix
$(\mathbf{C})_{(ij), (i'j')} := C(f_i, f_{i'}) C(f_j, f_{j'})$, eq. (14) (`\label{eq:corr-matrix}`,
`testing.tex:186`). -/
noncomputable def limitingCorrMatrix (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  fun p q ↦ theoreticalCorr X P (f p.1) (f q.1) * theoreticalCorr X P (f p.2) (f q.2)

lemma limitingCorrMatrix_def (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) :
    limitingCorrMatrix X P f =
      fun p q ↦ theoreticalCorr X P (f p.1) (f q.1) * theoreticalCorr X P (f p.2) (f q.2) := by rfl

@[simp]
lemma limitingCorrMatrix_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (p q : Fin m × Fin m) :
    limitingCorrMatrix X P f p q =
      theoreticalCorr X P (f p.1) (f q.1) * theoreticalCorr X P (f p.2) (f q.2) := by rfl

/-- **Remark 1 (correlation part)** (`\label{rmk:Kronecker}`, `testing.tex:205-208`):
$\mathbf{C} = \mathcal{C} \otimes \mathcal{C}$. -/
theorem limitingCorrMatrix_eq_kronecker (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) :
    limitingCorrMatrix X P f = theoreticalCorrMatrix X P f ⊗ₖ theoreticalCorrMatrix X P f := by
  ext p q; rfl

end TheoreticalMatrices

/-! ### 2. Empirical Vectors, Zero-Lag Matrices, and Statistical Test Statistics -/

section EmpiricalVectorsAndTests

variable {Ω : Type*}

/-- The $m^2$-dimensional vector
$\hat{\mathbb{Q}}_k := [\hat{\gamma}_k(f_i, f_j),\, i, j = 1,\ldots,m]$ at lag $k$, eq. (6)
(`\label{eq:cov-vector}`, `testing.tex:145`). -/
noncomputable def empiricalCovVec (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m × Fin m) :=
  WithLp.toLp 2 fun p : Fin m × Fin m ↦ empiricalCrossCov X (f p.1) (f p.2) N k ω

lemma empiricalCovVec_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (N k : ℕ) (ω : Ω) :
    empiricalCovVec X f N k ω =
      WithLp.toLp 2 fun p : Fin m × Fin m ↦ empiricalCrossCov X (f p.1) (f p.2) N k ω := by rfl

@[simp]
lemma empiricalCovVec_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N k : ℕ) (ω : Ω) (p : Fin m × Fin m) :
    empiricalCovVec X f N k ω p = empiricalCrossCov X (f p.1) (f p.2) N k ω := by rfl

/-- The $m^2 K$-dimensional concatenated vector $[\hat{\mathbb{Q}}_1, \ldots, \hat{\mathbb{Q}}_K]$
across lags $k = 1, \ldots, K$, eq. (7) (`\label{eq:CLT-cov}`, `testing.tex:150`). -/
noncomputable def empiricalCovMultiVec (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin K × (Fin m × Fin m)) :=
  WithLp.toLp 2 fun q : Fin K × (Fin m × Fin m) ↦
    empiricalCrossCov X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω

lemma empiricalCovMultiVec_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω) :
    empiricalCovMultiVec X f K N ω =
      WithLp.toLp 2 fun q : Fin K × (Fin m × Fin m) ↦
        empiricalCrossCov X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω := by rfl

@[simp]
lemma empiricalCovMultiVec_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) (q : Fin K × (Fin m × Fin m)) :
    empiricalCovMultiVec X f K N ω q =
      empiricalCrossCov X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω := by rfl

/-- The $m^2$-dimensional vector
$\hat{\mathbb{C}}_k := [\hat{\rho}_k(f_i, f_j),\, i, j = 1,\ldots,m]$ at lag $k$, eq. (12)
(`\label{eq:corr-vector}`, `testing.tex:176`). -/
noncomputable def empiricalCorrVec (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m × Fin m) :=
  WithLp.toLp 2 fun p : Fin m × Fin m ↦ empiricalCrossCorr X (f p.1) (f p.2) N k ω

lemma empiricalCorrVec_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (N k : ℕ) (ω : Ω) :
    empiricalCorrVec X f N k ω =
      WithLp.toLp 2 fun p : Fin m × Fin m ↦ empiricalCrossCorr X (f p.1) (f p.2) N k ω := by rfl

@[simp]
lemma empiricalCorrVec_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N k : ℕ) (ω : Ω) (p : Fin m × Fin m) :
    empiricalCorrVec X f N k ω p = empiricalCrossCorr X (f p.1) (f p.2) N k ω := by rfl

/-- The $m^2 K$-dimensional concatenated vector $[\hat{\mathbb{C}}_1, \ldots, \hat{\mathbb{C}}_K]$
across lags $k = 1, \ldots, K$, eq. (13) (`\label{eq:CLT-corr}`, `testing.tex:181`). -/
noncomputable def empiricalCorrMultiVec (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin K × (Fin m × Fin m)) :=
  WithLp.toLp 2 fun q : Fin K × (Fin m × Fin m) ↦
    empiricalCrossCorr X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω

lemma empiricalCorrMultiVec_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω) :
    empiricalCorrMultiVec X f K N ω =
      WithLp.toLp 2 fun q : Fin K × (Fin m × Fin m) ↦
        empiricalCrossCorr X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω := by rfl

@[simp]
lemma empiricalCorrMultiVec_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) (q : Fin K × (Fin m × Fin m)) :
    empiricalCorrMultiVec X f K N ω q =
      empiricalCrossCorr X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω := by rfl

/-- Empirical zero-lag covariance matrix $\hat{\mathcal{Q}} := (\hat{\gamma}_0(f_i, f_j))_{i, j}$
(`testing.tex:247`). -/
noncomputable def empiricalZeroLagCovMatrix (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ empiricalCrossCov X (f i) (f j) N 0 ω

lemma empiricalZeroLagCovMatrix_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) :
    empiricalZeroLagCovMatrix X f N ω = fun i j ↦ empiricalCrossCov X (f i) (f j) N 0 ω := by rfl

@[simp]
lemma empiricalZeroLagCovMatrix_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) (i j : Fin m) :
    empiricalZeroLagCovMatrix X f N ω i j = empiricalCrossCov X (f i) (f j) N 0 ω := by rfl

lemma isSymm_empiricalZeroLagCovMatrix (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) :
    (empiricalZeroLagCovMatrix X f N ω).IsSymm := by
  ext i j; exact empiricalCrossCov_zero_comm X (f j) (f i) N ω

/-- Empirical zero-lag correlation matrix $\hat{\mathcal{C}} := (\hat{\rho}_0(f_i, f_j))_{i, j}$
(`testing.tex:247`). -/
noncomputable def empiricalZeroLagCorrMatrix (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ empiricalCrossCorr X (f i) (f j) N 0 ω

lemma empiricalZeroLagCorrMatrix_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) :
    empiricalZeroLagCorrMatrix X f N ω =
      fun i j ↦ empiricalCrossCorr X (f i) (f j) N 0 ω := by rfl

@[simp]
lemma empiricalZeroLagCorrMatrix_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) (i j : Fin m) :
    empiricalZeroLagCorrMatrix X f N ω i j = empiricalCrossCorr X (f i) (f j) N 0 ω := by rfl

lemma isSymm_empiricalZeroLagCorrMatrix (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) :
    (empiricalZeroLagCorrMatrix X f N ω).IsSymm := by
  ext i j; exact empiricalCrossCorr_zero_comm X (f j) (f i) N ω

/-- Box–Pierce type test statistic
$\mathbb{T}_N := N \sum_{k=1}^K \|\hat{\mathbb{C}}_k\|^2$, eq. (19) (`\label{eq:statistic}`,
`testing.tex:280`). -/
noncomputable def boxPierceStat (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖empiricalCorrVec X f N k ω‖ ^ 2

lemma boxPierceStat_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω) :
    boxPierceStat X f K N ω =
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖empiricalCorrVec X f N k ω‖ ^ 2 := by rfl

@[simp]
lemma boxPierceStat_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (K N : ℕ) (ω : Ω) :
    boxPierceStat X f K N ω =
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖empiricalCorrVec X f N k ω‖ ^ 2 := by rfl

/-- Triple-sum representation of $\mathbb{T}_N$ in eq. (19) (`\label{eq:statistic}`,
`testing.tex:280`):
$\mathbb{T}_N = N \sum_{i=1}^m \sum_{j=1}^m \sum_{k=1}^K [\hat{\rho}_k(f_i, f_j)]^2$. -/
theorem boxPierceStat_eq_triple_sum (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) :
    boxPierceStat X f K N ω =
      (N : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ∑ k ∈ Finset.Icc 1 K,
        (empiricalCrossCorr X (f i) (f j) N k ω) ^ 2 := by
  rw [boxPierceStat_def]
  congr 1
  have hnorm : ∀ k ∈ Finset.Icc 1 K,
      ‖empiricalCorrVec X f N k ω‖ ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (empiricalCrossCorr X (f i) (f j) N k ω) ^ 2 := fun k _ ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl
  rw [Finset.sum_congr rfl hnorm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- Ljung–Box type test statistic
$\mathbb{L}_N := N(N+c) \sum_{k=1}^K \frac{\|\hat{\mathbb{C}}_k\|^2}{N-k}$, eq. (21)
(`\label{eq:statistics-Ljung}`, `testing.tex:308`). -/
noncomputable def ljungBoxStat (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (c : ℝ) (K N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ) * ((N : ℝ) + c) *
    ∑ k ∈ Finset.Icc 1 K, ‖empiricalCorrVec X f N k ω‖ ^ 2 / ((N : ℝ) - (k : ℝ))

lemma ljungBoxStat_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (c : ℝ) (K N : ℕ) (ω : Ω) :
    ljungBoxStat X f c K N ω =
      (N : ℝ) * ((N : ℝ) + c) *
        ∑ k ∈ Finset.Icc 1 K, ‖empiricalCorrVec X f N k ω‖ ^ 2 / ((N : ℝ) - (k : ℝ)) := by rfl

@[simp]
lemma ljungBoxStat_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ) (c : ℝ) (K N : ℕ) (ω : Ω) :
    ljungBoxStat X f c K N ω =
      (N : ℝ) * ((N : ℝ) + c) *
        ∑ k ∈ Finset.Icc 1 K, ‖empiricalCorrVec X f N k ω‖ ^ 2 / ((N : ℝ) - (k : ℝ)) := by rfl

/-- Empirical Kronecker correlation matrix
$\hat{\mathbf{C}} := \hat{\mathcal{C}} \otimes \hat{\mathcal{C}}$ in Corollary 8
(`\label{cor:test-general}`, `testing.tex:354`). -/
noncomputable def empiricalLimitingCorrMatrix (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  empiricalZeroLagCorrMatrix X f N ω ⊗ₖ empiricalZeroLagCorrMatrix X f N ω

lemma empiricalLimitingCorrMatrix_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) :
    empiricalLimitingCorrMatrix X f N ω =
      empiricalZeroLagCorrMatrix X f N ω ⊗ₖ empiricalZeroLagCorrMatrix X f N ω := by rfl

/-- Empirical Kronecker covariance matrix
$\hat{\mathbf{Q}} := \hat{\mathcal{Q}} \otimes \hat{\mathcal{Q}}$ in Corollary 8
(`\label{cor:test-general}`, `testing.tex:366`). -/
noncomputable def empiricalLimitingCovMatrix (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  empiricalZeroLagCovMatrix X f N ω ⊗ₖ empiricalZeroLagCovMatrix X f N ω

lemma empiricalLimitingCovMatrix_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (N : ℕ) (ω : Ω) :
    empiricalLimitingCovMatrix X f N ω =
      empiricalZeroLagCovMatrix X f N ω ⊗ₖ empiricalZeroLagCovMatrix X f N ω := by rfl

/-- General Box–Pierce type correlation test statistic
$\tilde{\mathbb{T}}_N :=
  N \sum_{k=1}^K \hat{\mathbb{C}}_k' \hat{\mathbf{C}}^{-1} \hat{\mathbb{C}}_k$,
eq. (24) (`\label{eq:functions-general}`, `testing.tex:358`). -/
noncomputable def generalBoxPierceCorrStat (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ) * ∑ k ∈ Finset.Icc 1 K,
    (empiricalCorrVec X f N k ω).ofLp ⬝ᵥ
      (empiricalLimitingCorrMatrix X f N ω)⁻¹.mulVec (empiricalCorrVec X f N k ω).ofLp

lemma generalBoxPierceCorrStat_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) :
    generalBoxPierceCorrStat X f K N ω =
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 K,
        (empiricalCorrVec X f N k ω).ofLp ⬝ᵥ
          (empiricalLimitingCorrMatrix X f N ω)⁻¹.mulVec (empiricalCorrVec X f N k ω).ofLp := by
  rfl

@[simp]
lemma generalBoxPierceCorrStat_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) :
    generalBoxPierceCorrStat X f K N ω =
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 K,
        (empiricalCorrVec X f N k ω).ofLp ⬝ᵥ
          (empiricalLimitingCorrMatrix X f N ω)⁻¹.mulVec (empiricalCorrVec X f N k ω).ofLp := by
  rfl

/-- General Ljung–Box type correlation test statistic
$\tilde{\mathbb{L}}_N :=
  N(N+c) \sum_{k=1}^K \frac{1}{N-k} \hat{\mathbb{C}}_k' \hat{\mathbf{C}}^{-1} \hat{\mathbb{C}}_k$,
eq. (24) (`\label{eq:functions-general}`, `testing.tex:359`). -/
noncomputable def generalLjungBoxCorrStat (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (c : ℝ) (K N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ) * ((N : ℝ) + c) * ∑ k ∈ Finset.Icc 1 K,
    ((N : ℝ) - (k : ℝ))⁻¹ *
      ((empiricalCorrVec X f N k ω).ofLp ⬝ᵥ
        (empiricalLimitingCorrMatrix X f N ω)⁻¹.mulVec (empiricalCorrVec X f N k ω).ofLp)

lemma generalLjungBoxCorrStat_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (c : ℝ) (K N : ℕ) (ω : Ω) :
    generalLjungBoxCorrStat X f c K N ω =
      (N : ℝ) * ((N : ℝ) + c) * ∑ k ∈ Finset.Icc 1 K,
        ((N : ℝ) - (k : ℝ))⁻¹ *
          ((empiricalCorrVec X f N k ω).ofLp ⬝ᵥ
            (empiricalLimitingCorrMatrix X f N ω)⁻¹.mulVec
              (empiricalCorrVec X f N k ω).ofLp) := by rfl

@[simp]
lemma generalLjungBoxCorrStat_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (c : ℝ) (K N : ℕ) (ω : Ω) :
    generalLjungBoxCorrStat X f c K N ω =
      (N : ℝ) * ((N : ℝ) + c) * ∑ k ∈ Finset.Icc 1 K,
        ((N : ℝ) - (k : ℝ))⁻¹ *
          ((empiricalCorrVec X f N k ω).ofLp ⬝ᵥ
            (empiricalLimitingCorrMatrix X f N ω)⁻¹.mulVec
              (empiricalCorrVec X f N k ω).ofLp) := by rfl

/-- General Box–Pierce type covariance test statistic replacing
$\hat{\mathbb{C}}_k, \hat{\mathcal{C}}$ by $\hat{\mathbb{Q}}_k, \hat{\mathcal{Q}}$ in Corollary 8
(`\label{cor:test-general}`, `testing.tex:366`). -/
noncomputable def generalBoxPierceCovStat (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ) * ∑ k ∈ Finset.Icc 1 K,
    (empiricalCovVec X f N k ω).ofLp ⬝ᵥ
      (empiricalLimitingCovMatrix X f N ω)⁻¹.mulVec (empiricalCovVec X f N k ω).ofLp

lemma generalBoxPierceCovStat_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) :
    generalBoxPierceCovStat X f K N ω =
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 K,
        (empiricalCovVec X f N k ω).ofLp ⬝ᵥ
          (empiricalLimitingCovMatrix X f N ω)⁻¹.mulVec (empiricalCovVec X f N k ω).ofLp := by
  rfl

@[simp]
lemma generalBoxPierceCovStat_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (K N : ℕ) (ω : Ω) :
    generalBoxPierceCovStat X f K N ω =
      (N : ℝ) * ∑ k ∈ Finset.Icc 1 K,
        (empiricalCovVec X f N k ω).ofLp ⬝ᵥ
          (empiricalLimitingCovMatrix X f N ω)⁻¹.mulVec (empiricalCovVec X f N k ω).ofLp := by
  rfl

/-- General Ljung–Box type covariance test statistic replacing
$\hat{\mathbb{C}}_k, \hat{\mathcal{C}}$ by $\hat{\mathbb{Q}}_k, \hat{\mathcal{Q}}$ in Corollary 8
(`\label{cor:test-general}`, `testing.tex:366`). -/
noncomputable def generalLjungBoxCovStat (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (c : ℝ) (K N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ) * ((N : ℝ) + c) * ∑ k ∈ Finset.Icc 1 K,
    ((N : ℝ) - (k : ℝ))⁻¹ *
      ((empiricalCovVec X f N k ω).ofLp ⬝ᵥ
        (empiricalLimitingCovMatrix X f N ω)⁻¹.mulVec (empiricalCovVec X f N k ω).ofLp)

lemma generalLjungBoxCovStat_def (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (c : ℝ) (K N : ℕ) (ω : Ω) :
    generalLjungBoxCovStat X f c K N ω =
      (N : ℝ) * ((N : ℝ) + c) * ∑ k ∈ Finset.Icc 1 K,
        ((N : ℝ) - (k : ℝ))⁻¹ *
          ((empiricalCovVec X f N k ω).ofLp ⬝ᵥ
            (empiricalLimitingCovMatrix X f N ω)⁻¹.mulVec
              (empiricalCovVec X f N k ω).ofLp) := by rfl

@[simp]
lemma generalLjungBoxCovStat_apply (X : ℕ → Ω → ℝ) {m : ℕ} (f : Fin m → ℝ → ℝ)
    (c : ℝ) (K N : ℕ) (ω : Ω) :
    generalLjungBoxCovStat X f c K N ω =
      (N : ℝ) * ((N : ℝ) + c) * ∑ k ∈ Finset.Icc 1 K,
        ((N : ℝ) - (k : ℝ))⁻¹ *
          ((empiricalCovVec X f N k ω).ofLp ⬝ᵥ
            (empiricalLimitingCovMatrix X f N ω)⁻¹.mulVec
              (empiricalCovVec X f N k ω).ofLp) := by rfl

end EmpiricalVectorsAndTests

end Papers.arxiv_2203_10405
