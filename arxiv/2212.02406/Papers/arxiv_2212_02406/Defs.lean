module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Engsig, Qingjie Yang,
   "Generalization of Higher Order Methods for Fast Iterative Matrix Inversion Suitable for GPU
   Acceleration", arXiv:2212.02406 (v3), https://arxiv.org/abs/2212.02406. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Nested Neumann Matrix Inversion: Core Definitions

This module defines the matrix iterative inversion schemes, preconditioners, algorithms, and
operation-count models from *Generalization of Higher Order Methods for Fast Iterative Matrix
Inversion Suitable for GPU Acceleration* (`arXiv:2212.02406v3`). All declarations live inside
`namespace Papers.arxiv_2212_02406` on canonical `Matrix` carriers from `Mathlib`.

## Main declarations

- `neumannSeries`: truncated Neumann series approximation `\sum_{k=0}^L (I - \phi W)^k \phi`.
- `powerQuotientPrecond`: the paper's power-quotient preconditioner `\Theta_2(k)`.
- `rayleighPowerPrecond`: dimensionally homogeneous Rayleigh power-quotient preconditioner.
- `newtonStep`, `newtonIter`, `chebyshevStep`, `chebyshevIter`: second-order Newton and
  third-order Chebyshev matrix inversion iterations.
- `nestedNeumann`: the Nested Neumann iteration `\phi_L^{(i)}` of inception depth `L` and nest
  index `i`.
- `chebyshevNeumannSeries`, `newtonNeumannSeries`: hybrid Chebyshev–Neumann and Newton–Neumann
  series.
- `nnLinearSystemApprox`: normal-equation Nested Neumann solver for `A * X = B`.
- `alg1DenseNN`, `alg2SparseFactorizedNS`: pure functional models of Algorithms 1 and 2 (with
  inverted trace normalization).
- `denseNNOps`, `denseFactorizedNSOps`, `sparseFactorizedNSMatMuls`, `sparseFactorizedNSOps`:
  operation counts.

## Source correspondence

- `nestedNeumann.tex` (`arXiv:2212.02406v3`):
  - §2.1 NS (Eq. (1), lines 55–59): `neumannSeries`.
  - §2.1 Normalization (Eq. (3), lines 66–70): `powerQuotientPrecond`, `rayleighPowerPrecond`.
  - §2.2 NI (Eq. (5), lines 74–84): `newtonStep`, `newtonIter`.
  - §2.3 CI (Eq. (7), lines 88–97): `chebyshevStep`, `chebyshevIter`.
  - §2.4 NN Theorem (Eq. (9), lines 104–114): `nestedNeumann`.
  - Corollary 4 (Eq. (19), lines 186–192): `chebyshevNeumannSeries`, `newtonNeumannSeries`.
  - Corollary 3 (Eq. (16), lines 150–167): `nnLinearSystemApprox`.
  - §3 Pseudo Code (Algorithms 1 & 2, lines 234–275): `alg1DenseNN`, `alg2SparseFactorizedNS`.
  - Eq. (10), Eq. (23), Eq. (24), Eq. (47) (lines 118, 217, 222, 552):
    `denseNNOps`, `denseFactorizedNSOps`, `sparseFactorizedNSMatMuls`, `sparseFactorizedNSOps`.

## Formalization Notes

See `README.md#formalization-notes` for discrepancies in Eq. (3) (`\Theta_2(k)` scaling),
Algorithm 1 (`Trace(W)` vs `1 / Trace(W)`), Algorithm 2 (`Z = B` vs `I`), Eq. (10) vs Eq. (47),
Eq. (12), and Eq. (24).
-/

public section

namespace Papers.arxiv_2212_02406

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Truncated Neumann series and preconditioners -/

section RingDefs

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Truncated Neumann series approximation of order `L` for inverting `W` with preconditioner `φ`:
`\sum_{k=0}^L (1 - φ * W)^k * φ`. -/
def neumannSeries (W φ : Matrix n n R) (L : ℕ) : Matrix n n R :=
  (∑ k ∈ Finset.range (L + 1), (1 - φ * W) ^ k) * φ

/-- Definitional expansion of `neumannSeries`. -/
theorem neumannSeries_def (W φ : Matrix n n R) (L : ℕ) :
    neumannSeries W φ L = (∑ k ∈ Finset.range (L + 1), (1 - φ * W) ^ k) * φ := by rfl

/-- Zero-order truncated Neumann series reduces to the preconditioner `φ`. -/
@[simp, grind =] theorem neumannSeries_zero (W φ : Matrix n n R) :
    neumannSeries W φ 0 = φ := by
  simp [neumannSeries_def]

/-- Recurrence step for `neumannSeries`: adding the `(L + 1)`-th residual power term. -/
theorem neumannSeries_succ (W φ : Matrix n n R) (L : ℕ) :
    neumannSeries W φ (L + 1) = neumannSeries W φ L + (1 - φ * W) ^ (L + 1) * φ := by
  simp only [neumannSeries_def, Finset.sum_range_succ, Matrix.add_mul]

/-- Truncated Neumann series of the zero matrix scales `φ` by `L + 1`. -/
@[simp, grind =] theorem neumannSeries_zero_left (φ : Matrix n n R) (L : ℕ) :
    neumannSeries (0 : Matrix n n R) φ L = ((L + 1 : ℕ) : Matrix n n R) * φ := by
  simp [neumannSeries_def]

/-- Truncated Neumann series with zero preconditioner vanishes. -/
@[simp, grind =] theorem neumannSeries_zero_right (W : Matrix n n R) (L : ℕ) :
    neumannSeries W 0 L = 0 := by
  simp [neumannSeries_def]

/-- Single Newton–Schulz matrix-inversion step `Z * (2 • 1 - W * Z)`. -/
def newtonStep (W Z : Matrix n n R) : Matrix n n R :=
  Z * (2 • (1 : Matrix n n R) - W * Z)

/-- Definitional expansion of `newtonStep`. -/
theorem newtonStep_def (W Z : Matrix n n R) :
    newtonStep W Z = Z * (2 • (1 : Matrix n n R) - W * Z) := by rfl

/-- Applying `newtonStep` to `0` returns `0`. -/
@[simp, grind =] theorem newtonStep_zero_right (W : Matrix n n R) :
    newtonStep W 0 = 0 := by
  simp [newtonStep_def]

/-- Iterated Newton matrix-inversion sequence starting from `Z₀`. -/
def newtonIter (W Z₀ : Matrix n n R) : ℕ → Matrix n n R
  | 0 => Z₀
  | i + 1 => newtonStep W (newtonIter W Z₀ i)

/-- Initial iterate of `newtonIter`. -/
@[simp, grind =] theorem newtonIter_zero (W Z₀ : Matrix n n R) :
    newtonIter W Z₀ 0 = Z₀ := by rfl

/-- Recursive step of `newtonIter`. -/
@[simp, grind =] theorem newtonIter_succ (W Z₀ : Matrix n n R) (i : ℕ) :
    newtonIter W Z₀ (i + 1) = newtonStep W (newtonIter W Z₀ i) := by rfl

/-- Single third-order Chebyshev matrix-inversion step
`Z * (3 • 1 - W * Z * (3 • 1 - W * Z))`. -/
def chebyshevStep (W Z : Matrix n n R) : Matrix n n R :=
  Z * (3 • (1 : Matrix n n R) - W * Z * (3 • (1 : Matrix n n R) - W * Z))

/-- Definitional expansion of `chebyshevStep`. -/
theorem chebyshevStep_def (W Z : Matrix n n R) :
    chebyshevStep W Z =
      Z * (3 • (1 : Matrix n n R) - W * Z * (3 • (1 : Matrix n n R) - W * Z)) := by rfl

/-- Applying `chebyshevStep` to `0` returns `0`. -/
@[simp, grind =] theorem chebyshevStep_zero_right (W : Matrix n n R) :
    chebyshevStep W 0 = 0 := by
  simp [chebyshevStep_def]

/-- Iterated third-order Chebyshev matrix-inversion sequence starting from `Z₀`. -/
def chebyshevIter (W Z₀ : Matrix n n R) : ℕ → Matrix n n R
  | 0 => Z₀
  | i + 1 => chebyshevStep W (chebyshevIter W Z₀ i)

/-- Initial iterate of `chebyshevIter`. -/
@[simp, grind =] theorem chebyshevIter_zero (W Z₀ : Matrix n n R) :
    chebyshevIter W Z₀ 0 = Z₀ := by rfl

/-- Recursive step of `chebyshevIter`. -/
@[simp, grind =] theorem chebyshevIter_succ (W Z₀ : Matrix n n R) (i : ℕ) :
    chebyshevIter W Z₀ (i + 1) = chebyshevStep W (chebyshevIter W Z₀ i) := by rfl

/-- Nested Neumann iteration `\phi_L^{(i)}` of inception depth `L` and nest index `i`,
initialized at `φ₀` and updated via `φ_{i+1} = neumannSeries W φ_i L`. -/
def nestedNeumann (W φ₀ : Matrix n n R) (L : ℕ) : ℕ → Matrix n n R
  | 0 => φ₀
  | i + 1 => neumannSeries W (nestedNeumann W φ₀ L i) L

/-- Initial iterate of `nestedNeumann`. -/
@[simp, grind =] theorem nestedNeumann_zero (W φ₀ : Matrix n n R) (L : ℕ) :
    nestedNeumann W φ₀ L 0 = φ₀ := by rfl

/-- Recursive step of `nestedNeumann`. -/
@[simp, grind =] theorem nestedNeumann_succ (W φ₀ : Matrix n n R) (L i : ℕ) :
    nestedNeumann W φ₀ L (i + 1) = neumannSeries W (nestedNeumann W φ₀ L i) L := by rfl

/-- Nested Neumann with inception depth `L = 0` remains constant at `φ₀`. -/
@[simp, grind =] theorem nestedNeumann_zero_depth (W φ₀ : Matrix n n R) (i : ℕ) :
    nestedNeumann W φ₀ 0 i = φ₀ := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ih]

/-- Nested Neumann starting from `φ₀ = 0` vanishes at every step. -/
@[simp, grind =] theorem nestedNeumann_zero_right (W : Matrix n n R) (L i : ℕ) :
    nestedNeumann W 0 L i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ih]

/-- Hybrid Chebyshev–Neumann Series (CNS): `T`-order Neumann series preconditioned by `i + 1`
steps of Chebyshev iteration starting from `φ₀`. -/
def chebyshevNeumannSeries (W φ₀ : Matrix n n R) (i T : ℕ) : Matrix n n R :=
  neumannSeries W (chebyshevIter W φ₀ (i + 1)) T

/-- Definitional expansion of `chebyshevNeumannSeries`. -/
theorem chebyshevNeumannSeries_def (W φ₀ : Matrix n n R) (i T : ℕ) :
    chebyshevNeumannSeries W φ₀ i T = neumannSeries W (chebyshevIter W φ₀ (i + 1)) T := by rfl

/-- Hybrid Newton–Neumann Series (NNS): `T`-order Neumann series preconditioned by `i + 1`
steps of Newton iteration starting from `φ₀`. -/
def newtonNeumannSeries (W φ₀ : Matrix n n R) (i T : ℕ) : Matrix n n R :=
  neumannSeries W (newtonIter W φ₀ (i + 1)) T

/-- Definitional expansion of `newtonNeumannSeries`. -/
theorem newtonNeumannSeries_def (W φ₀ : Matrix n n R) (i T : ℕ) :
    newtonNeumannSeries W φ₀ i T = neumannSeries W (newtonIter W φ₀ (i + 1)) T := by rfl

end RingDefs

/-! ### Power-quotient preconditioners, normal-equation solver, and algorithms -/

section AnalyticDefs

variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The paper's power-quotient scalar preconditioner
`\Theta_2(k) = k ‖W^k v‖₂² / ((k + 1) ‖W^{k+1} v‖₂²)`. -/
noncomputable def powerQuotientPrecond (W : Matrix n n 𝕜)
    (v : EuclideanSpace 𝕜 n) (k : ℕ) : ℝ :=
  (k : ℝ) * ‖(W ^ k).toEuclideanLin v‖ ^ 2 /
    ((k + 1 : ℝ) * ‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2)

/-- Definitional expansion of `powerQuotientPrecond`. -/
theorem powerQuotientPrecond_def (W : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) (k : ℕ) :
    powerQuotientPrecond W v k =
      (k : ℝ) * ‖(W ^ k).toEuclideanLin v‖ ^ 2 /
        ((k + 1 : ℝ) * ‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2) := by rfl

/-- Dimensionally homogeneous Rayleigh power-quotient preconditioner
`k ‖W^k v‖₂ / ((k + 1) ‖W^{k+1} v‖₂)` scaling homogeneously of degree `-1` in `W`. -/
noncomputable def rayleighPowerPrecond (W : Matrix n n 𝕜)
    (v : EuclideanSpace 𝕜 n) (k : ℕ) : ℝ :=
  (k : ℝ) * ‖(W ^ k).toEuclideanLin v‖ /
    ((k + 1 : ℝ) * ‖(W ^ (k + 1)).toEuclideanLin v‖)

/-- Definitional expansion of `rayleighPowerPrecond`. -/
theorem rayleighPowerPrecond_def (W : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) (k : ℕ) :
    rayleighPowerPrecond W v k =
      (k : ℝ) * ‖(W ^ k).toEuclideanLin v‖ /
        ((k + 1 : ℝ) * ‖(W ^ (k + 1)).toEuclideanLin v‖) := by rfl

/-- Normal-equation Nested Neumann approximation to `A⁻¹ * B` using `W = Aᴴ * A` and trace
normalization `θ = (W.trace)⁻¹`. -/
noncomputable def nnLinearSystemApprox (A : Matrix n n 𝕜) (B : Matrix n k 𝕜)
    (L i : ℕ) : Matrix n k 𝕜 :=
  nestedNeumann ((Aᴴ * A).trace⁻¹ • (Aᴴ * A)) 1 L (i + 1) *
    ((Aᴴ * A).trace⁻¹ • (Aᴴ * B))

/-- Definitional expansion of `nnLinearSystemApprox`. -/
theorem nnLinearSystemApprox_def (A : Matrix n n 𝕜) (B : Matrix n k 𝕜) (L i : ℕ) :
    nnLinearSystemApprox A B L i =
      nestedNeumann ((Aᴴ * A).trace⁻¹ • (Aᴴ * A)) 1 L (i + 1) *
        ((Aᴴ * A).trace⁻¹ • (Aᴴ * B)) := by rfl

/-- Pure functional loop step of the dense Nested Neumann GPU algorithm (Algorithm 1, with the
corrected scalar trace preconditioner `φ = (W.trace)⁻¹`). -/
noncomputable def alg1DenseNNLoop (Wtilde : Matrix n n 𝕜) (L : ℕ) :
    ℕ → Matrix n n 𝕜
  | 0 => 1
  | j + 1 =>
      (∑ l ∈ Finset.range (L + 1), (1 - alg1DenseNNLoop Wtilde L j * Wtilde) ^ l) *
        alg1DenseNNLoop Wtilde L j

/-- Initial state of `alg1DenseNNLoop`. -/
@[simp, grind =] theorem alg1DenseNNLoop_zero (Wtilde : Matrix n n 𝕜) (L : ℕ) :
    alg1DenseNNLoop Wtilde L 0 = 1 := by rfl

/-- Step relation of `alg1DenseNNLoop`. -/
@[simp, grind =] theorem alg1DenseNNLoop_succ (Wtilde : Matrix n n 𝕜) (L j : ℕ) :
    alg1DenseNNLoop Wtilde L (j + 1) =
      (∑ l ∈ Finset.range (L + 1), (1 - alg1DenseNNLoop Wtilde L j * Wtilde) ^ l) *
        alg1DenseNNLoop Wtilde L j := by rfl

/-- Pure functional model of Algorithm 1 returning an approximation to `W⁻¹` for inception depth
`L` and `i` outer loop iterations, using `φ = (W.trace)⁻¹`. -/
noncomputable def alg1DenseNN (W : Matrix n n 𝕜) (L i : ℕ) : Matrix n n 𝕜 :=
  alg1DenseNNLoop (W.trace⁻¹ • W) L i * (W.trace⁻¹ • (1 : Matrix n n 𝕜))

/-- Definitional expansion of `alg1DenseNN`. -/
theorem alg1DenseNN_def (W : Matrix n n 𝕜) (L i : ℕ) :
    alg1DenseNN W L i = alg1DenseNNLoop (W.trace⁻¹ • W) L i * (W.trace⁻¹ • (1 : Matrix n n 𝕜)) :=
  by rfl

/-- Pure functional loop of Algorithm 2 (binary-factored sparse linear solver) applied to
right-hand side `B` with normalized matrix `Wtilde` and `i` squaring stages. -/
noncomputable def alg2SparseLoop (Wtilde : Matrix n n 𝕜) (B : Matrix n k 𝕜) :
    ℕ → Matrix n k 𝕜
  | 0 => B
  | j + 1 =>
      alg2SparseLoop Wtilde B j + (1 - Wtilde) ^ (2 ^ j) * alg2SparseLoop Wtilde B j

/-- Initial state of `alg2SparseLoop`. -/
@[simp, grind =] theorem alg2SparseLoop_zero (Wtilde : Matrix n n 𝕜) (B : Matrix n k 𝕜) :
    alg2SparseLoop Wtilde B 0 = B := by rfl

/-- Step relation of `alg2SparseLoop`. -/
@[simp, grind =] theorem alg2SparseLoop_succ (Wtilde : Matrix n n 𝕜) (B : Matrix n k 𝕜) (j : ℕ) :
    alg2SparseLoop Wtilde B (j + 1) =
      alg2SparseLoop Wtilde B j + (1 - Wtilde) ^ (2 ^ j) * alg2SparseLoop Wtilde B j := by rfl

/-- Pure functional model of Algorithm 2 solving `W * X = B` via `s` binary squaring stages
using `φ = (W.trace)⁻¹`. -/
noncomputable def alg2SparseFactorizedNS (W : Matrix n n 𝕜) (B : Matrix n k 𝕜)
    (s : ℕ) : Matrix n k 𝕜 :=
  W.trace⁻¹ • alg2SparseLoop (W.trace⁻¹ • W) B s

/-- Definitional expansion of `alg2SparseFactorizedNS`. -/
theorem alg2SparseFactorizedNS_def (W : Matrix n n 𝕜) (B : Matrix n k 𝕜) (s : ℕ) :
    alg2SparseFactorizedNS W B s = W.trace⁻¹ • alg2SparseLoop (W.trace⁻¹ • W) B s := by rfl

end AnalyticDefs

/-! ### Operation-count models -/

section ComplexityDefs

/-- Exact matrix-multiplication count in `alg1DenseNNLoop` for `i` nests of depth `L`: each outer
iteration forms `P = 1 - Z * Wtilde` (`1` multiply), computes powers `P^2, ..., P^L` (`L - 1`
multiplies when `L ≥ 1`, or `0` when `L = 0`), and updates `Z = S * Z` (`1` multiply). -/
def denseNNMatMuls (i L : ℕ) : ℕ :=
  if L = 0 then 0 else i * (L + 1)

/-- Definitional expansion of `denseNNMatMuls`. -/
theorem denseNNMatMuls_def (i L : ℕ) :
    denseNNMatMuls i L = if L = 0 then 0 else i * (L + 1) := by rfl

/-- Scalar operation count for dense Nested Neumann (`N` dimension, `i` nests, depth `L`):
`i * (L + 1)` matrix multiplications (`N^3`) and `i * (L + 1)` matrix additions (`N^2`).
This models Eq. (47) (`nestedNeumann.tex:552`, `i * (L + 1) * N ^ 3 + i * (L + 1) * N ^ 2`) for
positive inception depth `1 ≤ L` (`denseNNOps_eq_matMuls`), whereas `denseNNMatMuls i 0 = 0`. -/
def denseNNOps (N i L : ℕ) : ℕ :=
  i * (L + 1) * N ^ 3 + i * (L + 1) * N ^ 2

/-- Definitional expansion of `denseNNOps`. -/
theorem denseNNOps_def (N i L : ℕ) :
    denseNNOps N i L = i * (L + 1) * N ^ 3 + i * (L + 1) * N ^ 2 := by rfl

/-- Scalar operation count for stored dense factorized Neumann series of `s = log₂(γ + 1)`
factors: `2 * s * N^3 + (s + 1) * N^2`. -/
def denseFactorizedNSOps (N s : ℕ) : ℕ :=
  2 * s * N ^ 3 + (s + 1) * N ^ 2

/-- Definitional expansion of `denseFactorizedNSOps`. -/
theorem denseFactorizedNSOps_def (N s : ℕ) :
    denseFactorizedNSOps N s = 2 * s * N ^ 3 + (s + 1) * N ^ 2 := by rfl

/-- Matrix-multiplication count for memory-free sparse factorized Neumann series of `s` factors
when recomputing `P^(2^k)` by repeated squaring from `P = 1 - φ * Wtilde` (`s ≥ 1`):
`1` multiply for `P`, `(∑ k ∈ range s, k)` squarings for `P^(2^k)`, and `s` multiplies by the
factored terms (including final preconditioning). -/
def sparseFactorizedNSMatMuls (s : ℕ) : ℕ :=
  if s = 0 then 1 else 1 + s + s * (s - 1) / 2

/-- Definitional expansion of `sparseFactorizedNSMatMuls`. -/
theorem sparseFactorizedNSMatMuls_def (s : ℕ) :
    sparseFactorizedNSMatMuls s = if s = 0 then 1 else 1 + s + s * (s - 1) / 2 := by rfl

/-- Scalar operation count for memory-free sparse factorized Neumann series of `s` factors on
`N × N` matrices: `sparseFactorizedNSMatMuls s` matrix multiplications (`N^3`) and `s + 1` matrix
additions (`N^2`: `1` for `P = 1 - φ * Wtilde` and `s` additions for `1 + P^(2^k)`). -/
def sparseFactorizedNSOps (N s : ℕ) : ℕ :=
  sparseFactorizedNSMatMuls s * N ^ 3 + (s + 1) * N ^ 2

/-- Definitional expansion of `sparseFactorizedNSOps`. -/
theorem sparseFactorizedNSOps_def (N s : ℕ) :
    sparseFactorizedNSOps N s = sparseFactorizedNSMatMuls s * N ^ 3 + (s + 1) * N ^ 2 := by rfl

end ComplexityDefs

end Papers.arxiv_2212_02406
