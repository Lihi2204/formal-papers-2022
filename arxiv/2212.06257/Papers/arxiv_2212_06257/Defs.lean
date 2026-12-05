module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v1), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Centrality.Betweenness
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Complex Networks with Complex Weights: Core Definitions

Canonical definitions for Böttcher and Porter, *Complex networks with complex weights*
(`arXiv:2212.06257v1`).

## Main declarations

- `IsSupportedOnAdj`, `HasZeroDiagonal`: structural support conditions on complex weight matrices.
- `nodeDegree`, `degreeMatrix`, `combinatorialLaplacian`, `classicalWalkHamiltonian`,
  `quantumWalkHamiltonian`: graph Laplacians and random-walk Hamiltonians.
- `IsBalancedWeight`: balanced-weight conservation condition.
- `ctrwTrajectory`, `degrootField`, `weightedDegrootField`, `ctqwTrajectory`,
  `quantumOccupationProb`: continuous-time random walks, DeGroot consensus, and quantum walks.
- `schrodingerLoheField`, `weightedSchrodingerLoheHam`: unweighted and complex-weighted
  Schrödinger–Lohe dynamics.
- `classicalConsensusOrder`, `quantumConsensusOrderSq`: classical and quantum consensus order
  parameters.
- `nodeStrength`, `normNodeStrength`, `weightedNearestNeighborDegree`, `localClusteringCoeff`,
  `maxEdgeWeightNorm`, `complexLocalClusteringCoeff`: local network measures in the complex domain.
- `walkWeightSum`, `graphEnergy`, `HasWeakPerronFrobenius`, `HasStrongPerronFrobenius`:
  walk-weight sums, graph energy, and weak/strong Perron–Frobenius properties.
- `geodesicBetweenness`, `geodesicCloseness`, `absorbingQuantumHam`, `hermitianizedAbsorbingHam`,
  `qwBetweenness`, `qwMeanFirstPassageTime`, `qwCloseness`: geodesic and quantum random-walk
  betweenness and closeness centralities.

## Source correspondence

- `cplx-weights.tex`, Sections II–VII (`sec:compl_weights`,
  `sec:local_measures`, `sec:matrix_powers_walks`, `sec:graph_energy`, `sec:pf_eig_cen`,
  `sec:bet_clo_cent`) and Appendices A–E (`app:quantum_synch`, `app:eigenvalue_distr`,
  `app:ER_graph_energy`, `app:strong_perron_frobenius`, `app:betweenness_closeness`).

## Formalization notes

None in definitions; compiled discrepancies in Section II Eq. (11), Section III (line 365 and
Fig. 3 / Eq. (20) cube-root branch range), Section VI Eqs. (25)–(26), Appendix B (line 700 and
Eq. (B3)), Appendix D Eq. (D2), and Appendix E Eq. (E2) are analyzed and repaired in downstream
modules and `Papers/arxiv_2212_06257/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2212_06257

open scoped BigOperators ComplexConjugate Matrix

public section

section GraphMatrices

variable {V : Type*}

/-- A complex weight matrix `W` has zero diagonal (`w_{ii} = 0`, no self-weights). -/
def HasZeroDiagonal (W : Matrix V V ℂ) : Prop :=
  ∀ i : V, W i i = 0

/-- A complex weight matrix `W` is supported on an adjacency matrix `A`. -/
def IsSupportedOnAdj {R : Type*} [Zero R] (A : Matrix V V R) (W : Matrix V V ℂ) : Prop :=
  ∀ i j : V, A i j = 0 → W i j = 0

/-- Polar representation of a complex weight matrix `W i j = r i j * exp (I * φ i j)`. -/
def IsPolarWeight (W : Matrix V V ℂ) (r φ : V → V → ℝ) : Prop :=
  ∀ i j : V, W i j = (r i j : ℂ) * Complex.exp (Complex.I * (φ i j : ℂ))

/-- Out-degree `k_i = ∑ j, A i j` of node `i` for an adjacency matrix `A`. -/
def nodeDegree [Fintype V] {R : Type*} [AddCommMonoid R] (A : Matrix V V R) (i : V) : R :=
  ∑ j : V, A i j

/-- Diagonal degree matrix `D = diag(k_1, ..., k_N)` associated with `A`. -/
def degreeMatrix [Fintype V] [DecidableEq V] {R : Type*} [AddCommMonoid R]
    (A : Matrix V V R) : Matrix V V R :=
  Matrix.diagonal (nodeDegree A)

/-- Combinatorial graph Laplacian `L = D - A`. -/
def combinatorialLaplacian [Fintype V] [DecidableEq V] {R : Type*} [AddCommGroup R]
    (A : Matrix V V R) : Matrix V V R :=
  degreeMatrix A - A

/-- Classical random-walk Hamiltonian `H_c = 1 - W`. -/
def classicalWalkHamiltonian [DecidableEq V] {R : Type*} [Ring R]
    (W : Matrix V V R) : Matrix V V R :=
  1 - W

/-- Continuous-time quantum walk Hamiltonian `H_q = -W`. -/
def quantumWalkHamiltonian {R : Type*} [Neg R] (W : Matrix V V R) : Matrix V V R :=
  -W

/-- A weight matrix `W` is balanced if each node's out-weight sum equals its in-weight sum. -/
def IsBalancedWeight [Fintype V] {R : Type*} [AddCommMonoid R] (W : Matrix V V R) : Prop :=
  ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i

theorem hasZeroDiagonal_def (W : Matrix V V ℂ) :
    HasZeroDiagonal W ↔ ∀ i : V, W i i = 0 := by
  unfold HasZeroDiagonal; rfl

theorem isSupportedOnAdj_def {R : Type*} [Zero R] (A : Matrix V V R) (W : Matrix V V ℂ) :
    IsSupportedOnAdj A W ↔ ∀ i j : V, A i j = 0 → W i j = 0 := by
  unfold IsSupportedOnAdj; rfl

theorem isPolarWeight_def (W : Matrix V V ℂ) (r φ : V → V → ℝ) :
    IsPolarWeight W r φ ↔
      ∀ i j : V, W i j = (r i j : ℂ) * Complex.exp (Complex.I * (φ i j : ℂ)) := by
  unfold IsPolarWeight; rfl

theorem nodeDegree_def [Fintype V] {R : Type*} [AddCommMonoid R] (A : Matrix V V R) (i : V) :
    nodeDegree A i = ∑ j : V, A i j := by
  unfold nodeDegree; rfl

theorem degreeMatrix_def [Fintype V] [DecidableEq V] {R : Type*} [AddCommMonoid R]
    (A : Matrix V V R) :
    degreeMatrix A = Matrix.diagonal (nodeDegree A) := by
  unfold degreeMatrix; rfl

@[simp]
theorem degreeMatrix_apply [Fintype V] [DecidableEq V] {R : Type*} [AddCommMonoid R]
    (A : Matrix V V R) (i j : V) :
    degreeMatrix A i j = if i = j then nodeDegree A i else 0 := by
  unfold degreeMatrix
  exact Matrix.diagonal_apply (nodeDegree A) i j

theorem combinatorialLaplacian_def [Fintype V] [DecidableEq V] {R : Type*} [AddCommGroup R]
    (A : Matrix V V R) :
    combinatorialLaplacian A = degreeMatrix A - A := by
  unfold combinatorialLaplacian; rfl

@[simp]
theorem combinatorialLaplacian_apply [Fintype V] [DecidableEq V] {R : Type*} [AddCommGroup R]
    (A : Matrix V V R) (i j : V) :
    combinatorialLaplacian A i j = (if i = j then nodeDegree A i else 0) - A i j := by
  unfold combinatorialLaplacian
  simp

theorem classicalWalkHamiltonian_def [DecidableEq V] {R : Type*} [Ring R]
    (W : Matrix V V R) :
    classicalWalkHamiltonian W = 1 - W := by
  unfold classicalWalkHamiltonian; rfl

@[simp]
theorem classicalWalkHamiltonian_apply [DecidableEq V] {R : Type*} [Ring R]
    (W : Matrix V V R) (i j : V) :
    classicalWalkHamiltonian W i j = (if i = j then 1 else 0) - W i j := by
  unfold classicalWalkHamiltonian
  simp [Matrix.one_apply]

theorem quantumWalkHamiltonian_def {R : Type*} [Neg R] (W : Matrix V V R) :
    quantumWalkHamiltonian W = -W := by
  unfold quantumWalkHamiltonian; rfl

@[simp]
theorem quantumWalkHamiltonian_apply {R : Type*} [Neg R] (W : Matrix V V R) (i j : V) :
    quantumWalkHamiltonian W i j = -W i j := by
  unfold quantumWalkHamiltonian; rfl

theorem isBalancedWeight_def [Fintype V] {R : Type*} [AddCommMonoid R]
    (W : Matrix V V R) :
    IsBalancedWeight W ↔ ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i := by
  unfold IsBalancedWeight; rfl

end GraphMatrices

section DynamicsAndConsensus

variable {V : Type*}

/-- Solution `x(t) = exp(t (W - 1)) x(0)` to the linear diffusion / random-walk ODE
`dx/dt = (W - 1) x = -H_c x`. -/
noncomputable def ctrwTrajectory [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  NormedSpace.exp (t • (W - 1)) *ᵥ x₀

/-- Vector field `i ↦ ∑ j, A i j * (x j - x i)` of the continuous-time DeGroot consensus model. -/
def degrootField [Fintype V] {R : Type*} [Ring R]
    (A : Matrix V V R) (x : V → R) (i : V) : R :=
  ∑ j : V, A i j * (x j - x i)

/-- Vector field `i ↦ ∑ j, W i j * (x j - x i)` of the weighted DeGroot consensus model. -/
def weightedDegrootField [Fintype V] {R : Type*} [Ring R]
    (W : Matrix V V R) (x : V → R) (i : V) : R :=
  ∑ j : V, W i j * (x j - x i)

/-- Unitary CTQW state evolution `|ψ(t)⟩ = exp(-i t H_q) |ψ(0)⟩` solving `i d|ψ⟩/dt = H_q |ψ⟩`. -/
noncomputable def ctqwTrajectory [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (ψ₀ : V → ℂ) (t : ℝ) : V → ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *ᵥ ψ₀

/-- Finite-horizon time average `T⁻¹ ∫_0^T |⟨j|ψ(t)⟩|^2 dt` of node-`j` occupation probability. -/
noncomputable def finiteTimeOccupation [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (ψ₀ : V → ℂ) (j : V) (T : ℝ) : ℝ :=
  T⁻¹ * intervalIntegral (fun t ↦ Complex.normSq (ctqwTrajectory H ψ₀ t j)) 0 T
    MeasureTheory.volume

/-- Infinite-time mean occupation probability `π_j = lim_{T → ∞} T⁻¹ ∫_0^T |ψ_j(t)|^2 dt`
(spectral formula on the orthonormal eigenbasis of a Hermitian Hamiltonian `H`). -/
noncomputable def quantumOccupationProb [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (ψ₀ : V → ℂ) (j : V) : ℝ :=
  ∑ m : V, ∑ n : V,
    if hH.eigenvalues m = hH.eigenvalues n then
      ((∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
        star (∑ k : V, star ((hH.eigenvectorBasis n).ofLp k) * ψ₀ k) *
        (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis n).ofLp j)).re
    else 0

/-- Vector field `i ↦ ∑ j, A i j • (ψ j - ⟨ψ j | ψ i⟩ • ψ i)` of the unweighted
Schrödinger–Lohe consensus dynamics on `V → (H → ℂ)`. -/
def schrodingerLoheField [Fintype V] {H : Type*} [Fintype H]
    (A : Matrix V V ℝ) (ψ : V → H → ℂ) (i : V) : H → ℂ :=
  ∑ j : V, (A i j : ℂ) •
    (ψ j - (∑ α : H, star (ψ j α) * ψ i α) • ψ i)

/-- Weighted Schrödinger–Lohe Hamiltonian matrix `(H_q)_i` acting on `H → ℂ` for a state
configuration `ψ : V → H → ℂ`. -/
def weightedSchrodingerLoheHam [Fintype V] {H : Type*}
    (W : Matrix V V ℂ) (ψ : V → H → ℂ) (i : V) : Matrix H H ℂ :=
  Complex.I • ∑ j : V,
    (W j i • Matrix.vecMulVec (ψ j) (star (ψ i)) -
      W i j • Matrix.vecMulVec (ψ i) (star (ψ j)))

/-- Classical consensus order parameter `r_c(x, x*) = 1 - (2 N x*)⁻¹ ∑ i |x_i - x*|`. -/
noncomputable def classicalConsensusOrder [Fintype V]
    (x : V → ℝ) (xStar : ℝ) : ℝ :=
  1 - (1 / (2 * (Fintype.card V : ℝ) * xStar)) * ∑ i : V, |x i - xStar|

/-- Squared quantum consensus order parameter `r_q^2(ψ) = 1 - (2 N^2)⁻¹ ∑_{i,j} ‖ψ_i - ψ_j‖^2`. -/
noncomputable def quantumConsensusOrderSq [Fintype V] {H : Type*} [Fintype H]
    (ψ : V → H → ℂ) : ℝ :=
  1 - (1 / (2 * (Fintype.card V : ℝ) ^ 2)) *
    ∑ i : V, ∑ j : V, ∑ α : H, Complex.normSq (ψ i α - ψ j α)

theorem ctrwTrajectory_def [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℝ) :
    ctrwTrajectory W x₀ t = NormedSpace.exp (t • (W - 1)) *ᵥ x₀ := by
  unfold ctrwTrajectory; rfl

theorem degrootField_def [Fintype V] {R : Type*} [Ring R]
    (A : Matrix V V R) (x : V → R) (i : V) :
    degrootField A x i = ∑ j : V, A i j * (x j - x i) := by
  unfold degrootField; rfl

theorem weightedDegrootField_def [Fintype V] {R : Type*} [Ring R]
    (W : Matrix V V R) (x : V → R) (i : V) :
    weightedDegrootField W x i = ∑ j : V, W i j * (x j - x i) := by
  unfold weightedDegrootField; rfl

theorem ctqwTrajectory_def [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (ψ₀ : V → ℂ) (t : ℝ) :
    ctqwTrajectory H ψ₀ t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *ᵥ ψ₀ := by
  unfold ctqwTrajectory; rfl

theorem finiteTimeOccupation_def [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (ψ₀ : V → ℂ) (j : V) (T : ℝ) :
    finiteTimeOccupation H ψ₀ j T =
      T⁻¹ * intervalIntegral (fun t ↦ Complex.normSq (ctqwTrajectory H ψ₀ t j)) 0 T
        MeasureTheory.volume := by
  unfold finiteTimeOccupation; rfl

theorem quantumOccupationProb_def [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (ψ₀ : V → ℂ) (j : V) :
    quantumOccupationProb hH ψ₀ j =
      ∑ m : V, ∑ n : V,
        if hH.eigenvalues m = hH.eigenvalues n then
          ((∑ k : V, star ((hH.eigenvectorBasis m).ofLp k) * ψ₀ k) *
            star (∑ k : V, star ((hH.eigenvectorBasis n).ofLp k) * ψ₀ k) *
            (hH.eigenvectorBasis m).ofLp j * star ((hH.eigenvectorBasis n).ofLp j)).re
        else 0 := by
  unfold quantumOccupationProb; rfl

theorem schrodingerLoheField_def [Fintype V] {H : Type*} [Fintype H]
    (A : Matrix V V ℝ) (ψ : V → H → ℂ) (i : V) :
    schrodingerLoheField A ψ i =
      ∑ j : V, (A i j : ℂ) • (ψ j - (∑ α : H, star (ψ j α) * ψ i α) • ψ i) := by
  unfold schrodingerLoheField; rfl

theorem weightedSchrodingerLoheHam_def [Fintype V] {H : Type*}
    (W : Matrix V V ℂ) (ψ : V → H → ℂ) (i : V) :
    weightedSchrodingerLoheHam W ψ i =
      Complex.I • ∑ j : V,
        (W j i • Matrix.vecMulVec (ψ j) (star (ψ i)) -
          W i j • Matrix.vecMulVec (ψ i) (star (ψ j))) := by
  unfold weightedSchrodingerLoheHam; rfl

theorem classicalConsensusOrder_def [Fintype V] (x : V → ℝ) (xStar : ℝ) :
    classicalConsensusOrder x xStar =
      1 - (1 / (2 * (Fintype.card V : ℝ) * xStar)) * ∑ i : V, |x i - xStar| := by
  unfold classicalConsensusOrder; rfl

theorem quantumConsensusOrderSq_def [Fintype V] {H : Type*} [Fintype H]
    (ψ : V → H → ℂ) :
    quantumConsensusOrderSq ψ =
      1 - (1 / (2 * (Fintype.card V : ℝ) ^ 2)) *
        ∑ i : V, ∑ j : V, ∑ α : H, Complex.normSq (ψ i α - ψ j α) := by
  unfold quantumConsensusOrderSq; rfl

end DynamicsAndConsensus

section LocalMeasuresAndSpectrum

variable {V : Type*}

/-- Complex node strength `s_i = ∑ j, W i j`. -/
def nodeStrength [Fintype V] {R : Type*} [AddCommMonoid R]
    (W : Matrix V V R) (i : V) : R :=
  ∑ j : V, W i j

/-- Normalized complex node strength `s̄_i = s_i / k_i`. -/
noncomputable def normNodeStrength [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (i : V) : ℂ :=
  nodeStrength W i / ((nodeDegree A i : ℝ) : ℂ)

/-- Complex weighted nearest-neighbor degree `k_{nn,i}^w = s_i⁻¹ ∑ j, W i j * k_j`. -/
noncomputable def weightedNearestNeighborDegree [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (i : V) : ℂ :=
  (nodeStrength W i)⁻¹ * ∑ j : V, W i j * ((nodeDegree A j : ℝ) : ℂ)

/-- Unweighted local clustering coefficient `c_i` (`0` when `k_i < 2`, else
`(k_i (k_i - 1))⁻¹ ∑_{j,k} A i j * A j k * A k i`). -/
noncomputable def localClusteringCoeff [Fintype V]
    (A : Matrix V V ℝ) (i : V) : ℝ :=
  if nodeDegree A i < 2 then 0
  else (1 / (nodeDegree A i * (nodeDegree A i - 1))) *
    ∑ j : V, ∑ k : V, A i j * A j k * A k i

/-- Principal complex cube root `z^(1/3)` with `0^(1/3) = 0`. -/
noncomputable def principalCubeRoot (z : ℂ) : ℂ :=
  if z = 0 then 0 else z ^ ((1 : ℂ) / 3)

/-- Maximum edge-weight magnitude `w_max = max_{u, v} ‖W_{uv}‖` (`0` if `V` is empty). -/
noncomputable def maxEdgeWeightNorm [Fintype V] (W : Matrix V V ℂ) : ℝ :=
  (((Finset.univ : Finset (V × V)).sup fun p ↦ ‖W p.1 p.2‖₊ : NNReal) : ℝ)

/-- Complex weighted local clustering coefficient `c_i^w` normalized by `w_max`. -/
noncomputable def complexLocalClusteringCoeff [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (wMax : ℝ) (i : V) : ℂ :=
  if nodeDegree A i < 2 then 0
  else (1 / (((nodeDegree A i : ℝ) : ℂ) * (((nodeDegree A i : ℝ) : ℂ) - 1))) *
    ∑ j : V, ∑ k : V,
      principalCubeRoot
        ((W i j / (wMax : ℂ)) * (W j k / (wMax : ℂ)) * (W k i / (wMax : ℂ)))

/-- Sum over all length-`(m + 1)` walks from `i` to `j` of edge-weight products. -/
def walkWeightSum [Fintype V] {R : Type*} [CommRing R]
    (W : Matrix V V R) (m : ℕ) (i j : V) : R :=
  ∑ p : Fin m → V,
    if hm : m = 0 then W i j
    else
      W i (p ⟨0, Nat.pos_of_ne_zero hm⟩) *
        (∏ r : Fin (m - 1),
          W (p ⟨r.1, by omega⟩) (p ⟨r.1 + 1, by omega⟩)) *
        W (p ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm) zero_lt_one⟩) j

/-- Graph energy `E(G) = ∑ i, |λ_i|` of a Hermitian complex weight matrix `W`. -/
noncomputable def graphEnergy [Fintype V] [DecidableEq V]
    {W : Matrix V V ℂ} (hW : W.IsHermitian) : ℝ :=
  ∑ i : V, |hW.eigenvalues i|

/-- The weak Perron–Frobenius property for a complex matrix `W`: there exists an algebraically
and geometrically simple positive eigenvalue `λ₁ > 0` with strictly positive right eigenvector
`v₁ > 0` such that `‖μ‖ ≤ λ₁` for every complex eigenvalue `μ` of `W`. -/
def HasWeakPerronFrobenius [Fintype V] [DecidableEq V] (W : Matrix V V ℂ) : Prop :=
  ∃ (lam₁ : ℝ) (v₁ : V → ℝ),
    0 < lam₁ ∧
    (∀ i : V, 0 < v₁ i) ∧
    W *ᵥ (fun i ↦ (v₁ i : ℂ)) = (lam₁ : ℂ) • (fun i ↦ (v₁ i : ℂ)) ∧
    W.charpoly.rootMultiplicity (lam₁ : ℂ) = 1 ∧
    (∀ (μ : ℂ) (z : V → ℂ), z ≠ 0 → W *ᵥ z = μ • z → ‖μ‖ ≤ lam₁) ∧
    (∀ z : V → ℂ, W *ᵥ z = (lam₁ : ℂ) • z → ∃ c : ℂ, z = c • (fun i ↦ (v₁ i : ℂ)))

/-- The strong Perron–Frobenius property for a complex matrix `W`: there exists an algebraically
and geometrically simple positive eigenvalue `λ₁ > 0` with strictly positive right eigenvector
`v₁ > 0` such that `‖μ‖ < λ₁` for every complex eigenvalue `μ ≠ λ₁` of `W`. -/
def HasStrongPerronFrobenius [Fintype V] [DecidableEq V] (W : Matrix V V ℂ) : Prop :=
  ∃ (lam₁ : ℝ) (v₁ : V → ℝ),
    0 < lam₁ ∧
    (∀ i : V, 0 < v₁ i) ∧
    W *ᵥ (fun i ↦ (v₁ i : ℂ)) = (lam₁ : ℂ) • (fun i ↦ (v₁ i : ℂ)) ∧
    W.charpoly.rootMultiplicity (lam₁ : ℂ) = 1 ∧
    (∀ (μ : ℂ) (z : V → ℂ), z ≠ 0 → W *ᵥ z = μ • z → μ ≠ (lam₁ : ℂ) → ‖μ‖ < lam₁) ∧
    (∀ z : V → ℂ, W *ᵥ z = (lam₁ : ℂ) • z → ∃ c : ℂ, z = c • (fun i ↦ (v₁ i : ℂ)))

theorem hasWeakPerronFrobenius_def [Fintype V] [DecidableEq V] (W : Matrix V V ℂ) :
    HasWeakPerronFrobenius W ↔
      ∃ (lam₁ : ℝ) (v₁ : V → ℝ),
        0 < lam₁ ∧
        (∀ i : V, 0 < v₁ i) ∧
        W *ᵥ (fun i ↦ (v₁ i : ℂ)) = (lam₁ : ℂ) • (fun i ↦ (v₁ i : ℂ)) ∧
        W.charpoly.rootMultiplicity (lam₁ : ℂ) = 1 ∧
        (∀ (μ : ℂ) (z : V → ℂ), z ≠ 0 → W *ᵥ z = μ • z → ‖μ‖ ≤ lam₁) ∧
        (∀ z : V → ℂ, W *ᵥ z = (lam₁ : ℂ) • z → ∃ c : ℂ, z = c • (fun i ↦ (v₁ i : ℂ))) := by
  unfold HasWeakPerronFrobenius; rfl

theorem hasStrongPerronFrobenius_def [Fintype V] [DecidableEq V] (W : Matrix V V ℂ) :
    HasStrongPerronFrobenius W ↔
      ∃ (lam₁ : ℝ) (v₁ : V → ℝ),
        0 < lam₁ ∧
        (∀ i : V, 0 < v₁ i) ∧
        W *ᵥ (fun i ↦ (v₁ i : ℂ)) = (lam₁ : ℂ) • (fun i ↦ (v₁ i : ℂ)) ∧
        W.charpoly.rootMultiplicity (lam₁ : ℂ) = 1 ∧
        (∀ (μ : ℂ) (z : V → ℂ), z ≠ 0 → W *ᵥ z = μ • z → μ ≠ (lam₁ : ℂ) → ‖μ‖ < lam₁) ∧
        (∀ z : V → ℂ, W *ᵥ z = (lam₁ : ℂ) • z → ∃ c : ℂ, z = c • (fun i ↦ (v₁ i : ℂ))) := by
  unfold HasStrongPerronFrobenius; rfl

theorem nodeStrength_def [Fintype V] {R : Type*} [AddCommMonoid R]
    (W : Matrix V V R) (i : V) :
    nodeStrength W i = ∑ j : V, W i j := by
  unfold nodeStrength; rfl

theorem normNodeStrength_def [Fintype V] (A : Matrix V V ℝ) (W : Matrix V V ℂ) (i : V) :
    normNodeStrength A W i = nodeStrength W i / ((nodeDegree A i : ℝ) : ℂ) := by
  unfold normNodeStrength; rfl

theorem weightedNearestNeighborDegree_def [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (i : V) :
    weightedNearestNeighborDegree A W i =
      (nodeStrength W i)⁻¹ * ∑ j : V, W i j * ((nodeDegree A j : ℝ) : ℂ) := by
  unfold weightedNearestNeighborDegree; rfl

theorem localClusteringCoeff_def [Fintype V] (A : Matrix V V ℝ) (i : V) :
    localClusteringCoeff A i =
      if nodeDegree A i < 2 then 0
      else (1 / (nodeDegree A i * (nodeDegree A i - 1))) *
        ∑ j : V, ∑ k : V, A i j * A j k * A k i := by
  unfold localClusteringCoeff; rfl

theorem principalCubeRoot_zero : principalCubeRoot 0 = 0 := by
  unfold principalCubeRoot; simp

theorem principalCubeRoot_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    principalCubeRoot z = z ^ ((1 : ℂ) / 3) := by
  unfold principalCubeRoot; simp [hz]

theorem maxEdgeWeightNorm_def [Fintype V] (W : Matrix V V ℂ) :
    maxEdgeWeightNorm W =
      (((Finset.univ : Finset (V × V)).sup fun p ↦ ‖W p.1 p.2‖₊ : NNReal) : ℝ) := by
  unfold maxEdgeWeightNorm; rfl

theorem complexLocalClusteringCoeff_def [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (wMax : ℝ) (i : V) :
    complexLocalClusteringCoeff A W wMax i =
      if nodeDegree A i < 2 then 0
      else (1 / (((nodeDegree A i : ℝ) : ℂ) * (((nodeDegree A i : ℝ) : ℂ) - 1))) *
        ∑ j : V, ∑ k : V,
          principalCubeRoot
            ((W i j / (wMax : ℂ)) * (W j k / (wMax : ℂ)) * (W k i / (wMax : ℂ))) := by
  unfold complexLocalClusteringCoeff; rfl

theorem walkWeightSum_def [Fintype V] {R : Type*} [CommRing R]
    (W : Matrix V V R) (m : ℕ) (i j : V) :
    walkWeightSum W m i j =
      ∑ p : Fin m → V,
        if hm : m = 0 then W i j
        else
          W i (p ⟨0, Nat.pos_of_ne_zero hm⟩) *
            (∏ r : Fin (m - 1),
              W (p ⟨r.1, by omega⟩) (p ⟨r.1 + 1, by omega⟩)) *
            W (p ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm) zero_lt_one⟩) j := by
  unfold walkWeightSum; rfl

theorem graphEnergy_def [Fintype V] [DecidableEq V]
    {W : Matrix V V ℂ} (hW : W.IsHermitian) :
    graphEnergy hW = ∑ i : V, |hW.eigenvalues i| := by
  unfold graphEnergy; rfl

end LocalMeasuresAndSpectrum

section Centralities

variable {V : Type*}

/-- Normalized geodesic betweenness centrality `c_B(i)` of node `i` in `G` (Eq. (27)). -/
noncomputable def geodesicBetweenness [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) : ℝ :=
  let N : ℝ := Fintype.card V
  (1 / ((N - 1) * (N - 2))) *
    ∑ j ∈ Finset.univ.filter (· ≠ i),
      ∑ k ∈ Finset.univ.filter (· ≠ i),
        if G.shortestPathCount j k = 0 then 0
        else (G.shortestPathThroughCount j k i : ℝ) / (G.shortestPathCount j k : ℝ)

/-- Geodesic closeness centrality `c(i) = (N - 1) / ∑_{j ≠ i} d_{ij}` of node `i` in `G`
(Eq. (28)), computed using the extended geodesic distance `G.edist` so unreachable pairs have
`d_{ij} = ∞` (`⊤ : ℕ∞`, giving `c(i) = 0`) and `N ≤ 1` gives `0`. -/
noncomputable def geodesicCloseness [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) : ℝ :=
  let s : ℕ∞ := ∑ j ∈ Finset.univ.filter (· ≠ i), G.edist i j
  if s = ⊤ ∨ s = 0 then 0
  else ((Fintype.card V : ℝ) - 1) / (s.toNat : ℝ)

/-- Absorbing quantum random-walk Hamiltonian `(H_ℓ)^a_q` with column `ℓ` zeroed out
(Appendix E, Eq. (E1)). -/
def absorbingQuantumHam [DecidableEq V] (H : Matrix V V ℂ) (l : V) : Matrix V V ℂ :=
  fun i j ↦ if j = l then 0 else H i j

/-- Hermitianized absorbing Hamiltonian `(H̃_ℓ)^a_q` obtained from the lower triangle of
`(H_ℓ)^a_q` (matching Hermitian eigensolver convention). -/
def hermitianizedAbsorbingHam [LinearOrder V] (H : Matrix V V ℂ) (l : V) : Matrix V V ℂ :=
  fun i j ↦
    if i = j then ((absorbingQuantumHam H l i i).re : ℂ)
    else if j < i then absorbingQuantumHam H l i j
    else star (absorbingQuantumHam H l j i)

/-- Regularized quantum random-walk betweenness centrality `τ_j(s)` with uniform initial state
`|ψ(0)⟩ = N^{-1/2} (1, ..., 1)^T` (Appendix E, Eq. (E2)). -/
noncomputable def qwBetweenness [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (j : V) : ℝ :=
  let N : ℝ := Fintype.card V
  let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt N)⁻¹ : ℝ)
  (1 / (N * (N - 1))) *
    ∑ l : V, ∑ m : V, ∑ n : V,
      let e := (hHerm l).eigenvectorBasis
      let lam := (hHerm l).eigenvalues
      (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
        star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
        (e m).ofLp j * star ((e n).ofLp j)) /
        ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re

/-- Quantum random-walk mean first-passage time `h_ℓ` (Appendix E, Eq. (E4)). -/
noncomputable def qwMeanFirstPassageTime [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hH : H.IsHermitian)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (l : V) : ℝ :=
  let N : ℝ := Fintype.card V
  let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt N)⁻¹ : ℝ)
  (1 / (N - 1)) * ∑ j : V,
    (∑ m : V, ∑ n : V,
      let e := (hHerm l).eigenvectorBasis
      let lam := (hHerm l).eigenvalues
      (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
        star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
        (e m).ofLp j * star ((e n).ofLp j)) /
        ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) +
  (1 / N) * (quantumOccupationProb hH ψ₀ l)⁻¹

/-- Quantum random-walk closeness centrality `h_ℓ⁻¹`. -/
noncomputable def qwCloseness [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hH : H.IsHermitian)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (l : V) : ℝ :=
  (qwMeanFirstPassageTime H hH hHerm s l)⁻¹

@[simp]
theorem absorbingQuantumHam_apply [DecidableEq V] (H : Matrix V V ℂ) (l i j : V) :
    absorbingQuantumHam H l i j = if j = l then 0 else H i j := by
  unfold absorbingQuantumHam; rfl

theorem geodesicBetweenness_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) :
    geodesicBetweenness G i =
      let N : ℝ := Fintype.card V
      (1 / ((N - 1) * (N - 2))) *
        ∑ j ∈ Finset.univ.filter (· ≠ i),
          ∑ k ∈ Finset.univ.filter (· ≠ i),
            if G.shortestPathCount j k = 0 then 0
            else (G.shortestPathThroughCount j k i : ℝ) / (G.shortestPathCount j k : ℝ) := by
  unfold geodesicBetweenness; rfl

theorem geodesicCloseness_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (i : V) :
    geodesicCloseness G i =
      let s : ℕ∞ := ∑ j ∈ Finset.univ.filter (· ≠ i), G.edist i j
      if s = ⊤ ∨ s = 0 then 0
      else ((Fintype.card V : ℝ) - 1) / (s.toNat : ℝ) := by
  unfold geodesicCloseness; rfl

/-- `geodesicCloseness G i` vanishes when `V` has at most one vertex. -/
theorem geodesicCloseness_eq_zero_of_card_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) (hcard : Fintype.card V ≤ 1) :
    geodesicCloseness G i = 0 := by
  rw [geodesicCloseness_def]
  have hempty : Finset.univ.filter (· ≠ i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hne
    have h1lt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨j, i, hne⟩
    omega
  simp [hempty]

/-- `geodesicCloseness G i` vanishes when some vertex is unreachable from `i` in `G`. -/
theorem geodesicCloseness_eq_zero_of_not_reachable [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) (hnreach : ¬ ∀ j : V, G.Reachable i j) :
    geodesicCloseness G i = 0 := by
  rw [geodesicCloseness_def]
  push Not at hnreach
  obtain ⟨j, hj⟩ := hnreach
  have hji : j ≠ i := by rintro rfl; exact hj (SimpleGraph.Reachable.refl j)
  have hmem : j ∈ Finset.univ.filter (· ≠ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
  have htop : (∑ k ∈ Finset.univ.filter (· ≠ i), G.edist i k) = ⊤ := by
    rw [← Finset.add_sum_erase _ _ hmem, SimpleGraph.edist_eq_top_of_not_reachable hj, top_add]
  simp [htop]

/-- Formula for `geodesicCloseness G i` in terms of `G.dist` when `2 ≤ Fintype.card V` and all
vertices are reachable from `i`. -/
theorem geodesicCloseness_eq_of_reachable [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) (hcard : 2 ≤ Fintype.card V)
    (hreach : ∀ j : V, G.Reachable i j) :
    geodesicCloseness G i =
      ((Fintype.card V : ℝ) - 1) / ∑ j ∈ Finset.univ.filter (· ≠ i), (G.dist i j : ℝ) := by
  rw [geodesicCloseness_def]
  have hsum_eq : (∑ j ∈ Finset.univ.filter (· ≠ i), G.edist i j) =
      ((∑ j ∈ Finset.univ.filter (· ≠ i), G.dist i j : ℕ) : ℕ∞) := by
    push_cast
    exact Finset.sum_congr rfl fun j _ ↦ ((hreach j).coe_dist_eq_edist).symm
  have hne_top : (∑ j ∈ Finset.univ.filter (· ≠ i), G.edist i j) ≠ ⊤ := by
    rw [hsum_eq]; exact ENat.natCast_ne_top _
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hex : ∃ j : V, j ≠ i := by
    by_cases hai : a = i
    · exact ⟨b, fun h ↦ hab (hai.trans h.symm)⟩
    · exact ⟨a, hai⟩
  obtain ⟨j₀, hj₀⟩ := hex
  have hmem₀ : j₀ ∈ Finset.univ.filter (· ≠ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  have hne_zero : (∑ j ∈ Finset.univ.filter (· ≠ i), G.edist i j) ≠ 0 := by
    rw [← Finset.add_sum_erase _ _ hmem₀]
    intro h0
    have hij₀ : G.edist i j₀ = 0 := (add_eq_zero.mp h0).1
    exact hj₀ ((SimpleGraph.edist_eq_zero_iff.mp hij₀).symm)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hne_top, hne_zero⟩)),
    hsum_eq, ENat.toNat_natCast, Nat.cast_sum]

theorem absorbingQuantumHam_def [DecidableEq V] (H : Matrix V V ℂ) (l : V) :
    absorbingQuantumHam H l = fun i j ↦ if j = l then 0 else H i j := by
  unfold absorbingQuantumHam; rfl

theorem hermitianizedAbsorbingHam_def [LinearOrder V] (H : Matrix V V ℂ) (l : V) :
    hermitianizedAbsorbingHam H l =
      fun i j ↦
        if i = j then ((absorbingQuantumHam H l i i).re : ℂ)
        else if j < i then absorbingQuantumHam H l i j
        else star (absorbingQuantumHam H l j i) := by
  unfold hermitianizedAbsorbingHam; rfl

theorem qwBetweenness_def [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (j : V) :
    qwBetweenness H hHerm s j =
      let N : ℝ := Fintype.card V
      let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt N)⁻¹ : ℝ)
      (1 / (N * (N - 1))) *
        ∑ l : V, ∑ m : V, ∑ n : V,
          let e := (hHerm l).eigenvectorBasis
          let lam := (hHerm l).eigenvalues
          (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
            star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
            (e m).ofLp j * star ((e n).ofLp j)) /
            ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re := by
  unfold qwBetweenness; rfl

theorem qwMeanFirstPassageTime_def [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hH : H.IsHermitian)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (l : V) :
    qwMeanFirstPassageTime H hH hHerm s l =
      let N : ℝ := Fintype.card V
      let ψ₀ : V → ℂ := fun _ ↦ ((Real.sqrt N)⁻¹ : ℝ)
      (1 / (N - 1)) * ∑ j : V,
        (∑ m : V, ∑ n : V,
          let e := (hHerm l).eigenvectorBasis
          let lam := (hHerm l).eigenvalues
          (((∑ k : V, star ((e m).ofLp k) * ψ₀ k) *
            star (∑ k : V, star ((e n).ofLp k) * ψ₀ k) *
            (e m).ofLp j * star ((e n).ofLp j)) /
            ((s : ℂ) + Complex.I * ((lam m : ℂ) - (lam n : ℂ)))).re) +
      (1 / N) * (quantumOccupationProb hH ψ₀ l)⁻¹ := by
  unfold qwMeanFirstPassageTime; rfl

theorem qwCloseness_def [Fintype V] [LinearOrder V]
    (H : Matrix V V ℂ)
    (hH : H.IsHermitian)
    (hHerm : ∀ l : V, (hermitianizedAbsorbingHam H l).IsHermitian)
    (s : ℝ) (l : V) :
    qwCloseness H hH hHerm s l = (qwMeanFirstPassageTime H hH hHerm s l)⁻¹ := by
  unfold qwCloseness; rfl

/-- The lower-triangular hermitianized absorbing Hamiltonian `hermitianizedAbsorbingHam H l` is
Hermitian. -/
theorem hermitianizedAbsorbingHam_isHermitian [LinearOrder V] (H : Matrix V V ℂ) (l : V) :
    (hermitianizedAbsorbingHam H l).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply]
  unfold hermitianizedAbsorbingHam
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne1 : i ≠ j := hlt.ne
    have hne2 : j ≠ i := hlt.ne'
    have hnlt : ¬ j < i := lt_asymm hlt
    simp [hne1, hne2, hlt, hnlt]
  · simp
  · have hne1 : i ≠ j := hgt.ne'
    have hne2 : j ≠ i := hgt.ne
    have hnlt : ¬ i < j := lt_asymm hgt
    simp [hne1, hne2, hgt, hnlt]

end Centralities

end

end Papers.arxiv_2212_06257
