module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carles Tardío Pi, Jorge A. Castillo Medina, and
Pablo Padilla Longoria, "Synchronization Fronts in a Spatially Extended System of Hybrid
Rayleigh-van der Pol Oscillators", arXiv:2208.09119 (v1), https://arxiv.org/abs/2208.09119.
Original paper copyright (c) 2022 Carles Tardío Pi, Jorge A. Castillo Medina, and Pablo Padilla
Longoria, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Papers.arxiv_2208_09119.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Linearized Coupled Oscillator Networks and Complete-Graph Synchronization Dichotomy

This module formalizes the linearized coupled-oscillator network reduction, degree-regularity
necessity for synchronized trajectories, complete-graph reduction, and exact three-regime dynamical
dichotomy (oscillatory bounded periodic synchronization, critical affine threshold, and
supercritical exponential growth) from Section 2 of Carles Tardío Pi, Jorge A. Castillo Medina, and
Pablo Padilla Longoria, *Synchronization Fronts in a Spatially Extended System of Hybrid
Rayleigh-van der Pol Oscillators* (`arXiv:2208.09119v1`).

Specifically:
1. **Graph adjacency, graph Laplacian, and source discrepancy counterexamples**: bridges `rowDegree`
   of `SimpleGraph.adjMatrix` to `SimpleGraph.degree` and `SimpleGraph.lapMatrix`, defines the
   literal off-diagonal positive matrix `literalGraphLaplacian` and the self-loop all-ones matrix
   `allOnesMatrix` from lines 263 and 275, and proves explicit counterexamples on $K_2$ and $K_N$
   (`erratum4_counterexample_graphLaplacian`, `erratum4_counterexample_allOnes`).
2. **Synchronized manifold reduction and degree-regularity necessity**: defines spatially
   synchronized network trajectories `syncTrajectory`, characterizes synchronized solutions of
   `IsLinearCoupledOscillatorSol` on arbitrary coupling matrices, and proves that any network
   supporting a nonzero synchronized solution with $\mu \neq 0$ must have equal row degrees at all
   nodes (`rowDegree_eq_of_isLinearCoupledOscillatorSol_syncTrajectory`).
3. **Complete-graph reduction**: computes the row degree $N - 1$ of the adjacency matrix of
   `SimpleGraph.completeGraph (Fin N)` for $N \ge 1$, defines the reduced scalar ODE predicate
   `IsScalarSyncODESol`, and proves exact equivalence between synchronized solutions on the
   complete simple graph and solutions of the scalar ODE $\ddot{u} = -(\omega^2 - \mu (N - 1)) u$
   (`isLinearCoupledOscillatorSol_completeGraph_sync_iff`).
4. **Synchronization frequency and three-regime dynamical dichotomy**:
   - *Subcritical / oscillatory regime* ($\omega^2 - \mu (N - 1) > 0$, implied for $N > 1$ by
     $\mu < \omega^2 / (N - 1)$): defines `syncFreq`
     ($\Omega_{\mathrm{sync}} = -\sqrt{\omega^2 - \mu (N - 1)}$), constructs the harmonic basis
     solutions, proves closed-form trigonometric Cauchy uniqueness, and deduces global uniform
     boundedness and periodicity with period $2\pi / |\Omega_{\mathrm{sync}}|$.
   - *Supercritical / exponentially growing regime* ($\omega^2 - \mu (N - 1) < 0$): defines
     `syncGrowthRate` ($\gamma = \sqrt{\mu (N - 1) - \omega^2} > 0$), constructs exponentially
     growing complete-graph solutions diverging to $+\infty$ as $t \to +\infty$, and proves
     closed-form hyperbolic Cauchy uniqueness in terms of $\cosh(\gamma t)$ and $\sinh(\gamma t)$.
   - *Critical threshold* ($\omega^2 - \mu (N - 1) = 0$): characterizes scalar synchronized
     solutions as the affine functions $t \mapsto c_0 + c_1 t$.
5. **Intended-domain non-vacuity and sharpness witnesses**: exhibits concrete oscillatory and
   exponentially growing synchronized trajectories on the 4-vertex complete graph $K_4$, a
   synchronized trajectory on the non-complete 4-cycle $C_4$ sharpening line 296, and a connected
   non-regular 3-vertex path graph admitting no nonzero synchronized trajectory for any
   $\omega \in \mathbb{R}$ and $\mu \neq 0$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.09119v1`):
- Section 2, Laplacian and synchronized reduction (Eqs. (21)–(22), lines 263–275, 296):
  `rowDegree_adjMatrix_eq_degree`, `lapMatrix_apply_eq_rowDegree_sub`, `literalGraphLaplacian`,
  `erratum4_counterexample_graphLaplacian`, `allOnesMatrix`, `erratum4_counterexample_allOnes`,
  `syncTrajectory`, `isLinearCoupledOscillatorSol_syncTrajectory_iff`,
  `rowDegree_eq_of_isLinearCoupledOscillatorSol_syncTrajectory`.
- Section 2, complete network reduction (Eq. (23), lines 275–279):
  `rowDegree_completeGraph_adjMatrix`,
  `IsScalarSyncODESol`, `isLinearCoupledOscillatorSol_completeGraph_sync_iff`.
- Section 2, synchronization frequency and three-regime dichotomy (Eqs. (24)–(25), lines 281–296):
  `syncFreq`, `sync_stiffness_pos_of_lt`, `scalarSyncODE_eq_cos_add_sin`,
  `bounded_and_periodic_of_isScalarSyncODESol`, `syncGrowthRate`,
  `isLinearCoupledOscillatorSol_completeGraph_exp_growth`, `tendsto_exp_syncGrowthRate_atTop`,
  `scalarSyncODE_eq_cosh_add_sinh`, `isScalarSyncODESol_iff_exists_affine`.
- Intended-domain and sharpness witnesses: `exists_completeGraph_four_sync_oscillatory`,
  `exists_completeGraph_four_exp_growth`, `exists_cycleGraph_four_sync_not_complete`,
  `exists_nonregular_graph_no_nontrivial_sync`.

In Section 2 (Eqs. (21)–(23)), `arXiv:2208.09119v1` writes $L_{ij} = a_{ij}$ for $i \neq j$
alongside $L_{ii} = \sum_{j=1}^N a_{ij}$ (separated from the standard graph Laplacian on $K_2$ by
`erratum4_counterexample_graphLaplacian` vs. `lapMatrix_apply_eq_rowDegree_sub`), mixes $u_i$
and $x_j$ in Eq. (21), and writes $a_{ij} = 1$ before Eq. (23) while using degree $N - 1$ in
Eq. (23) (reconciled by `erratum4_counterexample_allOnes` vs. `rowDegree_completeGraph_adjMatrix`).
-/

public section

open Filter Matrix SimpleGraph
open scoped Topology

namespace Papers.arxiv_2208_09119

/-! ### 1. Graph Adjacency, Graph Laplacian, and Synchronized Manifold Reduction -/

/-- For any simple graph $G$ on `Fin N`, the row sum `rowDegree` of its real adjacency
matrix at vertex $i$ equals the vertex degree $G.\mathrm{degree}(i)$ cast to $\mathbb{R}$. -/
theorem rowDegree_adjMatrix_eq_degree {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) :
    rowDegree (G.adjMatrix ℝ) i = (G.degree i : ℝ) := by
  rw [rowDegree_def, G.degree_eq_sum_if_adj]
  simp [SimpleGraph.adjMatrix_apply]

/-- Entries of the real graph Laplacian $L = D - A$ of a simple graph $G$ on `Fin N` expressed in
terms of `rowDegree` on the diagonal and $-A_{ij}$ off the diagonal. -/
theorem lapMatrix_apply_eq_rowDegree_sub {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) :
    G.lapMatrix ℝ i j =
      (if i = j then rowDegree (G.adjMatrix ℝ) i else 0) - G.adjMatrix ℝ i j := by
  rw [rowDegree_adjMatrix_eq_degree]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply]

/-- Literal matrix expression $L^{\mathrm{lit}}_{ij} = \delta_{ij} A_i + (1 - \delta_{ij}) a_{ij}$
from line 263 of `arXiv:2208.09119v1`, where off-diagonal entries carry $+a_{ij}$ instead of
$-a_{ij}$. -/
@[expose] def literalGraphLaplacian {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then rowDegree a i else a i j

/-- Definitional unfolding of `literalGraphLaplacian`. -/
theorem literalGraphLaplacian_def {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) :
    literalGraphLaplacian a = Matrix.of fun i j ↦ if i = j then rowDegree a i else a i j :=
  rfl

/-- Entrywise evaluation of `literalGraphLaplacian`. -/
@[simp, grind =]
theorem literalGraphLaplacian_apply {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    literalGraphLaplacian a i j = if i = j then rowDegree a i else a i j :=
  rfl

/-- Counterexample to the literal Laplacian formula on line 263 of `arXiv:2208.09119v1`: on the
complete graph $K_2$ (`SimpleGraph.completeGraph (Fin 2)`), `literalGraphLaplacian` differs from
the true graph Laplacian `SimpleGraph.lapMatrix` at $(0, 1)$ and maps the constant vector
$\mathbf{1}$ to $(2, 2)^\top \neq 0$, whereas the true graph Laplacian annihilates $\mathbf{1}$. -/
theorem erratum4_counterexample_graphLaplacian :
    literalGraphLaplacian ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) 0 1 ≠
      (SimpleGraph.completeGraph (Fin 2)).lapMatrix ℝ 0 1 ∧
    (literalGraphLaplacian ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) *ᵥ
      (fun _ ↦ (1 : ℝ))) 0 = 2 ∧
    (2 : ℝ) ≠ 0 ∧
    ((SimpleGraph.completeGraph (Fin 2)).lapMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ))) 0 = 0 := by
  have hadj00 : (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ 0 0 = 0 := by
    simp [SimpleGraph.adjMatrix_apply]
  have hadj01 : (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ 0 1 = 1 := by
    simp [SimpleGraph.adjMatrix_apply]
  have hrow0 : rowDegree ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) 0 = 1 := by
    rw [rowDegree_def, Fin.sum_univ_two, hadj00, hadj01]
    norm_num
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [literalGraphLaplacian_apply, lapMatrix_apply_eq_rowDegree_sub]
    simp only [zero_ne_one, ↓reduceIte, hadj01]
    norm_num
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, literalGraphLaplacian_apply,
      ↓reduceIte, zero_ne_one, hrow0, hadj01]
    norm_num
  · have h1 :=
      SimpleGraph.lapMatrix_mulVec_one_eq_zero (R := ℝ) (SimpleGraph.completeGraph (Fin 2))
    exact congrFun h1 0

/-- Spatially synchronized network trajectory assigning the common scalar displacement $u(t)$ to
every oscillator node in `Fin N` at time $t$. -/
@[expose] def syncTrajectory (N : ℕ) (u : ℝ → ℝ) (t : ℝ) (_ : Fin N) : ℝ :=
  u t

/-- Definitional equality for `syncTrajectory`. -/
theorem syncTrajectory_def (N : ℕ) (u : ℝ → ℝ) :
    syncTrajectory N u = fun t _ ↦ u t :=
  rfl

/-- Evaluation of `syncTrajectory` at node $i$ and time $t$. -/
@[simp, grind =]
theorem syncTrajectory_apply (N : ℕ) (u : ℝ → ℝ) (t : ℝ) (i : Fin N) :
    syncTrajectory N u t i = u t :=
  rfl

/-- On a nonempty network ($N > 0$), a synchronized trajectory `syncTrajectory N u` solves
the linearized coupled oscillator system `IsLinearCoupledOscillatorSol` if and only if $u$
admits a velocity $v = \dot{u}$ satisfying $\dot{v}(t) = -(\omega^2 - \mu A_i) u(t)$ at every node
$i$, where $A_i$ is the row sum `rowDegree a i`. -/
theorem isLinearCoupledOscillatorSol_syncTrajectory_iff {N : ℕ} (hN : 0 < N) (ω μ : ℝ)
    (a : Matrix (Fin N) (Fin N) ℝ) (u : ℝ → ℝ) :
    IsLinearCoupledOscillatorSol ω μ a (syncTrajectory N u) ↔
      ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
        ∀ i : Fin N, ∀ t, HasDerivAt v (-(ω ^ 2 - μ * rowDegree a i) * u t) t := by
  rw [isLinearCoupledOscillatorSol_iff]
  let i₀ : Fin N := ⟨0, hN⟩
  constructor
  · rintro ⟨v, hu, hv⟩
    refine ⟨fun t ↦ v t i₀, fun t ↦ by simpa using hu i₀ t, fun i t ↦ ?_⟩
    have hv_eq : (fun s ↦ v s i₀) = fun s ↦ v s i := by
      ext s
      exact (hu i₀ s).unique (hu i s)
    rw [hv_eq]
    refine (hv i t).congr_deriv ?_
    simp only [syncTrajectory_apply, ← Finset.sum_mul, ← rowDegree_def]
    ring
  · rintro ⟨v, hu, hv⟩
    refine ⟨fun t _ ↦ v t, fun _ t ↦ by simpa using hu t, fun i t ↦ ?_⟩
    refine (hv i t).congr_deriv ?_
    simp only [syncTrajectory_apply, ← Finset.sum_mul, ← rowDegree_def]
    ring

/-- Degree-regularity necessity for nontrivial synchronization: if a linearized coupled network with
nonzero coupling $\mu \neq 0$ admits a synchronized solution `syncTrajectory N u` that is
nonzero at some time $t_0$, then all nodes have equal row degree $A_i = A_j$. -/
theorem rowDegree_eq_of_isLinearCoupledOscillatorSol_syncTrajectory {N : ℕ} {ω μ : ℝ}
    (hμ : μ ≠ 0) {a : Matrix (Fin N) (Fin N) ℝ} {u : ℝ → ℝ}
    (hsol : IsLinearCoupledOscillatorSol ω μ a (syncTrajectory N u)) {t₀ : ℝ} (hu : u t₀ ≠ 0)
    (i j : Fin N) :
    rowDegree a i = rowDegree a j := by
  have hN : 0 < N := Fin.pos i
  rw [isLinearCoupledOscillatorSol_syncTrajectory_iff hN] at hsol
  rcases hsol with ⟨v, _, hv⟩
  have heq : -(ω ^ 2 - μ * rowDegree a i) * u t₀ = -(ω ^ 2 - μ * rowDegree a j) * u t₀ :=
    (hv i t₀).unique (hv j t₀)
  have hstiff : -(ω ^ 2 - μ * rowDegree a i) = -(ω ^ 2 - μ * rowDegree a j) :=
    mul_right_cancel₀ hu heq
  have hmul : μ * rowDegree a i = μ * rowDegree a j := by linarith
  exact mul_left_cancel₀ hμ hmul

/-! ### 2. Complete Simple Graph Reduction -/

/-- On the complete simple graph $K_N$ (`SimpleGraph.completeGraph (Fin N)`) with $N \ge 1$, every
vertex has adjacency row degree $N - 1$. -/
theorem rowDegree_completeGraph_adjMatrix {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    rowDegree ((SimpleGraph.completeGraph (Fin N)).adjMatrix ℝ) i = (N : ℝ) - 1 := by
  rw [rowDegree_adjMatrix_eq_degree]
  simp [Nat.cast_sub hN]

/-- The $N \times N$ all-ones matrix ($a_{ij} = 1$ for all $i, j \in \mathrm{Fin}\,N$, including
diagonal self-loops $i = j$). -/
@[expose] def allOnesMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (N : ℕ) :
    allOnesMatrix N = Matrix.of fun _ _ ↦ 1 :=
  rfl

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (N : ℕ) (i j : Fin N) :
    allOnesMatrix N i j = 1 :=
  rfl

/-- Counterexample reconciling lines 275 and 278 of `arXiv:2208.09119v1`: for every $N \ge 1$, the
all-ones matrix with self-loops ($a_{ij} = 1$ for all $i, j$) has row degree $N$, whereas the
loopless complete simple graph $K_N$ has row degree $N - 1 \neq N$. -/
theorem erratum4_counterexample_allOnes {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    rowDegree (allOnesMatrix N) i = (N : ℝ) ∧
    rowDegree (allOnesMatrix N) i ≠
      rowDegree ((SimpleGraph.completeGraph (Fin N)).adjMatrix ℝ) i := by
  have hall : rowDegree (allOnesMatrix N) i = (N : ℝ) := by
    simp [rowDegree_def]
  refine ⟨hall, ?_⟩
  rw [hall, rowDegree_completeGraph_adjMatrix hN i]
  linarith

/-- Classical global solution predicate on $\mathbb{R}$ for the reduced complete-graph
synchronization scalar ODE $\ddot{u}(t) = -(\omega^2 - \mu (N - 1)) u(t)$. -/
@[expose] def IsScalarSyncODESol (ω μ : ℝ) (N : ℕ) (u : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
    ∀ t, HasDerivAt v (-(ω ^ 2 - μ * ((N : ℝ) - 1)) * u t) t

/-- Definitional equality for `IsScalarSyncODESol`. -/
theorem isScalarSyncODESol_def (ω μ : ℝ) (N : ℕ) (u : ℝ → ℝ) :
    IsScalarSyncODESol ω μ N u =
      (∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
        ∀ t, HasDerivAt v (-(ω ^ 2 - μ * ((N : ℝ) - 1)) * u t) t) :=
  rfl

/-- Equivalence characterizing `IsScalarSyncODESol`. -/
@[simp, grind =]
theorem isScalarSyncODESol_iff {ω μ : ℝ} {N : ℕ} {u : ℝ → ℝ} :
    IsScalarSyncODESol ω μ N u ↔
      ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
        ∀ t, HasDerivAt v (-(ω ^ 2 - μ * ((N : ℝ) - 1)) * u t) t :=
  Iff.rfl

/-- For $N \ge 1$, a synchronized trajectory `syncTrajectory N u` solves the linearized
coupled oscillator system on the complete simple graph $K_N$ if and only if $u$ solves the scalar
ODE `IsScalarSyncODESol`. -/
theorem isLinearCoupledOscillatorSol_completeGraph_sync_iff {N : ℕ} (hN : 1 ≤ N) (ω μ : ℝ)
    (u : ℝ → ℝ) :
    IsLinearCoupledOscillatorSol ω μ ((SimpleGraph.completeGraph (Fin N)).adjMatrix ℝ)
      (syncTrajectory N u) ↔ IsScalarSyncODESol ω μ N u := by
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  rw [isLinearCoupledOscillatorSol_syncTrajectory_iff hN_pos, isScalarSyncODESol_iff]
  let i₀ : Fin N := ⟨0, hN_pos⟩
  constructor
  · rintro ⟨v, hu, hv⟩
    refine ⟨v, hu, fun t ↦ ?_⟩
    have h := hv i₀ t
    rwa [rowDegree_completeGraph_adjMatrix hN i₀] at h
  · rintro ⟨v, hu, hv⟩
    refine ⟨v, hu, fun i t ↦ ?_⟩
    rw [rowDegree_completeGraph_adjMatrix hN i]
    exact hv t

/-! ### 3. Synchronization Frequency and Three-Regime Dynamical Dichotomy -/

/-- Complete-graph synchronization frequency $\Omega_{\mathrm{sync}} = -\sqrt{\omega^2 - \mu(N-1)}$.
-/
@[expose] noncomputable def syncFreq (ω μ : ℝ) (N : ℕ) : ℝ :=
  -Real.sqrt (ω ^ 2 - μ * ((N : ℝ) - 1))

/-- Definitional unfolding of `syncFreq`. -/
theorem syncFreq_def (ω μ : ℝ) (N : ℕ) :
    syncFreq ω μ N = -Real.sqrt (ω ^ 2 - μ * ((N : ℝ) - 1)) :=
  rfl

/-- When $\omega^2 - \mu (N - 1) \ge 0$, the square of `syncFreq` recovers the effective
synchronization stiffness $\omega^2 - \mu (N - 1)$. -/
theorem syncFreq_sq {ω μ : ℝ} {N : ℕ} (h : 0 ≤ ω ^ 2 - μ * ((N : ℝ) - 1)) :
    (syncFreq ω μ N) ^ 2 = ω ^ 2 - μ * ((N : ℝ) - 1) := by
  rw [syncFreq_def, neg_sq, Real.sq_sqrt h]

/-- In the subcritical regime $\omega^2 - \mu (N - 1) > 0$, `syncFreq` is strictly
negative. -/
theorem syncFreq_neg {ω μ : ℝ} {N : ℕ} (h : 0 < ω ^ 2 - μ * ((N : ℝ) - 1)) :
    syncFreq ω μ N < 0 := by
  rw [syncFreq_def, neg_lt_zero]
  exact Real.sqrt_pos.2 h

/-- Small-coupling sufficiency for oscillatory synchronization: on a network of $N > 1$ oscillators,
if $\mu < \omega^2 / (N - 1)$, then the effective stiffness $\omega^2 - \mu (N - 1)$ is strictly
positive. -/
theorem sync_stiffness_pos_of_lt {ω μ : ℝ} {N : ℕ} (hN : 1 < N)
    (hμ : μ < ω ^ 2 / ((N : ℝ) - 1)) :
    0 < ω ^ 2 - μ * ((N : ℝ) - 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.2 hN
    linarith
  have hmul : μ * ((N : ℝ) - 1) < ω ^ 2 := (lt_div_iff₀ hN1).1 hμ
  linarith

/-- When $\omega^2 - \mu (N - 1) \ge 0$, the cosine mode $t \mapsto \cos(\Omega_{\mathrm{sync}} t)$
solves `IsScalarSyncODESol`. -/
theorem isScalarSyncODESol_cos {ω μ : ℝ} {N : ℕ} (h : 0 ≤ ω ^ 2 - μ * ((N : ℝ) - 1)) :
    IsScalarSyncODESol ω μ N (fun t ↦ Real.cos (syncFreq ω μ N * t)) := by
  rw [isScalarSyncODESol_iff]
  let Ω := syncFreq ω μ N
  refine ⟨fun t ↦ -Ω * Real.sin (Ω * t), fun t ↦ ?_, fun t ↦ ?_⟩
  · have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by
      simpa using (hasDerivAt_id t).const_mul Ω
    exact hlin.cos.congr_deriv (by ring)
  · have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by
      simpa using (hasDerivAt_id t).const_mul Ω
    refine (hlin.sin.const_mul (-Ω)).congr_deriv ?_
    rw [← syncFreq_sq h]
    ring

/-- When $\omega^2 - \mu (N - 1) \ge 0$, the sine mode $t \mapsto \sin(\Omega_{\mathrm{sync}} t)$
solves `IsScalarSyncODESol`. -/
theorem isScalarSyncODESol_sin {ω μ : ℝ} {N : ℕ} (h : 0 ≤ ω ^ 2 - μ * ((N : ℝ) - 1)) :
    IsScalarSyncODESol ω μ N (fun t ↦ Real.sin (syncFreq ω μ N * t)) := by
  rw [isScalarSyncODESol_iff]
  let Ω := syncFreq ω μ N
  refine ⟨fun t ↦ Ω * Real.cos (Ω * t), fun t ↦ ?_, fun t ↦ ?_⟩
  · have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by
      simpa using (hasDerivAt_id t).const_mul Ω
    exact hlin.sin.congr_deriv (by ring)
  · have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by
      simpa using (hasDerivAt_id t).const_mul Ω
    refine (hlin.cos.const_mul Ω).congr_deriv ?_
    rw [← syncFreq_sq h]
    ring

/-- For $N \ge 1$ and $\omega^2 - \mu (N - 1) \ge 0$, the synchronized cosine mode solves the
linearized coupled oscillator system on the complete simple graph $K_N$. -/
theorem isLinearCoupledOscillatorSol_completeGraph_cos {N : ℕ} (hN : 1 ≤ N) {ω μ : ℝ}
    (h : 0 ≤ ω ^ 2 - μ * ((N : ℝ) - 1)) :
    IsLinearCoupledOscillatorSol ω μ ((SimpleGraph.completeGraph (Fin N)).adjMatrix ℝ)
      (syncTrajectory N (fun t ↦ Real.cos (syncFreq ω μ N * t))) :=
  (isLinearCoupledOscillatorSol_completeGraph_sync_iff hN ω μ _).2 (isScalarSyncODESol_cos h)

/-- For $N \ge 1$ and $\omega^2 - \mu (N - 1) \ge 0$, the synchronized sine mode solves the
linearized coupled oscillator system on the complete simple graph $K_N$. -/
theorem isLinearCoupledOscillatorSol_completeGraph_sin {N : ℕ} (hN : 1 ≤ N) {ω μ : ℝ}
    (h : 0 ≤ ω ^ 2 - μ * ((N : ℝ) - 1)) :
    IsLinearCoupledOscillatorSol ω μ ((SimpleGraph.completeGraph (Fin N)).adjMatrix ℝ)
      (syncTrajectory N (fun t ↦ Real.sin (syncFreq ω μ N * t))) :=
  (isLinearCoupledOscillatorSol_completeGraph_sync_iff hN ω μ _).2 (isScalarSyncODESol_sin h)

/-- Closed-form Cauchy uniqueness in the oscillatory synchronized regime
$\omega^2 - \mu (N - 1) > 0$: every solution pair $(u, v)$ with $\dot{u} = v$ and
$\dot{v} = -(\omega^2 - \mu (N - 1)) u$ is uniquely given by
$u(t) = u(0) \cos(\Omega_{\mathrm{sync}} t) + (v(0) / \Omega_{\mathrm{sync}})
\sin(\Omega_{\mathrm{sync}} t)$. -/
theorem scalarSyncODE_eq_cos_add_sin {ω μ : ℝ} {N : ℕ} (h : 0 < ω ^ 2 - μ * ((N : ℝ) - 1))
    {u v : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (-(ω ^ 2 - μ * ((N : ℝ) - 1)) * u t) t) (t : ℝ) :
    u t = u 0 * Real.cos (syncFreq ω μ N * t) +
      (v 0 / syncFreq ω μ N) * Real.sin (syncFreq ω μ N * t) := by
  let Ω := syncFreq ω μ N
  have hΩ_ne : Ω ≠ 0 := (syncFreq_neg h).ne
  have hΩ_sq : Ω ^ 2 = ω ^ 2 - μ * ((N : ℝ) - 1) := syncFreq_sq h.le
  let W₁ : ℝ → ℝ := fun s ↦ u s * Real.cos (Ω * s) - (v s / Ω) * Real.sin (Ω * s)
  let W₂ : ℝ → ℝ := fun s ↦ u s * Real.sin (Ω * s) + (v s / Ω) * Real.cos (Ω * s)
  have hW₁_deriv : ∀ s, HasDerivAt W₁ 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ Ω * r) Ω s := by
      simpa using (hasDerivAt_id s).const_mul Ω
    have h1 : HasDerivAt (fun r ↦ u r * Real.cos (Ω * r))
        (v s * Real.cos (Ω * s) + u s * (-Real.sin (Ω * s) * Ω)) s :=
      (hu s).mul hlin.cos
    have h2 : HasDerivAt (fun r ↦ (v r / Ω) * Real.sin (Ω * r))
        ((-(ω ^ 2 - μ * ((N : ℝ) - 1)) * u s / Ω) * Real.sin (Ω * s) +
          (v s / Ω) * (Real.cos (Ω * s) * Ω)) s :=
      ((hv s).div_const Ω).mul hlin.sin
    refine (h1.sub h2).congr_deriv ?_
    rw [← hΩ_sq]
    field_simp [hΩ_ne]
    ring
  have hW₂_deriv : ∀ s, HasDerivAt W₂ 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ Ω * r) Ω s := by
      simpa using (hasDerivAt_id s).const_mul Ω
    have h1 : HasDerivAt (fun r ↦ u r * Real.sin (Ω * r))
        (v s * Real.sin (Ω * s) + u s * (Real.cos (Ω * s) * Ω)) s :=
      (hu s).mul hlin.sin
    have h2 : HasDerivAt (fun r ↦ (v r / Ω) * Real.cos (Ω * r))
        ((-(ω ^ 2 - μ * ((N : ℝ) - 1)) * u s / Ω) * Real.cos (Ω * s) +
          (v s / Ω) * (-Real.sin (Ω * s) * Ω)) s :=
      ((hv s).div_const Ω).mul hlin.cos
    refine (h1.add h2).congr_deriv ?_
    rw [← hΩ_sq]
    field_simp [hΩ_ne]
    ring
  have hW₁_const : W₁ t = W₁ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hW₁_deriv s).differentiableAt)
      (fun s ↦ (hW₁_deriv s).deriv) t 0
  have hW₂_const : W₂ t = W₂ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hW₂_deriv s).differentiableAt)
      (fun s ↦ (hW₂_deriv s).deriv) t 0
  have hW₁_zero : W₁ 0 = u 0 := by simp [W₁]
  have hW₂_zero : W₂ 0 = v 0 / Ω := by simp [W₂]
  have hcomb : u t * (Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2) =
      W₁ t * Real.cos (Ω * t) + W₂ t * Real.sin (Ω * t) := by
    dsimp only [W₁, W₂]
    ring
  rw [Real.cos_sq_add_sin_sq, mul_one, hW₁_const, hW₂_const, hW₁_zero, hW₂_zero] at hcomb
  exact hcomb

/-- In the oscillatory synchronized regime $\omega^2 - \mu (N - 1) > 0$, every solution $u$ of
`IsScalarSyncODESol` is globally uniformly bounded on $\mathbb{R}$ and periodic with
period $2 \pi / |\Omega_{\mathrm{sync}}|$. -/
theorem bounded_and_periodic_of_isScalarSyncODESol {ω μ : ℝ} {N : ℕ}
    (h : 0 < ω ^ 2 - μ * ((N : ℝ) - 1)) {u : ℝ → ℝ} (hsol : IsScalarSyncODESol ω μ N u) :
    (∃ B ≥ 0, ∀ t, |u t| ≤ B) ∧ Function.Periodic u (2 * Real.pi / |syncFreq ω μ N|) := by
  rcases isScalarSyncODESol_iff.1 hsol with ⟨v, hu, hv⟩
  have hform : ∀ t, u t = u 0 * Real.cos (syncFreq ω μ N * t) +
      (v 0 / syncFreq ω μ N) * Real.sin (syncFreq ω μ N * t) :=
    scalarSyncODE_eq_cos_add_sin h hu hv
  let Ω := syncFreq ω μ N
  have hΩ_neg : Ω < 0 := syncFreq_neg h
  have hΩ_ne : Ω ≠ 0 := hΩ_neg.ne
  constructor
  · refine ⟨|u 0| + |v 0 / Ω|, by positivity, fun t ↦ ?_⟩
    rw [hform t]
    calc
      |u 0 * Real.cos (Ω * t) + (v 0 / Ω) * Real.sin (Ω * t)|
          ≤ |u 0 * Real.cos (Ω * t)| + |(v 0 / Ω) * Real.sin (Ω * t)| := abs_add_le _ _
      _ = |u 0| * |Real.cos (Ω * t)| + |v 0 / Ω| * |Real.sin (Ω * t)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |u 0| * 1 + |v 0 / Ω| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = |u 0| + |v 0 / Ω| := by ring
  · intro t
    rw [hform (t + 2 * Real.pi / |Ω|), hform t]
    have habs : |Ω| = -Ω := abs_of_neg hΩ_neg
    have harg : Ω * (t + 2 * Real.pi / |Ω|) = Ω * t - 2 * Real.pi := by
      rw [habs]
      field_simp [hΩ_ne]
      ring
    rw [harg, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

/-! ### 4. Supercritical Exponentially Growing Regime and Critical Affine Threshold -/

/-- Supercritical exponential growth rate $\gamma = \sqrt{\mu (N - 1) - \omega^2}$ when coupling
exceeds the restoring stiffness threshold. -/
@[expose] noncomputable def syncGrowthRate (ω μ : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (μ * ((N : ℝ) - 1) - ω ^ 2)

/-- Definitional unfolding of `syncGrowthRate`. -/
theorem syncGrowthRate_def (ω μ : ℝ) (N : ℕ) :
    syncGrowthRate ω μ N = Real.sqrt (μ * ((N : ℝ) - 1) - ω ^ 2) :=
  rfl

/-- In the supercritical regime $\omega^2 - \mu (N - 1) < 0$, `syncGrowthRate` is strictly
positive. -/
theorem syncGrowthRate_pos {ω μ : ℝ} {N : ℕ} (h : ω ^ 2 - μ * ((N : ℝ) - 1) < 0) :
    0 < syncGrowthRate ω μ N := by
  rw [syncGrowthRate_def]
  exact Real.sqrt_pos.2 (by linarith)

/-- When $\omega^2 - \mu (N - 1) \le 0$, the square of `syncGrowthRate` equals
$\mu (N - 1) - \omega^2$. -/
theorem syncGrowthRate_sq {ω μ : ℝ} {N : ℕ} (h : ω ^ 2 - μ * ((N : ℝ) - 1) ≤ 0) :
    (syncGrowthRate ω μ N) ^ 2 = μ * ((N : ℝ) - 1) - ω ^ 2 := by
  rw [syncGrowthRate_def, Real.sq_sqrt (by linarith)]

/-- When $\omega^2 - \mu (N - 1) \le 0$, the exponential mode
$t \mapsto \exp(\gamma t)$ with $\gamma = \mathrm{syncGrowthRate}(\omega, \mu, N)$ solves
`IsScalarSyncODESol`. -/
theorem isScalarSyncODESol_exp_growth {ω μ : ℝ} {N : ℕ}
    (h : ω ^ 2 - μ * ((N : ℝ) - 1) ≤ 0) :
    IsScalarSyncODESol ω μ N (fun t ↦ Real.exp (syncGrowthRate ω μ N * t)) := by
  rw [isScalarSyncODESol_iff]
  let γ := syncGrowthRate ω μ N
  refine ⟨fun t ↦ γ * Real.exp (γ * t), fun t ↦ ?_, fun t ↦ ?_⟩
  · have hlin : HasDerivAt (fun s ↦ γ * s) γ t := by
      simpa using (hasDerivAt_id t).const_mul γ
    exact hlin.exp.congr_deriv (by ring)
  · have hlin : HasDerivAt (fun s ↦ γ * s) γ t := by
      simpa using (hasDerivAt_id t).const_mul γ
    refine (hlin.exp.const_mul γ).congr_deriv ?_
    have hγ_sq : γ ^ 2 = μ * ((N : ℝ) - 1) - ω ^ 2 := syncGrowthRate_sq h
    calc
      γ * (Real.exp (γ * t) * γ) = γ ^ 2 * Real.exp (γ * t) := by ring
      _ = (μ * ((N : ℝ) - 1) - ω ^ 2) * Real.exp (γ * t) := by rw [hγ_sq]
      _ = -(ω ^ 2 - μ * ((N : ℝ) - 1)) * Real.exp (γ * t) := by ring

/-- For $N \ge 1$ and $\omega^2 - \mu (N - 1) \le 0$, the synchronized exponential mode solves the
linearized coupled oscillator system on the complete simple graph $K_N$. -/
theorem isLinearCoupledOscillatorSol_completeGraph_exp_growth {N : ℕ} (hN : 1 ≤ N) {ω μ : ℝ}
    (h : ω ^ 2 - μ * ((N : ℝ) - 1) ≤ 0) :
    IsLinearCoupledOscillatorSol ω μ ((SimpleGraph.completeGraph (Fin N)).adjMatrix ℝ)
      (syncTrajectory N (fun t ↦ Real.exp (syncGrowthRate ω μ N * t))) :=
  (isLinearCoupledOscillatorSol_completeGraph_sync_iff hN ω μ _).2
    (isScalarSyncODESol_exp_growth h)

/-- In the supercritical regime $\omega^2 - \mu (N - 1) < 0$, the exponentially growing mode
$t \mapsto \exp(\gamma t)$ diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_exp_syncGrowthRate_atTop {ω μ : ℝ} {N : ℕ}
    (h : ω ^ 2 - μ * ((N : ℝ) - 1) < 0) :
    Filter.Tendsto (fun t ↦ Real.exp (syncGrowthRate ω μ N * t)) Filter.atTop Filter.atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (syncGrowthRate_pos h))

/-- Closed-form Cauchy uniqueness in the supercritical regime $\omega^2 - \mu (N - 1) < 0$: every
solution pair $(u, v)$ with $\dot{u} = v$ and $\dot{v} = -(\omega^2 - \mu (N - 1)) u$ is uniquely
given by $u(t) = u(0) \cosh(\gamma t) + (v(0) / \gamma) \sinh(\gamma t)$, where
$\gamma = \mathrm{syncGrowthRate}(\omega, \mu, N)$. -/
theorem scalarSyncODE_eq_cosh_add_sinh {ω μ : ℝ} {N : ℕ}
    (h : ω ^ 2 - μ * ((N : ℝ) - 1) < 0) {u v : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (-(ω ^ 2 - μ * ((N : ℝ) - 1)) * u t) t) (t : ℝ) :
    u t = u 0 * Real.cosh (syncGrowthRate ω μ N * t) +
      (v 0 / syncGrowthRate ω μ N) * Real.sinh (syncGrowthRate ω μ N * t) := by
  let γ := syncGrowthRate ω μ N
  have hγ_pos : 0 < γ := syncGrowthRate_pos h
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hγ_sq : γ ^ 2 = -(ω ^ 2 - μ * ((N : ℝ) - 1)) := by
    rw [syncGrowthRate_sq h.le]
    ring
  let P : ℝ → ℝ := fun s ↦ Real.exp (-γ * s) * (u s + v s / γ)
  let Q : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * (u s - v s / γ)
  have hP_deriv : ∀ s, HasDerivAt P 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ -γ * r) (-γ) s := by
      simpa using (hasDerivAt_id s).const_mul (-γ)
    have hsum : HasDerivAt (fun r ↦ u r + v r / γ)
        (v s + (-(ω ^ 2 - μ * ((N : ℝ) - 1)) * u s) / γ) s :=
      (hu s).add ((hv s).div_const γ)
    refine (hlin.exp.mul hsum).congr_deriv ?_
    rw [← hγ_sq]
    field_simp [hγ_ne]
    ring
  have hQ_deriv : ∀ s, HasDerivAt Q 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ γ * r) γ s := by
      simpa using (hasDerivAt_id s).const_mul γ
    have hdiff : HasDerivAt (fun r ↦ u r - v r / γ)
        (v s - (-(ω ^ 2 - μ * ((N : ℝ) - 1)) * u s) / γ) s :=
      (hu s).sub ((hv s).div_const γ)
    refine (hlin.exp.mul hdiff).congr_deriv ?_
    rw [← hγ_sq]
    field_simp [hγ_ne]
    ring
  have hP_const : P t = P 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hP_deriv s).differentiableAt)
      (fun s ↦ (hP_deriv s).deriv) t 0
  have hQ_const : Q t = Q 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hQ_deriv s).differentiableAt)
      (fun s ↦ (hQ_deriv s).deriv) t 0
  have hplus : u t + v t / γ = Real.exp (γ * t) * (u 0 + v 0 / γ) := by
    calc
      u t + v t / γ = Real.exp (γ * t) * (Real.exp (-γ * t) * (u t + v t / γ)) := by
        have hexp : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by
          rw [← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero]
        rw [← mul_assoc, hexp, one_mul]
      _ = Real.exp (γ * t) * P 0 := by rw [← hP_const]
      _ = Real.exp (γ * t) * (u 0 + v 0 / γ) := by simp [P]
  have hminus : u t - v t / γ = Real.exp (-γ * t) * (u 0 - v 0 / γ) := by
    calc
      u t - v t / γ = Real.exp (-γ * t) * (Real.exp (γ * t) * (u t - v t / γ)) := by
        have hexp : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
          rw [← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero]
        rw [← mul_assoc, hexp, one_mul]
      _ = Real.exp (-γ * t) * Q 0 := by rw [← hQ_const]
      _ = Real.exp (-γ * t) * (u 0 - v 0 / γ) := by simp [Q]
  have hu_half : u t = ((u t + v t / γ) + (u t - v t / γ)) / 2 := by ring
  rw [hu_half, hplus, hminus, Real.cosh_eq, Real.sinh_eq]
  have hneg : -(γ * t) = -γ * t := by ring
  rw [hneg]
  ring

/-- At the critical coupling threshold $\omega^2 - \mu (N - 1) = 0$, a function $u : \mathbb{R} \to
\mathbb{R}$ solves `IsScalarSyncODESol` if and only if $u$ is affine
($u(t) = c_0 + c_1 t$). -/
theorem isScalarSyncODESol_iff_exists_affine {ω μ : ℝ} {N : ℕ}
    (h : ω ^ 2 - μ * ((N : ℝ) - 1) = 0) (u : ℝ → ℝ) :
    IsScalarSyncODESol ω μ N u ↔ ∃ c₀ c₁ : ℝ, ∀ t, u t = c₀ + c₁ * t := by
  rw [isScalarSyncODESol_iff]
  constructor
  · rintro ⟨v, hu, hv⟩
    have hv0 : ∀ t, HasDerivAt v 0 t := fun t ↦ by
      simpa [h] using hv t
    have hv_const : ∀ t, v t = v 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hv0 s).differentiableAt)
        (fun s ↦ (hv0 s).deriv) t 0
    let g : ℝ → ℝ := fun s ↦ u s - v 0 * s
    have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
      have hlin : HasDerivAt (fun r ↦ v 0 * r) (v 0) s := by
        simpa using (hasDerivAt_id s).const_mul (v 0)
      refine ((hu s).sub hlin).congr_deriv ?_
      rw [hv_const s, sub_self]
    have hg_const : ∀ t, g t = g 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
        (fun s ↦ (hg_deriv s).deriv) t 0
    refine ⟨u 0, v 0, fun t ↦ ?_⟩
    have ht := hg_const t
    simp only [g, mul_zero, sub_zero] at ht
    linarith
  · rintro ⟨c₀, c₁, hu⟩
    have hu_eq : u = fun s ↦ c₀ + c₁ * s := funext hu
    rw [hu_eq]
    refine ⟨fun _ ↦ c₁, fun t ↦ ?_, fun t ↦ ?_⟩
    · have hlin : HasDerivAt (fun s ↦ c₁ * s) c₁ t := by
        simpa using (hasDerivAt_id t).const_mul c₁
      exact ((hasDerivAt_const t c₀).add hlin).congr_deriv (zero_add c₁)
    · simpa [h] using hasDerivAt_const t c₁

/-! ### 5. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

/-- Concrete oscillatory witness on the 4-vertex complete graph $K_4$ with $\omega = 2$ and
$\mu = 1$: the effective stiffness is $\omega^2 - \mu (4 - 1) = 1 > 0$, $\Omega_{\mathrm{sync}} =
-1$, and $t \mapsto \cos(-t)$ generates a bounded, $2\pi$-periodic, nonconstant synchronized
solution. -/
theorem exists_completeGraph_four_sync_oscillatory :
    ∃ u : ℝ → ℝ, u 0 = 1 ∧
      IsLinearCoupledOscillatorSol 2 1 ((SimpleGraph.completeGraph (Fin 4)).adjMatrix ℝ)
        (syncTrajectory 4 u) ∧
      (∃ B ≥ 0, ∀ t, |u t| ≤ B) ∧
      Function.Periodic u (2 * Real.pi) := by
  have hstiff : (0 : ℝ) < (2 : ℝ) ^ 2 - 1 * (((4 : ℕ) : ℝ) - 1) := by norm_num
  have hfreq : syncFreq 2 1 4 = -1 := by
    rw [syncFreq_def]
    norm_num
  refine ⟨fun t ↦ Real.cos (syncFreq 2 1 4 * t), by simp,
    isLinearCoupledOscillatorSol_completeGraph_cos (by decide) hstiff.le, ?_⟩
  rcases bounded_and_periodic_of_isScalarSyncODESol hstiff (isScalarSyncODESol_cos hstiff.le) with
    ⟨hbdd, hper_raw⟩
  refine ⟨hbdd, ?_⟩
  have hper : 2 * Real.pi / |syncFreq 2 1 4| = 2 * Real.pi := by
    rw [hfreq, abs_neg, abs_one, div_one]
  rwa [hper] at hper_raw

/-- Concrete supercritical witness on the 4-vertex complete graph $K_4$ with $\omega = 1$ and
$\mu = 1$: the effective stiffness is $\omega^2 - \mu (4 - 1) = -2 < 0$, and the synchronized
trajectory $t \mapsto \exp(\sqrt{2}\,t)$ solves the coupled oscillator system and diverges to
$+\infty$ as $t \to +\infty$. -/
theorem exists_completeGraph_four_exp_growth :
    ∃ u : ℝ → ℝ, u 0 = 1 ∧
      IsLinearCoupledOscillatorSol 1 1 ((SimpleGraph.completeGraph (Fin 4)).adjMatrix ℝ)
        (syncTrajectory 4 u) ∧
      Filter.Tendsto u Filter.atTop Filter.atTop := by
  have hstiff : (1 : ℝ) ^ 2 - 1 * (((4 : ℕ) : ℝ) - 1) < 0 := by norm_num
  exact ⟨fun t ↦ Real.exp (syncGrowthRate 1 1 4 * t), by simp,
    isLinearCoupledOscillatorSol_completeGraph_exp_growth (by decide) hstiff.le,
    tendsto_exp_syncGrowthRate_atTop hstiff⟩

/-- Sharpness of the completeness remark on line 296 of `arXiv:2208.09119v1`: on the 4-cycle
$C_4$ (`SimpleGraph.cycleGraph 4`), off-diagonal adjacency entries are not all equal
($a_{01} = 1 \neq 0 = a_{02}$), yet every vertex has row degree $2$, so the synchronized trajectory
$u(t) = \cos(-\sqrt{\omega^2 - 2\mu}\,t)$ solves the coupled oscillator system whenever
$2\mu \le \omega^2$. -/
theorem exists_cycleGraph_four_sync_not_complete :
    (SimpleGraph.cycleGraph 4).adjMatrix ℝ 0 1 = 1 ∧
    (SimpleGraph.cycleGraph 4).adjMatrix ℝ 0 2 = 0 ∧
    (∀ i : Fin 4, rowDegree ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) i = 2) ∧
    ∀ {ω μ : ℝ}, 2 * μ ≤ ω ^ 2 →
      IsLinearCoupledOscillatorSol ω μ ((SimpleGraph.cycleGraph 4).adjMatrix ℝ)
        (syncTrajectory 4 (fun t ↦ Real.cos (-Real.sqrt (ω ^ 2 - 2 * μ) * t))) := by
  have hadj01 : (SimpleGraph.cycleGraph 4).adjMatrix ℝ 0 1 = 1 := by
    simp only [SimpleGraph.adjMatrix_apply, ite_eq_left_iff]
    intro h
    exact absurd (by decide) h
  have hadj02 : (SimpleGraph.cycleGraph 4).adjMatrix ℝ 0 2 = 0 := by
    simp only [SimpleGraph.adjMatrix_apply, ite_eq_right_iff]
    intro h
    exact absurd h (by decide)
  have hdeg : ∀ i : Fin 4, rowDegree ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) i = 2 := by
    intro i
    rw [rowDegree_adjMatrix_eq_degree]
    have hd : (SimpleGraph.cycleGraph 4).degree i = 2 :=
      SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)
    exact_mod_cast hd
  refine ⟨hadj01, hadj02, hdeg, ?_⟩
  intro ω μ hμ
  rw [isLinearCoupledOscillatorSol_syncTrajectory_iff (by decide : 0 < 4)]
  let Ω : ℝ := -Real.sqrt (ω ^ 2 - 2 * μ)
  have hΩ_sq : Ω ^ 2 = ω ^ 2 - 2 * μ := by
    dsimp only [Ω]
    rw [neg_sq, Real.sq_sqrt (by linarith)]
  refine ⟨fun t ↦ -Ω * Real.sin (Ω * t), fun t ↦ ?_, fun i t ↦ ?_⟩
  · have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by
      simpa using (hasDerivAt_id t).const_mul Ω
    exact hlin.cos.congr_deriv (by ring)
  · have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by
      simpa using (hasDerivAt_id t).const_mul Ω
    refine (hlin.sin.const_mul (-Ω)).congr_deriv ?_
    have hcos : Real.cos (-Real.sqrt (ω ^ 2 - 2 * μ) * t) = Real.cos (Ω * t) := rfl
    rw [hdeg i, hcos, show μ * 2 = 2 * μ by ring, ← hΩ_sq]
    ring

/-- Sharpness of degree regularity on general networks: there exists a genuine connected 3-vertex
simple graph (the path $0 - 1 - 2$ on `Fin 3`, with degrees $1, 2, 1$) whose linearized coupled
oscillator system admits no nonzero synchronized trajectory for any $\omega \in \mathbb{R}$ and any
nonzero coupling $\mu \neq 0$. -/
theorem exists_nonregular_graph_no_nontrivial_sync :
    ∃ (G : SimpleGraph (Fin 3)) (_inst : DecidableRel G.Adj),
      G.degree 0 ≠ G.degree 1 ∧
      ∀ (ω μ : ℝ), μ ≠ 0 → ∀ u : ℝ → ℝ,
        IsLinearCoupledOscillatorSol ω μ (G.adjMatrix ℝ) (syncTrajectory 3 u) →
        ∀ t, u t = 0 := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 1 2
  have hd0 : G.degree 0 = 1 := by
    have h := G.degree_eq_sum_if_adj (R := ℕ) 0
    rw [Fin.sum_univ_three] at h
    exact_mod_cast (h.trans (by simp [G, SimpleGraph.edge_adj]))
  have hd1 : G.degree 1 = 2 := by
    have h := G.degree_eq_sum_if_adj (R := ℕ) 1
    rw [Fin.sum_univ_three] at h
    exact_mod_cast (h.trans (by simp [G, SimpleGraph.edge_adj]))
  refine ⟨G, inferInstance, ?_, ?_⟩
  · rw [hd0, hd1]
    decide
  · intro ω μ hμ u hsol t
    by_contra hut
    have hrow := rowDegree_eq_of_isLinearCoupledOscillatorSol_syncTrajectory hμ hsol hut 0 1
    rw [rowDegree_adjMatrix_eq_degree, rowDegree_adjMatrix_eq_degree, hd0, hd1] at hrow
    norm_num at hrow

end Papers.arxiv_2208_09119
