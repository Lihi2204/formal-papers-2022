module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ebraheem Aldahham, Lehel Banjai, "A
   modified convolution quadrature combined with the method of fundamental solutions and
   Galerkin BEM for acoustic scattering", arXiv:2203.00996, https://arxiv.org/abs/2203.00996.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00996.ModifiedCQ
public import Papers.arxiv_2203_00996.SpatialDiscretization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Fully Discrete Modified Convolution Quadrature Systems and Marching-on-in-Time Iteration

Formalizes the first part of Section 6 ("Fully discrete system and algorithmic implementation") of
Aldahham and Banjai (`arXiv:2203.00996v1`, lines 390–438 and Remark 6.1, lines 479–486) under
standard Lean axioms, coupling scalar convolution quadrature (`ConvolutionQuadrature`,
`ModifiedCQ`) with Galerkin BEM and MFS spatial discretizations (`SpatialDiscretization`).
Contour/periodic integral representations, the parallel FFT algorithm, conjugate mode symmetry, and
the decoupled small-$\Delta t$ feasibility witness are formalized in
`Papers/arxiv_2203_00996/ParallelFFT.lean`.

## Main declarations

- Standard fully discrete CQ systems: `systemCQWeight`, `systemCQConv`, `SolvesStandardCQSystem`,
  `standardMOTRhs`, `SolvesStandardCQLeastSquares`, `solvesStandardCQLeastSquares_of_exact`.
- Discrete propagation delay indices and optimality: `delayStep`, `delayTime`,
  `delayTime_optimality`, `delayStep_pos_of_le`.
- Modified generating matrices, weights, and holomorphy: `modSystemGenMatrix`, `modSystemWeight`,
  `differentiableOn_modSystemGenMatrix_apply`, `differentiableOn_modSystemGenMatrix_mfs3D`,
  `differentiableOn_modSystemGenMatrix_mfs2D`, `differentiableOn_galerkinMatrix3D`,
  `differentiableOn_modSystemGenMatrix_galerkin3D`, `hasSum_modSystemWeight_of_differentiableOn`,
  `modSystemConv`, `SolvesModifiedCQSystem`.
- Spatial discretization right-hand sides and bridges: `galerkinSystemRHS`, `mfsSystemRHS`,
  `solvesModifiedCQSystem_galerkin2D_iff`, `solvesModifiedCQSystem_galerkin3D_iff`,
  `solvesModifiedCQSystem_mfs2D_iff`, `solvesModifiedCQSystem_mfs3D_iff`.
- Marching-on-in-time (MOT) least-squares iteration: `modMOTRhs`, `solvesModifiedCQSystem_iff_mot`,
  `SolvesModifiedMOTLeastSquares`, `exists_solvesModifiedMOTLeastSquares`,
  `injective_mulVec_iff_isUnit_conjTranspose_mul_self`,
  `solvesModifiedMOTLeastSquares_unique_of_injective`.
- Small-$\Delta t$ MOT degeneracy and subscript counterexamples:
  `modSystemGenMatrix_and_weight_zero_eq_zero_of_lt`, `not_injective_modSystemWeight_zero_of_le`,
  `modSystemWeight_delayStep_apply_eq`,
  `modSystemWeight_sphereMFSConfig_zero_and_delayStep_ne_zero`, `unitSphereOriginMFSConfig`,
  `modSystemWeight_unitSphereOriginMFSConfig_two_eq`.

## Source correspondence

- Section 6 (`arXiv:2203.00996v1`, Eqs. (6.1)–(6.5), lines
  390–438): standard and modified fully discrete matrix CQ systems, propagation delay indices
  $m_{ij} = \lfloor r_{ij} / \Delta t \rfloor$, generating function $\widetilde{V}(\zeta)$, and
  least-squares marching-on-in-time (MOT) iteration.
- Remark 6.1 (`arXiv:2203.00996v1`, lines 479–486): small-$\Delta t$ vanishing of
  $\widetilde{V}(0)$ and $\widetilde{\omega}_0$ when $\Delta t < \min_{i, j} r_{i, j}$, and failure
  of MOT time-stepping.

## Formalization Notes

In Section 6, Remark 6.1 (`template.tex`, lines 479–486,
specifically line 482 of `arXiv:2203.00996v1`), the displayed identity prints
$(\tilde{\omega}_n)_{ij} = (\widetilde{V}(0))_{ij} = 0$ when $\Delta t < \min_{i, j} r_{i, j}$.
The subscript $n$ on $\tilde{\omega}_n$ is a typographical slip for $0$:
$(\widetilde{\omega}_0)_{ij} = (\widetilde{V}(0))_{ij} = 0$ holds
(`modSystemGenMatrix_and_weight_zero_eq_zero_of_lt`), whereas at the arrival step $n = m_{ij}$ one
has $(\widetilde{\omega}_{m_{ij}})_{ij} \neq 0$
(`modSystemWeight_sphereMFSConfig_zero_and_delayStep_ne_zero`,
`modSystemWeight_unitSphereOriginMFSConfig_two_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_00996

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexOrder ContDiff Matrix Real

/-! ### Standard Fully Discrete Matrix Convolution Quadrature System -/

/-- Matrix-valued standard CQ weight $\omega_n(\Delta t) \in \mathbb{C}^{M \times K}$, defined
entrywise via `cqWeight`. -/
@[expose]
def systemCQWeight {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (n : ℕ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun i j ↦ cqWeight δ dt (fun s ↦ V s i j) n

/-- Definitional unfolding of `systemCQWeight`. -/
theorem systemCQWeight_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (n : ℕ) :
    systemCQWeight V δ dt n = Matrix.of fun i j ↦ cqWeight δ dt (fun s ↦ V s i j) n := rfl

/-- Entrywise evaluation of `systemCQWeight`. -/
@[simp, grind =]
theorem systemCQWeight_apply {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (n : ℕ) (i : Fin M) (j : Fin K) :
    systemCQWeight V δ dt n i j = cqWeight δ dt (fun s ↦ V s i j) n := rfl

/-- Zeroth matrix CQ weight $\omega_0(\Delta t) = V(\delta(0) / \Delta t)$. -/
@[simp, grind =]
theorem systemCQWeight_zero {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ) (dt : ℝ) :
    systemCQWeight V δ dt 0 = V (δ 0 / dt) := by ext i j; simp [systemCQWeight_apply]

/-- Standard discrete matrix-vector CQ operator
$(V(\partial_t^{\Delta t}) \varphi)_n = \sum_{\ell = 0}^n \omega_{n - \ell} \varphi_\ell$. -/
@[expose]
def systemCQConv {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (φ : ℕ → Fin K → ℂ) (n : ℕ) : Fin M → ℂ :=
  ∑ l ∈ Finset.range (n + 1), systemCQWeight V δ dt (n - l) *ᵥ φ l

/-- Definitional unfolding of `systemCQConv`. -/
theorem systemCQConv_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (φ : ℕ → Fin K → ℂ) (n : ℕ) :
    systemCQConv V δ dt φ n =
      ∑ l ∈ Finset.range (n + 1), systemCQWeight V δ dt (n - l) *ᵥ φ l := rfl

/-- Componentwise expansion of `systemCQConv` into scalar `cqDiscreteSeq` sums across columns. -/
theorem systemCQConv_apply_eq_sum_cqDiscreteSeq {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (φ : ℕ → Fin K → ℂ) (n : ℕ) (i : Fin M) :
    systemCQConv V δ dt φ n i =
      ∑ j : Fin K, cqDiscreteSeq δ dt (fun s ↦ V s i j) (fun l ↦ φ l j) n := by
  simp only [systemCQConv_def, Finset.sum_apply, Matrix.mulVec, dotProduct, systemCQWeight_apply,
    cqDiscreteSeq_def]
  exact Finset.sum_comm

/-- Standard fully discrete CQ system $V(\partial_t^{\Delta t}) \varphi(t_n) = g_n$ ($n \le N$). -/
@[expose]
def SolvesStandardCQSystem {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) : Prop :=
  ∀ n ≤ N, systemCQConv V δ dt φ n = g n

/-- Definitional unfolding of `SolvesStandardCQSystem`. -/
theorem solvesStandardCQSystem_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) :
    SolvesStandardCQSystem V δ dt N g φ ↔ ∀ n ≤ N, systemCQConv V δ dt φ n = g n := Iff.rfl

/-- Step-$n$ marching-on-in-time right-hand side for the standard matrix CQ system. -/
@[expose]
def standardMOTRhs {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) (n : ℕ) : Fin M → ℂ :=
  g n - ∑ l ∈ Finset.range n, systemCQWeight V δ dt (n - l) *ᵥ φ l

/-- Definitional unfolding of `standardMOTRhs`. -/
theorem standardMOTRhs_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) (n : ℕ) :
    standardMOTRhs V δ dt g φ n =
      g n - ∑ l ∈ Finset.range n, systemCQWeight V δ dt (n - l) *ᵥ φ l := rfl

/-- Stepwise Euclidean least-squares formulation of the standard matrix CQ system ($n \le N$). -/
@[expose]
def SolvesStandardCQLeastSquares {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) : Prop :=
  ∀ n ≤ N, (systemCQWeight V δ dt 0).IsLeastSquaresSol
    (WithLp.toLp 2 (standardMOTRhs V δ dt g φ n)) (WithLp.toLp 2 (φ n))

/-- Every exact solution of `SolvesStandardCQSystem` satisfies `SolvesStandardCQLeastSquares`. -/
theorem solvesStandardCQLeastSquares_of_exact {M K : ℕ} {V : ℂ → Matrix (Fin M) (Fin K) ℂ}
    {δ : ℂ → ℂ} {dt : ℝ} {N : ℕ} {g : ℕ → Fin M → ℂ} {φ : ℕ → Fin K → ℂ}
    (h : SolvesStandardCQSystem V δ dt N g φ) : SolvesStandardCQLeastSquares V δ dt N g φ :=
  fun n hn ↦ by
    have hmot : systemCQWeight V δ dt 0 *ᵥ φ n = standardMOTRhs V δ dt g φ n := by
      have hn' := h n hn
      rw [systemCQConv_def, Finset.sum_range_succ, Nat.sub_self, add_comm] at hn'
      exact eq_sub_of_add_eq hn'
    exact Matrix.isLeastSquaresSol_of_toEuclideanLin_eq (by
      ext i; simpa [Matrix.toLpLin_apply] using congrFun hmot i)

/-! ### Entrywise Propagation Delay Indices and Optimality Characterization -/

/-- Discrete propagation delay step $m_{ij} = \lfloor r_{ij} / \Delta t \rfloor_+$. -/
@[expose]
def delayStep (dt r_ij : ℝ) : ℕ := ⌊r_ij / dt⌋₊

/-- Definitional unfolding of `delayStep`. -/
theorem delayStep_def (dt r_ij : ℝ) : delayStep dt r_ij = ⌊r_ij / dt⌋₊ := rfl

/-- Zero distance yields zero delay steps. -/
@[simp, grind =]
theorem delayStep_zero_right (dt : ℝ) : delayStep dt 0 = 0 := by simp [delayStep_def]

/-- Discrete propagation delay grid time $t_{m_{ij}} = m_{ij} \Delta t$. -/
@[expose]
def delayTime (dt r_ij : ℝ) : ℝ := (delayStep dt r_ij : ℝ) * dt

/-- Definitional unfolding of `delayTime`. -/
theorem delayTime_def (dt r_ij : ℝ) : delayTime dt r_ij = (delayStep dt r_ij : ℝ) * dt := rfl

/-- **Optimality characterization of the discrete propagation delay time $t_{m_{ij}}$**: for
$\Delta t > 0$ and $r_{ij} \ge 0$, $0 \le t_{m_{ij}} \le r_{ij} < (m_{ij} + 1) \Delta t$ and
$t_{m_{ij}}$ is the largest grid time $k \Delta t$ ($k \in \mathbb{N}$) not exceeding $r_{ij}$. -/
theorem delayTime_optimality {dt r_ij : ℝ} (hdt : 0 < dt) (hr : 0 ≤ r_ij) :
    0 ≤ delayTime dt r_ij ∧ delayTime dt r_ij ≤ r_ij ∧
      r_ij < (delayStep dt r_ij + 1 : ℝ) * dt ∧
      (∀ k : ℕ, (k : ℝ) * dt ≤ r_ij ↔ k ≤ delayStep dt r_ij) := by
  have hdiv_nn : 0 ≤ r_ij / dt := div_nonneg hr hdt.le
  refine ⟨by rw [delayTime_def]; positivity, ?_, ?_, fun k ↦ ?_⟩
  · rw [delayTime_def, delayStep_def, ← le_div_iff₀ hdt]; exact Nat.floor_le hdiv_nn
  · rw [delayStep_def, ← div_lt_iff₀ hdt]; exact Nat.lt_floor_add_one (r_ij / dt)
  · rw [delayStep_def, ← le_div_iff₀ hdt, Nat.le_floor_iff hdiv_nn]

/-- Strict positivity `0 < delayStep dt r_ij` holds whenever $0 < \Delta t \le r_{ij}$. -/
theorem delayStep_pos_of_le {dt r_ij : ℝ} (hdt : 0 < dt) (hle : dt ≤ r_ij) :
    0 < delayStep dt r_ij :=
  Nat.succ_le_iff.mp (((delayTime_optimality hdt (hdt.le.trans hle)).2.2.2 1).mp (by simpa))

/-! ### Modified Fully Discrete Matrix Convolution Quadrature System -/

/-- Modified generating matrix $\widetilde{V}(\zeta) \in \mathbb{C}^{M \times K}$ with $(i, j)$
entry $\zeta^{m_{ij}} e^{m_{ij} \delta(\zeta)} V(\delta(\zeta) / \Delta t)_{ij}$, where
$m_{ij} = \lfloor r_{ij} / \Delta t \rfloor_+$. -/
@[expose]
def modSystemGenMatrix {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (ζ : ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun i j ↦ modCQGenFun δ (fun s ↦ V s i j) dt (delayStep dt (r i j)) ζ

/-- Definitional unfolding of `modSystemGenMatrix`. -/
theorem modSystemGenMatrix_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (ζ : ℂ) :
    modSystemGenMatrix V δ dt r ζ =
      Matrix.of fun i j ↦ modCQGenFun δ (fun s ↦ V s i j) dt (delayStep dt (r i j)) ζ := rfl

/-- Entrywise reduction of `modSystemGenMatrix` to `modCQGenFun`. -/
@[simp, grind =]
theorem modSystemGenMatrix_apply {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (ζ : ℂ) (i : Fin M) (j : Fin K) :
    modSystemGenMatrix V δ dt r ζ i j =
      modCQGenFun δ (fun s ↦ V s i j) dt (delayStep dt (r i j)) ζ := rfl

/-- Explicit entrywise formula $\widetilde{V}(\zeta)_{ij} =
\zeta^{m_{ij}} e^{m_{ij} \delta(\zeta)} V(\delta(\zeta) / \Delta t)_{ij}$. -/
theorem modSystemGenMatrix_apply_eq {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (ζ : ℂ) (i : Fin M) (j : Fin K) :
    modSystemGenMatrix V δ dt r ζ i j =
      ζ ^ delayStep dt (r i j) * Complex.exp ((delayStep dt (r i j) : ℂ) * δ ζ) *
        V (δ ζ / dt) i j := modCQGenFun_def δ (fun s ↦ V s i j) dt (delayStep dt (r i j)) ζ

/-- Entrywise formula for `modSystemGenMatrix` in terms of `delayTime dt (r i j)` ($\Delta t \neq
0$). -/
theorem modSystemGenMatrix_apply_eq_delayTime {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) {dt : ℝ} (hdt : dt ≠ 0) (r : Fin M → Fin K → ℝ) (ζ : ℂ) (i : Fin M) (j : Fin K) :
    modSystemGenMatrix V δ dt r ζ i j = ζ ^ delayStep dt (r i j) *
      Complex.exp ((delayTime dt (r i j) : ℂ) * (δ ζ / dt)) * V (δ ζ / dt) i j := by
  rw [modSystemGenMatrix_apply, delayTime_def]
  exact modCQGenFun_eq_tm δ (fun s ↦ V s i j) hdt (delayStep dt (r i j)) ζ

/-- At zero delay distances $r \equiv 0$, `modSystemGenMatrix` reduces to $V(\delta(\zeta)/\Delta
t)$. -/
@[simp, grind =]
theorem modSystemGenMatrix_zero_dist {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (ζ : ℂ) : modSystemGenMatrix V δ dt (fun _ _ ↦ 0) ζ = V (δ ζ / dt) := by
  ext i j; rw [modSystemGenMatrix_apply_eq]; simp

/-- Modified matrix CQ weights $\widetilde{\omega}_n \in \mathbb{C}^{M \times K}$, defined entrywise
as the $n$-th Taylor coefficient of `modSystemGenMatrix` at $\zeta = 0$ via `modCQWeight`. -/
@[expose]
def modSystemWeight {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (n : ℕ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun i j ↦ modCQWeight δ (fun s ↦ V s i j) dt (delayStep dt (r i j)) n

/-- Definitional unfolding of `modSystemWeight`. -/
theorem modSystemWeight_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (n : ℕ) :
    modSystemWeight V δ dt r n =
      Matrix.of fun i j ↦ modCQWeight δ (fun s ↦ V s i j) dt (delayStep dt (r i j)) n := rfl

/-- Entrywise evaluation of `modSystemWeight`. -/
@[simp, grind =]
theorem modSystemWeight_apply {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (n : ℕ) (i : Fin M) (j : Fin K) :
    modSystemWeight V δ dt r n i j =
      modCQWeight δ (fun s ↦ V s i j) dt (delayStep dt (r i j)) n := rfl

/-- Entrywise Taylor-derivative expression of `modSystemWeight`. -/
theorem modSystemWeight_apply_eq_iteratedDeriv {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ) (n : ℕ) (i : Fin M) (j : Fin K) :
    modSystemWeight V δ dt r n i j =
      iteratedDeriv n (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i j) 0 / n.factorial :=
  modCQWeight_def δ (fun s ↦ V s i j) dt (delayStep dt (r i j)) n

/-- At zero delay distances $r \equiv 0$, `modSystemWeight` coincides with `systemCQWeight`. -/
@[simp, grind =]
theorem modSystemWeight_zero_dist {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (n : ℕ) : modSystemWeight V δ dt (fun _ _ ↦ 0) n = systemCQWeight V δ dt n := by
  ext i j; rw [modSystemWeight_apply_eq_iteratedDeriv, systemCQWeight_apply, cqWeight_def]
  simp only [modSystemGenMatrix_zero_dist]

/-- Entrywise holomorphy of `modSystemGenMatrix` on `Metric.ball 0 1` under A-stability of $\delta$
and right-half-plane holomorphy of $s \mapsto V(s)_{ij}$. -/
theorem differentiableOn_modSystemGenMatrix_apply {M K : ℕ} {V : ℂ → Matrix (Fin M) (Fin K) ℂ}
    {δ : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt) (r : Fin M → Fin K → ℝ)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re) {i : Fin M} {j : Fin K}
    (hV : DifferentiableOn ℂ (fun s ↦ V s i j) {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i j) (Metric.ball 0 1) :=
  differentiableOn_modCQGenFun hdt (delayStep dt (r i j)) hδ_diff hδ_re hV

/-- Entrywise open-unit-disk holomorphy of `modSystemGenMatrix` for 3D MFS (`mfsMatrix3D cfg`). -/
theorem differentiableOn_modSystemGenMatrix_mfs3D {M K : ℕ} (cfg : MFSConfig 3 M K)
    {δ : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt) (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re) (i : Fin M) (j : Fin K) :
    DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix (mfsMatrix3D cfg) δ dt (mfsDist cfg) ζ i j)
      (Metric.ball 0 1) := by
  refine differentiableOn_modSystemGenMatrix_apply hdt (mfsDist cfg) hδ_diff hδ_re ?_
  have hfun : (fun s : ℂ ↦ mfsMatrix3D cfg s i j) = fun s : ℂ ↦
      Complex.exp (-s * (mfsDist cfg i j : ℂ)) / (4 * Real.pi * (mfsDist cfg i j : ℂ)) := by
    ext s; rw [mfsMatrix3D_apply, laplaceWaveKernel3D_def]
  rw [hfun]; exact (((differentiable_id.neg.mul_const _).cexp).div_const _).differentiableOn

/-- Entrywise open-unit-disk holomorphy of `modSystemGenMatrix` for 2D MFS (`mfsMatrix2D cfg`). -/
theorem differentiableOn_modSystemGenMatrix_mfs2D {M K : ℕ} (cfg : MFSConfig 2 M K)
    {δ : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt) (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re) (i : Fin M) (j : Fin K) :
    DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix (mfsMatrix2D cfg) δ dt (mfsDist cfg) ζ i j)
      (Metric.ball 0 1) := by
  refine differentiableOn_modSystemGenMatrix_apply hdt (mfsDist cfg) hδ_diff hδ_re ?_
  have hfun : (fun s : ℂ ↦ mfsMatrix2D cfg s i j) =
      fun s : ℂ ↦ (2 * Real.pi : ℂ)⁻¹ * Complex.besselK 0 (s * (mfsDist cfg i j : ℂ)) := by
    ext s; rw [mfsMatrix2D_apply, laplaceWaveKernel2D_def]
  rw [hfun]
  refine DifferentiableOn.const_mul ?_ _
  exact (Complex.differentiableOn_besselK 0).comp (differentiable_id.mul_const _).differentiableOn
    fun s (hs : 0 < s.re) ↦ by simpa [Complex.mul_re] using mul_pos hs (mfsDist_pos cfg i j)

/-- Right-half-plane holomorphy of separated 3D Galerkin BEM panel entries `galerkinMatrix3D P · i
j` (`0 < r_ij ≤ ‖x - y‖` on `P.panel j ×ˢ P.panel i`), proved by dominated complex differentiation
under the double panel surface integral. -/
theorem differentiableOn_galerkinMatrix3D {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    (P : BoundaryPanelPartition 3 M Γ) {i j : Fin M} {r_ij : ℝ} (hr : 0 < r_ij)
    (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r_ij ≤ ‖x - y‖) :
    DifferentiableOn ℂ (fun s ↦ galerkinMatrix3D P s i j) {s : ℂ | 0 < s.re} := by
  let μj := (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (P.panel j)
  let μi := (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (P.panel i)
  have : IsFiniteMeasure μj := P.isFiniteMeasure_restrict_panel j
  have : IsFiniteMeasure μi := P.isFiniteMeasure_restrict_panel i
  let S := P.panel j ×ˢ P.panel i
  have hS : MeasurableSet S := (P.measurableSet_panel j).prod (P.measurableSet_panel i)
  let F : ℂ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun w p ↦ S.indicator (fun q ↦ laplaceWaveKernel3D w ‖q.1 - q.2‖) p
  let F' : ℂ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun w p ↦ S.indicator (fun q ↦ -Complex.exp (-w * (‖q.1 - q.2‖ : ℂ)) / (4 * Real.pi)) p
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (μj.prod μi) := fun w ↦ by
    refine (aestronglyMeasurable_indicator_iff hS).mpr (ContinuousOn.aestronglyMeasurable ?_ hS)
    intro p hp
    have hpos : 0 < ‖p.1 - p.2‖ := hr.trans_le (hsep p.1 hp.1 p.2 hp.2)
    have hp_ne : 4 * (Real.pi : ℂ) * (‖p.1 - p.2‖ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Complex.ofReal_ne_zero.mpr hpos.ne')
    have heq : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        laplaceWaveKernel3D w ‖q.1 - q.2‖) = fun q ↦
        Complex.exp (-w * (‖q.1 - q.2‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖q.1 - q.2‖ : ℂ)) :=
      funext fun q ↦ laplaceWaveKernel3D_def w ‖q.1 - q.2‖
    rw [heq]
    exact (by fun_prop (disch := exact hp_ne) : ContinuousAt _ p).continuousWithinAt
  have hF_int : ∀ {w : ℂ}, 0 < w.re → Integrable (F w) (μj.prod μi) := fun {w} hw ↦ by
    refine (integrable_const (4 * Real.pi * r_ij)⁻¹).mono' (hF_meas w)
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · have hd : r_ij ≤ ‖p.1 - p.2‖ := hsep p.1 hp.1 p.2 hp.2
      have hpos : 0 < ‖p.1 - p.2‖ := hr.trans_le hd
      simp only [F, indicator_of_mem hp, laplaceWaveKernel3D_def, norm_div, Complex.norm_exp,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg hpos.le]
      have hre : (-w * (‖p.1 - p.2‖ : ℂ)).re = -w.re * ‖p.1 - p.2‖ := by simp
      rw [hre]
      have hexp : Real.exp (-w.re * ‖p.1 - p.2‖) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-w.re * ‖p.1 - p.2‖) / (4 * Real.pi * ‖p.1 - p.2‖)
          ≤ 1 / (4 * Real.pi * ‖p.1 - p.2‖) := div_le_div_of_nonneg_right hexp (by positivity)
        _ ≤ 1 / (4 * Real.pi * r_ij) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hd (by positivity))
        _ = (4 * Real.pi * r_ij)⁻¹ := one_div _
    · simp only [F, indicator_of_notMem hp, norm_zero]; positivity
  have hgal_eq : ∀ {w : ℂ}, 0 < w.re → ∫ p, F w p ∂(μj.prod μi) = galerkinMatrix3D P w i j :=
    fun {w} hw ↦ by
      rw [integral_prod (F w) (hF_int hw), galerkinMatrix3D_def,
        galerkinMatrix_apply_eq_panel_integral]
      exact setIntegral_congr_fun (P.measurableSet_panel j) fun x hx ↦
        setIntegral_congr_fun (P.measurableSet_panel i) fun y hy ↦
          indicator_of_mem (mk_mem_prod hx hy) _
  intro s₀ (hs₀ : 0 < s₀.re)
  have hF'_meas : AEStronglyMeasurable (F' s₀) (μj.prod μi) :=
    (aestronglyMeasurable_indicator_iff hS).mpr
      ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable hS)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μj.prod μi) (s := {w : ℂ | 0 < w.re}) (F := F) (F' := F')
    (bound := fun _ ↦ (4 * Real.pi)⁻¹)
    (hopen.mem_nhds hs₀)
    (Eventually.of_forall hF_meas)
    (hF_int hs₀)
    hF'_meas
    (Eventually.of_forall fun p w (hw : 0 < w.re) ↦ by
      by_cases hp : p ∈ S
      · have hpos : 0 < ‖p.1 - p.2‖ := hr.trans_le (hsep p.1 hp.1 p.2 hp.2)
        simp only [F', indicator_of_mem hp, norm_div, norm_neg, Complex.norm_exp, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hre : (-w * (‖p.1 - p.2‖ : ℂ)).re = -w.re * ‖p.1 - p.2‖ := by simp
        rw [hre, ← one_div]
        exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity)
      · simp only [F', indicator_of_notMem hp, norm_zero]; positivity)
    (integrable_const (4 * Real.pi)⁻¹)
    (Eventually.of_forall fun p w _ ↦ by
      by_cases hp : p ∈ S
      · have hpos : 0 < ‖p.1 - p.2‖ := hr.trans_le (hsep p.1 hp.1 p.2 hp.2)
        have hdC : (‖p.1 - p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have hfun : (fun u : ℂ ↦ F u p) = fun u : ℂ ↦
            Complex.exp (-u * (‖p.1 - p.2‖ : ℂ)) / (4 * Real.pi * (‖p.1 - p.2‖ : ℂ)) :=
          funext fun u ↦ by simp [F, hp, laplaceWaveKernel3D_def]
        rw [hfun]
        have hlin : HasDerivAt (fun u : ℂ ↦ -u * (‖p.1 - p.2‖ : ℂ)) (-(‖p.1 - p.2‖ : ℂ)) w := by
          simpa using ((hasDerivAt_id w).neg.mul_const (‖p.1 - p.2‖ : ℂ))
        refine (hlin.cexp.div_const (4 * Real.pi * (‖p.1 - p.2‖ : ℂ))).congr_deriv ?_
        simp only [F', indicator_of_mem hp]
        field_simp [hdC, Real.pi_ne_zero]
      · have hfun : (fun u : ℂ ↦ F u p) = fun _ ↦ 0 := funext fun u ↦ indicator_of_notMem hp _
        rw [hfun]; simpa [F', indicator_of_notMem hp] using hasDerivAt_const w (0 : ℂ))).2
  exact (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hs₀)
    fun w hw ↦ (hgal_eq hw).symm)).differentiableAt.differentiableWithinAt

/-- Entrywise open-unit-disk holomorphy of `modSystemGenMatrix` for separated 3D Galerkin BEM panels
(`0 < r i j` with `r i j ≤ ‖x - y‖` on `P.panel j ×ˢ P.panel i`). -/
theorem differentiableOn_modSystemGenMatrix_galerkin3D {M : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin 3))} (P : BoundaryPanelPartition 3 M Γ)
    {δ : ℂ → ℂ} {dt : ℝ} (hdt : 0 < dt) (r : Fin M → Fin M → ℝ)
    (hδ_diff : DifferentiableOn ℂ δ (Metric.ball 0 1))
    (hδ_re : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (δ ζ).re) {i j : Fin M}
    (hr : 0 < r i j) (hsep : ∀ x ∈ P.panel j, ∀ y ∈ P.panel i, r i j ≤ ‖x - y‖) :
    DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix (galerkinMatrix3D P) δ dt r ζ i j)
      (Metric.ball 0 1) :=
  differentiableOn_modSystemGenMatrix_apply hdt r hδ_diff hδ_re
    (differentiableOn_galerkinMatrix3D P hr hsep)

/-- **Entrywise power-series expansion of `modSystemGenMatrix`** on `Metric.ball 0 1`. -/
theorem hasSum_modSystemWeight_of_differentiableOn {M K : ℕ} {V : ℂ → Matrix (Fin M) (Fin K) ℂ}
    {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ} {i : Fin M} {j : Fin K}
    (hdiff : DifferentiableOn ℂ (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i j) (Metric.ball 0 1))
    {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun n : ℕ ↦ modSystemWeight V δ dt r n i j * ζ ^ n)
      (modSystemGenMatrix V δ dt r ζ i j) := by
  refine (Complex.hasSum_taylorSeries_on_ball hdiff
    (by simpa [Metric.mem_ball] using hζ)).congr_fun fun n ↦ ?_
  simp only [modSystemWeight_apply_eq_iteratedDeriv, sub_zero, smul_eq_mul, div_eq_mul_inv]; ring

/-- **Entrywise causal vanishing of `modSystemWeight`**: $(\widetilde{\omega}_n)_{ij} = 0$ for all
$n < m_{ij} = \lfloor r_{ij} / \Delta t \rfloor_+$. -/
theorem modSystemWeight_apply_eq_zero_of_lt {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ) {i : Fin M} {j : Fin K} {n : ℕ}
    (h : n < delayStep dt (r i j))
    (hF : ContDiffAt ℂ n
      (fun ζ ↦ Complex.exp ((delayStep dt (r i j) : ℂ) * δ ζ) * V (δ ζ / dt) i j) 0) :
    modSystemWeight V δ dt r n i j = 0 := modCQWeight_eq_zero_of_lt δ (fun s ↦ V s i j) dt h hF

/-- Unconditional vanishing of $(\widetilde{\omega}_0)_{ij}$ whenever
$0 < \mathrm{delayStep}(dt, r_{ij})$. -/
theorem modSystemWeight_zero_apply_eq_zero_of_pos {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ) {i : Fin M} {j : Fin K}
    (hm : 0 < delayStep dt (r i j)) :
    modSystemWeight V δ dt r 0 i j = 0 := modCQWeight_zero δ (fun s ↦ V s i j) dt hm

/-- Modified discrete matrix-vector CQ operator
$(V(\widetilde{\partial}_t^{\Delta t}) \widetilde{\varphi})_n =
\sum_{\ell = 0}^n \widetilde{\omega}_{n - \ell} \widetilde{\varphi}_\ell$. -/
@[expose]
def modSystemConv {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (φ : ℕ → Fin K → ℂ) (n : ℕ) : Fin M → ℂ :=
  ∑ l ∈ Finset.range (n + 1), modSystemWeight V δ dt r (n - l) *ᵥ φ l

/-- Definitional unfolding of `modSystemConv`. -/
theorem modSystemConv_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (φ : ℕ → Fin K → ℂ) (n : ℕ) :
    modSystemConv V δ dt r φ n =
      ∑ l ∈ Finset.range (n + 1), modSystemWeight V δ dt r (n - l) *ᵥ φ l := rfl

/-- At zero delay distances $r \equiv 0$, `modSystemConv` coincides with `systemCQConv`. -/
@[simp, grind =]
theorem modSystemConv_zero_dist {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (φ : ℕ → Fin K → ℂ) (n : ℕ) :
    modSystemConv V δ dt (fun _ _ ↦ 0) φ n = systemCQConv V δ dt φ n := by
  simp [modSystemConv_def, systemCQConv_def]

/-- Modified fully discrete CQ system $V(\widetilde{\partial}_t^{\Delta t}) \widetilde{\varphi}(t_n)
= g_n$ for $n = 0, \dots, N$ (instantiated on `galerkinMatrix2D`/`galerkinMatrix3D` with
`panelDist` or on `mfsMatrix2D`/`mfsMatrix3D` with `mfsDist`). -/
@[expose]
def SolvesModifiedCQSystem {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) : Prop :=
  ∀ n ≤ N, modSystemConv V δ dt r φ n = g n

/-- Definitional unfolding of `SolvesModifiedCQSystem`. -/
theorem solvesModifiedCQSystem_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) :
    SolvesModifiedCQSystem V δ dt r N g φ ↔ ∀ n ≤ N, modSystemConv V δ dt r φ n = g n := Iff.rfl

/-! ### Spatial Discretization Right-Hand Sides and Galerkin/MFS System Bridges -/

/-- Discrete time-sampled Galerkin right-hand side sequence
$g_n = \mathbf{g}(n \Delta t) \in \mathbb{C}^M$ obtained by sampling `galerkinRHS P g` at the
temporal grid points $t_n = n \Delta t$. -/
@[expose]
def galerkinSystemRHS {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (dt : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (i : Fin M) : ℂ :=
  (galerkinRHS P g ((n : ℝ) * dt) i : ℂ)

/-- Definitional unfolding of `galerkinSystemRHS`. -/
theorem galerkinSystemRHS_def {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (dt : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (i : Fin M) :
    galerkinSystemRHS P dt g n i = (galerkinRHS P g ((n : ℝ) * dt) i : ℂ) := rfl

/-- Single-panel integral evaluation of `galerkinSystemRHS`. -/
@[simp, grind =]
theorem galerkinSystemRHS_apply {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (dt : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (i : Fin M) :
    galerkinSystemRHS P dt g n i =
      ((∫ x in P.panel i, g ((n : ℝ) * dt) x ∂μHE[d - 1] : ℝ) : ℂ) := by
  rw [galerkinSystemRHS_def, galerkinRHS_eq_panel_integral]

/-- Real-valuedness (conjugation invariance) of `galerkinSystemRHS`. -/
@[grind =]
theorem conj_galerkinSystemRHS {d M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (P : BoundaryPanelPartition d M Γ) (dt : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (i : Fin M) :
    starRingEnd ℂ (galerkinSystemRHS P dt g n i) = galerkinSystemRHS P dt g n i :=
  Complex.conj_ofReal _

/-- Discrete time-sampled MFS collocation right-hand side sequence
$g_n = \mathbf{g}(n \Delta t) \in \mathbb{C}^M$ obtained by sampling `mfsRHS cfg g` at
$t_n = n \Delta t$. -/
@[expose]
def mfsSystemRHS {d M K : ℕ} (cfg : MFSConfig d M K) (dt : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (i : Fin M) : ℂ :=
  (mfsRHS cfg g ((n : ℝ) * dt) i : ℂ)

/-- Definitional unfolding of `mfsSystemRHS`. -/
theorem mfsSystemRHS_def {d M K : ℕ} (cfg : MFSConfig d M K) (dt : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (i : Fin M) :
    mfsSystemRHS cfg dt g n i = (mfsRHS cfg g ((n : ℝ) * dt) i : ℂ) := rfl

/-- Collocation-point evaluation of `mfsSystemRHS`. -/
@[simp, grind =]
theorem mfsSystemRHS_apply {d M K : ℕ} (cfg : MFSConfig d M K) (dt : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (i : Fin M) :
    mfsSystemRHS cfg dt g n i = (g ((n : ℝ) * dt) (cfg.colloc i) : ℂ) := by
  rw [mfsSystemRHS_def, mfsRHS_apply]

/-- Real-valuedness (conjugation invariance) of `mfsSystemRHS`. -/
@[grind =]
theorem conj_mfsSystemRHS {d M K : ℕ} (cfg : MFSConfig d M K) (dt : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (i : Fin M) :
    starRingEnd ℂ (mfsSystemRHS cfg dt g n i) = mfsSystemRHS cfg dt g n i :=
  Complex.conj_ofReal _

/-- Explicit 2D Galerkin BEM specialization of `SolvesModifiedCQSystem` with `panelDist P` and
`galerkinSystemRHS P dt g`. -/
theorem solvesModifiedCQSystem_galerkin2D_iff {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (P : BoundaryPanelPartition 2 M Γ) (δ : ℂ → ℂ) (dt : ℝ) (N : ℕ)
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (φ : ℕ → Fin M → ℂ) :
    SolvesModifiedCQSystem (galerkinMatrix2D P) δ dt (panelDist P) N
        (galerkinSystemRHS P dt g) φ ↔
      ∀ n ≤ N, ∀ i : Fin M,
        modSystemConv (galerkinMatrix2D P) δ dt (panelDist P) φ n i =
          ((∫ x in P.panel i, g ((n : ℝ) * dt) x ∂μHE[1] : ℝ) : ℂ) := by
  simp [SolvesModifiedCQSystem, funext_iff]

/-- Explicit 3D Galerkin BEM specialization of `SolvesModifiedCQSystem` with `panelDist P` and
`galerkinSystemRHS P dt g`. -/
theorem solvesModifiedCQSystem_galerkin3D_iff {M : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    (P : BoundaryPanelPartition 3 M Γ) (δ : ℂ → ℂ) (dt : ℝ) (N : ℕ)
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (φ : ℕ → Fin M → ℂ) :
    SolvesModifiedCQSystem (galerkinMatrix3D P) δ dt (panelDist P) N
        (galerkinSystemRHS P dt g) φ ↔
      ∀ n ≤ N, ∀ i : Fin M,
        modSystemConv (galerkinMatrix3D P) δ dt (panelDist P) φ n i =
          ((∫ x in P.panel i, g ((n : ℝ) * dt) x ∂μHE[2] : ℝ) : ℂ) := by
  simp [SolvesModifiedCQSystem, funext_iff]

/-- Explicit 2D MFS specialization of `SolvesModifiedCQSystem` with `mfsDist cfg` and
`mfsSystemRHS cfg dt g`. -/
theorem solvesModifiedCQSystem_mfs2D_iff {M K : ℕ} (cfg : MFSConfig 2 M K) (δ : ℂ → ℂ)
    (dt : ℝ) (N : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (φ : ℕ → Fin K → ℂ) :
    SolvesModifiedCQSystem (mfsMatrix2D cfg) δ dt (mfsDist cfg) N (mfsSystemRHS cfg dt g) φ ↔
      ∀ n ≤ N, ∀ i : Fin M,
        modSystemConv (mfsMatrix2D cfg) δ dt (mfsDist cfg) φ n i =
          (g ((n : ℝ) * dt) (cfg.colloc i) : ℂ) := by
  simp [SolvesModifiedCQSystem, funext_iff]

/-- Explicit 3D MFS specialization of `SolvesModifiedCQSystem` with `mfsDist cfg` and
`mfsSystemRHS cfg dt g`. -/
theorem solvesModifiedCQSystem_mfs3D_iff {M K : ℕ} (cfg : MFSConfig 3 M K) (δ : ℂ → ℂ)
    (dt : ℝ) (N : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (φ : ℕ → Fin K → ℂ) :
    SolvesModifiedCQSystem (mfsMatrix3D cfg) δ dt (mfsDist cfg) N (mfsSystemRHS cfg dt g) φ ↔
      ∀ n ≤ N, ∀ i : Fin M,
        modSystemConv (mfsMatrix3D cfg) δ dt (mfsDist cfg) φ n i =
          (g ((n : ℝ) * dt) (cfg.colloc i) : ℂ) := by
  simp [SolvesModifiedCQSystem, funext_iff]

/-! ### Marching-on-in-Time (MOT) Least-Squares Iteration -/

/-- Step-$n$ marching-on-in-time right-hand side
$g_n - \sum_{\ell = 0}^{n - 1} \widetilde{\omega}_{n - \ell} \widetilde{\varphi}_\ell$. -/
@[expose]
def modMOTRhs {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) (n : ℕ) :
    Fin M → ℂ :=
  g n - ∑ l ∈ Finset.range n, modSystemWeight V δ dt r (n - l) *ᵥ φ l

/-- Definitional unfolding of `modMOTRhs`. -/
theorem modMOTRhs_def {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) (n : ℕ) :
    modMOTRhs V δ dt r g φ n =
      g n - ∑ l ∈ Finset.range n, modSystemWeight V δ dt r (n - l) *ᵥ φ l := rfl

/-- At step $n = 0$, `modMOTRhs` equals $g_0$. -/
@[simp, grind =]
theorem modMOTRhs_zero {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) :
    modMOTRhs V δ dt r g φ 0 = g 0 := by simp [modMOTRhs_def]

/-- Strict causal history dependence of `modMOTRhs` on $\widetilde{\varphi}_0, \dots,
\widetilde{\varphi}_{n-1}$. -/
theorem modMOTRhs_congr_lt {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (g : ℕ → Fin M → ℂ) {φ₁ φ₂ : ℕ → Fin K → ℂ} {n : ℕ}
    (h : ∀ l < n, φ₁ l = φ₂ l) : modMOTRhs V δ dt r g φ₁ n = modMOTRhs V δ dt r g φ₂ n := by
  rw [modMOTRhs_def, modMOTRhs_def]; congr 1
  exact Finset.sum_congr rfl fun l hl ↦ by rw [h l (Finset.mem_range.mp hl)]

/-- **Exact MOT step equivalence**:
$(V(\widetilde{\partial}_t^{\Delta t}) \widetilde{\varphi})_n = g_n$ iff
$\widetilde{\omega}_0 \widetilde{\varphi}_n = \mathrm{modMOTRhs}_n$. -/
theorem modSystemConv_eq_iff_modMOTRhs {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) (n : ℕ) :
    modSystemConv V δ dt r φ n = g n ↔
      modSystemWeight V δ dt r 0 *ᵥ φ n = modMOTRhs V δ dt r g φ n := by
  rw [modSystemConv_def, Finset.sum_range_succ, Nat.sub_self, add_comm, modMOTRhs_def,
    eq_sub_iff_add_eq]

/-- **Exact MOT equivalence across $n = 0, \dots, N$**. -/
theorem solvesModifiedCQSystem_iff_mot {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) :
    SolvesModifiedCQSystem V δ dt r N g φ ↔
      ∀ n ≤ N, modSystemWeight V δ dt r 0 *ᵥ φ n = modMOTRhs V δ dt r g φ n :=
  forall₂_congr fun n _ ↦ modSystemConv_eq_iff_modMOTRhs V δ dt r g φ n

/-- **Modified MOT Euclidean least-squares iteration** over $n = 0, \dots, N$ via
`Matrix.IsLeastSquaresSol` (used in particular for overdetermined MFS with $M \ge K$). -/
@[expose]
def SolvesModifiedMOTLeastSquares {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ)
    (dt : ℝ) (r : Fin M → Fin K → ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ) : Prop :=
  ∀ n ≤ N, (modSystemWeight V δ dt r 0).IsLeastSquaresSol
    (WithLp.toLp 2 (modMOTRhs V δ dt r g φ n)) (WithLp.toLp 2 (φ n))

/-- Every exact solution of `SolvesModifiedCQSystem` satisfies `SolvesModifiedMOTLeastSquares`. -/
theorem solvesModifiedMOTLeastSquares_of_exact {M K : ℕ} {V : ℂ → Matrix (Fin M) (Fin K) ℂ}
    {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ} {N : ℕ} {g : ℕ → Fin M → ℂ} {φ : ℕ → Fin K → ℂ}
    (h : SolvesModifiedCQSystem V δ dt r N g φ) : SolvesModifiedMOTLeastSquares V δ dt r N g φ :=
  fun n hn ↦ Matrix.isLeastSquaresSol_of_toEuclideanLin_eq (by
    ext i
    simpa [Matrix.toLpLin_apply] using
      congrFun ((modSystemConv_eq_iff_modMOTRhs V δ dt r g φ n).mp (h n hn)) i)

/-- **Unconditional existence of a modified MOT least-squares solution** via `Matrix.pinv`. -/
theorem exists_solvesModifiedMOTLeastSquares {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ) (N : ℕ) (g : ℕ → Fin M → ℂ) :
    ∃ φ : ℕ → Fin K → ℂ, SolvesModifiedMOTLeastSquares V δ dt r N g φ := by
  induction N with
  | zero =>
    refine ⟨fun _ ↦ ((modSystemWeight V δ dt r 0).pinv.toEuclideanLin (WithLp.toLp 2 (g 0))).ofLp,
      fun n hn ↦ ?_⟩
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    simpa only [modMOTRhs_zero, WithLp.toLp_ofLp] using
      Matrix.isLeastSquaresSol_pinv (modSystemWeight V δ dt r 0) (WithLp.toLp 2 (g 0))
  | succ N ih =>
    obtain ⟨φ₀, hφ₀⟩ := ih
    let v : Fin K → ℂ := ((modSystemWeight V δ dt r 0).pinv.toEuclideanLin
      (WithLp.toLp 2 (modMOTRhs V δ dt r g φ₀ (N + 1)))).ofLp
    refine ⟨Function.update φ₀ (N + 1) v, fun n hn ↦ ?_⟩
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [modMOTRhs_congr_lt V δ dt r g fun l hl ↦ Function.update_of_ne hl.ne _ _,
        Function.update_self]
      simpa only [v, WithLp.toLp_ofLp] using Matrix.isLeastSquaresSol_pinv
        (modSystemWeight V δ dt r 0) (WithLp.toLp 2 (modMOTRhs V δ dt r g φ₀ (N + 1)))
    · rw [modMOTRhs_congr_lt V δ dt r g fun l hl ↦ Function.update_of_ne (hl.trans hlt).ne _ _,
        Function.update_of_ne hlt.ne]
      exact hφ₀ n (Nat.lt_succ_iff.mp hlt)

/-- Equivalence between injectivity of `A.mulVec` and invertibility of the normal matrix
$A^{\mathrm{H}} A$ ("invertible in the least-squares sense"). -/
theorem injective_mulVec_iff_isUnit_conjTranspose_mul_self {M K : ℕ}
    (A : Matrix (Fin M) (Fin K) ℂ) : Function.Injective A.mulVec ↔ IsUnit (Aᴴ * A) := by
  refine ⟨fun hinj ↦ ?_, fun hu x y hxy ↦ ?_⟩
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have hsub : (Aᴴ * A).toEuclideanLin (WithLp.toLp 2 (x - y)) = 0 := by
      ext i; simpa [Matrix.toLpLin_apply, Matrix.mulVec_sub, sub_eq_zero] using congrFun hxy i
    have hzero : A.toEuclideanLin (WithLp.toLp 2 (x - y)) = 0 := inner_self_eq_zero.mp (by
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        hsub, inner_zero_right] using
        A.inner_toEuclideanLin_toEuclideanLin 1 (WithLp.toLp 2 (x - y)))
    exact hinj (sub_eq_zero.mp (by
      ext i; simpa [Matrix.toLpLin_apply, Matrix.mulVec_sub] using
        congrFun (congrArg WithLp.ofLp hzero) i))
  · have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hnorm : (Aᴴ * A) *ᵥ x = (Aᴴ * A) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    calc x = ((Aᴴ * A)⁻¹ * (Aᴴ * A)) *ᵥ x := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = ((Aᴴ * A)⁻¹ * (Aᴴ * A)) *ᵥ y := by
          rw [← Matrix.mulVec_mulVec, hnorm, Matrix.mulVec_mulVec]
      _ = y := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Uniqueness of Euclidean least-squares minimizers when `A.mulVec` is injective. -/
theorem isLeastSquaresSol_unique_of_injective {M K : ℕ} {A : Matrix (Fin M) (Fin K) ℂ}
    (hinj : Function.Injective A.mulVec) {b : EuclideanSpace ℂ (Fin M)}
    {x₁ x₂ : EuclideanSpace ℂ (Fin K)}
    (hx₁ : A.IsLeastSquaresSol b x₁) (hx₂ : A.IsLeastSquaresSol b x₂) : x₁ = x₂ := by
  have heq := (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx₁).trans
    (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx₂).symm
  exact (WithLp.ofLp_injective 2) (hinj (by
    ext i; simpa [Matrix.toLpLin_apply] using congrFun (congrArg WithLp.ofLp heq) i))

/-- **Step-by-step uniqueness of the modified MOT least-squares iteration** whenever
`Function.Injective (modSystemWeight V δ dt r 0).mulVec`. -/
theorem solvesModifiedMOTLeastSquares_unique_of_injective {M K : ℕ}
    {V : ℂ → Matrix (Fin M) (Fin K) ℂ} {δ : ℂ → ℂ} {dt : ℝ} {r : Fin M → Fin K → ℝ}
    {N : ℕ} {g : ℕ → Fin M → ℂ}
    (hinj : Function.Injective (modSystemWeight V δ dt r 0).mulVec)
    {φ₁ φ₂ : ℕ → Fin K → ℂ} (h₁ : SolvesModifiedMOTLeastSquares V δ dt r N g φ₁)
    (h₂ : SolvesModifiedMOTLeastSquares V δ dt r N g φ₂) : ∀ n ≤ N, φ₁ n = φ₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hls₂ := h₂ n hn
    rw [← modMOTRhs_congr_lt V δ dt r g fun l hl ↦ ih l hl (hl.le.trans hn)] at hls₂
    exact congrArg WithLp.ofLp (isLeastSquaresSol_unique_of_injective hinj (h₁ n hn) hls₂)

/-! ### Small-Time-Step MOT Degeneracy and Subscript Counterexample -/

/-- When $0 < \Delta t \le r_{ij}$ for all $(i, j)$, both $\widetilde{V}(0) = 0$ and
$\widetilde{\omega}_0 = 0$. -/
theorem modSystemGenMatrix_and_weight_zero_eq_zero_of_le {M K : ℕ}
    (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ) {dt : ℝ} (hdt : 0 < dt)
    {r : Fin M → Fin K → ℝ} (hr : ∀ i j, dt ≤ r i j) :
    modSystemGenMatrix V δ dt r 0 = 0 ∧ modSystemWeight V δ dt r 0 = 0 := by
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦
    modSystemWeight_zero_apply_eq_zero_of_pos V δ dt r (delayStep_pos_of_le hdt (hr i j))⟩
  rw [modSystemGenMatrix_apply_eq, zero_pow (delayStep_pos_of_le hdt (hr i j)).ne',
    zero_mul, zero_mul, Matrix.zero_apply]

/-- Strict-inequality specialization ($\Delta t < r_{ij}$ for all $(i, j)$): both
$\widetilde{V}(0) = 0$ and $\widetilde{\omega}_0 = 0$. -/
theorem modSystemGenMatrix_and_weight_zero_eq_zero_of_lt {M K : ℕ}
    (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ) {dt : ℝ} (hdt : 0 < dt)
    {r : Fin M → Fin K → ℝ} (hr : ∀ i j, dt < r i j) :
    modSystemGenMatrix V δ dt r 0 = 0 ∧ modSystemWeight V δ dt r 0 = 0 :=
  modSystemGenMatrix_and_weight_zero_eq_zero_of_le V δ hdt fun i j ↦ (hr i j).le

/-- When $0 < \Delta t \le r_{ij}$ for all $(i, j)$ and $0 < K$,
`(modSystemWeight V δ dt r 0).mulVec` is not injective and every sequence $\varphi$ trivially
satisfies `SolvesModifiedMOTLeastSquares`, blocking MOT time-stepping. -/
theorem not_injective_modSystemWeight_zero_of_le {M K : ℕ} (hK : 0 < K)
    (V : ℂ → Matrix (Fin M) (Fin K) ℂ) (δ : ℂ → ℂ) {dt : ℝ} (hdt : 0 < dt)
    {r : Fin M → Fin K → ℝ} (hr : ∀ i j, dt ≤ r i j) :
    ¬ Function.Injective (modSystemWeight V δ dt r 0).mulVec ∧
      ∀ (N : ℕ) (g : ℕ → Fin M → ℂ) (φ : ℕ → Fin K → ℂ),
        SolvesModifiedMOTLeastSquares V δ dt r N g φ := by
  have hw0 := (modSystemGenMatrix_and_weight_zero_eq_zero_of_le V δ hdt hr).2
  refine ⟨fun hinj ↦ ?_, fun N g φ n _ ↦ hw0 ▸ Matrix.isLeastSquaresSol_zero_left _ _⟩
  have heq : modSystemWeight V δ dt r 0 *ᵥ (0 : Fin K → ℂ) =
      modSystemWeight V δ dt r 0 *ᵥ (fun _ ↦ 1) := by simp [hw0]
  simpa using congrFun (hinj heq) ⟨0, hK⟩

private lemma iteratedDeriv_pow_at_zero (m k : ℕ) :
    iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ m) 0 = if k = m then (m.factorial : ℂ) else 0 := by
  induction k generalizing m with
  | zero => rcases m with _ | m <;> simp
  | succ k ih =>
    have hderiv : deriv (fun ζ : ℂ ↦ ζ ^ m) = fun ζ : ℂ ↦ (m : ℂ) * ζ ^ (m - 1) :=
      funext fun ζ ↦ (hasDerivAt_pow m ζ).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Nat.succ.injEq, ih m]
      split_ifs with hkm
      · subst hkm; rw [Nat.factorial_succ]; push_cast; ring
      · simp

/-- Exact leading modified CQ weight at the arrival step $n = m_{ij}$:
$(\widetilde{\omega}_{m_{ij}})_{ij} = e^{m_{ij} \delta(0)} V(\delta(0) / \Delta t)_{ij}$. -/
theorem modSystemWeight_delayStep_apply_eq {M K : ℕ} (V : ℂ → Matrix (Fin M) (Fin K) ℂ)
    (δ : ℂ → ℂ) (dt : ℝ) (r : Fin M → Fin K → ℝ) {i : Fin M} {j : Fin K}
    (hF : ContDiffAt ℂ (delayStep dt (r i j))
      (fun ζ ↦ Complex.exp ((delayStep dt (r i j) : ℂ) * δ ζ) * V (δ ζ / dt) i j) 0) :
    modSystemWeight V δ dt r (delayStep dt (r i j)) i j =
      Complex.exp ((delayStep dt (r i j) : ℂ) * δ 0) * V (δ 0 / dt) i j := by
  set m := delayStep dt (r i j)
  let G : ℂ → ℂ := fun ζ ↦ Complex.exp ((m : ℂ) * δ ζ) * V (δ ζ / dt) i j
  have hfun : (fun ζ ↦ modSystemGenMatrix V δ dt r ζ i j) = fun ζ ↦ ζ ^ m * G ζ :=
    funext fun ζ ↦ by rw [modSystemGenMatrix_apply_eq]; dsimp [G, m]; ring
  rw [modSystemWeight_apply_eq_iteratedDeriv, hfun,
    iteratedDeriv_fun_mul (differentiable_pow m).contDiff.contDiffAt hF,
    Finset.sum_eq_single m (fun k _ hkm ↦ by rw [iteratedDeriv_pow_at_zero]; simp [hkm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot),
    iteratedDeriv_pow_at_zero]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, ↓reduceIte, Nat.sub_self, iteratedDeriv_zero]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- **Counterexample to the printed subscript $n$ on `sphereMFSConfig 1 1 0`**: for
$\Delta t = 1/2 < r_{00}$, $(\widetilde{\omega}_0)_{00} = \widetilde{V}(0)_{00} = 0$, whereas at
$n = \mathrm{delayStep}(1/2, r_{00}) \ge 2$ the weight $(\widetilde{\omega}_n)_{00}$ is nonzero. -/
theorem modSystemWeight_sphereMFSConfig_zero_and_delayStep_ne_zero :
    let cfg := sphereMFSConfig 1 1 0 (by norm_num)
    let r := mfsDist cfg
    let n₀ := delayStep (1 / 2) (r 0 0)
    1 / 2 < r 0 0 ∧ 2 ≤ n₀ ∧ modSystemWeight (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r 0 0 0 = 0 ∧
      modSystemGenMatrix (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r 0 0 0 = 0 ∧
      modSystemWeight (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r n₀ 0 0 ≠ 0 := by
  intro cfg r n₀
  have hr1 : 1 ≤ r 0 0 := by
    have h := (sphereMFSConfig_mem_and_dist_ge 1 1 0 (by norm_num) 0 0).2.2; norm_num at h; exact h
  have hdt_lt : (1 / 2 : ℝ) < r 0 0 := by linarith
  have hn2 : 2 ≤ n₀ := ((delayTime_optimality (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith)).2.2.2 2).mp (by norm_num; exact hr1)
  have hzero := modSystemGenMatrix_and_weight_zero_eq_zero_of_lt (mfsMatrix3D cfg) bdf2Symbol
    (by norm_num : (0 : ℝ) < 1 / 2) (r := r) fun i j ↦ by fin_cases i; fin_cases j; exact hdt_lt
  refine ⟨hdt_lt, hn2, by rw [hzero.2]; rfl, by rw [hzero.1]; rfl, ?_⟩
  have hG : ContDiffAt ℂ n₀ (fun ζ ↦ Complex.exp ((n₀ : ℂ) * bdf2Symbol ζ) *
      mfsMatrix3D cfg (bdf2Symbol ζ / ((1 / 2 : ℝ) : ℂ)) 0 0) 0 := by
    have hfun : (fun ζ ↦ Complex.exp ((n₀ : ℂ) * bdf2Symbol ζ) *
        mfsMatrix3D cfg (bdf2Symbol ζ / ((1 / 2 : ℝ) : ℂ)) 0 0) =
        fun ζ ↦ Complex.exp ((n₀ : ℂ) * bdf2Symbol ζ) * (Complex.exp (-(bdf2Symbol ζ /
          ((1 / 2 : ℝ) : ℂ)) * (r 0 0 : ℂ)) / (4 * Real.pi * (r 0 0 : ℂ))) :=
      funext fun ζ ↦ by rw [mfsMatrix3D_apply, laplaceWaveKernel3D_def]
    rw [hfun]
    exact (((differentiable_bdf2Symbol.const_mul _).cexp).mul
      ((((differentiable_bdf2Symbol.div_const _).neg.mul_const _).cexp).div_const
        _)).contDiff.contDiffAt
  rw [modSystemWeight_delayStep_apply_eq (mfsMatrix3D cfg) bdf2Symbol (1 / 2) r hG,
    mfsMatrix3D_apply, laplaceWaveKernel3D_def]
  exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr (mfsDist_pos cfg 0 0).ne')))

/-- **Exact $n = 2$ closed-form counterexample for unit-distance 3D MFS pairs**: whenever
`mfsDist cfg i j = 1` with $\Delta t = 1/2$ (`delayStep (1/2) 1 = 2`) and `bdf2Symbol`,
$(\widetilde{\omega}_0)_{ij} = \widetilde{V}(0)_{ij} = 0$, whereas $(\widetilde{\omega}_2)_{ij} =
(4 \pi)^{-1} \neq 0$. -/
theorem modSystemWeight_mfs3D_unit_dist_two_eq {M K : ℕ} (cfg : MFSConfig 3 M K)
    {i : Fin M} {j : Fin K} (hr : mfsDist cfg i j = 1) :
    delayStep (1 / 2) (mfsDist cfg i j) = 2 ∧
      modSystemWeight (mfsMatrix3D cfg) bdf2Symbol (1 / 2) (mfsDist cfg) 0 i j = 0 ∧
      modSystemGenMatrix (mfsMatrix3D cfg) bdf2Symbol (1 / 2) (mfsDist cfg) 0 i j = 0 ∧
      modSystemWeight (mfsMatrix3D cfg) bdf2Symbol (1 / 2) (mfsDist cfg) 2 i j =
        ((4 * Real.pi : ℝ) : ℂ)⁻¹ ∧
      modSystemWeight (mfsMatrix3D cfg) bdf2Symbol (1 / 2) (mfsDist cfg) 2 i j ≠ 0 := by
  have hm : delayStep (1 / 2) (mfsDist cfg i j) = 2 := by
    have hdiv : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [delayStep_def, hr, hdiv]; norm_num
  have hw0 := modSystemWeight_zero_apply_eq_zero_of_pos (mfsMatrix3D cfg) bdf2Symbol (1 / 2)
    (mfsDist cfg) (i := i) (j := j) (by omega)
  have hg0 : modSystemGenMatrix (mfsMatrix3D cfg) bdf2Symbol (1 / 2) (mfsDist cfg) 0 i j = 0 := by
    rw [modSystemGenMatrix_apply_eq, hm]; simp
  have hw2 : modSystemWeight (mfsMatrix3D cfg) bdf2Symbol (1 / 2) (mfsDist cfg) 2 i j =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ := by
    have hgen : (fun ζ : ℂ ↦ modSystemGenMatrix (mfsMatrix3D cfg) bdf2Symbol (1 / 2)
        (mfsDist cfg) ζ i j) = fun ζ : ℂ ↦ ((4 * Real.pi : ℝ) : ℂ)⁻¹ * ζ ^ 2 := by
      ext ζ; rw [modSystemGenMatrix_apply_eq, hm, mfsMatrix3D_apply, hr, laplaceWaveKernel3D_def]
      push_cast; simp only [mul_one]
      have hexp : Complex.exp (2 * bdf2Symbol ζ) * Complex.exp (-(bdf2Symbol ζ / (1 / 2))) = 1 := by
        have hsum : 2 * bdf2Symbol ζ + -(bdf2Symbol ζ / (1 / 2)) = 0 := by ring
        rw [← Complex.exp_add, hsum, Complex.exp_zero]
      linear_combination (ζ ^ 2 / (4 * (Real.pi : ℂ))) * hexp
    rw [modSystemWeight_apply_eq_iteratedDeriv, hgen, iteratedDeriv_const_mul_field,
      iteratedDeriv_pow_at_zero]; simp [Nat.factorial]
  exact ⟨hm, hw0, hg0, hw2, hw2 ▸ inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))⟩

/-- Concrete unit-sphere 3D MFS configuration (`colloc 0 = e_0`, `source 0 = 0`) realizing
`mfsDist = 1` at $\Delta t = 1/2$. -/
@[expose]
def unitSphereOriginMFSConfig : MFSConfig 3 1 1 where
  colloc _ := EuclideanSpace.single 0 1
  source _ := 0
  colloc_ne_source _ _ h := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h

/-- Unit collocation-to-source distance `mfsDist unitSphereOriginMFSConfig 0 0 = 1`. -/
@[simp, grind =]
theorem mfsDist_unitSphereOriginMFSConfig : mfsDist unitSphereOriginMFSConfig 0 0 = 1 := by
  rw [mfsDist_def]; simp [unitSphereOriginMFSConfig, PiLp.norm_single]

/-- Unconditional unit-sphere witness instantiating `modSystemWeight_mfs3D_unit_dist_two_eq`. -/
theorem modSystemWeight_unitSphereOriginMFSConfig_two_eq :
    mfsDist unitSphereOriginMFSConfig 0 0 = 1 ∧
      delayStep (1 / 2) (mfsDist unitSphereOriginMFSConfig 0 0) = 2 ∧
      modSystemWeight (mfsMatrix3D unitSphereOriginMFSConfig) bdf2Symbol (1 / 2)
        (mfsDist unitSphereOriginMFSConfig) 0 0 0 = 0 ∧
      modSystemGenMatrix (mfsMatrix3D unitSphereOriginMFSConfig) bdf2Symbol (1 / 2)
        (mfsDist unitSphereOriginMFSConfig) 0 0 0 = 0 ∧
      modSystemWeight (mfsMatrix3D unitSphereOriginMFSConfig) bdf2Symbol (1 / 2)
        (mfsDist unitSphereOriginMFSConfig) 2 0 0 = ((4 * Real.pi : ℝ) : ℂ)⁻¹ ∧
      modSystemWeight (mfsMatrix3D unitSphereOriginMFSConfig) bdf2Symbol (1 / 2)
        (mfsDist unitSphereOriginMFSConfig) 2 0 0 ≠ 0 :=
  ⟨mfsDist_unitSphereOriginMFSConfig,
    modSystemWeight_mfs3D_unit_dist_two_eq unitSphereOriginMFSConfig
      mfsDist_unitSphereOriginMFSConfig⟩

end Papers.arxiv_2203_00996

end
