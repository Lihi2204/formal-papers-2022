module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yemi Ojo, Khaled Laib, and Ioannis Lestas, "On the synchronization of the Kuramoto-type model of
oscillators with lossy couplings", arXiv:2212.09634 (v1), https://arxiv.org/abs/2212.09634.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2212_09634.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expanded Jacobian Laplacian for Lossy Kuramoto Networks

Fréchet differentiability of the lossy Kuramoto vector field, identification of its Jacobian with
a directed weighted out-Laplacian, the expanded incidence-matrix decomposition into symmetric
lossless and lossy parts, Laplacian sign/connectivity/kernel properties on `C(γ)` for
`γ ∈ [0, π / 2 - ψ_max)`, and exact characterization of symmetry vs. non-symmetry, formalized
under standard Lean axioms.

## Main declarations

- `LossyKuramotoNetwork.jacobianWeightMatrix`,
  `LossyKuramotoNetwork.jacobianLaplacian`,
  `LossyKuramotoNetwork.jacobianLaplacian_eq_outLaplacian`
- `LossyKuramotoNetwork.hasFDerivAt_auxField`,
  `LossyKuramotoNetwork.hasFDerivAt_rhs`,
  `LossyKuramotoNetwork.contDiff_rhs`
- `LossyKuramotoNetwork.jacobianLaplacian_eq_expanded`
- `LossyKuramotoNetwork.jacobianWeightMatrix_pos_of_adj`,
  `LossyKuramotoNetwork.jacobianWeightMatrix_isNonnegWeightMatrix`,
  `LossyKuramotoNetwork.jacobianWeightMatrix_isStronglyConnected`,
  `LossyKuramotoNetwork.jacobianLaplacian_mulVec_one`,
  `LossyKuramotoNetwork.jacobianLaplacian_offDiag_neg`,
  `LossyKuramotoNetwork.jacobianLaplacian_diag_pos`
- `LossyKuramotoNetwork.jacobianLaplacian_isSymm_iff`,
  `LossyKuramotoNetwork.jacobianLaplacian_not_isSymm_iff_of_mem_syncSet`

## Source correspondence

- `Revised_Root_Sync_LCSS_30-Nov-2022.tex` (`arXiv:2212.09634v1`):
  - `\label{jacobianL}`, `\label{hd1}`: `LossyKuramotoNetwork.jacobianWeightMatrix`,
    `LossyKuramotoNetwork.jacobianLaplacian`, `LossyKuramotoNetwork.jacobianLaplacian_entry_diag`,
    `LossyKuramotoNetwork.jacobianLaplacian_entry_offDiag`,
    `LossyKuramotoNetwork.jacobianLaplacian_entry_diag_cos`,
    `LossyKuramotoNetwork.jacobianLaplacian_entry_offDiag_cos`,
    `LossyKuramotoNetwork.hasFDerivAt_auxField`, `LossyKuramotoNetwork.hasFDerivAt_rhs`,
    `LossyKuramotoNetwork.contDiff_rhs`.
  - `\label{lemL}`, `\label{laplace}`: `LossyKuramotoNetwork.jacobianLaplacian_eq_outLaplacian`,
    `LossyKuramotoNetwork.jacobianLaplacian_eq_expanded`,
    `LossyKuramotoNetwork.jacobianWeightMatrix_pos_of_adj`,
    `LossyKuramotoNetwork.jacobianWeightMatrix_isNonnegWeightMatrix`,
    `LossyKuramotoNetwork.jacobianWeightMatrix_isStronglyConnected`,
    `LossyKuramotoNetwork.jacobianLaplacian_mulVec_one`,
    `LossyKuramotoNetwork.jacobianLaplacian_offDiag_neg`,
    `LossyKuramotoNetwork.jacobianLaplacian_diag_pos`,
    `LossyKuramotoNetwork.jacobianLaplacian_isSymm_iff`,
    `LossyKuramotoNetwork.jacobianLaplacian_not_isSymm_iff_of_mem_syncSet`.

## Formalization Notes

Two statement discrepancies in Proposition 2 of `arXiv:2212.09634v1` are
documented in `README.md#formalization-notes` (with compiling counterexamples in
`Papers.arxiv_2212_09634.Examples`):

1. Equation `\label{laplace1}` writes
   `L̃(δ*) = B diag(√(a_{ij}^2 + b_{ij}^2) cos(δ*_{ij} - ψ_{ij})) Bᵀ`,
   which is always symmetric because `(B D Bᵀ)ᵀ = B D Bᵀ`, whereas the actual Jacobian
   (`jacobianLaplacian`, matching `\label{laplace}`) has off-diagonal entries
   `-√(a_{ij}^2 + b_{ij}^2) cos(δ*_{ij} - ψ_{ij})` and
   `-√(a_{ij}^2 + b_{ij}^2) cos(δ*_{ij} + ψ_{ij})`, which differ whenever `sin(δ*_{ij}) ≠ 0`.
2. Proposition 2 asserts unconditionally that `L̃(δ*)` is non-symmetric for every equilibrium
   `δ* ∈ C(γ)` with `γ ∈ [0, π / 2 - ψ_max)`. At a constant-angle equilibrium `δ* = c · 1 ∈ C(0)`,
   the lossy term vanishes and `L̃(δ*)` is symmetric; under `δ* ∈ C(γ)` with
   `γ < π / 2 - ψ_max`, non-symmetry holds if and only if `δ*` is non-constant
   (`jacobianLaplacian_not_isSymm_iff_of_mem_syncSet`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_09634

namespace LossyKuramotoNetwork

variable {V : Type*} [Fintype V]

/-! ### Directed Jacobian weight matrix -/

/-- The directed edge-weight matrix `A(δ*)` whose `(i, j)` entry is
`√(a_{ij}^2 + b_{ij}^2) cos(δ*_i - δ*_j - ψ_{ij})` for adjacent `(i, j)` and `0` otherwise. -/
noncomputable def jacobianWeightMatrix (net : LossyKuramotoNetwork V) (δStar : V → ℝ) :
    Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if net.graph.Adj i j then
      net.couplingAmp i j * Real.cos (δStar i - δStar j - net.phaseShift i j)
    else 0

lemma jacobianWeightMatrix_def (net : LossyKuramotoNetwork V) (δStar : V → ℝ) :
    net.jacobianWeightMatrix δStar =
      Matrix.of fun i j ↦
        @ite _ (net.graph.Adj i j) (Classical.propDecidable _)
          (net.couplingAmp i j * Real.cos (δStar i - δStar j - net.phaseShift i j)) 0 := by
  rfl

/-- Entry of `jacobianWeightMatrix` on an adjacent pair `(i, j)`. -/
theorem jacobianWeightMatrix_apply_of_adj (net : LossyKuramotoNetwork V) (δStar : V → ℝ)
    {i j : V} (hij : net.graph.Adj i j) :
    net.jacobianWeightMatrix δStar i j =
      net.couplingAmp i j * Real.cos (δStar i - δStar j - net.phaseShift i j) := by
  classical
  simp [jacobianWeightMatrix, hij]

/-- Expanded trigonometric form of `jacobianWeightMatrix` on an adjacent pair `(i, j)`. -/
theorem jacobianWeightMatrix_apply_of_adj_expanded (net : LossyKuramotoNetwork V) (δStar : V → ℝ)
    {i j : V} (hij : net.graph.Adj i j) :
    net.jacobianWeightMatrix δStar i j =
      net.losslessWeight i j * Real.cos (δStar i - δStar j) +
        net.lossyWeight i j * Real.sin (δStar i - δStar j) := by
  rw [net.jacobianWeightMatrix_apply_of_adj δStar hij,
    ← net.couplingDerivTerm_eq_cos hij (δStar i - δStar j)]

/-- Entry of `jacobianWeightMatrix` on a non-adjacent pair `(i, j)`. -/
theorem jacobianWeightMatrix_apply_of_not_adj (net : LossyKuramotoNetwork V) (δStar : V → ℝ)
    {i j : V} (hij : ¬ net.graph.Adj i j) :
    net.jacobianWeightMatrix δStar i j = 0 := by
  classical
  simp [jacobianWeightMatrix, hij]

/-- Diagonal entries of `jacobianWeightMatrix` vanish because `net.graph` is loopless. -/
@[simp]
theorem jacobianWeightMatrix_diag (net : LossyKuramotoNetwork V) (δStar : V → ℝ)
    (i : V) : net.jacobianWeightMatrix δStar i i = 0 :=
  net.jacobianWeightMatrix_apply_of_not_adj δStar (net.graph.loopless.irrefl i)

/-- Under `δ* ∈ C(γ)` with `γ < π / 2 - ψ_max`, every adjacent entry of `jacobianWeightMatrix`
is strictly positive. -/
theorem jacobianWeightMatrix_pos_of_adj (net : LossyKuramotoNetwork V) {γ : ℝ} {δStar : V → ℝ}
    (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (hδ : δStar ∈ net.syncSet γ) {i j : V}
    (hij : net.graph.Adj i j) : 0 < net.jacobianWeightMatrix δStar i j := by
  rw [net.jacobianWeightMatrix_apply_of_adj δStar hij]
  have hamp : 0 < net.couplingAmp i j := net.couplingAmp_pos hij
  have habs : |δStar i - δStar j| ≤ γ := (net.mem_syncSet_iff.mp hδ) i j hij
  have hle : δStar i - δStar j ≤ γ := (abs_le.mp habs).2
  have hge : -γ ≤ δStar i - δStar j := (abs_le.mp habs).1
  have hψpos : 0 < net.phaseShift i j := net.phaseShift_pos hij
  have hψmax : net.phaseShift i j ≤ net.maxPhaseShift := net.phaseShift_le_maxPhaseShift hij
  have hcos : 0 < Real.cos (δStar i - δStar j - net.phaseShift i j) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith
  exact mul_pos hamp hcos

/-- Under `δ* ∈ C(γ)` with `γ < π / 2 - ψ_max`, `jacobianWeightMatrix δ*` is a nonnegative
weight matrix. -/
theorem jacobianWeightMatrix_isNonnegWeightMatrix (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (hδ : δStar ∈ net.syncSet γ) :
    (net.jacobianWeightMatrix δStar).IsNonnegWeightMatrix := by
  intro i j
  by_cases hij : net.graph.Adj i j
  · exact (net.jacobianWeightMatrix_pos_of_adj hγ hδ hij).le
  · rw [net.jacobianWeightMatrix_apply_of_not_adj δStar hij]

/-- Under `δ* ∈ C(γ)` with `γ < π / 2 - ψ_max`, `jacobianWeightMatrix δ*` is strongly connected. -/
theorem jacobianWeightMatrix_isStronglyConnected (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (hδ : δStar ∈ net.syncSet γ) :
    (net.jacobianWeightMatrix δStar).IsStronglyConnected := by
  intro i j
  obtain ⟨w⟩ := net.connected i j
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj _ ih =>
    exact Relation.ReflTransGen.head
      (net.jacobianWeightMatrix_pos_of_adj hγ hδ hadj) ih

/-! ### Jacobian Laplacian and entry formulas -/

section DecidableEq

variable [DecidableEq V]

/-- The Jacobian Laplacian `L̃(δ*)` of `auxField` at `δ*`, defined as the weighted directed
out-Laplacian of `jacobianWeightMatrix δ*`. -/
noncomputable def jacobianLaplacian (net : LossyKuramotoNetwork V) (δStar : V → ℝ) :
    Matrix V V ℝ :=
  (net.jacobianWeightMatrix δStar).outLaplacian

/-- `jacobianLaplacian` equals the weighted digraph `outLaplacian` of `jacobianWeightMatrix`. -/
theorem jacobianLaplacian_eq_outLaplacian (net : LossyKuramotoNetwork V) (δStar : V → ℝ) :
    net.jacobianLaplacian δStar = (net.jacobianWeightMatrix δStar).outLaplacian := by
  rfl

/-- Cosine-form diagonal entry of `jacobianLaplacian`. -/
theorem jacobianLaplacian_entry_diag_cos (net : LossyKuramotoNetwork V) (δStar : V → ℝ) (i : V) :
    net.jacobianLaplacian δStar i i =
      ∑ j ∈ net.neighborFinset i,
        net.couplingAmp i j * Real.cos (δStar i - δStar j - net.phaseShift i j) := by
  classical
  rw [jacobianLaplacian_eq_outLaplacian, Matrix.outLaplacian_diag,
    net.jacobianWeightMatrix_diag, sub_zero, Matrix.outWeight_def]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j ↦ net.graph.Adj i j)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ net.graph.Adj i j),
        net.jacobianWeightMatrix δStar i j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    exact net.jacobianWeightMatrix_apply_of_not_adj δStar (Finset.mem_filter.mp hj).2
  rw [hzero, add_zero]
  have hfilt : Finset.univ.filter (fun j ↦ net.graph.Adj i j) = net.neighborFinset i := by
    ext j; simp [mem_neighborFinset]
  rw [hfilt]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact net.jacobianWeightMatrix_apply_of_adj δStar ((net.mem_neighborFinset).mp hj)

/-- Expanded diagonal entry of `jacobianLaplacian` in terms of `cos` and `sin`. -/
theorem jacobianLaplacian_entry_diag (net : LossyKuramotoNetwork V) (δStar : V → ℝ) (i : V) :
    net.jacobianLaplacian δStar i i =
      ∑ j ∈ net.neighborFinset i,
        (net.losslessWeight i j * Real.cos (δStar i - δStar j) +
          net.lossyWeight i j * Real.sin (δStar i - δStar j)) := by
  rw [net.jacobianLaplacian_entry_diag_cos]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact (net.couplingDerivTerm_eq_cos ((net.mem_neighborFinset).mp hj) (δStar i - δStar j)).symm

/-- Cosine-form off-diagonal entry of `jacobianLaplacian` for adjacent `(i, j)`. -/
theorem jacobianLaplacian_entry_offDiag_cos (net : LossyKuramotoNetwork V) (δStar : V → ℝ)
    {i j : V} (hij : net.graph.Adj i j) :
    net.jacobianLaplacian δStar i j =
      -(net.couplingAmp i j * Real.cos (δStar i - δStar j - net.phaseShift i j)) := by
  rw [jacobianLaplacian_eq_outLaplacian,
    Matrix.outLaplacian_apply_of_ne _ (net.graph.ne_of_adj hij),
    net.jacobianWeightMatrix_apply_of_adj δStar hij]

/-- Expanded off-diagonal entry of `jacobianLaplacian` for adjacent `(i, j)`. -/
theorem jacobianLaplacian_entry_offDiag (net : LossyKuramotoNetwork V) (δStar : V → ℝ)
    {i j : V} (hij : net.graph.Adj i j) :
    net.jacobianLaplacian δStar i j =
      -net.losslessWeight i j * Real.cos (δStar i - δStar j) -
        net.lossyWeight i j * Real.sin (δStar i - δStar j) := by
  rw [net.jacobianLaplacian_entry_offDiag_cos δStar hij,
    ← net.couplingDerivTerm_eq_cos hij (δStar i - δStar j)]
  ring

/-- Off-diagonal entry of `jacobianLaplacian` for non-adjacent distinct `(i, j)`. -/
theorem jacobianLaplacian_entry_of_not_adj (net : LossyKuramotoNetwork V) (δStar : V → ℝ)
    {i j : V} (hne : i ≠ j) (hij : ¬ net.graph.Adj i j) :
    net.jacobianLaplacian δStar i j = 0 := by
  rw [jacobianLaplacian_eq_outLaplacian, Matrix.outLaplacian_apply_of_ne _ hne,
    net.jacobianWeightMatrix_apply_of_not_adj δStar hij, neg_zero]

/-! ### Fréchet derivatives of `auxField` and `rhs` -/

/-- The Fréchet derivative of `auxField` at `δ*` is `jacobianLaplacian δ*`. -/
theorem hasFDerivAt_auxField (net : LossyKuramotoNetwork V) (δStar : V → ℝ) :
    HasFDerivAt net.auxField
      (net.jacobianLaplacian δStar).mulVecLin.toContinuousLinearMap δStar := by
  classical
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  have hterm :
      ∀ j ∈ net.neighborFinset i,
        HasFDerivAt
          (fun δ : V → ℝ ↦
            net.losslessWeight i j * Real.sin (δ i - δ j) -
              net.lossyWeight i j * Real.cos (δ i - δ j))
          ((net.losslessWeight i j * Real.cos (δStar i - δStar j) +
              net.lossyWeight i j * Real.sin (δStar i - δStar j)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j))
          δStar := fun j _ ↦ by
    have hdiff :
        HasFDerivAt (fun δ : V → ℝ ↦ δ i - δ j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)
          δStar :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt
    have hsin :=
      ((Real.hasDerivAt_sin (δStar i - δStar j)).comp_hasFDerivAt δStar hdiff).const_mul
        (net.losslessWeight i j)
    have hcos :=
      ((Real.hasDerivAt_cos (δStar i - δStar j)).comp_hasFDerivAt δStar hdiff).const_mul
        (net.lossyWeight i j)
    refine (hsin.fun_sub hcos).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum (u := net.neighborFinset i) hterm
  have haux :
      HasFDerivAt (fun δ : V → ℝ ↦ net.auxField δ i)
        (∑ j ∈ net.neighborFinset i,
          (net.losslessWeight i j * Real.cos (δStar i - δStar j) +
            net.lossyWeight i j * Real.sin (δStar i - δStar j)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j))
        δStar := by
    have hfun : (fun δ : V → ℝ ↦ net.auxField δ i) =
        fun δ : V → ℝ ↦ -net.naturalFreq i +
          ∑ j ∈ net.neighborFinset i,
            (net.losslessWeight i j * Real.sin (δ i - δ j) -
              net.lossyWeight i j * Real.cos (δ i - δ j)) := by
      funext δ
      exact net.auxField_def δ i
    rw [hfun]
    simpa only [zero_add] using
      (hasFDerivAt_const (-net.naturalFreq i) δStar).fun_add hsum
  have hlin :
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
          (net.jacobianLaplacian δStar).mulVecLin.toContinuousLinearMap =
        ∑ j ∈ net.neighborFinset i,
          (net.losslessWeight i j * Real.cos (δStar i - δStar j) +
            net.lossyWeight i j * Real.sin (δStar i - δStar j)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      jacobianLaplacian_eq_outLaplacian, Matrix.outLaplacian_mulVec_apply,
      sum_apply, smul_apply, sub_apply, smul_eq_mul]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j ↦ net.graph.Adj i j)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ net.graph.Adj i j),
          net.jacobianWeightMatrix δStar i j * (v i - v j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [net.jacobianWeightMatrix_apply_of_not_adj δStar (Finset.mem_filter.mp hj).2, zero_mul]
    rw [hzero, add_zero]
    have hfilt : Finset.univ.filter (fun j ↦ net.graph.Adj i j) = net.neighborFinset i := by
      ext j; simp [mem_neighborFinset]
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [net.jacobianWeightMatrix_apply_of_adj_expanded δStar ((net.mem_neighborFinset).mp hj)]
  rw [hlin]
  exact haux

/-- The Fréchet derivative of the lossy Kuramoto vector field `rhs` at `δ*` is
`-diag(k_p) * jacobianLaplacian δ*`. -/
theorem hasFDerivAt_rhs (net : LossyKuramotoNetwork V) (δStar : V → ℝ) :
    HasFDerivAt net.rhs
      (-(Matrix.diagonal net.gain * net.jacobianLaplacian δStar)).mulVecLin.toContinuousLinearMap
      δStar := by
  let L : (V → ℝ) →L[ℝ] (V → ℝ) := (-(Matrix.diagonal net.gain)).mulVecLin.toContinuousLinearMap
  have hcomp : net.rhs = L ∘ net.auxField := by
    ext δ i
    simp [L, net.rhs_eq_neg_gain_mul_auxField, Matrix.mulVec_diagonal]
  have hf := L.hasFDerivAt.comp δStar (net.hasFDerivAt_auxField δStar)
  have hlin :
      L.comp (net.jacobianLaplacian δStar).mulVecLin.toContinuousLinearMap =
        (-(Matrix.diagonal net.gain *
            net.jacobianLaplacian δStar)).mulVecLin.toContinuousLinearMap := by
    ext v i
    dsimp only [L, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.neg_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  rw [hcomp, ← hlin]
  exact hf

omit [DecidableEq V] in
/-- Smoothness of the lossy Kuramoto vector field `rhs` to arbitrary order `n`. -/
theorem contDiff_rhs (net : LossyKuramotoNetwork V) {n : WithTop ℕ∞} :
    ContDiff ℝ n net.rhs := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hfun : (fun δ : V → ℝ ↦ net.rhs δ i) =
      fun δ ↦ net.gain i * net.naturalFreq i -
        net.gain i * ∑ j ∈ net.neighborFinset i,
          (net.losslessWeight i j * Real.sin (δ i - δ j) -
            net.lossyWeight i j * Real.cos (δ i - δ j)) := by
    funext δ; exact net.rhs_def δ i
  rw [hfun]
  refine contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_))
  have hdiff : ContDiff ℝ n (fun δ : V → ℝ ↦ δ i - δ j) :=
    (contDiff_apply ℝ (fun _ : V ↦ ℝ) i).sub (contDiff_apply ℝ (fun _ : V ↦ ℝ) j)
  exact (contDiff_const.mul (Real.contDiff_sin.comp hdiff)).sub
    (contDiff_const.mul (Real.contDiff_cos.comp hdiff))

/-! ### Expanded incidence-matrix decomposition -/

/-- Expanded incidence-matrix decomposition of `jacobianLaplacian`: for any edge orientation `ori`,
`L̃(δ*) = B diag(b_{uv} cos(δ*_u - δ*_v)) Bᵀ + |B| diag(a_{uv} sin(δ*_u - δ*_v)) Bᵀ`. -/
theorem jacobianLaplacian_eq_expanded (net : LossyKuramotoNetwork V)
    [DecidableRel net.graph.Adj] (ori : net.graph.EdgeOrientation) (δStar : V → ℝ) :
    net.jacobianLaplacian δStar =
      incMatrix ori *
          Matrix.diagonal (fun e ↦
            net.losslessWeight (ori.src e) (ori.dst e) *
              Real.cos (δStar (ori.src e) - δStar (ori.dst e))) *
          (incMatrix ori)ᵀ +
        absIncMatrix ori *
          Matrix.diagonal (fun e ↦
            net.lossyWeight (ori.src e) (ori.dst e) *
              Real.sin (δStar (ori.src e) - δStar (ori.dst e))) *
          (incMatrix ori)ᵀ := by
  let wB : net.graph.edgeSet → ℝ := fun e ↦
    net.losslessWeight (ori.src e) (ori.dst e) *
      Real.cos (δStar (ori.src e) - δStar (ori.dst e))
  let wA : net.graph.edgeSet → ℝ := fun e ↦
    net.lossyWeight (ori.src e) (ori.dst e) *
      Real.sin (δStar (ori.src e) - δStar (ori.dst e))
  have hrhs_entry : ∀ i j : V,
      (incMatrix ori * Matrix.diagonal wB * (incMatrix ori)ᵀ +
          absIncMatrix ori * Matrix.diagonal wA * (incMatrix ori)ᵀ) i j =
        ∑ e : net.graph.edgeSet,
          (incMatrix ori i e * wB e + absIncMatrix ori i e * wA e) * incMatrix ori j e := by
    intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  ext i j
  rw [hrhs_entry i j]
  by_cases hij : i = j
  · subst hij
    rw [net.jacobianLaplacian_entry_diag]
    have hterm : ∀ e : net.graph.edgeSet,
        (incMatrix ori i e * wB e + absIncMatrix ori i e * wA e) * incMatrix ori i e =
          if i = ori.src e then
            net.losslessWeight i (ori.dst e) * Real.cos (δStar i - δStar (ori.dst e)) +
              net.lossyWeight i (ori.dst e) * Real.sin (δStar i - δStar (ori.dst e))
          else if i = ori.dst e then
            net.losslessWeight i (ori.src e) * Real.cos (δStar i - δStar (ori.src e)) +
              net.lossyWeight i (ori.src e) * Real.sin (δStar i - δStar (ori.src e))
          else 0 := fun e ↦ by
      by_cases hs : i = ori.src e
      · simp only [incMatrix_apply, absIncMatrix_apply,
          hs, ↓reduceIte, abs_one, one_mul, mul_one, wB, wA]
      · by_cases hd : i = ori.dst e
        · have hne : ori.dst e ≠ ori.src e := (ori.src_ne_dst e).symm
          have hcos : Real.cos (δStar (ori.src e) - δStar i) =
              Real.cos (δStar i - δStar (ori.src e)) := by
            rw [← Real.cos_neg, neg_sub]
          have hsin : Real.sin (δStar (ori.src e) - δStar i) =
              -Real.sin (δStar i - δStar (ori.src e)) := by
            rw [← Real.sin_neg, neg_sub]
          simp only [incMatrix_apply, absIncMatrix_apply,
            hd, hne, ↓reduceIte, abs_neg, abs_one, wB, wA]
          rw [net.losslessWeight_symm (ori.src e) (ori.dst e),
            net.lossyWeight_symm (ori.src e) (ori.dst e), ← hd, hcos, hsin]
          ring
        · simp [incMatrix_apply, absIncMatrix_apply, hs, hd]
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun e : net.graph.edgeSet ↦ i = ori.src e ∨ i = ori.dst e)]
    have hrest :
        ∑ e ∈ Finset.univ.filter (fun e : net.graph.edgeSet ↦ ¬ (i = ori.src e ∨ i = ori.dst e)),
          (if i = ori.src e then
            net.losslessWeight i (ori.dst e) * Real.cos (δStar i - δStar (ori.dst e)) +
              net.lossyWeight i (ori.dst e) * Real.sin (δStar i - δStar (ori.dst e))
          else if i = ori.dst e then
            net.losslessWeight i (ori.src e) * Real.cos (δStar i - δStar (ori.src e)) +
              net.lossyWeight i (ori.src e) * Real.sin (δStar i - δStar (ori.src e))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hnot := (Finset.mem_filter.mp he).2
      push Not at hnot
      simp [hnot.1, hnot.2]
    rw [hrest, add_zero]
    symm
    refine Finset.sum_bij'
      (fun e _ ↦ if i = ori.src e then ori.dst e else ori.src e)
      (fun k hk ↦ (⟨s(i, k), (net.mem_neighborFinset).mp hk⟩ : net.graph.edgeSet))
      ?_ ?_ ?_ ?_ ?_
    · intro e he
      have hmem := (Finset.mem_filter.mp he).2
      rw [mem_neighborFinset]
      by_cases hs : i = ori.src e
      · simp only [hs, ↓reduceIte]
        exact hs ▸ ori.adj_src_dst e
      · have hd : i = ori.dst e := hmem.resolve_left hs
        simp only [hs, ↓reduceIte]
        exact hd ▸ (ori.adj_src_dst e).symm
    · intro k hk
      have hmk := ori.mk_eq ⟨s(i, k), (net.mem_neighborFinset).mp hk⟩
      rw [Sym2.eq_iff] at hmk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hmk with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact Or.inl hs.symm
      · exact Or.inr hd.symm
    · intro e he
      have hmem := (Finset.mem_filter.mp he).2
      apply Subtype.ext
      dsimp only
      rw [← ori.mk_eq e]
      by_cases hs : i = ori.src e
      · simp [hs]
      · have hd : i = ori.dst e := hmem.resolve_left hs
        simp [hd]
    · intro k hk
      have hmk := ori.mk_eq ⟨s(i, k), (net.mem_neighborFinset).mp hk⟩
      rw [Sym2.eq_iff] at hmk
      rcases hmk with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · simp [hs, hd]
      · have hne : i ≠ k := net.graph.ne_of_adj ((net.mem_neighborFinset).mp hk)
        simp [hs, hne]
    · intro e he
      have hmem := (Finset.mem_filter.mp he).2
      by_cases hs : i = ori.src e
      · simp [hs]
      · have hd : i = ori.dst e := hmem.resolve_left hs
        simp [hd, (ori.src_ne_dst e).symm]
  · by_cases hadj : net.graph.Adj i j
    · rw [net.jacobianLaplacian_entry_offDiag δStar hadj]
      obtain ⟨e₀, he₀, huniq⟩ := exists_unique_edge_of_adj ori hadj
      rw [Finset.sum_eq_single e₀]
      · rcases he₀ with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · have hne : i ≠ j := hij
          simp only [incMatrix_apply, absIncMatrix_apply,
            hs, hd, ↓reduceIte, hne.symm, abs_one, wB, wA]
          ring
        · have hne : i ≠ j := hij
          simp only [incMatrix_apply, absIncMatrix_apply,
            hs, hd, ↓reduceIte, hne, abs_neg, abs_one, wB, wA]
          rw [net.losslessWeight_symm j i, net.lossyWeight_symm j i]
          have hcos : Real.cos (δStar j - δStar i) = Real.cos (δStar i - δStar j) := by
            rw [← Real.cos_neg, neg_sub]
          have hsin : Real.sin (δStar j - δStar i) = -Real.sin (δStar i - δStar j) := by
            rw [← Real.sin_neg, neg_sub]
          rw [hcos, hsin]
          ring
      · intro e _ hene
        by_cases hie : i = ori.src e ∨ i = ori.dst e
        · by_cases hje : j = ori.src e ∨ j = ori.dst e
          · exfalso
            apply hene
            apply huniq
            rcases hie with his | hid <;> rcases hje with hjs | hjd
            · exact absurd (his.trans hjs.symm) hij
            · exact Or.inl ⟨his.symm, hjd.symm⟩
            · exact Or.inr ⟨hjs.symm, hid.symm⟩
            · exact absurd (hid.trans hjd.symm) hij
          · push Not at hje
            simp [incMatrix_apply, hje.1, hje.2]
        · push Not at hie
          simp [incMatrix_apply, absIncMatrix_apply, hie.1, hie.2]
      · intro hnotmem
        exact absurd (Finset.mem_univ e₀) hnotmem
    · rw [net.jacobianLaplacian_entry_of_not_adj δStar hij hadj]
      symm
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hie : i = ori.src e ∨ i = ori.dst e
      · by_cases hje : j = ori.src e ∨ j = ori.dst e
        · exfalso
          rcases hie with his | hid <;> rcases hje with hjs | hjd
          · exact hij (his.trans hjs.symm)
          · exact hadj (his ▸ hjd ▸ ori.adj_src_dst e)
          · exact hadj (hid ▸ hjs ▸ (ori.adj_src_dst e).symm)
          · exact hij (hid.trans hjd.symm)
        · push Not at hje
          simp [incMatrix_apply, hje.1, hje.2]
      · push Not at hie
        simp [incMatrix_apply, absIncMatrix_apply, hie.1, hie.2]

/-! ### Laplacian sign, kernel, and symmetry properties on `C(γ)` -/

/-- Zero row sums: `L̃(δ*) *ᵥ 1 = 0`. -/
theorem jacobianLaplacian_mulVec_one (net : LossyKuramotoNetwork V) (δStar : V → ℝ) :
    net.jacobianLaplacian δStar *ᵥ (fun _ ↦ 1) = 0 :=
  Matrix.outLaplacian_mulVec_const _ 1

/-- Under `δ* ∈ C(γ)` with `γ < π / 2 - ψ_max`, every adjacent off-diagonal entry of
`jacobianLaplacian δ*` is strictly negative. -/
theorem jacobianLaplacian_offDiag_neg (net : LossyKuramotoNetwork V) {γ : ℝ} {δStar : V → ℝ}
    (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (hδ : δStar ∈ net.syncSet γ) {i j : V}
    (hij : net.graph.Adj i j) : net.jacobianLaplacian δStar i j < 0 := by
  rw [jacobianLaplacian_eq_outLaplacian,
    Matrix.outLaplacian_apply_of_ne _ (net.graph.ne_of_adj hij)]
  exact neg_lt_zero.mpr (net.jacobianWeightMatrix_pos_of_adj hγ hδ hij)

/-- Under `δ* ∈ C(γ)` with `γ < π / 2 - ψ_max` on any network with at least two nodes, every
diagonal entry of `jacobianLaplacian δ*` is strictly positive. -/
theorem jacobianLaplacian_diag_pos (net : LossyKuramotoNetwork V) [Nontrivial V] {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (hδ : δStar ∈ net.syncSet γ)
    (i : V) : 0 < net.jacobianLaplacian δStar i i := by
  obtain ⟨u, huv⟩ := exists_ne i
  obtain ⟨w⟩ := net.connected i u
  have hnb_ne : (net.neighborFinset i).Nonempty := by
    cases w with
    | nil => exact absurd rfl huv.symm
    | @cons _ j _ hadj _ => exact ⟨j, (net.mem_neighborFinset).mpr hadj⟩
  rw [net.jacobianLaplacian_entry_diag_cos]
  refine Finset.sum_pos (fun j hj ↦ ?_) hnb_ne
  have hadj : net.graph.Adj i j := (net.mem_neighborFinset).mp hj
  simpa [net.jacobianWeightMatrix_apply_of_adj δStar hadj] using
    net.jacobianWeightMatrix_pos_of_adj hγ hδ hadj

/-- `jacobianLaplacian δ*` is symmetric if and only if `sin(δ*_i - δ*_j) = 0` on every edge. -/
theorem jacobianLaplacian_isSymm_iff (net : LossyKuramotoNetwork V) (δStar : V → ℝ) :
    (net.jacobianLaplacian δStar).IsSymm ↔
      ∀ i j, net.graph.Adj i j → Real.sin (δStar i - δStar j) = 0 := by
  rw [jacobianLaplacian_eq_outLaplacian, Matrix.isSymm_outLaplacian_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · have heq : net.jacobianWeightMatrix δStar j i = net.jacobianWeightMatrix δStar i j :=
      h.apply i j
    rw [net.jacobianWeightMatrix_apply_of_adj_expanded δStar hij.symm,
      net.jacobianWeightMatrix_apply_of_adj_expanded δStar hij,
      net.losslessWeight_symm j i, net.lossyWeight_symm j i] at heq
    have hcos : Real.cos (δStar j - δStar i) = Real.cos (δStar i - δStar j) := by
      rw [← Real.cos_neg, neg_sub]
    have hsin : Real.sin (δStar j - δStar i) = -Real.sin (δStar i - δStar j) := by
      rw [← Real.sin_neg, neg_sub]
    rw [hcos, hsin] at heq
    have ha : net.lossyWeight i j ≠ 0 := (net.lossyWeight_pos hij).ne'
    have hmul : 2 * net.lossyWeight i j * Real.sin (δStar i - δStar j) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h2a | hsin0
    · exact absurd (mul_eq_zero.mp h2a) (by simp [ha])
    · exact hsin0
  · ext i j
    simp only [Matrix.transpose_apply]
    by_cases hij : net.graph.Adj i j
    · rw [net.jacobianWeightMatrix_apply_of_adj_expanded δStar hij.symm,
        net.jacobianWeightMatrix_apply_of_adj_expanded δStar hij,
        net.losslessWeight_symm j i, net.lossyWeight_symm j i,
        h i j hij, h j i hij.symm]
      have hcos : Real.cos (δStar j - δStar i) = Real.cos (δStar i - δStar j) := by
        rw [← Real.cos_neg, neg_sub]
      rw [hcos]
    · have hji : ¬ net.graph.Adj j i := fun h' ↦ hij h'.symm
      rw [net.jacobianWeightMatrix_apply_of_not_adj δStar hji,
        net.jacobianWeightMatrix_apply_of_not_adj δStar hij]

/-- For `δ* ∈ C(γ)` with `γ < π / 2 - ψ_max`, `jacobianLaplacian δ*` is non-symmetric if and only
if `δ*` is non-constant across nodes (equivalently, differs across some edge). -/
theorem jacobianLaplacian_not_isSymm_iff_of_mem_syncSet (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (hδ : δStar ∈ net.syncSet γ) :
    ¬ (net.jacobianLaplacian δStar).IsSymm ↔ ¬ ∀ i j : V, δStar i = δStar j := by
  rw [net.jacobianLaplacian_isSymm_iff]
  refine not_congr ⟨fun h i j ↦ ?_, fun h i j _ ↦ by rw [h i j, sub_self, Real.sin_zero]⟩
  have hedge : ∀ u v : V, net.graph.Adj u v → δStar u = δStar v := fun u v huv ↦ by
    have hsin0 : Real.sin (δStar u - δStar v) = 0 := h u v huv
    have habs : |δStar u - δStar v| ≤ γ := (net.mem_syncSet_iff.mp hδ) u v huv
    have hlt : |δStar u - δStar v| < Real.pi / 2 := by
      have hnonneg : 0 ≤ net.maxPhaseShift := net.maxPhaseShift_nonneg
      linarith
    have hmem : δStar u - δStar v ∈ Set.Ioo (-Real.pi) Real.pi := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hbounds := abs_lt.mp hlt
      exact ⟨by linarith, by linarith⟩
    by_contra hne
    have hsub_ne : δStar u - δStar v ≠ 0 := sub_ne_zero.mpr hne
    rcases lt_or_gt_of_ne hsub_ne with hneg | hpos
    · have hpos' : 0 < -(δStar u - δStar v) := neg_pos.mpr hneg
      have hlt' : -(δStar u - δStar v) < Real.pi := by linarith [hmem.1]
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
      rw [Real.sin_neg, hsin0, neg_zero] at hsin_pos
      exact lt_irrefl 0 hsin_pos
    · have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hpos hmem.2
      exact hsin_pos.ne' hsin0
  obtain ⟨w⟩ := net.connected i j
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hedge _ _ hadj).trans ih

end DecidableEq

end LossyKuramotoNetwork

end Papers.arxiv_2212_09634
