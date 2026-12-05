module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Federico W. Pasini, Robin Delabays, Ján Mináč, Lyle E. Muller, "Broadcasting solutions on
   networked systems of phase oscillators", arXiv:2209.05970 (v2),
   https://arxiv.org/abs/2209.05970, DOI: https://doi.org/10.1016/j.chaos.2023.113166. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Papers.arxiv_2209_05970.BlockEquitable
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multi-Level Kuramoto Networks, Broadcasting Solutions, and Order Parameter

Formalization of the multi-level Kuramoto dynamical reduction, solution broadcasting, coupling
time-rescaling, Kuramoto synchronization order-parameter invariance, and twisted-state coherence
theory from Tung T. Nguyen, Roberto C. Budzinski, Federico W. Pasini, Robin Delabays,
Ján Mináč, and Lyle E. Muller, *Broadcasting solutions on networked systems of phase
oscillators* (`arXiv:2209.05970v2`).

Given $M$ sub-networks (areas) whose inter-area blocks $B_{lk}$ ($l \ne k$) are row-regular with
row sums $\bar{A}_{lk}$, while intra-area blocks $B_{ll}$ and reduced diagonal entries
$\bar{A}_{ll}$ are arbitrary, lifting a reduced phase vector $\bar{\theta}$ by assigning
$\bar{\theta}_l$ to every oscillator in area $l$ intertwines the homogeneous-frequency Kuramoto
vector fields on both heterogeneous ($\Sigma_l V_l$) and uniform ($M \times N$ and
$\mathrm{Fin}\,(MN)$) multi-level networks. Solutions and equilibria of the reduced $M$-oscillator
Kuramoto system therefore broadcast to the multi-level network, and for uniform area size $N > 0$
the multi-level and reduced Kuramoto order parameters coincide at all times.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2209.05970»`:

- `IsRowRegularWith`, `isRowRegularWith_smul_ones`, `multilayerMatrix`,
  `multilayerMatrix_eq_reindex_fromSigmaBlocks`, `isEquitablePartition_multilayerMatrix`.
- `kuramotoVecField`, `homKuramotoVecField`, `kuramotoVecField_eq_of_offDiag_eq`,
  `homKuramotoVecField_eq_of_offDiag_eq`, `homKuramotoVecField_offDiag`.
- `IsKuramotoSol`, `IsHomKuramotoSol`, `IsHomKuramotoSolOn`, `IsKuramotoEquilibrium`,
  `isHomKuramotoSol_const_iff_isKuramotoEquilibrium`, `isHomKuramotoSol_add_mul_iff`.
- `broadcastSigma`, `broadcastProd`, `broadcastFinMul`,
  `homKuramotoVecField_multilayerMatrix_eq_intra_add_inter`,
  `homKuramotoVecField_fromSigmaBlocks_broadcastSigma`,
  `homKuramotoVecField_multilayerMatrix_broadcastProd`,
  `homKuramotoVecField_reindex_multilayerMatrix_broadcastFinMul`,
  `IsHomKuramotoSol.broadcastSigma`, `IsHomKuramotoSol.broadcastProd`,
  `IsHomKuramotoSol.broadcastFinMul`, `IsHomKuramotoSolOn.broadcastProd`,
  `IsHomKuramotoSolOn.broadcastFinMul`, `IsKuramotoEquilibrium.broadcastSigma`,
  `IsKuramotoEquilibrium.broadcastProd`, `isHomKuramotoSol_broadcastSigma_iff`,
  `isHomKuramotoSol_broadcastProd_iff`, `isHomKuramotoSol_broadcastFinMul_iff`.
- `IsHomKuramotoSol.coupling_time_scale`, `exists_zero_coupling_time_scale_counterexample`.
- `kuramotoMeanField_broadcastFinMul`, `kuramotoOrderParam_broadcastFinMul`,
  `IsHomKuramotoSol.broadcastFinMul_orderParam`,
  `IsHomKuramotoSolOn.broadcastFinMul_orderParam_nonneg`, `ensembleOrderParam`,
  `ensembleOrderParam_broadcastProd`, `exists_heterogeneous_broadcastSigma_orderParam_ne`,
  `kuramotoOrderParam_eq_one_iff_exp_eq`, `kuramotoOrderParam_eq_one_iff_eq_of_mem_Ioc`.
- `twistedState`, `kuramotoOrderParam_twistedState_of_dvd`,
  `kuramotoMeanField_twistedState_of_not_dvd`, `kuramotoOrderParam_twistedState_of_not_dvd`,
  `kuramotoOrderParam_broadcastFinMul_twistedState_of_not_dvd`,
  `isKuramotoEquilibrium_twistedState_of_offDiag_const`,
  `exists_threeLayer_multilayer_kuramoto_broadcast_witness`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2209.05970v2`),
with all local declarations in `Papers.«arxiv-2209.05970»`:
- Section `\label{sec:main_idea_kuramoto_multilayer}`:
  - `\label{eq:KM_main}` (lines 196–199): `kuramotoVecField`, `IsKuramotoSol`,
    `homKuramotoVecField`, `IsHomKuramotoSol`, `IsHomKuramotoSolOn`, `IsKuramotoEquilibrium`.
  - `\label{eq:KM_multilayer}`, `\label{eq:theta_multilayer}`, `\label{eq:matrix_multilayer}` (and
    intra-area/inter-area decomposition lines 209–211):
    `multilayerMatrix`, `homKuramotoVecField_multilayerMatrix_eq_intra_add_inter`,
    `broadcastProd`, `broadcastFinMul`, `broadcastFinMul_nat_block`.
  - `\label{eq:matrix_reduced_system}`, `\label{eq:KM_reduced_system}` (and diagonal identification
    lines 273–288): `IsRowRegularWith`, `kuramotoVecField_eq_of_offDiag_eq`,
    `homKuramotoVecField_eq_of_offDiag_eq`, `homKuramotoVecField_offDiag`,
    `isHomKuramotoSol_offDiag_iff`, `isKuramotoEquilibrium_offDiag_iff`.
  - `\label{eq:solution_reduced_system}`, `\label{eq:solution_multilayer_spread}` (lines
    295–304):
    `homKuramotoVecField_multilayerMatrix_broadcastProd`,
    `homKuramotoVecField_reindex_multilayerMatrix_broadcastFinMul`,
    `IsHomKuramotoSol.broadcastProd`, `IsHomKuramotoSol.broadcastFinMul`,
    `isHomKuramotoSol_broadcastProd_iff`, `isHomKuramotoSol_broadcastFinMul_iff`,
    `IsKuramotoEquilibrium.broadcastProd`, `isKuramotoEquilibrium_broadcastProd_iff`.
  - `\label{prop:coupling_scale}` (lines 310–317): `IsHomKuramotoSol.coupling_time_scale`,
    `exists_zero_coupling_time_scale_counterexample`.
  - `\label{rem:different_nodes}` (lines 319–321): `broadcastSigma`,
    `homKuramotoVecField_fromSigmaBlocks_broadcastSigma`, `IsHomKuramotoSol.broadcastSigma`,
    `isHomKuramotoSol_broadcastSigma_iff`, `IsKuramotoEquilibrium.broadcastSigma`,
    `isKuramotoEquilibrium_broadcastSigma_iff`.
- Subsection `\label{sec:order_parameter}`:
  - `\label{eq:order_parameter_multilayer}`, `\label{eq:order_parameter_reduced}` (lines
    328–339):
    `Dynamics.kuramotoOrderParam`, `ensembleOrderParam`,
    `ensembleOrderParam_fin_eq_kuramotoOrderParam`, `kuramotoOrderParam_eq_one_iff_exp_eq`,
    `kuramotoOrderParam_eq_one_iff_eq_of_mem_Ioc`.
  - `\label{prop:order_parameter}` (lines 345–347): `kuramotoMeanField_broadcastFinMul`,
    `kuramotoOrderParam_broadcastFinMul`, `IsHomKuramotoSol.broadcastFinMul_orderParam`,
    `IsHomKuramotoSolOn.broadcastFinMul_orderParam_nonneg`, `ensembleOrderParam_broadcastProd`,
    `exists_heterogeneous_broadcastSigma_orderParam_ne`.
- Section `\label{sec:simulations}`, `\label{eq:twisted_states}` (lines 559–562):
  `twistedState`, `twistedState_succ_sub`, `kuramotoOrderParam_twistedState_of_dvd`,
  `kuramotoMeanField_twistedState_of_not_dvd`, `kuramotoOrderParam_twistedState_of_not_dvd`,
  `kuramotoOrderParam_broadcastFinMul_twistedState_of_not_dvd`,
  `isKuramotoEquilibrium_twistedState_of_offDiag_const`,
  `exists_threeLayer_multilayer_kuramoto_broadcast_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_05970

open scoped Matrix
open Dynamics

/-! ### Row-regular matrices and uniform multilayer block matrices -/

section RowRegular

/- Local lightweight row-regularity predicate (`∀ i, ∑ j, A i j = r`): upstream
   `PaperLib.LinearAlgebra.TraceNorm.RegularBlock` (`Matrix.HasConstRowSum`) depends on
   `PaperLib.LinearAlgebra.TraceNorm.DaySo` (`KyFan`/`SingularValues`), which is uncached in
   the prebuilt archive and fails to build here (`Lean exited with code 137`), while existing
   `PaperLib/` files remain add-only. -/

/-- A matrix $A \in R^{m \times n}$ is row-regular with row sum $r$ if every row sums to $r$. -/
def IsRowRegularWith {m n R : Type*} [Fintype n] [AddCommMonoid R]
    (A : Matrix m n R) (r : R) : Prop :=
  ∀ i : m, ∑ j : n, A i j = r

theorem isRowRegularWith_def {m n R : Type*} [Fintype n] [AddCommMonoid R]
    (A : Matrix m n R) (r : R) : IsRowRegularWith A r ↔ ∀ i : m, ∑ j : n, A i j = r := Iff.rfl

@[simp, grind =]
theorem isRowRegularWith_iff {m n R : Type*} [Fintype n] [AddCommMonoid R]
    (A : Matrix m n R) (r : R) : IsRowRegularWith A r ↔ ∀ i : m, ∑ j : n, A i j = r := Iff.rfl

/-- Extract the row-sum identity at row `i` from `IsRowRegularWith`. -/
theorem IsRowRegularWith.row_sum {m n R : Type*} [Fintype n] [AddCommMonoid R]
    {A : Matrix m n R} {r : R} (h : IsRowRegularWith A r) (i : m) : ∑ j : n, A i j = r := h i

/-- On a nonempty row index type, the row sum of a row-regular matrix is unique. -/
theorem IsRowRegularWith.unique {m n R : Type*} [Nonempty m] [Fintype n] [AddCommMonoid R]
    {A : Matrix m n R} {r s : R} (hr : IsRowRegularWith A r) (hs : IsRowRegularWith A s) :
    r = s :=
  let ⟨i⟩ := ‹Nonempty m›
  (hr.row_sum i).symm.trans (hs.row_sum i)

/-- The zero matrix is row-regular with row sum $0$. -/
theorem isRowRegularWith_zero {m n R : Type*} [Fintype n] [AddCommMonoid R] :
    IsRowRegularWith (0 : Matrix m n R) 0 := by
  rw [isRowRegularWith_iff]; intro _; simp

/-- Row-regularity is additive in both the matrix and the row sum. -/
theorem IsRowRegularWith.add {m n R : Type*} [Fintype n] [AddCommMonoid R]
    {A B : Matrix m n R} {r s : R} (hA : IsRowRegularWith A r) (hB : IsRowRegularWith B s) :
    IsRowRegularWith (A + B) (r + s) := by
  rw [isRowRegularWith_iff]; intro i
  simp only [Matrix.add_apply, Finset.sum_add_distrib, hA.row_sum i, hB.row_sum i]

/-- Row-regularity commutes with negation. -/
theorem IsRowRegularWith.neg {m n R : Type*} [Fintype n] [AddCommGroup R]
    {A : Matrix m n R} {r : R} (hA : IsRowRegularWith A r) :
    IsRowRegularWith (-A) (-r) := by
  rw [isRowRegularWith_iff]; intro i
  simp only [Matrix.neg_apply, Finset.sum_neg_distrib, hA.row_sum i]

/-- Row-regularity is preserved under subtraction. -/
theorem IsRowRegularWith.sub {m n R : Type*} [Fintype n] [AddCommGroup R]
    {A B : Matrix m n R} {r s : R} (hA : IsRowRegularWith A r) (hB : IsRowRegularWith B s) :
    IsRowRegularWith (A - B) (r - s) := by
  rw [isRowRegularWith_iff]; intro i
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hA.row_sum i, hB.row_sum i]

/-- Row-regularity scales under distributive scalar multiplication. -/
theorem IsRowRegularWith.smul {m n S R : Type*} [Fintype n] [AddCommMonoid R] [DistribSMul S R]
    {A : Matrix m n R} {r : R} (c : S) (hA : IsRowRegularWith A r) :
    IsRowRegularWith (c • A) (c • r) := by
  rw [isRowRegularWith_iff]; intro i
  simp only [Matrix.smul_apply, ← Finset.smul_sum, hA.row_sum i]

/-- A scaled real all-ones $m \times n$ matrix is row-regular with row sum $|n| c$. -/
theorem isRowRegularWith_smul_ones {m n : Type*} [Fintype n] (c : ℝ) :
    IsRowRegularWith (c • Matrix.of fun (_ : m) (_ : n) ↦ (1 : ℝ)) ((Fintype.card n : ℝ) * c) := by
  rw [isRowRegularWith_iff]; intro _; simp [mul_comm]

end RowRegular

section MultilayerMatrix

open Matrix

/-- Assemble uniform $N \times N$ interaction blocks $B_{lk}$ ($l, k \in M$) into a multilayer
matrix on $M \times N$ via $(B)_{(l, i), (k, j)} = (B_{lk})_{ij}$. -/
def multilayerMatrix {M N R : Type*} (B : M → M → Matrix N N R) : Matrix (M × N) (M × N) R :=
  Matrix.of fun u v ↦ B u.1 v.1 u.2 v.2

theorem multilayerMatrix_def {M N R : Type*} (B : M → M → Matrix N N R) :
    multilayerMatrix B = Matrix.of fun u v ↦ B u.1 v.1 u.2 v.2 := by rfl

@[simp, grind =]
theorem multilayerMatrix_apply {M N R : Type*} (B : M → M → Matrix N N R) (u v : M × N) :
    multilayerMatrix B u v = B u.1 v.1 u.2 v.2 := by rfl

@[simp]
theorem multilayerMatrix_zero {M N R : Type*} [Zero R] :
    multilayerMatrix (0 : M → M → Matrix N N R) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

@[simp]
theorem multilayerMatrix_add {M N R : Type*} [Add R] (B₁ B₂ : M → M → Matrix N N R) :
    multilayerMatrix (B₁ + B₂) = multilayerMatrix B₁ + multilayerMatrix B₂ := by
  ext ⟨_, _⟩ ⟨_, _⟩; rfl

@[simp]
theorem multilayerMatrix_smul {M N S R : Type*} [SMul S R] (c : S) (B : M → M → Matrix N N R) :
    multilayerMatrix (c • B) = c • multilayerMatrix B := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

@[simp]
theorem multilayerMatrix_neg {M N R : Type*} [Neg R] (B : M → M → Matrix N N R) :
    multilayerMatrix (-B) = -multilayerMatrix B := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

@[simp]
theorem multilayerMatrix_sub {M N R : Type*} [Sub R] (B₁ B₂ : M → M → Matrix N N R) :
    multilayerMatrix (B₁ - B₂) = multilayerMatrix B₁ - multilayerMatrix B₂ := by
  ext ⟨_, _⟩ ⟨_, _⟩; rfl

theorem multilayerMatrix_transpose {M N R : Type*} (B : M → M → Matrix N N R) :
    (multilayerMatrix B)ᵀ = multilayerMatrix fun l k ↦ (B k l)ᵀ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

/-- A uniform multilayer matrix is symmetric iff $(B_{kl})^\top = B_{lk}$ for all $l, k$. -/
theorem isSymm_multilayerMatrix_iff {M N R : Type*} (B : M → M → Matrix N N R) :
    (multilayerMatrix B).IsSymm ↔ ∀ l k : M, (B k l)ᵀ = B l k :=
  ⟨fun h l k ↦ Matrix.ext fun i j ↦ congrFun (congrFun h (l, i)) (k, j),
    fun h ↦ Matrix.ext fun ⟨l, i⟩ ⟨k, j⟩ ↦ congrFun (congrFun (h l k) i) j⟩

/-- `multilayerMatrix B` is obtained from `fromSigmaBlocks B` by reindexing along
`Equiv.sigmaEquivProd M N`. -/
theorem multilayerMatrix_eq_reindex_fromSigmaBlocks {M N R : Type*} (B : M → M → Matrix N N R) :
    multilayerMatrix B =
      (fromSigmaBlocks (β := fun _ : M ↦ N) B).reindex
        (Equiv.sigmaEquivProd M N) (Equiv.sigmaEquivProd M N) := by
  ext ⟨l, i⟩ ⟨k, j⟩; simp [fromSigmaBlocks_apply]

/-- Constant-fiber `fromSigmaBlocks B` is obtained from `multilayerMatrix B` by
reindexing along `(Equiv.sigmaEquivProd M N).symm`. -/
theorem fromSigmaBlocks_const_eq_reindex_multilayerMatrix {M N R : Type*}
    (B : M → M → Matrix N N R) :
    fromSigmaBlocks (β := fun _ : M ↦ N) B =
      (multilayerMatrix B).reindex
        (Equiv.sigmaEquivProd M N).symm (Equiv.sigmaEquivProd M N).symm := by
  ext ⟨l, i⟩ ⟨k, j⟩; simp [fromSigmaBlocks_apply]

/-- If every block $B_{lk}$ is row-regular with row sum $\bar{A}_{lk}$, then `Sigma.fst` is an
equitable partition of `fromSigmaBlocks B` with quotient matrix $\bar{A}$. -/
theorem isEquitablePartition_fromSigmaBlocks_of_isRowRegularWith
    {L R : Type*} {V : L → Type*} [Fintype L] [DecidableEq L] [∀ l, Fintype (V l)]
    [AddCommMonoid R] {B : ∀ l k : L, Matrix (V l) (V k) R} {Ā : Matrix L L R}
    (hrow : ∀ l k : L, IsRowRegularWith (B l k) (Ā l k)) :
    IsEquitablePartition Sigma.fst Ā (fromSigmaBlocks B) :=
  isEquitablePartition_fromSigmaBlocks fun l x k ↦ (hrow l k).row_sum x

/-- If every block $B_{lk}$ is row-regular with row sum $\bar{A}_{lk}$, then `Prod.fst` is an
equitable partition of `multilayerMatrix B` with quotient matrix $\bar{A}$. -/
theorem isEquitablePartition_multilayerMatrix
    {M N R : Type*} [Fintype M] [DecidableEq M] [Fintype N] [AddCommMonoid R]
    {B : M → M → Matrix N N R} {Ā : Matrix M M R}
    (hrow : ∀ l k : M, IsRowRegularWith (B l k) (Ā l k)) :
    IsEquitablePartition Prod.fst Ā (multilayerMatrix B) := by
  rw [isEquitablePartition_iff]
  intro ⟨l, i⟩ k
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [(hrow l k).row_sum i]
  · intro m _ hmk; simp [hmk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

end MultilayerMatrix

/-! ### Kuramoto vector fields, ODE trajectories, and equilibria -/

section KuramotoModel

variable {V : Type*} [Fintype V]

/-- The heterogeneous Kuramoto vector field
$\omega_i + \sum_{j \in V} A_{ij} \sin(\theta_j - \theta_i)$ on a finite oscillator set $V$. -/
noncomputable def kuramotoVecField (ω : V → ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) (i : V) : ℝ :=
  ω i + ∑ j : V, A i j * Real.sin (θ j - θ i)

theorem kuramotoVecField_def (ω : V → ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    kuramotoVecField ω A θ = fun i ↦ ω i + ∑ j : V, A i j * Real.sin (θ j - θ i) := by rfl

@[simp, grind =]
theorem kuramotoVecField_apply (ω : V → ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) (i : V) :
    kuramotoVecField ω A θ i = ω i + ∑ j : V, A i j * Real.sin (θ j - θ i) := by rfl

/-- The homogeneous-frequency Kuramoto vector field
$\omega + \sum_{j \in V} A_{ij} \sin(\theta_j - \theta_i)$ with common frequency $\omega$. -/
noncomputable def homKuramotoVecField (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) : V → ℝ :=
  kuramotoVecField (fun _ ↦ ω) A θ

theorem homKuramotoVecField_def (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    homKuramotoVecField ω A θ = kuramotoVecField (fun _ ↦ ω) A θ := by rfl

@[simp, grind =]
theorem homKuramotoVecField_apply (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) (i : V) :
    homKuramotoVecField ω A θ i = ω + ∑ j : V, A i j * Real.sin (θ j - θ i) := by rfl

@[simp]
theorem kuramotoVecField_add_const (ω : V → ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) (c : ℝ) :
    kuramotoVecField ω A (fun j ↦ θ j + c) = kuramotoVecField ω A θ := by
  ext i; simp only [kuramotoVecField_apply, add_sub_add_right_eq_sub]

@[simp]
theorem homKuramotoVecField_add_const (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) (c : ℝ) :
    homKuramotoVecField ω A (fun j ↦ θ j + c) = homKuramotoVecField ω A θ :=
  kuramotoVecField_add_const (fun _ ↦ ω) A θ c

@[simp]
theorem kuramotoVecField_const (ω : V → ℝ) (A : Matrix V V ℝ) (c : ℝ) :
    kuramotoVecField ω A (fun _ ↦ c) = ω := by ext i; simp

@[simp]
theorem homKuramotoVecField_const (ω : ℝ) (A : Matrix V V ℝ) (c : ℝ) :
    homKuramotoVecField ω A (fun _ ↦ c) = fun _ ↦ ω :=
  kuramotoVecField_const (fun _ ↦ ω) A c

@[simp]
theorem homKuramotoVecField_zero_smul (c : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    homKuramotoVecField 0 (c • A) θ = c • homKuramotoVecField 0 A θ := by
  ext i
  simp only [homKuramotoVecField_apply, zero_add, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum, mul_assoc]

/-- Diagonal entries of $A$ do not affect `kuramotoVecField` since
$\sin(\theta_i - \theta_i) = 0$. -/
theorem kuramotoVecField_eq_of_offDiag_eq (ω : V → ℝ) {A₁ A₂ : Matrix V V ℝ}
    (h : ∀ i j : V, i ≠ j → A₁ i j = A₂ i j) (θ : V → ℝ) :
    kuramotoVecField ω A₁ θ = kuramotoVecField ω A₂ θ := by
  ext i; simp only [kuramotoVecField_apply]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : j = i
  · subst hij; simp
  · rw [h i j (Ne.symm hij)]

/-- Diagonal entries of $A$ do not affect `homKuramotoVecField`. -/
theorem homKuramotoVecField_eq_of_offDiag_eq (ω : ℝ) {A₁ A₂ : Matrix V V ℝ}
    (h : ∀ i j : V, i ≠ j → A₁ i j = A₂ i j) (θ : V → ℝ) :
    homKuramotoVecField ω A₁ θ = homKuramotoVecField ω A₂ θ :=
  kuramotoVecField_eq_of_offDiag_eq (fun _ ↦ ω) h θ

@[simp]
theorem kuramotoVecField_offDiag [DecidableEq V] (ω : V → ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    kuramotoVecField ω (Matrix.of fun i j ↦ if i = j then 0 else A i j) θ =
      kuramotoVecField ω A θ :=
  kuramotoVecField_eq_of_offDiag_eq ω (fun i j hij ↦ by simp [hij]) θ

@[simp]
theorem homKuramotoVecField_offDiag [DecidableEq V] (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    homKuramotoVecField ω (Matrix.of fun i j ↦ if i = j then 0 else A i j) θ =
      homKuramotoVecField ω A θ :=
  kuramotoVecField_offDiag (fun _ ↦ ω) A θ

/-- Reindexing oscillators along $e : V \simeq W$ commutes with `kuramotoVecField`. -/
theorem kuramotoVecField_reindex {W : Type*} [Fintype W]
    (e : V ≃ W) (ω : V → ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    kuramotoVecField (ω ∘ e.symm) (A.reindex e e) (θ ∘ e.symm) =
      kuramotoVecField ω A θ ∘ e.symm := by
  ext w
  simp only [kuramotoVecField_apply, Function.comp_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  congr 1
  exact Equiv.sum_comp e.symm fun j ↦ A (e.symm w) j * Real.sin (θ j - θ (e.symm w))

/-- Reindexing oscillators along $e : V \simeq W$ commutes with `homKuramotoVecField`. -/
theorem homKuramotoVecField_reindex {W : Type*} [Fintype W]
    (e : V ≃ W) (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    homKuramotoVecField ω (A.reindex e e) (θ ∘ e.symm) =
      homKuramotoVecField ω A θ ∘ e.symm :=
  kuramotoVecField_reindex e (fun _ ↦ ω) A θ

/-- A trajectory $\theta : \mathbb{R} \to V \to \mathbb{R}$ solves the heterogeneous Kuramoto model
on $A$ with natural frequencies $\omega$. -/
def IsKuramotoSol (ω : V → ℝ) (A : Matrix V V ℝ) (θ : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ θ s i) (kuramotoVecField ω A (θ t) i) t

theorem isKuramotoSol_def (ω : V → ℝ) (A : Matrix V V ℝ) (θ : ℝ → V → ℝ) :
    IsKuramotoSol ω A θ ↔
      ∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ θ s i) (kuramotoVecField ω A (θ t) i) t := Iff.rfl

@[simp, grind =]
theorem isKuramotoSol_iff (ω : V → ℝ) (A : Matrix V V ℝ) (θ : ℝ → V → ℝ) :
    IsKuramotoSol ω A θ ↔
      ∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ θ s i) (kuramotoVecField ω A (θ t) i) t := Iff.rfl

/-- A trajectory $\theta : \mathbb{R} \to V \to \mathbb{R}$ solves the homogeneous-frequency
Kuramoto model with common natural frequency $\omega \in \mathbb{R}$. -/
def IsHomKuramotoSol (ω : ℝ) (A : Matrix V V ℝ) (θ : ℝ → V → ℝ) : Prop :=
  IsKuramotoSol (fun _ ↦ ω) A θ

theorem isHomKuramotoSol_def (ω : ℝ) (A : Matrix V V ℝ) (θ : ℝ → V → ℝ) :
    IsHomKuramotoSol ω A θ ↔ IsKuramotoSol (fun _ ↦ ω) A θ := Iff.rfl

@[simp, grind =]
theorem isHomKuramotoSol_iff (ω : ℝ) (A : Matrix V V ℝ) (θ : ℝ → V → ℝ) :
    IsHomKuramotoSol ω A θ ↔
      ∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ θ s i) (homKuramotoVecField ω A (θ t) i) t := Iff.rfl

/-- A trajectory $\theta : \mathbb{R} \to V \to \mathbb{R}$ solves the homogeneous-frequency
Kuramoto model within a time domain $S \subseteq \mathbb{R}$. -/
def IsHomKuramotoSolOn (ω : ℝ) (A : Matrix V V ℝ) (S : Set ℝ) (θ : ℝ → V → ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : V, HasDerivWithinAt (fun s ↦ θ s i) (homKuramotoVecField ω A (θ t) i) S t

theorem isHomKuramotoSolOn_def (ω : ℝ) (A : Matrix V V ℝ) (S : Set ℝ) (θ : ℝ → V → ℝ) :
    IsHomKuramotoSolOn ω A S θ ↔
      ∀ t ∈ S, ∀ i : V,
        HasDerivWithinAt (fun s ↦ θ s i) (homKuramotoVecField ω A (θ t) i) S t := Iff.rfl

@[simp, grind =]
theorem isHomKuramotoSolOn_iff (ω : ℝ) (A : Matrix V V ℝ) (S : Set ℝ) (θ : ℝ → V → ℝ) :
    IsHomKuramotoSolOn ω A S θ ↔
      ∀ t ∈ S, ∀ i : V,
        HasDerivWithinAt (fun s ↦ θ s i) (homKuramotoVecField ω A (θ t) i) S t := Iff.rfl

/-- Every global homogeneous Kuramoto solution restricts to any subset $S \subseteq \mathbb{R}$. -/
theorem IsHomKuramotoSol.isHomKuramotoSolOn {ω : ℝ} {A : Matrix V V ℝ} {θ : ℝ → V → ℝ}
    (h : IsHomKuramotoSol ω A θ) (S : Set ℝ) : IsHomKuramotoSolOn ω A S θ := by
  rw [isHomKuramotoSol_iff] at h
  exact fun t _ i ↦ (h t i).hasDerivWithinAt

/-- A phase configuration $\theta : V \to \mathbb{R}$ is an equilibrium of the homogeneous Kuramoto
model with natural frequency $\omega$ and adjacency matrix $A$ if its vector field vanishes. -/
def IsKuramotoEquilibrium (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) : Prop :=
  homKuramotoVecField ω A θ = 0

theorem isKuramotoEquilibrium_def (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    IsKuramotoEquilibrium ω A θ ↔ homKuramotoVecField ω A θ = 0 := Iff.rfl

@[simp, grind =]
theorem isKuramotoEquilibrium_iff (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    IsKuramotoEquilibrium ω A θ ↔ homKuramotoVecField ω A θ = 0 := Iff.rfl

/-- Coordinatewise characterization of `IsKuramotoEquilibrium`. -/
theorem isKuramotoEquilibrium_iff_forall (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    IsKuramotoEquilibrium ω A θ ↔ ∀ i : V, ω + ∑ j : V, A i j * Real.sin (θ j - θ i) = 0 := by
  rw [isKuramotoEquilibrium_iff, funext_iff]; rfl

/-- At natural frequency $0$, every synchronized configuration is a Kuramoto equilibrium. -/
theorem isKuramotoEquilibrium_const (A : Matrix V V ℝ) (c : ℝ) :
    IsKuramotoEquilibrium 0 A (fun _ ↦ c) := by
  rw [isKuramotoEquilibrium_iff, homKuramotoVecField_const]; rfl

/-- Diagonal modifications of $A$ preserve `IsHomKuramotoSol`. -/
theorem isHomKuramotoSol_iff_of_offDiag_eq (ω : ℝ) {A₁ A₂ : Matrix V V ℝ}
    (h : ∀ i j : V, i ≠ j → A₁ i j = A₂ i j) (θ : ℝ → V → ℝ) :
    IsHomKuramotoSol ω A₁ θ ↔ IsHomKuramotoSol ω A₂ θ := by
  simp only [isHomKuramotoSol_iff, homKuramotoVecField_eq_of_offDiag_eq ω h]

/-- Zeroing the diagonal of $A$ preserves `IsHomKuramotoSol`. -/
theorem isHomKuramotoSol_offDiag_iff [DecidableEq V] (ω : ℝ) (A : Matrix V V ℝ)
    (θ : ℝ → V → ℝ) :
    IsHomKuramotoSol ω (Matrix.of fun i j ↦ if i = j then 0 else A i j) θ ↔
      IsHomKuramotoSol ω A θ :=
  isHomKuramotoSol_iff_of_offDiag_eq ω (fun i j hij ↦ by simp [hij]) θ

/-- Diagonal modifications of $A$ preserve `IsKuramotoEquilibrium`. -/
theorem isKuramotoEquilibrium_iff_of_offDiag_eq (ω : ℝ) {A₁ A₂ : Matrix V V ℝ}
    (h : ∀ i j : V, i ≠ j → A₁ i j = A₂ i j) (θ : V → ℝ) :
    IsKuramotoEquilibrium ω A₁ θ ↔ IsKuramotoEquilibrium ω A₂ θ := by
  rw [isKuramotoEquilibrium_iff, isKuramotoEquilibrium_iff,
    homKuramotoVecField_eq_of_offDiag_eq ω h]

/-- Zeroing the diagonal of $A$ preserves `IsKuramotoEquilibrium`. -/
theorem isKuramotoEquilibrium_offDiag_iff [DecidableEq V] (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    IsKuramotoEquilibrium ω (Matrix.of fun i j ↦ if i = j then 0 else A i j) θ ↔
      IsKuramotoEquilibrium ω A θ :=
  isKuramotoEquilibrium_iff_of_offDiag_eq ω (fun i j hij ↦ by simp [hij]) θ

/-- A constant trajectory $t \mapsto \theta_0$ solves the homogeneous Kuramoto ODE iff $\theta_0$
is a Kuramoto equilibrium. -/
theorem isHomKuramotoSol_const_iff_isKuramotoEquilibrium (ω : ℝ) (A : Matrix V V ℝ)
    (θ₀ : V → ℝ) :
    IsHomKuramotoSol ω A (fun _ ↦ θ₀) ↔ IsKuramotoEquilibrium ω A θ₀ := by
  rw [isHomKuramotoSol_iff, isKuramotoEquilibrium_iff, funext_iff]
  exact ⟨fun h i ↦ (h 0 i).unique (hasDerivAt_const 0 (θ₀ i)),
    fun h t i ↦ by simpa only [h i, Pi.zero_apply] using hasDerivAt_const t (θ₀ i)⟩

/-- Uniform phase shifts preserve `IsKuramotoEquilibrium`. -/
theorem IsKuramotoEquilibrium.add_const {ω : ℝ} {A : Matrix V V ℝ} {θ : V → ℝ}
    (h : IsKuramotoEquilibrium ω A θ) (c : ℝ) :
    IsKuramotoEquilibrium ω A (fun i ↦ θ i + c) := by
  rwa [isKuramotoEquilibrium_iff, homKuramotoVecField_add_const]

/-- Co-rotating frame equivalence: $\theta_i(t) = \varphi_i(t) + \omega t$ solves the homogeneous
Kuramoto ODE with natural frequency $\omega$ iff $\varphi$ solves the zero-frequency ODE. -/
theorem isHomKuramotoSol_add_mul_iff (ω : ℝ) (A : Matrix V V ℝ) (φ : ℝ → V → ℝ) :
    IsHomKuramotoSol ω A (fun t i ↦ φ t i + ω * t) ↔ IsHomKuramotoSol 0 A φ := by
  rw [isHomKuramotoSol_iff, isHomKuramotoSol_iff]
  have hvec : ∀ t i,
      homKuramotoVecField ω A (fun j ↦ φ t j + ω * t) i =
        homKuramotoVecField 0 A (φ t) i + ω := fun t i ↦ by
    rw [homKuramotoVecField_add_const, homKuramotoVecField_apply, homKuramotoVecField_apply,
      zero_add, add_comm]
  refine ⟨fun h t i ↦ ?_, fun h t i ↦ ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
    have hsub := (h t i).sub hlin
    rw [hvec t i, add_sub_cancel_right] at hsub
    exact hsub.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (add_sub_cancel_right (φ s i) (ω * s)).symm)
  · have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
    rw [hvec t i]; exact (h t i).add hlin

/-- Reindexing oscillators along $e : V \simeq W$ preserves `IsHomKuramotoSol`. -/
theorem isHomKuramotoSol_reindex_iff {W : Type*} [Fintype W]
    (e : V ≃ W) (ω : ℝ) (A : Matrix V V ℝ) (θ : ℝ → V → ℝ) :
    IsHomKuramotoSol ω (A.reindex e e) (fun t ↦ θ t ∘ e.symm) ↔ IsHomKuramotoSol ω A θ := by
  simp only [isHomKuramotoSol_iff, homKuramotoVecField_reindex, Function.comp_apply]
  exact ⟨fun h t i ↦ by simpa only [e.symm_apply_apply] using h t (e i),
    fun h t w ↦ h t (e.symm w)⟩

/-- Reindexing oscillators along $e : V \simeq W$ preserves `IsHomKuramotoSolOn`. -/
theorem isHomKuramotoSolOn_reindex_iff {W : Type*} [Fintype W]
    (e : V ≃ W) (ω : ℝ) (A : Matrix V V ℝ) (S : Set ℝ) (θ : ℝ → V → ℝ) :
    IsHomKuramotoSolOn ω (A.reindex e e) S (fun t ↦ θ t ∘ e.symm) ↔
      IsHomKuramotoSolOn ω A S θ := by
  simp only [isHomKuramotoSolOn_iff, homKuramotoVecField_reindex, Function.comp_apply]
  exact ⟨fun h t ht i ↦ by simpa only [e.symm_apply_apply] using h t ht (e i),
    fun h t ht w ↦ h t ht (e.symm w)⟩

/-- Reindexing oscillators along $e : V \simeq W$ preserves `IsKuramotoEquilibrium`. -/
theorem isKuramotoEquilibrium_reindex_iff {W : Type*} [Fintype W]
    (e : V ≃ W) (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    IsKuramotoEquilibrium ω (A.reindex e e) (θ ∘ e.symm) ↔ IsKuramotoEquilibrium ω A θ := by
  simp only [isKuramotoEquilibrium_iff, homKuramotoVecField_reindex, funext_iff,
    Function.comp_apply, Pi.zero_apply]
  exact ⟨fun h i ↦ by simpa only [e.symm_apply_apply] using h (e i), fun h w ↦ h (e.symm w)⟩

end KuramotoModel

/-! ### Broadcasting maps and multilayer-to-reduced dynamical equivalence -/

section Broadcasting

/-- Broadcast a reduced phase vector $\bar{\theta} : L \to \mathbb{R}$ to a heterogeneous
multilayer network $\Sigma_{l : L} V_l$ by assigning $\bar{\theta}_l$ to every node in layer $l$. -/
def broadcastSigma {L : Type*} {V : L → Type*} (θbar : L → ℝ) (u : Σ l : L, V l) : ℝ :=
  θbar u.1

theorem broadcastSigma_def {L : Type*} {V : L → Type*} (θbar : L → ℝ) :
    broadcastSigma (V := V) θbar = fun u ↦ θbar u.1 := by rfl

@[simp, grind =]
theorem broadcastSigma_apply {L : Type*} {V : L → Type*} (θbar : L → ℝ) (u : Σ l : L, V l) :
    broadcastSigma θbar u = θbar u.1 := by rfl

/-- Broadcast a reduced phase vector $\bar{\theta} : M \to \mathbb{R}$ to a uniform multilayer
network $M \times N$ by assigning $\bar{\theta}_l$ to every node $(l, j)$ in layer $l$. -/
def broadcastProd {M N : Type*} (θbar : M → ℝ) (u : M × N) : ℝ :=
  θbar u.1

theorem broadcastProd_def {M N : Type*} (θbar : M → ℝ) :
    broadcastProd (N := N) θbar = fun u ↦ θbar u.1 := by rfl

@[simp, grind =]
theorem broadcastProd_apply {M N : Type*} (θbar : M → ℝ) (u : M × N) :
    broadcastProd θbar u = θbar u.1 := by rfl

theorem broadcastProd_comp_sigmaEquivProd {M N : Type*} (θbar : M → ℝ) :
    broadcastProd (N := N) θbar ∘ Equiv.sigmaEquivProd M N =
      broadcastSigma (V := fun _ : M ↦ N) θbar := by rfl

/-- Broadcast a reduced phase vector $\bar{\theta} : \mathrm{Fin}\,M \to \mathbb{R}$ to the
flattened $MN$-node multilayer network $\mathrm{Fin}\,(M \cdot N)$ via `finProdFinEquiv`. -/
def broadcastFinMul {M N : ℕ} (θbar : Fin M → ℝ) (k : Fin (M * N)) : ℝ :=
  θbar (finProdFinEquiv.symm k).1

theorem broadcastFinMul_def {M N : ℕ} (θbar : Fin M → ℝ) :
    broadcastFinMul (N := N) θbar = fun k ↦ θbar (finProdFinEquiv.symm k).1 := by rfl

@[simp, grind =]
theorem broadcastFinMul_apply {M N : ℕ} (θbar : Fin M → ℝ) (k : Fin (M * N)) :
    broadcastFinMul θbar k = θbar (finProdFinEquiv.symm k).1 := by rfl

/-- Evaluating `broadcastFinMul θbar` at `finProdFinEquiv (l, j)` recovers $\bar{\theta}_l$. -/
theorem broadcastFinMul_finProdFinEquiv {M N : ℕ} (θbar : Fin M → ℝ) (l : Fin M) (j : Fin N) :
    broadcastFinMul θbar (finProdFinEquiv (l, j)) = θbar l := by
  simp [broadcastFinMul_apply]

/-- On $\mathrm{Fin}\,(M \cdot N)$, `broadcastFinMul` assigns phase $\bar{\theta}_l$ to every
contiguous block index $Nl + j$ ($0 \le j < N$) of layer $l$. -/
theorem broadcastFinMul_nat_block {M N : ℕ} (θbar : Fin M → ℝ) (l : Fin M) (j : Fin N)
    (h : N * l.1 + j.1 < M * N) :
    broadcastFinMul (N := N) θbar ⟨N * l.1 + j.1, h⟩ = θbar l := by
  have hidx : (⟨N * l.1 + j.1, h⟩ : Fin (M * N)) = finProdFinEquiv (l, j) := by
    ext; simp [Nat.add_comm]
  rw [hidx, broadcastFinMul_finProdFinEquiv]

/-- Intra-layer and inter-layer decomposition of the homogeneous-frequency Kuramoto vector field on
a uniform multilayer network $M \times N$: for oscillator $i$ in layer $l$, the coupling sum splits
into the intra-layer interaction within layer $l$ plus the inter-layer interactions over all layers
$k \ne l$. -/
theorem homKuramotoVecField_multilayerMatrix_eq_intra_add_inter
    {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N]
    (ω : ℝ) (B : M → M → Matrix N N ℝ) (θ : M × N → ℝ) (l : M) (i : N) :
    homKuramotoVecField ω (multilayerMatrix B) θ (l, i) =
      ω + (∑ j : N, B l l i j * Real.sin (θ (l, j) - θ (l, i))) +
        ∑ k ∈ Finset.univ.erase l, ∑ j : N, B l k i j * Real.sin (θ (k, j) - θ (l, i)) := by
  rw [homKuramotoVecField_apply, Fintype.sum_prod_type]
  simp only [multilayerMatrix_apply]
  rw [← Finset.add_sum_erase Finset.univ
    (fun k ↦ ∑ j : N, B l k i j * Real.sin (θ (k, j) - θ (l, i))) (Finset.mem_univ l), add_assoc]

/-- Heterogeneous multilayer vector-field intertwining: if every off-diagonal inter-layer block
$B_{lk}$ ($l \ne k$) is row-regular with row sum $\bar{A}_{lk}$, while intra-layer blocks $B_{ll}$
and diagonal entries $\bar{A}_{ll}$ are arbitrary, then `broadcastSigma` intertwines the reduced
and multilayer homogeneous Kuramoto vector fields. -/
theorem homKuramotoVecField_fromSigmaBlocks_broadcastSigma
    {L : Type*} {V : L → Type*} [Fintype L] [∀ l, Fintype (V l)]
    (ω : ℝ) {B : ∀ l k : L, Matrix (V l) (V k) ℝ} {Ā : Matrix L L ℝ}
    (hrow : ∀ l k : L, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) (θbar : L → ℝ) :
    homKuramotoVecField ω (fromSigmaBlocks B) (broadcastSigma θbar) =
      broadcastSigma (homKuramotoVecField ω Ā θbar) := by
  ext ⟨l, x⟩; simp only [homKuramotoVecField_apply, broadcastSigma_apply]; congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hlk : l = k
  · subst hlk; simp
  · calc
      ∑ y : V k, fromSigmaBlocks B ⟨l, x⟩ ⟨k, y⟩ * Real.sin (θbar k - θbar l)
          = (∑ y : V k, B l k x y) * Real.sin (θbar k - θbar l) := by
        rw [← Finset.sum_mul]; simp only [fromSigmaBlocks_apply]
      _ = Ā l k * Real.sin (θbar k - θbar l) := by rw [(hrow l k hlk).row_sum x]

/-- Uniform multilayer vector-field intertwining on $M \times N$ for off-diagonally row-regular
blocks $B_{lk}$ ($l \ne k$) and arbitrary intra-layer blocks $B_{ll}$. -/
theorem homKuramotoVecField_multilayerMatrix_broadcastProd
    {M N : Type*} [Fintype M] [Fintype N]
    (ω : ℝ) {B : M → M → Matrix N N ℝ} {Ā : Matrix M M ℝ}
    (hrow : ∀ l k : M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) (θbar : M → ℝ) :
    homKuramotoVecField ω (multilayerMatrix B) (broadcastProd θbar) =
      broadcastProd (homKuramotoVecField ω Ā θbar) := by
  rw [multilayerMatrix_eq_reindex_fromSigmaBlocks]
  have hb :
      broadcastProd (N := N) θbar =
        broadcastSigma (V := fun _ : M ↦ N) θbar ∘ (Equiv.sigmaEquivProd M N).symm := rfl
  rw [hb, homKuramotoVecField_reindex,
    homKuramotoVecField_fromSigmaBlocks_broadcastSigma ω hrow θbar]
  rfl

/-- Flattened $\mathrm{Fin}\,(M \cdot N)$ vector-field intertwining via `finProdFinEquiv` for
off-diagonally row-regular multilayer blocks and arbitrary intra-layer blocks. -/
theorem homKuramotoVecField_reindex_multilayerMatrix_broadcastFinMul
    {M N : ℕ} (ω : ℝ) {B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ}
    {Ā : Matrix (Fin M) (Fin M) ℝ}
    (hrow : ∀ l k : Fin M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) (θbar : Fin M → ℝ) :
    homKuramotoVecField ω
        ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul θbar) =
      broadcastFinMul (homKuramotoVecField ω Ā θbar) := by
  have hb : broadcastFinMul (N := N) θbar = broadcastProd θbar ∘ finProdFinEquiv.symm := rfl
  rw [hb, homKuramotoVecField_reindex,
    homKuramotoVecField_multilayerMatrix_broadcastProd ω hrow θbar]
  rfl

/-- Broadcasting a reduced Kuramoto solution to a heterogeneous multilayer network yields a
solution of the multilayer Kuramoto model whenever inter-layer blocks are row-regular. -/
theorem IsHomKuramotoSol.broadcastSigma
    {L : Type*} {V : L → Type*} [Fintype L] [∀ l, Fintype (V l)]
    {ω : ℝ} {B : ∀ l k : L, Matrix (V l) (V k) ℝ} {Ā : Matrix L L ℝ} {θbar : ℝ → L → ℝ}
    (hsol : IsHomKuramotoSol ω Ā θbar)
    (hrow : ∀ l k : L, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) :
    IsHomKuramotoSol ω (fromSigmaBlocks B) (fun t ↦ broadcastSigma (θbar t)) := by
  rw [isHomKuramotoSol_iff] at hsol ⊢
  intro t ⟨l, x⟩
  rw [homKuramotoVecField_fromSigmaBlocks_broadcastSigma ω hrow (θbar t)]
  exact hsol t l

/-- When every layer $V_l$ is nonempty, a broadcasted trajectory solves the heterogeneous
multilayer Kuramoto ODE iff $\bar{\theta}$ solves the reduced Kuramoto ODE. -/
theorem isHomKuramotoSol_broadcastSigma_iff
    {L : Type*} {V : L → Type*} [Fintype L] [∀ l, Fintype (V l)] [∀ l, Nonempty (V l)]
    (ω : ℝ) {B : ∀ l k : L, Matrix (V l) (V k) ℝ} {Ā : Matrix L L ℝ}
    (hrow : ∀ l k : L, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) (θbar : ℝ → L → ℝ) :
    IsHomKuramotoSol ω (fromSigmaBlocks B) (fun t ↦ broadcastSigma (θbar t)) ↔
      IsHomKuramotoSol ω Ā θbar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.broadcastSigma hrow⟩
  rw [isHomKuramotoSol_iff] at h ⊢
  intro t l; obtain ⟨x⟩ := ‹∀ l, Nonempty (V l)› l; have htx := h t ⟨l, x⟩
  rwa [homKuramotoVecField_fromSigmaBlocks_broadcastSigma ω hrow (θbar t)] at htx

/-- Broadcasting a reduced Kuramoto solution to a uniform $M \times N$ multilayer network yields a
solution of the multilayer Kuramoto model. -/
theorem IsHomKuramotoSol.broadcastProd
    {M N : Type*} [Fintype M] [Fintype N]
    {ω : ℝ} {B : M → M → Matrix N N ℝ} {Ā : Matrix M M ℝ} {θbar : ℝ → M → ℝ}
    (hsol : IsHomKuramotoSol ω Ā θbar)
    (hrow : ∀ l k : M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) :
    IsHomKuramotoSol ω (multilayerMatrix B) (fun t ↦ broadcastProd (θbar t)) := by
  rw [isHomKuramotoSol_iff] at hsol ⊢
  intro t ⟨l, j⟩
  rw [homKuramotoVecField_multilayerMatrix_broadcastProd ω hrow (θbar t)]
  exact hsol t l

/-- When $N$ is nonempty, a broadcasted trajectory solves the $M \times N$ multilayer Kuramoto ODE
iff $\bar{\theta}$ solves the reduced Kuramoto ODE. -/
theorem isHomKuramotoSol_broadcastProd_iff
    {M N : Type*} [Fintype M] [Fintype N] [Nonempty N]
    (ω : ℝ) {B : M → M → Matrix N N ℝ} {Ā : Matrix M M ℝ}
    (hrow : ∀ l k : M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) (θbar : ℝ → M → ℝ) :
    IsHomKuramotoSol ω (multilayerMatrix B) (fun t ↦ broadcastProd (θbar t)) ↔
      IsHomKuramotoSol ω Ā θbar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.broadcastProd hrow⟩
  rw [isHomKuramotoSol_iff] at h ⊢
  intro t l; obtain ⟨j⟩ := ‹Nonempty N›; have htj := h t (l, j)
  rwa [homKuramotoVecField_multilayerMatrix_broadcastProd ω hrow (θbar t)] at htj

/-- Broadcasting a reduced Kuramoto solution to the flattened $\mathrm{Fin}\,(M \cdot N)$
multilayer network yields a solution of the flattened multilayer Kuramoto ODE. -/
theorem IsHomKuramotoSol.broadcastFinMul
    {M N : ℕ} {ω : ℝ} {B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ}
    {Ā : Matrix (Fin M) (Fin M) ℝ} {θbar : ℝ → Fin M → ℝ}
    (hsol : IsHomKuramotoSol ω Ā θbar)
    (hrow : ∀ l k : Fin M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) :
    IsHomKuramotoSol ω
      ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv)
      (fun t ↦ broadcastFinMul (θbar t)) :=
  (isHomKuramotoSol_reindex_iff finProdFinEquiv ω (multilayerMatrix B)
    (fun t ↦ Papers.arxiv_2209_05970.broadcastProd (θbar t))).mpr (hsol.broadcastProd hrow)

/-- When $0 < N$, a flattened broadcasted trajectory solves the $\mathrm{Fin}\,(M \cdot N)$
multilayer Kuramoto ODE iff $\bar{\theta}$ solves the reduced Kuramoto ODE. -/
theorem isHomKuramotoSol_broadcastFinMul_iff
    {M N : ℕ} (hN : 0 < N) (ω : ℝ) {B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ}
    {Ā : Matrix (Fin M) (Fin M) ℝ}
    (hrow : ∀ l k : Fin M, l ≠ k → IsRowRegularWith (B l k) (Ā l k))
    (θbar : ℝ → Fin M → ℝ) :
    IsHomKuramotoSol ω
        ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv)
        (fun t ↦ broadcastFinMul (θbar t)) ↔
      IsHomKuramotoSol ω Ā θbar := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (isHomKuramotoSol_reindex_iff finProdFinEquiv ω (multilayerMatrix B)
    (fun t ↦ broadcastProd (θbar t))).trans (isHomKuramotoSol_broadcastProd_iff ω hrow θbar)

/-- Broadcasting a reduced Kuramoto solution on $S \subseteq \mathbb{R}$ yields a solution on $S$
of the $M \times N$ multilayer Kuramoto ODE. -/
theorem IsHomKuramotoSolOn.broadcastProd
    {M N : Type*} [Fintype M] [Fintype N]
    {ω : ℝ} {B : M → M → Matrix N N ℝ} {Ā : Matrix M M ℝ} {S : Set ℝ} {θbar : ℝ → M → ℝ}
    (hsol : IsHomKuramotoSolOn ω Ā S θbar)
    (hrow : ∀ l k : M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) :
    IsHomKuramotoSolOn ω (multilayerMatrix B) S (fun t ↦ broadcastProd (θbar t)) := by
  rw [isHomKuramotoSolOn_iff] at hsol ⊢
  intro t ht ⟨l, j⟩
  rw [homKuramotoVecField_multilayerMatrix_broadcastProd ω hrow (θbar t)]
  exact hsol t ht l

/-- When $N$ is nonempty, a broadcasted trajectory solves the $M \times N$ multilayer Kuramoto ODE
on $S$ iff $\bar{\theta}$ solves the reduced Kuramoto ODE on $S$. -/
theorem isHomKuramotoSolOn_broadcastProd_iff
    {M N : Type*} [Fintype M] [Fintype N] [Nonempty N]
    (ω : ℝ) {B : M → M → Matrix N N ℝ} {Ā : Matrix M M ℝ} (S : Set ℝ)
    (hrow : ∀ l k : M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) (θbar : ℝ → M → ℝ) :
    IsHomKuramotoSolOn ω (multilayerMatrix B) S (fun t ↦ broadcastProd (θbar t)) ↔
      IsHomKuramotoSolOn ω Ā S θbar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.broadcastProd hrow⟩
  rw [isHomKuramotoSolOn_iff] at h ⊢
  intro t ht l; obtain ⟨j⟩ := ‹Nonempty N›; have htj := h t ht (l, j)
  rwa [homKuramotoVecField_multilayerMatrix_broadcastProd ω hrow (θbar t)] at htj

/-- Broadcasting a reduced Kuramoto solution on $S \subseteq \mathbb{R}$ yields a solution on $S$
of the flattened $\mathrm{Fin}\,(M \cdot N)$ multilayer Kuramoto ODE. -/
theorem IsHomKuramotoSolOn.broadcastFinMul
    {M N : ℕ} {ω : ℝ} {B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ}
    {Ā : Matrix (Fin M) (Fin M) ℝ} {S : Set ℝ} {θbar : ℝ → Fin M → ℝ}
    (hsol : IsHomKuramotoSolOn ω Ā S θbar)
    (hrow : ∀ l k : Fin M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) :
    IsHomKuramotoSolOn ω
      ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv) S
      (fun t ↦ broadcastFinMul (θbar t)) :=
  (isHomKuramotoSolOn_reindex_iff finProdFinEquiv ω (multilayerMatrix B) S
    (fun t ↦ Papers.arxiv_2209_05970.broadcastProd (θbar t))).mpr (hsol.broadcastProd hrow)

/-- When $0 < N$, a flattened broadcasted trajectory solves the $\mathrm{Fin}\,(M \cdot N)$
multilayer Kuramoto ODE on $S$ iff $\bar{\theta}$ solves the reduced ODE on $S$. -/
theorem isHomKuramotoSolOn_broadcastFinMul_iff
    {M N : ℕ} (hN : 0 < N) (ω : ℝ) {B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ}
    {Ā : Matrix (Fin M) (Fin M) ℝ} (S : Set ℝ)
    (hrow : ∀ l k : Fin M, l ≠ k → IsRowRegularWith (B l k) (Ā l k))
    (θbar : ℝ → Fin M → ℝ) :
    IsHomKuramotoSolOn ω
        ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv) S
        (fun t ↦ broadcastFinMul (θbar t)) ↔
      IsHomKuramotoSolOn ω Ā S θbar := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (isHomKuramotoSolOn_reindex_iff finProdFinEquiv ω (multilayerMatrix B) S
    (fun t ↦ broadcastProd (θbar t))).trans (isHomKuramotoSolOn_broadcastProd_iff ω S hrow θbar)

/-- Broadcasting an equilibrium of the reduced Kuramoto model yields an equilibrium of the
heterogeneous multilayer Kuramoto model. -/
theorem IsKuramotoEquilibrium.broadcastSigma
    {L : Type*} {V : L → Type*} [Fintype L] [∀ l, Fintype (V l)]
    {ω : ℝ} {B : ∀ l k : L, Matrix (V l) (V k) ℝ} {Ā : Matrix L L ℝ} {θbar : L → ℝ}
    (heq : IsKuramotoEquilibrium ω Ā θbar)
    (hrow : ∀ l k : L, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) :
    IsKuramotoEquilibrium ω (fromSigmaBlocks B) (broadcastSigma θbar) := by
  rw [isKuramotoEquilibrium_iff] at heq ⊢
  rw [homKuramotoVecField_fromSigmaBlocks_broadcastSigma ω hrow, heq, broadcastSigma_def]; rfl

/-- When every layer $V_l$ is nonempty, `broadcastSigma θbar` is an equilibrium of the
heterogeneous multilayer Kuramoto model iff $\bar{\theta}$ is a reduced equilibrium. -/
theorem isKuramotoEquilibrium_broadcastSigma_iff
    {L : Type*} {V : L → Type*} [Fintype L] [∀ l, Fintype (V l)] [∀ l, Nonempty (V l)]
    (ω : ℝ) {B : ∀ l k : L, Matrix (V l) (V k) ℝ} {Ā : Matrix L L ℝ}
    (hrow : ∀ l k : L, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) (θbar : L → ℝ) :
    IsKuramotoEquilibrium ω (fromSigmaBlocks B) (broadcastSigma θbar) ↔
      IsKuramotoEquilibrium ω Ā θbar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.broadcastSigma hrow⟩
  rw [isKuramotoEquilibrium_iff] at h ⊢
  rw [homKuramotoVecField_fromSigmaBlocks_broadcastSigma ω hrow] at h
  ext l; obtain ⟨x⟩ := ‹∀ l, Nonempty (V l)› l; exact congrFun h ⟨l, x⟩

/-- Broadcasting an equilibrium of the reduced Kuramoto model yields an equilibrium of the
uniform $M \times N$ multilayer Kuramoto model. -/
theorem IsKuramotoEquilibrium.broadcastProd
    {M N : Type*} [Fintype M] [Fintype N]
    {ω : ℝ} {B : M → M → Matrix N N ℝ} {Ā : Matrix M M ℝ} {θbar : M → ℝ}
    (heq : IsKuramotoEquilibrium ω Ā θbar)
    (hrow : ∀ l k : M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) :
    IsKuramotoEquilibrium ω (multilayerMatrix B) (broadcastProd θbar) := by
  rw [isKuramotoEquilibrium_iff] at heq ⊢
  rw [homKuramotoVecField_multilayerMatrix_broadcastProd ω hrow, heq, broadcastProd_def]; rfl

/-- When $N$ is nonempty, `broadcastProd θbar` is an equilibrium of the $M \times N$ multilayer
Kuramoto model iff $\bar{\theta}$ is an equilibrium of the reduced model. -/
theorem isKuramotoEquilibrium_broadcastProd_iff
    {M N : Type*} [Fintype M] [Fintype N] [Nonempty N]
    (ω : ℝ) {B : M → M → Matrix N N ℝ} {Ā : Matrix M M ℝ}
    (hrow : ∀ l k : M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) (θbar : M → ℝ) :
    IsKuramotoEquilibrium ω (multilayerMatrix B) (broadcastProd θbar) ↔
      IsKuramotoEquilibrium ω Ā θbar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.broadcastProd hrow⟩
  rw [isKuramotoEquilibrium_iff] at h ⊢
  rw [homKuramotoVecField_multilayerMatrix_broadcastProd ω hrow] at h
  ext l; obtain ⟨j⟩ := ‹Nonempty N›; exact congrFun h (l, j)

/-- Broadcasting an equilibrium of the reduced Kuramoto model yields an equilibrium of the
flattened $\mathrm{Fin}\,(M \cdot N)$ multilayer Kuramoto model. -/
theorem IsKuramotoEquilibrium.broadcastFinMul
    {M N : ℕ} {ω : ℝ} {B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ}
    {Ā : Matrix (Fin M) (Fin M) ℝ} {θbar : Fin M → ℝ}
    (heq : IsKuramotoEquilibrium ω Ā θbar)
    (hrow : ∀ l k : Fin M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) :
    IsKuramotoEquilibrium ω
      ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv)
      (broadcastFinMul θbar) :=
  (isKuramotoEquilibrium_reindex_iff finProdFinEquiv ω (multilayerMatrix B)
    (Papers.arxiv_2209_05970.broadcastProd θbar)).mpr (heq.broadcastProd hrow)

/-- When $0 < N$, `broadcastFinMul θbar` is an equilibrium of the flattened
$\mathrm{Fin}\,(M \cdot N)$ multilayer Kuramoto model iff $\bar{\theta}$ is a reduced
equilibrium. -/
theorem isKuramotoEquilibrium_broadcastFinMul_iff
    {M N : ℕ} (hN : 0 < N) (ω : ℝ) {B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ}
    {Ā : Matrix (Fin M) (Fin M) ℝ}
    (hrow : ∀ l k : Fin M, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) (θbar : Fin M → ℝ) :
    IsKuramotoEquilibrium ω
        ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul θbar) ↔
      IsKuramotoEquilibrium ω Ā θbar := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (isKuramotoEquilibrium_reindex_iff finProdFinEquiv ω (multilayerMatrix B)
    (broadcastProd θbar)).trans (isKuramotoEquilibrium_broadcastProd_iff ω hrow θbar)

end Broadcasting

/-! ### Coupling-strength time rescaling -/

section CouplingScale

/-- Coupling-strength time rescaling: for nonzero coupling $\varepsilon \ne 0$, if $\bar{\theta}$
solves $\dot{\theta}_i = \varepsilon \sum_j A_{ij} \sin(\theta_j - \theta_i)$ with
$\bar{\theta}(0) = \theta_0$, then $\psi(t) = \bar{\theta}((\varepsilon' / \varepsilon) t)$
solves $\dot{\psi}_i = \varepsilon' \sum_j A_{ij} \sin(\psi_j - \psi_i)$ with
$\psi(0) = \theta_0$. -/
theorem IsHomKuramotoSol.coupling_time_scale {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {ε : ℝ} (hε : ε ≠ 0) (ε' : ℝ)
    {θbar : ℝ → V → ℝ} {θ₀ : V → ℝ}
    (hsol : IsHomKuramotoSol 0 (ε • A) θbar) (hinit : θbar 0 = θ₀) :
    IsHomKuramotoSol 0 (ε' • A) (fun t ↦ θbar ((ε' / ε) * t)) ∧
      (fun t ↦ θbar ((ε' / ε) * t)) 0 = θ₀ := by
  rw [isHomKuramotoSol_iff] at hsol ⊢
  refine ⟨fun t i ↦ ?_, by simpa using hinit⟩
  have hinner : HasDerivAt (fun s : ℝ ↦ (ε' / ε) * s) (ε' / ε) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (ε' / ε)
  have hcomp : HasDerivAt (fun s ↦ θbar ((ε' / ε) * s) i)
      (homKuramotoVecField 0 (ε • A) (θbar ((ε' / ε) * t)) i * (ε' / ε)) t :=
    HasDerivAt.comp t (hsol ((ε' / ε) * t) i) hinner
  refine hcomp.congr_deriv ?_
  rw [homKuramotoVecField_zero_smul, homKuramotoVecField_zero_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  calc
    ε * homKuramotoVecField 0 A (θbar (ε' * ε⁻¹ * t)) i * (ε' * ε⁻¹)
        = ε' * (ε * ε⁻¹) * homKuramotoVecField 0 A (θbar (ε' * ε⁻¹ * t)) i := by ring
    _ = ε' * homKuramotoVecField 0 A (θbar (ε' * ε⁻¹ * t)) i := by
          rw [mul_inv_cancel₀ hε, mul_one]

/-- Sharpness of $\varepsilon \ne 0$: on `Fin 2`, for every $\varepsilon' \ne 0$ there exist an
adjacency matrix $A$, an initial state $\theta_0$, and a solution $\bar{\theta}$ at coupling
$\varepsilon = 0$ with $\bar{\theta}(0) = \theta_0$ such that
$t \mapsto \bar{\theta}((\varepsilon' / 0) t)$ fails to solve the Kuramoto ODE at coupling
$\varepsilon'$. -/
theorem exists_zero_coupling_time_scale_counterexample {ε' : ℝ} (hε' : ε' ≠ 0) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (θ₀ : Fin 2 → ℝ) (θbar : ℝ → Fin 2 → ℝ),
      IsHomKuramotoSol 0 ((0 : ℝ) • A) θbar ∧ θbar 0 = θ₀ ∧
        ¬ IsHomKuramotoSol 0 (ε' • A) (fun t ↦ θbar ((ε' / 0) * t)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let θ₀ : Fin 2 → ℝ := ![0, Real.pi / 2]
  refine ⟨A, θ₀, fun _ ↦ θ₀, ?_, rfl, ?_⟩
  · rw [isHomKuramotoSol_const_iff_isKuramotoEquilibrium, isKuramotoEquilibrium_iff,
      homKuramotoVecField_zero_smul, zero_smul]
  · rw [isHomKuramotoSol_const_iff_isKuramotoEquilibrium, isKuramotoEquilibrium_iff]
    intro h0
    have hi := congrFun h0 0
    rw [homKuramotoVecField_apply, zero_add, Fin.sum_univ_two] at hi
    dsimp only [A, θ₀, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, smul_eq_mul] at hi
    rw [sub_self, Real.sin_zero, mul_zero, zero_add, sub_zero, Real.sin_pi_div_two, mul_one,
      mul_one] at hi
    exact hε' hi

end CouplingScale

/-! ### Kuramoto order parameter, phase synchronization, and twisted states -/

section OrderParameter

private lemma mul_inv_natCast_complex {M : ℕ} (hM : 0 < M) :
    (M : ℂ) * ((M : ℝ)⁻¹ : ℂ) = 1 := by
  have hr : (M : ℝ) * (M : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
  exact_mod_cast hr

private lemma inv_mul_natCast_complex {M : ℕ} (hM : 0 < M) :
    ((M : ℝ)⁻¹ : ℂ) * (M : ℂ) = 1 := by
  rw [mul_comm]; exact mul_inv_natCast_complex hM

/-- Broadcasting a reduced phase vector from $\mathrm{Fin}\,M$ to $\mathrm{Fin}\,(M \cdot N)$
($0 < N$) preserves the complex Kuramoto mean field for all $M \in \mathbb{N}$. -/
theorem kuramotoMeanField_broadcastFinMul {M N : ℕ} (hN : 0 < N) (θbar : Fin M → ℝ) :
    kuramotoMeanField (M * N) (broadcastFinMul (N := N) θbar) = kuramotoMeanField M θbar := by
  rw [kuramotoMeanField_def, kuramotoMeanField_def,
    ← Equiv.sum_comp finProdFinEquiv
      (fun k ↦ Complex.exp (Complex.I * (broadcastFinMul (N := N) θbar k : ℂ))),
    Fintype.sum_prod_type]
  have hinner :
      (∑ l : Fin M, ∑ j : Fin N,
          Complex.exp (Complex.I * (broadcastFinMul θbar (finProdFinEquiv (l, j)) : ℂ))) =
        (N : ℂ) * ∑ l : Fin M, Complex.exp (Complex.I * (θbar l : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; simp
  have hcoeff : (((M * N : ℕ) : ℝ)⁻¹ : ℂ) * (N : ℂ) = ((M : ℝ)⁻¹ : ℂ) := by
    have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hr : ((M * N : ℕ) : ℝ)⁻¹ * (N : ℝ) = (M : ℝ)⁻¹ := by
      rw [Nat.cast_mul, mul_inv_rev, mul_assoc, mul_comm (M : ℝ)⁻¹, ← mul_assoc,
        inv_mul_cancel₀ hN_real, one_mul]
    exact_mod_cast hr
  rw [hinner, ← mul_assoc, hcoeff]

/-- Broadcasting a reduced phase vector from $\mathrm{Fin}\,M$ to $\mathrm{Fin}\,(M \cdot N)$
($0 < N$) preserves the scalar Kuramoto order parameter for all $M \in \mathbb{N}$. -/
theorem kuramotoOrderParam_broadcastFinMul {M N : ℕ} (hN : 0 < N) (θbar : Fin M → ℝ) :
    kuramotoOrderParam (M * N) (broadcastFinMul (N := N) θbar) = kuramotoOrderParam M θbar := by
  rw [kuramotoOrderParam_def, kuramotoOrderParam_def, kuramotoMeanField_broadcastFinMul hN]

/-- If $\bar{\theta}$ solves the reduced Kuramoto model on $\bar{A}$ and off-diagonal blocks
$B_{lk}$ are row-regular with row sums $\bar{A}_{lk}$ on layers of size $N > 0$, then the
broadcasted trajectory solves the flattened multilayer Kuramoto model and has the same Kuramoto
order parameter as $\bar{\theta}$ at all times. -/
theorem IsHomKuramotoSol.broadcastFinMul_orderParam
    {M N : ℕ} (hN : 0 < N) {ω : ℝ}
    {B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ} {Ā : Matrix (Fin M) (Fin M) ℝ}
    (hrow : ∀ l k : Fin M, l ≠ k → IsRowRegularWith (B l k) (Ā l k))
    {θbar : ℝ → Fin M → ℝ} (hsol : IsHomKuramotoSol ω Ā θbar) :
    IsHomKuramotoSol ω
        ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv)
        (fun t ↦ Papers.arxiv_2209_05970.broadcastFinMul (θbar t)) ∧
      ∀ t : ℝ,
        kuramotoOrderParam (M * N)
            (Papers.arxiv_2209_05970.broadcastFinMul (N := N) (θbar t)) =
          kuramotoOrderParam M (θbar t) :=
  ⟨hsol.broadcastFinMul hrow, fun t ↦ kuramotoOrderParam_broadcastFinMul hN (θbar t)⟩

/-- Half-line ($t \ge 0$) broadcasting and order-parameter equality: if $\bar{\theta}$ solves the
reduced Kuramoto model on $[0, \infty)$ with layer size $N > 0$ and row-regular inter-layer blocks,
then its broadcast solves the flattened multilayer model on $[0, \infty)$ and satisfies
$R(t) = \bar{R}(t)$ for all $t \ge 0$. -/
theorem IsHomKuramotoSolOn.broadcastFinMul_orderParam_nonneg
    {M N : ℕ} (hN : 0 < N) {ω : ℝ}
    {B : Fin M → Fin M → Matrix (Fin N) (Fin N) ℝ} {Ā : Matrix (Fin M) (Fin M) ℝ}
    (hrow : ∀ l k : Fin M, l ≠ k → IsRowRegularWith (B l k) (Ā l k))
    {θbar : ℝ → Fin M → ℝ} (hsol : IsHomKuramotoSolOn ω Ā (Set.Ici 0) θbar) :
    IsHomKuramotoSolOn ω
        ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv) (Set.Ici 0)
        (fun t ↦ Papers.arxiv_2209_05970.broadcastFinMul (θbar t)) ∧
      ∀ t ≥ 0,
        kuramotoOrderParam (M * N)
            (Papers.arxiv_2209_05970.broadcastFinMul (N := N) (θbar t)) =
          kuramotoOrderParam M (θbar t) :=
  ⟨hsol.broadcastFinMul hrow, fun t _ ↦ kuramotoOrderParam_broadcastFinMul hN (θbar t)⟩

/-- General finite-index Kuramoto scalar order parameter
$|V|^{-1} \left\|\sum_{i \in V} e^{\mathrm{i}\theta_i}\right\|$ on an arbitrary `Fintype` $V$. -/
noncomputable def ensembleOrderParam {V : Type*} [Fintype V] (θ : V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ‖∑ i : V, Complex.exp (Complex.I * (θ i : ℂ))‖

theorem ensembleOrderParam_def {V : Type*} [Fintype V] (θ : V → ℝ) :
    ensembleOrderParam θ =
      (Fintype.card V : ℝ)⁻¹ * ‖∑ i : V, Complex.exp (Complex.I * (θ i : ℂ))‖ := by rfl

/-- On `Fin n`, `ensembleOrderParam` agrees with `Dynamics.kuramotoOrderParam`. -/
theorem ensembleOrderParam_fin_eq_kuramotoOrderParam (n : ℕ) (θ : Fin n → ℝ) :
    ensembleOrderParam θ = kuramotoOrderParam n θ := by
  rw [ensembleOrderParam_def, kuramotoOrderParam_def, kuramotoMeanField_def, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n), Fintype.card_fin]

/-- Product-indexed broadcasting from $M$ to $M \times N$ preserves `ensembleOrderParam` whenever
$N$ is nonempty. -/
theorem ensembleOrderParam_broadcastProd {M N : Type*} [Fintype M] [Fintype N] [Nonempty N]
    (θbar : M → ℝ) :
    ensembleOrderParam (broadcastProd (N := N) θbar) = ensembleOrderParam θbar := by
  have hN_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  rw [ensembleOrderParam_def, ensembleOrderParam_def, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    Fintype.sum_prod_type]
  simp only [broadcastProd_apply]
  have hinner :
      (∑ l : M, ∑ _j : N, Complex.exp (Complex.I * (θbar l : ℂ))) =
        (Fintype.card N : ℂ) * ∑ l : M, Complex.exp (Complex.I * (θbar l : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; simp
  rw [hinner, norm_mul, Complex.norm_natCast]
  calc
    (Fintype.card N : ℝ)⁻¹ * (Fintype.card M : ℝ)⁻¹ *
        ((Fintype.card N : ℝ) * ‖∑ l : M, Complex.exp (Complex.I * (θbar l : ℂ))‖)
        = (Fintype.card M : ℝ)⁻¹ * ((Fintype.card N : ℝ)⁻¹ * (Fintype.card N : ℝ)) *
            ‖∑ l : M, Complex.exp (Complex.I * (θbar l : ℂ))‖ := by ring
    _ = (Fintype.card M : ℝ)⁻¹ * ‖∑ l : M, Complex.exp (Complex.I * (θbar l : ℂ))‖ := by
          rw [inv_mul_cancel₀ hN_pos.ne', mul_one]

/-- Heterogeneous layer sizes break unweighted global order-parameter invariance even on genuine
positively coupled Kuramoto solutions: with two layers of sizes $N_0 = 1$ and $N_1 = 2$ at
antiphase $\bar{\theta} = (0, \pi)$, both the reduced and broadcasted trajectories solve their
Kuramoto ODEs, yet the reduced order parameter is $0$ while the multilayer order parameter is
$1/3$. -/
theorem exists_heterogeneous_broadcastSigma_orderParam_ne :
    ∃ (N : Fin 2 → ℕ) (B : ∀ l k : Fin 2, Matrix (Fin (N l)) (Fin (N k)) ℝ)
      (Ā : Matrix (Fin 2) (Fin 2) ℝ) (θbar : Fin 2 → ℝ),
      (∀ l, 0 < N l) ∧
      (∀ l k : Fin 2, l ≠ k → IsRowRegularWith (B l k) (Ā l k)) ∧
      IsHomKuramotoSol 0 Ā (fun _ ↦ θbar) ∧
      IsHomKuramotoSol 0 (fromSigmaBlocks B) (fun _ ↦ broadcastSigma θbar) ∧
      ensembleOrderParam θbar = 0 ∧
      ensembleOrderParam (broadcastSigma (V := fun l ↦ Fin (N l)) θbar) = 1 / 3 := by
  let N : Fin 2 → ℕ := ![1, 2]
  let B : ∀ l k : Fin 2, Matrix (Fin (N l)) (Fin (N k)) ℝ :=
    fun l k ↦ if l = k then 0 else Matrix.of fun _ _ ↦ 1
  let Ā : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun l k ↦ if l = k then 0 else (N k : ℝ)
  let θbar : Fin 2 → ℝ := ![0, Real.pi]
  have hrow : ∀ l k : Fin 2, l ≠ k → IsRowRegularWith (B l k) (Ā l k) := by
    intro l k hlk; rw [isRowRegularWith_iff]; intro _; simp [B, Ā, hlk]
  have hsol : IsHomKuramotoSol 0 Ā (fun _ ↦ θbar) := by
    rw [isHomKuramotoSol_const_iff_isKuramotoEquilibrium, isKuramotoEquilibrium_iff_forall]
    intro i; fin_cases i <;> simp [Ā, θbar, Fin.sum_univ_two, Real.sin_pi]
  refine ⟨N, B, Ā, θbar, ?_, hrow, hsol, hsol.broadcastSigma hrow, ?_, ?_⟩
  · intro l; fin_cases l <;> decide
  · rw [ensembleOrderParam_fin_eq_kuramotoOrderParam]; exact kuramotoOrderParam_two_zero_pi
  · rw [ensembleOrderParam_def]
    have hcard : Fintype.card (Σ l : Fin 2, Fin (N l)) = 3 := by
      simp [Fintype.card_sigma, Fin.sum_univ_two, N]
    have hlayer : ∀ l : Fin 2,
        (∑ y : Fin (N l),
            Complex.exp (Complex.I *
              (broadcastSigma (V := fun m ↦ Fin (N m)) θbar ⟨l, y⟩ : ℂ))) =
          (N l : ℂ) * Complex.exp (Complex.I * (θbar l : ℂ)) := fun l ↦ by simp
    have hsum :
        (∑ u : (Σ l : Fin 2, Fin (N l)),
            Complex.exp (Complex.I * (broadcastSigma θbar u : ℂ))) = -1 := by
      rw [Fintype.sum_sigma, Fin.sum_univ_two, hlayer 0, hlayer 1]
      dsimp only [N, θbar, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_comm Complex.I,
        Complex.exp_pi_mul_I]
      norm_num
    rw [hcard, hsum, norm_neg, norm_one]; norm_num

private lemma sum_normSq_exp_sub_kuramotoMeanField {M : ℕ} (hM : 0 < M) (θ : Fin M → ℝ) :
    (∑ j : Fin M,
        Complex.normSq (Complex.exp (Complex.I * (θ j : ℂ)) - kuramotoMeanField M θ)) =
      (M : ℝ) * (1 - kuramotoOrderParam M θ ^ 2) := by
  set u : ℂ := kuramotoMeanField M θ with hu
  have hsum_exp : (∑ j : Fin M, Complex.exp (Complex.I * (θ j : ℂ))) = (M : ℂ) * u := by
    rw [hu, kuramotoMeanField_def, ← mul_assoc, mul_inv_natCast_complex hM, one_mul]
  have hre : (∑ j : Fin M, (Complex.exp (Complex.I * (θ j : ℂ))).re) = (M : ℝ) * u.re := by
    simpa [Complex.re_sum] using congrArg Complex.re hsum_exp
  have him : (∑ j : Fin M, (Complex.exp (Complex.I * (θ j : ℂ))).im) = (M : ℝ) * u.im := by
    simpa [Complex.im_sum] using congrArg Complex.im hsum_exp
  have hpoint : ∀ j : Fin M,
      Complex.normSq (Complex.exp (Complex.I * (θ j : ℂ)) - u) =
        1 + Complex.normSq u -
          2 * ((Complex.exp (Complex.I * (θ j : ℂ))).re * u.re +
            (Complex.exp (Complex.I * (θ j : ℂ))).im * u.im) := fun j ↦ by
    have hunit : Complex.normSq (Complex.exp (Complex.I * (θ j : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hunit ⊢
    linear_combination hunit
  calc
    (∑ j : Fin M, Complex.normSq (Complex.exp (Complex.I * (θ j : ℂ)) - u))
        = ∑ j : Fin M,
            (1 + Complex.normSq u -
              2 * ((Complex.exp (Complex.I * (θ j : ℂ))).re * u.re +
                (Complex.exp (Complex.I * (θ j : ℂ))).im * u.im)) :=
          Finset.sum_congr rfl fun j _ ↦ hpoint j
    _ = (M : ℝ) * (1 + Complex.normSq u) -
          2 * ((∑ j : Fin M, (Complex.exp (Complex.I * (θ j : ℂ))).re) * u.re +
            (∑ j : Fin M, (Complex.exp (Complex.I * (θ j : ℂ))).im) * u.im) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (M : ℝ) * (1 - Complex.normSq u) := by rw [hre, him, Complex.normSq_apply]; ring
    _ = (M : ℝ) * (1 - kuramotoOrderParam M θ ^ 2) := by
          rw [kuramotoOrderParam_def, ← hu, Complex.normSq_eq_norm_sq]

/-- Phase-synchronization characterization on the unit circle: for $M > 0$ oscillators, the
Kuramoto order parameter equals $1$ iff all oscillators share the same unit-circle phase
$e^{\mathrm{i}\theta_j}$. -/
theorem kuramotoOrderParam_eq_one_iff_exp_eq {M : ℕ} (hM : 0 < M) (θ : Fin M → ℝ) :
    kuramotoOrderParam M θ = 1 ↔
      ∀ i j : Fin M,
        Complex.exp (Complex.I * (θ i : ℂ)) = Complex.exp (Complex.I * (θ j : ℂ)) := by
  refine ⟨fun h1 i j ↦ ?_, fun hall ↦ ?_⟩
  · have hvar := sum_normSq_exp_sub_kuramotoMeanField hM θ
    rw [h1, one_pow, sub_self, mul_zero] at hvar
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg _).mp hvar
    have hi := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hzero i (Finset.mem_univ i)))
    have hj := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hzero j (Finset.mem_univ j)))
    exact hi.trans hj.symm
  · let i₀ : Fin M := ⟨0, hM⟩
    have hmean : kuramotoMeanField M θ = Complex.exp (Complex.I * (θ i₀ : ℂ)) := by
      rw [kuramotoMeanField_def,
        Finset.sum_congr rfl (fun j _ ↦ hall j i₀ : ∀ j ∈ Finset.univ, _ = _),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_natCast_complex hM, one_mul]
    rw [kuramotoOrderParam_def, hmean, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Phase-synchronization characterization on $(-\pi, \pi]$: for $M > 0$ oscillators with phases
in $(-\pi, \pi]$, the Kuramoto order parameter equals $1$ iff all phases are equal. -/
theorem kuramotoOrderParam_eq_one_iff_eq_of_mem_Ioc {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ : ∀ i : Fin M, θ i ∈ Set.Ioc (-Real.pi) Real.pi) :
    kuramotoOrderParam M θ = 1 ↔ ∀ i j : Fin M, θ i = θ j := by
  rw [kuramotoOrderParam_eq_one_iff_exp_eq hM]
  refine ⟨fun hexp i j ↦ ?_, fun heq i j ↦ by rw [heq i j]⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp i j)
  have hre : θ i = θ j + (n : ℝ) * (2 * Real.pi) := by
    have hmul : Complex.I * ((θ i : ℂ) - ((θ j : ℂ) + (n : ℂ) * (2 * Real.pi))) = 0 := by
      linear_combination hn
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)
  have hi := hθ i
  have hj := hθ j
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < (1 : ℝ) by nlinarith [hi.2, hj.1])
  have hn2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by nlinarith [hi.1, hj.2])
  have hn0 : n = 0 := by omega
  subst hn0; simpa using hre

/-! ### Twisted states -/

/-- The $p^{\mathrm{th}}$ twisted state on $M$ oscillators,
$\theta^{(p)}_k = -2\pi p k / M$ for $k \in \mathrm{Fin}\,M$. -/
noncomputable def twistedState (M : ℕ) (p : ℤ) (k : Fin M) : ℝ :=
  -2 * Real.pi * (p : ℝ) * (k.1 : ℝ) / (M : ℝ)

theorem twistedState_def (M : ℕ) (p : ℤ) :
    twistedState M p = fun k ↦ -2 * Real.pi * (p : ℝ) * (k.1 : ℝ) / (M : ℝ) := by rfl

@[simp, grind =]
theorem twistedState_apply (M : ℕ) (p : ℤ) (k : Fin M) :
    twistedState M p k = -2 * Real.pi * (p : ℝ) * (k.1 : ℝ) / (M : ℝ) := by rfl

@[simp]
theorem twistedState_zero_twist (M : ℕ) : twistedState M 0 = 0 := by ext; simp

/-- Adjacent oscillators in `twistedState M p` have constant phase difference $-2\pi p / M$. -/
theorem twistedState_succ_sub {M : ℕ} (p : ℤ) (k : Fin M) (hk : k.1 + 1 < M) :
    twistedState M p ⟨k.1 + 1, hk⟩ - twistedState M p k = -2 * Real.pi * (p : ℝ) / (M : ℝ) := by
  simp only [twistedState_apply, Nat.cast_add, Nat.cast_one]; ring

/-- When $M > 0$ and $M \mid p$, every oscillator in `twistedState M p` lies at $1 \in \mathbb{C}$
and the Kuramoto mean field equals $1$. -/
theorem kuramotoMeanField_twistedState_of_dvd {M : ℕ} (hM : 0 < M) {p : ℤ}
    (hp : (M : ℤ) ∣ p) :
    kuramotoMeanField M (twistedState M p) = 1 := by
  obtain ⟨q, rfl⟩ := hp
  have hM_real : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hexp : ∀ k : Fin M, Complex.exp (Complex.I * (twistedState M (M * q) k : ℂ)) = 1 := by
    intro k
    have hphase : twistedState M (M * q) k = ((-q * (k.1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [twistedState_apply]; push_cast; field_simp [hM_real]
    rw [hphase, Complex.ofReal_mul, Complex.ofReal_intCast]
    have harg :
        Complex.I * (((-q * (k.1 : ℤ) : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
          ((-q * (k.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [kuramotoMeanField_def, Finset.sum_congr rfl fun k _ ↦ hexp k, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_natCast_complex hM]

/-- When $M > 0$ and $M \mid p$, `twistedState M p` achieves Kuramoto order parameter $1$. -/
theorem kuramotoOrderParam_twistedState_of_dvd {M : ℕ} (hM : 0 < M) {p : ℤ}
    (hp : (M : ℤ) ∣ p) :
    kuramotoOrderParam M (twistedState M p) = 1 := by
  rw [kuramotoOrderParam_def, kuramotoMeanField_twistedState_of_dvd hM hp, norm_one]

private lemma sum_exp_twistedState_of_not_dvd {M : ℕ} {p : ℤ} (hp : ¬ ((M : ℤ) ∣ p)) :
    (∑ k : Fin M, Complex.exp (Complex.I * (twistedState M p k : ℂ))) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hM_real : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    let ζ : ℂ := Complex.exp (Complex.I * ((-2 * Real.pi * (p : ℝ) / (M : ℝ) : ℝ) : ℂ))
    have hpow : ∀ k : Fin M,
        Complex.exp (Complex.I * (twistedState M p k : ℂ)) = ζ ^ k.1 := fun k ↦ by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1
      rw [twistedState_apply]; push_cast; ring
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have harg :
          (M : ℂ) * (Complex.I * ((-2 * Real.pi * (p : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
            ((-p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hc : (M : ℝ) * (-2 * Real.pi * (p : ℝ) / (M : ℝ)) = -2 * Real.pi * (p : ℝ) := by
          field_simp [hM_real]
        calc
          (M : ℂ) * (Complex.I * ((-2 * Real.pi * (p : ℝ) / (M : ℝ) : ℝ) : ℂ))
              = Complex.I * (((M : ℝ) * (-2 * Real.pi * (p : ℝ) / (M : ℝ)) : ℝ) : ℂ) := by
                push_cast; ring
          _ = Complex.I * ((-2 * Real.pi * (p : ℝ) : ℝ) : ℂ) := by rw [hc]
          _ = ((-p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ - 1 ≠ 0 := by
      intro hsub
      have hζ1 : ζ = Complex.exp 0 := by rw [Complex.exp_zero]; exact sub_eq_zero.mp hsub
      obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hζ1
      have hdiv : -(p : ℝ) / (M : ℝ) = (q : ℝ) := by
        have hmul :
            (2 * Real.pi * Complex.I) * (((-(p : ℝ) / (M : ℝ) : ℝ) : ℂ) - (q : ℂ)) = 0 := by
          push_cast at hq ⊢; linear_combination hq
        have h2piI : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
        exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2piI)
      have hpq_real : (p : ℝ) = (M : ℝ) * (-q : ℝ) := by
        have h1 := congrArg (fun x : ℝ ↦ -(M : ℝ) * x) hdiv
        field_simp [hM_real] at h1; linarith
      exact hp ⟨-q, by exact_mod_cast hpq_real⟩
    rw [Finset.sum_congr rfl fun k _ ↦ hpow k, Fin.sum_univ_eq_sum_range]
    have hgeom : (∑ j ∈ Finset.range M, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζM, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right hζ_ne

/-- When $M \nmid p$, the complex Kuramoto mean field of `twistedState M p` vanishes. -/
theorem kuramotoMeanField_twistedState_of_not_dvd {M : ℕ} {p : ℤ} (hp : ¬ ((M : ℤ) ∣ p)) :
    kuramotoMeanField M (twistedState M p) = 0 := by
  rw [kuramotoMeanField_def, sum_exp_twistedState_of_not_dvd hp, mul_zero]

/-- When $M \nmid p$, the scalar Kuramoto order parameter of `twistedState M p` vanishes. -/
theorem kuramotoOrderParam_twistedState_of_not_dvd {M : ℕ} {p : ℤ} (hp : ¬ ((M : ℤ) ∣ p)) :
    kuramotoOrderParam M (twistedState M p) = 0 := by
  rw [kuramotoOrderParam_def, kuramotoMeanField_twistedState_of_not_dvd hp, norm_zero]

/-- When $M \nmid p$ and $0 < N$, broadcasting `twistedState M p` to the flattened
$\mathrm{Fin}\,(M \cdot N)$ multilayer network yields Kuramoto order parameter $0$. -/
theorem kuramotoOrderParam_broadcastFinMul_twistedState_of_not_dvd
    {M N : ℕ} (hN : 0 < N) {p : ℤ} (hp : ¬ ((M : ℤ) ∣ p)) :
    kuramotoOrderParam (M * N) (broadcastFinMul (N := N) (twistedState M p)) = 0 := by
  rw [kuramotoOrderParam_broadcastFinMul hN, kuramotoOrderParam_twistedState_of_not_dvd hp]

/-- Every twisted state `twistedState M p` is an equilibrium of the zero-frequency homogeneous
Kuramoto model on any reduced matrix $\bar{A}$ with uniform off-diagonal coupling $r$. -/
theorem isKuramotoEquilibrium_twistedState_of_offDiag_const {M : ℕ} (p : ℤ)
    {Ā : Matrix (Fin M) (Fin M) ℝ} {r : ℝ} (hĀ : ∀ i j : Fin M, i ≠ j → Ā i j = r) :
    IsKuramotoEquilibrium 0 Ā (twistedState M p) := by
  rw [isKuramotoEquilibrium_iff_of_offDiag_eq 0 (A₂ := Matrix.of fun _ _ ↦ r)
    (fun i j hij ↦ by simp [hĀ i j hij]), isKuramotoEquilibrium_iff_forall]
  intro i
  simp only [zero_add, Matrix.of_apply, ← Finset.mul_sum]
  have hsin_sum : (∑ j : Fin M, Real.sin (twistedState M p j - twistedState M p i)) = 0 := by
    have hpoint : ∀ j : Fin M,
        Real.sin (twistedState M p j - twistedState M p i) =
          (Complex.exp (-Complex.I * (twistedState M p i : ℂ)) *
            Complex.exp (Complex.I * (twistedState M p j : ℂ))).im := fun j ↦ by
      rw [← Complex.exp_add]
      have harg :
          -Complex.I * (twistedState M p i : ℂ) + Complex.I * (twistedState M p j : ℂ) =
            ((twistedState M p j - twistedState M p i : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, zero_add,
        Complex.mul_I_im, Complex.sin_ofReal_re]
    rw [Finset.sum_congr rfl fun j _ ↦ hpoint j, ← Complex.im_sum, ← Finset.mul_sum]
    by_cases hp : (M : ℤ) ∣ p
    · rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · have hmean := kuramotoMeanField_twistedState_of_dvd hM hp
        rw [kuramotoMeanField_def] at hmean
        have hsum_one :
            (∑ j : Fin M, Complex.exp (Complex.I * (twistedState M p j : ℂ))) = (M : ℂ) := by
          calc
            (∑ j : Fin M, Complex.exp (Complex.I * (twistedState M p j : ℂ)))
                = ((M : ℂ) * ((M : ℝ)⁻¹ : ℂ)) *
                    ∑ j : Fin M, Complex.exp (Complex.I * (twistedState M p j : ℂ)) := by
                  rw [mul_inv_natCast_complex hM, one_mul]
            _ = (M : ℂ) := by rw [mul_assoc, hmean, mul_one]
        have hexp_all := (kuramotoOrderParam_eq_one_iff_exp_eq hM (twistedState M p)).mp
          (kuramotoOrderParam_twistedState_of_dvd hM hp)
        have hexp_i : Complex.exp (Complex.I * (twistedState M p i : ℂ)) = 1 := by
          have h0 : twistedState M p ⟨0, hM⟩ = 0 := by simp
          simpa [h0] using hexp_all i ⟨0, hM⟩
        have hneg_i : Complex.exp (-Complex.I * (twistedState M p i : ℂ)) = 1 := by
          rw [neg_mul, Complex.exp_neg, hexp_i, inv_one]
        rw [hsum_one, hneg_i, one_mul, Complex.natCast_im]
    · rw [sum_exp_twistedState_of_not_dvd hp, mul_zero, Complex.zero_im]
  rw [hsin_sum, mul_zero]

/-! ### Non-degenerate 3-layer multilayer Kuramoto witness -/

/-- Intended-domain witness on a $3$-layer, $4$-nodes-per-layer ($12$-oscillator) Kuramoto network
with three pairwise-distinct intra-layer topologies (a $4$-cycle ring, a non-row-regular star
$K_{1,3}$, and a weighted complete graph $K_4$) and strictly positive row-regular inter-layer
blocks: both the co-rotating synchronized trajectory (order parameter $1$) and the co-rotating
$p = 1$ twisted-state trajectory (order parameter $0$) broadcast to genuine solutions of the
flattened $12$-oscillator multilayer Kuramoto ODE. -/
theorem exists_threeLayer_multilayer_kuramoto_broadcast_witness (ω : ℝ) :
    ∃ (B : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
      (Ā : Matrix (Fin 3) (Fin 3) ℝ)
      (θSync θTwist : ℝ → Fin 3 → ℝ),
      B 0 0 ≠ B 1 1 ∧ B 1 1 ≠ B 2 2 ∧ B 0 0 ≠ B 2 2 ∧
      (¬ ∃ r : ℝ, IsRowRegularWith (B 1 1) r) ∧
      (∀ l k : Fin 3, l ≠ k →
        (∀ i j : Fin 4, 0 < B l k i j) ∧ IsRowRegularWith (B l k) (Ā l k)) ∧
      IsHomKuramotoSol ω
        ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv)
        (fun t ↦ broadcastFinMul (N := 4) (θSync t)) ∧
      IsHomKuramotoSol ω
        ((multilayerMatrix B).reindex finProdFinEquiv finProdFinEquiv)
        (fun t ↦ broadcastFinMul (N := 4) (θTwist t)) ∧
      (∀ t : ℝ, kuramotoOrderParam (3 * 4) (broadcastFinMul (N := 4) (θSync t)) = 1) ∧
      (∀ t : ℝ, kuramotoOrderParam (3 * 4) (broadcastFinMul (N := 4) (θTwist t)) = 0) := by
  let cycle4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if (i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1 then 1 else 0
  let star4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0
  let complete4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if i = j then 0 else 2
  let intra : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := ![cycle4, star4, complete4]
  let inter : Matrix (Fin 4) (Fin 4) ℝ := (1 / 4 : ℝ) • Matrix.of fun _ _ ↦ (1 : ℝ)
  let B : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun l k ↦ if l = k then intra l else inter
  let Ā : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun l k ↦ if l = k then 0 else 1
  let θSync : ℝ → Fin 3 → ℝ := fun t _ ↦ 0 + ω * t
  let θTwist : ℝ → Fin 3 → ℝ := fun t l ↦ twistedState 3 1 l + ω * t
  have hrow : ∀ l k : Fin 3, l ≠ k → IsRowRegularWith (B l k) (Ā l k) := by
    intro l k hlk
    simp only [B, Ā, hlk, ↓reduceIte, Matrix.of_apply]
    have h1 : IsRowRegularWith inter ((Fintype.card (Fin 4) : ℝ) * (1 / 4)) :=
      isRowRegularWith_smul_ones (1 / 4 : ℝ)
    simpa [Fintype.card_fin] using h1
  have hSyncRed : IsHomKuramotoSol ω Ā θSync := by
    rw [isHomKuramotoSol_add_mul_iff, isHomKuramotoSol_const_iff_isKuramotoEquilibrium]
    exact isKuramotoEquilibrium_const Ā 0
  have hTwistRed : IsHomKuramotoSol ω Ā θTwist := by
    rw [isHomKuramotoSol_add_mul_iff, isHomKuramotoSol_const_iff_isKuramotoEquilibrium]
    exact isKuramotoEquilibrium_twistedState_of_offDiag_const 1 (r := 1) fun i j hij ↦ by
      simp [Ā, hij]
  refine ⟨B, Ā, θSync, θTwist, ?_, ?_, ?_, ?_, ?_,
    hSyncRed.broadcastFinMul hrow, hTwistRed.broadcastFinMul hrow, ?_, ?_⟩
  · intro h01; have h := congrFun (congrFun h01 0) 2; norm_num [B, intra, cycle4, star4] at h
  · intro h12; have h := congrFun (congrFun h12 0) 1; norm_num [B, intra, star4, complete4] at h
  · intro h02; have h := congrFun (congrFun h02 0) 1; norm_num [B, intra, cycle4, complete4] at h
  · rintro ⟨r, hr⟩
    have h0 := hr.row_sum 0
    have h1 := hr.row_sum 1
    simp only [B, ↓reduceIte, intra, Matrix.cons_val_one, Matrix.cons_val_zero, star4,
      Fin.sum_univ_four, Fin.isValue, Matrix.of_apply] at h0 h1
    norm_num at h0 h1; linarith
  · intro l k hlk; refine ⟨fun i j ↦ ?_, hrow l k hlk⟩; simp [B, hlk, inter]
  · intro t
    rw [kuramotoOrderParam_broadcastFinMul (by decide : 0 < 4)]
    exact kuramotoOrderParam_const (by decide : 0 < 3) (0 + ω * t)
  · intro t
    rw [kuramotoOrderParam_broadcastFinMul (by decide : 0 < 4)]
    simp only [θTwist, kuramotoOrderParam_add_const]
    exact kuramotoOrderParam_twistedState_of_not_dvd (by omega)

end OrderParameter

end Papers.arxiv_2209_05970
