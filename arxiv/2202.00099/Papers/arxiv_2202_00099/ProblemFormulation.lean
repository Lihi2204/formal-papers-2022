module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Sindlev Andersen, Marco Chiarandini,
   and Kristian Debrabant, "A Comparison of Different Approaches to Dynamic Origin-Destination
   Matrix Estimation in Urban Traffic", arXiv:2202.00099 (v2), https://arxiv.org/abs/2202.00099.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Dynamic Origin-Destination Estimation: Problem Formulation

Formalization of the notation, traffic network model, time discretization, matrix vectorization,
bi-level Dynamic Origin-Destination Estimation (DODE) objective function, box and generation
constraints, global-minimum existence, and Root Mean Squared Error (RMSE) bridge from Sections 3,
4, and 5 of Andersen, Chiarandini, and Debrabant, *"A Comparison of Different Approaches to
Dynamic Origin-Destination Matrix Estimation in Urban Traffic"*, `arXiv:2202.00099v2`.

## Main declarations

* **Traffic network and time discretization**: `TrafficDODE.TrafficNetwork`,
  `TrafficDODE.TrafficNetwork.odPairs`, `TrafficDODE.TrafficNetwork.mem_odPairs_iff`,
  `TrafficDODE.TrafficNetwork.fst_ne_snd_of_mem_odPairs`,
  `TrafficDODE.TrafficNetwork.card_odPairs_eq_of_eq`, `TrafficDODE.timeIntervalStart`,
  `TrafficDODE.timeIntervalStart_def`, `TrafficDODE.timeSubinterval`,
  `TrafficDODE.timeSubinterval_def`, `TrafficDODE.pairwise_disjoint_timeSubinterval`,
  `TrafficDODE.iUnion_timeSubinterval_eq_Ico`.
* **Matrix vectorization (column-major vs. row-major)**: `TrafficDODE.colMajorEquiv`,
  `TrafficDODE.colMajorEquiv_apply`, `TrafficDODE.vecColMajor`, `TrafficDODE.vecColMajor_def`,
  `TrafficDODE.vecColMajor_apply`, `TrafficDODE.vecColMajorLinearEquiv`,
  `TrafficDODE.rowMajorEquiv`, `TrafficDODE.rowMajorEquiv_apply`, `TrafficDODE.vecRowMajor`,
  `TrafficDODE.vecRowMajor_def`, `TrafficDODE.vecRowMajor_apply`,
  `TrafficDODE.vecRowMajorLinearEquiv`, `TrafficDODE.l2GridNorm_vecColMajor`,
  `TrafficDODE.l2GridNorm_vecRowMajor`, `TrafficDODE.exists_vecColMajor_ne_vecRowMajor`.
* **Bi-level DODE objective and feasible region**: `TrafficDODE.dtaReal`,
  `TrafficDODE.dtaReal_def`, `TrafficDODE.demandDiscrepancy`,
  `TrafficDODE.demandDiscrepancy_def`, `TrafficDODE.countDiscrepancy`,
  `TrafficDODE.countDiscrepancy_def`, `TrafficDODE.dodeObjective`,
  `TrafficDODE.dodeObjective_def`, `TrafficDODE.demandDiscrepancy_eq_sqrt_div`,
  `TrafficDODE.countDiscrepancy_eq_sqrt_div`, `TrafficDODE.demandDiscrepancy_nonneg`,
  `TrafficDODE.countDiscrepancy_nonneg`, `TrafficDODE.demandDiscrepancy_self`,
  `TrafficDODE.countDiscrepancy_self`, `TrafficDODE.demandDiscrepancy_eq_zero_iff`,
  `TrafficDODE.countDiscrepancy_eq_zero_iff`, `TrafficDODE.dodeObjective_nonneg`,
  `TrafficDODE.dodeObjective_eq_zero_iff`, `TrafficDODE.continuousOn_demandDiscrepancy`,
  `TrafficDODE.continuousOn_dodeObjective`, `TrafficDODE.boxFeasibleSet`,
  `TrafficDODE.mem_boxFeasibleSet_iff`, `TrafficDODE.convex_boxFeasibleSet`,
  `TrafficDODE.isClosed_boxFeasibleSet`, `TrafficDODE.isCompact_boxFeasibleSet`,
  `TrafficDODE.boxFeasibleSet_nonempty_iff`, `TrafficDODE.originOutbound`,
  `TrafficDODE.originOutbound_def`, `TrafficDODE.originOutbound_nonneg`,
  `TrafficDODE.sum_originOutbound_eq_sum`, `TrafficDODE.generationFeasibleSet`,
  `TrafficDODE.mem_generationFeasibleSet_iff`, `TrafficDODE.convex_generationFeasibleSet`,
  `TrafficDODE.isClosed_generationFeasibleSet`, `TrafficDODE.dodeFeasibleSet`,
  `TrafficDODE.mem_dodeFeasibleSet_iff`, `TrafficDODE.convex_dodeFeasibleSet`,
  `TrafficDODE.isCompact_dodeFeasibleSet`,
  `TrafficDODE.exists_isMinOn_dodeObjective_of_continuous`.
* **RMSE bridge and non-vacuity witness**: `TrafficDODE.demandDiscrepancy_eq_rmse_div`,
  `TrafficDODE.countDiscrepancy_eq_rmse_div`, `TrafficDODE.exists_dodeFeasible_min_witness`.

## Source correspondence

`main.tex` (`arXiv:2202.00099v2`):
* Section 3 (Notation and Problem Statement, Eq. (1)): `TrafficNetwork`,
  `TrafficNetwork.odPairs`, `timeIntervalStart`, `timeSubinterval`,
  `pairwise_disjoint_timeSubinterval`, `iUnion_timeSubinterval_eq_Ico`, `colMajorEquiv`,
  `vecColMajor`, `rowMajorEquiv`, `vecRowMajor`, `exists_vecColMajor_ne_vecRowMajor`.
* Section 3, Eqs. (2)–(5): `dtaReal`, `dodeObjective`, `boxFeasibleSet`,
  `convex_boxFeasibleSet`, `isCompact_boxFeasibleSet`, `boxFeasibleSet_nonempty_iff`.
* Section 4 (Solution Approaches), Eqs. (6)–(7): `demandDiscrepancy`, `countDiscrepancy`,
  `demandDiscrepancy_eq_sqrt_div`, `countDiscrepancy_eq_sqrt_div`, `originOutbound`,
  `generationFeasibleSet`, `dodeFeasibleSet`, `convex_dodeFeasibleSet`,
  `isCompact_dodeFeasibleSet`, `exists_isMinOn_dodeObjective_of_continuous`.
* Section 5 (Experimental Setup, Eq. (24), RMSE definition): `demandDiscrepancy_eq_rmse_div`,
  `countDiscrepancy_eq_rmse_div`.

## Formalization notes

* Section 3, Eq. (1) (matrix vectorization display): the prose describes vectorization as
  concatenating
  consecutive rows of a matrix, whereas the displayed formula lists entries in column-major order
  `[a_{11}, ..., a_{p₁ 1}, a_{12}, ..., a_{p₁ 2}, ..., a_{p₁ p₂}]^T`. Both conventions are
  formalized (`vecColMajor` and `vecRowMajor`), and `exists_vecColMajor_ne_vecRowMajor` exhibits a
  concrete `2 × 2` real matrix where the two vectorizations differ. Both induce the same discrete
  $\ell^2$ norm (`l2GridNorm_vecColMajor`, `l2GridNorm_vecRowMajor`).
-/

@[expose] public section

namespace Papers.arxiv_2202_00099.TrafficDODE

section TrafficNetwork

/-- A directed traffic network `G = (N, A)` equipped with origin and destination node subsets,
sensor-equipped arcs, and road attributes (lane count, length in kilometers, and free-flow speed
in kilometers per hour). -/
@[ext]
structure TrafficNetwork (Node Arc : Type*) where
  /-- Source (tail) node of each directed arc. -/
  src : Arc → Node
  /-- Destination (head) node of each directed arc. -/
  dst : Arc → Node
  /-- Finite set `O ⊆ N` of origin nodes. -/
  origins : Finset Node
  /-- Finite set `D ⊆ N` of destination nodes. -/
  destinations : Finset Node
  /-- Finite set `Q ⊆ A` of arcs equipped with traffic count sensors. -/
  sensors : Finset Arc
  /-- Number of lanes on each arc. -/
  lanes : Arc → ℕ
  /-- Length of each arc in kilometers. -/
  lengthKm : Arc → ℝ
  /-- Free-flow speed on each arc in kilometers per hour. -/
  freeFlowSpeedKmh : Arc → ℝ

/-- The finite set `W = { (i, j) ∈ O × D | i ≠ j }` of origin-destination (OD) pairs with distinct
origin and destination nodes. -/
def TrafficNetwork.odPairs {Node Arc : Type*} [DecidableEq Node]
    (G : TrafficNetwork Node Arc) : Finset (Node × Node) :=
  (G.origins ×ˢ G.destinations).filter (fun w ↦ w.1 ≠ w.2)

/-- Membership characterization for `TrafficNetwork.odPairs`. -/
@[simp, grind =]
theorem TrafficNetwork.mem_odPairs_iff {Node Arc : Type*} [DecidableEq Node]
    (G : TrafficNetwork Node Arc) (w : Node × Node) :
    w ∈ G.odPairs ↔ w.1 ∈ G.origins ∧ w.2 ∈ G.destinations ∧ w.1 ≠ w.2 := by
  simp [TrafficNetwork.odPairs, and_assoc]

/-- Every OD pair `(i, j) ∈ G.odPairs` has distinct origin and destination (`i ≠ j`). -/
theorem TrafficNetwork.fst_ne_snd_of_mem_odPairs {Node Arc : Type*} [DecidableEq Node]
    {G : TrafficNetwork Node Arc} {w : Node × Node} (hw : w ∈ G.odPairs) :
    w.1 ≠ w.2 :=
  ((G.mem_odPairs_iff w).mp hw).2.2

/-- When the origin and destination node sets coincide (`G.origins = G.destinations`), the number of
OD pairs equals `|O| * (|O| - 1)`. -/
theorem TrafficNetwork.card_odPairs_eq_of_eq {Node Arc : Type*} [DecidableEq Node]
    {G : TrafficNetwork Node Arc} (h : G.origins = G.destinations) :
    G.odPairs.card = G.origins.card * (G.origins.card - 1) := by
  have hoff : G.odPairs = G.origins.offDiag := by
    ext w
    simp [TrafficNetwork.mem_odPairs_iff, h, Finset.mem_offDiag]
  rw [hoff, Finset.offDiag_card, Nat.mul_sub_one]

/-- Left endpoint `s * (tEnd / nS)` of the `s`-th equal-duration subinterval partitioning
`[0, tEnd)` into `nS` intervals. -/
noncomputable def timeIntervalStart (tEnd : ℝ) (nS : ℕ) (s : Fin nS) : ℝ :=
  (s : ℝ) * (tEnd / nS)

/-- Definitional expansion of `TrafficDODE.timeIntervalStart`. -/
theorem timeIntervalStart_def (tEnd : ℝ) (nS : ℕ) (s : Fin nS) :
    timeIntervalStart tEnd nS s = (s : ℝ) * (tEnd / nS) := rfl

/-- The `s`-th half-open time subinterval `[s * (tEnd / nS), (s + 1) * (tEnd / nS))` in the
uniform discretization of `[0, tEnd)` into `nS` intervals. -/
noncomputable def timeSubinterval (tEnd : ℝ) (nS : ℕ) (s : Fin nS) : Set ℝ :=
  Set.Ico (timeIntervalStart tEnd nS s) (((s : ℕ) + 1 : ℝ) * (tEnd / nS))

/-- Definitional expansion of `TrafficDODE.timeSubinterval`. -/
theorem timeSubinterval_def (tEnd : ℝ) (nS : ℕ) (s : Fin nS) :
    timeSubinterval tEnd nS s =
      Set.Ico (timeIntervalStart tEnd nS s) (((s : ℕ) + 1 : ℝ) * (tEnd / nS)) := rfl

/-- For `0 ≤ tEnd`, distinct subintervals in the uniform time discretization are pairwise
disjoint. -/
theorem pairwise_disjoint_timeSubinterval {tEnd : ℝ} (ht : 0 ≤ tEnd) (nS : ℕ) :
    Pairwise (Function.onFun Disjoint (timeSubinterval tEnd nS)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have hstep : 0 ≤ tEnd / (nS : ℝ) := div_nonneg ht (Nat.cast_nonneg nS)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : ((i : ℕ) + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul : ((i : ℕ) + 1 : ℝ) * (tEnd / nS) ≤ (j : ℝ) * (tEnd / nS) :=
      mul_le_mul_of_nonneg_right hle hstep
    exact not_lt_of_ge (hmul.trans hxj.1) hxi.2
  · have hle : ((j : ℕ) + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hmul : ((j : ℕ) + 1 : ℝ) * (tEnd / nS) ≤ (i : ℝ) * (tEnd / nS) :=
      mul_le_mul_of_nonneg_right hle hstep
    exact not_lt_of_ge (hmul.trans hxi.1) hxj.2

/-- For `0 < nS` and `0 ≤ tEnd`, the union of the `nS` uniform time subintervals equals the entire
analysis period `[0, tEnd)`. -/
theorem iUnion_timeSubinterval_eq_Ico {tEnd : ℝ} {nS : ℕ} (hn : 0 < nS) (ht : 0 ≤ tEnd) :
    ⋃ s : Fin nS, timeSubinterval tEnd nS s = Set.Ico 0 tEnd := by
  have hn_pos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (nS : ℝ) ≠ 0 := hn_pos.ne'
  have hstep : 0 ≤ tEnd / (nS : ℝ) := div_nonneg ht hn_pos.le
  ext x
  simp only [Set.mem_iUnion, timeSubinterval_def, timeIntervalStart_def, Set.mem_Ico]
  constructor
  · rintro ⟨s, hs1, hs2⟩
    refine ⟨(mul_nonneg (Nat.cast_nonneg _) hstep).trans hs1, ?_⟩
    have hle : ((s : ℕ) + 1 : ℝ) ≤ (nS : ℝ) := by exact_mod_cast Nat.succ_le_of_lt s.isLt
    have hmul : ((s : ℕ) + 1 : ℝ) * (tEnd / nS) ≤ tEnd := by
      calc ((s : ℕ) + 1 : ℝ) * (tEnd / nS)
          ≤ (nS : ℝ) * (tEnd / nS) := mul_le_mul_of_nonneg_right hle hstep
        _ = tEnd := mul_div_cancel₀ tEnd hn_ne
    exact hs2.trans_le hmul
  · rintro ⟨hx0, hxt⟩
    have ht_pos : 0 < tEnd := hx0.trans_lt hxt
    have hstep_pos : 0 < tEnd / (nS : ℝ) := div_pos ht_pos hn_pos
    set q : ℝ := x / (tEnd / (nS : ℝ))
    have hq_nonneg : 0 ≤ q := div_nonneg hx0 hstep_pos.le
    have hq_lt : q < (nS : ℝ) := by
      rw [div_lt_iff₀ hstep_pos]
      simpa [mul_div_cancel₀ tEnd hn_ne] using hxt
    set k : ℕ := Nat.floor q
    have hk_le : (k : ℝ) ≤ q := Nat.floor_le hq_nonneg
    have hq_lt_succ : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
    have hk_lt_nat : k < nS := by
      have hk_lt_real : (k : ℝ) < (nS : ℝ) := hk_le.trans_lt hq_lt
      exact_mod_cast hk_lt_real
    refine ⟨⟨k, hk_lt_nat⟩, ?_, ?_⟩
    · exact (le_div_iff₀ hstep_pos).mp hk_le
    · exact (div_lt_iff₀ hstep_pos).mp hq_lt_succ

end TrafficNetwork

section Vectorization

/-- Column-major index bijection `Fin p₁ × Fin p₂ ≃ Fin (p₁ * p₂)` sending `(i, j)` to
`i + p₁ * j`, matching the ordering
`[a_{11}, ..., a_{p₁ 1}, a_{12}, ..., a_{p₁ 2}, ..., a_{p₁ p₂}]`. -/
def colMajorEquiv (p₁ p₂ : ℕ) : Fin p₁ × Fin p₂ ≃ Fin (p₁ * p₂) :=
  (Equiv.prodComm (Fin p₁) (Fin p₂)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm p₂ p₁)))

/-- Evaluation of `colMajorEquiv` on `(i, j)` as a natural-number index `i + p₁ * j`. -/
@[simp, grind =]
theorem colMajorEquiv_apply (p₁ p₂ : ℕ) (i : Fin p₁) (j : Fin p₂) :
    (colMajorEquiv p₁ p₂ (i, j) : ℕ) = (i : ℕ) + p₁ * (j : ℕ) := by
  simp [colMajorEquiv]

/-- Column-major vectorization `vec(A)` of a `p₁ × p₂` real matrix matching the displayed formula
`[a_{11}, ..., a_{p₁ 1}, a_{12}, ..., a_{p₁ 2}, ..., a_{p₁ p₂}]^T`. -/
def vecColMajor {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ) : Fin (p₁ * p₂) → ℝ :=
  fun k ↦ A ((colMajorEquiv p₁ p₂).symm k).1 ((colMajorEquiv p₁ p₂).symm k).2

/-- Definitional expansion of `TrafficDODE.vecColMajor`. -/
theorem vecColMajor_def {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    vecColMajor A =
      fun k ↦ A ((colMajorEquiv p₁ p₂).symm k).1 ((colMajorEquiv p₁ p₂).symm k).2 := rfl

/-- Evaluating `vecColMajor A` at `colMajorEquiv p₁ p₂ (i, j)` recovers the `(i, j)` entry of
`A`. -/
@[simp, grind =]
theorem vecColMajor_apply {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ)
    (i : Fin p₁) (j : Fin p₂) :
    vecColMajor A (colMajorEquiv p₁ p₂ (i, j)) = A i j := by
  simp [vecColMajor_def]

/-- Column-major vectorization as a linear equivalence
`Matrix (Fin p₁) (Fin p₂) ℝ ≃ₗ[ℝ] (Fin (p₁ * p₂) → ℝ)`. -/
def vecColMajorLinearEquiv (p₁ p₂ : ℕ) :
    Matrix (Fin p₁) (Fin p₂) ℝ ≃ₗ[ℝ] (Fin (p₁ * p₂) → ℝ) where
  toFun := vecColMajor
  map_add' A B := by
    ext k
    simp only [vecColMajor_def, Matrix.add_apply, Pi.add_apply]
  map_smul' c A := by
    ext k
    simp only [vecColMajor_def, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
  invFun v := Matrix.of fun i j ↦ v (colMajorEquiv p₁ p₂ (i, j))
  left_inv A := by
    ext i j
    simp only [Matrix.of_apply, vecColMajor_apply]
  right_inv v := by
    ext k
    simp only [vecColMajor_def, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Row-major index bijection `Fin p₁ × Fin p₂ ≃ Fin (p₁ * p₂)` sending `(i, j)` to
`j + p₂ * i`, matching the prose description "concatenate consecutive rows". -/
def rowMajorEquiv (p₁ p₂ : ℕ) : Fin p₁ × Fin p₂ ≃ Fin (p₁ * p₂) :=
  finProdFinEquiv

/-- Evaluation of `rowMajorEquiv` on `(i, j)` as a natural-number index `j + p₂ * i`. -/
@[simp, grind =]
theorem rowMajorEquiv_apply (p₁ p₂ : ℕ) (i : Fin p₁) (j : Fin p₂) :
    (rowMajorEquiv p₁ p₂ (i, j) : ℕ) = (j : ℕ) + p₂ * (i : ℕ) := by
  simp [rowMajorEquiv]

/-- Row-major vectorization of a `p₁ × p₂` real matrix obtained by concatenating consecutive
rows. -/
def vecRowMajor {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ) : Fin (p₁ * p₂) → ℝ :=
  fun k ↦ A ((rowMajorEquiv p₁ p₂).symm k).1 ((rowMajorEquiv p₁ p₂).symm k).2

/-- Definitional expansion of `TrafficDODE.vecRowMajor`. -/
theorem vecRowMajor_def {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    vecRowMajor A =
      fun k ↦ A ((rowMajorEquiv p₁ p₂).symm k).1 ((rowMajorEquiv p₁ p₂).symm k).2 := rfl

/-- Evaluating `vecRowMajor A` at `rowMajorEquiv p₁ p₂ (i, j)` recovers the `(i, j)` entry of
`A`. -/
@[simp, grind =]
theorem vecRowMajor_apply {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ)
    (i : Fin p₁) (j : Fin p₂) :
    vecRowMajor A (rowMajorEquiv p₁ p₂ (i, j)) = A i j := by
  simp [vecRowMajor_def]

/-- Row-major vectorization as a linear equivalence
`Matrix (Fin p₁) (Fin p₂) ℝ ≃ₗ[ℝ] (Fin (p₁ * p₂) → ℝ)`. -/
def vecRowMajorLinearEquiv (p₁ p₂ : ℕ) :
    Matrix (Fin p₁) (Fin p₂) ℝ ≃ₗ[ℝ] (Fin (p₁ * p₂) → ℝ) where
  toFun := vecRowMajor
  map_add' A B := by
    ext k
    simp only [vecRowMajor_def, Matrix.add_apply, Pi.add_apply]
  map_smul' c A := by
    ext k
    simp only [vecRowMajor_def, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
  invFun v := Matrix.of fun i j ↦ v (rowMajorEquiv p₁ p₂ (i, j))
  left_inv A := by
    ext i j
    simp only [Matrix.of_apply, vecRowMajor_apply]
  right_inv v := by
    ext k
    simp only [vecRowMajor_def, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Column-major vectorization preserves the discrete $\ell^2$ (Frobenius) norm. -/
theorem l2GridNorm_vecColMajor {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    NumericalAnalysis.l2GridNorm (vecColMajor A) =
      NumericalAnalysis.l2GridNorm (fun p : Fin p₁ × Fin p₂ ↦ A p.1 p.2) := by
  rw [NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def]
  congr 1
  exact Equiv.sum_comp (colMajorEquiv p₁ p₂).symm (fun p : Fin p₁ × Fin p₂ ↦ (A p.1 p.2) ^ 2)

/-- Row-major vectorization preserves the discrete $\ell^2$ (Frobenius) norm. -/
theorem l2GridNorm_vecRowMajor {p₁ p₂ : ℕ} (A : Matrix (Fin p₁) (Fin p₂) ℝ) :
    NumericalAnalysis.l2GridNorm (vecRowMajor A) =
      NumericalAnalysis.l2GridNorm (fun p : Fin p₁ × Fin p₂ ↦ A p.1 p.2) := by
  rw [NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def]
  congr 1
  exact Equiv.sum_comp (rowMajorEquiv p₁ p₂).symm (fun p : Fin p₁ × Fin p₂ ↦ (A p.1 p.2) ^ 2)

/-- Counterexample showing that column-major and row-major matrix vectorizations disagree on a
concrete `2 × 2` real matrix with distinct off-diagonal entries. -/
theorem exists_vecColMajor_ne_vecRowMajor :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, vecColMajor A ≠ vecRowMajor A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨A, fun h ↦ ?_⟩
  have h1 := congrFun h (1 : Fin (2 * 2))
  have hcol : colMajorEquiv 2 2 (1, 0) = (1 : Fin (2 * 2)) := by
    apply Fin.ext
    rw [colMajorEquiv_apply]
    rfl
  have hrow : rowMajorEquiv 2 2 (0, 1) = (1 : Fin (2 * 2)) := by
    apply Fin.ext
    rw [rowMajorEquiv_apply]
    rfl
  have hL : vecColMajor A (1 : Fin (2 * 2)) = 0 := by
    rw [← hcol, vecColMajor_apply]
    simp [A]
  have hR : vecRowMajor A (1 : Fin (2 * 2)) = 1 := by
    rw [← hrow, vecRowMajor_apply]
    simp [A]
  linarith

end Vectorization

section ContinuousSumHelper

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x : X ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x : X ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

end ContinuousSumHelper

section DtaMap

/-- Real-valued cast of a discrete Dynamic Traffic Assignment (DTA) map
`Γ : (W × S → ℝ) → (Q × S → ℕ)` producing integer arc counts. -/
def dtaReal {W Q S : Type*} (Γ : (W × S → ℝ) → (Q × S → ℕ)) (x : W × S → ℝ) : Q × S → ℝ :=
  fun qs ↦ (Γ x qs : ℝ)

/-- Definitional expansion of `TrafficDODE.dtaReal`. -/
theorem dtaReal_def {W Q S : Type*} (Γ : (W × S → ℝ) → (Q × S → ℕ)) (x : W × S → ℝ) :
    dtaReal Γ x = fun qs ↦ (Γ x qs : ℝ) := rfl

end DtaMap

section BoxConstraints

variable {W S : Type*}

/-- Box-constrained demand search space `{ x | ∀ ws, xLower ws ≤ x ws ≤ xUpper ws }`. -/
def boxFeasibleSet (xLower xUpper : W × S → ℝ) : Set (W × S → ℝ) :=
  {x | ∀ ws, xLower ws ≤ x ws ∧ x ws ≤ xUpper ws}

/-- Membership characterization for `TrafficDODE.boxFeasibleSet`. -/
@[simp, grind =]
theorem mem_boxFeasibleSet_iff (xLower xUpper x : W × S → ℝ) :
    x ∈ boxFeasibleSet xLower xUpper ↔ ∀ ws, xLower ws ≤ x ws ∧ x ws ≤ xUpper ws :=
  Iff.rfl

private lemma boxFeasibleSet_eq_univ_pi (xLower xUpper : W × S → ℝ) :
    boxFeasibleSet xLower xUpper = Set.univ.pi (fun ws ↦ Set.Icc (xLower ws) (xUpper ws)) := by
  ext x
  simp only [mem_boxFeasibleSet_iff, Set.mem_univ_pi, Set.mem_Icc]

/-- The box-constrained search space is convex. -/
theorem convex_boxFeasibleSet (xLower xUpper : W × S → ℝ) :
    Convex ℝ (boxFeasibleSet xLower xUpper) := by
  rw [boxFeasibleSet_eq_univ_pi]
  exact convex_pi fun ws _ ↦ convex_Icc (xLower ws) (xUpper ws)

/-- The box-constrained search space is closed in the product topology. -/
theorem isClosed_boxFeasibleSet (xLower xUpper : W × S → ℝ) :
    IsClosed (boxFeasibleSet xLower xUpper) := by
  rw [boxFeasibleSet_eq_univ_pi]
  exact isClosed_set_pi fun ws _ ↦ isClosed_Icc

/-- The box-constrained search space is compact in the product topology. -/
theorem isCompact_boxFeasibleSet (xLower xUpper : W × S → ℝ) :
    IsCompact (boxFeasibleSet xLower xUpper) := by
  rw [boxFeasibleSet_eq_univ_pi]
  exact isCompact_univ_pi fun ws ↦ isCompact_Icc

/-- The box-constrained search space is nonempty if and only if `xLower ws ≤ xUpper ws` for every
OD pair and time interval `ws`. -/
theorem boxFeasibleSet_nonempty_iff (xLower xUpper : W × S → ℝ) :
    (boxFeasibleSet xLower xUpper).Nonempty ↔ ∀ ws, xLower ws ≤ xUpper ws := by
  constructor
  · rintro ⟨x, hx⟩ ws
    exact (hx ws).1.trans (hx ws).2
  · intro h
    exact ⟨xLower, fun ws ↦ ⟨le_rfl, h ws⟩⟩

end BoxConstraints

section DodeObjective

variable {W Q S : Type*} [Fintype W] [Fintype Q] [Fintype S]

/-- Relative $\ell^2$ demand discrepancy `f^(1)(x, xSeed)` measuring the normalized Euclidean
deviation of estimated demands `x` from seed demands `xSeed`. -/
noncomputable def demandDiscrepancy (x xSeed : W × S → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error xSeed x

/-- Definitional expansion of `TrafficDODE.demandDiscrepancy`. -/
theorem demandDiscrepancy_def (x xSeed : W × S → ℝ) :
    demandDiscrepancy x xSeed = NumericalAnalysis.relativeL2Error xSeed x := rfl

/-- Relative $\ell^2$ arc-count discrepancy `f^(2)(c, cObs)` measuring the normalized Euclidean
deviation of estimated arc counts `c` from observed arc counts `cObs`. -/
noncomputable def countDiscrepancy (c cObs : Q × S → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error cObs c

/-- Definitional expansion of `TrafficDODE.countDiscrepancy`. -/
theorem countDiscrepancy_def (c cObs : Q × S → ℝ) :
    countDiscrepancy c cObs = NumericalAnalysis.relativeL2Error cObs c := rfl

/-- Bi-level DODE objective function
`F(x) = ω₁ * f^(1)(x, xSeed) + ω₂ * f^(2)(c(x), cObs)`. -/
noncomputable def dodeObjective (ω₁ ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    (c : (W × S → ℝ) → (Q × S → ℝ)) (x : W × S → ℝ) : ℝ :=
  ω₁ * demandDiscrepancy x xSeed + ω₂ * countDiscrepancy (c x) cObs

/-- Definitional expansion of `TrafficDODE.dodeObjective`. -/
theorem dodeObjective_def (ω₁ ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    (c : (W × S → ℝ) → (Q × S → ℝ)) (x : W × S → ℝ) :
    dodeObjective ω₁ ω₂ xSeed cObs c x =
      ω₁ * demandDiscrepancy x xSeed + ω₂ * countDiscrepancy (c x) cObs := rfl

/-- Exact square-root ratio formula for `demandDiscrepancy` matching the normalized $\ell^2$
demand term in the DODE objective. -/
theorem demandDiscrepancy_eq_sqrt_div (x xSeed : W × S → ℝ) :
    demandDiscrepancy x xSeed =
      Real.sqrt (∑ ws : W × S, (x ws - xSeed ws) ^ 2) /
        Real.sqrt (∑ ws : W × S, (xSeed ws) ^ 2) := by
  rw [demandDiscrepancy_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def]
  congr 2
  exact Finset.sum_congr rfl fun ws _ ↦ by simp only [Pi.sub_apply]; ring

/-- Exact square-root ratio formula for `countDiscrepancy` matching the normalized $\ell^2$
arc-count term in the DODE objective. -/
theorem countDiscrepancy_eq_sqrt_div (c cObs : Q × S → ℝ) :
    countDiscrepancy c cObs =
      Real.sqrt (∑ qs : Q × S, (c qs - cObs qs) ^ 2) /
        Real.sqrt (∑ qs : Q × S, (cObs qs) ^ 2) := by
  rw [countDiscrepancy_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def]
  congr 2
  exact Finset.sum_congr rfl fun qs _ ↦ by simp only [Pi.sub_apply]; ring

/-- The demand discrepancy is always nonnegative. -/
theorem demandDiscrepancy_nonneg (x xSeed : W × S → ℝ) :
    0 ≤ demandDiscrepancy x xSeed :=
  NumericalAnalysis.relativeL2Error_nonneg xSeed x

/-- The arc-count discrepancy is always nonnegative. -/
theorem countDiscrepancy_nonneg (c cObs : Q × S → ℝ) :
    0 ≤ countDiscrepancy c cObs :=
  NumericalAnalysis.relativeL2Error_nonneg cObs c

/-- Evaluating `demandDiscrepancy` at the seed demand itself gives `0`. -/
@[simp, grind =]
theorem demandDiscrepancy_self (xSeed : W × S → ℝ) :
    demandDiscrepancy xSeed xSeed = 0 :=
  NumericalAnalysis.relativeL2Error_self xSeed

/-- Evaluating `countDiscrepancy` at the observed arc counts itself gives `0`. -/
@[simp, grind =]
theorem countDiscrepancy_self (cObs : Q × S → ℝ) :
    countDiscrepancy cObs cObs = 0 :=
  NumericalAnalysis.relativeL2Error_self cObs

/-- For a nonzero seed demand vector (`xSeed ≠ 0`), `demandDiscrepancy x xSeed = 0` if and only
if `x = xSeed`. -/
theorem demandDiscrepancy_eq_zero_iff {x xSeed : W × S → ℝ} (hx : xSeed ≠ 0) :
    demandDiscrepancy x xSeed = 0 ↔ x = xSeed :=
  NumericalAnalysis.relativeL2Error_eq_zero_iff hx

/-- For a nonzero observed arc-count vector (`cObs ≠ 0`), `countDiscrepancy c cObs = 0` if and
only if `c = cObs`. -/
theorem countDiscrepancy_eq_zero_iff {c cObs : Q × S → ℝ} (hc : cObs ≠ 0) :
    countDiscrepancy c cObs = 0 ↔ c = cObs :=
  NumericalAnalysis.relativeL2Error_eq_zero_iff hc

/-- Nonnegativity of `dodeObjective` whenever both objective weights are nonnegative. -/
theorem dodeObjective_nonneg {ω₁ ω₂ : ℝ} (h₁ : 0 ≤ ω₁) (h₂ : 0 ≤ ω₂)
    (xSeed : W × S → ℝ) (cObs : Q × S → ℝ) (c : (W × S → ℝ) → (Q × S → ℝ))
    (x : W × S → ℝ) :
    0 ≤ dodeObjective ω₁ ω₂ xSeed cObs c x :=
  add_nonneg
    (mul_nonneg h₁ (demandDiscrepancy_nonneg x xSeed))
    (mul_nonneg h₂ (countDiscrepancy_nonneg (c x) cObs))

/-- When both weights are strictly positive and both reference profiles are nonzero, the DODE
objective vanishes at `x` if and only if `x = xSeed` and `c x = cObs`. -/
theorem dodeObjective_eq_zero_iff {ω₁ ω₂ : ℝ} (h₁ : 0 < ω₁) (h₂ : 0 < ω₂)
    {xSeed : W × S → ℝ} (hx : xSeed ≠ 0) {cObs : Q × S → ℝ} (hc : cObs ≠ 0)
    (c : (W × S → ℝ) → (Q × S → ℝ)) (x : W × S → ℝ) :
    dodeObjective ω₁ ω₂ xSeed cObs c x = 0 ↔ x = xSeed ∧ c x = cObs := by
  rw [dodeObjective_def,
    add_eq_zero_iff_of_nonneg
      (mul_nonneg h₁.le (demandDiscrepancy_nonneg x xSeed))
      (mul_nonneg h₂.le (countDiscrepancy_nonneg (c x) cObs)),
    mul_eq_zero, mul_eq_zero, or_iff_right h₁.ne', or_iff_right h₂.ne',
    demandDiscrepancy_eq_zero_iff hx, countDiscrepancy_eq_zero_iff hc]

private lemma continuous_relativeL2Error_right {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Continuous (fun v : ι → ℝ ↦ NumericalAnalysis.relativeL2Error u v) := by
  have hfun : (fun v : ι → ℝ ↦ NumericalAnalysis.relativeL2Error u v) =
      fun v ↦ Real.sqrt (∑ i : ι, (u i - v i) ^ 2) / NumericalAnalysis.l2GridNorm u := by
    ext v
    rw [NumericalAnalysis.relativeL2Error_def, NumericalAnalysis.l2GridNorm_def]
    rfl
  rw [hfun]
  refine Continuous.div_const ?_ _
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finset_sum_real Finset.univ fun i _ ↦ ?_
  exact (continuous_const.sub (continuous_apply i)).pow 2

/-- Continuity of `demandDiscrepancy · xSeed` on any subset `s` of the demand space. -/
theorem continuousOn_demandDiscrepancy (xSeed : W × S → ℝ) (s : Set (W × S → ℝ)) :
    ContinuousOn (fun x ↦ demandDiscrepancy x xSeed) s :=
  (continuous_relativeL2Error_right xSeed).continuousOn

/-- Continuity of `dodeObjective` on a set `s` whenever the assignment map `c` is continuous on
`s`. -/
theorem continuousOn_dodeObjective (ω₁ ω₂ : ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    {c : (W × S → ℝ) → (Q × S → ℝ)} {s : Set (W × S → ℝ)} (hc : ContinuousOn c s) :
    ContinuousOn (dodeObjective ω₁ ω₂ xSeed cObs c) s := by
  have h1 : ContinuousOn (fun x ↦ ω₁ * demandDiscrepancy x xSeed) s :=
    continuousOn_const.mul (continuousOn_demandDiscrepancy xSeed s)
  have h2 : ContinuousOn (fun x ↦ ω₂ * countDiscrepancy (c x) cObs) s :=
    continuousOn_const.mul ((continuous_relativeL2Error_right cObs).comp_continuousOn hc)
  exact h1.add h2

/-- Exact bridge between `demandDiscrepancy` and `NumericalAnalysis.rootMeanSquareError`:
on nonempty OD-pair and time-interval sets, the normalized $\ell^2$ demand discrepancy equals
`RMSE(x, xSeed) / RMSE(xSeed, 0)`. -/
theorem demandDiscrepancy_eq_rmse_div [Nonempty W] [Nonempty S] (x xSeed : W × S → ℝ) :
    demandDiscrepancy x xSeed =
      NumericalAnalysis.rootMeanSquareError x xSeed /
        NumericalAnalysis.rootMeanSquareError xSeed 0 := by
  rw [demandDiscrepancy_def]
  exact NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div xSeed x

/-- Exact bridge between `countDiscrepancy` and `NumericalAnalysis.rootMeanSquareError`:
on nonempty sensor and time-interval sets, the normalized $\ell^2$ arc-count discrepancy equals
`RMSE(c, cObs) / RMSE(cObs, 0)`. -/
theorem countDiscrepancy_eq_rmse_div [Nonempty Q] [Nonempty S] (c cObs : Q × S → ℝ) :
    countDiscrepancy c cObs =
      NumericalAnalysis.rootMeanSquareError c cObs /
        NumericalAnalysis.rootMeanSquareError cObs 0 := by
  rw [countDiscrepancy_def]
  exact NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div cObs c

end DodeObjective

section GenerationConstraints

variable {W S O : Type*} [Fintype W] [Fintype S] [DecidableEq O]

/-- Total outbound demand departing from origin `i ∈ O` summed over all OD pairs `w` with
`originOf w = i` and all time intervals `s ∈ S`. -/
def originOutbound (originOf : W → O) (x : W × S → ℝ) (i : O) : ℝ :=
  ∑ w : W with originOf w = i, ∑ s : S, x (w, s)

/-- Definitional expansion of `TrafficDODE.originOutbound`. -/
theorem originOutbound_def (originOf : W → O) (x : W × S → ℝ) (i : O) :
    originOutbound originOf x i = ∑ w : W with originOf w = i, ∑ s : S, x (w, s) := rfl

/-- Total outbound demand from an origin is nonnegative whenever all OD demands are nonnegative. -/
theorem originOutbound_nonneg (originOf : W → O) {x : W × S → ℝ}
    (hx : ∀ ws, 0 ≤ x ws) (i : O) :
    0 ≤ originOutbound originOf x i :=
  Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun s _ ↦ hx (w, s)

/-- Partitioning total network demand by origin: summing `originOutbound` over all origins equals
the sum of `x (w, s)` over all OD pairs and time intervals. -/
theorem sum_originOutbound_eq_sum [Fintype O] (originOf : W → O) (x : W × S → ℝ) :
    ∑ i : O, originOutbound originOf x i = ∑ ws : W × S, x ws := by
  have hfib : ∑ i : O, ∑ w : W with originOf w = i, ∑ s : S, x (w, s) =
      ∑ w : W, ∑ s : S, x (w, s) :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := originOf) (fun _ _ ↦ Finset.mem_univ _) (fun w ↦ ∑ s : S, x (w, s))
  calc ∑ i : O, originOutbound originOf x i
      = ∑ w : W, ∑ s : S, x (w, s) := by simpa [originOutbound_def] using hfib
    _ = ∑ ws : W × S, x ws := (Fintype.sum_prod_type' (fun w s ↦ x (w, s))).symm

/-- Generation-constrained feasible set enforcing `originOutbound originOf x i ≤ o i` for every
origin `i ∈ O`. -/
def generationFeasibleSet (originOf : W → O) (o : O → ℝ) : Set (W × S → ℝ) :=
  {x | ∀ i, originOutbound originOf x i ≤ o i}

/-- Membership characterization for `TrafficDODE.generationFeasibleSet`. -/
@[simp, grind =]
theorem mem_generationFeasibleSet_iff (originOf : W → O) (o : O → ℝ) (x : W × S → ℝ) :
    x ∈ generationFeasibleSet originOf o ↔ ∀ i, originOutbound originOf x i ≤ o i :=
  Iff.rfl

/-- Full DODE feasible set combining box bounds and origin generation constraints. -/
def dodeFeasibleSet (xLower xUpper : W × S → ℝ) (originOf : W → O) (o : O → ℝ) :
    Set (W × S → ℝ) :=
  boxFeasibleSet xLower xUpper ∩ generationFeasibleSet (S := S) originOf o

/-- Membership characterization for `TrafficDODE.dodeFeasibleSet`. -/
@[simp, grind =]
theorem mem_dodeFeasibleSet_iff (xLower xUpper : W × S → ℝ) (originOf : W → O) (o : O → ℝ)
    (x : W × S → ℝ) :
    x ∈ dodeFeasibleSet xLower xUpper originOf o ↔
      (∀ ws, xLower ws ≤ x ws ∧ x ws ≤ xUpper ws) ∧
        (∀ i, originOutbound originOf x i ≤ o i) :=
  Iff.rfl

/-- The generation-constrained feasible set is convex. -/
theorem convex_generationFeasibleSet (originOf : W → O) (o : O → ℝ) :
    Convex ℝ (generationFeasibleSet (S := S) originOf o) := by
  intro x hx y hy a b ha hb hab i
  have hlin : originOutbound originOf (a • x + b • y) i =
      a * originOutbound originOf x i + b * originOutbound originOf y i := by
    simp only [originOutbound_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]
  calc a * originOutbound originOf x i + b * originOutbound originOf y i
      ≤ a * o i + b * o i := add_le_add
        (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b) * o i := by ring
    _ = o i := by rw [hab, one_mul]

/-- The generation-constrained feasible set is closed in the product topology. -/
theorem isClosed_generationFeasibleSet (originOf : W → O) (o : O → ℝ) :
    IsClosed (generationFeasibleSet (S := S) originOf o) := by
  have heq : generationFeasibleSet (S := S) originOf o =
      ⋂ i : O, {x : W × S → ℝ | originOutbound originOf x i ≤ o i} := by
    ext x
    simp [generationFeasibleSet]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun x : W × S → ℝ ↦ originOutbound originOf x i) := by
    simp only [originOutbound_def]
    refine continuous_finset_sum_real _ fun w _ ↦ ?_
    refine continuous_finset_sum_real _ fun s _ ↦ ?_
    exact continuous_apply (w, s)
  exact isClosed_le hcont continuous_const

/-- The combined DODE feasible set (box and generation constraints) is convex. -/
theorem convex_dodeFeasibleSet (xLower xUpper : W × S → ℝ) (originOf : W → O) (o : O → ℝ) :
    Convex ℝ (dodeFeasibleSet xLower xUpper originOf o) :=
  (convex_boxFeasibleSet xLower xUpper).inter
    (convex_generationFeasibleSet (S := S) originOf o)

/-- The combined DODE feasible set (box and generation constraints) is compact. -/
theorem isCompact_dodeFeasibleSet (xLower xUpper : W × S → ℝ) (originOf : W → O) (o : O → ℝ) :
    IsCompact (dodeFeasibleSet xLower xUpper originOf o) :=
  (isCompact_boxFeasibleSet xLower xUpper).inter_right
    (isClosed_generationFeasibleSet (S := S) originOf o)

/-- Weierstrass global minimum existence for the DODE problem: whenever the combined box and
generation feasible set is nonempty and the DTA map `c` is continuous on it, `dodeObjective`
attains a global minimum on `dodeFeasibleSet`. -/
theorem exists_isMinOn_dodeObjective_of_continuous {Q : Type*} [Fintype Q] (ω₁ ω₂ : ℝ)
    (xSeed : W × S → ℝ) (cObs : Q × S → ℝ) (c : (W × S → ℝ) → (Q × S → ℝ))
    (xLower xUpper : W × S → ℝ) (originOf : W → O) (o : O → ℝ)
    (hne : (dodeFeasibleSet xLower xUpper originOf o).Nonempty)
    (hc : ContinuousOn c (dodeFeasibleSet xLower xUpper originOf o)) :
    ∃ xStar ∈ dodeFeasibleSet xLower xUpper originOf o,
      IsMinOn (dodeObjective ω₁ ω₂ xSeed cObs c)
        (dodeFeasibleSet xLower xUpper originOf o) xStar :=
  (isCompact_dodeFeasibleSet xLower xUpper originOf o).exists_isMinOn hne
    (continuousOn_dodeObjective ω₁ ω₂ xSeed cObs hc)

end GenerationConstraints

section Witness

private def witnessNetwork : TrafficNetwork (Fin 2) (Fin 2) where
  src := fun a ↦ a
  dst := fun a ↦ if a = 0 then 1 else 0
  origins := Finset.univ
  destinations := Finset.univ
  sensors := Finset.univ
  lanes := fun _ ↦ 2
  lengthKm := fun _ ↦ 1.5
  freeFlowSpeedKmh := fun _ ↦ 50

private lemma witnessNetwork_odPairs_card : witnessNetwork.odPairs.card = 2 := by
  rw [witnessNetwork.card_odPairs_eq_of_eq rfl]
  simp [witnessNetwork]

/-- Non-vacuity witness for the DODE problem formulation on a concrete 2-node, 2-arc, 2-interval
traffic network with strictly positive lower/upper demand bounds, positive seed demands, positive
observed arc counts, positive origin generation caps, and a nonzero continuous linear assignment
map, exhibiting an attained global minimum on `dodeFeasibleSet`. -/
theorem exists_dodeFeasible_min_witness :
    ∃ (G : TrafficNetwork (Fin 2) (Fin 2))
      (xLower xUpper xSeed : {w // w ∈ G.odPairs} × Fin 2 → ℝ)
      (cObs : {q // q ∈ G.sensors} × Fin 2 → ℝ)
      (c : ({w // w ∈ G.odPairs} × Fin 2 → ℝ) → ({q // q ∈ G.sensors} × Fin 2 → ℝ))
      (o : Fin 2 → ℝ),
      G.odPairs.card = 2 ∧
      (∀ ws, 0 < xLower ws ∧ xLower ws < xUpper ws) ∧
      (∀ ws, 0 < xSeed ws) ∧
      (∀ qs, 0 < cObs qs) ∧
      (∀ i, 0 < o i) ∧
      (∃ x, c x ≠ 0) ∧
      ∃ xStar ∈ dodeFeasibleSet xLower xUpper (fun w ↦ w.1.1) o,
        IsMinOn (dodeObjective (1 / 2) (1 / 2) xSeed cObs c)
          (dodeFeasibleSet xLower xUpper (fun w ↦ w.1.1) o) xStar := by
  let xLower : {w // w ∈ witnessNetwork.odPairs} × Fin 2 → ℝ := fun _ ↦ 1
  let xUpper : {w // w ∈ witnessNetwork.odPairs} × Fin 2 → ℝ := fun _ ↦ 4
  let xSeed : {w // w ∈ witnessNetwork.odPairs} × Fin 2 → ℝ := fun _ ↦ 2
  let cObs : {q // q ∈ witnessNetwork.sensors} × Fin 2 → ℝ := fun _ ↦ 2
  let c : ({w // w ∈ witnessNetwork.odPairs} × Fin 2 → ℝ) →
      ({q // q ∈ witnessNetwork.sensors} × Fin 2 → ℝ) :=
    fun x qs ↦ ∑ w : {w // w ∈ witnessNetwork.odPairs} with w.1.1 = qs.1.1, x (w, qs.2)
  let o : Fin 2 → ℝ := fun _ ↦ 10
  have hlower_mem : xLower ∈ dodeFeasibleSet xLower xUpper (fun w ↦ w.1.1) o := by
    refine ⟨fun _ ↦ ⟨le_rfl, by norm_num [xLower, xUpper]⟩, fun i ↦ ?_⟩
    rw [originOutbound_def]
    have hcard_le : (Finset.univ.filter
        (fun w : {w // w ∈ witnessNetwork.odPairs} ↦ w.1.1 = i)).card ≤ 2 := by
      calc (Finset.univ.filter
            (fun w : {w // w ∈ witnessNetwork.odPairs} ↦ w.1.1 = i)).card
          ≤ (Finset.univ : Finset {w // w ∈ witnessNetwork.odPairs}).card :=
            Finset.card_filter_le _ _
        _ = witnessNetwork.odPairs.card := by simp
        _ = 2 := witnessNetwork_odPairs_card
    have hsum_eq : ∑ w : {w // w ∈ witnessNetwork.odPairs} with w.1.1 = i,
        ∑ _s : Fin 2, (1 : ℝ) =
        ((Finset.univ.filter
          (fun w : {w // w ∈ witnessNetwork.odPairs} ↦ w.1.1 = i)).card : ℝ) * 2 := by
      simp
    dsimp only [xLower, o]
    rw [hsum_eq]
    have hcard_real : ((Finset.univ.filter
        (fun w : {w // w ∈ witnessNetwork.odPairs} ↦ w.1.1 = i)).card : ℝ) ≤ 2 := by
      exact_mod_cast hcard_le
    linarith
  have hc_cont : Continuous c := by
    refine continuous_pi fun qs ↦ ?_
    refine continuous_finset_sum_real _ fun w _ ↦ ?_
    exact continuous_apply (w, qs.2)
  have hc_ne : c xLower ≠ 0 := by
    intro h0
    have hmem01 : ((0 : Fin 2), (1 : Fin 2)) ∈ witnessNetwork.odPairs := by
      simp [witnessNetwork]
    have hq0 : (0 : Fin 2) ∈ witnessNetwork.sensors := Finset.mem_univ 0
    have heval := congrFun h0 (⟨0, hq0⟩, 0)
    have hpos : 0 < c xLower (⟨0, hq0⟩, 0) := by
      dsimp only [c, xLower]
      refine Finset.sum_pos' (fun _ _ ↦ by norm_num) ?_
      refine ⟨⟨(0, 1), hmem01⟩, ?_, by norm_num⟩
      simp
    simp only [Pi.zero_apply] at heval
    linarith
  obtain ⟨xStar, hxStar, hmin⟩ :=
    exists_isMinOn_dodeObjective_of_continuous (1 / 2) (1 / 2) xSeed cObs c xLower xUpper
      (fun w ↦ w.1.1) o ⟨xLower, hlower_mem⟩ hc_cont.continuousOn
  exact ⟨witnessNetwork, xLower, xUpper, xSeed, cObs, c, o,
    witnessNetwork_odPairs_card,
    fun _ ↦ ⟨by norm_num [xLower], by norm_num [xLower, xUpper]⟩,
    fun _ ↦ by norm_num [xSeed],
    fun _ ↦ by norm_num [cObs],
    fun _ ↦ by norm_num [o],
    ⟨xLower, hc_ne⟩,
    ⟨xStar, hxStar, hmin⟩⟩

end Witness

end Papers.arxiv_2202_00099.TrafficDODE
