module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "On the gain of entrainment in
the n-dimensional ribosome flow model", arXiv:2210.10404, https://arxiv.org/abs/2210.10404
(J. R. Soc. Interface 20 (2023), DOI: 10.1098/rsif.2022.0763). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage

import Mathlib.Topology.Algebra.Order.Floor

/-!
# The $n$-Dimensional Ribosome Flow Model: Vector Field, Clamping, and Equilibrium

This module defines the $n$-dimensional Ribosome Flow Model (RFM) on `EuclideanSpace ℝ (Fin n)`
and establishes its basic analytical and steady-state properties:

1. **Open unit cube and extended state**: `Papers.«arxiv-2210.10404».rfmOpenCube` models the
   interior $(0, 1)^n$ of the
   closed hypercube `ODE.boxCube (Fin n) 0 1`, and `Papers.«arxiv-2210.10404».rfmExtState` appends
   the boundary
   conventions $x_0 = 1$ and $x_j = 0$ for $j > n$ around the $n$ site densities $x_1, \dots, x_n$.
2. **Link flows, vector field, and clamped extension**: `Papers.«arxiv-2210.10404».rfmFlowTerm`
   models the link flow
   $u_i x_i (1 - x_{i+1})$ for $i \in \{0, \dots, n\}$, `Papers.«arxiv-2210.10404».rfmField` defines
   the $n$-dimensional
   RFM right-hand side (together with its explicit $n = 1$ and $n = 3$ forms, telescoping sum, and
   inward-pointing boundary signs on `[0, 1]^n`), and `Papers.«arxiv-2210.10404».rfmClampedField`
   composes `Papers.«arxiv-2210.10404».rfmField`
   with `ODE.clampCube` to obtain a globally spatially Lipschitz, jointly continuous, $T$-periodic
   vector field. We also prove uniform positive lower/upper bounds for continuous positive
   $T$-periodic rates and strict positivity of their period averages.
3. **Constant-rate equilibrium**: `Papers.«arxiv-2210.10404».IsRFMEquilibrium` characterizes
   interior steady states in
   $(0, 1)^n$ where all link flows are equal. For every $n \ge 1$ and strictly positive constant
   transition rates $\bar{u}_0, \dots, \bar{u}_n > 0$,
   `Papers.«arxiv-2210.10404».existsUnique_isRFMEquilibrium` proves
   existence and uniqueness of the equilibrium via backward recursion and the intermediate value
   theorem, exported through `Papers.«arxiv-2210.10404».rfmEquilibrium` and specialized to $n = 1$.

## Main declarations

- `Papers.«arxiv-2210.10404».rfmOpenCube`, `Papers.«arxiv-2210.10404».rfmOpenCube_subset_boxCube`,
  `Papers.«arxiv-2210.10404».convex_rfmOpenCube`,
  `Papers.«arxiv-2210.10404».isOpen_rfmOpenCube`: the open unit cube $(0, 1)^n \subset
  \mathbb{R}^n$.
- `Papers.«arxiv-2210.10404».rfmExtState`, `Papers.«arxiv-2210.10404».rfmExtState_zero`,
  `Papers.«arxiv-2210.10404».rfmExtState_succ_of_lt`,
  `Papers.«arxiv-2210.10404».rfmExtState_succ_fin`, `Papers.«arxiv-2210.10404».rfmExtState_of_gt`,
  `Papers.«arxiv-2210.10404».rfmExtState_succ_last`,
  `Papers.«arxiv-2210.10404».rfmExtState_mem_Icc_of_mem_boxCube`,
  `Papers.«arxiv-2210.10404».rfmExtState_pos_of_mem_openCube`,
  `Papers.«arxiv-2210.10404».rfmExtState_lt_one_of_mem_openCube`,
  `Papers.«arxiv-2210.10404».rfmExtState_last_of_neZero`: boundary-extended
  state coordinates with $x_0 = 1$ and $x_{n+1} = 0$.
- `Papers.«arxiv-2210.10404».rfmFlowTerm`, `Papers.«arxiv-2210.10404».rfmFlowTerm_zero`,
  `Papers.«arxiv-2210.10404».rfmFlowTerm_last`: link flow
  $u_i x_i (1 - x_{i+1})$.
- `Papers.«arxiv-2210.10404».rfmField`, `Papers.«arxiv-2210.10404».rfmField_apply`,
  `Papers.«arxiv-2210.10404».rfmField_dim1`, `Papers.«arxiv-2210.10404».rfmField_dim3`,
  `Papers.«arxiv-2210.10404».sum_rfmField_apply`,
  `Papers.«arxiv-2210.10404».rfmField_apply_nonneg_of_eq_zero`,
  `Papers.«arxiv-2210.10404».rfmField_apply_nonpos_of_eq_one`,
  `Papers.«arxiv-2210.10404».continuous_uncurry_rfmField`: $n$-dimensional RFM
  vector field, explicit low-dimensional formulas, telescoping coordinate sum, and boundary
  inwardness.
- `Papers.«arxiv-2210.10404».rfmClampedField`,
  `Papers.«arxiv-2210.10404».rfmClampedField_eq_rfmField_of_mem_boxCube`,
  `Papers.«arxiv-2210.10404».rfmClampedField_periodic`,
  `Papers.«arxiv-2210.10404».continuous_rfmClampedField_time`,
  `Papers.«arxiv-2210.10404».continuous_uncurry_rfmClampedField`,
  `Papers.«arxiv-2210.10404».lipschitzWith_rfmClampedField`,
  `Papers.«arxiv-2210.10404».exists_lipschitzWith_rfmClampedField_of_periodic`: clamped global RFM
  vector field and its
  periodicity, continuity, and uniform spatial Lipschitz properties.
- `Papers.«arxiv-2210.10404».exists_bounds_periodic_pos`,
  `Papers.«arxiv-2210.10404».periodAverage_pos_of_pos`: uniform positive bounds and
  positive period averages for continuous positive $T$-periodic functions.
- `Papers.«arxiv-2210.10404».IsRFMEquilibrium`,
  `Papers.«arxiv-2210.10404».IsRFMEquilibrium.rfmField_eq_zero`,
  `Papers.«arxiv-2210.10404».IsRFMEquilibrium.rfmFlowTerm_eq_const`,
  `Papers.«arxiv-2210.10404».IsRFMEquilibrium.rfmFlowTerm_eq_last`,
  `Papers.«arxiv-2210.10404».existsUnique_isRFMEquilibrium`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium`,
  `Papers.«arxiv-2210.10404».isRFMEquilibrium_rfmEquilibrium`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium_mem_openCube`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium_pos`, `Papers.«arxiv-2210.10404».rfmEquilibrium_lt_one`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium_flowTerm_eq`,
  `Papers.«arxiv-2210.10404».eq_rfmEquilibrium_of_isRFMEquilibrium`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium_dim1`: existence, uniqueness,
  and properties of the interior constant-rate equilibrium.

## Source correspondence

Source: `arXiv:2210.10404`, Section 2 (Preliminaries):
- `\label{eq:RFM_nd}`: `Papers.«arxiv-2210.10404».rfmExtState`,
  `Papers.«arxiv-2210.10404».rfmFlowTerm`, `Papers.«arxiv-2210.10404».rfmField`.
- `\label{eq:rfm3}`: `Papers.«arxiv-2210.10404».rfmField_dim3`.
- `\label{eq:RFM_nd_eq}`: `Papers.«arxiv-2210.10404».IsRFMEquilibrium`,
  `Papers.«arxiv-2210.10404».existsUnique_isRFMEquilibrium`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium`.
-/

@[expose] public section

open Filter Function Set
open scoped NNReal

namespace Papers.arxiv_2210_10404

open ODE Dynamics

/-! ## Open Unit Cube and Extended State -/

section OpenCubeAndExtState

/-- The open unit cube $(0, 1)^n \subset \mathbb{R}^n$ modeled on `EuclideanSpace ℝ (Fin n)`. -/
def rfmOpenCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ k, 0 < x k ∧ x k < 1}

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmOpenCube`. -/
theorem rfmOpenCube_def (n : ℕ) :
    rfmOpenCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ k, 0 < x k ∧ x k < 1} := rfl

/-- Coordinatewise membership characterization for `Papers.«arxiv-2210.10404».rfmOpenCube n`. -/
@[simp, grind =]
theorem mem_rfmOpenCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rfmOpenCube n ↔ ∀ k, 0 < x k ∧ x k < 1 := Iff.rfl

/-- Every point of `Papers.«arxiv-2210.10404».rfmOpenCube n` belongs to the closed unit cube
`ODE.boxCube (Fin n) 0 1`. -/
theorem rfmOpenCube_subset_boxCube (n : ℕ) :
    rfmOpenCube n ⊆ boxCube (Fin n) 0 1 :=
  fun _ hx k ↦ ⟨(hx k).1.le, (hx k).2.le⟩

/-- The open unit cube `Papers.«arxiv-2210.10404».rfmOpenCube n` is convex. -/
theorem convex_rfmOpenCube (n : ℕ) : Convex ℝ (rfmOpenCube n) :=
  fun _ hx _ hy _ _ ha hb hab k ↦ convex_Ioo (0 : ℝ) 1 (hx k) (hy k) ha hb hab

/-- The open unit cube `Papers.«arxiv-2210.10404».rfmOpenCube n` is open in `EuclideanSpace ℝ (Fin
n)`. -/
theorem isOpen_rfmOpenCube (n : ℕ) : IsOpen (rfmOpenCube n) := by
  have heq : rfmOpenCube n = ⋂ k : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) ⁻¹' Ioo 0 1 := by
    ext x
    simp [mem_rfmOpenCube_iff, mem_Ioo]
  exact heq ▸ isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (EuclideanSpace.proj k).continuous

/-- Extended state coordinates of `x : EuclideanSpace ℝ (Fin n)` with boundary conventions $x_0 =
1$, $x_{m+1} = x(m)$ for $m < n$, and $x_j = 0$ for $j > n$. -/
def rfmExtState {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℕ → ℝ
  | 0 => 1
  | m + 1 => if h : m < n then x ⟨m, h⟩ else 0

/-- The `0`-th extended coordinate equals `1`. -/
@[simp, grind =]
theorem rfmExtState_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    rfmExtState x 0 = 1 := rfl

/-- Defining formula for `Papers.«arxiv-2210.10404».rfmExtState` at a successor index. -/
theorem rfmExtState_succ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    rfmExtState x (m + 1) = if h : m < n then x ⟨m, h⟩ else 0 := rfl

/-- For `m < n`, the `(m + 1)`-th extended coordinate equals `x ⟨m, h⟩`. -/
@[simp, grind =]
theorem rfmExtState_succ_of_lt {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {m : ℕ} (h : m < n) :
    rfmExtState x (m + 1) = x ⟨m, h⟩ := dite_eq_left h

/-- For `k : Fin n`, the `(k.val + 1)`-th extended coordinate equals `x k`. -/
@[grind =]
theorem rfmExtState_succ_fin {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    rfmExtState x (k.val + 1) = x k := dite_eq_left k.isLt

/-- For `n < j`, the `j`-th extended coordinate vanishes. -/
@[simp, grind =]
theorem rfmExtState_of_gt {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {j : ℕ} (h : n < j) :
    rfmExtState x j = 0 := by
  cases j with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ m => exact dite_eq_right (by omega)

/-- The `(n + 1)`-th extended coordinate vanishes. -/
@[grind =]
theorem rfmExtState_succ_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    rfmExtState x (n + 1) = 0 :=
  rfmExtState_of_gt x (Nat.lt_succ_self n)

/-- Every extended coordinate of a point in `ODE.boxCube (Fin n) 0 1` lies in `[0, 1]`. -/
theorem rfmExtState_mem_Icc_of_mem_boxCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boxCube (Fin n) 0 1) (j : ℕ) :
    rfmExtState x j ∈ Icc (0 : ℝ) 1 := by
  cases j with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ m =>
    rw [rfmExtState_succ]
    split_ifs with h
    · exact hx ⟨m, h⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- For a point in `Papers.«arxiv-2210.10404».rfmOpenCube n`, every extended coordinate at index `j
≤ n` is strictly positive. -/
theorem rfmExtState_pos_of_mem_openCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ rfmOpenCube n) {j : ℕ} (hj : j ≤ n) :
    0 < rfmExtState x j := by
  cases j with
  | zero => exact zero_lt_one
  | succ m =>
    have hm : m < n := by omega
    rw [rfmExtState_succ_of_lt x hm]
    exact (hx ⟨m, hm⟩).1

/-- For a point in `Papers.«arxiv-2210.10404».rfmOpenCube n`, every extended coordinate at index `0
< j` is strictly less than `1`. -/
theorem rfmExtState_lt_one_of_mem_openCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ rfmOpenCube n) {j : ℕ} (hj : 0 < j) :
    rfmExtState x j < 1 := by
  cases j with
  | zero => exact absurd hj (lt_irrefl 0)
  | succ m =>
    rw [rfmExtState_succ]
    split_ifs with h
    · exact (hx ⟨m, h⟩).2
    · exact zero_lt_one

/-- When `n ≠ 0`, the `n`-th extended coordinate equals the last site coordinate `x ⟨n - 1, _⟩`. -/
theorem rfmExtState_last_of_neZero {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    rfmExtState x n = x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by
  have hpos : 0 < n := NeZero.pos n
  have hsub : n - 1 < n := Nat.sub_lt hpos one_pos
  have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  exact (congrArg (rfmExtState x) heq).trans (rfmExtState_succ_of_lt x hsub)

private theorem continuous_rfmExtState {n : ℕ} (j : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ rfmExtState x j) := by
  cases j with
  | zero => exact continuous_const
  | succ m =>
    by_cases h : m < n
    · simp only [rfmExtState_succ_of_lt _ h]
      exact (EuclideanSpace.proj (⟨m, h⟩ : Fin n)).continuous
    · have hgt : n < m + 1 := by omega
      simp only [rfmExtState_of_gt _ hgt]
      exact continuous_const

private theorem abs_rfmExtState_sub_le_norm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    |rfmExtState x j - rfmExtState y j| ≤ ‖x - y‖ := by
  cases j with
  | zero =>
    simp only [rfmExtState_zero, sub_self, abs_zero]
    exact norm_nonneg _
  | succ m =>
    by_cases h : m < n
    · rw [rfmExtState_succ_of_lt x h, rfmExtState_succ_of_lt y h]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (x - y) ⟨m, h⟩
    · have hgt : n < m + 1 := by omega
      simp only [rfmExtState_of_gt _ hgt, sub_self, abs_zero]
      exact norm_nonneg _

end OpenCubeAndExtState

/-! ## Link Flows, RFM Vector Field, and Clamped Extension -/

section VectorField

/-- The $i$-th RFM link flow $u_i x_i (1 - x_{i+1})$ for `i : Fin (n + 1)`, using the extended state
conventions $x_0 = 1$ and $x_{n+1} = 0$. -/
def rfmFlowTerm {n : ℕ} (u : Fin (n + 1) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : ℝ :=
  u i * rfmExtState x i.val * (1 - rfmExtState x (i.val + 1))

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmFlowTerm`. -/
theorem rfmFlowTerm_def {n : ℕ} (u : Fin (n + 1) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    rfmFlowTerm u x i = u i * rfmExtState x i.val * (1 - rfmExtState x (i.val + 1)) := rfl

/-- When `n ≠ 0`, the initiation link flow (`i = 0`) equals `u 0 * (1 - x ⟨0, _⟩)`. -/
theorem rfmFlowTerm_zero {n : ℕ} [NeZero n] (u : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rfmFlowTerm u x 0 = u 0 * (1 - x ⟨0, NeZero.pos n⟩) := by
  rw [rfmFlowTerm_def, Fin.val_zero, rfmExtState_zero, mul_one,
    rfmExtState_succ_of_lt x (NeZero.pos n)]

/-- When `n ≠ 0`, the exit link flow (`i = Fin.last n`) equals `u (Fin.last n) * x ⟨n - 1, _⟩`. -/
theorem rfmFlowTerm_last {n : ℕ} [NeZero n] (u : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rfmFlowTerm u x (Fin.last n) =
      u (Fin.last n) * x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by
  rw [rfmFlowTerm_def, Fin.val_last, rfmExtState_last_of_neZero x, rfmExtState_succ_last x,
    sub_zero, mul_one]

/-- Every link flow is nonnegative when `u i ≥ 0` and `x ∈ ODE.boxCube (Fin n) 0 1`. -/
theorem rfmFlowTerm_nonneg_of_mem_boxCube {n : ℕ} {u : Fin (n + 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin (n + 1)}
    (hu : 0 ≤ u i) (hx : x ∈ boxCube (Fin n) 0 1) :
    0 ≤ rfmFlowTerm u x i := by
  rw [rfmFlowTerm_def]
  have h1 := rfmExtState_mem_Icc_of_mem_boxCube hx i.val
  have h2 := rfmExtState_mem_Icc_of_mem_boxCube hx (i.val + 1)
  exact mul_nonneg (mul_nonneg hu h1.1) (sub_nonneg.mpr h2.2)

/-- Every link flow is strictly positive when `u i > 0` and `x ∈
Papers.«arxiv-2210.10404».rfmOpenCube n`. -/
theorem rfmFlowTerm_pos_of_mem_openCube {n : ℕ} {u : Fin (n + 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin (n + 1)}
    (hu : 0 < u i) (hx : x ∈ rfmOpenCube n) :
    0 < rfmFlowTerm u x i := by
  rw [rfmFlowTerm_def]
  have h1 := rfmExtState_pos_of_mem_openCube hx (Nat.le_of_lt_succ i.isLt)
  have h2 := rfmExtState_lt_one_of_mem_openCube hx (Nat.succ_pos i.val)
  exact mul_pos (mul_pos hu h1) (sub_pos.mpr h2)

/-- The $n$-dimensional Ribosome Flow Model vector field $\dot{x}_k = u_{k-1}(t) x_{k-1}(1 - x_k) -
u_k(t) x_k (1 - x_{k+1})$ (indexed by `k : Fin n`) on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rfmField {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦
    rfmFlowTerm (fun i ↦ u i t) x k.castSucc - rfmFlowTerm (fun i ↦ u i t) x k.succ)

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmField`. -/
theorem rfmField_def {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rfmField u t x = WithLp.toLp 2 (fun k : Fin n ↦
      rfmFlowTerm (fun i ↦ u i t) x k.castSucc - rfmFlowTerm (fun i ↦ u i t) x k.succ) := rfl

/-- Coordinatewise evaluation formula for `Papers.«arxiv-2210.10404».rfmField`. -/
@[simp, grind =]
theorem rfmField_apply {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    rfmField u t x k =
      rfmFlowTerm (fun i ↦ u i t) x k.castSucc - rfmFlowTerm (fun i ↦ u i t) x k.succ := rfl

/-- Explicit $1$-dimensional RFM right-hand side `u 0 t * (1 - x 0) - u 1 t * x 0`. -/
theorem rfmField_dim1 (u : Fin 2 → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    rfmField u t x 0 = u 0 t * (1 - x 0) - u 1 t * x 0 := by
  rw [rfmField_apply]
  simp only [rfmFlowTerm_def, Fin.castSucc_zero, Fin.val_zero, rfmExtState_zero, mul_one,
    zero_add, rfmExtState_succ_of_lt x (by decide : 0 < 1), Fin.succ_zero_eq_one, Fin.val_one,
    rfmExtState_of_gt x (by decide : 1 < 2), sub_zero]
  rfl

/-- Explicit $3$-dimensional RFM equations matching the $n = 3$ system in the source paper. -/
theorem rfmField_dim3 (u : Fin 4 → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rfmField u t x 0 = u 0 t * (1 - x 0) - u 1 t * x 0 * (1 - x 1) ∧
    rfmField u t x 1 = u 1 t * x 0 * (1 - x 1) - u 2 t * x 1 * (1 - x 2) ∧
    rfmField u t x 2 = u 2 t * x 1 * (1 - x 2) - u 3 t * x 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rfmField_apply]
    simp only [rfmFlowTerm_def, Fin.castSucc_zero, Fin.val_zero, rfmExtState_zero, mul_one,
      zero_add, rfmExtState_succ_of_lt x (by decide : 0 < 3), Fin.succ_zero_eq_one, Fin.val_one,
      rfmExtState_succ_of_lt x (by decide : 1 < 3)]
    rfl
  · rw [rfmField_apply]
    have hc : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
    have hs : (1 : Fin 3).succ = (2 : Fin 4) := rfl
    rw [hc, hs, rfmFlowTerm_def, rfmFlowTerm_def]
    simp only [Fin.val_one, Fin.val_two,
      rfmExtState_succ_of_lt x (by decide : 0 < 3),
      rfmExtState_succ_of_lt x (by decide : 1 < 3),
      rfmExtState_succ_of_lt x (by decide : 2 < 3)]
    rfl
  · rw [rfmField_apply]
    have hc : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
    have hs : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    rw [hc, hs, rfmFlowTerm_def, rfmFlowTerm_def]
    simp only [Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl,
      rfmExtState_succ_of_lt x (by decide : 1 < 3),
      rfmExtState_succ_of_lt x (by decide : 2 < 3),
      rfmExtState_of_gt x (by decide : 3 < 4), sub_zero, mul_one]
    rfl

private theorem fin_sum_castSucc_sub_succ :
    ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
      ∑ k : Fin n, (f k.castSucc - f k.succ) = f 0 - f (Fin.last n)
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_castSucc_sub_succ (fun i : Fin (n + 1) ↦ f i.castSucc)
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have hlast : (Fin.last n).castSucc = (Fin.last n).castSucc := rfl
    have hsucc : ∀ k : Fin n, k.castSucc.succ = k.succ.castSucc := fun _ ↦ rfl
    simp_rw [hsucc]
    rw [ih, h0]
    have hfin : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    rw [hfin]
    ring

/-- The coordinate sum of `Papers.«arxiv-2210.10404».rfmField u t x` telescopes to the initiation
flow minus the exit flow. -/
theorem sum_rfmField_apply {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin n, rfmField u t x k =
      rfmFlowTerm (fun i ↦ u i t) x 0 - rfmFlowTerm (fun i ↦ u i t) x (Fin.last n) := by
  simp only [rfmField_apply]
  exact fin_sum_castSucc_sub_succ (fun i ↦ rfmFlowTerm (fun j ↦ u j t) x i)

/-- Boundary inwardness on the lower faces `x k = 0` of `ODE.boxCube (Fin n) 0 1`: for nonnegative
rates at time `t`, the `k`-th component of `Papers.«arxiv-2210.10404».rfmField u t x` is
nonnegative. -/
theorem rfmField_apply_nonneg_of_eq_zero {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ∀ i, 0 ≤ u i t)
    (hx : x ∈ boxCube (Fin n) 0 1) {k : Fin n} (hk : x k = 0) :
    0 ≤ rfmField u t x k := by
  rw [rfmField_apply]
  have h2 : rfmFlowTerm (fun i ↦ u i t) x k.succ = 0 := by
    rw [rfmFlowTerm_def, Fin.val_succ, rfmExtState_succ_fin, hk, mul_zero, zero_mul]
  rw [h2, sub_zero]
  exact rfmFlowTerm_nonneg_of_mem_boxCube (hu k.castSucc) hx

/-- Boundary inwardness on the upper faces `x k = 1` of `ODE.boxCube (Fin n) 0 1`: for nonnegative
rates at time `t`, the `k`-th component of `Papers.«arxiv-2210.10404».rfmField u t x` is
nonpositive. -/
theorem rfmField_apply_nonpos_of_eq_one {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ∀ i, 0 ≤ u i t)
    (hx : x ∈ boxCube (Fin n) 0 1) {k : Fin n} (hk : x k = 1) :
    rfmField u t x k ≤ 0 := by
  rw [rfmField_apply]
  have h1 : rfmFlowTerm (fun i ↦ u i t) x k.castSucc = 0 := by
    rw [rfmFlowTerm_def, Fin.val_castSucc, rfmExtState_succ_fin, hk, sub_self, mul_zero]
  rw [h1, zero_sub, neg_nonpos]
  exact rfmFlowTerm_nonneg_of_mem_boxCube (hu k.succ) hx

/-- If every transition rate `u i` is continuous, then `Function.uncurry
(Papers.«arxiv-2210.10404».rfmField u)` is jointly continuous on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_uncurry_rfmField {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ}
    (hu_cont : ∀ i, Continuous (u i)) :
    Continuous (uncurry (rfmField u)) := by
  have hflow (i : Fin (n + 1)) :
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        rfmFlowTerm (fun j ↦ u j p.1) p.2 i) := by
    simp only [rfmFlowTerm_def]
    exact (((hu_cont i).comp continuous_fst).mul
      ((continuous_rfmExtState i.val).comp continuous_snd)).mul
      (continuous_const.sub ((continuous_rfmExtState (i.val + 1)).comp continuous_snd))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    (hflow k.castSucc).sub (hflow k.succ))

/-- The globally defined clamped RFM vector field obtained by composing
`Papers.«arxiv-2210.10404».rfmField` with the `1`-Lipschitz retraction `ODE.clampCube` onto `[0,
1]^n`. -/
noncomputable def rfmClampedField {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  rfmField u t (clampCube zero_le_one x)

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmClampedField`. -/
theorem rfmClampedField_def {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rfmClampedField u t x = rfmField u t (clampCube zero_le_one x) := rfl

/-- On the closed unit cube `ODE.boxCube (Fin n) 0 1`, `Papers.«arxiv-2210.10404».rfmClampedField`
agrees with `Papers.«arxiv-2210.10404».rfmField`. -/
theorem rfmClampedField_eq_rfmField_of_mem_boxCube {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxCube (Fin n) 0 1) :
    rfmClampedField u t x = rfmField u t x := by
  rw [rfmClampedField_def, clampCube_eq_self zero_le_one hx]

/-- If every rate `u i` is `T`-periodic, then `Papers.«arxiv-2210.10404».rfmClampedField u` is
`T`-periodic in time. -/
theorem rfmClampedField_periodic {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hu_per : ∀ i, Periodic (u i) T) :
    ∀ t x, rfmClampedField u (t + T) x = rfmClampedField u t x := by
  intro t x
  ext k
  simp only [rfmClampedField_def, rfmField_apply, rfmFlowTerm_def]
  rw [hu_per k.castSucc t, hu_per k.succ t]

/-- If every transition rate `u i` is continuous, then `Function.uncurry
(Papers.«arxiv-2210.10404».rfmClampedField u)` is jointly continuous on `ℝ × EuclideanSpace ℝ (Fin
n)`. -/
theorem continuous_uncurry_rfmClampedField {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ}
    (hu_cont : ∀ i, Continuous (u i)) :
    Continuous (uncurry (rfmClampedField u)) := by
  have hcomp : uncurry (rfmClampedField u) =
      uncurry (rfmField u) ∘ Prod.map id (clampCube zero_le_one) := rfl
  rw [hcomp]
  exact (continuous_uncurry_rfmField hu_cont).comp
    (continuous_id.prodMap (continuous_clampCube zero_le_one))

/-- If every transition rate `u i` is continuous, then `t ↦
Papers.«arxiv-2210.10404».rfmClampedField u t x` is continuous for every state `x`. -/
theorem continuous_rfmClampedField_time {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ}
    (hu_cont : ∀ i, Continuous (u i)) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun t ↦ rfmClampedField u t x) :=
  (continuous_uncurry_rfmClampedField hu_cont).comp (continuous_id.prodMk continuous_const)

private theorem abs_rfmFlowTerm_sub_le {n : ℕ} {u : Fin (n + 1) → ℝ} {M : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hM : 0 ≤ M) (hu : ∀ i, |u i| ≤ M)
    (hx : x ∈ boxCube (Fin n) 0 1) (hy : y ∈ boxCube (Fin n) 0 1) (i : Fin (n + 1)) :
    |rfmFlowTerm u x i - rfmFlowTerm u y i| ≤ 2 * M * ‖x - y‖ := by
  rw [rfmFlowTerm_def, rfmFlowTerm_def]
  set ax := rfmExtState x i.val
  set ay := rfmExtState y i.val
  set bx := 1 - rfmExtState x (i.val + 1)
  set by_ := 1 - rfmExtState y (i.val + 1)
  have hax := rfmExtState_mem_Icc_of_mem_boxCube hx i.val
  have hay := rfmExtState_mem_Icc_of_mem_boxCube hy i.val
  have hbx_raw := rfmExtState_mem_Icc_of_mem_boxCube hx (i.val + 1)
  have hbx_abs : |bx| ≤ 1 := abs_le.mpr ⟨by linarith [hbx_raw.2], by linarith [hbx_raw.1]⟩
  have hay_abs : |ay| ≤ 1 := abs_le.mpr ⟨by linarith [hay.1], hay.2⟩
  have hdiff : u i * ax * bx - u i * ay * by_ =
      u i * ((ax - ay) * bx + ay * (bx - by_)) := by ring
  rw [hdiff, abs_mul]
  have hinner : |(ax - ay) * bx + ay * (bx - by_)| ≤ 2 * ‖x - y‖ := by
    have h1 : |ax - ay| ≤ ‖x - y‖ := abs_rfmExtState_sub_le_norm x y i.val
    have h2 : |bx - by_| ≤ ‖x - y‖ := by
      have hsub : bx - by_ = -(rfmExtState x (i.val + 1) - rfmExtState y (i.val + 1)) := by
        dsimp only [bx, by_]; ring
      rw [hsub, abs_neg]
      exact abs_rfmExtState_sub_le_norm x y (i.val + 1)
    calc |(ax - ay) * bx + ay * (bx - by_)|
      _ ≤ |(ax - ay) * bx| + |ay * (bx - by_)| := abs_add_le _ _
      _ = |ax - ay| * |bx| + |ay| * |bx - by_| := by rw [abs_mul, abs_mul]
      _ ≤ ‖x - y‖ * 1 + 1 * ‖x - y‖ :=
          add_le_add
            (mul_le_mul h1 hbx_abs (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hay_abs h2 (abs_nonneg _) zero_le_one)
      _ = 2 * ‖x - y‖ := by ring
  calc |u i| * |(ax - ay) * bx + ay * (bx - by_)|
    _ ≤ M * (2 * ‖x - y‖) :=
        mul_le_mul (hu i) hinner (abs_nonneg _) hM
    _ = 2 * M * ‖x - y‖ := by ring

/-- If the transition rates are uniformly bounded by `M ≥ 0`, then
`Papers.«arxiv-2210.10404».rfmClampedField u t` is uniformly spatially Lipschitz in `x` across all
`t : ℝ`. -/
theorem lipschitzWith_rfmClampedField {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hu_bdd : ∀ i t, |u i t| ≤ M) :
    ∃ L : ℝ≥0, ∀ t, LipschitzWith L (rfmClampedField u t) := by
  refine ⟨⟨4 * (n : ℝ) * M, by positivity⟩, fun t ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  set xc := clampCube zero_le_one x
  set yc := clampCube zero_le_one y
  have hxc : xc ∈ boxCube (Fin n) 0 1 := clampCube_mem_boxCube zero_le_one x
  have hyc : yc ∈ boxCube (Fin n) 0 1 := clampCube_mem_boxCube zero_le_one y
  have hclamp : ‖xc - yc‖ ≤ ‖x - y‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      (lipschitzWith_one_clampCube (ι := Fin n) zero_le_one).dist_le_mul x y
  have hcoord (k : Fin n) : |(rfmClampedField u t x - rfmClampedField u t y) k| ≤
      4 * M * ‖xc - yc‖ := by
    rw [PiLp.sub_apply, rfmClampedField_def, rfmClampedField_def, rfmField_apply, rfmField_apply]
    have hre :
        (rfmFlowTerm (fun i ↦ u i t) xc k.castSucc - rfmFlowTerm (fun i ↦ u i t) xc k.succ) -
          (rfmFlowTerm (fun i ↦ u i t) yc k.castSucc - rfmFlowTerm (fun i ↦ u i t) yc k.succ) =
        (rfmFlowTerm (fun i ↦ u i t) xc k.castSucc - rfmFlowTerm (fun i ↦ u i t) yc k.castSucc) -
          (rfmFlowTerm (fun i ↦ u i t) xc k.succ - rfmFlowTerm (fun i ↦ u i t) yc k.succ) := by
      ring
    rw [hre]
    have h1 := abs_rfmFlowTerm_sub_le hM (fun i ↦ hu_bdd i t) hxc hyc k.castSucc
    have h2 := abs_rfmFlowTerm_sub_le hM (fun i ↦ hu_bdd i t) hxc hyc k.succ
    calc |(rfmFlowTerm (fun i ↦ u i t) xc k.castSucc - rfmFlowTerm (fun i ↦ u i t) yc k.castSucc) -
            (rfmFlowTerm (fun i ↦ u i t) xc k.succ - rfmFlowTerm (fun i ↦ u i t) yc k.succ)|
      _ ≤ |rfmFlowTerm (fun i ↦ u i t) xc k.castSucc - rfmFlowTerm (fun i ↦ u i t) yc k.castSucc| +
            |rfmFlowTerm (fun i ↦ u i t) xc k.succ - rfmFlowTerm (fun i ↦ u i t) yc k.succ| :=
          abs_sub _ _
      _ ≤ 2 * M * ‖xc - yc‖ + 2 * M * ‖xc - yc‖ := add_le_add h1 h2
      _ = 4 * M * ‖xc - yc‖ := by ring
  have hC_nonneg : 0 ≤ (4 * (n : ℝ) * M) * ‖x - y‖ := by positivity
  change ‖rfmClampedField u t x - rfmClampedField u t y‖ ≤ (4 * (n : ℝ) * M) * ‖x - y‖
  rw [← sq_le_sq₀ (norm_nonneg _) hC_nonneg, EuclideanSpace.real_norm_sq_eq]
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by norm_cast; omega
      nlinarith
  calc ∑ k : Fin n, ((rfmClampedField u t x - rfmClampedField u t y) k) ^ 2
    _ ≤ ∑ _k : Fin n, (4 * M * ‖xc - yc‖) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
    _ = (n : ℝ) * (4 * M * ‖xc - yc‖) ^ 2 := by simp
    _ ≤ (n : ℝ) ^ 2 * (4 * M * ‖x - y‖) ^ 2 := by
        have h1 : (4 * M * ‖xc - yc‖) ^ 2 ≤ (4 * M * ‖x - y‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by gcongr) 2
        exact mul_le_mul hn_sq h1 (sq_nonneg _) (sq_nonneg _)
    _ = (4 * (n : ℝ) * M * ‖x - y‖) ^ 2 := by ring

private theorem periodic_reduce_mem_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ s ∈ Icc (0 : ℝ) T, ∃ k : ℤ, t = s + (k : ℝ) * T := by
  let k : ℤ := ⌊t / T⌋
  refine ⟨t - (k : ℝ) * T, ⟨?_, ?_⟩, k, by ring⟩
  · have h1 : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
    have h2 : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp h1
    linarith
  · have h1 : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have h2 : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h1
    linarith

/-- Continuous `T`-periodic transition rates (`0 < T`) yield a globally uniformly Lipschitz clamped
RFM vector field `Papers.«arxiv-2210.10404».rfmClampedField u`. -/
theorem exists_lipschitzWith_rfmClampedField_of_periodic {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T) :
    ∃ L : ℝ≥0, ∀ t, LipschitzWith L (rfmClampedField u t) := by
  have hbound : ∀ i : Fin (n + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |u i t| ≤ M := fun i ↦ by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (hu_cont i).continuousOn
    refine ⟨max C 0, le_max_right C 0, fun t ↦ ?_⟩
    obtain ⟨s, hs, k, rfl⟩ := periodic_reduce_mem_Icc hT t
    rw [(hu_per i).int_mul k s]
    have hnorm : |u i s| ≤ C := by simpa only [Real.norm_eq_abs] using hC s hs
    exact hnorm.trans (le_max_left C 0)
  choose M hM_nonneg hM_le using hbound
  refine lipschitzWith_rfmClampedField (M := ∑ i : Fin (n + 1), M i)
    (Finset.sum_nonneg fun i _ ↦ hM_nonneg i) fun i t ↦ ?_
  exact (hM_le i t).trans (Finset.single_le_sum (fun j _ ↦ hM_nonneg j) (Finset.mem_univ i))

/-- Continuous, strictly positive, `T`-periodic transition rates (`0 < T`) admit uniform positive
lower and upper bounds across all indices and all times. -/
theorem exists_bounds_periodic_pos {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    ∃ uMin uMax : ℝ, 0 < uMin ∧ 0 < uMax ∧ ∀ i t, uMin ≤ u i t ∧ u i t ≤ uMax := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
  have hmin : ∀ i : Fin (n + 1), ∃ tMin ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, u i tMin ≤ u i t :=
    fun i ↦ isCompact_Icc.exists_isMinOn hne (hu_cont i).continuousOn
  have hmax : ∀ i : Fin (n + 1), ∃ tMax ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, u i t ≤ u i tMax :=
    fun i ↦ isCompact_Icc.exists_isMaxOn hne (hu_cont i).continuousOn
  choose tMin _ htMin using hmin
  choose tMax _ htMax using hmax
  let uMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i (tMin i))
  let uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i (tMax i))
  have huMin_pos : 0 < uMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hu_pos i (tMin i)
  have huMax_pos : 0 < uMax :=
    lt_of_lt_of_le (hu_pos 0 (tMax 0)) (Finset.le_sup' (fun i ↦ u i (tMax i)) (Finset.mem_univ 0))
  refine ⟨uMin, uMax, huMin_pos, huMax_pos, fun i t ↦ ?_⟩
  obtain ⟨s, hs, k, rfl⟩ := periodic_reduce_mem_Icc hT t
  rw [(hu_per i).int_mul k s]
  exact ⟨(Finset.inf'_le (fun j ↦ u j (tMin j)) (Finset.mem_univ i)).trans (htMin i s hs),
    (htMax i s hs).trans (Finset.le_sup' (fun j ↦ u j (tMax j)) (Finset.mem_univ i))⟩

/-- The period average over `[0, T]` (`0 < T`) of a continuous strictly positive function is
strictly positive. -/
theorem periodAverage_pos_of_pos {T : ℝ} {g : ℝ → ℝ} (hT : 0 < T)
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) :
    0 < Dynamics.periodAverage T g := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨tMin, _, htMin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont.continuousOn
  have hle : Dynamics.periodAverage T (fun _ ↦ g tMin) ≤ Dynamics.periodAverage T g :=
    Dynamics.periodAverage_mono hT.le
      (continuous_const.intervalIntegrable 0 T) (hg_cont.intervalIntegrable 0 T)
      fun t ht ↦ htMin ht
  rw [Dynamics.periodAverage_const hT.ne'] at hle
  exact lt_of_lt_of_le (hg_pos tMin) hle

end VectorField

/-! ## Constant-Rate Equilibrium: Existence and Uniqueness -/

section Equilibrium

/-- A state `e : EuclideanSpace ℝ (Fin n)` is a **constant-rate RFM equilibrium** for transition
rates `uBar : Fin (n + 1) → ℝ` if `e ∈ Papers.«arxiv-2210.10404».rfmOpenCube n` and all adjacent
link flows coincide. -/
def IsRFMEquilibrium {n : ℕ} (uBar : Fin (n + 1) → ℝ) (e : EuclideanSpace ℝ (Fin n)) : Prop :=
  e ∈ rfmOpenCube n ∧
    ∀ k : Fin n, rfmFlowTerm uBar e k.castSucc = rfmFlowTerm uBar e k.succ

/-- Defining equality for `Papers.«arxiv-2210.10404».IsRFMEquilibrium`. -/
theorem isRFMEquilibrium_def {n : ℕ} (uBar : Fin (n + 1) → ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    IsRFMEquilibrium uBar e =
      (e ∈ rfmOpenCube n ∧
        ∀ k : Fin n, rfmFlowTerm uBar e k.castSucc = rfmFlowTerm uBar e k.succ) := rfl

/-- Characterization of `Papers.«arxiv-2210.10404».IsRFMEquilibrium`. -/
@[simp, grind =]
theorem isRFMEquilibrium_iff {n : ℕ} {uBar : Fin (n + 1) → ℝ} {e : EuclideanSpace ℝ (Fin n)} :
    IsRFMEquilibrium uBar e ↔
      e ∈ rfmOpenCube n ∧
        ∀ k : Fin n, rfmFlowTerm uBar e k.castSucc = rfmFlowTerm uBar e k.succ := Iff.rfl

/-- At a constant-rate RFM equilibrium, the constant-rate vector field vanishes identically. -/
theorem IsRFMEquilibrium.rfmField_eq_zero {n : ℕ} {uBar : Fin (n + 1) → ℝ}
    {e : EuclideanSpace ℝ (Fin n)} (he : IsRFMEquilibrium uBar e) (t : ℝ) :
    rfmField (fun i _ ↦ uBar i) t e = 0 := by
  ext k
  rw [rfmField_apply, PiLp.zero_apply, sub_eq_zero]
  exact he.2 k

/-- At a constant-rate RFM equilibrium, all link flows `0, ..., n` are equal. -/
theorem IsRFMEquilibrium.rfmFlowTerm_eq_const {n : ℕ} {uBar : Fin (n + 1) → ℝ}
    {e : EuclideanSpace ℝ (Fin n)} (he : IsRFMEquilibrium uBar e) (i j : Fin (n + 1)) :
    rfmFlowTerm uBar e i = rfmFlowTerm uBar e j := by
  have hzero : ∀ (m : ℕ) (hm : m < n + 1),
      rfmFlowTerm uBar e ⟨m, hm⟩ = rfmFlowTerm uBar e 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hk : m < n := by omega
      let k : Fin n := ⟨m, hk⟩
      have hsucc : (⟨m + 1, hm⟩ : Fin (n + 1)) = k.succ := rfl
      have hcast : k.castSucc = ⟨m, by omega⟩ := rfl
      rw [hsucc, ← he.2 k, hcast]
      exact ih (by omega)
  exact (hzero i.val i.isLt).trans (hzero j.val j.isLt).symm

/-- When `n ≠ 0`, every link flow at a constant-rate RFM equilibrium equals the steady-state exit
flow `uBar (Fin.last n) * e ⟨n - 1, _⟩`. -/
theorem IsRFMEquilibrium.rfmFlowTerm_eq_last {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ}
    {e : EuclideanSpace ℝ (Fin n)} (he : IsRFMEquilibrium uBar e) (i : Fin (n + 1)) :
    rfmFlowTerm uBar e i = uBar (Fin.last n) * e ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ :=
  (he.rfmFlowTerm_eq_const i (Fin.last n)).trans (rfmFlowTerm_last uBar e)

/-- Backward recursion computing site densities $e_{n-1-d}$ as functions of the steady-state link
flow $r$. -/
private noncomputable def rfmBackCoord {n : ℕ} (uBar : Fin (n + 1) → ℝ) : ℕ → ℝ → ℝ
  | 0, r => r / uBar (Fin.last n)
  | d + 1, r =>
    if h : d + 1 < n then
      r / (uBar ⟨n - 1 - d, by omega⟩ * (1 - rfmBackCoord uBar d r))
    else
      0

private theorem rfmBackCoord_zero {n : ℕ} (uBar : Fin (n + 1) → ℝ) (r : ℝ) :
    rfmBackCoord uBar 0 r = r / uBar (Fin.last n) := rfl

private theorem rfmBackCoord_succ_of_lt {n : ℕ} (uBar : Fin (n + 1) → ℝ) {d : ℕ}
    (h : d + 1 < n) (r : ℝ) :
    rfmBackCoord uBar (d + 1) r =
      r / (uBar ⟨n - 1 - d, by omega⟩ * (1 - rfmBackCoord uBar d r)) :=
  dite_eq_left h

private theorem rfmBackCoord_props {n : ℕ} {uBar : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < uBar i) :
    ∀ d, d < n → ∃ R > 0,
      (∀ j ≤ d, ContinuousOn (rfmBackCoord uBar j) (Icc 0 R) ∧
        StrictMonoOn (rfmBackCoord uBar j) (Icc 0 R) ∧
        rfmBackCoord uBar j 0 = 0 ∧
        ∀ r ∈ Ico 0 R, rfmBackCoord uBar j r < 1) ∧
      rfmBackCoord uBar d R = 1 := by
  intro d
  induction d with
  | zero =>
    intro _
    let R : ℝ := uBar (Fin.last n)
    have hR : 0 < R := hu (Fin.last n)
    refine ⟨R, hR, fun j hj ↦ ?_, div_self hR.ne'⟩
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    refine ⟨(continuous_id.div_const R).continuousOn,
      fun a _ b _ hab ↦ div_lt_div_of_pos_right hab hR,
      zero_div R,
      fun r hr ↦ (div_lt_one hR).mpr hr.2⟩
  | succ d ih =>
    intro hd1
    obtain ⟨Rd, hRd, hprev, hc_end⟩ := ih (by omega)
    obtain ⟨hcd_cont, hcd_mono, hcd_zero, hcd_lt⟩ := hprev d le_rfl
    let idx : Fin (n + 1) := ⟨n - 1 - d, by omega⟩
    let a : ℝ := uBar idx
    have ha : 0 < a := hu idx
    let g : ℝ → ℝ := fun r ↦ r - a * (1 - rfmBackCoord uBar d r)
    have hg_cont : ContinuousOn g (Icc 0 Rd) :=
      continuousOn_id.sub (continuousOn_const.mul (continuousOn_const.sub hcd_cont))
    have hg_zero : g 0 = -a := by
      dsimp only [g]
      rw [hcd_zero]
      ring
    have hg_Rd : g Rd = Rd := by
      dsimp only [g]
      rw [hc_end]
      ring
    have h0_mem : (0 : ℝ) ∈ Icc (g 0) (g Rd) := ⟨by linarith, by linarith⟩
    obtain ⟨R1, hR1_mem, hgR1⟩ := intermediate_value_Icc hRd.le hg_cont h0_mem
    have hR1_pos : 0 < R1 := by
      refine lt_of_le_of_ne hR1_mem.1 ?_
      intro h0
      rw [← h0, hg_zero] at hgR1
      linarith
    have hR1_lt : R1 < Rd := by
      refine lt_of_le_of_ne hR1_mem.2 ?_
      intro heq
      rw [heq, hg_Rd] at hgR1
      linarith
    have hsub : Icc 0 R1 ⊆ Icc 0 Rd := Icc_subset_Icc_right hR1_lt.le
    have hdenom_pos : ∀ r ∈ Icc 0 R1, 0 < a * (1 - rfmBackCoord uBar d r) := fun r hr ↦
      mul_pos ha (sub_pos.mpr (hcd_lt r ⟨hr.1, lt_of_le_of_lt hr.2 hR1_lt⟩))
    have hc1_eq : ∀ r, rfmBackCoord uBar (d + 1) r = r / (a * (1 - rfmBackCoord uBar d r)) :=
      fun r ↦ rfmBackCoord_succ_of_lt uBar hd1 r
    have hc1_cont : ContinuousOn (rfmBackCoord uBar (d + 1)) (Icc 0 R1) := by
      have hfun : rfmBackCoord uBar (d + 1) = fun r ↦ r / (a * (1 - rfmBackCoord uBar d r)) :=
        funext hc1_eq
      rw [hfun]
      exact continuousOn_id.div
        (continuousOn_const.mul (continuousOn_const.sub (hcd_cont.mono hsub)))
        fun r hr ↦ (hdenom_pos r hr).ne'
    have hc1_mono : StrictMonoOn (rfmBackCoord uBar (d + 1)) (Icc 0 R1) := by
      intro r₁ hr₁ r₂ hr₂ hlt
      rw [hc1_eq r₁, hc1_eq r₂]
      set D₁ := a * (1 - rfmBackCoord uBar d r₁)
      set D₂ := a * (1 - rfmBackCoord uBar d r₂)
      have hD₁ : 0 < D₁ := hdenom_pos r₁ hr₁
      have hD₂ : 0 < D₂ := hdenom_pos r₂ hr₂
      have hcd_lt' : rfmBackCoord uBar d r₁ < rfmBackCoord uBar d r₂ :=
        hcd_mono (hsub hr₁) (hsub hr₂) hlt
      have hD_lt : D₂ < D₁ := by dsimp only [D₁, D₂]; nlinarith
      rw [div_lt_div_iff₀ hD₁ hD₂]
      nlinarith [hr₁.1]
    have hc1_zero : rfmBackCoord uBar (d + 1) 0 = 0 := by
      rw [hc1_eq 0, zero_div]
    have hc1_end : rfmBackCoord uBar (d + 1) R1 = 1 := by
      rw [hc1_eq R1]
      have hR1_eq : R1 = a * (1 - rfmBackCoord uBar d R1) := sub_eq_zero.mp hgR1
      have hden_ne : a * (1 - rfmBackCoord uBar d R1) ≠ 0 :=
        (hdenom_pos R1 ⟨hR1_pos.le, le_rfl⟩).ne'
      rw [← hR1_eq] at hden_ne ⊢
      exact div_self hden_ne
    refine ⟨R1, hR1_pos, fun j hj ↦ ?_, hc1_end⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · refine ⟨hc1_cont, hc1_mono, hc1_zero, fun r hr ↦ ?_⟩
      calc rfmBackCoord uBar (d + 1) r
        _ < rfmBackCoord uBar (d + 1) R1 :=
            hc1_mono ⟨hr.1, hr.2.le⟩ ⟨hR1_pos.le, le_rfl⟩ hr.2
        _ = 1 := hc1_end
    · obtain ⟨hjc, hjm, hj0, hjl⟩ := hprev j (Nat.lt_succ_iff.mp hlt)
      exact ⟨hjc.mono hsub, hjm.mono hsub, hj0, fun r hr ↦ hjl r ⟨hr.1, lt_trans hr.2 hR1_lt⟩⟩

private theorem isRFMEquilibrium_unique_aux {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < uBar i) {e₁ e₂ : EuclideanSpace ℝ (Fin n)}
    (he₁ : IsRFMEquilibrium uBar e₁) (he₂ : IsRFMEquilibrium uBar e₂) :
    e₁ = e₂ := by
  let r₁ := rfmFlowTerm uBar e₁ (Fin.last n)
  let r₂ := rfmFlowTerm uBar e₂ (Fin.last n)
  have hlt_absurd : ∀ {eA eB : EuclideanSpace ℝ (Fin n)},
      IsRFMEquilibrium uBar eA → IsRFMEquilibrium uBar eB →
      rfmFlowTerm uBar eA (Fin.last n) < rfmFlowTerm uBar eB (Fin.last n) → False := by
    intro eA eB heA heB hlt
    have hstep : ∀ d (hd : d < n), eA ⟨n - 1 - d, by omega⟩ < eB ⟨n - 1 - d, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        have hA := rfmFlowTerm_last uBar eA
        have hB := rfmFlowTerm_last uBar eB
        have hu_last := hu (Fin.last n)
        rw [hA, hB] at hlt
        have hidx : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ :=
          by ext; simp
        rw [hidx]
        nlinarith
      | succ d ih =>
        intro hd1
        have hprev := ih (by omega)
        let idx : Fin (n + 1) := ⟨n - 1 - d, by omega⟩
        have hflowA : rfmFlowTerm uBar eA idx = rfmFlowTerm uBar eA (Fin.last n) :=
          heA.rfmFlowTerm_eq_const idx (Fin.last n)
        have hflowB : rfmFlowTerm uBar eB idx = rfmFlowTerm uBar eB (Fin.last n) :=
          heB.rfmFlowTerm_eq_const idx (Fin.last n)
        have hexp : ∀ e : EuclideanSpace ℝ (Fin n),
            rfmFlowTerm uBar e idx =
              uBar idx * e ⟨n - 1 - (d + 1), by omega⟩ * (1 - e ⟨n - 1 - d, by omega⟩) := by
          intro e
          rw [rfmFlowTerm_def]
          have h1 : idx.val = (n - 1 - (d + 1)) + 1 := by dsimp only [idx]; omega
          rw [h1, rfmExtState_succ_of_lt e (by omega)]
          have h2' : (n - 1 - (d + 1)) + 1 + 1 = (n - 1 - d) + 1 := by omega
          rw [h2', rfmExtState_succ_of_lt e (by omega)]
        rw [← hflowA, ← hflowB, hexp eA, hexp eB] at hlt
        have hB_pos : 0 < eB ⟨n - 1 - (d + 1), by omega⟩ := (heB.1 _).1
        have hB_lt1 : eB ⟨n - 1 - d, by omega⟩ < 1 := (heB.1 _).2
        have hu_idx := hu idx
        have h1m_lt : 1 - eB ⟨n - 1 - d, by omega⟩ < 1 - eA ⟨n - 1 - d, by omega⟩ := by linarith
        have h1m_pos : 0 < 1 - eB ⟨n - 1 - d, by omega⟩ := by linarith
        by_contra hle
        push Not at hle
        have hmul1 : uBar idx * eB ⟨n - 1 - (d + 1), by omega⟩ ≤
            uBar idx * eA ⟨n - 1 - (d + 1), by omega⟩ :=
          mul_le_mul_of_nonneg_left hle hu_idx.le
        have hmul2 :
            uBar idx * eB ⟨n - 1 - (d + 1), by omega⟩ * (1 - eB ⟨n - 1 - d, by omega⟩) ≤
            uBar idx * eA ⟨n - 1 - (d + 1), by omega⟩ * (1 - eA ⟨n - 1 - d, by omega⟩) :=
          mul_le_mul hmul1 h1m_lt.le h1m_pos.le (mul_nonneg hu_idx.le (heA.1 _).1.le)
        linarith
    have hpos : 0 < n := NeZero.pos n
    have h0 := hstep (n - 1) (Nat.sub_lt hpos one_pos)
    have hidx0 : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, hpos⟩ := by ext; simp
    rw [hidx0] at h0
    have hfA : rfmFlowTerm uBar eA 0 = rfmFlowTerm uBar eA (Fin.last n) :=
      heA.rfmFlowTerm_eq_const 0 (Fin.last n)
    have hfB : rfmFlowTerm uBar eB 0 = rfmFlowTerm uBar eB (Fin.last n) :=
      heB.rfmFlowTerm_eq_const 0 (Fin.last n)
    rw [← hfA, ← hfB, rfmFlowTerm_zero, rfmFlowTerm_zero] at hlt
    have hu0 := hu 0
    nlinarith
  have hr_eq : r₁ = r₂ := by
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
    · exact absurd hlt (hlt_absurd he₁ he₂)
    · exact heq
    · exact absurd hgt (hlt_absurd he₂ he₁)
  have hcoord_eq : ∀ d (hd : d < n), e₁ ⟨n - 1 - d, by omega⟩ = e₂ ⟨n - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      have hu_last := hu (Fin.last n)
      have hreq : uBar (Fin.last n) * e₁ ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ =
          uBar (Fin.last n) * e₂ ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by
        simpa only [r₁, r₂, rfmFlowTerm_last] using hr_eq
      have hidx : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ :=
        by ext; simp
      rw [hidx]
      exact mul_left_cancel₀ hu_last.ne' hreq
    | succ d ih =>
      intro hd1
      have hprev := ih (by omega)
      let idx : Fin (n + 1) := ⟨n - 1 - d, by omega⟩
      have hflow : rfmFlowTerm uBar e₁ idx = rfmFlowTerm uBar e₂ idx :=
        (he₁.rfmFlowTerm_eq_const idx (Fin.last n)).trans
          (hr_eq.trans (he₂.rfmFlowTerm_eq_const idx (Fin.last n)).symm)
      have hexp : ∀ e : EuclideanSpace ℝ (Fin n),
          rfmFlowTerm uBar e idx =
            uBar idx * e ⟨n - 1 - (d + 1), by omega⟩ * (1 - e ⟨n - 1 - d, by omega⟩) := by
        intro e
        rw [rfmFlowTerm_def]
        have h1 : idx.val = (n - 1 - (d + 1)) + 1 := by dsimp only [idx]; omega
        rw [h1, rfmExtState_succ_of_lt e (by omega)]
        have h2' : (n - 1 - (d + 1)) + 1 + 1 = (n - 1 - d) + 1 := by omega
        rw [h2', rfmExtState_succ_of_lt e (by omega)]
      rw [hexp e₁, hexp e₂, hprev] at hflow
      have hpos : 0 < 1 - e₂ ⟨n - 1 - d, by omega⟩ := sub_pos.mpr (he₂.1 _).2
      have hmul : uBar idx * e₁ ⟨n - 1 - (d + 1), by omega⟩ =
          uBar idx * e₂ ⟨n - 1 - (d + 1), by omega⟩ :=
        mul_right_cancel₀ hpos.ne' hflow
      exact mul_left_cancel₀ (hu idx).ne' hmul
  ext k
  have hk := hcoord_eq (n - 1 - k.val) (by omega)
  have hfin : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := by ext; simp; omega
  rwa [hfin] at hk

/-- **Existence and uniqueness of the constant-rate RFM equilibrium**: for `n ≥ 1` and strictly
positive transition rates `uBar : Fin (n + 1) → ℝ`, there exists a unique equilibrium `e ∈
Papers.«arxiv-2210.10404».rfmOpenCube n` satisfying `Papers.«arxiv-2210.10404».IsRFMEquilibrium uBar
e`. -/
theorem existsUnique_isRFMEquilibrium {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < uBar i) :
    ∃! e : EuclideanSpace ℝ (Fin n), IsRFMEquilibrium uBar e := by
  have hn_pos : 0 < n := NeZero.pos n
  obtain ⟨R, hR, hprops, hc_end⟩ :=
    rfmBackCoord_props hu (n - 1) (Nat.sub_lt hn_pos one_pos)
  obtain ⟨hcn_cont, _, hcn_zero, _⟩ := hprops (n - 1) le_rfl
  let h : ℝ → ℝ := fun r ↦ r + uBar 0 * rfmBackCoord uBar (n - 1) r - uBar 0
  have hh_cont : ContinuousOn h (Icc 0 R) :=
    (continuousOn_id.add (continuousOn_const.mul hcn_cont)).sub continuousOn_const
  have hh_zero : h 0 = -uBar 0 := by
    dsimp only [h]; rw [hcn_zero]; ring
  have hh_R : h R = R := by
    dsimp only [h]; rw [hc_end]; ring
  have h0_mem : (0 : ℝ) ∈ Icc (h 0) (h R) := ⟨by linarith [hu 0], by linarith⟩
  obtain ⟨rStar, hrStar_mem, hhrStar⟩ := intermediate_value_Icc hR.le hh_cont h0_mem
  have hrStar_pos : 0 < rStar := by
    refine lt_of_le_of_ne hrStar_mem.1 ?_
    intro h0
    rw [← h0, hh_zero] at hhrStar
    linarith [hu 0]
  have hrStar_lt : rStar < R := by
    refine lt_of_le_of_ne hrStar_mem.2 ?_
    intro heq
    rw [heq, hh_R] at hhrStar
    linarith
  let e : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun k : Fin n ↦ rfmBackCoord uBar (n - 1 - k.val) rStar)
  have he_open : e ∈ rfmOpenCube n := by
    intro k
    obtain ⟨_, hjm, hj0, hjl⟩ := hprops (n - 1 - k.val) (by omega)
    refine ⟨?_, hjl rStar ⟨hrStar_pos.le, hrStar_lt⟩⟩
    calc (0 : ℝ) = rfmBackCoord uBar (n - 1 - k.val) 0 := hj0.symm
      _ < rfmBackCoord uBar (n - 1 - k.val) rStar :=
          hjm ⟨le_rfl, hR.le⟩ hrStar_mem hrStar_pos
  have he_flow : ∀ i : Fin (n + 1), rfmFlowTerm uBar e i = rStar := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      rw [hi, rfmFlowTerm_zero]
      have hcoord0 : e ⟨0, hn_pos⟩ = rfmBackCoord uBar (n - 1) rStar := by
        change rfmBackCoord uBar (n - 1 - 0) rStar = rfmBackCoord uBar (n - 1) rStar
        simp
      rw [hcoord0]
      dsimp only [h] at hhrStar
      linarith
    · by_cases hin : i.val = n
      · have hi : i = Fin.last n := Fin.ext hin
        rw [hi, rfmFlowTerm_last]
        have hcoordn : e ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩ = rfmBackCoord uBar 0 rStar := by
          change rfmBackCoord uBar (n - 1 - (n - 1)) rStar = rfmBackCoord uBar 0 rStar
          simp
        rw [hcoordn, rfmBackCoord_zero, mul_div_cancel₀ _ (hu (Fin.last n)).ne']
      · have hilt : i.val < n := by omega
        let d : ℕ := n - 1 - i.val
        have hd1 : d + 1 < n := by dsimp only [d]; omega
        rw [rfmFlowTerm_def]
        have hi_eq1 : i.val = (i.val - 1) + 1 := by omega
        have hleft : rfmExtState e i.val = rfmBackCoord uBar (d + 1) rStar := by
          conv_lhs => rw [hi_eq1]
          rw [rfmExtState_succ_of_lt e (by omega)]
          change rfmBackCoord uBar (n - 1 - (i.val - 1)) rStar = rfmBackCoord uBar (d + 1) rStar
          congr 1; dsimp only [d]; omega
        have hright : rfmExtState e (i.val + 1) = rfmBackCoord uBar d rStar :=
          rfmExtState_succ_of_lt e hilt
        rw [hleft, hright, rfmBackCoord_succ_of_lt uBar hd1 rStar]
        have hidx_eq : (⟨n - 1 - d, by omega⟩ : Fin (n + 1)) = i := by
          ext; dsimp only [d]; omega
        rw [hidx_eq]
        obtain ⟨_, _, _, hdl⟩ := hprops d (by omega)
        have h1m_pos : 0 < 1 - rfmBackCoord uBar d rStar :=
          sub_pos.mpr (hdl rStar ⟨hrStar_pos.le, hrStar_lt⟩)
        have hui_ne : uBar i ≠ 0 := (hu i).ne'
        have h1m_ne : 1 - rfmBackCoord uBar d rStar ≠ 0 := h1m_pos.ne'
        field_simp
  refine ⟨e, ⟨he_open, fun k ↦ (he_flow k.castSucc).trans (he_flow k.succ).symm⟩, ?_⟩
  intro e' he'
  exact isRFMEquilibrium_unique_aux hu he'
    ⟨he_open, fun k ↦ (he_flow k.castSucc).trans (he_flow k.succ).symm⟩

/-- The unique interior constant-rate RFM equilibrium for strictly positive transition rates `uBar :
Fin (n + 1) → ℝ` (defaulting to `0` if any rate is nonpositive). -/
noncomputable def rfmEquilibrium {n : ℕ} [NeZero n] (uBar : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if h : ∀ i, 0 < uBar i then (existsUnique_isRFMEquilibrium h).exists.choose else 0

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmEquilibrium`. -/
theorem rfmEquilibrium_def {n : ℕ} [NeZero n] (uBar : Fin (n + 1) → ℝ) :
    rfmEquilibrium uBar =
      if h : ∀ i, 0 < uBar i then (existsUnique_isRFMEquilibrium h).exists.choose else 0 := rfl

/-- For strictly positive transition rates, `Papers.«arxiv-2210.10404».rfmEquilibrium uBar`
satisfies `Papers.«arxiv-2210.10404».IsRFMEquilibrium uBar`. -/
theorem isRFMEquilibrium_rfmEquilibrium {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < uBar i) :
    IsRFMEquilibrium uBar (rfmEquilibrium uBar) := by
  rw [rfmEquilibrium_def, dite_eq_left hu]
  exact (existsUnique_isRFMEquilibrium hu).exists.choose_spec

/-- For strictly positive transition rates, `Papers.«arxiv-2210.10404».rfmEquilibrium uBar` belongs
to `Papers.«arxiv-2210.10404».rfmOpenCube n`. -/
theorem rfmEquilibrium_mem_openCube {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < uBar i) :
    rfmEquilibrium uBar ∈ rfmOpenCube n :=
  (isRFMEquilibrium_rfmEquilibrium hu).1

/-- Every coordinate of `Papers.«arxiv-2210.10404».rfmEquilibrium uBar` is strictly positive for
positive rates. -/
theorem rfmEquilibrium_pos {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < uBar i) (k : Fin n) :
    0 < rfmEquilibrium uBar k :=
  (rfmEquilibrium_mem_openCube hu k).1

/-- Every coordinate of `Papers.«arxiv-2210.10404».rfmEquilibrium uBar` is strictly less than `1`
for positive rates. -/
theorem rfmEquilibrium_lt_one {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < uBar i) (k : Fin n) :
    rfmEquilibrium uBar k < 1 :=
  (rfmEquilibrium_mem_openCube hu k).2

/-- At `Papers.«arxiv-2210.10404».rfmEquilibrium uBar`, all link flows `0, ..., n` are equal. -/
theorem rfmEquilibrium_flowTerm_eq {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < uBar i) (i j : Fin (n + 1)) :
    rfmFlowTerm uBar (rfmEquilibrium uBar) i = rfmFlowTerm uBar (rfmEquilibrium uBar) j :=
  (isRFMEquilibrium_rfmEquilibrium hu).rfmFlowTerm_eq_const i j

/-- Any state satisfying `Papers.«arxiv-2210.10404».IsRFMEquilibrium uBar` (for positive rates)
equals `Papers.«arxiv-2210.10404».rfmEquilibrium uBar`. -/
theorem eq_rfmEquilibrium_of_isRFMEquilibrium {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < uBar i) {e : EuclideanSpace ℝ (Fin n)} (he : IsRFMEquilibrium uBar e) :
    e = rfmEquilibrium uBar :=
  (existsUnique_isRFMEquilibrium hu).unique he (isRFMEquilibrium_rfmEquilibrium hu)

/-- Explicit formula for the $1$-dimensional RFM equilibrium:
`Papers.«arxiv-2210.10404».rfmEquilibrium uBar 0 = uBar 0 / (uBar 0 + uBar 1)`. -/
theorem rfmEquilibrium_dim1 {uBar : Fin 2 → ℝ} (hu : ∀ i, 0 < uBar i) :
    rfmEquilibrium uBar 0 = uBar 0 / (uBar 0 + uBar 1) := by
  have hu0 : 0 < uBar 0 := hu 0
  have hu1 : 0 < uBar 1 := hu 1
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ uBar 0 / (uBar 0 + uBar 1))
  have he : IsRFMEquilibrium uBar e := by
    refine ⟨fun k ↦ ⟨div_pos hu0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
      fun k ↦ ?_⟩
    fin_cases k
    change rfmFlowTerm uBar e 0 = rfmFlowTerm uBar e (Fin.last 1)
    rw [rfmFlowTerm_zero, rfmFlowTerm_last]
    have hsum_ne : uBar 0 + uBar 1 ≠ 0 := by linarith
    change uBar 0 * (1 - uBar 0 / (uBar 0 + uBar 1)) = uBar 1 * (uBar 0 / (uBar 0 + uBar 1))
    field_simp
    ring
  have hEq : e = rfmEquilibrium uBar := eq_rfmEquilibrium_of_isRFMEquilibrium hu he
  rw [← hEq]

end Equilibrium

end Papers.arxiv_2210_10404
