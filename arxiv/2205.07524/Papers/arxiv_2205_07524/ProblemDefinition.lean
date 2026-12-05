module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Kaan Topaloglu, Banu Kabakulak, "A
   Two-Phase Method for Production Planning and Machine Speed Optimization Problem",
   arXiv:2205.07524 (v1), https://arxiv.org/abs/2205.07524. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Problem Definition: Felt Production System, Routing Matrices, and Parameters

This module formalizes Section 2 of Mustafa Kaan Topaloglu and Banu Kabakulak,
*A Two-Phase Method for Production Planning and Machine Speed Optimization Problem*
(`arXiv:2205.07524v1`), including:

* The four felt product types ($\mathbf{I} = \{1, 2, 3, 4\}$: Non-Chemical Cylinder,
  Non-Chemical Plaque, Chemical Cylinder, Chemical Plaque) and three machines
  ($\mathbf{M} = \{1, 2, 3\}$: Production Line 1, Production Line 2, Cutting Machine).
* The $4 \times 3$ binary production route matrix $\mathbf{A}_{im}$ and the $4 \times 3$
  production sequence matrix $\mathbf{P}_i$, together with the terminal machine mapping $m^*(i)$
  identifying the last machine visited by each product $i$.
* The flow-shop structural properties linking $\mathbf{A}$, $\mathbf{P}$, and $m^*$: every
  product starts on Production Line 1 ($m = 1$), visits a subsequence of $(1, 2, 3)$ in strictly
  increasing machine index order, and finishes at $m^*(i)$ with $\mathbf{A}_{i, m^*(i)} = 1$.
* The parameter bundle `LSMSParams T` representing Table 1 of the paper across a planning
  horizon of $T$ periods.

## Main declarations

* `Papers.arxiv_2205_07524.ProductIdx`: index type `Fin 4` of the four felt product types.
* `Papers.arxiv_2205_07524.MachineIdx`: index type `Fin 3` of the three factory machines.
* `Papers.arxiv_2205_07524.routeMatrixNat`, `Papers.arxiv_2205_07524.routeMatrix`: the
  $4 \times 3$ production route matrix $\mathbf{A}_{im}$.
* `Papers.arxiv_2205_07524.sequenceMatrix`: the $4 \times 3$ production sequence matrix
  $\mathbf{P}_i$.
* `Papers.arxiv_2205_07524.lastMachine`: the terminal machine $m^*(i)$ in the production
  sequence of product $i$.
* `Papers.arxiv_2205_07524.LSMSParams`: the parameter structure of the Lot Sizing and
  Machine Speed (LSMS) model over $T$ periods.

## Source correspondence

* Section 2, Figure 1 (, `main.tex:153-169`): three-machine felt flow-shop
  layout (`pl1`, `pl2`, `cm`) and four product types (`nonChemCylinder`, `nonChemPlaque`,
  `chemCylinder`, `chemPlaque`).
* Section 2, Figure 2 (, `main.tex:173-196`): production route matrix
  $\mathbf{A}_{im}$ (`routeMatrix`, `routeMatrixNat`), production sequence matrix $\mathbf{P}_i$
  (`sequenceMatrix`), and terminal machine $m^*$ (`lastMachine`).
* Section 2, Table 1 (, `main.tex:209-227`): problem parameters (`LSMSParams`,
  `totalDemand`, `periodDemand`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07524

/-- Index type for the four felt product types $\mathbf{I} = \{1, 2, 3, 4\}$
(0-indexed in `Fin 4`). -/
abbrev ProductIdx : Type := Fin 4

/-- Index type for the three machines $\mathbf{M} = \{1, 2, 3\}$ (0-indexed in `Fin 3`). -/
abbrev MachineIdx : Type := Fin 3

/-- Product $i = 1$: Non-Chemical Cylinder (processed only on PL1). -/
abbrev nonChemCylinder : ProductIdx := 0

/-- Product $i = 2$: Non-Chemical Plaque (processed on PL1 and CM). -/
abbrev nonChemPlaque : ProductIdx := 1

/-- Product $i = 3$: Chemical Cylinder (processed on PL1 and PL2). -/
abbrev chemCylinder : ProductIdx := 2

/-- Product $i = 4$: Chemical Plaque (processed on PL1, PL2, and CM). -/
abbrev chemPlaque : ProductIdx := 3

/-- Machine $m = 1$: Production Line 1 (PL1: mixing, carding, and needling). -/
abbrev pl1 : MachineIdx := 0

/-- Machine $m = 2$: Production Line 2 (PL2: chemicalization and free conveyor dryer). -/
abbrev pl2 : MachineIdx := 1

/-- Machine $m = 3$: Cutting Machine (CM: cutting felt into plaque shapes). -/
abbrev cm : MachineIdx := 2

lemma nonChemCylinder_def : nonChemCylinder = 0 := rfl

lemma nonChemPlaque_def : nonChemPlaque = 1 := rfl

lemma chemCylinder_def : chemCylinder = 2 := rfl

lemma chemPlaque_def : chemPlaque = 3 := rfl

lemma pl1_def : pl1 = 0 := rfl

lemma pl2_def : pl2 = 1 := rfl

lemma cm_def : cm = 2 := rfl

lemma nonChemCylinder_val : nonChemCylinder.val = 0 := rfl

lemma nonChemPlaque_val : nonChemPlaque.val = 1 := rfl

lemma chemCylinder_val : chemCylinder.val = 2 := rfl

lemma chemPlaque_val : chemPlaque.val = 3 := rfl

lemma pl1_val : pl1.val = 0 := rfl

lemma pl2_val : pl2.val = 1 := rfl

lemma cm_val : cm.val = 2 := rfl

/-- Natural-number valued $4 \times 3$ production route matrix $\mathbf{A}_{im}$, with entry $1$
if product $i$ is processed on machine $m$ and $0$ otherwise:
$$\mathbf{A} = \begin{bmatrix} 1 & 0 & 0 \\ 1 & 0 & 1 \\ 1 & 1 & 0 \\ 1 & 1 & 1 \end{bmatrix}.$$ -/
def routeMatrixNat : Matrix ProductIdx MachineIdx ℕ :=
  Matrix.of fun i m ↦
    match i.val, m.val with
    | 0, 0 => 1
    | 0, _ => 0
    | 1, 0 => 1
    | 1, 2 => 1
    | 1, _ => 0
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, _ => 0
    | 3, _ => 1
    | _, _ => 0

lemma routeMatrixNat_def (i : ProductIdx) (m : MachineIdx) :
    routeMatrixNat i m =
      match i.val, m.val with
      | 0, 0 => 1
      | 0, _ => 0
      | 1, 0 => 1
      | 1, 2 => 1
      | 1, _ => 0
      | 2, 0 => 1
      | 2, 1 => 1
      | 2, _ => 0
      | 3, _ => 1
      | _, _ => 0 := rfl

/-- Real-valued $4 \times 3$ production route matrix $\mathbf{A}_{im}$ cast from
`routeMatrixNat`. -/
def routeMatrix : Matrix ProductIdx MachineIdx ℝ :=
  Matrix.of fun i m ↦ (routeMatrixNat i m : ℝ)

lemma routeMatrix_def (i : ProductIdx) (m : MachineIdx) :
    routeMatrix i m = (routeMatrixNat i m : ℝ) := rfl

@[simp]
lemma routeMatrixNat_nonChemCylinder_pl1 : routeMatrixNat nonChemCylinder pl1 = 1 := rfl

@[simp]
lemma routeMatrixNat_nonChemCylinder_pl2 : routeMatrixNat nonChemCylinder pl2 = 0 := rfl

@[simp]
lemma routeMatrixNat_nonChemCylinder_cm : routeMatrixNat nonChemCylinder cm = 0 := rfl

@[simp]
lemma routeMatrixNat_nonChemPlaque_pl1 : routeMatrixNat nonChemPlaque pl1 = 1 := rfl

@[simp]
lemma routeMatrixNat_nonChemPlaque_pl2 : routeMatrixNat nonChemPlaque pl2 = 0 := rfl

@[simp]
lemma routeMatrixNat_nonChemPlaque_cm : routeMatrixNat nonChemPlaque cm = 1 := rfl

@[simp]
lemma routeMatrixNat_chemCylinder_pl1 : routeMatrixNat chemCylinder pl1 = 1 := rfl

@[simp]
lemma routeMatrixNat_chemCylinder_pl2 : routeMatrixNat chemCylinder pl2 = 1 := rfl

@[simp]
lemma routeMatrixNat_chemCylinder_cm : routeMatrixNat chemCylinder cm = 0 := rfl

@[simp]
lemma routeMatrixNat_chemPlaque_pl1 : routeMatrixNat chemPlaque pl1 = 1 := rfl

@[simp]
lemma routeMatrixNat_chemPlaque_pl2 : routeMatrixNat chemPlaque pl2 = 1 := rfl

@[simp]
lemma routeMatrixNat_chemPlaque_cm : routeMatrixNat chemPlaque cm = 1 := rfl

/-- Every product starts processing on Production Line 1 ($\mathbf{A}_{i,1} = 1$ for all
$i \in \mathbf{I}$). -/
@[simp]
theorem routeMatrixNat_pl1 (i : ProductIdx) : routeMatrixNat i pl1 = 1 := by
  fin_cases i <;> rfl

/-- Real-valued formulation of universal entry on Production Line 1 ($\mathbf{A}_{i,1} = 1$). -/
@[simp]
theorem routeMatrix_pl1 (i : ProductIdx) : routeMatrix i pl1 = 1 := by
  simp [routeMatrix_def]

@[simp]
lemma routeMatrix_nonChemCylinder_pl2 : routeMatrix nonChemCylinder pl2 = 0 := by
  simp [routeMatrix_def]

@[simp]
lemma routeMatrix_nonChemCylinder_cm : routeMatrix nonChemCylinder cm = 0 := by
  simp [routeMatrix_def]

@[simp]
lemma routeMatrix_nonChemPlaque_pl2 : routeMatrix nonChemPlaque pl2 = 0 := by
  simp [routeMatrix_def]

@[simp]
lemma routeMatrix_nonChemPlaque_cm : routeMatrix nonChemPlaque cm = 1 := by
  simp [routeMatrix_def]

@[simp]
lemma routeMatrix_chemCylinder_pl2 : routeMatrix chemCylinder pl2 = 1 := by
  simp [routeMatrix_def]

@[simp]
lemma routeMatrix_chemCylinder_cm : routeMatrix chemCylinder cm = 0 := by
  simp [routeMatrix_def]

@[simp]
lemma routeMatrix_chemPlaque_pl2 : routeMatrix chemPlaque pl2 = 1 := by
  simp [routeMatrix_def]

@[simp]
lemma routeMatrix_chemPlaque_cm : routeMatrix chemPlaque cm = 1 := by
  simp [routeMatrix_def]

/-- Every cell of the production route matrix $\mathbf{A}_{im}$ is binary ($0$ or $1$). -/
theorem routeMatrixNat_eq_zero_or_one (i : ProductIdx) (m : MachineIdx) :
    routeMatrixNat i m = 0 ∨ routeMatrixNat i m = 1 := by
  fin_cases i <;> fin_cases m <;> decide

/-- Every cell of the real-valued production route matrix $\mathbf{A}_{im}$ is $0$ or $1$. -/
theorem routeMatrix_eq_zero_or_one (i : ProductIdx) (m : MachineIdx) :
    routeMatrix i m = 0 ∨ routeMatrix i m = 1 := by
  rcases routeMatrixNat_eq_zero_or_one i m with h | h
  · left; simp [routeMatrix_def, h]
  · right; simp [routeMatrix_def, h]

/-- Every entry of the production route matrix $\mathbf{A}_{im}$ is nonnegative. -/
theorem routeMatrix_nonneg (i : ProductIdx) (m : MachineIdx) : 0 ≤ routeMatrix i m := by
  exact Nat.cast_nonneg (routeMatrixNat i m)

/-- Every entry of the production route matrix $\mathbf{A}_{im}$ is at most $1$. -/
theorem routeMatrix_le_one (i : ProductIdx) (m : MachineIdx) : routeMatrix i m ≤ 1 := by
  rcases routeMatrix_eq_zero_or_one i m with h | h <;> linarith

/-- Exact characterization of the zero cells of $\mathbf{A}_{im}$: a product-machine pair has
$\mathbf{A}_{im} = 0$ if and only if $(i, m)$ is one of $(1, 2)$, $(1, 3)$, $(2, 2)$, or
$(3, 3)$. -/
theorem routeMatrix_eq_zero_iff (i : ProductIdx) (m : MachineIdx) :
    routeMatrix i m = 0 ↔
      (i = nonChemCylinder ∧ m = pl2) ∨
      (i = nonChemCylinder ∧ m = cm) ∨
      (i = nonChemPlaque ∧ m = pl2) ∨
      (i = chemCylinder ∧ m = cm) := by
  rw [routeMatrix_def, Nat.cast_eq_zero]
  fin_cases i <;> fin_cases m <;> decide

/-- The $4 \times 3$ production sequence matrix $\mathbf{P}_i$, whose $i$-th row lists the
1-indexed machine numbers visited by product $i$ in order (padded with $0$):
$$\mathbf{P} = \begin{bmatrix} 1 & 0 & 0 \\ 1 & 3 & 0 \\ 1 & 2 & 0 \\ 1 & 2 & 3 \end{bmatrix}.$$ -/
def sequenceMatrix : Matrix ProductIdx (Fin 3) ℕ :=
  Matrix.of fun i k ↦
    match i.val, k.val with
    | 0, 0 => 1
    | 0, _ => 0
    | 1, 0 => 1
    | 1, 1 => 3
    | 1, _ => 0
    | 2, 0 => 1
    | 2, 1 => 2
    | 2, _ => 0
    | 3, 0 => 1
    | 3, 1 => 2
    | 3, 2 => 3
    | _, _ => 0

/-- Every product's routing sequence in $\mathbf{P}$ begins at Machine 1 (PL1) in position 0. -/
@[simp]
theorem sequenceMatrix_first_step (i : ProductIdx) : sequenceMatrix i 0 = 1 := by
  fin_cases i <;> rfl

/-- A 1-indexed machine number $m + 1$ appears in row $i$ of the production sequence matrix
$\mathbf{P}$ if and only if the production route matrix satisfies $\mathbf{A}_{im} = 1$. -/
theorem exists_sequenceMatrix_eq_iff_routeMatrixNat_eq_one
    (i : ProductIdx) (m : MachineIdx) :
    (∃ k : Fin 3, sequenceMatrix i k = m.val + 1) ↔ routeMatrixNat i m = 1 := by
  fin_cases i <;> fin_cases m <;> decide

/-- Flow-shop precedence ordering of $\mathbf{P}$: whenever two positions $k_1 < k_2$ in row $i$
of $\mathbf{P}$ are both active (nonzero), the machine index at $k_1$ is strictly smaller than
the machine index at $k_2$. -/
theorem sequenceMatrix_strictMono_on_active (i : ProductIdx) (k₁ k₂ : Fin 3)
    (hk : k₁ < k₂) (h₂ : sequenceMatrix i k₂ ≠ 0) :
    sequenceMatrix i k₁ < sequenceMatrix i k₂ := by
  fin_cases i <;> fin_cases k₁ <;> fin_cases k₂ <;> revert hk h₂ <;> decide

/-- The last machine $m^*(i)$ in the production sequence $\mathbf{P}_i$ of product $i$,
at which product $i$ becomes a finished end item:
* $m^*(1) = 1$ (PL1 for Non-Chemical Cylinder),
* $m^*(2) = 3$ (CM for Non-Chemical Plaque),
* $m^*(3) = 2$ (PL2 for Chemical Cylinder),
* $m^*(4) = 3$ (CM for Chemical Plaque). -/
def lastMachine (i : ProductIdx) : MachineIdx :=
  match i.val with
  | 0 => pl1
  | 1 => cm
  | 2 => pl2
  | _ => cm

@[simp]
lemma lastMachine_nonChemCylinder : lastMachine nonChemCylinder = pl1 := rfl

@[simp]
lemma lastMachine_nonChemPlaque : lastMachine nonChemPlaque = cm := rfl

@[simp]
lemma lastMachine_chemCylinder : lastMachine chemCylinder = pl2 := rfl

@[simp]
lemma lastMachine_chemPlaque : lastMachine chemPlaque = cm := rfl

/-- Every product $i$ visits its terminal machine $m^*(i)$, so $\mathbf{A}_{i, m^*(i)} = 1$. -/
@[simp]
theorem routeMatrixNat_lastMachine (i : ProductIdx) :
    routeMatrixNat i (lastMachine i) = 1 := by
  fin_cases i <;> rfl

/-- Real-valued form of $\mathbf{A}_{i, m^*(i)} = 1$. -/
@[simp]
theorem routeMatrix_lastMachine (i : ProductIdx) :
    routeMatrix i (lastMachine i) = 1 := by
  simp [routeMatrix_def]

/-- The terminal machine $m^*(i)$ is the maximum 1-indexed machine visited in row $i$ of the
production sequence matrix $\mathbf{P}$. -/
theorem sequenceMatrix_le_lastMachine (i : ProductIdx) (k : Fin 3) :
    sequenceMatrix i k ≤ (lastMachine i).val + 1 := by
  fin_cases i <;> fin_cases k <;> decide

/-- The terminal machine $m^*(i)$ is attained as an entry in row $i$ of the production sequence
matrix $\mathbf{P}$. -/
theorem exists_sequenceMatrix_eq_lastMachine (i : ProductIdx) :
    ∃ k : Fin 3, sequenceMatrix i k = (lastMachine i).val + 1 := by
  fin_cases i <;> decide

/-- Parameter bundle for the Lot Sizing and Machine Speed (LSMS) model over a planning horizon
of $T$ periods, corresponding to Table 1 of the paper. -/
@[ext]
structure LSMSParams (T : ℕ) where
  /-- Lower bound $v_m^{\min}$ on the unit processing time (min/unit) of machine $m$. -/
  vMin : MachineIdx → ℝ
  /-- Upper bound $v_m^{\max}$ on the unit processing time (min/unit) of machine $m$. -/
  vMax : MachineIdx → ℝ
  /-- Operating (energy) cost rate $r_m$ of machine $m$ per minute. -/
  r : MachineIdx → ℝ
  /-- Inventory transportation (IT) cost $\bar{t}_i$ per unit of product $i$. -/
  tBar : ProductIdx → ℝ
  /-- Value-added operation (VAO) production cost $c_m$ per unit on machine $m$. -/
  c : MachineIdx → ℝ
  /-- End-item inventory holding (IH) cost $h_i$ per unit of product $i$. -/
  h : ProductIdx → ℝ
  /-- Work-in-process (WIP) inventory holding cost $w_i$ per unit of product $i$. -/
  w : ProductIdx → ℝ
  /-- Demand $d_{it}$ of product $i$ in period $t$. -/
  d : ProductIdx → Fin T → ℝ
  /-- Daily plant capacity $m_t$ (in minutes) of each machine in period $t$. -/
  mCap : Fin T → ℝ
  /-- Maximum total WIP inventory capacity $u^{\max}$ per period. -/
  uMax : ℝ
  /-- Maximum total end-item inventory capacity $s^{\max}$ per period. -/
  sMax : ℝ
  /-- Physical length $L$ (in meters) corresponding to one unit of felt product. -/
  unitLength : ℝ
  /-- Initial end-item inventory $s_{i,0}$ of product $i$ entering period $1$. -/
  sInit : ProductIdx → ℝ := fun _ ↦ 0
  /-- Initial WIP inventory $u_{i,0}$ of product $i$ entering period $1$. -/
  uInit : ProductIdx → ℝ := fun _ ↦ 0

variable {T : ℕ}

/-- Total demand $\sum_{t \in \mathbf{T}} d_{it}$ of product $i$ across the planning horizon $T$
(appearing in constraint (3) of the LSMS model). -/
def LSMSParams.totalDemand (P : LSMSParams T) (i : ProductIdx) : ℝ :=
  ∑ t : Fin T, P.d i t

lemma LSMSParams.totalDemand_def (P : LSMSParams T) (i : ProductIdx) :
    P.totalDemand i = ∑ t : Fin T, P.d i t := rfl

/-- Total demand $d_t = \sum_{i \in \mathbf{I}} d_{it}$ across all four product types in period
$t$ (analyzed in Section 4.1). -/
def LSMSParams.periodDemand (P : LSMSParams T) (t : Fin T) : ℝ :=
  ∑ i : ProductIdx, P.d i t

lemma LSMSParams.periodDemand_def (P : LSMSParams T) (t : Fin T) :
    P.periodDemand t = ∑ i : ProductIdx, P.d i t := rfl

/-- Grand total demand $D_T = \sum_{i \in \mathbf{I}} \sum_{t \in \mathbf{T}} d_{it}$ over the
entire planning horizon $T$. -/
def LSMSParams.horizonDemand (P : LSMSParams T) : ℝ :=
  ∑ i : ProductIdx, P.totalDemand i

lemma LSMSParams.horizonDemand_def (P : LSMSParams T) :
    P.horizonDemand = ∑ i : ProductIdx, P.totalDemand i := rfl

/-- The grand total demand equals the sum of per-period total demands across the planning
horizon. -/
theorem LSMSParams.horizonDemand_eq_sum_periodDemand (P : LSMSParams T) :
    P.horizonDemand = ∑ t : Fin T, P.periodDemand t := by
  simp only [horizonDemand_def, totalDemand_def, periodDemand_def]
  exact Finset.sum_comm

/-- If every period demand $d_{it}$ is nonnegative, then the total demand of product $i$ over the
horizon is nonnegative. -/
theorem LSMSParams.totalDemand_nonneg (P : LSMSParams T)
    (hd : ∀ i t, 0 ≤ P.d i t) (i : ProductIdx) :
    0 ≤ P.totalDemand i :=
  Finset.sum_nonneg fun t _ ↦ hd i t

end Papers.arxiv_2205_07524

end
