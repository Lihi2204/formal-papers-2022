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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2205_07524.ProblemDefinition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Mathematical Formulation of the Lot Sizing and Machine Speed (LSMS) Model

This module formalizes Section 3.1 of Mustafa Kaan Topaloglu and Banu Kabakulak,
*A Two-Phase Method for Production Planning and Machine Speed Optimization Problem*
(`arXiv:2205.07524v1`), including:

* The decision variables (`LSMSSolution T`, `LSMSTuple T`) from Table 2: unit processing time
  $v_{mt}$, production amount $y_{imt}$, end-item inventory level $s_{it}$, and work-in-process
  (WIP) inventory level $u_{it}$.
* The LSMS objective function (1) (`lsmsObjective`, `lsmsObjectiveLinear`), combining value-added
  operation (VAO) production cost, end-item and WIP inventory holding plus transportation costs,
  and the subtracted machine speed penalty $-\sum_{t,m} r_m v_{mt}$.
* Constraints (2)–(11) (`SatisfiesCapacity` through `SatisfiesZeroCylinderWip`), the full
  feasibility predicate `IsLSMSFeasible`, and the strengthened per-period chemical flow constraint
  `SatisfiesPerPeriodChemicalFlow` / `IsLSMSFeasiblePerPeriod` implementing the zero-WIP crane
  assumption between PL1 and PL2 described in Section 3.1 (`main.tex:320`; see
  `README.md#formalization-notes`).
* Structural consequences of the LSMS constraints: route gating ($y_{imt} = 0$ whenever
  $\mathbf{A}_{im} = 0$) and horizon-wide inventory and production conservation laws
  (`sum_production_eq_totalDemand_mul_routeMatrix`).
* Lemma 1 (`main.tex:315-318`): the bilinear capacity constraint (2) is neither affine
  (`not_exists_affineMap_bilinearCapacityLoad`, `not_exists_affineMap_lsmsCapacityLoad`) nor
  convex (`not_convexOn_bilinearCapacityLoad_nonneg`, `not_convexOn_lsmsCapacityLoad_nonneg`,
  `not_convex_capacitySublevelSet`, `not_convex_lsmsFeasibleSet_of_tight_pair`,
  `not_convex_lsmsPerPeriodFeasibleSet_of_tight_pair`), rendering the LSMS model a non-convex
  nonlinear model.

## Main declarations

* `Papers.arxiv_2205_07524.LSMSSolution`, `Papers.arxiv_2205_07524.LSMSTuple`: decision
  variable carriers for $(y_{imt}, s_{it}, u_{it}, v_{mt})$.
* `Papers.arxiv_2205_07524.lsmsObjective`, `Papers.arxiv_2205_07524.lsmsObjectiveLinear`: the
  linear LSMS objective function $z$.
* `Papers.arxiv_2205_07524.IsLSMSFeasible`, `Papers.arxiv_2205_07524.lsmsFeasibleSet`,
  `Papers.arxiv_2205_07524.SatisfiesPerPeriodChemicalFlow`,
  `Papers.arxiv_2205_07524.IsLSMSFeasiblePerPeriod`: literal and per-period-flow LSMS
  feasibility predicates and feasible sets.
* `Papers.arxiv_2205_07524.sum_production_eq_totalDemand_mul_routeMatrix`: horizon-wide
  production equals total demand gated by $\mathbf{A}_{im}$ under zero boundary inventories.
* `Papers.arxiv_2205_07524.not_exists_affineMap_bilinearCapacityLoad`,
  `Papers.arxiv_2205_07524.not_convexOn_bilinearCapacityLoad_nonneg`,
  `Papers.arxiv_2205_07524.not_convexOn_lsmsCapacityLoad_nonneg`,
  `Papers.arxiv_2205_07524.not_convex_capacitySublevelSet`,
  `Papers.arxiv_2205_07524.not_convex_lsmsFeasibleSet_of_tight_pair`: formalizations of
  Lemma 1 (`main.tex:315-318`).

## Source correspondence

* Section 3.1, Table 2 (, `main.tex:265-276`): decision variables $v_{mt},
  y_{imt}, s_{it}, u_{it}$ (`LSMSSolution`, `LSMSTuple`).
* Section 3.1, Equation (1) (, `main.tex:291`): objective function $z$
  (`vaoCost`, `holdingAndTransportCost`, `speedPenalty`, `lsmsObjective`, `lsmsObjectiveLinear`).
* Section 3.1, Equations (2)–(11) (–, `main.tex:294-303`):
  LSMS constraints (`SatisfiesCapacity` through `SatisfiesZeroCylinderWip`, `IsLSMSFeasible`).
* Section 3.1, Lemma 1 (`main.tex:315-318`): non-convexity and nonlinearity of the LSMS model due
  to the bilinear multiplication $y_{imt} v_{mt}$ in constraint (2).

## Formalization Notes

* Constraint (4) (, `main.tex:296`) equates only horizon totals
  $\sum_{t} y_{i1t} = \sum_{t} y_{i2t}$ for $i \in \{3, 4\}$, which does not prevent period-wise
  PL2 production prior to PL1 (`main.tex:320`); `SatisfiesPerPeriodChemicalFlow` formalizes the
  per-period repair $y_{i1t} = y_{i2t}$ (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2205_07524

variable {T : ℕ}

/-- Decision variable structure for the Lot Sizing and Machine Speed (LSMS) model over $T$
periods, corresponding to Table 2 of the paper. -/
@[ext]
structure LSMSSolution (T : ℕ) where
  /-- Production quantity $y_{imt}$ of product $i$ on machine $m$ in period $t$. -/
  y : ProductIdx → MachineIdx → Fin T → ℝ
  /-- End-item inventory level $s_{it}$ of product $i$ at the end of period $t$. -/
  s : ProductIdx → Fin T → ℝ
  /-- Work-in-process (WIP) inventory level $u_{it}$ of product $i$ at the end of period $t$. -/
  u : ProductIdx → Fin T → ℝ
  /-- Unit processing time $v_{mt}$ (min/unit) on machine $m$ in period $t$. -/
  v : MachineIdx → Fin T → ℝ

/-- Vector-space tuple representation of the LSMS decision variables $(y, s, u, v)$, inheriting
Mathlib's product `AddCommGroup` and `Module ℝ` instances for convexity analysis. -/
abbrev LSMSTuple (T : ℕ) : Type :=
  (ProductIdx → MachineIdx → Fin T → ℝ) ×
    (ProductIdx → Fin T → ℝ) ×
    (ProductIdx → Fin T → ℝ) ×
    (MachineIdx → Fin T → ℝ)

/-- Convert an `LSMSSolution T` structure to the product vector-space carrier `LSMSTuple T`. -/
def LSMSSolution.toTuple (sol : LSMSSolution T) : LSMSTuple T :=
  (sol.y, sol.s, sol.u, sol.v)

/-- Reconstruct an `LSMSSolution T` structure from a product tuple `LSMSTuple T`. -/
def LSMSSolution.ofTuple (x : LSMSTuple T) : LSMSSolution T :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩

@[simp]
lemma LSMSSolution.ofTuple_toTuple (sol : LSMSSolution T) :
    LSMSSolution.ofTuple sol.toTuple = sol := rfl

@[simp]
lemma LSMSSolution.toTuple_ofTuple (x : LSMSTuple T) :
    (LSMSSolution.ofTuple x).toTuple = x := rfl

/-- Previous-period lookup $x_{t-1}$ for a sequence $x : \mathrm{Fin}\ T \to \mathbb{R}$ with
initial value $x_0$ at $t = 0$. -/
def prevPeriodVal (x₀ : ℝ) (x : Fin T → ℝ) (t : Fin T) : ℝ :=
  if _ : t.val = 0 then x₀ else x ⟨t.val - 1, by omega⟩

lemma prevPeriodVal_def (x₀ : ℝ) (x : Fin T → ℝ) (t : Fin T) :
    prevPeriodVal x₀ x t = if _ : t.val = 0 then x₀ else x ⟨t.val - 1, by omega⟩ := rfl

@[simp]
lemma prevPeriodVal_zero {n : ℕ} (x₀ : ℝ) (x : Fin (n + 1) → ℝ) :
    prevPeriodVal x₀ x 0 = x₀ := by
  simp [prevPeriodVal]

@[simp]
lemma prevPeriodVal_succ {n : ℕ} (x₀ : ℝ) (x : Fin (n + 1) → ℝ) (t : Fin n) :
    prevPeriodVal x₀ x t.succ = x t.castSucc := by
  simp [prevPeriodVal]
  rfl

lemma prevPeriodVal_castSucc {n : ℕ} (x₀ : ℝ) (x : Fin (n + 2) → ℝ) (t : Fin (n + 1)) :
    prevPeriodVal x₀ x t.castSucc = prevPeriodVal x₀ (fun s ↦ x s.castSucc) t := by
  by_cases h : t.val = 0
  · simp [prevPeriodVal, h]
  · simp [prevPeriodVal, h]

/-- Telescoping sum identity across a planning horizon of $n + 1$ periods: the sum of period
increments $x_t - x_{t-1}$ equals the terminal level $x_n$ minus the initial level $x_0$. -/
theorem sum_sub_prevPeriodVal {n : ℕ} (x₀ : ℝ) (x : Fin (n + 1) → ℝ) :
    ∑ t : Fin (n + 1), (x t - prevPeriodVal x₀ x t) = x (Fin.last n) - x₀ := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast :
        ∑ i : Fin (m + 1), (x i.castSucc - prevPeriodVal x₀ x i.castSucc) =
          ∑ i : Fin (m + 1),
            (x i.castSucc - prevPeriodVal x₀ (fun s ↦ x s.castSucc) i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prevPeriodVal_castSucc]
    rw [hcast, ih (fun s ↦ x s.castSucc)]
    have hlast : prevPeriodVal x₀ x (Fin.last (m + 1)) = x (Fin.last m).castSucc := by
      change prevPeriodVal x₀ x (Fin.last m).succ = x (Fin.last m).castSucc
      exact prevPeriodVal_succ x₀ x (Fin.last m)
    rw [hlast]
    ring

/-- End-item inventory $s_{i, t-1}$ of product $i$ entering period $t$. -/
def prevEndInv (P : LSMSParams T) (s : ProductIdx → Fin T → ℝ) (i : ProductIdx) (t : Fin T) : ℝ :=
  prevPeriodVal (P.sInit i) (s i) t

lemma prevEndInv_def (P : LSMSParams T) (s : ProductIdx → Fin T → ℝ)
    (i : ProductIdx) (t : Fin T) :
    prevEndInv P s i t = prevPeriodVal (P.sInit i) (s i) t := rfl

/-- Work-in-process (WIP) inventory $u_{i, t-1}$ of product $i$ entering period $t$. -/
def prevWipInv (P : LSMSParams T) (u : ProductIdx → Fin T → ℝ) (i : ProductIdx) (t : Fin T) : ℝ :=
  prevPeriodVal (P.uInit i) (u i) t

lemma prevWipInv_def (P : LSMSParams T) (u : ProductIdx → Fin T → ℝ)
    (i : ProductIdx) (t : Fin T) :
    prevWipInv P u i t = prevPeriodVal (P.uInit i) (u i) t := rfl

/-- Total value-added operation (VAO) production cost $\sum_{t \in \mathbf{T}} \sum_{i \in
\mathbf{I}} \sum_{m \in \mathbf{M}} c_m y_{imt}$ across the planning horizon. -/
def vaoCost (P : LSMSParams T) (y : ProductIdx → MachineIdx → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : ProductIdx, ∑ m : MachineIdx, P.c m * y i m t

lemma vaoCost_def (P : LSMSParams T) (y : ProductIdx → MachineIdx → Fin T → ℝ) :
    vaoCost P y = ∑ t : Fin T, ∑ i : ProductIdx, ∑ m : MachineIdx, P.c m * y i m t := rfl

/-- Total end-item and WIP inventory holding plus transportation cost
$\sum_{t \in \mathbf{T}} \sum_{i \in \mathbf{I}} \left(s_{it}(h_i + \bar{t}_i) +
u_{it}(w_i + \bar{t}_i)\right)$ across the planning horizon. -/
def holdingAndTransportCost (P : LSMSParams T) (s u : ProductIdx → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : ProductIdx,
    (s i t * (P.h i + P.tBar i) + u i t * (P.w i + P.tBar i))

lemma holdingAndTransportCost_def (P : LSMSParams T) (s u : ProductIdx → Fin T → ℝ) :
    holdingAndTransportCost P s u =
      ∑ t : Fin T, ∑ i : ProductIdx,
        (s i t * (P.h i + P.tBar i) + u i t * (P.w i + P.tBar i)) := rfl

/-- Total machine speed term $\sum_{t \in \mathbf{T}} \sum_{m \in \mathbf{M}} r_m v_{mt}$
subtracted in the LSMS objective to encourage larger unit processing times (lower speeds and
lower energy consumption). -/
def speedPenalty (P : LSMSParams T) (v : MachineIdx → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ m : MachineIdx, P.r m * v m t

lemma speedPenalty_def (P : LSMSParams T) (v : MachineIdx → Fin T → ℝ) :
    speedPenalty P v = ∑ t : Fin T, ∑ m : MachineIdx, P.r m * v m t := rfl

/-- The objective function $z$ of the Lot Sizing and Machine Speed (LSMS) model (Equation (1) of
Section 3.1):
$$z = \sum_{t \in \mathbf{T}} \sum_{i \in \mathbf{I}} \sum_{m \in \mathbf{M}} c_m y_{imt} +
\sum_{t \in \mathbf{T}} \sum_{i \in \mathbf{I}} \left(s_{it}(h_i + \bar{t}_i) +
u_{it}(w_i + \bar{t}_i)\right) - \sum_{t \in \mathbf{T}} \sum_{m \in \mathbf{M}} r_m v_{mt}.$$ -/
def lsmsObjective (P : LSMSParams T) (sol : LSMSSolution T) : ℝ :=
  vaoCost P sol.y + holdingAndTransportCost P sol.s sol.u - speedPenalty P sol.v

lemma lsmsObjective_def (P : LSMSParams T) (sol : LSMSSolution T) :
    lsmsObjective P sol =
      vaoCost P sol.y + holdingAndTransportCost P sol.s sol.u - speedPenalty P sol.v := rfl

/-- The LSMS objective function (1) realized as an $\mathbb{R}$-linear functional on the decision
variable vector space `LSMSTuple T`, reflecting Lemma 1's remark that the objective is linear. -/
def lsmsObjectiveLinear (P : LSMSParams T) : LSMSTuple T →ₗ[ℝ] ℝ where
  toFun x := lsmsObjective P (LSMSSolution.ofTuple x)
  map_add' x₁ x₂ := by
    simp only [lsmsObjective_def, vaoCost_def, holdingAndTransportCost_def, speedPenalty_def,
      LSMSSolution.ofTuple, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    simp only [lsmsObjective_def, vaoCost_def, holdingAndTransportCost_def, speedPenalty_def,
      LSMSSolution.ofTuple, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    have h1 :
        (∑ t : Fin T, ∑ i : ProductIdx, ∑ m : MachineIdx, P.c m * (a * x.1 i m t)) =
          a * ∑ t : Fin T, ∑ i : ProductIdx, ∑ m : MachineIdx, P.c m * x.1 i m t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have h2 :
        (∑ t : Fin T, ∑ i : ProductIdx,
            (a * x.2.1 i t * (P.h i + P.tBar i) + a * x.2.2.1 i t * (P.w i + P.tBar i))) =
          a * ∑ t : Fin T, ∑ i : ProductIdx,
            (x.2.1 i t * (P.h i + P.tBar i) + x.2.2.1 i t * (P.w i + P.tBar i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 :
        (∑ t : Fin T, ∑ m : MachineIdx, P.r m * (a * x.2.2.2 m t)) =
          a * ∑ t : Fin T, ∑ m : MachineIdx, P.r m * x.2.2.2 m t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h1, h2, h3]
    ring

@[simp]
lemma lsmsObjectiveLinear_apply (P : LSMSParams T) (x : LSMSTuple T) :
    lsmsObjectiveLinear P x = lsmsObjective P (LSMSSolution.ofTuple x) := rfl

/-- Constraint (2): for every machine $m \in \mathbf{M}$ and period
$t \in \mathbf{T}$, the total processing time $\sum_{i \in \mathbf{I}} y_{imt} v_{mt}$ does not
exceed the available daily capacity $m_t$. -/
def SatisfiesCapacity (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (v : MachineIdx → Fin T → ℝ) : Prop :=
  ∀ m : MachineIdx, ∀ t : Fin T, ∑ i : ProductIdx, y i m t * v m t ≤ P.mCap t

@[simp]
lemma satisfiesCapacity_iff (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (v : MachineIdx → Fin T → ℝ) :
    SatisfiesCapacity P y v ↔
      ∀ m : MachineIdx, ∀ t : Fin T, ∑ i : ProductIdx, y i m t * v m t ≤ P.mCap t := Iff.rfl

/-- Constraint (3): for every product $i \in \mathbf{I}$, machine
$m \in \mathbf{M}$, and period $t \in \mathbf{T}$, production $y_{imt}$ is bounded above by the
horizon demand of product $i$ gated by the binary route matrix entry $\mathbf{A}_{im}$. -/
def SatisfiesTotalDemandBound (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) : Prop :=
  ∀ i : ProductIdx, ∀ m : MachineIdx, ∀ t : Fin T,
    y i m t ≤ P.totalDemand i * routeMatrix i m

@[simp]
lemma satisfiesTotalDemandBound_iff (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) :
    SatisfiesTotalDemandBound P y ↔
      ∀ i : ProductIdx, ∀ m : MachineIdx, ∀ t : Fin T,
        y i m t ≤ P.totalDemand i * routeMatrix i m := Iff.rfl

/-- Constraint (4): for the chemical products $i \in \{3, 4\}$
(`chemCylinder` and `chemPlaque`), total horizon production on PL1 ($m = 1$) equals total
horizon production on PL2 ($m = 2$). -/
def SatisfiesChemicalFlow (y : ProductIdx → MachineIdx → Fin T → ℝ) : Prop :=
  (∑ t : Fin T, y chemCylinder pl1 t = ∑ t : Fin T, y chemCylinder pl2 t) ∧
    (∑ t : Fin T, y chemPlaque pl1 t = ∑ t : Fin T, y chemPlaque pl2 t)

@[simp]
lemma satisfiesChemicalFlow_iff (y : ProductIdx → MachineIdx → Fin T → ℝ) :
    SatisfiesChemicalFlow y ↔
      (∑ t : Fin T, y chemCylinder pl1 t = ∑ t : Fin T, y chemCylinder pl2 t) ∧
        (∑ t : Fin T, y chemPlaque pl1 t = ∑ t : Fin T, y chemPlaque pl2 t) := Iff.rfl

/-- Strengthened per-period chemical flow constraint $y_{i,1,t} = y_{i,2,t}$ for $i \in \{3, 4\}$
and all $t \in \mathbf{T}$, formalizing the zero-WIP crane transfer assumption between PL1 and
PL2 stated in Section 3.1 (`main.tex:320`; see `README.md#formalization-notes`). -/
def SatisfiesPerPeriodChemicalFlow (y : ProductIdx → MachineIdx → Fin T → ℝ) : Prop :=
  ∀ t : Fin T,
    y chemCylinder pl1 t = y chemCylinder pl2 t ∧
      y chemPlaque pl1 t = y chemPlaque pl2 t

@[simp]
lemma satisfiesPerPeriodChemicalFlow_iff (y : ProductIdx → MachineIdx → Fin T → ℝ) :
    SatisfiesPerPeriodChemicalFlow y ↔
      ∀ t : Fin T,
        y chemCylinder pl1 t = y chemCylinder pl2 t ∧
          y chemPlaque pl1 t = y chemPlaque pl2 t := Iff.rfl

/-- Per-period chemical flow balance implies the horizon-sum constraint (4). -/
theorem SatisfiesPerPeriodChemicalFlow.to_chemicalFlow
    {y : ProductIdx → MachineIdx → Fin T → ℝ}
    (h : SatisfiesPerPeriodChemicalFlow y) :
    SatisfiesChemicalFlow y :=
  ⟨Finset.sum_congr rfl fun t _ ↦ (h t).1, Finset.sum_congr rfl fun t _ ↦ (h t).2⟩

/-- Constraint (5): end-item inventory balance
$s_{i, t-1} + y_{i, m^*(i), t} = d_{it} + s_{it}$ for every product $i \in \mathbf{I}$ and
period $t \in \mathbf{T}$, where $m^*(i)$ is the last machine in product $i$'s routing
sequence. -/
def SatisfiesEndBalance (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (s : ProductIdx → Fin T → ℝ) : Prop :=
  ∀ i : ProductIdx, ∀ t : Fin T,
    prevEndInv P s i t + y i (lastMachine i) t = P.d i t + s i t

@[simp]
lemma satisfiesEndBalance_iff (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (s : ProductIdx → Fin T → ℝ) :
    SatisfiesEndBalance P y s ↔
      ∀ i : ProductIdx, ∀ t : Fin T,
        prevEndInv P s i t + y i (lastMachine i) t = P.d i t + s i t := Iff.rfl

/-- Constraint (6): WIP inventory balance
$u_{2, t-1} + y_{2, 1, t} = y_{2, 3, t} + u_{2, t}$ for Non-Chemical Plaque ($i = 2$) between
PL1 ($m = 1$) and CM ($m = 3$) in every period $t \in \mathbf{T}$. -/
def SatisfiesWipBalanceNonChemPlaque (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (u : ProductIdx → Fin T → ℝ) : Prop :=
  ∀ t : Fin T,
    prevWipInv P u nonChemPlaque t + y nonChemPlaque pl1 t =
      y nonChemPlaque cm t + u nonChemPlaque t

@[simp]
lemma satisfiesWipBalanceNonChemPlaque_iff (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (u : ProductIdx → Fin T → ℝ) :
    SatisfiesWipBalanceNonChemPlaque P y u ↔
      ∀ t : Fin T,
        prevWipInv P u nonChemPlaque t + y nonChemPlaque pl1 t =
          y nonChemPlaque cm t + u nonChemPlaque t := Iff.rfl

/-- Constraint (7): WIP inventory balance
$u_{4, t-1} + y_{4, 2, t} = y_{4, 3, t} + u_{4, t}$ for Chemical Plaque ($i = 4$) between
PL2 ($m = 2$) and CM ($m = 3$) in every period $t \in \mathbf{T}$. -/
def SatisfiesWipBalanceChemPlaque (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (u : ProductIdx → Fin T → ℝ) : Prop :=
  ∀ t : Fin T,
    prevWipInv P u chemPlaque t + y chemPlaque pl2 t =
      y chemPlaque cm t + u chemPlaque t

@[simp]
lemma satisfiesWipBalanceChemPlaque_iff (P : LSMSParams T)
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (u : ProductIdx → Fin T → ℝ) :
    SatisfiesWipBalanceChemPlaque P y u ↔
      ∀ t : Fin T,
        prevWipInv P u chemPlaque t + y chemPlaque pl2 t =
          y chemPlaque cm t + u chemPlaque t := Iff.rfl

/-- Constraint (8): lower and upper bounds
$v_m^{\min} \le v_{mt} \le v_m^{\max}$ on the unit processing time of every machine
$m \in \mathbf{M}$ in every period $t \in \mathbf{T}$. -/
def SatisfiesSpeedBounds (P : LSMSParams T) (v : MachineIdx → Fin T → ℝ) : Prop :=
  ∀ m : MachineIdx, ∀ t : Fin T, P.vMin m ≤ v m t ∧ v m t ≤ P.vMax m

@[simp]
lemma satisfiesSpeedBounds_iff (P : LSMSParams T) (v : MachineIdx → Fin T → ℝ) :
    SatisfiesSpeedBounds P v ↔
      ∀ m : MachineIdx, ∀ t : Fin T, P.vMin m ≤ v m t ∧ v m t ≤ P.vMax m := Iff.rfl

/-- Constraint (9): total end-item inventory across all products in period
$t$ does not exceed the warehouse end-item capacity $s^{\max}$. -/
def SatisfiesMaxEndInv (P : LSMSParams T) (s : ProductIdx → Fin T → ℝ) : Prop :=
  ∀ t : Fin T, ∑ i : ProductIdx, s i t ≤ P.sMax

@[simp]
lemma satisfiesMaxEndInv_iff (P : LSMSParams T) (s : ProductIdx → Fin T → ℝ) :
    SatisfiesMaxEndInv P s ↔ ∀ t : Fin T, ∑ i : ProductIdx, s i t ≤ P.sMax := Iff.rfl

/-- Constraint (10): total WIP inventory across all products in period $t$
does not exceed the warehouse WIP capacity $u^{\max}$. -/
def SatisfiesMaxWipInv (P : LSMSParams T) (u : ProductIdx → Fin T → ℝ) : Prop :=
  ∀ t : Fin T, ∑ i : ProductIdx, u i t ≤ P.uMax

@[simp]
lemma satisfiesMaxWipInv_iff (P : LSMSParams T) (u : ProductIdx → Fin T → ℝ) :
    SatisfiesMaxWipInv P u ↔ ∀ t : Fin T, ∑ i : ProductIdx, u i t ≤ P.uMax := Iff.rfl

/-- Constraint (11): cylinder products $i \in \{1, 3\}$ (`nonChemCylinder` and
`chemCylinder`) carry zero WIP inventory ($u_{it} = 0$) in every period $t \in \mathbf{T}$. -/
def SatisfiesZeroCylinderWip (u : ProductIdx → Fin T → ℝ) : Prop :=
  ∀ t : Fin T, u nonChemCylinder t = 0 ∧ u chemCylinder t = 0

@[simp]
lemma satisfiesZeroCylinderWip_iff (u : ProductIdx → Fin T → ℝ) :
    SatisfiesZeroCylinderWip u ↔
      ∀ t : Fin T, u nonChemCylinder t = 0 ∧ u chemCylinder t = 0 := Iff.rfl

/-- Nonnegativity of production quantities $y_{imt} \ge 0$, end-item inventories $s_{it} \ge 0$,
and WIP inventories $u_{it} \ge 0$. -/
def SatisfiesNonnegativity
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (s u : ProductIdx → Fin T → ℝ) : Prop :=
  (∀ i m t, 0 ≤ y i m t) ∧ (∀ i t, 0 ≤ s i t) ∧ (∀ i t, 0 ≤ u i t)

@[simp]
lemma satisfiesNonnegativity_iff
    (y : ProductIdx → MachineIdx → Fin T → ℝ) (s u : ProductIdx → Fin T → ℝ) :
    SatisfiesNonnegativity y s u ↔
      (∀ i m t, 0 ≤ y i m t) ∧ (∀ i t, 0 ≤ s i t) ∧ (∀ i t, 0 ≤ u i t) := Iff.rfl

/-- Full feasibility predicate for the Lot Sizing and Machine Speed (LSMS) nonlinear model,
combining constraints (2)–(11) and nonnegativity of quantities. -/
def IsLSMSFeasible (P : LSMSParams T) (sol : LSMSSolution T) : Prop :=
  SatisfiesCapacity P sol.y sol.v ∧
    SatisfiesTotalDemandBound P sol.y ∧
    SatisfiesChemicalFlow sol.y ∧
    SatisfiesEndBalance P sol.y sol.s ∧
    SatisfiesWipBalanceNonChemPlaque P sol.y sol.u ∧
    SatisfiesWipBalanceChemPlaque P sol.y sol.u ∧
    SatisfiesSpeedBounds P sol.v ∧
    SatisfiesMaxEndInv P sol.s ∧
    SatisfiesMaxWipInv P sol.u ∧
    SatisfiesZeroCylinderWip sol.u ∧
    SatisfiesNonnegativity sol.y sol.s sol.u

lemma isLSMSFeasible_def (P : LSMSParams T) (sol : LSMSSolution T) :
    IsLSMSFeasible P sol ↔
      SatisfiesCapacity P sol.y sol.v ∧
        SatisfiesTotalDemandBound P sol.y ∧
        SatisfiesChemicalFlow sol.y ∧
        SatisfiesEndBalance P sol.y sol.s ∧
        SatisfiesWipBalanceNonChemPlaque P sol.y sol.u ∧
        SatisfiesWipBalanceChemPlaque P sol.y sol.u ∧
        SatisfiesSpeedBounds P sol.v ∧
        SatisfiesMaxEndInv P sol.s ∧
        SatisfiesMaxWipInv P sol.u ∧
        SatisfiesZeroCylinderWip sol.u ∧
        SatisfiesNonnegativity sol.y sol.s sol.u := Iff.rfl

/-- The feasible set of the LSMS model inside the real vector space `LSMSTuple T`. -/
def lsmsFeasibleSet (P : LSMSParams T) : Set (LSMSTuple T) :=
  {x : LSMSTuple T | IsLSMSFeasible P (LSMSSolution.ofTuple x)}

@[simp]
lemma mem_lsmsFeasibleSet_iff (P : LSMSParams T) (x : LSMSTuple T) :
    x ∈ lsmsFeasibleSet P ↔ IsLSMSFeasible P (LSMSSolution.ofTuple x) := Iff.rfl

/-- Strengthened LSMS feasibility replacing horizon-sum constraint (4) with per-period chemical
flow balance `SatisfiesPerPeriodChemicalFlow` ($y_{i,1,t} = y_{i,2,t}$ for $i \in \{3, 4\}$ and
all $t \in \mathbf{T}$), matching the zero-WIP crane transfer between PL1 and PL2 described in
Section 3.1 (`main.tex:320`). -/
def IsLSMSFeasiblePerPeriod (P : LSMSParams T) (sol : LSMSSolution T) : Prop :=
  IsLSMSFeasible P sol ∧ SatisfiesPerPeriodChemicalFlow sol.y

@[simp]
lemma isLSMSFeasiblePerPeriod_iff (P : LSMSParams T) (sol : LSMSSolution T) :
    IsLSMSFeasiblePerPeriod P sol ↔
      IsLSMSFeasible P sol ∧ SatisfiesPerPeriodChemicalFlow sol.y := Iff.rfl

/-- Every per-period-flow feasible LSMS solution is feasible for the literal LSMS model. -/
theorem IsLSMSFeasiblePerPeriod.to_isLSMSFeasible {P : LSMSParams T} {sol : LSMSSolution T}
    (h : IsLSMSFeasiblePerPeriod P sol) : IsLSMSFeasible P sol :=
  h.1

/-- Feasible set of the per-period-flow LSMS model inside `LSMSTuple T`. -/
def lsmsPerPeriodFeasibleSet (P : LSMSParams T) : Set (LSMSTuple T) :=
  {x : LSMSTuple T | IsLSMSFeasiblePerPeriod P (LSMSSolution.ofTuple x)}

@[simp]
lemma mem_lsmsPerPeriodFeasibleSet_iff (P : LSMSParams T) (x : LSMSTuple T) :
    x ∈ lsmsPerPeriodFeasibleSet P ↔ IsLSMSFeasiblePerPeriod P (LSMSSolution.ofTuple x) :=
  Iff.rfl

/-- Route gating property of constraint (3): whenever $\mathbf{A}_{im} = 0$, any nonnegative
production plan satisfying `SatisfiesTotalDemandBound` has $y_{imt} = 0$. -/
theorem production_eq_zero_of_routeMatrix_eq_zero (P : LSMSParams T)
    {y : ProductIdx → MachineIdx → Fin T → ℝ}
    (hBound : SatisfiesTotalDemandBound P y)
    (hNonneg : ∀ i m t, 0 ≤ y i m t)
    {i : ProductIdx} {m : MachineIdx} (hRoute : routeMatrix i m = 0) (t : Fin T) :
    y i m t = 0 := by
  have hle : y i m t ≤ 0 := by
    have h1 := hBound i m t
    rw [hRoute, mul_zero] at h1
    exact h1
  linarith [hNonneg i m t]

/-- Horizon-wide end-item conservation law: summing constraint (5) across all $n + 1$ periods
yields $s_{i,0} + \sum_t y_{i, m^*(i), t} = \sum_t d_{it} + s_{i, n}$. -/
theorem sum_lastMachine_production_eq_totalDemand_add_terminal_endInv
    {n : ℕ} (P : LSMSParams (n + 1))
    {y : ProductIdx → MachineIdx → Fin (n + 1) → ℝ}
    {s : ProductIdx → Fin (n + 1) → ℝ}
    (hEnd : SatisfiesEndBalance P y s) (i : ProductIdx) :
    P.sInit i + ∑ t : Fin (n + 1), y i (lastMachine i) t =
      P.totalDemand i + s i (Fin.last n) := by
  have hDiff : ∀ t : Fin (n + 1),
      y i (lastMachine i) t - P.d i t = s i t - prevPeriodVal (P.sInit i) (s i) t := by
    intro t
    have ht := hEnd i t
    rw [prevEndInv_def] at ht
    linarith
  have hSum :
      ∑ t : Fin (n + 1), (y i (lastMachine i) t - P.d i t) =
        s i (Fin.last n) - P.sInit i := by
    calc
      ∑ t : Fin (n + 1), (y i (lastMachine i) t - P.d i t)
          = ∑ t : Fin (n + 1), (s i t - prevPeriodVal (P.sInit i) (s i) t) := by
            refine Finset.sum_congr rfl fun t _ ↦ hDiff t
      _ = s i (Fin.last n) - P.sInit i := sum_sub_prevPeriodVal (P.sInit i) (s i)
  rw [Finset.sum_sub_distrib, ← LSMSParams.totalDemand_def] at hSum
  linarith

/-- Under zero initial and terminal end-item inventory, total finished production of product $i$
on its terminal machine $m^*(i)$ across the planning horizon equals total demand
$\sum_{t \in \mathbf{T}} d_{it}$. -/
theorem sum_lastMachine_production_eq_totalDemand
    {n : ℕ} (P : LSMSParams (n + 1))
    {y : ProductIdx → MachineIdx → Fin (n + 1) → ℝ}
    {s : ProductIdx → Fin (n + 1) → ℝ}
    (hEnd : SatisfiesEndBalance P y s) (i : ProductIdx)
    (hInit : P.sInit i = 0) (hTerm : s i (Fin.last n) = 0) :
    ∑ t : Fin (n + 1), y i (lastMachine i) t = P.totalDemand i := by
  have h := sum_lastMachine_production_eq_totalDemand_add_terminal_endInv P hEnd i
  linarith

/-- Horizon-wide WIP conservation law for Non-Chemical Plaque ($i = 2$): summing constraint (6)
across all $n + 1$ periods relates total PL1 production, total CM production, and boundary WIP
inventories. -/
theorem sum_nonChemPlaque_wip_conservation
    {n : ℕ} (P : LSMSParams (n + 1))
    {y : ProductIdx → MachineIdx → Fin (n + 1) → ℝ}
    {u : ProductIdx → Fin (n + 1) → ℝ}
    (hWip : SatisfiesWipBalanceNonChemPlaque P y u) :
    P.uInit nonChemPlaque + ∑ t : Fin (n + 1), y nonChemPlaque pl1 t =
      (∑ t : Fin (n + 1), y nonChemPlaque cm t) + u nonChemPlaque (Fin.last n) := by
  have hDiff : ∀ t : Fin (n + 1),
      y nonChemPlaque pl1 t - y nonChemPlaque cm t =
        u nonChemPlaque t - prevPeriodVal (P.uInit nonChemPlaque) (u nonChemPlaque) t := by
    intro t
    have ht := hWip t
    rw [prevWipInv_def] at ht
    linarith
  have hSum :
      ∑ t : Fin (n + 1), (y nonChemPlaque pl1 t - y nonChemPlaque cm t) =
        u nonChemPlaque (Fin.last n) - P.uInit nonChemPlaque := by
    calc
      ∑ t : Fin (n + 1), (y nonChemPlaque pl1 t - y nonChemPlaque cm t)
          = ∑ t : Fin (n + 1),
              (u nonChemPlaque t -
                prevPeriodVal (P.uInit nonChemPlaque) (u nonChemPlaque) t) := by
            refine Finset.sum_congr rfl fun t _ ↦ hDiff t
      _ = u nonChemPlaque (Fin.last n) - P.uInit nonChemPlaque :=
          sum_sub_prevPeriodVal (P.uInit nonChemPlaque) (u nonChemPlaque)
  rw [Finset.sum_sub_distrib] at hSum
  linarith

/-- Horizon-wide WIP conservation law for Chemical Plaque ($i = 4$): summing constraint (7)
across all $n + 1$ periods relates total PL2 production, total CM production, and boundary WIP
inventories. -/
theorem sum_chemPlaque_wip_conservation
    {n : ℕ} (P : LSMSParams (n + 1))
    {y : ProductIdx → MachineIdx → Fin (n + 1) → ℝ}
    {u : ProductIdx → Fin (n + 1) → ℝ}
    (hWip : SatisfiesWipBalanceChemPlaque P y u) :
    P.uInit chemPlaque + ∑ t : Fin (n + 1), y chemPlaque pl2 t =
      (∑ t : Fin (n + 1), y chemPlaque cm t) + u chemPlaque (Fin.last n) := by
  have hDiff : ∀ t : Fin (n + 1),
      y chemPlaque pl2 t - y chemPlaque cm t =
        u chemPlaque t - prevPeriodVal (P.uInit chemPlaque) (u chemPlaque) t := by
    intro t
    have ht := hWip t
    rw [prevWipInv_def] at ht
    linarith
  have hSum :
      ∑ t : Fin (n + 1), (y chemPlaque pl2 t - y chemPlaque cm t) =
        u chemPlaque (Fin.last n) - P.uInit chemPlaque := by
    calc
      ∑ t : Fin (n + 1), (y chemPlaque pl2 t - y chemPlaque cm t)
          = ∑ t : Fin (n + 1),
              (u chemPlaque t - prevPeriodVal (P.uInit chemPlaque) (u chemPlaque) t) := by
            refine Finset.sum_congr rfl fun t _ ↦ hDiff t
      _ = u chemPlaque (Fin.last n) - P.uInit chemPlaque :=
          sum_sub_prevPeriodVal (P.uInit chemPlaque) (u chemPlaque)
  rw [Finset.sum_sub_distrib] at hSum
  linarith

/-- Horizon-wide production conservation across all product-machine pairs (Section 4,
`main.tex:475`): under zero initial and terminal end-item and WIP inventories, every feasible
LSMS schedule satisfies $\sum_{t \in \mathbf{T}} y_{imt} = \left(\sum_{t \in \mathbf{T}}
d_{it}\right) \mathbf{A}_{im}$ for all $i \in \mathbf{I}$ and $m \in \mathbf{M}$. -/
theorem sum_production_eq_totalDemand_mul_routeMatrix
    {n : ℕ} (P : LSMSParams (n + 1)) {sol : LSMSSolution (n + 1)}
    (hFeas : IsLSMSFeasible P sol)
    (hsInit : ∀ i, P.sInit i = 0) (hsTerm : ∀ i, sol.s i (Fin.last n) = 0)
    (huInit : ∀ i, P.uInit i = 0) (huTerm : ∀ i, sol.u i (Fin.last n) = 0)
    (i : ProductIdx) (m : MachineIdx) :
    ∑ t : Fin (n + 1), sol.y i m t = P.totalDemand i * routeMatrix i m := by
  have hEnd := fun j ↦ sum_lastMachine_production_eq_totalDemand P hFeas.2.2.2.1 j
    (hsInit j) (hsTerm j)
  have hWip2 := sum_nonChemPlaque_wip_conservation P hFeas.2.2.2.2.1
  have hWip4 := sum_chemPlaque_wip_conservation P hFeas.2.2.2.2.2.1
  have hFlow := hFeas.2.2.1
  have hZero : ∀ j k, routeMatrix j k = 0 → ∑ t : Fin (n + 1), sol.y j k t = 0 := by
    intro j k hr
    refine Finset.sum_eq_zero fun t _ ↦
      production_eq_zero_of_routeMatrix_eq_zero P hFeas.2.1
        hFeas.2.2.2.2.2.2.2.2.2.2.1 hr t
  fin_cases i <;> fin_cases m
  · simpa [nonChemCylinder_def, pl1_def] using hEnd nonChemCylinder
  · simpa [nonChemCylinder_def, pl2_def] using
      hZero nonChemCylinder pl2 routeMatrix_nonChemCylinder_pl2
  · simpa [nonChemCylinder_def, cm_def] using
      hZero nonChemCylinder cm routeMatrix_nonChemCylinder_cm
  · have hcm : ∑ t : Fin (n + 1), sol.y nonChemPlaque cm t = P.totalDemand nonChemPlaque := by
      simpa using hEnd nonChemPlaque
    have h1 : ∑ t : Fin (n + 1), sol.y nonChemPlaque pl1 t = P.totalDemand nonChemPlaque := by
      linarith [huInit nonChemPlaque, huTerm nonChemPlaque]
    simpa [nonChemPlaque_def, pl1_def] using h1
  · simpa [nonChemPlaque_def, pl2_def] using
      hZero nonChemPlaque pl2 routeMatrix_nonChemPlaque_pl2
  · simpa [nonChemPlaque_def, cm_def] using hEnd nonChemPlaque
  · have h2 : ∑ t : Fin (n + 1), sol.y chemCylinder pl2 t = P.totalDemand chemCylinder := by
      simpa using hEnd chemCylinder
    have h1 : ∑ t : Fin (n + 1), sol.y chemCylinder pl1 t = P.totalDemand chemCylinder := by
      linarith [hFlow.1]
    simpa [chemCylinder_def, pl1_def] using h1
  · simpa [chemCylinder_def, pl2_def] using hEnd chemCylinder
  · simpa [chemCylinder_def, cm_def] using
      hZero chemCylinder cm routeMatrix_chemCylinder_cm
  · have hcm : ∑ t : Fin (n + 1), sol.y chemPlaque cm t = P.totalDemand chemPlaque := by
      simpa using hEnd chemPlaque
    have h2 : ∑ t : Fin (n + 1), sol.y chemPlaque pl2 t = P.totalDemand chemPlaque := by
      linarith [huInit chemPlaque, huTerm chemPlaque]
    have h1 : ∑ t : Fin (n + 1), sol.y chemPlaque pl1 t = P.totalDemand chemPlaque := by
      linarith [hFlow.2]
    simpa [chemPlaque_def, pl1_def] using h1
  · have hcm : ∑ t : Fin (n + 1), sol.y chemPlaque cm t = P.totalDemand chemPlaque := by
      simpa using hEnd chemPlaque
    have h2 : ∑ t : Fin (n + 1), sol.y chemPlaque pl2 t = P.totalDemand chemPlaque := by
      linarith [huInit chemPlaque, huTerm chemPlaque]
    simpa [chemPlaque_def, pl2_def] using h2
  · simpa [chemPlaque_def, cm_def] using hEnd chemPlaque

/-- Single-machine, single-period bilinear capacity load function
$(y, v) \mapsto \sum_{i \in \mathbf{I}} y_i \cdot v$ appearing on the left-hand side of
constraint (2). -/
def bilinearCapacityLoad (p : (ProductIdx → ℝ) × ℝ) : ℝ :=
  ∑ i : ProductIdx, p.1 i * p.2

lemma bilinearCapacityLoad_def (p : (ProductIdx → ℝ) × ℝ) :
    bilinearCapacityLoad p = ∑ i : ProductIdx, p.1 i * p.2 := rfl

/-- The bilinear capacity load factors as $\left(\sum_{i \in \mathbf{I}} y_i\right) v$. -/
theorem bilinearCapacityLoad_eq_sum_mul (p : (ProductIdx → ℝ) × ℝ) :
    bilinearCapacityLoad p = (∑ i : ProductIdx, p.1 i) * p.2 := by
  rw [bilinearCapacityLoad_def, Finset.sum_mul]

/-- The bilinear capacity constraint function $(y, v) \mapsto \sum_{i \in \mathbf{I}} y_i v$ of
constraint (2) is not convex on the nonnegative orthant
$\{(y, v) \mid (\forall i, y_i \ge 0) \land v \ge 0\}$. -/
theorem not_convexOn_bilinearCapacityLoad_nonneg :
    ¬ ConvexOn ℝ {p : (ProductIdx → ℝ) × ℝ | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2}
        bilinearCapacityLoad := by
  intro hConv
  let p₁ : (ProductIdx → ℝ) × ℝ := (fun i ↦ if i = 0 then 2 else 0, 0)
  let p₂ : (ProductIdx → ℝ) × ℝ := (fun _ ↦ 0, 2)
  have hp₁ : p₁ ∈ {p : (ProductIdx → ℝ) × ℝ | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2} := by
    refine ⟨fun i ↦ ?_, by norm_num⟩
    dsimp [p₁]
    split_ifs <;> norm_num
  have hp₂ : p₂ ∈ {p : (ProductIdx → ℝ) × ℝ | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2} := by
    refine ⟨fun _ ↦ by norm_num, by norm_num⟩
  have Nineq := hConv.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hval₁ : bilinearCapacityLoad p₁ = 0 := by
    simp [bilinearCapacityLoad_def, p₁]
  have hval₂ : bilinearCapacityLoad p₂ = 0 := by
    simp [bilinearCapacityLoad_def, p₂]
  have hmid : bilinearCapacityLoad ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) = 1 := by
    rw [bilinearCapacityLoad_eq_sum_mul]
    have hsum :
        (∑ i : ProductIdx, (((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1 i)) = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [p₁, p₂]
      norm_num
    have hv : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = 1 := by
      dsimp [p₁, p₂]
      norm_num
    rw [hsum, hv, mul_one]
  rw [hval₁, hval₂, hmid] at Nineq
  norm_num at Nineq

/-- The bilinear capacity constraint function $(y, v) \mapsto \sum_{i \in \mathbf{I}} y_i v$ is
not convex on the whole space. -/
theorem not_convexOn_bilinearCapacityLoad_univ :
    ¬ ConvexOn ℝ Set.univ bilinearCapacityLoad := by
  intro hConv
  exact not_convexOn_bilinearCapacityLoad_nonneg
    (hConv.subset (Set.subset_univ _) (by
      intro x hx y hy a b ha hb _
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
        add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩))

/-- The single-machine, single-period capacity sublevel set defined by constraint (2) and the
processing time bounds (8):
$$\left\{(y, v) \in (\mathbf{I} \to \mathbb{R}) \times \mathbb{R} \;\middle|\;
(\forall i, y_i \ge 0) \land v_1 \le v \le v_2 \land \sum_{i \in \mathbf{I}} y_i v \le m_t
\right\}.$$ -/
def capacitySublevelSet (mCap v₁ v₂ : ℝ) : Set ((ProductIdx → ℝ) × ℝ) :=
  {p : (ProductIdx → ℝ) × ℝ |
    (∀ i, 0 ≤ p.1 i) ∧ v₁ ≤ p.2 ∧ p.2 ≤ v₂ ∧ bilinearCapacityLoad p ≤ mCap}

/-- For any positive machine capacity $m_t > 0$ and distinct positive unit processing time
bounds $0 < v_1 < v_2$, the sublevel set of the bilinear capacity constraint (2) is not a convex
set. -/
theorem not_convex_capacitySublevelSet {mCap v₁ v₂ : ℝ}
    (hm : 0 < mCap) (hv₁ : 0 < v₁) (hv₁₂ : v₁ < v₂) :
    ¬ Convex ℝ (capacitySublevelSet mCap v₁ v₂) := by
  intro hConv
  have hv₂ : 0 < v₂ := lt_trans hv₁ hv₁₂
  let p₁ : (ProductIdx → ℝ) × ℝ :=
    (fun i ↦ if i = 0 then mCap / v₁ else 0, v₁)
  let p₂ : (ProductIdx → ℝ) × ℝ :=
    (fun i ↦ if i = 0 then mCap / v₂ else 0, v₂)
  have hload₁ : bilinearCapacityLoad p₁ = mCap := by
    rw [bilinearCapacityLoad_eq_sum_mul, Fin.sum_univ_four]
    dsimp [p₁]
    have hv₁_ne : v₁ ≠ 0 := ne_of_gt hv₁
    field_simp [hv₁_ne]
    ring
  have hload₂ : bilinearCapacityLoad p₂ = mCap := by
    rw [bilinearCapacityLoad_eq_sum_mul, Fin.sum_univ_four]
    dsimp [p₂]
    have hv₂_ne : v₂ ≠ 0 := ne_of_gt hv₂
    field_simp [hv₂_ne]
    ring
  have hp₁ : p₁ ∈ capacitySublevelSet mCap v₁ v₂ := by
    refine ⟨fun i ↦ ?_, le_rfl, le_of_lt hv₁₂, le_of_eq hload₁⟩
    dsimp [p₁]
    split_ifs
    · exact div_nonneg (le_of_lt hm) (le_of_lt hv₁)
    · norm_num
  have hp₂ : p₂ ∈ capacitySublevelSet mCap v₁ v₂ := by
    refine ⟨fun i ↦ ?_, le_of_lt hv₁₂, le_rfl, le_of_eq hload₂⟩
    dsimp [p₂]
    split_ifs
    · exact div_nonneg (le_of_lt hm) (le_of_lt hv₂)
    · norm_num
  have hmid_mem := hConv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid_le : bilinearCapacityLoad ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ≤ mCap :=
    hmid_mem.2.2.2
  have hmid_eq :
      bilinearCapacityLoad ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) - mCap =
        mCap * (v₂ - v₁) ^ 2 / (4 * v₁ * v₂) := by
    rw [bilinearCapacityLoad_eq_sum_mul, Fin.sum_univ_four]
    dsimp [p₁, p₂]
    have hv₁_ne : v₁ ≠ 0 := ne_of_gt hv₁
    have hv₂_ne : v₂ ≠ 0 := ne_of_gt hv₂
    field_simp [hv₁_ne, hv₂_ne]
    ring
  have hdiff_pos : 0 < mCap * (v₂ - v₁) ^ 2 / (4 * v₁ * v₂) := by
    have hsub : 0 < v₂ - v₁ := sub_pos.mpr hv₁₂
    positivity
  linarith

/-- If an LSMS instance $P$ admits two feasible solutions `sol₁` and `sol₂` that saturate the
capacity constraint (2) on some machine $m$ in some period $t$ at two distinct positive unit
processing times $v_{mt}^{(1)} \ne v_{mt}^{(2)}$ with positive capacity $m_t > 0$, then the full
LSMS feasible set `lsmsFeasibleSet P` is not convex. -/
theorem not_convex_lsmsFeasibleSet_of_tight_pair (P : LSMSParams T)
    {sol₁ sol₂ : LSMSSolution T}
    (hFeas₁ : IsLSMSFeasible P sol₁) (hFeas₂ : IsLSMSFeasible P sol₂)
    (m : MachineIdx) (t : Fin T)
    (hm : 0 < P.mCap t)
    (hv₁ : 0 < sol₁.v m t) (hv₂ : 0 < sol₂.v m t)
    (hne : sol₁.v m t ≠ sol₂.v m t)
    (hTight₁ : ∑ i : ProductIdx, sol₁.y i m t * sol₁.v m t = P.mCap t)
    (hTight₂ : ∑ i : ProductIdx, sol₂.y i m t * sol₂.v m t = P.mCap t) :
    ¬ Convex ℝ (lsmsFeasibleSet P) := by
  intro hConv
  have hmem₁ : sol₁.toTuple ∈ lsmsFeasibleSet P := by
    simpa [mem_lsmsFeasibleSet_iff] using hFeas₁
  have hmem₂ : sol₂.toTuple ∈ lsmsFeasibleSet P := by
    simpa [mem_lsmsFeasibleSet_iff] using hFeas₂
  have hmid_mem := hConv hmem₁ hmem₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [mem_lsmsFeasibleSet_iff] at hmid_mem
  have hCapMid :
      ∑ i : ProductIdx,
        (((1 / 2 : ℝ) • sol₁.toTuple + (1 / 2 : ℝ) • sol₂.toTuple).1 i m t) *
          (((1 / 2 : ℝ) • sol₁.toTuple + (1 / 2 : ℝ) • sol₂.toTuple).2.2.2 m t) ≤
        P.mCap t := hmid_mem.1 m t
  let Y₁ : ℝ := ∑ i : ProductIdx, sol₁.y i m t
  let Y₂ : ℝ := ∑ i : ProductIdx, sol₂.y i m t
  have hY₁ : Y₁ * sol₁.v m t = P.mCap t := by
    dsimp [Y₁]
    rw [Finset.sum_mul]
    exact hTight₁
  have hY₂ : Y₂ * sol₂.v m t = P.mCap t := by
    dsimp [Y₂]
    rw [Finset.sum_mul]
    exact hTight₂
  have hMidSum :
      (∑ i : ProductIdx,
        (((1 / 2 : ℝ) • sol₁.toTuple + (1 / 2 : ℝ) • sol₂.toTuple).1 i m t) *
          (((1 / 2 : ℝ) • sol₁.toTuple + (1 / 2 : ℝ) • sol₂.toTuple).2.2.2 m t)) =
        ((Y₁ + Y₂) / 2) * ((sol₁.v m t + sol₂.v m t) / 2) := by
    rw [← Finset.sum_mul]
    congr 1
    · dsimp [Y₁, Y₂, LSMSSolution.toTuple]
      rw [← Finset.sum_add_distrib]
      have hfactor :
          (∑ x : ProductIdx, (1 / 2 * sol₁.y x m t + 1 / 2 * sol₂.y x m t)) =
            (1 / 2 : ℝ) * ∑ x : ProductIdx, (sol₁.y x m t + sol₂.y x m t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor]
      ring
    · dsimp [LSMSSolution.toTuple]
      ring
  have hIdent :
      ((Y₁ + Y₂) / 2) * ((sol₁.v m t + sol₂.v m t) / 2) - P.mCap t =
        P.mCap t * (sol₂.v m t - sol₁.v m t) ^ 2 / (4 * sol₁.v m t * sol₂.v m t) := by
    have hv₁_ne : sol₁.v m t ≠ 0 := ne_of_gt hv₁
    have hv₂_ne : sol₂.v m t ≠ 0 := ne_of_gt hv₂
    have hY₁_eq : Y₁ = P.mCap t / sol₁.v m t := (eq_div_iff hv₁_ne).mpr hY₁
    have hY₂_eq : Y₂ = P.mCap t / sol₂.v m t := (eq_div_iff hv₂_ne).mpr hY₂
    rw [hY₁_eq, hY₂_eq]
    field_simp [hv₁_ne, hv₂_ne]
    ring
  have hSqPos : 0 < (sol₂.v m t - sol₁.v m t) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr ( Ne.symm hne))
  have hPos :
      0 < P.mCap t * (sol₂.v m t - sol₁.v m t) ^ 2 / (4 * sol₁.v m t * sol₂.v m t) := by
    positivity
  linarith

/-- The bilinear capacity constraint function $(y, v) \mapsto \sum_{i \in \mathbf{I}} y_i v$ of
constraint (2) is nonlinear (not represented by any affine map), formalizing the nonlinearity
clause of Lemma 1 (`main.tex:315-318`). -/
theorem not_exists_affineMap_bilinearCapacityLoad :
    ¬ ∃ f : ((ProductIdx → ℝ) × ℝ) →ᵃ[ℝ] ℝ, ∀ p, bilinearCapacityLoad p = f p := by
  rintro ⟨f, hf⟩
  apply not_convexOn_bilinearCapacityLoad_univ
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b _ _ hab ↦ ?_⟩
  rw [hf, hf, hf]
  have hcomb : a • p₁ + b • p₂ = a • (p₁ -ᵥ p₂) +ᵥ p₂ := by
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · change a * p₁.1 i + b * p₂.1 i = a * (p₁.1 i - p₂.1 i) + p₂.1 i
      have := congrArg (· * p₂.1 i) hab; linarith
    · change a * p₁.2 + b * p₂.2 = a * (p₁.2 - p₂.2) + p₂.2
      have := congrArg (· * p₂.2) hab; linarith
  have hmap : f (a • p₁ + b • p₂) = a * f p₁ + b * f p₂ := by
    rw [hcomb, AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub, vadd_eq_add, smul_eq_mul,
      vsub_eq_sub]
    have := congrArg (· * f p₂) hab
    linarith
  exact le_of_eq hmap

/-- Full-space bilinear capacity load function $(y, s, u, v) \mapsto \sum_{i \in \mathbf{I}}
y_{imt} v_{mt}$ on `LSMSTuple T` for machine $m$ in period $t$. -/
def lsmsCapacityLoad (m : MachineIdx) (t : Fin T) (x : LSMSTuple T) : ℝ :=
  ∑ i : ProductIdx, x.1 i m t * x.2.2.2 m t

lemma lsmsCapacityLoad_def (m : MachineIdx) (t : Fin T) (x : LSMSTuple T) :
    lsmsCapacityLoad m t x = ∑ i : ProductIdx, x.1 i m t * x.2.2.2 m t := rfl

private def embedCapacitySlice (m : MachineIdx) (t : Fin T) :
    ((ProductIdx → ℝ) × ℝ) →ₗ[ℝ] LSMSTuple T where
  toFun p :=
    (fun i m' t' ↦ if m' = m ∧ t' = t then p.1 i else 0,
     fun _ _ ↦ 0,
     fun _ _ ↦ 0,
     fun m' t' ↦ if m' = m ∧ t' = t then p.2 else 0)
  map_add' p q := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i m' t'; dsimp; split_ifs <;> simp
    · funext i t'; simp
    · funext i t'; simp
    · funext m' t'; dsimp; split_ifs <;> simp
  map_smul' a p := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i m' t'; dsimp; split_ifs <;> simp
    · funext i t'; simp
    · funext i t'; simp
    · funext m' t'; dsimp; split_ifs <;> simp

private lemma lsmsCapacityLoad_embedCapacitySlice (m : MachineIdx) (t : Fin T)
    (p : (ProductIdx → ℝ) × ℝ) :
    lsmsCapacityLoad m t (embedCapacitySlice m t p) = bilinearCapacityLoad p := by
  simp [lsmsCapacityLoad_def, bilinearCapacityLoad_def, embedCapacitySlice]

/-- Full-space non-convexity of constraint (2) on the nonnegative decision-variable orthant of
`LSMSTuple T` (Lemma 1, `main.tex:315-318`). -/
theorem not_convexOn_lsmsCapacityLoad_nonneg (m : MachineIdx) (t : Fin T) :
    ¬ ConvexOn ℝ {x : LSMSTuple T |
        (∀ i m' t', 0 ≤ x.1 i m' t') ∧ (∀ m' t', 0 ≤ x.2.2.2 m' t')}
        (lsmsCapacityLoad m t) := by
  intro hConv
  apply not_convexOn_bilinearCapacityLoad_nonneg
  refine ⟨?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb _
    exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp₁.1 i)) (mul_nonneg hb (hp₂.1 i)),
      add_nonneg (mul_nonneg ha hp₁.2) (mul_nonneg hb hp₂.2)⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hmem : ∀ p, ((∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2) →
        embedCapacitySlice m t p ∈ {x : LSMSTuple T |
          (∀ i m' t', 0 ≤ x.1 i m' t') ∧ (∀ m' t', 0 ≤ x.2.2.2 m' t')} := by
      intro p hp
      refine ⟨fun i m' t' ↦ ?_, fun m' t' ↦ ?_⟩
      · dsimp [embedCapacitySlice]; split_ifs; exacts [hp.1 i, le_rfl]
      · dsimp [embedCapacitySlice]; split_ifs; exacts [hp.2, le_rfl]
    have hineq := hConv.2 (hmem p₁ hp₁) (hmem p₂ hp₂) ha hb hab
    rw [← map_smul, ← map_smul, ← map_add,
      lsmsCapacityLoad_embedCapacitySlice, lsmsCapacityLoad_embedCapacitySlice,
      lsmsCapacityLoad_embedCapacitySlice] at hineq
    exact hineq

/-- Full-space nonlinearity of constraint (2) on `LSMSTuple T` (Lemma 1, `main.tex:315-318`). -/
theorem not_exists_affineMap_lsmsCapacityLoad (m : MachineIdx) (t : Fin T) :
    ¬ ∃ f : LSMSTuple T →ᵃ[ℝ] ℝ, ∀ x, lsmsCapacityLoad m t x = f x := by
  rintro ⟨f, hf⟩
  apply not_exists_affineMap_bilinearCapacityLoad
  refine ⟨f.comp (embedCapacitySlice m t).toAffineMap, fun p ↦ ?_⟩
  rw [← lsmsCapacityLoad_embedCapacitySlice m t p, hf]
  rfl

/-- Tight-pair non-convexity for the per-period-flow LSMS feasible set
`lsmsPerPeriodFeasibleSet P`. -/
theorem not_convex_lsmsPerPeriodFeasibleSet_of_tight_pair (P : LSMSParams T)
    {sol₁ sol₂ : LSMSSolution T}
    (hFeas₁ : IsLSMSFeasiblePerPeriod P sol₁) (hFeas₂ : IsLSMSFeasiblePerPeriod P sol₂)
    (m : MachineIdx) (t : Fin T)
    (hm : 0 < P.mCap t)
    (hv₁ : 0 < sol₁.v m t) (hv₂ : 0 < sol₂.v m t)
    (hne : sol₁.v m t ≠ sol₂.v m t)
    (hTight₁ : ∑ i : ProductIdx, sol₁.y i m t * sol₁.v m t = P.mCap t)
    (hTight₂ : ∑ i : ProductIdx, sol₂.y i m t * sol₂.v m t = P.mCap t) :
    ¬ Convex ℝ (lsmsPerPeriodFeasibleSet P) := by
  intro hConv
  have hmem₁ : sol₁.toTuple ∈ lsmsPerPeriodFeasibleSet P := by
    simpa [mem_lsmsPerPeriodFeasibleSet_iff] using hFeas₁
  have hmem₂ : sol₂.toTuple ∈ lsmsPerPeriodFeasibleSet P := by
    simpa [mem_lsmsPerPeriodFeasibleSet_iff] using hFeas₂
  have hmid := hConv hmem₁ hmem₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hCapMid :
      ∑ i : ProductIdx,
        (((1 / 2 : ℝ) • sol₁.toTuple + (1 / 2 : ℝ) • sol₂.toTuple).1 i m t) *
          (((1 / 2 : ℝ) • sol₁.toTuple + (1 / 2 : ℝ) • sol₂.toTuple).2.2.2 m t) ≤
        P.mCap t := hmid.1.1 m t
  let Y₁ : ℝ := ∑ i : ProductIdx, sol₁.y i m t
  let Y₂ : ℝ := ∑ i : ProductIdx, sol₂.y i m t
  have hY₁ : Y₁ * sol₁.v m t = P.mCap t := by rw [Finset.sum_mul]; exact hTight₁
  have hY₂ : Y₂ * sol₂.v m t = P.mCap t := by rw [Finset.sum_mul]; exact hTight₂
  have hMidSum :
      (∑ i : ProductIdx,
        (((1 / 2 : ℝ) • sol₁.toTuple + (1 / 2 : ℝ) • sol₂.toTuple).1 i m t) *
          (((1 / 2 : ℝ) • sol₁.toTuple + (1 / 2 : ℝ) • sol₂.toTuple).2.2.2 m t)) =
        ((Y₁ + Y₂) / 2) * ((sol₁.v m t + sol₂.v m t) / 2) := by
    rw [← Finset.sum_mul]
    congr 1
    · dsimp [Y₁, Y₂, LSMSSolution.toTuple]
      rw [← Finset.sum_add_distrib]
      have hfactor :
          (∑ x : ProductIdx, (1 / 2 * sol₁.y x m t + 1 / 2 * sol₂.y x m t)) =
            (1 / 2 : ℝ) * ∑ x : ProductIdx, (sol₁.y x m t + sol₂.y x m t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor]; ring
    · dsimp [LSMSSolution.toTuple]; ring
  have hIdent :
      ((Y₁ + Y₂) / 2) * ((sol₁.v m t + sol₂.v m t) / 2) - P.mCap t =
        P.mCap t * (sol₂.v m t - sol₁.v m t) ^ 2 / (4 * sol₁.v m t * sol₂.v m t) := by
    have hv₁_ne : sol₁.v m t ≠ 0 := ne_of_gt hv₁
    have hv₂_ne : sol₂.v m t ≠ 0 := ne_of_gt hv₂
    have hY₁_eq : Y₁ = P.mCap t / sol₁.v m t := (eq_div_iff hv₁_ne).mpr hY₁
    have hY₂_eq : Y₂ = P.mCap t / sol₂.v m t := (eq_div_iff hv₂_ne).mpr hY₂
    rw [hY₁_eq, hY₂_eq]; field_simp [hv₁_ne, hv₂_ne]; ring
  have hSqPos : 0 < (sol₂.v m t - sol₁.v m t) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  have hPos :
      0 < P.mCap t * (sol₂.v m t - sol₁.v m t) ^ 2 / (4 * sol₁.v m t * sol₂.v m t) := by
    positivity
  linarith

end Papers.arxiv_2205_07524

end
