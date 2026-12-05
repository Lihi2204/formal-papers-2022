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

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2205_07524.LSMSModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1): Linear Programming Subproblems (`SP₁` and `SP₂`)

This module formalizes the two linear programming subproblems of Section 3.2 of Mustafa Kaan
Topaloglu and Banu Kabakulak, *A Two-Phase Method for Production Planning and Machine Speed
Optimization Problem* (`arXiv:2205.07524v1`):

* **Subproblem 1 ($\text{SP}_1$, Equations (12)–(13))**: linear programming subproblem in
  $(y_{imt}, s_{it}, u_{it})$ with fixed unit processing times $\hat{v}_{mt}$ (`SP1Vars`,
  `sp1Objective`, `sp1ObjectiveAffine`, `sp1CapacityLinear`). Both the literal compiled
  constraint set (`IsSP1FeasibleLiteral`, `main.tex:346-352`) and the repaired constraint set
  including constraints (3) and (11) (`IsSP1Feasible`; see `README.md#formalization-notes`) are
  formalized, along
  with polyhedral convexity (`convex_sp1FeasibleSet`), objective affinity/convexity
  (`sp1Objective_affine_combo`, `convexOn_sp1Objective`), compactness of the feasible region
  (`isCompact_sp1FeasibleSet`), and existence of an exact global minimizer
  (`exists_isMinOn_sp1Objective`).
* **Subproblem 2 ($\text{SP}_2$, Equations (14)–(18))**: linear programming subproblem in
  $(v_{mt}, s_{it}, u_{it})$ with fixed production quantities $\hat{y}_{imt}$ (`SP2Vars`,
  `sp2Objective`, `sp2ObjectiveAffine`, `sp2CapacityLinear`). Both the literal compiled
  constraint set (`IsSP2FeasibleLiteral`, `main.tex:357-365`) and the repaired constraint set
  including constraint (11) (`IsSP2Feasible`; see `README.md#formalization-notes`) are formalized,
  together with
  polyhedral convexity (`convex_sp2FeasibleSet`), objective affinity/convexity
  (`sp2Objective_affine_combo`, `convexOn_sp2Objective`), uniqueness of inventory trajectories
  (`sp2_inventories_unique`), and the exact closed-form global optimizer
  $v_{mt}^* = \min(v_m^{\max}, m_t / \sum_{i \in \mathbf{I}} \hat{y}_{imt})$
  (`sp2OptimalSpeed`, `isSP2Feasible_sp2OptimalSpeed`, `sp2Objective_sp2OptimalSpeed_le`,
  `exists_isMinOn_sp2Objective`).
* **LSMS Coupling Equivalences**: exact characterization of full LSMS feasibility via
  $\text{SP}_1$ and $\text{SP}_2$ (`isLSMSFeasible_iff_sp1_and_speedBounds`,
  `isLSMSFeasible_iff_sp1_and_sp2`).

## Main declarations

* `Papers.arxiv_2205_07524.SP1Vars`, `Papers.arxiv_2205_07524.sp1Objective`,
  `Papers.arxiv_2205_07524.sp1ObjectiveAffine`, `Papers.arxiv_2205_07524.sp1CapacityLinear`,
  `Papers.arxiv_2205_07524.IsSP1FeasibleLiteral`, `Papers.arxiv_2205_07524.IsSP1Feasible`,
  `Papers.arxiv_2205_07524.convex_sp1FeasibleSet`,
  `Papers.arxiv_2205_07524.isCompact_sp1FeasibleSet`,
  `Papers.arxiv_2205_07524.exists_isMinOn_sp1Objective`.
* `Papers.arxiv_2205_07524.SP2Vars`, `Papers.arxiv_2205_07524.sp2Objective`,
  `Papers.arxiv_2205_07524.sp2ObjectiveAffine`, `Papers.arxiv_2205_07524.sp2CapacityLinear`,
  `Papers.arxiv_2205_07524.IsSP2FeasibleLiteral`, `Papers.arxiv_2205_07524.IsSP2Feasible`,
  `Papers.arxiv_2205_07524.convex_sp2FeasibleSet`,
  `Papers.arxiv_2205_07524.sp2_inventories_unique`,
  `Papers.arxiv_2205_07524.sp2OptimalSpeed`,
  `Papers.arxiv_2205_07524.sp2Objective_sp2OptimalSpeed_le`,
  `Papers.arxiv_2205_07524.exists_isMinOn_sp2Objective`.
* `Papers.arxiv_2205_07524.isLSMSFeasible_iff_sp1_and_speedBounds`,
  `Papers.arxiv_2205_07524.isLSMSFeasible_iff_sp1_and_sp2`.

## Source correspondence

* Section 3.2, Equations (12)–(13) (, ,
  `main.tex:346-354`): Subproblem 1 ($\text{SP}_1$) formulation and linearity/convexity.
* Section 3.2, Equations (14)–(18) (–,
  `main.tex:357-367`): Subproblem 2 ($\text{SP}_2$) formulation, linearity/convexity, and
  closed-form optimizer.

## Formalization Notes

* Compiled $\text{SP}_1$ (`main.tex:351`) omits constraints (3) and (11), and compiled
  $\text{SP}_2$ (`main.tex:364`) omits constraint (11). Both literal (`IsSP1FeasibleLiteral`,
  `IsSP2FeasibleLiteral`) and repaired (`IsSP1Feasible`, `IsSP2Feasible`) predicates are
  provided; counterexamples for the literal formulations are proved in `SourceDiscrepancies.lean`
  (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2205_07524

variable {T : ℕ}

/-- Decision variable tuple $(y, s, u)$ for Subproblem 1 ($\text{SP}_1$) over $T$ periods. -/
abbrev SP1Vars (T : ℕ) : Type :=
  (ProductIdx → MachineIdx → Fin T → ℝ) ×
    (ProductIdx → Fin T → ℝ) ×
    (ProductIdx → Fin T → ℝ)

/-- Decision variable tuple $(v, s, u)$ for Subproblem 2 ($\text{SP}_2$) over $T$ periods. -/
abbrev SP2Vars (T : ℕ) : Type :=
  (MachineIdx → Fin T → ℝ) ×
    (ProductIdx → Fin T → ℝ) ×
    (ProductIdx → Fin T → ℝ)

/-- Objective function (12) of Subproblem 1 ($\text{SP}_1$) with fixed
unit processing time parameter $\hat{v}_{mt}$. -/
def sp1Objective (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) (x : SP1Vars T) : ℝ :=
  vaoCost P x.1 + holdingAndTransportCost P x.2.1 x.2.2 - speedPenalty P vHat

lemma sp1Objective_def (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) (x : SP1Vars T) :
    sp1Objective P vHat x =
      vaoCost P x.1 + holdingAndTransportCost P x.2.1 x.2.2 - speedPenalty P vHat := rfl

/-- The objective of $\text{SP}_1$ at parameter $\hat{v}$ coincides with the full LSMS objective
at $(y, s, u, \hat{v})$. -/
@[simp]
theorem sp1Objective_eq_lsmsObjective (P : LSMSParams T)
    (vHat : MachineIdx → Fin T → ℝ) (x : SP1Vars T) :
    sp1Objective P vHat x = lsmsObjective P ⟨x.1, x.2.1, x.2.2, vHat⟩ := rfl

/-- Linearized capacity constraint functional $x \mapsto \sum_{i \in \mathbf{I}} y_{imt}
\hat{v}_{mt}$ of Equation (13) in Subproblem 1 ($\text{SP}_1$). -/
def sp1CapacityLinear (vHat : MachineIdx → Fin T → ℝ) (m : MachineIdx) (t : Fin T) :
    SP1Vars T →ₗ[ℝ] ℝ where
  toFun x := ∑ i : ProductIdx, x.1 i m t * vHat m t
  map_add' x₁ x₂ := by
    simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
lemma sp1CapacityLinear_apply (vHat : MachineIdx → Fin T → ℝ) (m : MachineIdx) (t : Fin T)
    (x : SP1Vars T) :
    sp1CapacityLinear vHat m t x = ∑ i : ProductIdx, x.1 i m t * vHat m t := rfl

/-- Literal feasibility predicate for compiled Subproblem 1 ($\text{SP}_1$, `main.tex:346-352`),
listing constraint (13) together with constraints (4)–(7), (9)–(10), and nonnegativity (omitting
constraints (3) and (11); see `README.md#formalization-notes`). -/
def IsSP1FeasibleLiteral (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ)
    (x : SP1Vars T) : Prop :=
  SatisfiesCapacity P x.1 vHat ∧
    SatisfiesChemicalFlow x.1 ∧
    SatisfiesEndBalance P x.1 x.2.1 ∧
    SatisfiesWipBalanceNonChemPlaque P x.1 x.2.2 ∧
    SatisfiesWipBalanceChemPlaque P x.1 x.2.2 ∧
    SatisfiesMaxEndInv P x.2.1 ∧
    SatisfiesMaxWipInv P x.2.2 ∧
    SatisfiesNonnegativity x.1 x.2.1 x.2.2

/-- Repaired feasibility predicate for Subproblem 1 ($\text{SP}_1$) with fixed unit processing
time parameter $\hat{v}_{mt}$: linearized capacity constraint (13) together with constraints
(3)–(7), (9)–(11), and nonnegativity of $(y, s, u)$. -/
def IsSP1Feasible (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) (x : SP1Vars T) : Prop :=
  SatisfiesCapacity P x.1 vHat ∧
    SatisfiesTotalDemandBound P x.1 ∧
    SatisfiesChemicalFlow x.1 ∧
    SatisfiesEndBalance P x.1 x.2.1 ∧
    SatisfiesWipBalanceNonChemPlaque P x.1 x.2.2 ∧
    SatisfiesWipBalanceChemPlaque P x.1 x.2.2 ∧
    SatisfiesMaxEndInv P x.2.1 ∧
    SatisfiesMaxWipInv P x.2.2 ∧
    SatisfiesZeroCylinderWip x.2.2 ∧
    SatisfiesNonnegativity x.1 x.2.1 x.2.2

lemma isSP1Feasible_def (P : LSMSParams T)
    (vHat : MachineIdx → Fin T → ℝ) (x : SP1Vars T) :
    IsSP1Feasible P vHat x ↔
      SatisfiesCapacity P x.1 vHat ∧
        SatisfiesTotalDemandBound P x.1 ∧
        SatisfiesChemicalFlow x.1 ∧
        SatisfiesEndBalance P x.1 x.2.1 ∧
        SatisfiesWipBalanceNonChemPlaque P x.1 x.2.2 ∧
        SatisfiesWipBalanceChemPlaque P x.1 x.2.2 ∧
        SatisfiesMaxEndInv P x.2.1 ∧
        SatisfiesMaxWipInv P x.2.2 ∧
        SatisfiesZeroCylinderWip x.2.2 ∧
        SatisfiesNonnegativity x.1 x.2.1 x.2.2 := Iff.rfl

/-- Every repaired $\text{SP}_1$-feasible tuple satisfies the literal compiled constraints of
$\text{SP}_1$. -/
theorem IsSP1Feasible.to_literal {P : LSMSParams T} {vHat : MachineIdx → Fin T → ℝ}
    {x : SP1Vars T} (h : IsSP1Feasible P vHat x) :
    IsSP1FeasibleLiteral P vHat x :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- The feasible set of Subproblem 1 ($\text{SP}_1$) with fixed unit processing time parameter
$\hat{v}_{mt}$. -/
def sp1FeasibleSet (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) : Set (SP1Vars T) :=
  {x : SP1Vars T | IsSP1Feasible P vHat x}

@[simp]
lemma mem_sp1FeasibleSet_iff (P : LSMSParams T)
    (vHat : MachineIdx → Fin T → ℝ) (x : SP1Vars T) :
    x ∈ sp1FeasibleSet P vHat ↔ IsSP1Feasible P vHat x := Iff.rfl

private lemma prevPeriodVal_combo (x₀ : ℝ) (f g : Fin T → ℝ)
    {a b : ℝ} (hab : a + b = 1) (t : Fin T) :
    prevPeriodVal x₀ (a • f + b • g) t =
      a * prevPeriodVal x₀ f t + b * prevPeriodVal x₀ g t := by
  simp only [prevPeriodVal_def]
  split_ifs
  · calc
      x₀ = (a + b) * x₀ := by rw [hab, one_mul]
      _ = a * x₀ + b * x₀ := by ring
  · rfl

private lemma vaoCost_combo (P : LSMSParams T)
    (y₁ y₂ : ProductIdx → MachineIdx → Fin T → ℝ) (a b : ℝ) :
    vaoCost P (a • y₁ + b • y₂) = a * vaoCost P y₁ + b * vaoCost P y₂ := by
  simp only [vaoCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma holdingAndTransportCost_combo (P : LSMSParams T)
    (s₁ s₂ u₁ u₂ : ProductIdx → Fin T → ℝ) (a b : ℝ) :
    holdingAndTransportCost P (a • s₁ + b • s₂) (a • u₁ + b • u₂) =
      a * holdingAndTransportCost P s₁ u₁ + b * holdingAndTransportCost P s₂ u₂ := by
  simp only [holdingAndTransportCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma speedPenalty_combo (P : LSMSParams T)
    (v₁ v₂ : MachineIdx → Fin T → ℝ) (a b : ℝ) :
    speedPenalty P (a • v₁ + b • v₂) = a * speedPenalty P v₁ + b * speedPenalty P v₂ := by
  simp only [speedPenalty_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Objective function (12) of Subproblem 1 ($\text{SP}_1$) realized as an `AffineMap`. -/
def sp1ObjectiveAffine (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) :
    SP1Vars T →ᵃ[ℝ] ℝ where
  toFun := sp1Objective P vHat
  linear :=
    { toFun := fun x ↦ vaoCost P x.1 + holdingAndTransportCost P x.2.1 x.2.2
      map_add' := fun x₁ x₂ ↦ by
        have h1 := vaoCost_combo P x₁.1 x₂.1 1 1
        have h2 := holdingAndTransportCost_combo P x₁.2.1 x₂.2.1 x₁.2.2 x₂.2.2 1 1
        simp only [one_smul, one_mul] at h1 h2
        change vaoCost P (x₁.1 + x₂.1) +
            holdingAndTransportCost P (x₁.2.1 + x₂.2.1) (x₁.2.2 + x₂.2.2) = _
        rw [h1, h2]
        ring
      map_smul' := fun a x ↦ by
        have h1 := vaoCost_combo P x.1 0 a 0
        have h2 := holdingAndTransportCost_combo P x.2.1 0 x.2.2 0 a 0
        simp only [zero_smul, add_zero, zero_mul, RingHom.id_apply, smul_eq_mul] at h1 h2 ⊢
        change vaoCost P (a • x.1) + holdingAndTransportCost P (a • x.2.1) (a • x.2.2) = _
        rw [h1, h2]
        ring }
  map_vadd' p v := by
    change sp1Objective P vHat (v + p) =
      (vaoCost P v.1 + holdingAndTransportCost P v.2.1 v.2.2) + sp1Objective P vHat p
    have h1 := vaoCost_combo P v.1 p.1 1 1
    have h2 := holdingAndTransportCost_combo P v.2.1 p.2.1 v.2.2 p.2.2 1 1
    simp only [one_smul, one_mul] at h1 h2
    simp only [sp1Objective_def]
    change vaoCost P (v.1 + p.1) +
        holdingAndTransportCost P (v.2.1 + p.2.1) (v.2.2 + p.2.2) - speedPenalty P vHat = _
    rw [h1, h2]
    ring

@[simp]
lemma sp1ObjectiveAffine_apply (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ)
    (x : SP1Vars T) :
    sp1ObjectiveAffine P vHat x = sp1Objective P vHat x := rfl

/-- When machine unit processing times $\hat{v}_{mt}$ are held fixed as parameters, the feasible
set of Subproblem 1 ($\text{SP}_1$) is a convex set. -/
theorem convex_sp1FeasibleSet (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) :
    Convex ℝ (sp1FeasibleSet P vHat) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rcases hx₁ with ⟨hCap₁, hDem₁, hFlow₁, hEnd₁, hWip2₁, hWip4₁, hMaxS₁, hMaxU₁, hZero₁, hNN₁⟩
  rcases hx₂ with ⟨hCap₂, hDem₂, hFlow₂, hEnd₂, hWip2₂, hWip4₂, hMaxS₂, hMaxU₂, hZero₂, hNN₂⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m t
    have hsum :
        (∑ i : ProductIdx, (a * x₁.1 i m t + b * x₂.1 i m t) * vHat m t) =
          a * (∑ i : ProductIdx, x₁.1 i m t * vHat m t) +
            b * (∑ i : ProductIdx, x₂.1 i m t * vHat m t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    change ∑ i : ProductIdx, (a * x₁.1 i m t + b * x₂.1 i m t) * vHat m t ≤ P.mCap t
    rw [hsum]
    calc
      a * (∑ i : ProductIdx, x₁.1 i m t * vHat m t) +
          b * (∑ i : ProductIdx, x₂.1 i m t * vHat m t)
        ≤ a * P.mCap t + b * P.mCap t :=
          add_le_add (mul_le_mul_of_nonneg_left (hCap₁ m t) ha)
            (mul_le_mul_of_nonneg_left (hCap₂ m t) hb)
      _ = (a + b) * P.mCap t := by ring
      _ = P.mCap t := by rw [hab, one_mul]
  · intro i m t
    change a * x₁.1 i m t + b * x₂.1 i m t ≤ P.totalDemand i * routeMatrix i m
    calc
      a * x₁.1 i m t + b * x₂.1 i m t
        ≤ a * (P.totalDemand i * routeMatrix i m) +
            b * (P.totalDemand i * routeMatrix i m) :=
          add_le_add (mul_le_mul_of_nonneg_left (hDem₁ i m t) ha)
            (mul_le_mul_of_nonneg_left (hDem₂ i m t) hb)
      _ = (a + b) * (P.totalDemand i * routeMatrix i m) := by ring
      _ = P.totalDemand i * routeMatrix i m := by rw [hab, one_mul]
  · constructor
    · change ∑ t : Fin T, (a * x₁.1 chemCylinder pl1 t + b * x₂.1 chemCylinder pl1 t) =
        ∑ t : Fin T, (a * x₁.1 chemCylinder pl2 t + b * x₂.1 chemCylinder pl2 t)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hFlow₁.1, hFlow₂.1]
    · change ∑ t : Fin T, (a * x₁.1 chemPlaque pl1 t + b * x₂.1 chemPlaque pl1 t) =
        ∑ t : Fin T, (a * x₁.1 chemPlaque pl2 t + b * x₂.1 chemPlaque pl2 t)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hFlow₁.2, hFlow₂.2]
  · intro i t
    have hprev := prevPeriodVal_combo (P.sInit i) (x₁.2.1 i) (x₂.2.1 i) hab t
    have h₁ := hEnd₁ i t
    have h₂ := hEnd₂ i t
    rw [prevEndInv_def] at h₁ h₂ ⊢
    change prevPeriodVal (P.sInit i) (a • x₁.2.1 i + b • x₂.2.1 i) t +
        (a * x₁.1 i (lastMachine i) t + b * x₂.1 i (lastMachine i) t) =
      P.d i t + (a * x₁.2.1 i t + b * x₂.2.1 i t)
    rw [hprev]
    calc
      a * prevPeriodVal (P.sInit i) (x₁.2.1 i) t +
          b * prevPeriodVal (P.sInit i) (x₂.2.1 i) t +
          (a * x₁.1 i (lastMachine i) t + b * x₂.1 i (lastMachine i) t)
        = a * (prevPeriodVal (P.sInit i) (x₁.2.1 i) t + x₁.1 i (lastMachine i) t) +
            b * (prevPeriodVal (P.sInit i) (x₂.2.1 i) t + x₂.1 i (lastMachine i) t) := by ring
      _ = a * (P.d i t + x₁.2.1 i t) + b * (P.d i t + x₂.2.1 i t) := by rw [h₁, h₂]
      _ = (a + b) * P.d i t + (a * x₁.2.1 i t + b * x₂.2.1 i t) := by ring
      _ = P.d i t + (a * x₁.2.1 i t + b * x₂.2.1 i t) := by rw [hab, one_mul]
  · intro t
    have hprev :=
      prevPeriodVal_combo (P.uInit nonChemPlaque) (x₁.2.2 nonChemPlaque)
        (x₂.2.2 nonChemPlaque) hab t
    have h₁ := hWip2₁ t
    have h₂ := hWip2₂ t
    rw [prevWipInv_def] at h₁ h₂ ⊢
    change prevPeriodVal (P.uInit nonChemPlaque)
        (a • x₁.2.2 nonChemPlaque + b • x₂.2.2 nonChemPlaque) t +
        (a * x₁.1 nonChemPlaque pl1 t + b * x₂.1 nonChemPlaque pl1 t) =
      (a * x₁.1 nonChemPlaque cm t + b * x₂.1 nonChemPlaque cm t) +
        (a * x₁.2.2 nonChemPlaque t + b * x₂.2.2 nonChemPlaque t)
    rw [hprev]
    calc
      a * prevPeriodVal (P.uInit nonChemPlaque) (x₁.2.2 nonChemPlaque) t +
          b * prevPeriodVal (P.uInit nonChemPlaque) (x₂.2.2 nonChemPlaque) t +
          (a * x₁.1 nonChemPlaque pl1 t + b * x₂.1 nonChemPlaque pl1 t)
        = a * (prevPeriodVal (P.uInit nonChemPlaque) (x₁.2.2 nonChemPlaque) t +
              x₁.1 nonChemPlaque pl1 t) +
            b * (prevPeriodVal (P.uInit nonChemPlaque) (x₂.2.2 nonChemPlaque) t +
              x₂.1 nonChemPlaque pl1 t) := by ring
      _ = a * (x₁.1 nonChemPlaque cm t + x₁.2.2 nonChemPlaque t) +
            b * (x₂.1 nonChemPlaque cm t + x₂.2.2 nonChemPlaque t) := by rw [h₁, h₂]
      _ = (a * x₁.1 nonChemPlaque cm t + b * x₂.1 nonChemPlaque cm t) +
            (a * x₁.2.2 nonChemPlaque t + b * x₂.2.2 nonChemPlaque t) := by ring
  · intro t
    have hprev :=
      prevPeriodVal_combo (P.uInit chemPlaque) (x₁.2.2 chemPlaque)
        (x₂.2.2 chemPlaque) hab t
    have h₁ := hWip4₁ t
    have h₂ := hWip4₂ t
    rw [prevWipInv_def] at h₁ h₂ ⊢
    change prevPeriodVal (P.uInit chemPlaque)
        (a • x₁.2.2 chemPlaque + b • x₂.2.2 chemPlaque) t +
        (a * x₁.1 chemPlaque pl2 t + b * x₂.1 chemPlaque pl2 t) =
      (a * x₁.1 chemPlaque cm t + b * x₂.1 chemPlaque cm t) +
        (a * x₁.2.2 chemPlaque t + b * x₂.2.2 chemPlaque t)
    rw [hprev]
    calc
      a * prevPeriodVal (P.uInit chemPlaque) (x₁.2.2 chemPlaque) t +
          b * prevPeriodVal (P.uInit chemPlaque) (x₂.2.2 chemPlaque) t +
          (a * x₁.1 chemPlaque pl2 t + b * x₂.1 chemPlaque pl2 t)
        = a * (prevPeriodVal (P.uInit chemPlaque) (x₁.2.2 chemPlaque) t +
              x₁.1 chemPlaque pl2 t) +
            b * (prevPeriodVal (P.uInit chemPlaque) (x₂.2.2 chemPlaque) t +
              x₂.1 chemPlaque pl2 t) := by ring
      _ = a * (x₁.1 chemPlaque cm t + x₁.2.2 chemPlaque t) +
            b * (x₂.1 chemPlaque cm t + x₂.2.2 chemPlaque t) := by rw [h₁, h₂]
      _ = (a * x₁.1 chemPlaque cm t + b * x₂.1 chemPlaque cm t) +
            (a * x₁.2.2 chemPlaque t + b * x₂.2.2 chemPlaque t) := by ring
  · intro t
    change ∑ i : ProductIdx, (a * x₁.2.1 i t + b * x₂.2.1 i t) ≤ P.sMax
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      a * (∑ i : ProductIdx, x₁.2.1 i t) + b * (∑ i : ProductIdx, x₂.2.1 i t)
        ≤ a * P.sMax + b * P.sMax :=
          add_le_add (mul_le_mul_of_nonneg_left (hMaxS₁ t) ha)
            (mul_le_mul_of_nonneg_left (hMaxS₂ t) hb)
      _ = (a + b) * P.sMax := by ring
      _ = P.sMax := by rw [hab, one_mul]
  · intro t
    change ∑ i : ProductIdx, (a * x₁.2.2 i t + b * x₂.2.2 i t) ≤ P.uMax
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      a * (∑ i : ProductIdx, x₁.2.2 i t) + b * (∑ i : ProductIdx, x₂.2.2 i t)
        ≤ a * P.uMax + b * P.uMax :=
          add_le_add (mul_le_mul_of_nonneg_left (hMaxU₁ t) ha)
            (mul_le_mul_of_nonneg_left (hMaxU₂ t) hb)
      _ = (a + b) * P.uMax := by ring
      _ = P.uMax := by rw [hab, one_mul]
  · intro t
    constructor
    · change a * x₁.2.2 nonChemCylinder t + b * x₂.2.2 nonChemCylinder t = 0
      rw [(hZero₁ t).1, (hZero₂ t).1]
      ring
    · change a * x₁.2.2 chemCylinder t + b * x₂.2.2 chemCylinder t = 0
      rw [(hZero₁ t).2, (hZero₂ t).2]
      ring
  · refine ⟨fun i m t ↦ add_nonneg (mul_nonneg ha (hNN₁.1 i m t))
      (mul_nonneg hb (hNN₂.1 i m t)),
      fun i t ↦ add_nonneg (mul_nonneg ha (hNN₁.2.1 i t))
      (mul_nonneg hb (hNN₂.2.1 i t)),
      fun i t ↦ add_nonneg (mul_nonneg ha (hNN₁.2.2 i t))
      (mul_nonneg hb (hNN₂.2.2 i t))⟩

/-- The objective function (12) of Subproblem 1 ($\text{SP}_1$) preserves affine combinations of
decision variables $(y, s, u)$. -/
theorem sp1Objective_affine_combo (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ)
    (x₁ x₂ : SP1Vars T) {a b : ℝ} (hab : a + b = 1) :
    sp1Objective P vHat (a • x₁ + b • x₂) =
      a * sp1Objective P vHat x₁ + b * sp1Objective P vHat x₂ := by
  simp only [sp1Objective_def]
  have hvao := vaoCost_combo P x₁.1 x₂.1 a b
  have hhold := holdingAndTransportCost_combo P x₁.2.1 x₂.2.1 x₁.2.2 x₂.2.2 a b
  change vaoCost P (a • x₁.1 + b • x₂.1) +
      holdingAndTransportCost P (a • x₁.2.1 + b • x₂.2.1) (a • x₁.2.2 + b • x₂.2.2) -
      speedPenalty P vHat =
    a * (vaoCost P x₁.1 + holdingAndTransportCost P x₁.2.1 x₁.2.2 - speedPenalty P vHat) +
      b * (vaoCost P x₂.1 + holdingAndTransportCost P x₂.2.1 x₂.2.2 - speedPenalty P vHat)
  rw [hvao, hhold]
  calc
    a * vaoCost P x₁.1 + b * vaoCost P x₂.1 +
        (a * holdingAndTransportCost P x₁.2.1 x₁.2.2 +
          b * holdingAndTransportCost P x₂.2.1 x₂.2.2) -
        speedPenalty P vHat
      = a * vaoCost P x₁.1 + b * vaoCost P x₂.1 +
          (a * holdingAndTransportCost P x₁.2.1 x₁.2.2 +
            b * holdingAndTransportCost P x₂.2.1 x₂.2.2) -
          (a + b) * speedPenalty P vHat := by rw [hab, one_mul]
    _ = a * (vaoCost P x₁.1 + holdingAndTransportCost P x₁.2.1 x₁.2.2 - speedPenalty P vHat) +
          b * (vaoCost P x₂.1 + holdingAndTransportCost P x₂.2.1 x₂.2.2 -
            speedPenalty P vHat) := by ring

/-- The objective function (12) of Subproblem 1 ($\text{SP}_1$) is convex on its feasible set. -/
theorem convexOn_sp1Objective (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) :
    ConvexOn ℝ (sp1FeasibleSet P vHat) (sp1Objective P vHat) := by
  refine ⟨convex_sp1FeasibleSet P vHat, ?_⟩
  intro x₁ _ x₂ _ a b _ _ hab
  rw [sp1Objective_affine_combo P vHat x₁ x₂ hab]
  rfl

private lemma continuous_prevPeriodVal (x₀ : ℝ) (t : Fin T) :
    Continuous (fun f : Fin T → ℝ ↦ prevPeriodVal x₀ f t) := by
  simp only [prevPeriodVal_def]
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

private lemma continuous_sp1Objective (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) :
    Continuous (sp1Objective P vHat) := by
  have h : sp1Objective P vHat = fun x ↦
      (∑ t : Fin T, ∑ i : ProductIdx, ∑ m : MachineIdx, P.c m * x.1 i m t) +
        (∑ t : Fin T, ∑ i : ProductIdx,
          (x.2.1 i t * (P.h i + P.tBar i) + x.2.2 i t * (P.w i + P.tBar i))) -
        speedPenalty P vHat := by
    funext x
    simp only [sp1Objective_def, vaoCost_def, holdingAndTransportCost_def]
  rw [h]
  fun_prop

private lemma isClosed_sp1FeasibleSet (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) :
    IsClosed (sp1FeasibleSet P vHat) := by
  have hCap : IsClosed {x : SP1Vars T | SatisfiesCapacity P x.1 vHat} := by
    simp only [satisfiesCapacity_iff, Set.ofPred_forall]
    refine isClosed_iInter fun m ↦ isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
    fun_prop
  have hDem : IsClosed {x : SP1Vars T | SatisfiesTotalDemandBound P x.1} := by
    simp only [satisfiesTotalDemandBound_iff, Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun m ↦ isClosed_iInter fun t ↦
      isClosed_le ?_ continuous_const
    fun_prop
  have hFlow : IsClosed {x : SP1Vars T | SatisfiesChemicalFlow x.1} := by
    simp only [satisfiesChemicalFlow_iff, Set.ofPred_and]
    refine IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_) <;> fun_prop
  have hEnd : IsClosed {x : SP1Vars T | SatisfiesEndBalance P x.1 x.2.1} := by
    simp only [satisfiesEndBalance_iff, Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ isClosed_eq ?_ ?_
    · exact ((continuous_prevPeriodVal (P.sInit i) t).comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).add
        (by fun_prop)
    · fun_prop
  have hWip2 : IsClosed {x : SP1Vars T | SatisfiesWipBalanceNonChemPlaque P x.1 x.2.2} := by
    simp only [satisfiesWipBalanceNonChemPlaque_iff, Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_eq ?_ ?_
    · exact ((continuous_prevPeriodVal (P.uInit nonChemPlaque) t).comp
        ((continuous_apply nonChemPlaque).comp (continuous_snd.comp continuous_snd))).add
        (by fun_prop)
    · fun_prop
  have hWip4 : IsClosed {x : SP1Vars T | SatisfiesWipBalanceChemPlaque P x.1 x.2.2} := by
    simp only [satisfiesWipBalanceChemPlaque_iff, Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_eq ?_ ?_
    · exact ((continuous_prevPeriodVal (P.uInit chemPlaque) t).comp
        ((continuous_apply chemPlaque).comp (continuous_snd.comp continuous_snd))).add
        (by fun_prop)
    · fun_prop
  have hMaxS : IsClosed {x : SP1Vars T | SatisfiesMaxEndInv P x.2.1} := by
    simp only [satisfiesMaxEndInv_iff, Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
    fun_prop
  have hMaxU : IsClosed {x : SP1Vars T | SatisfiesMaxWipInv P x.2.2} := by
    simp only [satisfiesMaxWipInv_iff, Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
    fun_prop
  have hZero : IsClosed {x : SP1Vars T | SatisfiesZeroCylinderWip x.2.2} := by
    simp only [satisfiesZeroCylinderWip_iff, Set.ofPred_forall]
    refine isClosed_iInter fun t ↦ IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_eq ?_ continuous_const) <;> fun_prop
  have hNN : IsClosed {x : SP1Vars T | SatisfiesNonnegativity x.1 x.2.1 x.2.2} := by
    simp only [satisfiesNonnegativity_iff, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun m ↦
      isClosed_iInter fun t ↦ isClosed_le continuous_const (by fun_prop))
      (IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
          isClosed_le continuous_const (by fun_prop))
        (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
          isClosed_le continuous_const (by fun_prop)))
  simpa only [sp1FeasibleSet, IsSP1Feasible, Set.ofPred_and] using
    hCap.inter (hDem.inter (hFlow.inter (hEnd.inter (hWip2.inter
      (hWip4.inter (hMaxS.inter (hMaxU.inter (hZero.inter hNN))))))))

/-- The feasible polytope `sp1FeasibleSet P vHat` of Subproblem 1 ($\text{SP}_1$) is compact. -/
theorem isCompact_sp1FeasibleSet (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ) :
    IsCompact (sp1FeasibleSet P vHat) := by
  let boxY : Set (ProductIdx → MachineIdx → Fin T → ℝ) :=
    Set.univ.pi fun i ↦ Set.univ.pi fun m ↦ Set.univ.pi fun _ ↦
      Set.Icc 0 (P.totalDemand i * routeMatrix i m)
  let boxS : Set (ProductIdx → Fin T → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc 0 P.sMax
  let boxU : Set (ProductIdx → Fin T → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc 0 P.uMax
  have hCompactBox : IsCompact (boxY ×ˢ (boxS ×ˢ boxU)) := by
    refine IsCompact.prod ?_ (IsCompact.prod ?_ ?_)
    · exact isCompact_univ_pi fun i ↦ isCompact_univ_pi fun m ↦
        isCompact_univ_pi fun _ ↦ isCompact_Icc
    · exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    · exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hCompactBox.of_isClosed_subset (isClosed_sp1FeasibleSet P vHat) ?_
  intro x hx
  rcases hx with ⟨_, hDem, _, _, _, _, hMaxS, hMaxU, _, hNN⟩
  refine ⟨fun i _ m _ t _ ↦ ⟨hNN.1 i m t, hDem i m t⟩,
    ⟨fun i _ t _ ↦ ⟨hNN.2.1 i t, le_trans
        (Finset.single_le_sum (fun j _ ↦ hNN.2.1 j t) (Finset.mem_univ i)) (hMaxS t)⟩,
      fun i _ t _ ↦ ⟨hNN.2.2 i t, le_trans
        (Finset.single_le_sum (fun j _ ↦ hNN.2.2 j t) (Finset.mem_univ i)) (hMaxU t)⟩⟩⟩

/-- Existence of a global optimal solution to Subproblem 1 ($\text{SP}_1$): whenever
`sp1FeasibleSet P vHat` is nonempty, the linear objective `sp1Objective P vHat` attains its
global minimum on `sp1FeasibleSet P vHat`. -/
theorem exists_isMinOn_sp1Objective (P : LSMSParams T) (vHat : MachineIdx → Fin T → ℝ)
    (hne : (sp1FeasibleSet P vHat).Nonempty) :
    ∃ x ∈ sp1FeasibleSet P vHat, IsMinOn (sp1Objective P vHat) (sp1FeasibleSet P vHat) x :=
  (isCompact_sp1FeasibleSet P vHat).exists_isMinOn hne
    (continuous_sp1Objective P vHat).continuousOn

/-- Objective function (14) of Subproblem 2 ($\text{SP}_2$) with fixed
production amount parameter $\hat{y}_{imt}$. -/
def sp2Objective (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (x : SP2Vars T) : ℝ :=
  vaoCost P yHat + holdingAndTransportCost P x.2.1 x.2.2 - speedPenalty P x.1

lemma sp2Objective_def (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (x : SP2Vars T) :
    sp2Objective P yHat x =
      vaoCost P yHat + holdingAndTransportCost P x.2.1 x.2.2 - speedPenalty P x.1 := rfl

/-- The objective of $\text{SP}_2$ at parameter $\hat{y}$ coincides with the full LSMS objective
at $(\hat{y}, s, u, v)$. -/
@[simp]
theorem sp2Objective_eq_lsmsObjective (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (x : SP2Vars T) :
    sp2Objective P yHat x = lsmsObjective P ⟨yHat, x.2.1, x.2.2, x.1⟩ := rfl

/-- Linearized capacity constraint functional $x \mapsto \sum_{i \in \mathbf{I}} \hat{y}_{imt}
v_{mt}$ of Equation (15) in Subproblem 2 ($\text{SP}_2$). -/
def sp2CapacityLinear (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (m : MachineIdx) (t : Fin T) :
    SP2Vars T →ₗ[ℝ] ℝ where
  toFun x := ∑ i : ProductIdx, yHat i m t * x.1 m t
  map_add' x₁ x₂ := by
    simp only [Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
lemma sp2CapacityLinear_apply (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (m : MachineIdx)
    (t : Fin T) (x : SP2Vars T) :
    sp2CapacityLinear yHat m t x = ∑ i : ProductIdx, yHat i m t * x.1 m t := rfl

/-- Objective function (14) of Subproblem 2 ($\text{SP}_2$) realized as an `AffineMap`. -/
def sp2ObjectiveAffine (P : LSMSParams T) (yHat : ProductIdx → MachineIdx → Fin T → ℝ) :
    SP2Vars T →ᵃ[ℝ] ℝ where
  toFun := sp2Objective P yHat
  linear :=
    { toFun := fun x ↦ holdingAndTransportCost P x.2.1 x.2.2 - speedPenalty P x.1
      map_add' := fun x₁ x₂ ↦ by
        have h1 := holdingAndTransportCost_combo P x₁.2.1 x₂.2.1 x₁.2.2 x₂.2.2 1 1
        have h2 := speedPenalty_combo P x₁.1 x₂.1 1 1
        simp only [one_smul, one_mul] at h1 h2
        change holdingAndTransportCost P (x₁.2.1 + x₂.2.1) (x₁.2.2 + x₂.2.2) -
            speedPenalty P (x₁.1 + x₂.1) = _
        rw [h1, h2]
        ring
      map_smul' := fun a x ↦ by
        have h1 := holdingAndTransportCost_combo P x.2.1 0 x.2.2 0 a 0
        have h2 := speedPenalty_combo P x.1 0 a 0
        simp only [zero_smul, add_zero, zero_mul, RingHom.id_apply, smul_eq_mul] at h1 h2 ⊢
        change holdingAndTransportCost P (a • x.2.1) (a • x.2.2) - speedPenalty P (a • x.1) = _
        rw [h1, h2]
        ring }
  map_vadd' p v := by
    change sp2Objective P yHat (v + p) =
      (holdingAndTransportCost P v.2.1 v.2.2 - speedPenalty P v.1) + sp2Objective P yHat p
    have h1 := holdingAndTransportCost_combo P v.2.1 p.2.1 v.2.2 p.2.2 1 1
    have h2 := speedPenalty_combo P v.1 p.1 1 1
    simp only [one_smul, one_mul] at h1 h2
    simp only [sp2Objective_def]
    change vaoCost P yHat +
        holdingAndTransportCost P (v.2.1 + p.2.1) (v.2.2 + p.2.2) -
        speedPenalty P (v.1 + p.1) = _
    rw [h1, h2]
    ring

@[simp]
lemma sp2ObjectiveAffine_apply (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (x : SP2Vars T) :
    sp2ObjectiveAffine P yHat x = sp2Objective P yHat x := rfl

/-- Literal feasibility predicate for compiled Subproblem 2 ($\text{SP}_2$, `main.tex:357-365`),
listing constraints (15)–(18), (8)–(10), and nonnegativity of inventories (omitting constraint
(11); see `README.md#formalization-notes`). -/
def IsSP2FeasibleLiteral (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (x : SP2Vars T) : Prop :=
  SatisfiesCapacity P yHat x.1 ∧
    SatisfiesEndBalance P yHat x.2.1 ∧
    SatisfiesWipBalanceNonChemPlaque P yHat x.2.2 ∧
    SatisfiesWipBalanceChemPlaque P yHat x.2.2 ∧
    SatisfiesSpeedBounds P x.1 ∧
    SatisfiesMaxEndInv P x.2.1 ∧
    SatisfiesMaxWipInv P x.2.2 ∧
    (∀ i t, 0 ≤ x.2.1 i t) ∧
    (∀ i t, 0 ≤ x.2.2 i t)

/-- Repaired feasibility predicate for Subproblem 2 ($\text{SP}_2$) with fixed production
quantity parameter $\hat{y}_{imt}$: linearized capacity constraint (15), balance constraints
(16)–(18), bounds and capacity constraints (8)–(11), and nonnegativity of inventories $(s, u)$. -/
def IsSP2Feasible (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (x : SP2Vars T) : Prop :=
  SatisfiesCapacity P yHat x.1 ∧
    SatisfiesEndBalance P yHat x.2.1 ∧
    SatisfiesWipBalanceNonChemPlaque P yHat x.2.2 ∧
    SatisfiesWipBalanceChemPlaque P yHat x.2.2 ∧
    SatisfiesSpeedBounds P x.1 ∧
    SatisfiesMaxEndInv P x.2.1 ∧
    SatisfiesMaxWipInv P x.2.2 ∧
    SatisfiesZeroCylinderWip x.2.2 ∧
    (∀ i t, 0 ≤ x.2.1 i t) ∧
    (∀ i t, 0 ≤ x.2.2 i t)

lemma isSP2Feasible_def (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (x : SP2Vars T) :
    IsSP2Feasible P yHat x ↔
      SatisfiesCapacity P yHat x.1 ∧
        SatisfiesEndBalance P yHat x.2.1 ∧
        SatisfiesWipBalanceNonChemPlaque P yHat x.2.2 ∧
        SatisfiesWipBalanceChemPlaque P yHat x.2.2 ∧
        SatisfiesSpeedBounds P x.1 ∧
        SatisfiesMaxEndInv P x.2.1 ∧
        SatisfiesMaxWipInv P x.2.2 ∧
        SatisfiesZeroCylinderWip x.2.2 ∧
        (∀ i t, 0 ≤ x.2.1 i t) ∧
        (∀ i t, 0 ≤ x.2.2 i t) := Iff.rfl

/-- Every repaired $\text{SP}_2$-feasible tuple satisfies the literal compiled constraints of
$\text{SP}_2$. -/
theorem IsSP2Feasible.to_literal {P : LSMSParams T}
    {yHat : ProductIdx → MachineIdx → Fin T → ℝ} {x : SP2Vars T}
    (h : IsSP2Feasible P yHat x) :
    IsSP2FeasibleLiteral P yHat x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- The feasible set of Subproblem 2 ($\text{SP}_2$) with fixed production parameter
$\hat{y}_{imt}$. -/
def sp2FeasibleSet (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) : Set (SP2Vars T) :=
  {x : SP2Vars T | IsSP2Feasible P yHat x}

@[simp]
lemma mem_sp2FeasibleSet_iff (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (x : SP2Vars T) :
    x ∈ sp2FeasibleSet P yHat ↔ IsSP2Feasible P yHat x := Iff.rfl

/-- When production quantities $\hat{y}_{imt}$ are held fixed as parameters, the feasible set of
Subproblem 2 ($\text{SP}_2$) is a convex set. -/
theorem convex_sp2FeasibleSet (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) :
    Convex ℝ (sp2FeasibleSet P yHat) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rcases hx₁ with ⟨hCap₁, hEnd₁, hWip2₁, hWip4₁, hBnd₁, hMaxS₁, hMaxU₁, hZero₁, hNNS₁, hNNU₁⟩
  rcases hx₂ with ⟨hCap₂, hEnd₂, hWip2₂, hWip4₂, hBnd₂, hMaxS₂, hMaxU₂, hZero₂, hNNS₂, hNNU₂⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m t
    have hsum :
        (∑ i : ProductIdx, yHat i m t * (a * x₁.1 m t + b * x₂.1 m t)) =
          a * (∑ i : ProductIdx, yHat i m t * x₁.1 m t) +
            b * (∑ i : ProductIdx, yHat i m t * x₂.1 m t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    change ∑ i : ProductIdx, yHat i m t * (a * x₁.1 m t + b * x₂.1 m t) ≤ P.mCap t
    rw [hsum]
    calc
      a * (∑ i : ProductIdx, yHat i m t * x₁.1 m t) +
          b * (∑ i : ProductIdx, yHat i m t * x₂.1 m t)
        ≤ a * P.mCap t + b * P.mCap t :=
          add_le_add (mul_le_mul_of_nonneg_left (hCap₁ m t) ha)
            (mul_le_mul_of_nonneg_left (hCap₂ m t) hb)
      _ = (a + b) * P.mCap t := by ring
      _ = P.mCap t := by rw [hab, one_mul]
  · intro i t
    have hprev := prevPeriodVal_combo (P.sInit i) (x₁.2.1 i) (x₂.2.1 i) hab t
    have h₁ := hEnd₁ i t
    have h₂ := hEnd₂ i t
    rw [prevEndInv_def] at h₁ h₂ ⊢
    change prevPeriodVal (P.sInit i) (a • x₁.2.1 i + b • x₂.2.1 i) t +
        yHat i (lastMachine i) t =
      P.d i t + (a * x₁.2.1 i t + b * x₂.2.1 i t)
    rw [hprev]
    calc
      a * prevPeriodVal (P.sInit i) (x₁.2.1 i) t +
          b * prevPeriodVal (P.sInit i) (x₂.2.1 i) t + yHat i (lastMachine i) t
        = a * prevPeriodVal (P.sInit i) (x₁.2.1 i) t +
            b * prevPeriodVal (P.sInit i) (x₂.2.1 i) t +
            (a + b) * yHat i (lastMachine i) t := by rw [hab, one_mul]
      _ = a * (prevPeriodVal (P.sInit i) (x₁.2.1 i) t + yHat i (lastMachine i) t) +
            b * (prevPeriodVal (P.sInit i) (x₂.2.1 i) t + yHat i (lastMachine i) t) := by ring
      _ = a * (P.d i t + x₁.2.1 i t) + b * (P.d i t + x₂.2.1 i t) := by rw [h₁, h₂]
      _ = (a + b) * P.d i t + (a * x₁.2.1 i t + b * x₂.2.1 i t) := by ring
      _ = P.d i t + (a * x₁.2.1 i t + b * x₂.2.1 i t) := by rw [hab, one_mul]
  · intro t
    have hprev :=
      prevPeriodVal_combo (P.uInit nonChemPlaque) (x₁.2.2 nonChemPlaque)
        (x₂.2.2 nonChemPlaque) hab t
    have h₁ := hWip2₁ t
    have h₂ := hWip2₂ t
    rw [prevWipInv_def] at h₁ h₂ ⊢
    change prevPeriodVal (P.uInit nonChemPlaque)
        (a • x₁.2.2 nonChemPlaque + b • x₂.2.2 nonChemPlaque) t + yHat nonChemPlaque pl1 t =
      yHat nonChemPlaque cm t + (a * x₁.2.2 nonChemPlaque t + b * x₂.2.2 nonChemPlaque t)
    rw [hprev]
    calc
      a * prevPeriodVal (P.uInit nonChemPlaque) (x₁.2.2 nonChemPlaque) t +
          b * prevPeriodVal (P.uInit nonChemPlaque) (x₂.2.2 nonChemPlaque) t +
          yHat nonChemPlaque pl1 t
        = a * (prevPeriodVal (P.uInit nonChemPlaque) (x₁.2.2 nonChemPlaque) t +
              yHat nonChemPlaque pl1 t) +
            b * (prevPeriodVal (P.uInit nonChemPlaque) (x₂.2.2 nonChemPlaque) t +
              yHat nonChemPlaque pl1 t) -
            (a + b - 1) * yHat nonChemPlaque pl1 t := by ring
      _ = a * (yHat nonChemPlaque cm t + x₁.2.2 nonChemPlaque t) +
            b * (yHat nonChemPlaque cm t + x₂.2.2 nonChemPlaque t) -
            (a + b - 1) * yHat nonChemPlaque pl1 t := by rw [h₁, h₂]
      _ = (a + b) * yHat nonChemPlaque cm t +
            (a * x₁.2.2 nonChemPlaque t + b * x₂.2.2 nonChemPlaque t) -
            (a + b - 1) * yHat nonChemPlaque pl1 t := by ring
      _ = yHat nonChemPlaque cm t +
            (a * x₁.2.2 nonChemPlaque t + b * x₂.2.2 nonChemPlaque t) := by
          rw [hab]; ring
  · intro t
    have hprev :=
      prevPeriodVal_combo (P.uInit chemPlaque) (x₁.2.2 chemPlaque)
        (x₂.2.2 chemPlaque) hab t
    have h₁ := hWip4₁ t
    have h₂ := hWip4₂ t
    rw [prevWipInv_def] at h₁ h₂ ⊢
    change prevPeriodVal (P.uInit chemPlaque)
        (a • x₁.2.2 chemPlaque + b • x₂.2.2 chemPlaque) t + yHat chemPlaque pl2 t =
      yHat chemPlaque cm t + (a * x₁.2.2 chemPlaque t + b * x₂.2.2 chemPlaque t)
    rw [hprev]
    calc
      a * prevPeriodVal (P.uInit chemPlaque) (x₁.2.2 chemPlaque) t +
          b * prevPeriodVal (P.uInit chemPlaque) (x₂.2.2 chemPlaque) t +
          yHat chemPlaque pl2 t
        = a * (prevPeriodVal (P.uInit chemPlaque) (x₁.2.2 chemPlaque) t +
              yHat chemPlaque pl2 t) +
            b * (prevPeriodVal (P.uInit chemPlaque) (x₂.2.2 chemPlaque) t +
              yHat chemPlaque pl2 t) -
            (a + b - 1) * yHat chemPlaque pl2 t := by ring
      _ = a * (yHat chemPlaque cm t + x₁.2.2 chemPlaque t) +
            b * (yHat chemPlaque cm t + x₂.2.2 chemPlaque t) -
            (a + b - 1) * yHat chemPlaque pl2 t := by rw [h₁, h₂]
      _ = (a + b) * yHat chemPlaque cm t +
            (a * x₁.2.2 chemPlaque t + b * x₂.2.2 chemPlaque t) -
            (a + b - 1) * yHat chemPlaque pl2 t := by ring
      _ = yHat chemPlaque cm t +
            (a * x₁.2.2 chemPlaque t + b * x₂.2.2 chemPlaque t) := by
          rw [hab]; ring
  · intro m t
    constructor
    · change P.vMin m ≤ a * x₁.1 m t + b * x₂.1 m t
      calc
        P.vMin m = (a + b) * P.vMin m := by rw [hab, one_mul]
        _ = a * P.vMin m + b * P.vMin m := by ring
        _ ≤ a * x₁.1 m t + b * x₂.1 m t :=
          add_le_add (mul_le_mul_of_nonneg_left (hBnd₁ m t).1 ha)
            (mul_le_mul_of_nonneg_left (hBnd₂ m t).1 hb)
    · change a * x₁.1 m t + b * x₂.1 m t ≤ P.vMax m
      calc
        a * x₁.1 m t + b * x₂.1 m t ≤ a * P.vMax m + b * P.vMax m :=
          add_le_add (mul_le_mul_of_nonneg_left (hBnd₁ m t).2 ha)
            (mul_le_mul_of_nonneg_left (hBnd₂ m t).2 hb)
        _ = (a + b) * P.vMax m := by ring
        _ = P.vMax m := by rw [hab, one_mul]
  · intro t
    change ∑ i : ProductIdx, (a * x₁.2.1 i t + b * x₂.2.1 i t) ≤ P.sMax
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      a * (∑ i : ProductIdx, x₁.2.1 i t) + b * (∑ i : ProductIdx, x₂.2.1 i t)
        ≤ a * P.sMax + b * P.sMax :=
          add_le_add (mul_le_mul_of_nonneg_left (hMaxS₁ t) ha)
            (mul_le_mul_of_nonneg_left (hMaxS₂ t) hb)
      _ = (a + b) * P.sMax := by ring
      _ = P.sMax := by rw [hab, one_mul]
  · intro t
    change ∑ i : ProductIdx, (a * x₁.2.2 i t + b * x₂.2.2 i t) ≤ P.uMax
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      a * (∑ i : ProductIdx, x₁.2.2 i t) + b * (∑ i : ProductIdx, x₂.2.2 i t)
        ≤ a * P.uMax + b * P.uMax :=
          add_le_add (mul_le_mul_of_nonneg_left (hMaxU₁ t) ha)
            (mul_le_mul_of_nonneg_left (hMaxU₂ t) hb)
      _ = (a + b) * P.uMax := by ring
      _ = P.uMax := by rw [hab, one_mul]
  · intro t
    constructor
    · change a * x₁.2.2 nonChemCylinder t + b * x₂.2.2 nonChemCylinder t = 0
      rw [(hZero₁ t).1, (hZero₂ t).1]
      ring
    · change a * x₁.2.2 chemCylinder t + b * x₂.2.2 chemCylinder t = 0
      rw [(hZero₁ t).2, (hZero₂ t).2]
      ring
  · intro i t
    exact add_nonneg (mul_nonneg ha (hNNS₁ i t)) (mul_nonneg hb (hNNS₂ i t))
  · intro i t
    exact add_nonneg (mul_nonneg ha (hNNU₁ i t)) (mul_nonneg hb (hNNU₂ i t))

/-- The objective function (14) of Subproblem 2 ($\text{SP}_2$) preserves affine combinations of
decision variables $(v, s, u)$. -/
theorem sp2Objective_affine_combo (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ)
    (x₁ x₂ : SP2Vars T) {a b : ℝ} (hab : a + b = 1) :
    sp2Objective P yHat (a • x₁ + b • x₂) =
      a * sp2Objective P yHat x₁ + b * sp2Objective P yHat x₂ := by
  simp only [sp2Objective_def]
  have hhold := holdingAndTransportCost_combo P x₁.2.1 x₂.2.1 x₁.2.2 x₂.2.2 a b
  have hspd := speedPenalty_combo P x₁.1 x₂.1 a b
  change vaoCost P yHat +
      holdingAndTransportCost P (a • x₁.2.1 + b • x₂.2.1) (a • x₁.2.2 + b • x₂.2.2) -
      speedPenalty P (a • x₁.1 + b • x₂.1) =
    a * (vaoCost P yHat + holdingAndTransportCost P x₁.2.1 x₁.2.2 - speedPenalty P x₁.1) +
      b * (vaoCost P yHat + holdingAndTransportCost P x₂.2.1 x₂.2.2 - speedPenalty P x₂.1)
  rw [hhold, hspd]
  calc
    vaoCost P yHat +
        (a * holdingAndTransportCost P x₁.2.1 x₁.2.2 +
          b * holdingAndTransportCost P x₂.2.1 x₂.2.2) -
        (a * speedPenalty P x₁.1 + b * speedPenalty P x₂.1)
      = (a + b) * vaoCost P yHat +
          (a * holdingAndTransportCost P x₁.2.1 x₁.2.2 +
            b * holdingAndTransportCost P x₂.2.1 x₂.2.2) -
          (a * speedPenalty P x₁.1 + b * speedPenalty P x₂.1) := by rw [hab, one_mul]
    _ = a * (vaoCost P yHat + holdingAndTransportCost P x₁.2.1 x₁.2.2 - speedPenalty P x₁.1) +
          b * (vaoCost P yHat + holdingAndTransportCost P x₂.2.1 x₂.2.2 -
            speedPenalty P x₂.1) := by ring

/-- The objective function (14) of Subproblem 2 ($\text{SP}_2$) is convex on its feasible set. -/
theorem convexOn_sp2Objective (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) :
    ConvexOn ℝ (sp2FeasibleSet P yHat) (sp2Objective P yHat) := by
  refine ⟨convex_sp2FeasibleSet P yHat, ?_⟩
  intro x₁ _ x₂ _ a b _ _ hab
  rw [sp2Objective_affine_combo P yHat x₁ x₂ hab]
  rfl

private lemma recurrence_unique (x₀ : ℝ) (delta : Fin T → ℝ)
    (f g : Fin T → ℝ)
    (hf : ∀ t : Fin T, prevPeriodVal x₀ f t + delta t = f t)
    (hg : ∀ t : Fin T, prevPeriodVal x₀ g t + delta t = g t) :
    f = g := by
  funext t
  rcases t with ⟨k, hk⟩
  induction k with
  | zero =>
    have h₁ := hf ⟨0, hk⟩
    have h₂ := hg ⟨0, hk⟩
    simp [prevPeriodVal_def] at h₁ h₂
    linarith
  | succ m ih =>
    have hm : m < T := Nat.lt_of_succ_lt hk
    have h₁ := hf ⟨m + 1, hk⟩
    have h₂ := hg ⟨m + 1, hk⟩
    have hp₁ : prevPeriodVal x₀ f ⟨m + 1, hk⟩ = f ⟨m, hm⟩ := by
      simp [prevPeriodVal_def]
    have hp₂ : prevPeriodVal x₀ g ⟨m + 1, hk⟩ = g ⟨m, hm⟩ := by
      simp [prevPeriodVal_def]
    rw [hp₁, ih hm] at h₁
    rw [hp₂] at h₂
    linarith

/-- In Subproblem 2 ($\text{SP}_2$), when the production quantities $\hat{y}_{imt}$ are fixed,
the end-item inventory trajectory $s_{it}$ and WIP inventory trajectory $u_{it}$ are uniquely
determined by the balance equations (16)–(18) and constraint (11). -/
theorem sp2_inventories_unique (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ)
    {x₁ x₂ : SP2Vars T}
    (hx₁ : IsSP2Feasible P yHat x₁) (hx₂ : IsSP2Feasible P yHat x₂) :
    x₁.2.1 = x₂.2.1 ∧ x₁.2.2 = x₂.2.2 := by
  constructor
  · funext i
    refine recurrence_unique (P.sInit i)
      (fun t ↦ yHat i (lastMachine i) t - P.d i t) (x₁.2.1 i) (x₂.2.1 i) ?_ ?_
    · intro t
      have h := hx₁.2.1 i t
      rw [prevEndInv_def] at h
      linarith
    · intro t
      have h := hx₂.2.1 i t
      rw [prevEndInv_def] at h
      linarith
  · funext i
    fin_cases i
    · funext t
      change x₁.2.2 nonChemCylinder t = x₂.2.2 nonChemCylinder t
      rw [(hx₁.2.2.2.2.2.2.2.1 t).1, (hx₂.2.2.2.2.2.2.2.1 t).1]
    · refine recurrence_unique (P.uInit nonChemPlaque)
        (fun t ↦ yHat nonChemPlaque pl1 t - yHat nonChemPlaque cm t)
        (x₁.2.2 nonChemPlaque) (x₂.2.2 nonChemPlaque) ?_ ?_
      · intro t
        have h := hx₁.2.2.1 t
        rw [prevWipInv_def] at h
        linarith
      · intro t
        have h := hx₂.2.2.1 t
        rw [prevWipInv_def] at h
        linarith
    · funext t
      change x₁.2.2 chemCylinder t = x₂.2.2 chemCylinder t
      rw [(hx₁.2.2.2.2.2.2.2.1 t).2, (hx₂.2.2.2.2.2.2.2.1 t).2]
    · refine recurrence_unique (P.uInit chemPlaque)
        (fun t ↦ yHat chemPlaque pl2 t - yHat chemPlaque cm t)
        (x₁.2.2 chemPlaque) (x₂.2.2 chemPlaque) ?_ ?_
      · intro t
        have h := hx₁.2.2.2.1 t
        rw [prevWipInv_def] at h
        linarith
      · intro t
        have h := hx₂.2.2.2.1 t
        rw [prevWipInv_def] at h
        linarith

/-- Closed-form optimal unit processing time $v_{mt}^*$ for Subproblem 2 ($\text{SP}_2$) with
fixed production quantities $\hat{y}_{imt}$:
$$v_{mt}^* = \begin{cases} v_m^{\max} & \text{if } \sum_{i \in \mathbf{I}} \hat{y}_{imt} \le 0, \\
\min\left(v_m^{\max}, \dfrac{m_t}{\sum_{i \in \mathbf{I}} \hat{y}_{imt}}\right) & \text{otherwise.}
\end{cases}$$ -/
noncomputable def sp2OptimalSpeed (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (m : MachineIdx) (t : Fin T) : ℝ :=
  if ∑ i : ProductIdx, yHat i m t ≤ 0 then P.vMax m
  else min (P.vMax m) (P.mCap t / ∑ i : ProductIdx, yHat i m t)

lemma sp2OptimalSpeed_def (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ) (m : MachineIdx) (t : Fin T) :
    sp2OptimalSpeed P yHat m t =
      if ∑ i : ProductIdx, yHat i m t ≤ 0 then P.vMax m
      else min (P.vMax m) (P.mCap t / ∑ i : ProductIdx, yHat i m t) := rfl

/-- Every $\text{SP}_2$-feasible unit processing time $v_{mt}$ is pointwise bounded above by
`sp2OptimalSpeed P yHat m t`. -/
theorem le_sp2OptimalSpeed_of_isSP2Feasible (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ)
    {x : SP2Vars T} (hx : IsSP2Feasible P yHat x)
    (m : MachineIdx) (t : Fin T) :
    x.1 m t ≤ sp2OptimalSpeed P yHat m t := by
  rw [sp2OptimalSpeed_def]
  have hBnd := (hx.2.2.2.2.1 m t).2
  split_ifs with hsum
  · exact hBnd
  · push Not at hsum
    refine le_min hBnd ?_
    have hCap := hx.1 m t
    rw [← Finset.sum_mul] at hCap
    exact (le_div_iff₀' hsum).mpr hCap

/-- Replacing the unit processing times in any $\text{SP}_2$-feasible tuple $(v, s, u)$ with
`sp2OptimalSpeed P yHat` preserves $\text{SP}_2$ feasibility whenever $\hat{y} \ge 0$ and
$m_t \ge 0$. -/
theorem isSP2Feasible_sp2OptimalSpeed (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ)
    (hy : ∀ i m t, 0 ≤ yHat i m t)
    (hmCap : ∀ t, 0 ≤ P.mCap t)
    {x : SP2Vars T} (hx : IsSP2Feasible P yHat x) :
    IsSP2Feasible P yHat (sp2OptimalSpeed P yHat, x.2.1, x.2.2) := by
  refine ⟨?_, hx.2.1, hx.2.2.1, hx.2.2.2.1, ?_, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2⟩
  · intro m t
    dsimp
    rw [← Finset.sum_mul, sp2OptimalSpeed_def]
    have hsum_nonneg : 0 ≤ ∑ i : ProductIdx, yHat i m t :=
      Finset.sum_nonneg fun i _ ↦ hy i m t
    split_ifs with hsum
    · have hsum_zero : ∑ i : ProductIdx, yHat i m t = 0 := le_antisymm hsum hsum_nonneg
      rw [hsum_zero, zero_mul]
      exact hmCap t
    · push Not at hsum
      have hle :
          min (P.vMax m) (P.mCap t / ∑ i : ProductIdx, yHat i m t) ≤
            P.mCap t / ∑ i : ProductIdx, yHat i m t := min_le_right _ _
      calc
        (∑ i : ProductIdx, yHat i m t) *
            min (P.vMax m) (P.mCap t / ∑ i : ProductIdx, yHat i m t)
          ≤ (∑ i : ProductIdx, yHat i m t) *
              (P.mCap t / ∑ i : ProductIdx, yHat i m t) :=
            mul_le_mul_of_nonneg_left hle hsum_nonneg
        _ = P.mCap t := mul_div_cancel₀ (P.mCap t) (ne_of_gt hsum)
  · intro m t
    dsimp
    constructor
    · exact le_trans (hx.2.2.2.2.1 m t).1 (le_sp2OptimalSpeed_of_isSP2Feasible P yHat hx m t)
    · rw [sp2OptimalSpeed_def]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _

/-- When machine operating cost rates satisfy $r_m \ge 0$, the closed-form speed schedule
`sp2OptimalSpeed P yHat` achieves the global minimum of `sp2Objective P yHat` over the entire
$\text{SP}_2$ feasible set. -/
theorem sp2Objective_sp2OptimalSpeed_le (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ)
    (hr : ∀ m, 0 ≤ P.r m)
    {x₀ x : SP2Vars T}
    (hx₀ : IsSP2Feasible P yHat x₀) (hx : IsSP2Feasible P yHat x) :
    sp2Objective P yHat (sp2OptimalSpeed P yHat, x₀.2.1, x₀.2.2) ≤
      sp2Objective P yHat x := by
  have huniq := sp2_inventories_unique P yHat hx₀ hx
  simp only [sp2Objective_def, huniq.1, huniq.2]
  have hspd : speedPenalty P x.1 ≤ speedPenalty P (sp2OptimalSpeed P yHat) := by
    simp only [speedPenalty_def]
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (le_sp2OptimalSpeed_of_isSP2Feasible P yHat hx m t) (hr m)
  linarith

/-- Existence of a global optimal solution to Subproblem 2 ($\text{SP}_2$): whenever
`sp2FeasibleSet P yHat` is nonempty, $\hat{y} \ge 0$, $m_t \ge 0$, and $r_m \ge 0$, the closed-form
schedule `sp2OptimalSpeed P yHat` yields an explicit global minimizer. -/
theorem exists_isMinOn_sp2Objective (P : LSMSParams T)
    (yHat : ProductIdx → MachineIdx → Fin T → ℝ)
    (hy : ∀ i m t, 0 ≤ yHat i m t) (hmCap : ∀ t, 0 ≤ P.mCap t) (hr : ∀ m, 0 ≤ P.r m)
    (hne : (sp2FeasibleSet P yHat).Nonempty) :
    ∃ x ∈ sp2FeasibleSet P yHat, IsMinOn (sp2Objective P yHat) (sp2FeasibleSet P yHat) x := by
  rcases hne with ⟨x₀, hx₀⟩
  refine ⟨(sp2OptimalSpeed P yHat, x₀.2.1, x₀.2.2),
    isSP2Feasible_sp2OptimalSpeed P yHat hy hmCap hx₀, fun x hx ↦
    sp2Objective_sp2OptimalSpeed_le P yHat hr hx₀ hx⟩

/-- Equivalence between full LSMS feasibility and Subproblem 1 ($\text{SP}_1$) feasibility plus
the unit processing time bounds (8). -/
theorem isLSMSFeasible_iff_sp1_and_speedBounds (P : LSMSParams T) (sol : LSMSSolution T) :
    IsLSMSFeasible P sol ↔
      IsSP1Feasible P sol.v (sol.y, sol.s, sol.u) ∧ SatisfiesSpeedBounds P sol.v := by
  simp only [isLSMSFeasible_def, isSP1Feasible_def]
  tauto

/-- Equivalence between full LSMS feasibility and simultaneous feasibility for Subproblem 1
($\text{SP}_1$) and Subproblem 2 ($\text{SP}_2$). -/
theorem isLSMSFeasible_iff_sp1_and_sp2 (P : LSMSParams T) (sol : LSMSSolution T) :
    IsLSMSFeasible P sol ↔
      IsSP1Feasible P sol.v (sol.y, sol.s, sol.u) ∧
        IsSP2Feasible P sol.y (sol.v, sol.s, sol.u) := by
  simp only [isLSMSFeasible_def, isSP1Feasible_def, isSP2Feasible_def, satisfiesNonnegativity_iff]
  tauto

end Papers.arxiv_2205_07524

end
