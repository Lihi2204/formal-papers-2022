module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mason Ma, Alisa Ren, Christopher Tyler, Jaydeep Karandikar, Michael Gomez, Tony Shi, and Tony
Schmitz, "Integration of discrete-event dynamics and machining dynamics for machine tool: modeling,
analysis and algorithms", arXiv:2211.09306 (v1), https://arxiv.org/abs/2211.09306v1. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Machining Dynamics, Tool-Life Model, and Learning-Based Cost Function

This module formalizes the physical milling dynamics, Taylor's tool-life model derived from the
physics-guided logistic regression decision boundary, and the multi-order learning-based cost
function from Sections 2–3 of Ma et al., *Integration of discrete-event dynamics and machining
dynamics for machine tool: modeling, analysis and algorithms* (`arXiv:2211.09306v1`).

## Main declarations

- `Papers.arxiv_2211_09306.MachiningParams`,
  `Papers.arxiv_2211_09306.MachiningParams.IsPositive`: physical milling, Taylor tool-life, and
  cost parameters $(a, b, f_t, N_t, D, C, N, r_m, t_{ch}, C_{te})$ together with strict
  positivity.
- `Papers.arxiv_2211_09306.OrderInstance`,
  `Papers.arxiv_2211_09306.OrderInstance.IsWellPosed`: multi-order instance carrying part
  quantities $l_j$, part removal volumes $v_j$, and candidate stable spindle-speed matrix
  $\mathbf{\Omega} \in \mathbb{R}^{m \times n}$.
- `Papers.arxiv_2211_09306.mrr`, `Papers.arxiv_2211_09306.partMachiningTime`,
  `Papers.arxiv_2211_09306.cuttingSpeed`, `Papers.arxiv_2211_09306.taylorToolLife`,
  `Papers.arxiv_2211_09306.singlePartCost`, `Papers.arxiv_2211_09306.ordersCost`: physical
  material removal rate, machining time, peripheral cutting speed, Taylor tool life, single-part
  cost, and multi-order cost.
- `Papers.arxiv_2211_09306.taylorToolLife_eq_iff`,
  `Papers.arxiv_2211_09306.logistic_boundary_iff_taylor`,
  `Papers.arxiv_2211_09306.taylorToolLife_strictAnti`,
  `Papers.arxiv_2211_09306.partMachiningTime_strictAnti`: equivalence of the Taylor power law and
  the logistic decision boundary, and the fundamental spindle-speed trade-off between tool life
  and machining time.
- `Papers.arxiv_2211_09306.OrderInstance.toolLifeMatrix`,
  `Papers.arxiv_2211_09306.OrderInstance.singlePartTimeMatrix`,
  `Papers.arxiv_2211_09306.OrderInstance.machiningTimeMatrix`,
  `Papers.arxiv_2211_09306.OrderInstance.partsPerEdge`,
  `Papers.arxiv_2211_09306.OrderInstance.toolEdgeMatrix`,
  `Papers.arxiv_2211_09306.OrderInstance.totalTimeMatrix`,
  `Papers.arxiv_2211_09306.OrderInstance.unitCostMatrix`,
  `Papers.arxiv_2211_09306.OrderInstance.costFunction`: matrices $\mathbf{T}, \mathbf{P},
  \mathbf{Q}, \mathbf{H}$, per-order unit cost $r_m h_{ij} + C_{te} q_{ij}$, and the integrated
  cost objective $f_{\mathrm{cost}}(x)$.
- `Papers.arxiv_2211_09306.OrderInstance.costFunction_indicator_eq_ordersCost`,
  `Papers.arxiv_2211_09306.OrderInstance.partQty_le_toolEdge_mul_partsPerEdge`,
  `Papers.arxiv_2211_09306.paperMachiningParams`,
  `Papers.arxiv_2211_09306.paperMachiningParams_isPositive`: consistency between `costFunction`
  and `ordersCost`, tool-edge sufficiency, and the benchmark experimental parameter set from
  Section 6.1.

## Source correspondence

Corresponds to `IDM.tex`:
- Section 2:
  `MachiningParams`, `mrr`, `partMachiningTime`, `cuttingSpeed`, `taylorToolLife`,
  `taylorToolLife_eq_iff`, `singlePartCost`, `ordersCost`.
- Section 3:
  `logistic_boundary_iff_taylor`, `OrderInstance`,
  `OrderInstance.toolLifeMatrix`, `OrderInstance.machiningTimeMatrix`,
  `OrderInstance.singlePartTimeMatrix`,
  `OrderInstance.partsPerEdge`, `OrderInstance.toolEdgeMatrix`,
  `OrderInstance.totalTimeMatrix`, `OrderInstance.costFunction`, `OrderInstance.speedIndicator`.
- Section 6.1: `paperMachiningParams`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_09306

/-! ### Physical milling, Taylor tool-life, and cost parameters -/

/-- Physical milling, Taylor tool-life, and production cost parameters for a single-machine
milling shop: radial depth of cut `a`, axial depth of cut `b`, feed per tooth `f_t`, number of
teeth `N_t`, tool diameter `D`, Taylor constants `C` and `N`, machine operating cost rate `r_m`,
tool-edge change time `t_ch`, and cost per tool edge `C_te`. -/
@[ext]
structure MachiningParams where
  /-- Radial depth of cut $a$. -/
  a : ℝ
  /-- Axial depth of cut $b$. -/
  b : ℝ
  /-- Feed per tooth $f_t$. -/
  feedPerTooth : ℝ
  /-- Number of teeth $N_t$. -/
  teethCount : ℕ
  /-- Tool diameter $D$. -/
  D : ℝ
  /-- Taylor tool-life constant $C$. -/
  C : ℝ
  /-- Taylor tool-life exponent $N$. -/
  N : ℝ
  /-- Machine tool operating cost rate $r_m$ (cost per unit time). -/
  machineCostRate : ℝ
  /-- Time required to change a tool edge $t_{ch}$. -/
  edgeChangeTime : ℝ
  /-- Cost per tool edge $C_{te}$. -/
  edgeCost : ℝ

/-- Strict positivity of the physical milling parameters and nonnegativity of the cost
parameters. -/
def MachiningParams.IsPositive (P : MachiningParams) : Prop :=
  0 < P.a ∧ 0 < P.b ∧ 0 < P.feedPerTooth ∧ 0 < P.teethCount ∧ 0 < P.D ∧ 0 < P.C ∧ 0 < P.N ∧
    0 ≤ P.machineCostRate ∧ 0 ≤ P.edgeChangeTime ∧ 0 ≤ P.edgeCost

/-- Definitional unfolding of `MachiningParams.IsPositive`. -/
lemma MachiningParams.isPositive_def (P : MachiningParams) :
    P.IsPositive = (0 < P.a ∧ 0 < P.b ∧ 0 < P.feedPerTooth ∧ 0 < P.teethCount ∧ 0 < P.D ∧
      0 < P.C ∧ 0 < P.N ∧ 0 ≤ P.machineCostRate ∧ 0 ≤ P.edgeChangeTime ∧ 0 ≤ P.edgeCost) :=
  rfl

/-- Material removal rate $\mathrm{MRR}(\Omega) = a b f_t N_t \Omega$. -/
def mrr (P : MachiningParams) (ω : ℝ) : ℝ :=
  P.a * P.b * P.feedPerTooth * (P.teethCount : ℝ) * ω

/-- Definitional unfolding of `mrr`. -/
lemma mrr_def (P : MachiningParams) (ω : ℝ) :
    mrr P ω = P.a * P.b * P.feedPerTooth * (P.teethCount : ℝ) * ω :=
  rfl

/-- Material removal rate is strictly positive for positive milling parameters and spindle
speed. -/
theorem mrr_pos {P : MachiningParams} (hP : P.IsPositive) {ω : ℝ} (hω : 0 < ω) :
    0 < mrr P ω := by
  obtain ⟨ha, hb, hfeed, hteeth, -, -, -, -, -, -⟩ := hP
  have hteeth' : (0 : ℝ) < (P.teethCount : ℝ) := Nat.cast_pos.mpr hteeth
  rw [mrr_def]
  positivity

/-- Machining time $t = v / (a b f_t N_t \Omega)$ for a single part of removal volume `v` at
spindle speed `ω`. -/
noncomputable def partMachiningTime (P : MachiningParams) (v ω : ℝ) : ℝ :=
  v / mrr P ω

/-- Definitional unfolding of `partMachiningTime`. -/
lemma partMachiningTime_def (P : MachiningParams) (v ω : ℝ) :
    partMachiningTime P v ω = v / mrr P ω :=
  rfl

/-- Part machining time is strictly positive when `v > 0` and `ω > 0`. -/
theorem partMachiningTime_pos {P : MachiningParams} (hP : P.IsPositive) {v ω : ℝ}
    (hv : 0 < v) (hω : 0 < ω) :
    0 < partMachiningTime P v ω :=
  div_pos hv (mrr_pos hP hω)

/-- Higher spindle speed strictly decreases single-part machining time for positive removal
volume. -/
theorem partMachiningTime_strictAnti {P : MachiningParams} (hP : P.IsPositive) {v ω₁ ω₂ : ℝ}
    (hv : 0 < v) (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂) :
    partMachiningTime P v ω₂ < partMachiningTime P v ω₁ := by
  rcases hP with ⟨ha, hb, hfeed, hteeth, hD, hC, hN, hrate, htchange, hedge⟩
  have hP' : P.IsPositive := ⟨ha, hb, hfeed, hteeth, hD, hC, hN, hrate, htchange, hedge⟩
  have hteeth' : (0 : ℝ) < (P.teethCount : ℝ) := Nat.cast_pos.mpr hteeth
  have hcoeff : 0 < P.a * P.b * P.feedPerTooth * (P.teethCount : ℝ) := by positivity
  have hmrr₁ : 0 < mrr P ω₁ := mrr_pos hP' hω₁
  have hmrr_lt : mrr P ω₁ < mrr P ω₂ := by
    rw [mrr_def, mrr_def]
    exact mul_lt_mul_of_pos_left hω hcoeff
  rw [partMachiningTime_def, partMachiningTime_def]
  exact div_lt_div_of_pos_left hv hmrr₁ hmrr_lt

/-- Peripheral cutting speed $V = \pi D \Omega$. -/
noncomputable def cuttingSpeed (P : MachiningParams) (ω : ℝ) : ℝ :=
  Real.pi * P.D * ω

/-- Definitional unfolding of `cuttingSpeed`. -/
lemma cuttingSpeed_def (P : MachiningParams) (ω : ℝ) :
    cuttingSpeed P ω = Real.pi * P.D * ω :=
  rfl

/-- Peripheral cutting speed is strictly positive for positive tool diameter and spindle speed. -/
theorem cuttingSpeed_pos {P : MachiningParams} (hP : P.IsPositive) {ω : ℝ} (hω : 0 < ω) :
    0 < cuttingSpeed P ω := by
  obtain ⟨-, -, -, -, hD, -, -, -, -, -⟩ := hP
  rw [cuttingSpeed_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Taylor tool-life model $T = (C / (\pi D \Omega))^{1 / N}$. -/
noncomputable def taylorToolLife (P : MachiningParams) (ω : ℝ) : ℝ :=
  (P.C / cuttingSpeed P ω) ^ (1 / P.N)

/-- Definitional unfolding of `taylorToolLife`. -/
lemma taylorToolLife_def (P : MachiningParams) (ω : ℝ) :
    taylorToolLife P ω = (P.C / cuttingSpeed P ω) ^ (1 / P.N) :=
  rfl

/-- Taylor tool life is strictly positive for positive parameters and spindle speed. -/
theorem taylorToolLife_pos {P : MachiningParams} (hP : P.IsPositive) {ω : ℝ} (hω : 0 < ω) :
    0 < taylorToolLife P ω := by
  have hC : 0 < P.C := hP.2.2.2.2.2.1
  rw [taylorToolLife_def]
  exact Real.rpow_pos_of_pos (div_pos hC (cuttingSpeed_pos hP hω)) _

/-- Equivalence between the explicit Taylor tool-life formula $T = (C / V)^{1 / N}$ and the
implicit Taylor power law $V T^N = C$ for positive $V, C, N$. -/
theorem taylor_power_law_iff {V C N T : ℝ} (hV : 0 < V) (hC : 0 < C) (hN : 0 < N) :
    T = (C / V) ^ (1 / N) ↔ 0 < T ∧ V * T ^ N = C := by
  have hCV : 0 < C / V := div_pos hC hV
  constructor
  · rintro rfl
    refine ⟨Real.rpow_pos_of_pos hCV _, ?_⟩
    rw [← Real.rpow_mul hCV.le, one_div_mul_cancel hN.ne', Real.rpow_one,
      mul_div_cancel₀ _ hV.ne']
  · rintro ⟨hT, hVT⟩
    have hTN : T ^ N = C / V := by
      rw [eq_div_iff hV.ne', mul_comm]
      exact hVT
    calc
      T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ = T ^ (N * (1 / N)) := by rw [mul_one_div_cancel hN.ne']
      _ = (T ^ N) ^ (1 / N) := Real.rpow_mul hT.le N (1 / N)
      _ = (C / V) ^ (1 / N) := by rw [hTN]

/-- Specialization of `taylor_power_law_iff` to `cuttingSpeed P ω` and `taylorToolLife P ω`. -/
theorem cuttingSpeed_mul_taylorToolLife_rpow {P : MachiningParams} (hP : P.IsPositive)
    {ω : ℝ} (hω : 0 < ω) :
    cuttingSpeed P ω * (taylorToolLife P ω) ^ P.N = P.C := by
  have hC : 0 < P.C := hP.2.2.2.2.2.1
  have hN : 0 < P.N := hP.2.2.2.2.2.2.1
  exact ((taylor_power_law_iff (cuttingSpeed_pos hP hω) hC hN).mp rfl).2

/-- Equivalence between the physics-guided logistic regression decision boundary
$\log(T) = -(\theta_1 / \theta_2) \log(V) - (\theta_0 / \theta_2)$ and the Taylor tool-life model
$T = (C / V)^{1 / N}$ with $N = \theta_2 / \theta_1$ and $C = \exp(-\theta_0 / \theta_1)$. -/
theorem logistic_boundary_iff_taylor {V T θ₀ θ₁ θ₂ : ℝ} (hV : 0 < V) (hT : 0 < T)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    Real.log T = -(θ₁ / θ₂) * Real.log V - θ₀ / θ₂ ↔
      T = (Real.exp (-θ₀ / θ₁) / V) ^ (1 / (θ₂ / θ₁)) := by
  have hC : 0 < Real.exp (-θ₀ / θ₁) := Real.exp_pos _
  have hbase : 0 < Real.exp (-θ₀ / θ₁) / V := div_pos hC hV
  have hlog_eq : Real.log ((Real.exp (-θ₀ / θ₁) / V) ^ (1 / (θ₂ / θ₁))) =
      -(θ₁ / θ₂) * Real.log V - θ₀ / θ₂ := by
    rw [Real.log_rpow hbase, Real.log_div hC.ne' hV.ne', Real.log_exp, one_div_div]
    field_simp [hθ₁.ne', hθ₂.ne']
    ring
  rw [← hlog_eq]
  exact ⟨fun h ↦ Real.log_injOn_pos (Set.mem_Ioi.mpr hT)
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hbase _)) h,
    fun h ↦ congrArg Real.log h⟩

/-- Increasing spindle speed strictly reduces Taylor tool life, formalizing the speed–tool-life
trade-off. -/
theorem taylorToolLife_strictAnti {P : MachiningParams} (hP : P.IsPositive) {ω₁ ω₂ : ℝ}
    (hω₁ : 0 < ω₁) (hω : ω₁ < ω₂) :
    taylorToolLife P ω₂ < taylorToolLife P ω₁ := by
  have hD : 0 < P.D := hP.2.2.2.2.1
  have hC : 0 < P.C := hP.2.2.2.2.2.1
  have hN : 0 < P.N := hP.2.2.2.2.2.2.1
  have hV₁ : 0 < cuttingSpeed P ω₁ := cuttingSpeed_pos hP hω₁
  have hV₂ : 0 < cuttingSpeed P ω₂ := cuttingSpeed_pos hP (hω₁.trans hω)
  have hpiD : 0 < Real.pi * P.D := mul_pos Real.pi_pos hD
  have hV_lt : cuttingSpeed P ω₁ < cuttingSpeed P ω₂ := by
    rw [cuttingSpeed_def, cuttingSpeed_def]
    exact mul_lt_mul_of_pos_left hω hpiD
  have hdiv_lt : P.C / cuttingSpeed P ω₂ < P.C / cuttingSpeed P ω₁ :=
    div_lt_div_of_pos_left hC hV₁ hV_lt
  rw [taylorToolLife_def, taylorToolLife_def]
  exact Real.rpow_lt_rpow (div_pos hC hV₂).le hdiv_lt (one_div_pos.mpr hN)

/-- Single-part expected cost $C_p = r_m t + (r_m t_{ch} + C_{te}) t / T$. -/
noncomputable def singlePartCost (P : MachiningParams) (t T : ℝ) : ℝ :=
  P.machineCostRate * t + (P.machineCostRate * P.edgeChangeTime + P.edgeCost) * t / T

/-- Definitional unfolding of `singlePartCost`. -/
lemma singlePartCost_def (P : MachiningParams) (t T : ℝ) :
    singlePartCost P t T =
      P.machineCostRate * t + (P.machineCostRate * P.edgeChangeTime + P.edgeCost) * t / T :=
  rfl

/-- Multi-order production cost
$C_o = \sum_{j} \bigl(r_m p_j + (r_m t_{ch} + C_{te}) q_j\bigr)$. -/
def ordersCost {n : ℕ} (P : MachiningParams) (p q : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n,
    (P.machineCostRate * p j + (P.machineCostRate * P.edgeChangeTime + P.edgeCost) * q j)

/-- Definitional unfolding of `ordersCost`. -/
lemma ordersCost_def {n : ℕ} (P : MachiningParams) (p q : Fin n → ℝ) :
    ordersCost P p q =
      ∑ j : Fin n,
        (P.machineCostRate * p j + (P.machineCostRate * P.edgeChangeTime + P.edgeCost) * q j) :=
  rfl

/-- For a single order (`n = 1`) with $p_0 = t$ and fractional edge consumption $q_0 = t / T$,
`ordersCost` reduces to `singlePartCost`. -/
theorem ordersCost_fin_one_eq_singlePartCost (P : MachiningParams) (t T : ℝ) :
    ordersCost P (fun _ : Fin 1 ↦ t) (fun _ : Fin 1 ↦ t / T) = singlePartCost P t T := by
  rw [ordersCost_def, singlePartCost_def, Fin.sum_univ_one, mul_div_assoc]

/-! ### Multi-order instance and derived matrices -/

/-- A multi-order IDM instance with `m` candidate stable spindle speeds and `n` orders:
physical/cost parameters `params`, part quantities `partQty` ($l_j$), per-part removal volumes
`partVol` ($v_j$), and candidate stable spindle-speed matrix `spindleSpeed` ($\mathbf{\Omega}$). -/
@[ext]
structure OrderInstance (m n : ℕ) where
  /-- Physical milling, tool-life, and cost parameters. -/
  params : MachiningParams
  /-- Number of parts $l_j$ in each order $j$. -/
  partQty : Fin n → ℕ
  /-- Volume $v_j$ to be removed per part in order $j$. -/
  partVol : Fin n → ℝ
  /-- Candidate stable spindle speed $\Omega_{ij}$ for speed $i$ and order $j$. -/
  spindleSpeed : Matrix (Fin m) (Fin n) ℝ

namespace OrderInstance

variable {m n : ℕ}

/-- Well-posedness of an `OrderInstance`: positive physical parameters, positive part quantities
and removal volumes, positive spindle speeds, and every candidate speed provides enough tool life
to finish at least one complete part ($t_{ij} \le T_{ij}$). -/
def IsWellPosed (inst : OrderInstance m n) : Prop :=
  inst.params.IsPositive ∧
    (∀ j, 0 < inst.partQty j) ∧
    (∀ j, 0 < inst.partVol j) ∧
    (∀ i j, 0 < inst.spindleSpeed i j) ∧
    (∀ i j, partMachiningTime inst.params (inst.partVol j) (inst.spindleSpeed i j) ≤
      taylorToolLife inst.params (inst.spindleSpeed i j))

/-- Definitional unfolding of `OrderInstance.IsWellPosed`. -/
lemma isWellPosed_def (inst : OrderInstance m n) :
    inst.IsWellPosed =
      (inst.params.IsPositive ∧
        (∀ j, 0 < inst.partQty j) ∧
        (∀ j, 0 < inst.partVol j) ∧
        (∀ i j, 0 < inst.spindleSpeed i j) ∧
        (∀ i j, partMachiningTime inst.params (inst.partVol j) (inst.spindleSpeed i j) ≤
          taylorToolLife inst.params (inst.spindleSpeed i j))) :=
  rfl

/-- Tool-life matrix $\mathbf{T} \in \mathbb{R}^{m \times n}$ with entries
$T_{ij} = (C / (\pi D \Omega_{ij}))^{1 / N}$. -/
noncomputable def toolLifeMatrix (inst : OrderInstance m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ taylorToolLife inst.params (inst.spindleSpeed i j)

@[simp]
lemma toolLifeMatrix_apply (inst : OrderInstance m n) (i : Fin m) (j : Fin n) :
    inst.toolLifeMatrix i j = taylorToolLife inst.params (inst.spindleSpeed i j) :=
  rfl

/-- Single-part machining time matrix $t_{ij} = v_j / (a b f_t N_t \Omega_{ij})$. -/
noncomputable def singlePartTimeMatrix (inst : OrderInstance m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ partMachiningTime inst.params (inst.partVol j) (inst.spindleSpeed i j)

@[simp]
lemma singlePartTimeMatrix_apply (inst : OrderInstance m n) (i : Fin m) (j : Fin n) :
    inst.singlePartTimeMatrix i j =
      partMachiningTime inst.params (inst.partVol j) (inst.spindleSpeed i j) :=
  rfl

/-- Order total machining time matrix $\mathbf{P} \in \mathbb{R}^{m \times n}$ with entries
$p_{ij} = v_j l_j / (a b f_t N_t \Omega_{ij})$. -/
noncomputable def machiningTimeMatrix (inst : OrderInstance m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (inst.partVol j * (inst.partQty j : ℝ)) / mrr inst.params (inst.spindleSpeed i j)

@[simp]
lemma machiningTimeMatrix_apply (inst : OrderInstance m n) (i : Fin m) (j : Fin n) :
    inst.machiningTimeMatrix i j =
      (inst.partVol j * (inst.partQty j : ℝ)) / mrr inst.params (inst.spindleSpeed i j) :=
  rfl

/-- Total machining time of order `j` at speed `i` equals `l_j * t_{ij}`. -/
theorem machiningTimeMatrix_eq_partQty_mul_singlePartTime (inst : OrderInstance m n)
    (i : Fin m) (j : Fin n) :
    inst.machiningTimeMatrix i j = (inst.partQty j : ℝ) * inst.singlePartTimeMatrix i j := by
  simp [machiningTimeMatrix_apply, singlePartTimeMatrix_apply, partMachiningTime_def]
  ring

/-- Number of complete parts of order `j` machined by a single tool edge at speed `i`,
$\lfloor T_{ij} / t_{ij} \rfloor$. -/
noncomputable def partsPerEdge (inst : OrderInstance m n) (i : Fin m) (j : Fin n) : ℕ :=
  Nat.floor (inst.toolLifeMatrix i j / inst.singlePartTimeMatrix i j)

/-- Definitional unfolding of `partsPerEdge`. -/
lemma partsPerEdge_def (inst : OrderInstance m n) (i : Fin m) (j : Fin n) :
    inst.partsPerEdge i j =
      Nat.floor (inst.toolLifeMatrix i j / inst.singlePartTimeMatrix i j) :=
  rfl

/-- Tool-edge count matrix $\mathbf{Q} \in \mathbb{N}^{m \times n}$ with entries
$q_{ij} = \lceil l_j / \lfloor T_{ij} / t_{ij} \rfloor \rceil$. -/
noncomputable def toolEdgeMatrix (inst : OrderInstance m n) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ Nat.ceil ((inst.partQty j : ℝ) / (inst.partsPerEdge i j : ℝ))

@[simp]
lemma toolEdgeMatrix_apply (inst : OrderInstance m n) (i : Fin m) (j : Fin n) :
    inst.toolEdgeMatrix i j = Nat.ceil ((inst.partQty j : ℝ) / (inst.partsPerEdge i j : ℝ)) :=
  rfl

/-- Total processing time matrix $\mathbf{H} \in \mathbb{R}^{m \times n}$ with entries
$h_{ij} = p_{ij} + t_{ch} q_{ij}$. -/
noncomputable def totalTimeMatrix (inst : OrderInstance m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    inst.machiningTimeMatrix i j + inst.params.edgeChangeTime * (inst.toolEdgeMatrix i j : ℝ)

@[simp]
lemma totalTimeMatrix_apply (inst : OrderInstance m n) (i : Fin m) (j : Fin n) :
    inst.totalTimeMatrix i j =
      inst.machiningTimeMatrix i j + inst.params.edgeChangeTime * (inst.toolEdgeMatrix i j : ℝ) :=
  rfl

/-- Unit cost matrix with entries $c_{ij} = r_m h_{ij} + C_{te} q_{ij}$. -/
noncomputable def unitCostMatrix (inst : OrderInstance m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    inst.params.machineCostRate * inst.totalTimeMatrix i j +
      inst.params.edgeCost * (inst.toolEdgeMatrix i j : ℝ)

@[simp]
lemma unitCostMatrix_apply (inst : OrderInstance m n) (i : Fin m) (j : Fin n) :
    inst.unitCostMatrix i j =
      inst.params.machineCostRate * inst.totalTimeMatrix i j +
        inst.params.edgeCost * (inst.toolEdgeMatrix i j : ℝ) :=
  rfl

/-- Expanding $h_{ij} = p_{ij} + t_{ch} q_{ij}$ shows that the per-order unit cost equals
$r_m p_{ij} + (r_m t_{ch} + C_{te}) q_{ij}$. -/
theorem unitCostMatrix_eq_expanded (inst : OrderInstance m n) (i : Fin m) (j : Fin n) :
    inst.unitCostMatrix i j =
      inst.params.machineCostRate * inst.machiningTimeMatrix i j +
        (inst.params.machineCostRate * inst.params.edgeChangeTime + inst.params.edgeCost) *
          (inst.toolEdgeMatrix i j : ℝ) := by
  simp only [unitCostMatrix_apply, totalTimeMatrix_apply]
  ring

/-- Integrated learning-based cost objective
$f_{\mathrm{cost}}(x) = \sum_{j} \sum_{i} (r_m h_{ij} + C_{te} q_{ij}) x_{ij}$. -/
noncomputable def costFunction (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin n, ∑ i : Fin m, inst.unitCostMatrix i j * x i j

/-- Definitional unfolding of `costFunction`. -/
lemma costFunction_def (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) :
    inst.costFunction x = ∑ j : Fin n, ∑ i : Fin m, inst.unitCostMatrix i j * x i j :=
  rfl

/-- Expanded formula for `costFunction` in terms of `r_m`, `totalTimeMatrix`, `C_te`, and
`toolEdgeMatrix`. -/
theorem costFunction_eq_sum (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) :
    inst.costFunction x =
      ∑ j : Fin n, ∑ i : Fin m,
        (inst.params.machineCostRate * inst.totalTimeMatrix i j +
          inst.params.edgeCost * (inst.toolEdgeMatrix i j : ℝ)) * x i j :=
  rfl

/-- Indicator matrix $x_{ij} = 1$ if `s j = i` and `0` otherwise for a speed assignment
`s : Fin n → Fin m`. -/
def speedIndicator (s : Fin n → Fin m) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if s j = i then 1 else 0

@[simp]
lemma speedIndicator_apply (s : Fin n → Fin m) (i : Fin m) (j : Fin n) :
    speedIndicator s i j = if s j = i then 1 else 0 :=
  rfl

/-- Evaluating `costFunction` at the indicator matrix of a speed assignment `s` sums the selected
per-order unit costs. -/
theorem costFunction_speedIndicator (inst : OrderInstance m n) (s : Fin n → Fin m) :
    inst.costFunction (speedIndicator s) = ∑ j : Fin n, inst.unitCostMatrix (s j) j := by
  rw [costFunction_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (s j)]
  · simp [speedIndicator_apply]
  · intro i _ hi
    simp [speedIndicator_apply, hi.symm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Evaluating `costFunction` at `speedIndicator s` recovers the multi-order cost `ordersCost`
with selected machining times and tool-edge counts. -/
theorem costFunction_indicator_eq_ordersCost (inst : OrderInstance m n) (s : Fin n → Fin m) :
    inst.costFunction (speedIndicator s) =
      ordersCost inst.params (fun j ↦ inst.machiningTimeMatrix (s j) j)
        (fun j ↦ (inst.toolEdgeMatrix (s j) j : ℝ)) := by
  rw [costFunction_speedIndicator, ordersCost_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact inst.unitCostMatrix_eq_expanded (s j) j

/-- In a well-posed instance, every tool edge completes at least one part at every candidate
spindle speed. -/
theorem partsPerEdge_pos {inst : OrderInstance m n} (h : inst.IsWellPosed)
    (i : Fin m) (j : Fin n) :
    0 < inst.partsPerEdge i j := by
  obtain ⟨hP, -, hv, hω, hle⟩ := h
  rw [partsPerEdge_def]
  have ht : 0 < inst.singlePartTimeMatrix i j := partMachiningTime_pos hP (hv j) (hω i j)
  have hge : (1 : ℝ) ≤ inst.toolLifeMatrix i j / inst.singlePartTimeMatrix i j :=
    (one_le_div ht).mpr (hle i j)
  exact Nat.floor_pos.mpr hge

/-- In a well-posed instance, every order requires at least one tool edge at every candidate
spindle speed. -/
theorem toolEdgeMatrix_pos {inst : OrderInstance m n} (h : inst.IsWellPosed)
    (i : Fin m) (j : Fin n) :
    0 < inst.toolEdgeMatrix i j := by
  have hl : (0 : ℝ) < (inst.partQty j : ℝ) := Nat.cast_pos.mpr (h.2.1 j)
  have hk : (0 : ℝ) < (inst.partsPerEdge i j : ℝ) := Nat.cast_pos.mpr (partsPerEdge_pos h i j)
  rw [toolEdgeMatrix_apply]
  exact Nat.ceil_pos.mpr (div_pos hl hk)

/-- In a well-posed instance, `q_{ij}` tool edges provide enough capacity to machine all `l_j`
parts of order `j`. -/
theorem partQty_le_toolEdge_mul_partsPerEdge {inst : OrderInstance m n} (h : inst.IsWellPosed)
    (i : Fin m) (j : Fin n) :
    inst.partQty j ≤ inst.toolEdgeMatrix i j * inst.partsPerEdge i j := by
  have hk : (0 : ℝ) < (inst.partsPerEdge i j : ℝ) := Nat.cast_pos.mpr (partsPerEdge_pos h i j)
  have hceil : (inst.partQty j : ℝ) / (inst.partsPerEdge i j : ℝ) ≤
      (inst.toolEdgeMatrix i j : ℝ) := by
    rw [toolEdgeMatrix_apply]
    exact Nat.le_ceil _
  have hmul : (inst.partQty j : ℝ) ≤
      (inst.toolEdgeMatrix i j : ℝ) * (inst.partsPerEdge i j : ℝ) :=
    (div_le_iff₀ hk).mp hceil
  exact_mod_cast hmul

/-- In a well-posed instance, total machining time `p_{ij}` is strictly positive. -/
theorem machiningTimeMatrix_pos {inst : OrderInstance m n} (h : inst.IsWellPosed)
    (i : Fin m) (j : Fin n) :
    0 < inst.machiningTimeMatrix i j := by
  obtain ⟨hP, hl, hv, hω, -⟩ := h
  rw [machiningTimeMatrix_apply]
  have hl' : (0 : ℝ) < (inst.partQty j : ℝ) := Nat.cast_pos.mpr (hl j)
  exact div_pos (mul_pos (hv j) hl') (mrr_pos hP (hω i j))

/-- In a well-posed instance, total processing time `h_{ij} = p_{ij} + t_ch * q_{ij}` is strictly
positive. -/
theorem totalTimeMatrix_pos {inst : OrderInstance m n} (h : inst.IsWellPosed)
    (i : Fin m) (j : Fin n) :
    0 < inst.totalTimeMatrix i j := by
  have hp : 0 < inst.machiningTimeMatrix i j := machiningTimeMatrix_pos h i j
  have htchange : 0 ≤ inst.params.edgeChangeTime := h.1.2.2.2.2.2.2.2.2.1
  have hq : (0 : ℝ) ≤ (inst.toolEdgeMatrix i j : ℝ) := Nat.cast_nonneg _
  rw [totalTimeMatrix_apply]
  linarith [mul_nonneg htchange hq]

/-- In a well-posed instance, per-order unit cost `c_{ij}` is nonnegative. -/
theorem unitCostMatrix_nonneg {inst : OrderInstance m n} (h : inst.IsWellPosed)
    (i : Fin m) (j : Fin n) :
    0 ≤ inst.unitCostMatrix i j := by
  have hh : 0 ≤ inst.totalTimeMatrix i j := (totalTimeMatrix_pos h i j).le
  have hrate : 0 ≤ inst.params.machineCostRate := h.1.2.2.2.2.2.2.2.1
  have hedge : 0 ≤ inst.params.edgeCost := h.1.2.2.2.2.2.2.2.2.2
  have hq : (0 : ℝ) ≤ (inst.toolEdgeMatrix i j : ℝ) := Nat.cast_nonneg _
  rw [unitCostMatrix_apply]
  exact add_nonneg (mul_nonneg hrate hh) (mul_nonneg hedge hq)

end OrderInstance

/-! ### Benchmark machine-tool parameters from Section 5.1 -/

/-- The experimental single-insert endmill parameter set from Section 5.1 of the paper in
consistent units (`mm` and `min` for volume removal; `m` and `min` for cutting speed, i.e.
$D = 19.05\,\mathrm{mm} = 0.01905\,\mathrm{m}$ so $V = \pi D \Omega$ is in $\mathrm{m/min}$
for $\Omega$ in $\mathrm{rpm}$):
$a = 4.7\,\mathrm{mm}$, $b = 3\,\mathrm{mm}$, $f_t = 0.06\,\mathrm{mm}$, $N_t = 1$,
$D = 0.01905\,\mathrm{m}$, $C = 735.2\,\mathrm{m/min}$, $N = 0.388$,
$r_m = 2\,\$/\mathrm{min}$, $t_{ch} = 2\,\mathrm{min}$, and $C_{te} = 12.5\,\$$. -/
noncomputable def paperMachiningParams : MachiningParams where
  a := 47 / 10
  b := 3
  feedPerTooth := 6 / 100
  teethCount := 1
  D := 1905 / 100000
  C := 7352 / 10
  N := 388 / 1000
  machineCostRate := 2
  edgeChangeTime := 2
  edgeCost := 25 / 2

@[simp] lemma paperMachiningParams_a : paperMachiningParams.a = 47 / 10 := rfl
@[simp] lemma paperMachiningParams_b : paperMachiningParams.b = 3 := rfl
@[simp] lemma paperMachiningParams_feedPerTooth : paperMachiningParams.feedPerTooth = 6 / 100 := rfl
@[simp] lemma paperMachiningParams_teethCount : paperMachiningParams.teethCount = 1 := rfl
@[simp] lemma paperMachiningParams_D : paperMachiningParams.D = 1905 / 100000 := rfl
@[simp] lemma paperMachiningParams_C : paperMachiningParams.C = 7352 / 10 := rfl
@[simp] lemma paperMachiningParams_N : paperMachiningParams.N = 388 / 1000 := rfl
@[simp] lemma paperMachiningParams_machineCostRate : paperMachiningParams.machineCostRate = 2 := rfl
@[simp] lemma paperMachiningParams_edgeChangeTime : paperMachiningParams.edgeChangeTime = 2 := rfl
@[simp] lemma paperMachiningParams_edgeCost : paperMachiningParams.edgeCost = 25 / 2 := rfl

/-- The benchmark parameter set `paperMachiningParams` satisfies `MachiningParams.IsPositive`. -/
theorem paperMachiningParams_isPositive : paperMachiningParams.IsPositive := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [paperMachiningParams] <;> norm_num

end Papers.arxiv_2211_09306
