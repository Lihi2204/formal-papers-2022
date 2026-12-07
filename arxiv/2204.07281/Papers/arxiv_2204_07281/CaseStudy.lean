module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Philip A. Tominac, Victor M.
   Zavala, "Pricing and Remunerating Electricity Storage Flexibility Using Virtual Links",
   arXiv:2204.07281 (v3), https://arxiv.org/abs/2204.07281. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2204_07281.BaseESRMarket
public import Papers.arxiv_2204_07281.RobustESRMarket
public import Papers.arxiv_2204_07281.VirtualLinkMarket

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Node Three-Time Case Study and Boundary Counterexamples

Formalization of Section 4.1 (`3-time, single-node system`, `main_v4.tex:448-509`, Equation
`(4.24)`, Tables 1 and 2) of Weiqi Zhang, Philip A. Tominac, and Victor M. Zavala, *Pricing and
Remunerating Electricity Storage Flexibility Using Virtual Links* (`arXiv:2204.07281v3`), together
with genuine-carrier boundary counterexamples supporting `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2204_07281.singleNodeESRParams`,
  `Papers.arxiv_2204_07281.singleNodeESRParams_wellPosed`,
  `Papers.arxiv_2204_07281.singleNodeMarket`,
  `Papers.arxiv_2204_07281.isCompleteVirtualLinks_singleNode`: concrete instantiation of the
  3-time, single-node system (`main_v4.tex:452-456`) and joint non-vacuity of the main market
  hypotheses.
- `Papers.arxiv_2204_07281.SatisfiesGeneratorRamping`,
  `Papers.arxiv_2204_07281.IsFeasibleRampBaseESR`,
  `Papers.arxiv_2204_07281.IsOptimalRampBaseESR`,
  `Papers.arxiv_2204_07281.IsRampLagrangianSaddleBaseESR`,
  `Papers.arxiv_2204_07281.IsFeasibleRampRobustESR`,
  `Papers.arxiv_2204_07281.IsOptimalRampRobustESR`,
  `Papers.arxiv_2204_07281.IsRampLagrangianSaddleRobustESR`,
  `Papers.arxiv_2204_07281.IsFeasibleRampVLMarketRobust`,
  `Papers.arxiv_2204_07281.IsOptimalRampVLMarketRobust`,
  `Papers.arxiv_2204_07281.scenarioDeltaP`,
  `Papers.arxiv_2204_07281.scenarioS0`: ramping constraint `(4.24)`, ramp-constrained market
  optimality/saddle predicates, and Scenarios 1--4 parameters (Table 1).
- `Papers.arxiv_2204_07281.scenario3_baseESR_noncompl_witness`,
  `Papers.arxiv_2204_07281.scenario3_robustESR_optimal_witness`,
  `Papers.arxiv_2204_07281.scenario3_vl_lift_exists`: analytical verification of Scenario 3
  (`main_v4.tex:489, 494, 505`) at nominal ESR bids $\alpha^{sc} = \alpha^{sd} = 0.1$, proving
  primal and dual-price optimality under `(4.24)`, simultaneous charging/discharging in `(3.9)`
  (welfare $956819/258 \approx 3708.60$), and complementarity with robust SOC cap
  $s_1 = 99 < 100$ in `(3.15)` and `(3.19)` (welfare $65407/18 \approx 3633.72$).
- `Papers.arxiv_2204_07281.scenario4_compl_below_threshold`: analytical verification of
  Scenario 4 (`main_v4.tex:490, 495, 508`), proving primal and dual-price optimality
  ($\pi_0 = -24.9$) under `(4.24)` and showing `(3.13)` is sufficient but not necessary.
- `Papers.arxiv_2204_07281.counterexample_theorem1_nonstrict_threshold`: counterexample on a
  well-posed ESR showing that equality in `(3.13)` permits non-complementary optimal schedules
  when $\eta_b < 1$.

## Source correspondence

- Section 4.1 (`main_v4.tex:448-509`), Equation `(4.24)`, Table 1,
  and Table 2: `singleNodeESRParams`, `singleNodeMarket`,
  `SatisfiesGeneratorRamping`, `scenario3_baseESR_noncompl_witness`,
  `scenario3_robustESR_optimal_witness`, `scenario3_vl_lift_exists`,
  `scenario4_compl_below_threshold`.
- Theorem 1 (`(3.13)`):
  `counterexample_theorem1_nonstrict_threshold`.

## Formalization Notes

- In `(3.13)` (`main_v4.tex:264`), the non-strict price inequality
  $\pi^*_{b,t} \ge -\frac{1}{1-\eta_b}(\eta_b \alpha^{sd}_{b,t} + \alpha^{sc}_{b,t})$ leaves zero
  marginal profit to simultaneous charging and discharging at equality when $\eta_b < 1$, so a
  non-complementary schedule can attain the exact same optimal objective
  (`counterexample_theorem1_nonstrict_threshold`). Strict inequality `>` guarantees universal
  complementarity (`baseESR_complementarity_of_strict`), while `≥` guarantees existence of an
  equal-profit complementary optimum (`exists_optimalESRProfitMax_compl_of_ge`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_07281

/-! ### Section 4.1: Single-Node Three-Time System -/

private instance instIsEmptyDirectedEdgeEmpty : IsEmpty (DirectedEdge Empty) :=
  ⟨fun k ↦ by cases k with | pos l => exact Empty.elim l | neg l => exact Empty.elim l⟩

/-- ESR physical parameters for the 3-time, single-node case study (`main_v4.tex:456`):
$\eta^c = 0.9$, $\eta^d = 0.8$, $\underline{s} = 0$, $\bar{s} = 100$, $\bar{p} = 10$, and
parametric initial state of charge $s_0$. -/
@[expose] noncomputable def singleNodeESRParams (s0 : ℝ) : ESRParams where
  etaC := 9 / 10
  etaD := 4 / 5
  sMin := 0
  sMax := 100
  s0 := s0
  pMax := 10

private theorem singleNodeESRParams_def (s0 : ℝ) :
    singleNodeESRParams s0 =
      { etaC := 9 / 10, etaD := 4 / 5, sMin := 0, sMax := 100, s0 := s0, pMax := 10 } :=
  rfl

/-- Verification that `singleNodeESRParams s0` satisfies all physical well-posedness bounds
whenever $0 \le s_0 \le 100$. -/
theorem singleNodeESRParams_wellPosed {s0 : ℝ} (hs0 : 0 ≤ s0) (hs1 : s0 ≤ 100) :
    (singleNodeESRParams s0).WellPosed where
  etaC_nonneg := by rw [singleNodeESRParams_def]; norm_num
  etaC_le_one := by rw [singleNodeESRParams_def]; norm_num
  etaD_pos := by rw [singleNodeESRParams_def]; norm_num
  etaD_le_one := by rw [singleNodeESRParams_def]; norm_num
  sMin_nonneg := by rw [singleNodeESRParams_def]
  sMin_le_s0 := hs0
  s0_le_sMax := hs1
  pMax_nonneg := by rw [singleNodeESRParams_def]; norm_num

/-- Complete virtual link type for the single-node, 3-time system: all pairs $(t_c, t_d)$ with
$t_c \ne t_d \in \mathrm{Fin}\,3$. -/
abbrev SingleNodeVL := VirtualLink Unit 3

instance instFintypeSingleNodeVL : Fintype SingleNodeVL :=
  Fintype.ofEquiv {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
    { toFun := fun p ↦ ⟨(), p.1.1, p.1.2, p.2⟩
      invFun := fun v ↦ ⟨(v.tCharge, v.tDischarge), v.distinct_times⟩
      left_inv := fun p ↦ by rcases p with ⟨⟨tc, td⟩, h⟩; rfl
      right_inv := fun v ↦ by cases v with | mk esr tc td h => cases esr; rfl }

/-- Verification that `id : SingleNodeVL → VirtualLink Unit 3` forms a complete virtual link
family (`IsCompleteVirtualLinks`). -/
theorem isCompleteVirtualLinks_singleNode :
    IsCompleteVirtualLinks (id : SingleNodeVL → VirtualLink Unit 3) := by
  intro b tc td hne
  cases b
  exact ⟨⟨(), tc, td, hne⟩, rfl⟩

/-- Single-node, 3-time electricity market (`main_v4.tex:452-456`):
- Load requested $\bar{d} = [25, 100, 25]$ with bid prices $\alpha^d = [30, 60, 40]$,
- Generator capacity $\bar{p} = [50, 50, 50]$ with bid prices $\alpha^p = [5, 20, 10]$,
- ESR service bid prices $\alpha^{sc}, \alpha^{sd} : \mathrm{Fin}\,3 \to \mathbb{R}$. -/
@[expose] noncomputable def singleNodeMarket (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ) :
    ESRMarket Unit Empty Unit Unit Unit 3 where
  supNode := fun _ ↦ ()
  conNode := fun _ ↦ ()
  lineSnd := Empty.elim
  lineRec := Empty.elim
  alphaP := fun _ ↦ ![5, 20, 10]
  pBar := fun _ ↦ ![50, 50, 50]
  alphaD := fun _ ↦ ![30, 60, 40]
  dBar := fun _ ↦ ![25, 100, 25]
  alphaF := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
  susceptance := Empty.elim
  deltaThetaBar := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
  esrNode := fun _ ↦ ()
  esrParams := fun _ ↦ singleNodeESRParams s0
  alphaSC := fun _ ↦ alphaSC
  alphaSD := fun _ ↦ alphaSD

private theorem singleNodeMarket_def (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ) :
    singleNodeMarket s0 alphaSC alphaSD =
      { supNode := fun _ ↦ ()
        conNode := fun _ ↦ ()
        lineSnd := Empty.elim
        lineRec := Empty.elim
        alphaP := fun _ ↦ ![5, 20, 10]
        pBar := fun _ ↦ ![50, 50, 50]
        alphaD := fun _ ↦ ![30, 60, 40]
        dBar := fun _ ↦ ![25, 100, 25]
        alphaF := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
        susceptance := Empty.elim
        deltaThetaBar := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
        esrNode := fun _ ↦ ()
        esrParams := fun _ ↦ singleNodeESRParams s0
        alphaSC := fun _ ↦ alphaSC
        alphaSD := fun _ ↦ alphaSD } :=
  rfl

/-- Generator ramping constraint `(4.24)` (`main_v4.tex:454`):
$|p_{t+1} - p_t| \le \Delta p$ for $t \in \{0, 1\}$. -/
@[expose] def SatisfiesGeneratorRamping (deltaP : ℝ) (p : Fin 3 → ℝ) : Prop :=
  |p 1 - p 0| ≤ deltaP ∧ |p 2 - p 1| ≤ deltaP

/-- Feasibility in the ramp-constrained single-node base ESR market (`(3.9)` + `(4.24)`). -/
@[expose] def IsFeasibleRampBaseESR (M : ESRMarket Unit Empty Unit Unit Unit 3) (deltaP : ℝ)
    (x : ESRAllocation Unit Empty Unit Unit Unit 3) : Prop :=
  IsFeasibleBaseESR M x ∧ SatisfiesGeneratorRamping deltaP (x.p ())

/-- Primal optimality in the ramp-constrained single-node base ESR market (`(3.9)` + `(4.24)`). -/
@[expose] def IsOptimalRampBaseESR (M : ESRMarket Unit Empty Unit Unit Unit 3) (deltaP : ℝ)
    (x : ESRAllocation Unit Empty Unit Unit Unit 3) : Prop :=
  IsFeasibleRampBaseESR M deltaP x ∧
    ∀ x', IsFeasibleRampBaseESR M deltaP x' → esrMarketObj M x ≤ esrMarketObj M x'

/-- Partial-Lagrangian saddle-point optimality in the ramp-constrained base ESR market
(`(3.9)` + `(4.24)`): `xStar` is ramp-feasible and `(xStar, piStar)` minimizes
`baseESRLagrangian` over all locally-feasible, ramp-feasible allocations. -/
@[expose] def IsRampLagrangianSaddleBaseESR (M : ESRMarket Unit Empty Unit Unit Unit 3)
    (deltaP : ℝ) (xStar : ESRAllocation Unit Empty Unit Unit Unit 3)
    (piStar : Unit → Fin 3 → ℝ) : Prop :=
  IsFeasibleRampBaseESR M deltaP xStar ∧
    ∀ x', IsFeasibleBaseESRRelaxed M x' → SatisfiesGeneratorRamping deltaP (x'.p ()) →
      baseESRLagrangian M xStar piStar ≤ baseESRLagrangian M x' piStar

/-- Feasibility in the ramp-constrained single-node robust ESR market (`(3.15)` + `(4.24)`). -/
@[expose] def IsFeasibleRampRobustESR (M : ESRMarket Unit Empty Unit Unit Unit 3) (deltaP : ℝ)
    (x : ESRAllocation Unit Empty Unit Unit Unit 3) : Prop :=
  IsFeasibleRobustESR M x ∧ SatisfiesGeneratorRamping deltaP (x.p ())

/-- Primal optimality in the ramp-constrained single-node robust ESR market (`(3.15)` +
`(4.24)`). -/
@[expose] def IsOptimalRampRobustESR (M : ESRMarket Unit Empty Unit Unit Unit 3) (deltaP : ℝ)
    (x : ESRAllocation Unit Empty Unit Unit Unit 3) : Prop :=
  IsFeasibleRampRobustESR M deltaP x ∧
    ∀ x', IsFeasibleRampRobustESR M deltaP x' → esrMarketObj M x ≤ esrMarketObj M x'

/-- Partial-Lagrangian saddle-point optimality in the ramp-constrained robust ESR market
(`(3.15)` + `(4.24)`): `xStar` is ramp-feasible and `(xStar, piStar)` minimizes
`robustESRLagrangian` over all locally-feasible, ramp-feasible allocations. -/
@[expose] def IsRampLagrangianSaddleRobustESR (M : ESRMarket Unit Empty Unit Unit Unit 3)
    (deltaP : ℝ) (xStar : ESRAllocation Unit Empty Unit Unit Unit 3)
    (piStar : Unit → Fin 3 → ℝ) : Prop :=
  IsFeasibleRampRobustESR M deltaP xStar ∧
    ∀ x', IsFeasibleRobustESRRelaxed M x' → SatisfiesGeneratorRamping deltaP (x'.p ()) →
      robustESRLagrangian M xStar piStar ≤ robustESRLagrangian M x' piStar

/-- Feasibility in the ramp-constrained single-node virtual link market (`(3.19)` + `(4.24)`). -/
@[expose] def IsFeasibleRampVLMarketRobust (M : ESRMarket Unit Empty Unit Unit Unit 3)
    (linkOf : SingleNodeVL → VirtualLink Unit 3) (deltaP : ℝ)
    (x : VLAllocation Unit Empty Unit Unit Unit SingleNodeVL 3) : Prop :=
  IsFeasibleVLMarketRobust M linkOf x ∧ SatisfiesGeneratorRamping deltaP (x.p ())

/-- Primal optimality in the ramp-constrained single-node virtual link market (`(3.19)` +
`(4.24)`). -/
@[expose] def IsOptimalRampVLMarketRobust (M : ESRMarket Unit Empty Unit Unit Unit 3)
    (linkOf : SingleNodeVL → VirtualLink Unit 3) (alphaDelta : SingleNodeVL → ℝ)
    (deltaP : ℝ) (x : VLAllocation Unit Empty Unit Unit Unit SingleNodeVL 3) : Prop :=
  IsFeasibleRampVLMarketRobust M linkOf deltaP x ∧
    ∀ x', IsFeasibleRampVLMarketRobust M linkOf deltaP x' →
      vlMarketObjFull M alphaDelta x ≤ vlMarketObjFull M alphaDelta x'

/-- A ramp-constrained base ESR Lagrangian saddle point is primal optimal. -/
theorem IsRampLagrangianSaddleBaseESR.isOptimalRampBaseESR
    {M : ESRMarket Unit Empty Unit Unit Unit 3} {deltaP : ℝ}
    {xStar : ESRAllocation Unit Empty Unit Unit Unit 3} {piStar : Unit → Fin 3 → ℝ}
    (h : IsRampLagrangianSaddleBaseESR M deltaP xStar piStar) :
    IsOptimalRampBaseESR M deltaP xStar := by
  refine ⟨h.1, fun x' hx' ↦ ?_⟩
  have hbalStar : ∀ n t, nodalBalanceResidual M xStar n t = 0 := fun n t ↦ by
    rw [nodalBalanceResidual_def, h.1.1.nodal_balance n t, sub_self]
  have hbal' : ∀ n t, nodalBalanceResidual M x' n t = 0 := fun n t ↦ by
    rw [nodalBalanceResidual_def, hx'.1.nodal_balance n t, sub_self]
  rw [← baseESRLagrangian_eq_of_nodal_balance M xStar piStar hbalStar,
    ← baseESRLagrangian_eq_of_nodal_balance M x' piStar hbal']
  exact h.2 x' hx'.1.toIsFeasibleBaseESRRelaxed hx'.2

/-- A ramp-constrained robust ESR Lagrangian saddle point is primal optimal. -/
theorem IsRampLagrangianSaddleRobustESR.isOptimalRampRobustESR
    {M : ESRMarket Unit Empty Unit Unit Unit 3} {deltaP : ℝ}
    {xStar : ESRAllocation Unit Empty Unit Unit Unit 3} {piStar : Unit → Fin 3 → ℝ}
    (h : IsRampLagrangianSaddleRobustESR M deltaP xStar piStar) :
    IsOptimalRampRobustESR M deltaP xStar := by
  refine ⟨h.1, fun x' hx' ↦ ?_⟩
  rw [← robustESRLagrangian_eq_esrMarketObj_of_nodal_balance h.1.1.nodal_balance piStar,
    ← robustESRLagrangian_eq_esrMarketObj_of_nodal_balance hx'.1.nodal_balance piStar]
  exact h.2 x' hx'.1.toIsFeasibleRobustESRRelaxed hx'.2

/-- Generator ramp limit $\Delta p$ in Scenarios 1--4 (Table 1, `main_v4.tex:468-471`). -/
@[expose] def scenarioDeltaP : Fin 4 → ℝ
  | 0 => 25
  | 1 => 15
  | 2 => 15
  | 3 => 5

/-- Initial state of charge $s_0$ in Scenarios 1--4 (Table 1, `main_v4.tex:468-471`). -/
@[expose] def scenarioS0 : Fin 4 → ℝ
  | 0 => 50
  | 1 => 50
  | 2 => 95
  | 3 => 50

/-! ### Scenario 3 Analysis: Simultaneous Charging/Discharging vs Robust SOC Bound -/

/-- Scenario 3 (`Δp = 15`, `s_0 = 95`) base-ESR allocation exhibiting simultaneous charging
and discharging at $t = 0$ (`main_v4.tex:489, 505`):
$p^c = [350/43, 0, 25/3] \approx [8.14, 0, 8.33]$,
$p^d = [80/43, 10, 0] \approx [1.86, 10, 0]$,
$p = [1345/43, 1990/43, 100/3]$, $d = [25, 2420/43, 25]$,
with $p^c_0 + p^d_0 = 10 = \bar{p}$ and $s_1 = 95 + 0.9(350/43) - 1.25(80/43) = 100 = \bar{s}$. -/
@[expose] noncomputable def scenario3BaseAlloc : ESRAllocation Unit Empty Unit Unit Unit 3 where
  d := fun _ ↦ ![25, 2420 / 43, 25]
  p := fun _ ↦ ![1345 / 43, 1990 / 43, 100 / 3]
  f := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
  theta := fun _ _ ↦ 0
  pC := fun _ ↦ ![350 / 43, 0, 25 / 3]
  pD := fun _ ↦ ![80 / 43, 10, 0]

private theorem scenario3BaseAlloc_def :
    scenario3BaseAlloc =
      { d := fun _ ↦ ![25, 2420 / 43, 25]
        p := fun _ ↦ ![1345 / 43, 1990 / 43, 100 / 3]
        f := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
        theta := fun _ _ ↦ 0
        pC := fun _ ↦ ![350 / 43, 0, 25 / 3]
        pD := fun _ ↦ ![80 / 43, 10, 0] } :=
  rfl

/-- Scenario 3 (`Δp = 15`, `s_0 = 95`) optimal robust-bound allocation (`main_v4.tex:494, 505`):
$p^c = [40/9, 0, 85/9]$, $p^d = [0, 10, 0]$, $p = [265/9, 400/9, 310/9]$,
$d = [25, 490/9, 25]$. The robust SOC upper bound caps $s_1 = 95 + 0.9(40/9) = 99 < 100$ and
enforces complementarity $p^c_t \cdot p^d_t = 0$ at every $t \in \{0, 1, 2\}$. -/
@[expose] noncomputable def scenario3RobustAlloc : ESRAllocation Unit Empty Unit Unit Unit 3 where
  d := fun _ ↦ ![25, 490 / 9, 25]
  p := fun _ ↦ ![265 / 9, 400 / 9, 310 / 9]
  f := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
  theta := fun _ _ ↦ 0
  pC := fun _ ↦ ![40 / 9, 0, 85 / 9]
  pD := fun _ ↦ ![0, 10, 0]

private theorem scenario3RobustAlloc_def :
    scenario3RobustAlloc =
      { d := fun _ ↦ ![25, 490 / 9, 25]
        p := fun _ ↦ ![265 / 9, 400 / 9, 310 / 9]
        f := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
        theta := fun _ _ ↦ 0
        pC := fun _ ↦ ![40 / 9, 0, 85 / 9]
        pD := fun _ ↦ ![0, 10, 0] } :=
  rfl

private lemma fin3_sum_eq (g : Fin 3 → ℝ) :
    (∑ t : Fin 3, g t) = g 0 + g 1 + g 2 := by
  simp [Fin.sum_univ_three, add_assoc]

private lemma prefixTimes_fin3_0 : prefixTimes (0 : Fin 3) = {0} := by
  ext t
  fin_cases t <;> simp

private lemma prefixTimes_fin3_1 : prefixTimes (1 : Fin 3) = {0, 1} := by
  ext t
  fin_cases t <;> simp

private lemma singleNode_nodal_balance (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ)
    (x : ESRAllocation Unit Empty Unit Unit Unit 3)
    (hbal : ∀ t : Fin 3, x.p () t + x.pD () t = x.d () t + x.pC () t)
    (n : Unit) (t : Fin 3) :
    (∑ k ∈ (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket.edgesRecAt n, x.f k t) +
        (∑ i ∈ (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket.suppliersAt n, x.p i t) +
        (∑ b ∈ (singleNodeMarket s0 alphaSC alphaSD).esrsAt n, x.pD b t) =
      (∑ k ∈ (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket.edgesSndAt n, x.f k t) +
        (∑ j ∈ (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket.consumersAt n, x.d j t) +
        (∑ b ∈ (singleNodeMarket s0 alphaSC alphaSD).esrsAt n, x.pC b t) := by
  cases n
  have hRec : (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket.edgesRecAt () = ∅ := by
    ext k; exact False.elim (IsEmpty.false k)
  have hSnd : (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket.edgesSndAt () = ∅ := by
    ext k; exact False.elim (IsEmpty.false k)
  have hSup : (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket.suppliersAt () = {()} := by
    ext i; cases i; simp [singleNodeMarket_def]
  have hCon : (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket.consumersAt () = {()} := by
    ext j; cases j; simp [singleNodeMarket_def]
  have hESR : (singleNodeMarket s0 alphaSC alphaSD).esrsAt () = {()} := by
    ext b; cases b; simp [singleNodeMarket_def]
  rw [hRec, hSnd, hSup, hCon, hESR]
  simp only [Finset.sum_empty, Finset.sum_singleton, zero_add]
  exact hbal t

private lemma singleNode_isFeasibleBaseESR (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ)
    (x : ESRAllocation Unit Empty Unit Unit Unit 3)
    (hbal : ∀ t : Fin 3, x.p () t + x.pD () t = x.d () t + x.pC () t)
    (hlb : ∀ t : Fin 3,
      (singleNodeESRParams s0).deltaSLb t ≤
        netSOCChange (singleNodeESRParams s0) (x.pC ()) (x.pD ()) t)
    (hub : ∀ t : Fin 3,
      netSOCChange (singleNodeESRParams s0) (x.pC ()) (x.pD ()) t ≤
        (singleNodeESRParams s0).deltaSUb)
    (hpcap : ∀ t : Fin 3, x.pC () t + x.pD () t ≤ 10)
    (hpc : ∀ t : Fin 3, 0 ≤ x.pC () t)
    (hpd : ∀ t : Fin 3, 0 ≤ x.pD () t)
    (hd : ∀ t : Fin 3, 0 ≤ x.d () t ∧ x.d () t ≤ ![25, 100, 25] t)
    (hp : ∀ t : Fin 3, 0 ≤ x.p () t ∧ x.p () t ≤ 50) :
    IsFeasibleBaseESR (singleNodeMarket s0 alphaSC alphaSD) x :=
  ⟨singleNode_nodal_balance s0 alphaSC alphaSD x hbal, fun l ↦ Empty.elim l,
    fun b t ↦ by cases b; exact hlb t, fun b t ↦ by cases b; exact hub t,
    fun b t ↦ by cases b; exact hpcap t, fun b t ↦ by cases b; exact hpc t,
    fun b t ↦ by cases b; exact hpd t,
    ⟨fun j t ↦ by cases j; exact hd t,
      fun i t ↦ by
        cases i
        have hpBar : (singleNodeMarket s0 alphaSC alphaSD).pBar () t = 50 := by
          rw [singleNodeMarket_def]; dsimp only; fin_cases t <;> rfl
        rw [hpBar]; exact hp t,
      fun k ↦ False.elim (IsEmpty.false k)⟩⟩

private lemma singleNode_isFeasibleRobustESR (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ)
    (x : ESRAllocation Unit Empty Unit Unit Unit 3)
    (hbal : ∀ t : Fin 3, x.p () t + x.pD () t = x.d () t + x.pC () t)
    (hlb : ∀ t : Fin 3,
      (singleNodeESRParams s0).deltaSLb t ≤
        netSOCChange (singleNodeESRParams s0) (x.pC ()) (x.pD ()) t)
    (hub : ∀ t : Fin 3,
      (singleNodeESRParams s0).netChargeEff *
        ∑ t' ∈ prefixTimes t, (x.pC () t' - x.pD () t') ≤
          (singleNodeESRParams s0).deltaSUb)
    (hpcap : ∀ t : Fin 3, x.pC () t + x.pD () t ≤ 10)
    (hpc : ∀ t : Fin 3, 0 ≤ x.pC () t)
    (hpd : ∀ t : Fin 3, 0 ≤ x.pD () t)
    (hd : ∀ t : Fin 3, 0 ≤ x.d () t ∧ x.d () t ≤ ![25, 100, 25] t)
    (hp : ∀ t : Fin 3, 0 ≤ x.p () t ∧ x.p () t ≤ 50) :
    IsFeasibleRobustESR (singleNodeMarket s0 alphaSC alphaSD) x :=
  ⟨singleNode_nodal_balance s0 alphaSC alphaSD x hbal, fun l ↦ Empty.elim l,
    fun b t ↦ by cases b; exact hlb t, fun b t ↦ by cases b; exact hub t,
    fun b t ↦ by cases b; exact hpcap t, fun b t ↦ by cases b; exact hpc t,
    fun b t ↦ by cases b; exact hpd t,
    ⟨fun j t ↦ by cases j; exact hd t,
      fun i t ↦ by
        cases i
        have hpBar : (singleNodeMarket s0 alphaSC alphaSD).pBar () t = 50 := by
          rw [singleNodeMarket_def]; dsimp only; fin_cases t <;> rfl
        rw [hpBar]; exact hp t,
      fun k ↦ False.elim (IsEmpty.false k)⟩⟩

private lemma singleNode_consumerProfit_eq (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ)
    (pi : Unit → Fin 3 → ℝ) (d : Unit → Fin 3 → ℝ) (t : Fin 3) :
    consumerProfit (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket pi d () t =
      (![(30 : ℝ), 60, 40] t - pi () t) * d () t :=
  rfl

private lemma singleNode_supplierProfit_eq (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ)
    (pi : Unit → Fin 3 → ℝ) (p : Unit → Fin 3 → ℝ) (t : Fin 3) :
    supplierProfit (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket pi p () t =
      (pi () t - ![5, 20, 10] t) * p () t :=
  rfl

private lemma singleNode_baseESRLagrangian_eq (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ)
    (x : ESRAllocation Unit Empty Unit Unit Unit 3) (pi : Unit → Fin 3 → ℝ) :
    baseESRLagrangian (singleNodeMarket s0 alphaSC alphaSD) x pi =
      -(∑ t : Fin 3,
        ((![(30 : ℝ), 60, 40] t - pi () t) * x.d () t +
          (pi () t - ![5, 20, 10] t) * x.p () t +
          ((pi () t - alphaSD t) * x.pD () t - (pi () t + alphaSC t) * x.pC () t))) := by
  rw [baseESRLagrangian_eq_neg_sum_profits]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Fintype.sum_empty, add_zero, Fintype.sum_unique, PUnit.default_eq_unit]
  rw [singleNode_consumerProfit_eq, singleNode_supplierProfit_eq]
  simp only [singleNodeMarket_def]

private lemma singleNode_robustESRLagrangian_eq (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ)
    (x : ESRAllocation Unit Empty Unit Unit Unit 3) (pi : Unit → Fin 3 → ℝ) :
    robustESRLagrangian (singleNodeMarket s0 alphaSC alphaSD) x pi =
      -(∑ t : Fin 3,
        ((![(30 : ℝ), 60, 40] t - pi () t) * x.d () t +
          (pi () t - ![5, 20, 10] t) * x.p () t +
          ((pi () t - alphaSD t) * x.pD () t - (pi () t + alphaSC t) * x.pC () t))) := by
  rw [robustESRLagrangian_eq_neg_sum_profits]
  simp only [Fintype.sum_empty, add_zero, Fintype.sum_unique, PUnit.default_eq_unit,
    robustESRProfitObj_def, ← Finset.sum_add_distrib]
  congr 1

private lemma singleNode_profit_sum_bound (s0 : ℝ) (alphaSC alphaSD : Fin 3 → ℝ)
    (xStar x' : ESRAllocation Unit Empty Unit Unit Unit 3) (pi : Unit → Fin 3 → ℝ)
    (hgrid : (singleNodeMarket s0 alphaSC alphaSD).toSpaceTimeMarket.InGridCap x'.d x'.p x'.theta)
    (hpcap : ∀ t : Fin 3, x'.pC () t + x'.pD () t ≤ 10)
    (hpc : ∀ t : Fin 3, 0 ≤ x'.pC () t) (hpd : ∀ t : Fin 3, 0 ≤ x'.pD () t)
    (hbound :
      (0 ≤ x'.d () 0 ∧ x'.d () 0 ≤ 25) → (0 ≤ x'.d () 2 ∧ x'.d () 2 ≤ 25) →
      (x'.pC () 0 + x'.pD () 0 ≤ 10) → (x'.pC () 1 + x'.pD () 1 ≤ 10) →
      (x'.pC () 2 + x'.pD () 2 ≤ 10) →
      0 ≤ x'.pC () 0 → 0 ≤ x'.pC () 1 → 0 ≤ x'.pC () 2 →
      0 ≤ x'.pD () 0 → 0 ≤ x'.pD () 1 → 0 ≤ x'.pD () 2 →
      (∑ t : Fin 3,
        ((![(30 : ℝ), 60, 40] t - pi () t) * x'.d () t +
          (pi () t - ![5, 20, 10] t) * x'.p () t +
          ((pi () t - alphaSD t) * x'.pD () t - (pi () t + alphaSC t) * x'.pC () t))) ≤
      (∑ t : Fin 3,
        ((![(30 : ℝ), 60, 40] t - pi () t) * xStar.d () t +
          (pi () t - ![5, 20, 10] t) * xStar.p () t +
          ((pi () t - alphaSD t) * xStar.pD () t -
            (pi () t + alphaSC t) * xStar.pC () t)))) :
    (∑ t : Fin 3,
      ((![(30 : ℝ), 60, 40] t - pi () t) * x'.d () t +
        (pi () t - ![5, 20, 10] t) * x'.p () t +
        ((pi () t - alphaSD t) * x'.pD () t - (pi () t + alphaSC t) * x'.pC () t))) ≤
    (∑ t : Fin 3,
      ((![(30 : ℝ), 60, 40] t - pi () t) * xStar.d () t +
        (pi () t - ![5, 20, 10] t) * xStar.p () t +
        ((pi () t - alphaSD t) * xStar.pD () t - (pi () t + alphaSC t) * xStar.pC () t))) := by
  have hd0 := hgrid.1 () 0
  have hd2 := hgrid.1 () 2
  simp only [singleNodeMarket_def, Matrix.cons_val_zero, Matrix.cons_val] at hd0 hd2
  exact hbound hd0 hd2 (hpcap 0) (hpcap 1) (hpcap 2) (hpc 0) (hpc 1) (hpc 2)
    (hpd 0) (hpd 1) (hpd 2)

/-- Verification of Scenario 3 under the base ESR market `(3.9)` (`main_v4.tex:489, 505`) at
nominal ESR service bid prices $\alpha^{sc} = \alpha^{sd} = 0.1$: `scenario3BaseAlloc` and
$\pi^* = [-35, 60, 10]$ form a primal-dual saddle point of the ramp-constrained market (`Δp = 15`),
certifying both primal optimality (`IsOptimalRampBaseESR`) and dual price optimality, while
reaching $s_1 = 100 = \bar{s}$, violating complementarity at $t = 0$ ($p^c_0 \cdot p^d_0 > 0$), and
achieving social welfare $956819 / 258 \approx 3708.60$, strictly exceeding the robust-bound welfare
$65407 / 18 \approx 3633.72$. -/
theorem scenario3_baseESR_noncompl_witness :
    let M := singleNodeMarket 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
    let piStar := fun _ ↦ ![-35, 60, 10]
    IsOptimalRampBaseESR M (scenarioDeltaP 2) scenario3BaseAlloc ∧
      IsRampLagrangianSaddleBaseESR M (scenarioDeltaP 2) scenario3BaseAlloc piStar ∧
      socTrajectory (singleNodeESRParams 95)
        (scenario3BaseAlloc.pC ()) (scenario3BaseAlloc.pD ()) 1 = 100 ∧
      0 < scenario3BaseAlloc.pC () 0 * scenario3BaseAlloc.pD () 0 ∧
      -esrMarketObj M scenario3BaseAlloc = 956819 / 258 ∧
      -esrMarketObj M scenario3RobustAlloc < -esrMarketObj M scenario3BaseAlloc := by
  dsimp only
  have hFeas : IsFeasibleBaseESR (singleNodeMarket 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10))
      scenario3BaseAlloc := by
    refine singleNode_isFeasibleBaseESR 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10) scenario3BaseAlloc
      (fun t ↦ by fin_cases t <;> (simp [scenario3BaseAlloc_def]; norm_num))
      (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
      (fun t ↦ ?_) (fun t ↦ ?_)
    · fin_cases t
      · simp [scenario3BaseAlloc_def, netSOCChange_def, prefixTimes_fin3_0, singleNodeESRParams_def]
        norm_num
      · simp [scenario3BaseAlloc_def, netSOCChange_def, prefixTimes_fin3_1, singleNodeESRParams_def]
        norm_num
      · simp [scenario3BaseAlloc_def, netSOCChange_def, singleNodeESRParams_def, fin3_sum_eq]
        norm_num
    · fin_cases t
      · simp [scenario3BaseAlloc_def, netSOCChange_def, prefixTimes_fin3_0,
          singleNodeESRParams_def, ESRParams.deltaSUb_def]
        norm_num
      · simp [scenario3BaseAlloc_def, netSOCChange_def, prefixTimes_fin3_1,
          singleNodeESRParams_def, ESRParams.deltaSUb_def]
        norm_num
      · simp [scenario3BaseAlloc_def, netSOCChange_def, singleNodeESRParams_def,
          ESRParams.deltaSUb_def, fin3_sum_eq]
        norm_num
    · fin_cases t <;> simp [scenario3BaseAlloc_def] <;> norm_num
    · fin_cases t <;> simp [scenario3BaseAlloc_def] <;> norm_num
    · fin_cases t <;> simp [scenario3BaseAlloc_def]; norm_num
    · fin_cases t <;> simp [scenario3BaseAlloc_def]; norm_num
    · fin_cases t <;> simp [scenario3BaseAlloc_def] <;> norm_num
  have hRamp : SatisfiesGeneratorRamping (scenarioDeltaP 2) (scenario3BaseAlloc.p ()) := by
    simp [SatisfiesGeneratorRamping, scenarioDeltaP, scenario3BaseAlloc_def]; norm_num
  have hSaddle : IsRampLagrangianSaddleBaseESR
      (singleNodeMarket 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)) (scenarioDeltaP 2)
      scenario3BaseAlloc (fun _ ↦ ![-35, 60, 10]) := by
    refine ⟨⟨hFeas, hRamp⟩, fun x' hx' hRamp' ↦ ?_⟩
    rw [singleNode_baseESRLagrangian_eq, singleNode_baseESRLagrangian_eq, neg_le_neg_iff]
    refine singleNode_profit_sum_bound 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
      scenario3BaseAlloc x' (fun _ ↦ ![-35, 60, 10]) hx'.grid_cap
      (fun t ↦ by simpa [singleNodeMarket_def, singleNodeESRParams_def] using hx'.power_cap () t)
      (hx'.pC_nonneg ()) (hx'.pD_nonneg ()) fun hd0 hd2 hp0 hp1 _ hc0 hc1 hc2 hpd0 hpd1 hpd2 ↦ ?_
    have hramp01 := (abs_le.mp hRamp'.1).2
    have hDelta : scenarioDeltaP 2 = 15 := rfl
    rw [hDelta] at hramp01
    have h0_ub := hx'.energy_upper () 0
    simp only [singleNodeMarket_def, singleNodeESRParams_def, netSOCChange_def, prefixTimes_fin3_0,
      Finset.sum_singleton, ESRParams.deltaSUb_def] at h0_ub
    have h2_lb := hx'.energy_lower () 2
    simp only [singleNodeMarket_def, singleNodeESRParams_def, netSOCChange_def,
      prefixTimes_last (2 : Fin 3) rfl,
      ESRParams.deltaSLb_last _ _ (by decide : (2 : Fin 3).1 + 1 = 3), fin3_sum_eq] at h2_lb
    simp only [fin3_sum_eq, scenario3BaseAlloc_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  refine ⟨hSaddle.isOptimalRampBaseESR, hSaddle, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 : Fin 4) = Fin.succ (0 : Fin 3) := rfl
    rw [h1, socTrajectory_eq_s0_add_netSOCChange]
    simp [singleNodeESRParams_def, scenario3BaseAlloc_def, netSOCChange_def, prefixTimes_fin3_0]
    norm_num
  · simp [scenario3BaseAlloc_def]
  · simp [esrMarketObj_def, baseMarketObj_def, singleNodeMarket_def, scenario3BaseAlloc_def,
      fin3_sum_eq]
    norm_num
  · simp [esrMarketObj_def, baseMarketObj_def, singleNodeMarket_def, scenario3BaseAlloc_def,
      scenario3RobustAlloc_def, fin3_sum_eq]
    norm_num

/-- Verification of Scenario 3 under the robust-bound market `(3.15)` (`main_v4.tex:494, 505`) at
nominal ESR service bid prices $\alpha^{sc} = \alpha^{sd} = 0.1$: `scenario3RobustAlloc` and
$\pi^* = [-35, 60, 10]$ form a primal-dual saddle point of the ramp-constrained market (`Δp = 15`),
certifying both primal optimality (`IsOptimalRampRobustESR`) and dual price optimality, while
satisfying complementarity $p^c_t \cdot p^d_t = 0$ at all times, attaining $s_1 = 99 < 100$
(hitting the robust SOC upper bound `(3.15e)` at $t = 0$), and achieving social welfare
$65407 / 18 \approx 3633.72$. -/
theorem scenario3_robustESR_optimal_witness :
    let M := singleNodeMarket 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
    let piStar := fun _ ↦ ![-35, 60, 10]
    IsOptimalRampRobustESR M (scenarioDeltaP 2) scenario3RobustAlloc ∧
      IsRampLagrangianSaddleRobustESR M (scenarioDeltaP 2) scenario3RobustAlloc piStar ∧
      (∀ t : Fin 3, scenario3RobustAlloc.pC () t * scenario3RobustAlloc.pD () t = 0) ∧
      socTrajectory (singleNodeESRParams 95)
        (scenario3RobustAlloc.pC ()) (scenario3RobustAlloc.pD ()) 1 = 99 ∧
      -esrMarketObj M scenario3RobustAlloc = 65407 / 18 := by
  dsimp only
  have hFeas : IsFeasibleRobustESR (singleNodeMarket 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10))
      scenario3RobustAlloc := by
    refine singleNode_isFeasibleRobustESR 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
      scenario3RobustAlloc
      (fun t ↦ by fin_cases t <;> (simp [scenario3RobustAlloc_def]; norm_num))
      (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
      (fun t ↦ ?_) (fun t ↦ ?_)
    · fin_cases t
      · simp [scenario3RobustAlloc_def, netSOCChange_def, prefixTimes_fin3_0,
          singleNodeESRParams_def]
        norm_num
      · simp [scenario3RobustAlloc_def, netSOCChange_def, prefixTimes_fin3_1,
          singleNodeESRParams_def]
        norm_num
      · simp [scenario3RobustAlloc_def, netSOCChange_def, singleNodeESRParams_def, fin3_sum_eq]
        norm_num
    · fin_cases t
      · simp [scenario3RobustAlloc_def, ESRParams.netChargeEff_def, prefixTimes_fin3_0,
          singleNodeESRParams_def, ESRParams.deltaSUb_def]
        norm_num
      · simp [scenario3RobustAlloc_def, ESRParams.netChargeEff_def, prefixTimes_fin3_1,
          singleNodeESRParams_def, ESRParams.deltaSUb_def]
        norm_num
      · simp [scenario3RobustAlloc_def, ESRParams.netChargeEff_def, singleNodeESRParams_def,
          ESRParams.deltaSUb_def, fin3_sum_eq]
        norm_num
    · fin_cases t <;> simp [scenario3RobustAlloc_def] <;> norm_num
    · fin_cases t <;> simp [scenario3RobustAlloc_def] <;> norm_num
    · fin_cases t <;> simp [scenario3RobustAlloc_def]
    · fin_cases t <;> simp [scenario3RobustAlloc_def]; norm_num
    · fin_cases t <;> simp [scenario3RobustAlloc_def] <;> norm_num
  have hRamp : SatisfiesGeneratorRamping (scenarioDeltaP 2) (scenario3RobustAlloc.p ()) := by
    simp [SatisfiesGeneratorRamping, scenarioDeltaP, scenario3RobustAlloc_def]; norm_num
  have hSaddle : IsRampLagrangianSaddleRobustESR
      (singleNodeMarket 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)) (scenarioDeltaP 2)
      scenario3RobustAlloc (fun _ ↦ ![-35, 60, 10]) := by
    refine ⟨⟨hFeas, hRamp⟩, fun x' hx' hRamp' ↦ ?_⟩
    rw [singleNode_robustESRLagrangian_eq, singleNode_robustESRLagrangian_eq, neg_le_neg_iff]
    refine singleNode_profit_sum_bound 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
      scenario3RobustAlloc x' (fun _ ↦ ![-35, 60, 10]) hx'.grid_cap
      (fun t ↦ by simpa [singleNodeMarket_def, singleNodeESRParams_def] using hx'.power_cap () t)
      (hx'.pC_nonneg ()) (hx'.pD_nonneg ()) fun hd0 hd2 _ hp1 _ hc0 hc1 hc2 hpd0 hpd1 hpd2 ↦ ?_
    have hramp01 := (abs_le.mp hRamp'.1).2
    have hDelta : scenarioDeltaP 2 = 15 := rfl
    rw [hDelta] at hramp01
    have h0_ub := hx'.energy_upper_robust () 0
    simp only [singleNodeMarket_def, singleNodeESRParams_def, robustSOCUpper_def,
      ESRParams.netChargeEff_def, prefixTimes_fin3_0, Finset.sum_singleton,
      ESRParams.deltaSUb_def] at h0_ub
    have h2_lb := hx'.energy_lower () 2
    simp only [singleNodeMarket_def, singleNodeESRParams_def, netSOCChange_def,
      prefixTimes_last (2 : Fin 3) rfl,
      ESRParams.deltaSLb_last _ _ (by decide : (2 : Fin 3).1 + 1 = 3), fin3_sum_eq] at h2_lb
    simp only [fin3_sum_eq, scenario3RobustAlloc_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  refine ⟨hSaddle.isOptimalRampRobustESR, hSaddle, ?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> simp [scenario3RobustAlloc_def]
  · have h1 : (1 : Fin 4) = Fin.succ (0 : Fin 3) := rfl
    rw [h1, socTrajectory_eq_s0_add_netSOCChange]
    simp [singleNodeESRParams_def, scenario3RobustAlloc_def, netSOCChange_def, prefixTimes_fin3_0]
    norm_num
  · simp [esrMarketObj_def, baseMarketObj_def, singleNodeMarket_def, scenario3RobustAlloc_def,
      fin3_sum_eq]
    norm_num

/-- Lifting of `scenario3RobustAlloc` to an optimal virtual link allocation in `(3.19)` under
generator ramping `(4.24)` and nominal ESR bids $\alpha^{sc} = \alpha^{sd} = 0.1$ via Theorem 3
(`exists_isFeasibleVLMarket_of_isFeasibleRobustESR`). -/
theorem scenario3_vl_lift_exists :
    let M := singleNodeMarket 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
    ∃ x : VLAllocation Unit Empty Unit Unit Unit SingleNodeVL 3,
      IsOptimalRampVLMarketRobust M id (inducedAlphaDelta M id) (scenarioDeltaP 2) x ∧
        IsFeasibleVLMarket M id x ∧
        x.toBaseAllocation = scenario3RobustAlloc.toBaseAllocation ∧
        inducedCharge M id x.delta x.pNC = scenario3RobustAlloc.pC ∧
        inducedDischarge M id x.delta x.pND = scenario3RobustAlloc.pD ∧
        -vlMarketObjFull M (inducedAlphaDelta M id) x = 65407 / 18 := by
  dsimp only
  let M := singleNodeMarket 95 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
  have hP : ∀ b : Unit, (M.esrParams b).WellPosed :=
    fun _ ↦ singleNodeESRParams_wellPosed (by norm_num) (by norm_num)
  have hEtaC : ∀ b : Unit, 0 < (M.esrParams b).etaC :=
    fun _ ↦ by dsimp only [M]; rw [singleNodeMarket_def, singleNodeESRParams_def]; norm_num
  have hRobOpt := scenario3_robustESR_optimal_witness.1
  have hCompl : ∀ (b : Unit) (t : Fin 3),
      scenario3RobustAlloc.pC b t * scenario3RobustAlloc.pD b t = 0 :=
    fun _ t ↦ scenario3_robustESR_optimal_witness.2.2.1 t
  obtain ⟨x, hxRob, hxPrint, hxBase, hxC, hxD, hObj⟩ :=
    exists_isFeasibleVLMarket_of_isFeasibleRobustESR hP hEtaC
      isCompleteVirtualLinks_singleNode hRobOpt.1.1 hCompl
  have hxRamp : SatisfiesGeneratorRamping (scenarioDeltaP 2) (x.p ()) := by
    have hp : x.p () = scenario3RobustAlloc.p () := congrArg (fun a ↦ a.p ()) hxBase
    rw [hp]; exact hRobOpt.1.2
  refine ⟨x, ⟨⟨hxRob, hxRamp⟩, fun x' hx' ↦ ?_⟩, hxPrint, hxBase, hxC, hxD, ?_⟩
  · have hy' : IsFeasibleRampRobustESR M (scenarioDeltaP 2) (toESRAllocation M id x') :=
      ⟨hx'.1.to_isFeasibleRobustESR hP, hx'.2⟩
    have hle := hRobOpt.2 (toESRAllocation M id x') hy'
    rw [esrMarketObj_induced_eq_vlMarketObjFull] at hle
    linarith
  · linarith [scenario3_robustESR_optimal_witness.2.2.2.2]

/-! ### Scenario 4 Analysis: Non-Necessity of Price Threshold (3.13) -/

/-- Scenario 4 (`Δp = 5`, `s_0 = 50`) optimal allocation (`main_v4.tex:490, 495, 508`):
$p^c = [10, 0, 10]$, $p^d = [0, 10, 0]$, $p = [35, 40, 35]$, $d = [25, 50, 25]$, achieving
social welfare $3422.0$ while satisfying complementarity despite negative price $\pi_0 = -24.9$
violating `(3.13)`. -/
@[expose] def scenario4Alloc : ESRAllocation Unit Empty Unit Unit Unit 3 where
  d := fun _ ↦ ![25, 50, 25]
  p := fun _ ↦ ![35, 40, 35]
  f := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
  theta := fun _ _ ↦ 0
  pC := fun _ ↦ ![10, 0, 10]
  pD := fun _ ↦ ![0, 10, 0]

private theorem scenario4Alloc_def :
    scenario4Alloc =
      { d := fun _ ↦ ![25, 50, 25]
        p := fun _ ↦ ![35, 40, 35]
        f := fun k ↦ match k with | .pos l | .neg l => Empty.elim l
        theta := fun _ _ ↦ 0
        pC := fun _ ↦ ![10, 0, 10]
        pD := fun _ ↦ ![0, 10, 0] } :=
  rfl

/-- Verification of Scenario 4 (`main_v4.tex:490, 495, 508`) with nominal ESR service bid prices
$\alpha^{sc} = \alpha^{sd} = 0.1$: `scenario4Alloc` is primal optimal in both the ramp-constrained
base market (`(3.9)` + `(4.24)`) and robust market (`(3.15)` + `(4.24)`), forms a ramp-constrained
Lagrangian saddle point with dual optimal prices $\pi^{\mathrm{base}} = [-24.9, 60, -0.1]$ and
$\pi^{\mathrm{vl}} = [-0.1, 60, -24.9]$, achieves social welfare $3422$, and satisfies
complementarity $p^c_t \cdot p^d_t = 0$ even though $\pi^{\mathrm{base}}_0 = -24.9$ lies strictly
below the Theorem 1 threshold $-\frac{1}{1 - \eta}(\eta \alpha^{sd}_0 + \alpha^{sc}_0)$. -/
theorem scenario4_compl_below_threshold :
    let M := singleNodeMarket 50 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
    let P := singleNodeESRParams 50
    let piBase : Unit → Fin 3 → ℝ := fun _ ↦ ![-249 / 10, 60, -1 / 10]
    let piVL : Unit → Fin 3 → ℝ := fun _ ↦ ![-1 / 10, 60, -249 / 10]
    IsOptimalRampBaseESR M (scenarioDeltaP 3) scenario4Alloc ∧
      IsOptimalRampRobustESR M (scenarioDeltaP 3) scenario4Alloc ∧
      IsRampLagrangianSaddleBaseESR M (scenarioDeltaP 3) scenario4Alloc piBase ∧
      IsRampLagrangianSaddleRobustESR M (scenarioDeltaP 3) scenario4Alloc piVL ∧
      (∀ t : Fin 3, scenario4Alloc.pC () t * scenario4Alloc.pD () t = 0) ∧
      -esrMarketObj M scenario4Alloc = 3422 ∧
      piBase () 0 <
        -(1 / (1 - P.roundTripEff)) * (P.roundTripEff * M.alphaSD () 0 + M.alphaSC () 0) := by
  dsimp only
  have hFeasBase : IsFeasibleBaseESR (singleNodeMarket 50 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10))
      scenario4Alloc := by
    refine singleNode_isFeasibleBaseESR 50 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10) scenario4Alloc
      (fun t ↦ by fin_cases t <;> (simp [scenario4Alloc_def]; norm_num))
      (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
      (fun t ↦ ?_) (fun t ↦ ?_)
    · fin_cases t
      · simp [scenario4Alloc_def, netSOCChange_def, prefixTimes_fin3_0, singleNodeESRParams_def]
        norm_num
      · simp [scenario4Alloc_def, netSOCChange_def, prefixTimes_fin3_1, singleNodeESRParams_def]
        norm_num
      · simp [scenario4Alloc_def, netSOCChange_def, singleNodeESRParams_def, fin3_sum_eq]
        norm_num
    · fin_cases t
      · simp [scenario4Alloc_def, netSOCChange_def, prefixTimes_fin3_0,
          singleNodeESRParams_def, ESRParams.deltaSUb_def]
        norm_num
      · simp [scenario4Alloc_def, netSOCChange_def, prefixTimes_fin3_1,
          singleNodeESRParams_def, ESRParams.deltaSUb_def]
        norm_num
      · simp [scenario4Alloc_def, netSOCChange_def, singleNodeESRParams_def,
          ESRParams.deltaSUb_def, fin3_sum_eq]
        norm_num
    · fin_cases t <;> simp [scenario4Alloc_def]
    · fin_cases t <;> simp [scenario4Alloc_def]
    · fin_cases t <;> simp [scenario4Alloc_def]
    · fin_cases t <;> simp [scenario4Alloc_def]; norm_num
    · fin_cases t <;> simp [scenario4Alloc_def] <;> norm_num
  have hFeasRob : IsFeasibleRobustESR (singleNodeMarket 50 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10))
      scenario4Alloc := by
    refine singleNode_isFeasibleRobustESR 50 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10) scenario4Alloc
      (fun t ↦ by fin_cases t <;> (simp [scenario4Alloc_def]; norm_num))
      (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
      (fun t ↦ ?_) (fun t ↦ ?_)
    · fin_cases t
      · simp [scenario4Alloc_def, netSOCChange_def, prefixTimes_fin3_0, singleNodeESRParams_def]
        norm_num
      · simp [scenario4Alloc_def, netSOCChange_def, prefixTimes_fin3_1, singleNodeESRParams_def]
        norm_num
      · simp [scenario4Alloc_def, netSOCChange_def, singleNodeESRParams_def, fin3_sum_eq]
        norm_num
    · fin_cases t
      · simp [scenario4Alloc_def, ESRParams.netChargeEff_def, prefixTimes_fin3_0,
          singleNodeESRParams_def, ESRParams.deltaSUb_def]
        norm_num
      · simp [scenario4Alloc_def, ESRParams.netChargeEff_def, prefixTimes_fin3_1,
          singleNodeESRParams_def, ESRParams.deltaSUb_def]
        norm_num
      · simp [scenario4Alloc_def, ESRParams.netChargeEff_def, singleNodeESRParams_def,
          ESRParams.deltaSUb_def, fin3_sum_eq]
        norm_num
    · fin_cases t <;> simp [scenario4Alloc_def]
    · fin_cases t <;> simp [scenario4Alloc_def]
    · fin_cases t <;> simp [scenario4Alloc_def]
    · fin_cases t <;> simp [scenario4Alloc_def]; norm_num
    · fin_cases t <;> simp [scenario4Alloc_def] <;> norm_num
  have hRamp : SatisfiesGeneratorRamping (scenarioDeltaP 3) (scenario4Alloc.p ()) := by
    simp [SatisfiesGeneratorRamping, scenarioDeltaP, scenario4Alloc_def]; norm_num
  have hSaddleBase : IsRampLagrangianSaddleBaseESR
      (singleNodeMarket 50 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)) (scenarioDeltaP 3)
      scenario4Alloc (fun _ ↦ ![-249 / 10, 60, -1 / 10]) := by
    refine ⟨⟨hFeasBase, hRamp⟩, fun x' hx' hRamp' ↦ ?_⟩
    rw [singleNode_baseESRLagrangian_eq, singleNode_baseESRLagrangian_eq, neg_le_neg_iff]
    refine singleNode_profit_sum_bound 50 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
      scenario4Alloc x' (fun _ ↦ ![-249 / 10, 60, -1 / 10]) hx'.grid_cap
      (fun t ↦ by simpa [singleNodeMarket_def, singleNodeESRParams_def] using hx'.power_cap () t)
      (hx'.pC_nonneg ()) (hx'.pD_nonneg ()) fun hd0 hd2 hp0 hp1 _ hc0 hc1 hc2 hpd0 hpd1 hpd2 ↦ ?_
    have hramp01 := (abs_le.mp hRamp'.1).2
    have hramp12 := (abs_le.mp hRamp'.2).1
    have hDelta : scenarioDeltaP 3 = 5 := rfl
    rw [hDelta] at hramp01 hramp12
    simp only [fin3_sum_eq, scenario4Alloc_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  have hSaddleRob : IsRampLagrangianSaddleRobustESR
      (singleNodeMarket 50 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)) (scenarioDeltaP 3)
      scenario4Alloc (fun _ ↦ ![-1 / 10, 60, -249 / 10]) := by
    refine ⟨⟨hFeasRob, hRamp⟩, fun x' hx' hRamp' ↦ ?_⟩
    rw [singleNode_robustESRLagrangian_eq, singleNode_robustESRLagrangian_eq, neg_le_neg_iff]
    refine singleNode_profit_sum_bound 50 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10)
      scenario4Alloc x' (fun _ ↦ ![-1 / 10, 60, -249 / 10]) hx'.grid_cap
      (fun t ↦ by simpa [singleNodeMarket_def, singleNodeESRParams_def] using hx'.power_cap () t)
      (hx'.pC_nonneg ()) (hx'.pD_nonneg ()) fun hd0 hd2 _ hp1 hp2 hc0 hc1 hc2 hpd0 hpd1 hpd2 ↦ ?_
    have hramp01 := (abs_le.mp hRamp'.1).2
    have hramp12 := (abs_le.mp hRamp'.2).1
    have hDelta : scenarioDeltaP 3 = 5 := rfl
    rw [hDelta] at hramp01 hramp12
    simp only [fin3_sum_eq, scenario4Alloc_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  refine ⟨hSaddleBase.isOptimalRampBaseESR, hSaddleRob.isOptimalRampRobustESR, hSaddleBase,
    hSaddleRob, ?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> simp [scenario4Alloc_def]
  · simp [esrMarketObj_def, baseMarketObj_def, singleNodeMarket_def, scenario4Alloc_def,
      fin3_sum_eq]
    norm_num
  · simp [singleNodeMarket_def, singleNodeESRParams_def]
    norm_num

/-! ### Boundary Counterexample for Theorem 1 Equality Threshold -/

/-- Counterexample showing that at exact equality in `(3.13)` (`main_v4.tex:264`) when
$\eta_b < 1$, the individual ESR profit maximization problem `(3.12)` admits an optimal
schedule with strictly positive simultaneous charging and discharging
$p^c_{b,0} \cdot p^d_{b,0} > 0$. Specifically, take $T = 1$, $\eta^c = 1/2$, $\eta^d = 1$
($\eta = 1/2 < 1$), $\underline{s} = 0$, $\bar{s} = 10$, $s_0 = 10$, $\bar{p} = 10$,
$\alpha^{sc}_0 = 1$, $\alpha^{sd}_0 = 2$, and
$\pi_{b,0} = -\frac{\eta \alpha^{sd}_0 + \alpha^{sc}_0}{1 - \eta} = -4$. Every feasible schedule
has $\eta^c p^c_0 - p^d_0 = 0$, i.e. $p^d_0 = \frac{1}{2} p^c_0$, so its profit is
$(-4 - 2) p^d_0 - (-4 + 1) p^c_0 = 3 p^c_0 - 6 p^d_0 = 0$. The non-complementary schedule
$p^c_0 = 2, p^d_0 = 1$ is feasible and attains the maximum profit $0$. -/
theorem counterexample_theorem1_nonstrict_threshold :
    ∃ (P : ESRParams) (alphaSC alphaSD piB pCStar pDStar : Fin 1 → ℝ),
      P.WellPosed ∧
      P.roundTripEff < 1 ∧
      0 < alphaSC 0 + alphaSD 0 ∧
      piB 0 = -(1 / (1 - P.roundTripEff)) * (P.roundTripEff * alphaSD 0 + alphaSC 0) ∧
      IsOptimalESRProfitMax P alphaSC alphaSD piB pCStar pDStar ∧
      0 < pCStar 0 * pDStar 0 := by
  let P : ESRParams := ⟨1 / 2, 1, 0, 10, 10, 10⟩
  let alphaSC : Fin 1 → ℝ := fun _ ↦ 1
  let alphaSD : Fin 1 → ℝ := fun _ ↦ 2
  let piB : Fin 1 → ℝ := fun _ ↦ -4
  let pCStar : Fin 1 → ℝ := fun _ ↦ 2
  let pDStar : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨P, alphaSC, alphaSD, piB, pCStar, pDStar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P],
      by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P]⟩
  · simp [P]
    norm_num
  · simp [alphaSC, alphaSD]
    norm_num
  · simp [P, alphaSC, alphaSD, piB]
    norm_num
  · rw [isOptimalESRProfitMax_def]
    refine ⟨⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩, fun pC' pD' h' ↦ ?_⟩
    · fin_cases t
      simp [P, pCStar, pDStar, netSOCChange_def, Finset.univ_unique]
    · fin_cases t
      simp [P, pCStar, pDStar, netSOCChange_def, ESRParams.deltaSUb_def, Finset.univ_unique]
    · fin_cases t
      simp [P, pCStar, pDStar]
      norm_num
    · fin_cases t
      simp [pCStar]
    · fin_cases t
      simp [pDStar]
    · have h0 := h'.energy_upper 0
      simp only [P, netSOCChange_def, ESRParams.deltaSUb_def,
        prefixTimes_last (0 : Fin 1) rfl, Finset.univ_unique, Finset.sum_singleton] at h0
      simp only [esrProfitObj_def, Finset.univ_unique, Finset.sum_singleton,
        alphaSC, alphaSD, piB, pCStar, pDStar]
      have hdef : (default : Fin 1) = 0 := rfl
      rw [hdef]
      norm_num at h0 ⊢
      linarith
  · simp [pCStar, pDStar]

end Papers.arxiv_2204_07281
