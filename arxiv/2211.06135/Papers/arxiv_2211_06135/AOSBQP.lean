module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
   Xiaohe He, "Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method", arXiv:2211.06135,
   https://arxiv.org/abs/2211.06135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06135.BQPConvergence
public import Papers.arxiv_2211_06135.MicrogridLagrangian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Alternating Optimization Sequential BQP (AO-SBQP) Algorithm

Continuous optimal power flow subproblem (AO1), sequential BQP inner loop (AO2), and outer
alternating optimization iteration (`AOSBQPIterate`, Algorithm 1) from Section 4.3 of Xu Du,
Shijie Zhu, Yifei Wang, Boyu Han, and Xiaohe He, *Optimal Demand Shut-offs of AC Microgrid using
AO-SBQP Method* (`arXiv:2211.06135`, `ifacconf.tex`).

## Main declarations

- **AO1 continuous optimal power flow subproblem**:
  - `Papers.«arxiv-2211.06135».ACMicrogrid.IsAO1Feasible`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsAO1Opt`,
    `Papers.«arxiv-2211.06135».isAO1Feasible_iff`,
    `Papers.«arxiv-2211.06135».isMBNLPFeasible_of_isAO1Feasible_of_isBinaryVec`,
    `Papers.«arxiv-2211.06135».mpccObj_eq_sum_cube_of_isPowerBalance`,
    `Papers.«arxiv-2211.06135».isCompact_ao1FeasibleSet`,
    `Papers.«arxiv-2211.06135».exists_isAO1Opt_of_nonempty`.
- **AO2 sequential BQP inner loop and outer AO-SBQP iteration**:
  - `Papers.«arxiv-2211.06135».ao2LineSearchStep`,
    `Papers.«arxiv-2211.06135».ao2LineSearchStep_feasible`,
    `Papers.«arxiv-2211.06135».IsInnerTerminated`,
    `Papers.«arxiv-2211.06135».isInnerTerminated_of_isBinaryVec`,
    `Papers.«arxiv-2211.06135».ao2_inner_finite_termination`.
  - `Papers.«arxiv-2211.06135».AOSBQPIterate`,
    `Papers.«arxiv-2211.06135».IsOuterConverged`,
    `Papers.«arxiv-2211.06135».IsAOSBQPStep`,
    `Papers.«arxiv-2211.06135».isMBNLPFeasible_of_isAOSBQPStep`,
    `Papers.«arxiv-2211.06135».mpccObj_eq_mbnlpObj_of_isAOSBQPStep`,
    `Papers.«arxiv-2211.06135».mpccObj_le_of_isAO1Opt_same_y`,
    `Papers.«arxiv-2211.06135».mbnlpObj_le_sum_pos_rank_pDem`.

## Source correspondence

Anchored to `ifacconf.tex` (`arXiv:2211.06135`):

- Section 4.3 (`\label{alg:AO-SBQP}`, `\label{Power flow step}`, lines 551–637): AO1 optimal
  power flow subproblem (`ACMicrogrid.IsAO1Feasible`, `ACMicrogrid.IsAO1Opt`,
  `isCompact_ao1FeasibleSet`, `exists_isAO1Opt_of_nonempty`).
- Section 4.3 (`\label{alg:AO-SBQP}`, `\label{sec:Locally Search}`, `\label{step:outerterm}`,
  lines 563–625 and 638–640): AO2 sequential BQP inner loop (`ao2LineSearchStep`,
  `IsInnerTerminated`, `ao2_inner_finite_termination`) and outer AO-SBQP iteration
  (`AOSBQPIterate`, `IsOuterConverged`, `IsAOSBQPStep`, `isMBNLPFeasible_of_isAOSBQPStep`,
  `mpccObj_eq_mbnlpObj_of_isAOSBQPStep`, `mbnlpObj_le_sum_pos_rank_pDem`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Topology

namespace Papers.arxiv_2211_06135

open Optimization Complementarity UnitCommitment

/-! ### 1. AO1 Optimal Power Flow Subproblem -/

section AO1Subproblem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for the continuous optimal power flow step (AO1) with fixed switch
vector $\tilde{y}$: $C(x, u, \tilde{y}) \le 0$. -/
def ACMicrogrid.IsAO1Feasible (mg : ACMicrogrid V)
    (yTilde : mg.net.demBuses → ℝ) (x : ACBusState V) (u : GenInput mg.net.genBuses) : Prop :=
  ∀ idx, mg.physConstraintVec x u yTilde idx ≤ 0

lemma isAO1Feasible_def (mg : ACMicrogrid V)
    (yTilde : mg.net.demBuses → ℝ) (x : ACBusState V) (u : GenInput mg.net.genBuses) :
    mg.IsAO1Feasible yTilde x u = ∀ idx, mg.physConstraintVec x u yTilde idx ≤ 0 := rfl

@[simp, grind =]
lemma isAO1Feasible_iff (mg : ACMicrogrid V)
    (yTilde : mg.net.demBuses → ℝ) (x : ACBusState V) (u : GenInput mg.net.genBuses) :
    mg.IsAO1Feasible yTilde x u ↔
      mg.IsPowerBalance x u yTilde ∧ (mg.xLo ≤ x ∧ x ≤ mg.xHi) ∧ (mg.uLo ≤ u ∧ u ≤ mg.uHi) :=
  physConstraintVec_nonpos_iff mg x u yTilde

/-- Global optimality predicate for the continuous optimal power flow step (AO1): maximize
$E(x, u, \tilde{y})$ over all $(x, u)$ satisfying $C(x, u, \tilde{y}) \le 0$. -/
def ACMicrogrid.IsAO1Opt (mg : ACMicrogrid V)
    (yTilde : mg.net.demBuses → ℝ) (x : ACBusState V) (u : GenInput mg.net.genBuses) : Prop :=
  mg.IsAO1Feasible yTilde x u ∧
    ∀ x' u', mg.IsAO1Feasible yTilde x' u' → mg.mpccObj x' u' yTilde ≤ mg.mpccObj x u yTilde

lemma isAO1Opt_def (mg : ACMicrogrid V)
    (yTilde : mg.net.demBuses → ℝ) (x : ACBusState V) (u : GenInput mg.net.genBuses) :
    mg.IsAO1Opt yTilde x u =
      (mg.IsAO1Feasible yTilde x u ∧
        ∀ x' u', mg.IsAO1Feasible yTilde x' u' →
          mg.mpccObj x' u' yTilde ≤ mg.mpccObj x u yTilde) := rfl

@[simp, grind =]
lemma isAO1Opt_iff (mg : ACMicrogrid V)
    (yTilde : mg.net.demBuses → ℝ) (x : ACBusState V) (u : GenInput mg.net.genBuses) :
    mg.IsAO1Opt yTilde x u ↔
      mg.IsAO1Feasible yTilde x u ∧
        ∀ x' u', mg.IsAO1Feasible yTilde x' u' →
          mg.mpccObj x' u' yTilde ≤ mg.mpccObj x u yTilde := Iff.rfl

/-- Any AO1-feasible pair `(x, u)` at a binary switch vector `yTilde` is MBNLP-feasible. -/
theorem isMBNLPFeasible_of_isAO1Feasible_of_isBinaryVec {mg : ACMicrogrid V}
    {yTilde : mg.net.demBuses → ℝ} {x : ACBusState V} {u : GenInput mg.net.genBuses}
    (hfeas : mg.IsAO1Feasible yTilde x u) (hbin : UnitCommitment.IsBinaryVec yTilde) :
    mg.IsMBNLPFeasible x u yTilde := by
  obtain ⟨hbal, hx, hu⟩ := (isAO1Feasible_iff mg yTilde x u).mp hfeas
  exact (isMBNLPFeasible_iff mg x u yTilde).mpr ⟨hbal, hx, hu, hbin⟩

/-- At any AC power-balanced point `(x, u, y)` of a line-supported network, the MPCC objective
reduces to $E(x, u, y) = \sum_{k \in \mathcal{D}} y_k^3 r_k p_k^d$. -/
theorem mpccObj_eq_sum_cube_of_isPowerBalance {mg : ACMicrogrid V}
    (hSup : mg.net.IsLineSupported)
    {x : ACBusState V} {u : GenInput mg.net.genBuses} {y : mg.net.demBuses → ℝ}
    (hbal : mg.IsPowerBalance x u y) :
    mg.mpccObj x u y = ∑ k : mg.net.demBuses, y k ^ 3 * mg.rank k * mg.pDem k := by
  rw [mpccObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlap := (nodalActiveFlow_eq_laplacian_sum hSup x k.1).symm
  have hbk : mg.net.nodalActiveFlow x k.1 = mg.netActiveSupply u y k.1 := by
    have hk := congrFun (hbal k.1) 0
    simpa using hk
  have hdem : mg.pDemAtBus y k.1 = y k ^ 2 * mg.pDem k := by
    simp [pDemAtBus_def, k.2]
  rw [hlap, hbk, netActiveSupply_def, hdem, sub_sub_cancel]
  ring

omit [Fintype V] in
private lemma continuous_pGenAtBus (mg : ACMicrogrid V) (b : V) :
    Continuous fun u : GenInput mg.net.genBuses ↦ mg.pGenAtBus u b := by
  by_cases hb : b ∈ mg.net.genBuses
  · have hfn : (fun u : GenInput mg.net.genBuses ↦ mg.pGenAtBus u b) =
        fun u ↦ u.pGen (⟨b, hb⟩ : mg.net.genBuses) :=
      funext fun u ↦ by simp only [pGenAtBus_def, hb, ↓reduceDIte]
    rw [hfn]
    exact continuous_pGen_apply (⟨b, hb⟩ : mg.net.genBuses)
  · have hfn : (fun u : GenInput mg.net.genBuses ↦ mg.pGenAtBus u b) = fun _ ↦ 0 :=
      funext fun u ↦ by simp only [pGenAtBus_def, hb, ↓reduceDIte]
    rw [hfn]
    exact continuous_const

omit [Fintype V] in
private lemma continuous_qGenAtBus (mg : ACMicrogrid V) (b : V) :
    Continuous fun u : GenInput mg.net.genBuses ↦ mg.qGenAtBus u b := by
  by_cases hb : b ∈ mg.net.genBuses
  · have hfn : (fun u : GenInput mg.net.genBuses ↦ mg.qGenAtBus u b) =
        fun u ↦ u.qGen (⟨b, hb⟩ : mg.net.genBuses) :=
      funext fun u ↦ by simp only [qGenAtBus_def, hb, ↓reduceDIte]
    rw [hfn]
    exact continuous_qGen_apply (⟨b, hb⟩ : mg.net.genBuses)
  · have hfn : (fun u : GenInput mg.net.genBuses ↦ mg.qGenAtBus u b) = fun _ ↦ 0 :=
      funext fun u ↦ by simp only [qGenAtBus_def, hb, ↓reduceDIte]
    rw [hfn]
    exact continuous_const

private lemma continuous_mpccObj_xy (mg : ACMicrogrid V) (y : mg.net.demBuses → ℝ) :
    Continuous fun p : ACBusState V × GenInput mg.net.genBuses ↦ mg.mpccObj p.1 p.2 y := by
  have hfn : (fun p : ACBusState V × GenInput mg.net.genBuses ↦ mg.mpccObj p.1 p.2 y) =
      fun p ↦ ∑ k : mg.net.demBuses,
        y k * mg.rank k *
          (mg.pGenAtBus p.2 k.1 -
            p.1.volt k.1 * ∑ l : V, p.1.volt l *
              (mg.net.condLaplacian k.1 l * Real.cos (p.1.angleDiff k.1 l) +
                mg.net.suscLaplacian k.1 l * Real.sin (p.1.angleDiff k.1 l))) :=
    funext fun p ↦ mpccObj_def mg p.1 p.2 y
  rw [hfn]
  refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_
  refine ((continuous_pGenAtBus mg k.1).comp continuous_snd).sub ?_
  refine ((continuous_volt_apply k.1).comp continuous_fst).mul ?_
  refine continuous_finsetSum _ fun l _ ↦ ?_
  have hang : Continuous fun p : ACBusState V × GenInput mg.net.genBuses ↦ p.1.angleDiff k.1 l := by
    have ha : (fun p : ACBusState V × GenInput mg.net.genBuses ↦ p.1.angleDiff k.1 l) =
        fun p ↦ p.1.angle k.1 - p.1.angle l := funext fun p ↦ angleDiff_def p.1 k.1 l
    rw [ha]
    exact ((continuous_angle_apply k.1).comp continuous_fst).sub
      ((continuous_angle_apply l).comp continuous_fst)
  exact ((continuous_volt_apply l).comp continuous_fst).mul
    ((continuous_const.mul (Real.continuous_cos.comp hang)).add
      (continuous_const.mul (Real.continuous_sin.comp hang)))

private noncomputable def ao1ResP (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ)
    (k : V) (p : ACBusState V × GenInput mg.net.genBuses) : ℝ :=
  mg.net.nodalActiveFlow p.1 k - (mg.pGenAtBus p.2 k - mg.pDemAtBus yTilde k)

private noncomputable def ao1ResQ (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ)
    (k : V) (p : ACBusState V × GenInput mg.net.genBuses) : ℝ :=
  mg.net.nodalReactiveFlow p.1 k - (mg.qGenAtBus p.2 k - mg.qDemAtBus yTilde k)

private lemma continuous_ao1ResP (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ) (k : V) :
    Continuous (ao1ResP mg yTilde k) := by
  unfold ao1ResP
  exact ((continuous_nodalActiveFlow mg.net k).comp continuous_fst).sub
    (((continuous_pGenAtBus mg k).comp continuous_snd).sub continuous_const)

private lemma continuous_ao1ResQ (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ) (k : V) :
    Continuous (ao1ResQ mg yTilde k) := by
  unfold ao1ResQ
  exact ((continuous_nodalReactiveFlow mg.net k).comp continuous_fst).sub
    (((continuous_qGenAtBus mg k).comp continuous_snd).sub continuous_const)

private lemma isClosed_ao1ResZeroSet (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ) :
    IsClosed ((⋂ k : V, ao1ResP mg yTilde k ⁻¹' {0}) ∩
      (⋂ k : V, ao1ResQ mg yTilde k ⁻¹' {0})) :=
  (isClosed_iInter fun k ↦ isClosed_singleton.preimage (continuous_ao1ResP mg yTilde k)).inter
    (isClosed_iInter fun k ↦ isClosed_singleton.preimage (continuous_ao1ResQ mg yTilde k))

/-- For any fixed switch vector `yTilde`, the AO1 feasible set
$\{(x, u) \mid C(x, u, \tilde{y}) \le 0\}$ is compact in `ACBusState V × GenInput mg.net.genBuses`.
-/
theorem isCompact_ao1FeasibleSet (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ) :
    IsCompact {p : ACBusState V × GenInput mg.net.genBuses | mg.IsAO1Feasible yTilde p.1 p.2} := by
  have hbal_iff (x : ACBusState V) (u : GenInput mg.net.genBuses) :
      mg.IsPowerBalance x u yTilde ↔
        (∀ k : V, ao1ResP mg yTilde k (x, u) = 0) ∧
          (∀ k : V, ao1ResQ mg yTilde k (x, u) = 0) := by
    rw [isPowerBalance_iff]
    constructor
    · intro h
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · have hk := congrFun (h k) 0
        simp only [nodalPowerFlow_apply_zero, netPowerSupply_apply_zero,
          netActiveSupply_def] at hk
        exact sub_eq_zero.mpr hk
      · have hk := congrFun (h k) 1
        simp only [nodalPowerFlow_apply_one, netPowerSupply_apply_one,
          netReactiveSupply_def] at hk
        exact sub_eq_zero.mpr hk
    · rintro ⟨hp, hq⟩ k
      ext i
      fin_cases i
      · simpa [ao1ResP, netActiveSupply_def] using sub_eq_zero.mp (hp k)
      · simpa [ao1ResQ, netReactiveSupply_def] using sub_eq_zero.mp (hq k)
  have hcompBox :
      IsCompact ({x : ACBusState V | mg.xLo ≤ x ∧ x ≤ mg.xHi} ×ˢ
        {u : GenInput mg.net.genBuses | mg.uLo ≤ u ∧ u ≤ mg.uHi}) :=
    (isCompact_acBusStateBox mg.xLo mg.xHi).prod (isCompact_genInputBox mg.uLo mg.uHi)
  have hEq :
      {p : ACBusState V × GenInput mg.net.genBuses | mg.IsAO1Feasible yTilde p.1 p.2} =
        ({x : ACBusState V | mg.xLo ≤ x ∧ x ≤ mg.xHi} ×ˢ
          {u : GenInput mg.net.genBuses | mg.uLo ≤ u ∧ u ≤ mg.uHi}) ∩
        ((⋂ k : V, ao1ResP mg yTilde k ⁻¹' {0}) ∩
          (⋂ k : V, ao1ResQ mg yTilde k ⁻¹' {0})) := by
    ext ⟨x, u⟩
    simp only [mem_ofPred_eq, isAO1Feasible_iff, hbal_iff, mem_inter_iff, mem_prod, mem_iInter,
      mem_preimage, mem_singleton_iff]
    tauto
  rw [hEq]
  exact hcompBox.inter_right (isClosed_ao1ResZeroSet mg yTilde)

/-- Every nonempty AO1 feasible set admits a global maximizer `(x, u)` of $E(x, u, \tilde{y})$. -/
theorem exists_isAO1Opt_of_nonempty (mg : ACMicrogrid V) (yTilde : mg.net.demBuses → ℝ)
    (hfeas : ∃ x₀ u₀, mg.IsAO1Feasible yTilde x₀ u₀) :
    ∃ x u, mg.IsAO1Opt yTilde x u := by
  obtain ⟨x₀, u₀, h₀⟩ := hfeas
  let S : Set (ACBusState V × GenInput mg.net.genBuses) :=
    {p | mg.IsAO1Feasible yTilde p.1 p.2}
  let f : ACBusState V × GenInput mg.net.genBuses → ℝ := fun p ↦ mg.mpccObj p.1 p.2 yTilde
  have hne : S.Nonempty := ⟨(x₀, u₀), h₀⟩
  have hf : ContinuousOn f S := (continuous_mpccObj_xy mg yTilde).continuousOn
  obtain ⟨⟨x, u⟩, hxu, hmax⟩ := (isCompact_ao1FeasibleSet mg yTilde).exists_isMaxOn hne hf
  exact ⟨x, u, hxu, fun x' u' h' ↦ hmax (show (x', u') ∈ S from h')⟩

end AO1Subproblem

/-! ### 2. AO2 Sequential BQP Inner Loop and Outer AO-SBQP Iteration -/

section AOSBQPAlgorithm

/-- Damped line-search update $\hat{y} + \alpha (\tilde{y} - \hat{y})$ in the sequential BQP
inner loop. -/
def ao2LineSearchStep {D : Type*} (yHat yLoc : D → ℝ) (α : ℝ) : D → ℝ :=
  yHat + α • (yLoc - yHat)

lemma ao2LineSearchStep_def {D : Type*} (yHat yLoc : D → ℝ) (α : ℝ) :
    ao2LineSearchStep yHat yLoc α = yHat + α • (yLoc - yHat) := rfl

@[simp]
lemma ao2LineSearchStep_zero {D : Type*} (yHat yLoc : D → ℝ) :
    ao2LineSearchStep yHat yLoc 0 = yHat := by
  simp [ao2LineSearchStep_def]

@[simp]
lemma ao2LineSearchStep_one {D : Type*} (yHat yLoc : D → ℝ) :
    ao2LineSearchStep yHat yLoc 1 = yLoc := by
  simp [ao2LineSearchStep_def]

/-- For any step size $\alpha \in [0, 1]$, `ao2LineSearchStep yHat yLoc α` preserves BQP
feasibility by convexity of `bqpFeasibleSet`. -/
theorem ao2LineSearchStep_feasible {K D : Type*} [Fintype D]
    {A : Matrix K D ℝ} {b : K → ℝ} {yTilde yHat yLoc : D → ℝ} {α : ℝ}
    (hHat : IsBQPFeasible A b yTilde yHat) (hLoc : IsBQPFeasible A b yTilde yLoc)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsBQPFeasible A b yTilde (ao2LineSearchStep yHat yLoc α) := by
  have hconv : ao2LineSearchStep yHat yLoc α = (1 - α) • yHat + α • yLoc := by
    ext k
    simp only [ao2LineSearchStep_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hconv]
  exact convex_bqpFeasibleSet A b yTilde hHat hLoc (by linarith) hα0 (by ring)

/-- Inner-loop complementarity termination criterion $|\phi(y)| \le \varepsilon$ of the
sequential BQP subproblem loop. -/
def IsInnerTerminated {D : Type*} [Fintype D] (ε : ℝ) (y : D → ℝ) : Prop :=
  |complPenalty y| ≤ ε

lemma isInnerTerminated_def {D : Type*} [Fintype D] (ε : ℝ) (y : D → ℝ) :
    IsInnerTerminated ε y = (|complPenalty y| ≤ ε) := rfl

@[simp, grind =]
lemma isInnerTerminated_iff {D : Type*} [Fintype D] (ε : ℝ) (y : D → ℝ) :
    IsInnerTerminated ε y ↔ |complPenalty y| ≤ ε := Iff.rfl

/-- Every binary vector satisfies the inner termination criterion `IsInnerTerminated ε y` for any
$\varepsilon \ge 0$. -/
theorem isInnerTerminated_of_isBinaryVec {D : Type*} [Fintype D] {ε : ℝ} {y : D → ℝ}
    (hbin : UnitCommitment.IsBinaryVec y) (hε : 0 ≤ ε) :
    IsInnerTerminated ε y := by
  rw [isInnerTerminated_iff,
    (complPenalty_eq_zero_iff_isBinaryVec (isUnitBoxVec_of_isBinaryVec hbin)).mpr hbin, abs_zero]
  exact hε

/-- **Finite-Step Inner-Loop Termination of AO2**: under negative semidefiniteness of `Q`, if
`yTilde` lies in the open $\ell_\infty$-basin $\|\tilde{y} - y^*\|_\infty \le \delta <
\frac{1}{2}$ of a BQP-feasible binary point `yStar`, then under the geometric penalty schedule
$\rho_n = \beta^n \rho_0$ ($\beta > 1, \rho_0 > 0$), for all sufficiently large $n$, `yStar` is
the unique maximizer of the local search QP and unit step size $\alpha = 1$ satisfies
`IsInnerTerminated ε yStar`. -/
theorem ao2_inner_finite_termination {K D : Type*} [Fintype D]
    {Q : Matrix D D ℝ} (hQ : (-Q).PosSemidef)
    {g yTilde yHat yStar : D → ℝ} {δ ρ₀ β ε : ℝ} {A : Matrix K D ℝ} {b : K → ℝ}
    (hyStar_bin : UnitCommitment.IsBinaryVec yStar)
    (hyStar_feas : IsBQPFeasible A b yTilde yStar)
    (hbasin : ∀ k, |yTilde k - yStar k| ≤ δ) (hδ : δ < 1 / 2)
    (hρ₀ : 0 < ρ₀) (hβ : 1 < β) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      IsBQPSubproblemOpt Q g yTilde (β ^ n * ρ₀) A b yTilde yStar ∧
      (∀ y, IsBQPSubproblemOpt Q g yTilde (β ^ n * ρ₀) A b yTilde y → y = yStar) ∧
      ao2LineSearchStep yHat yStar 1 = yStar ∧
      IsInnerTerminated ε (ao2LineSearchStep yHat yStar 1) := by
  obtain ⟨N, hN⟩ := finite_step_convergence_bqp_penalty_schedule hQ hyStar_bin hyStar_feas
    hbasin hδ hρ₀ hβ hε
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hopt, hunique, _, hterm⟩ := hN n hn
  refine ⟨hopt, hunique, ao2LineSearchStep_one yHat yStar, ?_⟩
  rw [ao2LineSearchStep_one, isInnerTerminated_iff]
  exact hterm

/-- Outer iterate $(\tilde{x}, \tilde{u}, \tilde{y})$ of the AO-SBQP alternating optimization
algorithm. -/
@[ext]
structure AOSBQPIterate (V G D : Type*) where
  /-- Bus voltage and phase-angle state $\tilde{x}$. -/
  x : ACBusState V
  /-- Generator active and reactive power input $\tilde{u}$. -/
  u : GenInput G
  /-- Demand switch vector $\tilde{y}$. -/
  y : D → ℝ

/-- Outer termination criterion: componentwise difference between consecutive outer iterates is
bounded by $\varepsilon$. -/
def IsOuterConverged {V G D : Type*} (ε : ℝ) (prev curr : AOSBQPIterate V G D) : Prop :=
  (∀ k, |curr.x.volt k - prev.x.volt k| ≤ ε) ∧
    (∀ k, |curr.x.angle k - prev.x.angle k| ≤ ε) ∧
    (∀ k, |curr.u.pGen k - prev.u.pGen k| ≤ ε) ∧
    (∀ k, |curr.u.qGen k - prev.u.qGen k| ≤ ε) ∧
    (∀ k, |curr.y k - prev.y k| ≤ ε)

lemma isOuterConverged_def {V G D : Type*} (ε : ℝ) (prev curr : AOSBQPIterate V G D) :
    IsOuterConverged ε prev curr =
      ((∀ k, |curr.x.volt k - prev.x.volt k| ≤ ε) ∧
        (∀ k, |curr.x.angle k - prev.x.angle k| ≤ ε) ∧
        (∀ k, |curr.u.pGen k - prev.u.pGen k| ≤ ε) ∧
        (∀ k, |curr.u.qGen k - prev.u.qGen k| ≤ ε) ∧
        (∀ k, |curr.y k - prev.y k| ≤ ε)) := rfl

@[simp, grind =]
lemma isOuterConverged_iff {V G D : Type*} (ε : ℝ) (prev curr : AOSBQPIterate V G D) :
    IsOuterConverged ε prev curr ↔
      (∀ k, |curr.x.volt k - prev.x.volt k| ≤ ε) ∧
        (∀ k, |curr.x.angle k - prev.x.angle k| ≤ ε) ∧
        (∀ k, |curr.u.pGen k - prev.u.pGen k| ≤ ε) ∧
        (∀ k, |curr.u.qGen k - prev.u.qGen k| ≤ ε) ∧
        (∀ k, |curr.y k - prev.y k| ≤ ε) := Iff.rfl

/-- Exact AO-SBQP outer step with binary switch convergence: `curr.y` is binary and `(curr.x,
curr.u)` globally solves the AO1 subproblem at `curr.y`. -/
def IsAOSBQPStep {V : Type*} [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (curr : AOSBQPIterate V mg.net.genBuses mg.net.demBuses) : Prop :=
  UnitCommitment.IsBinaryVec curr.y ∧ mg.IsAO1Opt curr.y curr.x curr.u

lemma isAOSBQPStep_def {V : Type*} [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (curr : AOSBQPIterate V mg.net.genBuses mg.net.demBuses) :
    IsAOSBQPStep mg curr =
      (UnitCommitment.IsBinaryVec curr.y ∧ mg.IsAO1Opt curr.y curr.x curr.u) := rfl

@[simp, grind =]
lemma isAOSBQPStep_iff {V : Type*} [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (curr : AOSBQPIterate V mg.net.genBuses mg.net.demBuses) :
    IsAOSBQPStep mg curr ↔
      UnitCommitment.IsBinaryVec curr.y ∧ mg.IsAO1Opt curr.y curr.x curr.u := Iff.rfl

/-- Every iterate satisfying `IsAOSBQPStep` is feasible for both the original MBNLP and the
reformulated MPCC problem. -/
theorem isMBNLPFeasible_of_isAOSBQPStep {V : Type*} [Fintype V] [DecidableEq V]
    {mg : ACMicrogrid V} {curr : AOSBQPIterate V mg.net.genBuses mg.net.demBuses}
    (hstep : IsAOSBQPStep mg curr) :
    mg.IsMBNLPFeasible curr.x curr.u curr.y ∧ mg.IsMPCCFeasible curr.x curr.u curr.y := by
  have hmbnlp := isMBNLPFeasible_of_isAO1Feasible_of_isBinaryVec hstep.2.1 hstep.1
  exact ⟨hmbnlp, (isMPCCFeasible_iff_isMBNLPFeasible mg curr.x curr.u curr.y).mpr hmbnlp⟩

/-- Along any `IsAOSBQPStep` iterate of a line-supported microgrid, the MPCC objective equals the
original MBNLP objective. -/
theorem mpccObj_eq_mbnlpObj_of_isAOSBQPStep {V : Type*} [Fintype V] [DecidableEq V]
    {mg : ACMicrogrid V} (hSup : mg.net.IsLineSupported)
    {curr : AOSBQPIterate V mg.net.genBuses mg.net.demBuses}
    (hstep : IsAOSBQPStep mg curr) :
    mg.mpccObj curr.x curr.u curr.y = mg.mbnlpObj curr.y :=
  mpccObj_eq_mbnlpObj_of_isMBNLPFeasible hSup (isMBNLPFeasible_of_isAOSBQPStep hstep).1

/-- Whenever consecutive outer iterates share the same switch vector (`curr.y = prev.y`), the AO1
step monotonically improves (or preserves) the MPCC objective. -/
theorem mpccObj_le_of_isAO1Opt_same_y {V : Type*} [Fintype V] [DecidableEq V]
    {mg : ACMicrogrid V} {prev curr : AOSBQPIterate V mg.net.genBuses mg.net.demBuses}
    (hy : curr.y = prev.y)
    (hprev : mg.IsAO1Feasible prev.y prev.x prev.u)
    (hcurr : mg.IsAO1Opt curr.y curr.x curr.u) :
    mg.mpccObj prev.x prev.u prev.y ≤ mg.mpccObj curr.x curr.u curr.y := by
  rw [← hy] at hprev ⊢
  exact hcurr.2 prev.x prev.u hprev

/-- Uniform upper bound $\sum_{k \in \mathcal{D}} y_k r_k p_k^d \le \sum_{k \in \mathcal{D}} r_k
p_k^d$ on the MBNLP objective over the unit box $[0, 1]^{\mathcal{D}}$. -/
theorem mbnlpObj_le_sum_pos_rank_pDem {V : Type*} {mg : ACMicrogrid V}
    (hrank : mg.HasPositiveRanks) (hdem : mg.HasNonnegDemands)
    {y : mg.net.demBuses → ℝ} (hy : IsUnitBoxVec y) :
    mg.mbnlpObj y ≤ ∑ k : mg.net.demBuses, mg.rank k * mg.pDem k := by
  rw [mbnlpObj_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hy1 : y k ≤ 1 := ((isUnitBoxVec_iff y).mp hy k).2
  have hprod : 0 ≤ mg.rank k * mg.pDem k := mul_nonneg (hrank k).le (hdem k)
  calc y k * mg.rank k * mg.pDem k
      = y k * (mg.rank k * mg.pDem k) := by ring
    _ ≤ 1 * (mg.rank k * mg.pDem k) := mul_le_mul_of_nonneg_right hy1 hprod
    _ = mg.rank k * mg.pDem k := one_mul _

end AOSBQPAlgorithm

end Papers.arxiv_2211_06135
