module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhardwaj, Wilhiam de Carvalho,
   Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin, "Communication-Censored-ADMM for Electric
   Vehicle Charging in Unbalanced Distribution Grids", arXiv:2207.12664,
   https://arxiv.org/abs/2207.12664v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.CensoredConsensusAdmm
public import Papers.arxiv_2207_12664.SlaterDuality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Communication-Censored Consensus ADMM for EV Charging

Formalization of Algorithm 1 (CC-ADMM), its global convergence proposition (via both consensus
KKT attainment and repaired Slater strong duality), and the minimax reformulation of the local
dual-variable update from `arXiv:2207.12664v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Censoring schedule and Algorithm 1 iterates: `censoringFn`, `censoringThreshold`,
  `evCcAdmmInit`, `evCcAdmmIter`, `evCcAdmmIter_x_succ`, `isMin_evCcAdmmPrimalObj_iff_eq_next`,
  `evCcAdmmIter_xHat_succ`, `evCcAdmmIter_nu_succ`, `evCcAdmmIter_zeroCensoring_xHat_eq_x`.
- Global convergence: `tendsto_evCcAdmmIter_of_isConsensusKKT`,
  `tendsto_evCcAdmmIter_of_hasP1Slater`.
- Minimax reformulation of the local update: `minimaxResidue`, `minimaxOuterObj`,
  `exists_minimax_primalUpdate`.

## Source correspondence and repair note

- In the minimax reformulation, the manuscript omits the neighborhood subscript on the local
  quadratic denominator (`4 c |N|` instead of `4 c |N_n|`). The repaired outer objective
  `minimaxOuterObj` uses `1 / (4 * c * (G.degree n : ℝ))`, matching the exact strong minimax
  reformulation of `Optimization.ccAdmmPrimalUpdate` and `2 c |N_n| λ_n^k = y_n(u_n^k)`.
- Under `HasP1Slater`, `tendsto_evCcAdmmIter_of_hasP1Slater` establishes convergence to a
  consensus KKT optimal pair for `(P3)` attaining strong duality with `(P1)` and `(P2)`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2207_12664

section CensoringAndAlgorithm1

/-- Communication-censoring test function $H_n(k, \xi) = \|\xi\| - \gamma \varepsilon^k$. -/
def censoringFn (γ ε : ℝ) (k : ℕ) {E : Type*} [Norm E] (ξ : E) : ℝ :=
  ‖ξ‖ - γ * ε ^ k

theorem censoringFn_def (γ ε : ℝ) (k : ℕ) {E : Type*} [Norm E] :
    (censoringFn γ ε k : E → ℝ) = fun ξ ↦ ‖ξ‖ - γ * ε ^ k := by rfl

@[simp, grind =]
theorem censoringFn_apply (γ ε : ℝ) (k : ℕ) {E : Type*} [Norm E] (ξ : E) :
    censoringFn γ ε k ξ = ‖ξ‖ - γ * ε ^ k := by rfl

/-- Geometric censoring threshold $\delta_k = \gamma \varepsilon^{k + 1}$ aligned with
zero-indexed ADMM steps $k \mapsto k + 1$. -/
def censoringThreshold (γ ε : ℝ) (k : ℕ) : ℝ :=
  γ * ε ^ (k + 1)

theorem censoringThreshold_def (γ ε : ℝ) :
    censoringThreshold γ ε = fun k ↦ γ * ε ^ (k + 1) := by rfl

@[simp, grind =]
theorem censoringThreshold_apply (γ ε : ℝ) (k : ℕ) :
    censoringThreshold γ ε k = γ * ε ^ (k + 1) := by rfl

theorem censoringThreshold_nonneg {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (k : ℕ) :
    0 ≤ censoringThreshold γ ε k := by
  rw [censoringThreshold_apply]; positivity

theorem summable_censoringThreshold {γ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Summable (censoringThreshold γ ε) := by
  refine ((summable_geometric_of_lt_one hε0 hε1).mul_left (γ * ε)).congr fun k ↦ ?_
  rw [censoringThreshold_apply, pow_succ']; ring

theorem censoringFn_nonneg_iff (γ ε : ℝ) (k : ℕ) {E : Type*} [Norm E] (ξ : E) :
    0 ≤ censoringFn γ ε (k + 1) ξ ↔ censoringThreshold γ ε k ≤ ‖ξ‖ := by
  rw [censoringFn_apply, censoringThreshold_apply, sub_nonneg]

/-- Zero initialization $(\lambda_n^0, \hat{\lambda}_n^0, \nu_n^0) = (0, 0, 0)$ for Algorithm 1.
-/
def evCcAdmmInit {V0 : Type*} (F : RadialFeeder V0)
    (N T : ℕ) : Optimization.CcAdmmIterate (Fin N) (DualVec F T) :=
  ⟨0, 0, 0⟩

theorem evCcAdmmInit_def {V0 : Type*} (F : RadialFeeder V0)
    (N T : ℕ) :
    evCcAdmmInit F N T = (⟨0, 0, 0⟩ : Optimization.CcAdmmIterate (Fin N) (DualVec F T)) := by rfl

@[simp]
theorem evCcAdmmInit_x {V0 : Type*} (F : RadialFeeder V0)
    (N T : ℕ) : (evCcAdmmInit F N T).x = 0 := by rfl

@[simp]
theorem evCcAdmmInit_xHat {V0 : Type*} (F : RadialFeeder V0)
    (N T : ℕ) : (evCcAdmmInit F N T).xHat = 0 := by rfl

@[simp]
theorem evCcAdmmInit_nu {V0 : Type*} (F : RadialFeeder V0)
    (N T : ℕ) : (evCcAdmmInit F N T).nu = 0 := by rfl

/-- Algorithm 1 (CC-ADMM) iteration sequence for `(P3)` with stepsize `c`, censoring constants
`γ, ε`, and zero initialization. -/
noncomputable def evCcAdmmIter {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (c γ ε : ℝ) :
    ℕ → Optimization.CcAdmmIterate (Fin N) (DualVec F T) :=
  Optimization.ccAdmmIter G
    (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) c
    (censoringThreshold γ ε) (evCcAdmmInit F N T)

theorem evCcAdmmIter_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c γ ε : ℝ) :
    evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε =
      Optimization.ccAdmmIter G
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) c
        (censoringThreshold γ ε) (evCcAdmmInit F N T) := by rfl

@[simp]
theorem evCcAdmmIter_zero {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c γ ε : ℝ) :
    evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε 0 =
      evCcAdmmInit F N T := by
  rw [evCcAdmmIter_def, Optimization.ccAdmmIter_zero]

@[simp, grind =]
theorem evCcAdmmIter_succ {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c γ ε : ℝ) (k : ℕ) :
    evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε (k + 1) =
      Optimization.ccAdmmStep G
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) c
        (censoringThreshold γ ε k)
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k) := by
  rw [evCcAdmmIter_def, Optimization.ccAdmmIter_succ]

theorem evCcAdmmIter_x_succ {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c γ ε : ℝ)
    (k : ℕ) (n : Fin N) :
    (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε (k + 1)).x n =
      Optimization.ccAdmmPrimalUpdate G
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) c
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k) n := by
  rw [evCcAdmmIter_succ, Optimization.ccAdmmStep_x]

private theorem ereal_add_coe_assoc (x : EReal) (a b : ℝ) :
    x + (a : EReal) + (b : EReal) = x + ((a + b : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot | top => simp
  | coe r => simp only [← EReal.coe_add, add_assoc]

private theorem ccAdmmPrimalObj_dualNodeObj_eq {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (c : ℝ) (s : Optimization.CcAdmmIterate (Fin N) (DualVec F T))
    (n : Fin N) (z : DualVec F T) :
    Optimization.ccAdmmPrimalObj G
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) c s n z =
      dualPhi F supplyOf T ev Δ price n z +
        (((1 / (N : ℝ)) * ⟪z, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ +
          ⟪z, s.nu n - c • ∑ m ∈ G.neighborFinset n, (s.xHat n + s.xHat m)⟫_ℝ +
          c * (G.degree n : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  rw [Optimization.ccAdmmPrimalObj_apply, dualNodeObj_apply, ereal_add_coe_assoc,
    real_inner_comm (s.nu n - _)]
  congr 2; ring

theorem isMin_evCcAdmmPrimalObj_iff_eq_next {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (c γ ε : ℝ) (k : ℕ) (n : Fin N)
    (hne : (evFeasibleSet T (ev n) Δ).Nonempty) (hc : 0 < c) (hdeg : 0 < G.degree n)
    (lam : DualVec F T) :
    (∀ z : DualVec F T,
      dualPhi F supplyOf T ev Δ price n lam +
        (((1 / (N : ℝ)) * ⟪lam, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ +
          ⟪lam, (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price
              G c γ ε k).nu n -
            c • ∑ m ∈ G.neighborFinset n,
              ((evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price
                  G c γ ε k).xHat n +
                (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price
                  G c γ ε k).xHat m)⟫_ℝ +
          c * (G.degree n : ℝ) * ‖lam‖ ^ 2 : ℝ) : EReal) ≤
      dualPhi F supplyOf T ev Δ price n z +
        (((1 / (N : ℝ)) * ⟪z, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ +
          ⟪z, (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price
              G c γ ε k).nu n -
            c • ∑ m ∈ G.neighborFinset n,
              ((evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price
                  G c γ ε k).xHat n +
                (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price
                  G c γ ε k).xHat m)⟫_ℝ +
          c * (G.degree n : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) ↔
      lam = (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price
        G c γ ε (k + 1)).x n := by
  simp_rw [← ccAdmmPrimalObj_dualNodeObj_eq F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c
    (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k) n]
  rw [Optimization.isMin_ccAdmmPrimalObj_iff_eq_ccAdmmPrimalUpdate G
    (isProper_dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n hne)
    (convex_epigraph_dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n)
    (lowerSemicontinuous_dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n)
    hc hdeg lam, ← evCcAdmmIter_x_succ]

theorem evCcAdmmIter_xHat_succ {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c γ ε : ℝ)
    (k : ℕ) (n : Fin N) :
    let s := evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k
    let xNext :=
      (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε (k + 1)).x
    (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε (k + 1)).xHat n =
      if 0 ≤ censoringFn γ ε (k + 1) (s.xHat n - xNext n) then xNext n else s.xHat n := by
  dsimp only
  conv_lhs => rw [evCcAdmmIter_succ, Optimization.ccAdmmStep_xHat, ← evCcAdmmIter_x_succ]
  simp only [censoringFn_nonneg_iff]

theorem evCcAdmmIter_nu_succ {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c γ ε : ℝ)
    (k : ℕ) (n : Fin N) :
    let s := evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k
    let xHatNext :=
      (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε (k + 1)).xHat
    (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε (k + 1)).nu n =
      s.nu n + c • ∑ m ∈ G.neighborFinset n, (xHatNext n - xHatNext m) := by
  dsimp only
  conv_lhs => rw [evCcAdmmIter_succ, Optimization.ccAdmmStep_nu, Pi.add_apply, Pi.smul_apply,
    Optimization.graphLapOp_apply, ← evCcAdmmIter_succ]

/-- Setting `γ = 0` disables censoring for all iterations `k ≥ 1`, recovering standard ADMM. -/
theorem evCcAdmmIter_zeroCensoring_xHat_eq_x {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (c γ ε : ℝ) (hγ : γ = 0) :
    ∀ k ≥ 1,
      (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k).xHat =
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k).x := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  ext n r
  rw [evCcAdmmIter_xHat_succ]
  have hnn : 0 ≤ censoringFn γ ε (m + 1)
      ((evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε m).xHat n -
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε (m + 1)).x n) := by
    rw [censoringFn_apply, hγ, zero_mul, sub_zero]; exact norm_nonneg _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hnn h]

end CensoringAndAlgorithm1

section Convergence

/-- Global convergence of Algorithm 1 (CC-ADMM) for `(P3)` from any consensus KKT pair. -/
theorem tendsto_evCcAdmmIter_of_isConsensusKKT {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ N)
    (hne : ∀ n : Fin N, (evFeasibleSet T (ev n) Δ).Nonempty) {c γ ε : ℝ} (hc : 0 < c)
    (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) {lamStar : DualVec F T}
    {nuStar : Fin N → DualVec F T}
    (hkkt : Optimization.IsConsensusKKT
      (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) lamStar nuStar) :
    ∃ (lamLim : DualVec F T) (nuLim : Fin N → DualVec F T),
      Optimization.IsConsensusKKT
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) lamLim nuLim ∧
      IsP3Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price G
        (fun _ ↦ lamLim) (fun _ _ ↦ lamLim) ∧
      (∀ n : Fin N, Tendsto (fun k ↦
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k).x n)
        atTop (𝓝 lamLim)) ∧
      (∀ n : Fin N, Tendsto (fun k ↦
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k).xHat n)
        atTop (𝓝 lamLim)) ∧
      Tendsto (fun k ↦
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k).nu)
        atTop (𝓝 nuLim) := by
  have hcard' : 2 ≤ Fintype.card (Fin N) := by simpa using hcard
  have hnu₀ : ∑ n : Fin N, (evCcAdmmInit F N T).nu n = 0 := by simp [evCcAdmmInit_nu]
  obtain ⟨lamLim, nuLim, hkkt_lim, hx, hxHat, hnu⟩ :=
    Optimization.tendsto_ccAdmmIter G hconn hcard'
      (fun n ↦ isProper_dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n (hne n))
      (fun n ↦ convex_epigraph_dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n)
      (fun n ↦ lowerSemicontinuous_dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n)
      hc (censoringThreshold_nonneg hγ hε0) (summable_censoringThreshold hε0 hε1) hnu₀ hkkt
  obtain ⟨_, hp3⟩ :=
    (isP3Optimal_iff_isConsensusMin F supplyOf T ev Δ v0 pBase qBase vMin vMax price hconn
      (fun _ ↦ lamLim)).mpr ⟨lamLim, fun _ ↦ rfl, hkkt_lim.isConsensusMin⟩
  have hp3' : IsP3Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price G
      (fun _ ↦ lamLim) (fun _ _ ↦ lamLim) :=
    (isP3Optimal_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax price G _ _).mpr
      ⟨(isP3Feasible_iff G _ _).mpr fun _ _ _ ↦ ⟨rfl, rfl⟩,
        ((isP3Optimal_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax price G _ _).mp hp3).2⟩
  exact ⟨lamLim, nuLim, hkkt_lim, hp3', hx, hxHat, hnu⟩

/-- Repaired Convergence Proposition: under graph connectivity, `2 ≤ N`, convex costs
(`0 ≤ (ev n).regCoeff`), and Slater's condition `HasP1Slater`, Algorithm 1 converges to a
consensus KKT optimal solution `(lamLim, nuLim)` of `(P3)` attaining strong duality with `(P1)`
and `(P2)`. -/
theorem tendsto_evCcAdmmIter_of_hasP1Slater {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ N)
    (hreg : ∀ n : Fin N, 0 ≤ (ev n).regCoeff)
    (hsl : HasP1Slater F supplyOf T ev Δ v0 pBase qBase vMin vMax)
    {c γ ε : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ (pStar qStar : Fin N → Fin T → ℝ) (uStar : Fin N → EVAdmmVar F T)
      (lamLim : DualVec F T) (nuLim : Fin N → DualVec F T),
      IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price pStar qStar ∧
      IsP2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar ∧
      Optimization.IsConsensusKKT
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) lamLim nuLim ∧
      IsP3Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price G
        (fun _ ↦ lamLim) (fun _ _ ↦ lamLim) ∧
      (∑ n : Fin N, dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lamLim =
        ((-p1Objective T ev Δ price pStar : ℝ) : EReal)) ∧
      (∀ n : Fin N, Tendsto (fun k ↦
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k).x n)
        atTop (𝓝 lamLim)) ∧
      (∀ n : Fin N, Tendsto (fun k ↦
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k).xHat n)
        atTop (𝓝 lamLim)) ∧
      Tendsto (fun k ↦
        (evCcAdmmIter F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c γ ε k).nu)
        atTop (𝓝 nuLim) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨p₀, q₀, hpq₀, _⟩ := (hasP1Slater_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax).mp hsl
  obtain ⟨pStar, qStar, uStar, lamStar, nuStar, hp1, hp2, _, hkkt_star, hmin_star, hstrong_star⟩ :=
    exists_consensusKKT_of_hasP1Slater F supplyOf T ev Δ v0 pBase qBase vMin vMax price hreg hsl
  obtain ⟨lamLim, nuLim, hkkt_lim, hp3_lim, hx, hxHat, hnu⟩ :=
    tendsto_evCcAdmmIter_of_isConsensusKKT F supplyOf T ev Δ v0 pBase qBase vMin vMax price G
      hconn hcard (fun n ↦ ⟨(p₀ n, q₀ n), hpq₀ n⟩) hc hγ hε0 hε1 hkkt_star
  have hstrong_lim :
      ∑ n : Fin N, dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lamLim =
        ((-p1Objective T ev Δ price pStar : ℝ) : EReal) :=
    (le_antisymm ((Optimization.isConsensusMin_iff _ _).mp hkkt_lim.isConsensusMin lamStar)
      ((Optimization.isConsensusMin_iff _ _).mp hmin_star lamLim)).trans hstrong_star
  exact ⟨pStar, qStar, uStar, lamLim, nuLim, hp1, hp2, hkkt_lim, hp3_lim, hstrong_lim,
    hx, hxHat, hnu⟩

end Convergence

section MinimaxReformulation

/-- Residual dual vector $y_n(u) = \Psi_n u - \frac{1}{N} w - \nu_n +
c \sum_{m \in \mathcal{N}_n} (\hat{\lambda}_n + \hat{\lambda}_m)$ in the minimax update. -/
noncomputable def minimaxResidue {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : ℝ)
    (s : Optimization.CcAdmmIterate (Fin N) (DualVec F T)) (n : Fin N)
    (u : EVAdmmVar F T) : DualVec F T :=
  psiDualVec F supplyOf T n u -
    (1 / (N : ℝ)) • voltSlackDualVec F T v0 pBase qBase vMin vMax - s.nu n +
    c • ∑ m ∈ G.neighborFinset n, (s.xHat n + s.xHat m)

theorem minimaxResidue_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : ℝ)
    (s : Optimization.CcAdmmIterate (Fin N) (DualVec F T)) (n : Fin N) :
    minimaxResidue F supplyOf T v0 pBase qBase vMin vMax G c s n = fun u ↦
      psiDualVec F supplyOf T n u -
        (1 / (N : ℝ)) • voltSlackDualVec F T v0 pBase qBase vMin vMax - s.nu n +
        c • ∑ m ∈ G.neighborFinset n, (s.xHat n + s.xHat m) := by rfl

@[simp, grind =]
theorem minimaxResidue_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : ℝ)
    (s : Optimization.CcAdmmIterate (Fin N) (DualVec F T)) (n : Fin N)
    (u : EVAdmmVar F T) :
    minimaxResidue F supplyOf T v0 pBase qBase vMin vMax G c s n u =
      psiDualVec F supplyOf T n u -
        (1 / (N : ℝ)) • voltSlackDualVec F T v0 pBase qBase vMin vMax - s.nu n +
        c • ∑ m ∈ G.neighborFinset n, (s.xHat n + s.xHat m) := by rfl

/-- Repaired minimax outer objective
$\Omega_n(p) + \frac{1}{4 c |\mathcal{N}_n|} \|y_n(u)\|^2$. -/
noncomputable def minimaxOuterObj {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : ℝ)
    (s : Optimization.CcAdmmIterate (Fin N) (DualVec F T)) (n : Fin N)
    (u : EVAdmmVar F T) : ℝ :=
  evOperationCost T (ev n) Δ price u.1.1 +
    (1 / (4 * c * (G.degree n : ℝ))) *
      ‖minimaxResidue F supplyOf T v0 pBase qBase vMin vMax G c s n u‖ ^ 2

theorem minimaxOuterObj_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : ℝ)
    (s : Optimization.CcAdmmIterate (Fin N) (DualVec F T)) (n : Fin N) :
    minimaxOuterObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c s n = fun u ↦
      evOperationCost T (ev n) Δ price u.1.1 +
        (1 / (4 * c * (G.degree n : ℝ))) *
          ‖minimaxResidue F supplyOf T v0 pBase qBase vMin vMax G c s n u‖ ^ 2 := by rfl

@[simp, grind =]
theorem minimaxOuterObj_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (c : ℝ)
    (s : Optimization.CcAdmmIterate (Fin N) (DualVec F T)) (n : Fin N)
    (u : EVAdmmVar F T) :
    minimaxOuterObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c s n u =
      evOperationCost T (ev n) Δ price u.1.1 +
        (1 / (4 * c * (G.degree n : ℝ))) *
          ‖minimaxResidue F supplyOf T v0 pBase qBase vMin vMax G c s n u‖ ^ 2 := by rfl

/-- Exact minimax reformulation of the Algorithm 1 primal update: there exists
`uStar ∈ admmLocalSet F T (ev n) Δ` minimizing `minimaxOuterObj` (repaired second-stage
problem), whose scaled residual `lamStar = (1 / (2 c |N_n|)) • minimaxResidue ... uStar`
satisfies `2 c |N_n| • lamStar = minimaxResidue ... uStar`, equals
`Optimization.ccAdmmPrimalUpdate`, and achieves strong minimax equality. -/
theorem exists_minimax_primalUpdate {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (c : ℝ) (s : Optimization.CcAdmmIterate (Fin N) (DualVec F T))
    (n : Fin N) (hc : 0 < c) (hdeg : 0 < G.degree n) (hreg : 0 ≤ (ev n).regCoeff)
    (hne : (evFeasibleSet T (ev n) Δ).Nonempty) :
    ∃ uStar ∈ admmLocalSet F T (ev n) Δ,
      let lamStar := (1 / (2 * c * (G.degree n : ℝ))) •
        minimaxResidue F supplyOf T v0 pBase qBase vMin vMax G c s n uStar
      (∀ u ∈ admmLocalSet F T (ev n) Δ,
        minimaxOuterObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c s n uStar ≤
          minimaxOuterObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c s n u) ∧
      (2 * c * (G.degree n : ℝ)) • lamStar =
        minimaxResidue F supplyOf T v0 pBase qBase vMin vMax G c s n uStar ∧
      lamStar = Optimization.ccAdmmPrimalUpdate G
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) c s n ∧
      Optimization.ccAdmmPrimalObj G
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) c s n lamStar =
        ((-minimaxOuterObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c s n uStar :
          ℝ) : EReal) := by
  let res : EVAdmmVar F T → DualVec F T :=
    minimaxResidue F supplyOf T v0 pBase qBase vMin vMax G c s n
  let obj : EVAdmmVar F T → ℝ :=
    minimaxOuterObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c s n
  let d : ℝ := G.degree n
  have hd_pos : 0 < d := Nat.cast_pos.mpr hdeg
  have h2cd_ne : 2 * c * d ≠ 0 := by positivity
  have h4cd_pos : 0 < 4 * c * d := by positivity
  have hcont_psi : Continuous (psiDualVec F supplyOf T n) := by
    simp only [psiDualVec_def]
    refine (PiLp.continuous_toLp 2 fun _ : VoltBoundIdx F T ↦ ℝ).comp (continuous_pi fun r ↦ ?_)
    simp only [psiOp_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
    refine ((continuous_finsetSum _ fun t _ ↦ continuous_const.mul
      ((continuous_apply t).comp (continuous_fst.comp continuous_fst))).add
      (continuous_finsetSum _ fun t _ ↦ continuous_const.mul
        ((continuous_apply t).comp (continuous_snd.comp continuous_fst)))).add
      ((continuous_apply r).comp continuous_snd)
  have hcont_res : Continuous res := by
    change Continuous (minimaxResidue F supplyOf T v0 pBase qBase vMin vMax G c s n)
    simp only [minimaxResidue_def]
    exact ((hcont_psi.sub continuous_const).sub continuous_const).add continuous_const
  have hcont_obj : Continuous obj := by
    change Continuous (minimaxOuterObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c s n)
    simp only [minimaxOuterObj_def]
    exact ((continuous_evOperationCost T (ev n) Δ price).comp
      (continuous_fst.comp continuous_fst)).add (continuous_const.mul (hcont_res.norm.pow 2))
  have hres_split : ∀ (pq : (Fin T → ℝ) × (Fin T → ℝ)) (sl : VoltBoundIdx F T → ℝ),
      res (pq, sl) = res (pq, 0) + WithLp.toLp 2 sl := fun pq sl ↦ by
    ext r
    simp only [res, minimaxResidue_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      psiDualVec_apply, psiOp_apply, Pi.add_apply, Pi.zero_apply, add_zero]
    ring
  have hres_comb : ∀ (u₁ u₂ : EVAdmmVar F T) (t : ℝ),
      res ((1 - t) • u₁ + t • u₂) =
        res u₁ + t • (psiDualVec F supplyOf T n u₂ - psiDualVec F supplyOf T n u₁) := by
    intro u₁ u₂ t
    simp only [res, minimaxResidue_apply, psiDualVec_def, map_add, map_smul, WithLp.toLp_add,
      WithLp.toLp_smul]
    module
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :
      ∃ uStar ∈ admmLocalSet F T (ev n) Δ, ∀ u ∈ admmLocalSet F T (ev n) Δ, obj uStar ≤ obj u := by
    obtain ⟨⟨p₀, q₀⟩, hpq₀⟩ := hne
    let u₀ : EVAdmmVar F T := ((p₀, q₀), 0)
    let M₀ : ℝ := obj u₀
    have hcompF := isCompact_evFeasibleSet T (ev n) Δ
    have hneF : (evFeasibleSet T (ev n) Δ).Nonempty := ⟨(p₀, q₀), hpq₀⟩
    obtain ⟨⟨pMin, qMin⟩, _, hpMin⟩ := hcompF.exists_isMinOn hneF
      ((continuous_evOperationCost T (ev n) Δ price).comp continuous_fst).continuousOn
    let C_cost : ℝ := evOperationCost T (ev n) Δ price pMin
    obtain ⟨⟨pRes, qRes⟩, _, hpRes⟩ := hcompF.exists_isMaxOn hneF
      (hcont_res.comp (continuous_id.prodMk continuous_const)).norm.continuousOn
    let B_res : ℝ := ‖res ((pRes, qRes), 0)‖
    let R : ℝ := max 0 (Real.sqrt (4 * c * d * max (M₀ - C_cost) 0) + B_res)
    let K : Set (EVAdmmVar F T) :=
      evFeasibleSet T (ev n) Δ ×ˢ Set.Icc (0 : VoltBoundIdx F T → ℝ) (fun _ ↦ R)
    have hu₀_K : u₀ ∈ K := ⟨hpq₀, fun _ ↦ le_rfl, fun _ ↦ le_max_left _ _⟩
    have hK_sub : K ⊆ admmLocalSet F T (ev n) Δ := fun ⟨pq, sl⟩ ⟨hpq, hsl⟩ ↦
      (mem_admmLocalSet_iff F T (ev n) Δ).mpr ⟨hpq, (mem_slackCone_iff F T).mpr hsl.1⟩
    obtain ⟨uStar, huStar_K, huStar_Kmin⟩ :=
      (hcompF.prod isCompact_Icc).exists_isMinOn ⟨u₀, hu₀_K⟩ hcont_obj.continuousOn
    refine ⟨uStar, hK_sub huStar_K, fun u hu ↦ ?_⟩
    rcases le_or_gt (obj u) M₀ with hle | hgt
    · refine huStar_Kmin ?_
      rcases u with ⟨pq, sl⟩
      obtain ⟨hpq, hsl⟩ := (mem_admmLocalSet_iff F T (ev n) Δ).mp hu
      have hsl_nn : ∀ r, 0 ≤ sl r := (mem_slackCone_iff F T).mp hsl
      have hC_le : C_cost ≤ evOperationCost T (ev n) Δ price pq.1 := hpMin hpq
      have hquad_le : (1 / (4 * c * d)) * ‖res (pq, sl)‖ ^ 2 ≤ M₀ - C_cost := by
        have hobj_eq : obj (pq, sl) =
            evOperationCost T (ev n) Δ price pq.1 + (1 / (4 * c * d)) * ‖res (pq, sl)‖ ^ 2 :=
          minimaxOuterObj_apply F supplyOf T ev Δ v0 pBase qBase vMin vMax price G c s n (pq, sl)
        linarith
      have hnorm_sq : ‖res (pq, sl)‖ ^ 2 ≤ 4 * c * d * max (M₀ - C_cost) 0 := by
        have hm := mul_le_mul_of_nonneg_left (hquad_le.trans (le_max_left _ 0)) h4cd_pos.le
        rwa [← mul_assoc, mul_one_div_cancel h4cd_pos.ne', one_mul] at hm
      have hnorm_res : ‖res (pq, sl)‖ ≤ Real.sqrt (4 * c * d * max (M₀ - C_cost) 0) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hnorm_sq
      have hnorm_sl : ‖WithLp.toLp 2 sl‖ ≤ R := by
        have heq : WithLp.toLp 2 sl = res (pq, sl) - res (pq, 0) := by rw [hres_split]; abel
        exact ((heq ▸ norm_sub_le (res (pq, sl)) (res (pq, 0))).trans
          (add_le_add hnorm_res (hpRes hpq))).trans (le_max_right _ _)
      refine ⟨hpq, hsl_nn, fun r ↦ ?_⟩
      have hle_r := (PiLp.norm_apply_le (WithLp.toLp 2 sl) r).trans hnorm_sl
      rwa [Real.norm_of_nonneg (hsl_nn r)] at hle_r
    · exact (huStar_Kmin hu₀_K).trans hgt.le
  let yStar : DualVec F T := res uStar
  let lamStar : DualVec F T := (1 / (2 * c * d)) • yStar
  have hlambda_sol : (2 * c * d) • lamStar = yStar := by
    dsimp only [lamStar]; rw [smul_smul, mul_one_div_cancel h2cd_ne, one_smul]
  have hfo : ∀ u ∈ admmLocalSet F T (ev n) Δ,
      0 ≤ evOperationCost T (ev n) Δ price u.1.1 - evOperationCost T (ev n) Δ price uStar.1.1 +
        ⟪lamStar, psiDualVec F supplyOf T n u - psiDualVec F supplyOf T n uStar⟫_ℝ := by
    intro u hu_mem
    let dPsi := psiDualVec F supplyOf T n u - psiDualVec F supplyOf T n uStar
    let A : ℝ := evOperationCost T (ev n) Δ price u.1.1 -
      evOperationCost T (ev n) Δ price uStar.1.1 + ⟪lamStar, dPsi⟫_ℝ
    let B : ℝ := (1 / (4 * c * d)) * ‖dPsi‖ ^ 2
    have hB_nn : 0 ≤ B := by positivity
    have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ A + t * B := fun t ht0 ht1 ↦ by
      have hle := huStar_min ((1 - t) • uStar + t • u)
        (convex_admmLocalSet F T (ev n) Δ huStar_mem hu_mem (sub_nonneg.mpr ht1) ht0.le (by ring))
      change obj uStar ≤ obj ((1 - t) • uStar + t • u) at hle
      simp only [obj, minimaxOuterObj_apply] at hle
      have hcost : evOperationCost T (ev n) Δ price (((1 - t) • uStar + t • u).1.1) ≤
          evOperationCost T (ev n) Δ price uStar.1.1 + t * (evOperationCost T (ev n) Δ price
            u.1.1 - evOperationCost T (ev n) Δ price uStar.1.1) := by
        have hc' := (convexOn_evOperationCost T (ev n) Δ price hreg).2 (Set.mem_univ uStar.1.1)
          (Set.mem_univ u.1.1) (sub_nonneg.mpr ht1) ht0.le (by ring)
        simp only [smul_eq_mul] at hc'
        change evOperationCost T (ev n) Δ price ((1 - t) • uStar.1.1 + t • u.1.1) ≤ _
        linarith
      have hres_sq : ‖res ((1 - t) • uStar + t • u)‖ ^ 2 =
          ‖yStar‖ ^ 2 + 2 * t * ⟪yStar, dPsi⟫_ℝ + t ^ 2 * ‖dPsi‖ ^ 2 := by
        rw [hres_comb, norm_add_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht0.le, mul_pow]
        change ‖yStar‖ ^ 2 + 2 * (t * ⟪yStar, dPsi⟫_ℝ) + t ^ 2 * ‖dPsi‖ ^ 2 = _
        ring
      have hinner_lam :
          (1 / (4 * c * d)) * (2 * t * ⟪yStar, dPsi⟫_ℝ) = t * ⟪lamStar, dPsi⟫_ℝ := by
        dsimp only [lamStar]; rw [real_inner_smul_left]; field_simp [hc.ne', hd_pos.ne']; norm_num
      have hdiff : 0 ≤ t * A + t ^ 2 * B := by
        dsimp only [A, B]
        change _ ≤ evOperationCost T (ev n) Δ price (((1 - t) • uStar + t • u).1.1) +
          (1 / (4 * c * d)) * ‖res ((1 - t) • uStar + t • u)‖ ^ 2 at hle
        rw [hres_sq] at hle
        change evOperationCost T (ev n) Δ price uStar.1.1 +
          (1 / (4 * c * d)) * ‖yStar‖ ^ 2 ≤ _ at hle
        linarith [hinner_lam, show (1 / (4 * c * d)) *
          (‖yStar‖ ^ 2 + 2 * t * ⟪yStar, dPsi⟫_ℝ + t ^ 2 * ‖dPsi‖ ^ 2) =
          (1 / (4 * c * d)) * ‖yStar‖ ^ 2 + (1 / (4 * c * d)) * (2 * t * ⟪yStar, dPsi⟫_ℝ) +
          t ^ 2 * ((1 / (4 * c * d)) * ‖dPsi‖ ^ 2) by ring]
      have hdiv := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr ht0).le
      rwa [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul,
        show t⁻¹ * (t ^ 2 * B) = t * B by
          rw [sq, ← mul_assoc, inv_mul_cancel_left₀ ht0.ne']] at hdiv
    by_contra hA; push Not at hA
    let t₀ : ℝ := min 1 (-A / (2 * (B + 1)))
    have ht₀_pos : 0 < t₀ := lt_min one_pos (div_pos (neg_pos.mpr hA) (by positivity))
    have ht₀_B : t₀ * B ≤ -A / 2 := by
      have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 (-A / (2 * (B + 1)))) hB_nn
      have h3 : (-A / (2 * (B + 1))) * B ≤ -A / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith [neg_pos.mpr hA]
      exact h2.trans h3
    linarith [hstep t₀ ht₀_pos (min_le_left _ _)]
  have hphi_star : dualPhi F supplyOf T ev Δ price n lamStar =
      ((-evOperationCost T (ev n) Δ price uStar.1.1 -
        ⟪lamStar, psiDualVec F supplyOf T n uStar⟫_ℝ : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_dualPhi_of_mem F supplyOf T ev Δ price n lamStar huStar_mem)
    rw [dualPhi_le_iff]; intro u hu; rw [EReal.coe_le_coe_iff]
    have hle := hfo u hu; rw [inner_sub_right] at hle; linarith
  let w : DualVec F T := voltSlackDualVec F T v0 pBase qBase vMin vMax
  let z₀ : DualVec F T := s.nu n - c • ∑ m ∈ G.neighborFinset n, (s.xHat n + s.xHat m)
  have hyStar_inner : ∀ lam : DualVec F T,
      -⟪lam, psiDualVec F supplyOf T n uStar⟫_ℝ + (1 / (N : ℝ)) * ⟪lam, w⟫_ℝ +
        ⟪lam, z₀⟫_ℝ = -⟪lam, yStar⟫_ℝ := fun lam ↦ by
    have hy : yStar = psiDualVec F supplyOf T n uStar - (1 / (N : ℝ)) • w - z₀ := by
      dsimp only [yStar, res, w, z₀]; rw [minimaxResidue_apply]; abel
    simp only [hy, z₀, inner_sub_right, real_inner_smul_right]; ring
  have hquad_lamStar : -⟪lamStar, yStar⟫_ℝ + c * d * ‖lamStar‖ ^ 2 =
      -(1 / (4 * c * d)) * ‖yStar‖ ^ 2 := by
    dsimp only [lamStar]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp [h2cd_ne, h4cd_pos.ne']; ring
  have hval : Optimization.ccAdmmPrimalObj G
      (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) c s n lamStar =
      ((-obj uStar : ℝ) : EReal) := by
    dsimp only [obj]
    rw [ccAdmmPrimalObj_dualNodeObj_eq, hphi_star, ← EReal.coe_add, minimaxOuterObj_apply]
    congr 1
    change -evOperationCost T (ev n) Δ price uStar.1.1 -
        ⟪lamStar, psiDualVec F supplyOf T n uStar⟫_ℝ +
        ((1 / (N : ℝ)) * ⟪lamStar, w⟫_ℝ + ⟪lamStar, z₀⟫_ℝ + c * d * ‖lamStar‖ ^ 2) =
      -(evOperationCost T (ev n) Δ price uStar.1.1 + (1 / (4 * c * d)) * ‖yStar‖ ^ 2)
    linarith [hyStar_inner lamStar, hquad_lamStar]
  have hmin_primal : lamStar = Optimization.ccAdmmPrimalUpdate G
      (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) c s n := by
    rw [← Optimization.isMin_ccAdmmPrimalObj_iff_eq_ccAdmmPrimalUpdate G
      (isProper_dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n hne)
      (convex_epigraph_dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n)
      (lowerSemicontinuous_dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n)
      hc hdeg lamStar]
    intro lam
    rw [hval, ccAdmmPrimalObj_dualNodeObj_eq]
    have hadd := add_le_add (le_dualPhi_of_mem F supplyOf T ev Δ price n lam huStar_mem)
      (le_refl (((1 / (N : ℝ)) * ⟪lam, w⟫_ℝ + ⟪lam, z₀⟫_ℝ + c * d * ‖lam‖ ^ 2 : ℝ) : EReal))
    refine le_trans ?_ hadd
    dsimp only [obj]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, minimaxOuterObj_apply]
    have hsq : 0 ≤ c * d * ‖lam - lamStar‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hsq
    have hcross : 2 * (c * d) * ⟪lam, lamStar⟫_ℝ = ⟪lam, yStar⟫_ℝ := by
      dsimp only [lamStar]; rw [real_inner_smul_right]; field_simp [h2cd_ne]
    have hlamStar_sq : c * d * ‖lamStar‖ ^ 2 = (1 / (4 * c * d)) * ‖yStar‖ ^ 2 := by
      dsimp only [lamStar]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      field_simp [h2cd_ne, h4cd_pos.ne']; ring
    change -(evOperationCost T (ev n) Δ price uStar.1.1 + (1 / (4 * c * d)) * ‖yStar‖ ^ 2) ≤
      -evOperationCost T (ev n) Δ price uStar.1.1 -
        ⟪lam, psiDualVec F supplyOf T n uStar⟫_ℝ +
        ((1 / (N : ℝ)) * ⟪lam, w⟫_ℝ + ⟪lam, z₀⟫_ℝ + c * d * ‖lam‖ ^ 2)
    linarith [hyStar_inner lam, hcross, hlamStar_sq, hsq]
  exact ⟨uStar, huStar_mem, huStar_min, hlambda_sol, hmin_primal, hval⟩

end MinimaxReformulation

end Papers.arxiv_2207_12664
