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

public import PaperLib.Optimization.FirstOrder.CensoredConsensusStep
public import Papers.arxiv_2207_12664.SlaterDuality

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Source Manuscript Errata

Formal counterexamples on genuine `RadialFeeder`, `EVCharger`, `SimpleGraph`, and `DualVec`
carriers witnessing four mathematical errata in compiled `arXiv:2207.12664v1`, proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `erratum_linDistFlow_sign_counterexample`: the single-period sensitivity formula with `-` signs
   contradicts `linDistFlowVoltage` when `D := -R Θ` and `E := -X Θ`.
2. `erratum_remark_nonempty_Fn_not_imply_p2Optimal`: nonemptiness of every local feasible set
   `evFeasibleSet` does not imply existence of a `(P2)` optimal solution when coupled nodal voltage
   bounds are unsatisfiable.
3. `erratum_ass1_ass2_not_imply_p3Optimal`: Assumption 1 (`G.Connected`) and Assumption 2 (existence
   of a `(P2)` optimal solution) do not imply existence of a `(P3)` optimal dual solution without
   Slater's strict feasibility condition.
4. `erratum_eq_lambda_sol2_cardinality_mismatch`: replacing the local neighbor degree `|N_n|` by the
   total customer count `|N|` in the inner-minimization quadratic penalty yields a strictly wrong
   primal minimizer and fails to recover the exact CC-ADMM dual update `ccAdmmPrimalUpdate`.
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2207_12664

/-! ### Shared single-phase lateral two-node feeder and disk-charger helpers -/

private def singlePhaseTwoNodeFeeder (z : ℂ) : RadialFeeder (Fin 2) where
  graph := ⊤
  isTree := ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  root := 0
  nodePhases i := if i = 0 then Finset.univ else {.a}
  edgePhases _ := {.a}
  impedance _ _ _ := z
  root_threePhase := by simp
  edgePhases_subset := by
    intro u v _
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv]

private def singlePhaseSupplyA (z : ℂ) : (singlePhaseTwoNodeFeeder z).SupplyPoint :=
  ⟨(1, .a), by change (1 : Fin 2) ≠ 0; decide, by simp [singlePhaseTwoNodeFeeder]⟩

private lemma singlePhaseSupplyPoint_eq (z : ℂ)
    (k : (singlePhaseTwoNodeFeeder z).SupplyPoint) : k = singlePhaseSupplyA z := by
  have h1 : k.1.1 = 1 := by
    have h0 : k.1.1 ≠ 0 := k.2.1; have hlt := k.1.1.isLt; omega
  have hφ : k.1.2 = .a := by
    have hmem := k.2.2; rw [h1] at hmem; simpa [singlePhaseTwoNodeFeeder] using hmem
  exact Subtype.ext (Prod.ext h1 hφ)

private lemma singlePhase_pathEdges_one (z : ℂ) :
    pathEdges (singlePhaseTwoNodeFeeder z) 1 = {s((0 : Fin 2), 1)} := by
  have hadj : (singlePhaseTwoNodeFeeder z).graph.Adj (singlePhaseTwoNodeFeeder z).root 1 := by
    change (⊤ : SimpleGraph (Fin 2)).Adj 0 1; rw [SimpleGraph.top_adj]; decide
  have hp : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by change (0 : Fin 2) ∉ SimpleGraph.Walk.nil.support; simp)
  rw [pathEdges_eq_of_isPath (singlePhaseTwoNodeFeeder z) hp]
  simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq]
  rfl

private lemma singlePhase_resistanceMat_self (z : ℂ) :
    resistanceMat (singlePhaseTwoNodeFeeder z) (singlePhaseSupplyA z) (singlePhaseSupplyA z) =
      2 * z.re := by
  rw [resistanceMat_self_phase (singlePhaseTwoNodeFeeder z) rfl]
  change 2 * (commonPathImpedance (singlePhaseTwoNodeFeeder z) 1 1 .a .a).re = 2 * z.re
  rw [commonPathImpedance_def, singlePhase_pathEdges_one]; simp [singlePhaseTwoNodeFeeder]

private lemma singlePhase_reactanceMat_self (z : ℂ) :
    reactanceMat (singlePhaseTwoNodeFeeder z) (singlePhaseSupplyA z) (singlePhaseSupplyA z) =
      2 * z.im := by
  rw [reactanceMat_self_phase (singlePhaseTwoNodeFeeder z) rfl]
  change 2 * (commonPathImpedance (singlePhaseTwoNodeFeeder z) 1 1 .a .a).im = 2 * z.im
  rw [commonPathImpedance_def, singlePhase_pathEdges_one]; simp [singlePhaseTwoNodeFeeder]

private abbrev rUpper (z : ℂ) : VoltBoundIdx (singlePhaseTwoNodeFeeder z) 1 :=
  (false, 0, singlePhaseSupplyA z)

private abbrev rLower (z : ℂ) : VoltBoundIdx (singlePhaseTwoNodeFeeder z) 1 :=
  (true, 0, singlePhaseSupplyA z)

private lemma singlePhase_voltBoundIdx_cases (z : ℂ)
    (r : VoltBoundIdx (singlePhaseTwoNodeFeeder z) 1) : r = rUpper z ∨ r = rLower z := by
  rcases r with ⟨b, t, k⟩
  have ht : t = 0 := Fin.eq_zero t
  have hk : k = singlePhaseSupplyA z := singlePhaseSupplyPoint_eq z k
  subst ht; subst hk
  cases b
  · left; rfl
  · right; rfl

private lemma singlePhase_voltBoundIdx_sum {α : Type*} [AddCommMonoid α] (z : ℂ)
    (g : VoltBoundIdx (singlePhaseTwoNodeFeeder z) 1 → α) :
    ∑ r : VoltBoundIdx (singlePhaseTwoNodeFeeder z) 1, g r = g (rUpper z) + g (rLower z) := by
  have huniv :
      (Finset.univ : Finset (VoltBoundIdx (singlePhaseTwoNodeFeeder z) 1)) =
        {rUpper z, rLower z} := by
    ext r; simp [singlePhase_voltBoundIdx_cases z r]
  rw [huniv, Finset.sum_pair (fun h ↦ Bool.false_ne_true (congrArg Prod.fst h))]

private lemma singlePhase_inner (z : ℂ) (x y : DualVec (singlePhaseTwoNodeFeeder z) 1) :
    ⟪x, y⟫_ℝ = x.ofLp (rUpper z) * y.ofLp (rUpper z) + x.ofLp (rLower z) * y.ofLp (rLower z) := by
  rw [PiLp.inner_apply, singlePhase_voltBoundIdx_sum]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma singlePhase_norm_sq (z : ℂ) (x : DualVec (singlePhaseTwoNodeFeeder z) 1) :
    ‖x‖ ^ 2 = x.ofLp (rUpper z) ^ 2 + x.ofLp (rLower z) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, singlePhase_inner]; ring

private lemma singlePhase_gamma_mulVec (z : ℂ) {N : ℕ} (n : Fin N) (p : Fin 1 → ℝ) :
    (gammaMat (singlePhaseTwoNodeFeeder z) (fun _ : Fin N ↦ singlePhaseSupplyA z) 1 n *ᵥ p)
        (rUpper z) = -(2 * z.re) * p 0 ∧
      (gammaMat (singlePhaseTwoNodeFeeder z) (fun _ : Fin N ↦ singlePhaseSupplyA z) 1 n *ᵥ p)
        (rLower z) = (2 * z.re) * p 0 := by
  constructor <;> simp [Matrix.mulVec, dotProduct, sensitivityD_apply,
    singlePhase_resistanceMat_self]

private lemma singlePhase_xi_mulVec (z : ℂ) {N : ℕ} (n : Fin N) (q : Fin 1 → ℝ) :
    (xiMat (singlePhaseTwoNodeFeeder z) (fun _ : Fin N ↦ singlePhaseSupplyA z) 1 n *ᵥ q)
        (rUpper z) = -(2 * z.im) * q 0 ∧
      (xiMat (singlePhaseTwoNodeFeeder z) (fun _ : Fin N ↦ singlePhaseSupplyA z) 1 n *ᵥ q)
        (rLower z) = (2 * z.im) * q 0 := by
  constructor <;> simp [Matrix.mulVec, dotProduct, sensitivityE_apply,
    singlePhase_reactanceMat_self]

private lemma singlePhase_voltSlackRhs_zeroBase (z : ℂ) (v0 vMinVal vMaxVal : ℝ) :
    voltSlackRhs (singlePhaseTwoNodeFeeder z) 1 v0 0 0 (fun _ ↦ vMinVal) (fun _ ↦ vMaxVal)
        (rUpper z) = vMaxVal - v0 ∧
      voltSlackRhs (singlePhaseTwoNodeFeeder z) 1 v0 0 0 (fun _ ↦ vMinVal) (fun _ ↦ vMaxVal)
        (rLower z) = -vMinVal + v0 := by
  constructor <;> simp [voltSlackRhs_apply, baselineVoltage_apply]

private def diskCharger (R κ : ℝ) : EVCharger where
  arrivalIdx := 0
  departureIdx := 1
  batteryCap := 2 * R
  inverterCap := R
  socInit := R
  socTarget := 0
  socMin := 0
  socMax := 2 * R
  rateMin := -R
  rateMax := R
  regCoeff := κ

private lemma mem_evFeasibleSet_diskCharger {R κ : ℝ} (hR : 0 ≤ R) {p q : Fin 1 → ℝ} :
    (p, q) ∈ evFeasibleSet 1 (diskCharger R κ) 1 ↔ p 0 ^ 2 + q 0 ^ 2 ≤ R ^ 2 := by
  rw [mem_evFeasibleSet_iff_constraints (by norm_num)]
  constructor
  · intro h; simpa [diskCharger] using (isInverterCapBounded_iff _ _ _).mp h.2.2.2.2 0
  · intro hsq
    have hp_abs : -R ≤ p 0 ∧ p 0 ≤ R := by
      constructor <;> nlinarith [sq_nonneg (q 0)]
    refine ⟨(isPowerBounded_iff _ _).mpr fun t ↦ ?_,
      (isSocBounded_iff _ _ _).mpr fun t ↦ ?_,
      (isDemandSatisfied_iff _ _ _).mpr ?_, ?_,
      (isInverterCapBounded_iff _ _ _).mpr fun t ↦ ?_⟩
    · rw [Fin.eq_zero t]; simpa [diskCharger] using hp_abs
    · rw [Fin.eq_zero t]
      have hfilt : (Finset.univ.filter fun j : Fin 1 ↦ j ≤ 0) = {0} := by
        ext j; simp [Fin.eq_zero j]
      simp only [diskCharger, socAt_apply, hfilt, Finset.sum_singleton, one_mul]
      constructor <;> linarith
    · simp only [diskCharger, Fin.sum_univ_one]; linarith
    · rw [isAvailableAligned_iff]
      intro t ht
      have h0 : t.val = 0 := by omega
      simp only [diskCharger, h0] at ht
      omega
    · rw [Fin.eq_zero t]; simpa [diskCharger] using hsq

/-! ### Erratum 1: Sign error in the sensitivity-matrix LinDistFlow equation -/

/-- Counterexample to the single-period sensitivity formula written with minus signs:
on the canonical two-node three-phase radial feeder with unit resistance, `D := -R Θ`, and
`E := -X Θ`, the true LinDistFlow voltage `linDistFlowVoltage` equals `\tilde{V} + D P + E Q`
and strictly differs from `\tilde{V} - D P - E Q`. -/
theorem erratum_linDistFlow_sign_counterexample :
    ∃ (F : RadialFeeder (Fin 2)) (supplyOf : Fin 1 → F.SupplyPoint) (v0 : ℝ)
      (pBase qBase : F.SupplyPoint → ℝ) (pEV qEV : Fin 1 → ℝ),
      0 < v0 ∧
      linDistFlowVoltage F supplyOf v0 pBase qBase pEV qEV ≠
        baselineVoltage F v0 pBase qBase -
          sensitivityD F supplyOf *ᵥ pEV - sensitivityE F supplyOf *ᵥ qEV := by
  refine ⟨twoNodeFeeder (1 : ℂ), fun _ ↦ twoNodeFeederSupplyA 1, 1, 0, 0, fun _ ↦ 1, 0,
    by norm_num, ?_⟩
  intro heq
  have hk := congrFun heq (twoNodeFeederSupplyA 1)
  rw [linDistFlowVoltage_eq_add_sensitivity] at hk
  simp only [Pi.add_apply, Pi.sub_apply, baselineVoltage_apply, Matrix.mulVec_zero, Pi.zero_apply,
    sub_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_one, sensitivityD_apply,
    twoNodeFeeder_resistanceMat_self_phase 1 _ _ rfl, Complex.one_re] at hk
  norm_num at hk

/-! ### Erratum 2: Nonempty local feasible sets do not guarantee `(P2)` optimality -/

private def erratum2Charger : EVCharger where
  arrivalIdx := 0
  departureIdx := 1
  batteryCap := 1
  inverterCap := 1
  socInit := 0
  socTarget := 0
  socMin := 0
  socMax := 1
  rateMin := 0
  rateMax := 1
  regCoeff := 1

/-- Counterexample to the remark claiming that nonemptiness of every local EV feasible set
`evFeasibleSet` suffices for existence of an optimal solution to `(P2)`: even with `0 < Δ`,
`0 < v0`, `vMin < vMax`, `0 < price`, and `0 < regCoeff`, incompatible nodal voltage limits make
`(P2)` infeasible while every local set `evFeasibleSet` is nonempty. -/
theorem erratum_remark_nonempty_Fn_not_imply_p2Optimal :
    ∃ (F : RadialFeeder (Fin 2)) (supplyOf : Fin 1 → F.SupplyPoint) (ev : Fin 1 → EVCharger)
      (Δ v0 : ℝ) (pBase qBase : Fin 1 → F.SupplyPoint → ℝ)
      (vMin vMax : F.SupplyPoint → ℝ) (price : Fin 1 → ℝ),
      0 < Δ ∧ 0 < v0 ∧ (∀ k, vMin k < vMax k) ∧ (∀ t, 0 < price t) ∧
      (∀ n, 0 < (ev n).regCoeff) ∧
      (∀ n, (evFeasibleSet 1 (ev n) Δ).Nonempty) ∧
      ¬ ∃ uStar, IsP2Optimal F supplyOf 1 ev Δ v0 pBase qBase vMin vMax price uStar := by
  let F := twoNodeFeeder (1 : ℂ)
  let supplyOf : Fin 1 → F.SupplyPoint := fun _ ↦ twoNodeFeederSupplyA 1
  let ev : Fin 1 → EVCharger := fun _ ↦ erratum2Charger
  refine ⟨F, supplyOf, ev, 1, 1, 0, 0, fun _ ↦ 10, fun _ ↦ 11, fun _ ↦ 1,
    by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by
      change (0 : ℝ) < 1; norm_num, ?_, ?_⟩
  · intro n
    refine ⟨(0, 0), (mem_evFeasibleSet_iff_constraints (by norm_num)).mpr ?_⟩
    refine ⟨(isPowerBounded_iff _ _).mpr fun t ↦ by simp [ev, erratum2Charger],
      (isSocBounded_iff _ _ _).mpr fun t ↦ by simp [ev, erratum2Charger, socAt_apply],
      (isDemandSatisfied_iff _ _ _).mpr (by simp [ev, erratum2Charger]), ?_,
      (isInverterCapBounded_iff _ _ _).mpr fun t ↦ by simp [ev, erratum2Charger]⟩
    rw [isAvailableAligned_iff]
    intro t ht
    have h0 : t.val = 0 := by omega
    simp only [ev, erratum2Charger, h0] at ht
    omega
  · rintro ⟨uStar, huStar⟩
    have hp2feas := ((isP2Optimal_iff F supplyOf 1 ev 1 1 0 0 (fun _ ↦ 10) (fun _ ↦ 11)
      (fun _ ↦ 1) uStar).mp huStar).1
    have hp1 := p1Feasible_of_p2Feasible F supplyOf 1 ev 1 1 0 0 (fun _ ↦ 10) (fun _ ↦ 11) hp2feas
    rw [isP1Feasible_iff_voltageBounded] at hp1
    have hmem := (mem_evFeasibleSet_iff_constraints (by norm_num)).mp (hp1.1 0)
    have hp0 : 0 ≤ (uStar 0).1.1 0 := ((isPowerBounded_iff _ _).mp hmem.1 0).1
    have hvmin := (hp1.2 0 (twoNodeFeederSupplyA 1)).1
    have hvolt : concatVoltage F supplyOf 1 1 0 0
        (fun n ↦ (uStar n).1.1) (fun n ↦ (uStar n).1.2) (0, twoNodeFeederSupplyA 1) =
        1 - 2 * (uStar 0).1.1 0 := by
      rw [concatVoltage_def]
      change linDistFlowVoltage F supplyOf 1 0 0 (fun n ↦ (uStar n).1.1 0)
        (fun n ↦ (uStar n).1.2 0) (twoNodeFeederSupplyA 1) = 1 - 2 * (uStar 0).1.1 0
      rw [linDistFlowVoltage_eq_add_sensitivity]
      simp only [Pi.add_apply, baselineVoltage_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, mul_zero, Finset.sum_const_zero, sub_zero, sensitivityD_apply,
        sensitivityE_apply, F, supplyOf, twoNodeFeeder_resistanceMat_self_phase 1 _ _ rfl,
        twoNodeFeeder_reactanceMat_self_phase 1 _ _ rfl, Complex.one_re, Complex.one_im]
      ring
    linarith

/-! ### Erratum 3: Assumptions 1 and 2 alone do not imply dual `(P3)` optimality -/

private def erratum3Z : ℂ := Complex.I * (1 / 2 : ℂ)

private lemma erratum3Z_re : erratum3Z.re = 0 := by simp [erratum3Z]
private lemma erratum3Z_im : erratum3Z.im = 1 / 2 := by simp [erratum3Z]

private lemma erratum3_dualNodeObj_term
    (n : Fin 2) (lam : DualVec (singlePhaseTwoNodeFeeder erratum3Z) 1)
    (u : EVAdmmVar (singlePhaseTwoNodeFeeder erratum3Z) 1) :
    -evOperationCost 1 (diskCharger 1 (1 / 10000)) 1 (fun _ ↦ 1) u.1.1 -
      ⟪lam, psiDualVec (singlePhaseTwoNodeFeeder erratum3Z)
        (fun _ : Fin 2 ↦ singlePhaseSupplyA erratum3Z) 1 n u⟫_ℝ +
      (1 / (2 : ℝ)) * ⟪lam, voltSlackDualVec (singlePhaseTwoNodeFeeder erratum3Z) 1 10 0 0
        (fun _ ↦ 0) (fun _ ↦ 8)⟫_ℝ =
      -u.1.1 0 - (1 / 10000) * u.1.1 0 ^ 2 +
        (lam.ofLp (rUpper erratum3Z) - lam.ofLp (rLower erratum3Z)) * (u.1.2 0 - 1) +
        4 * lam.ofLp (rLower erratum3Z) -
        lam.ofLp (rUpper erratum3Z) * u.2 (rUpper erratum3Z) -
        lam.ofLp (rLower erratum3Z) * u.2 (rLower erratum3Z) := by
  have hg := singlePhase_gamma_mulVec erratum3Z (N := 2) n u.1.1
  have hx := singlePhase_xi_mulVec erratum3Z (N := 2) n u.1.2
  have hw := singlePhase_voltSlackRhs_zeroBase erratum3Z 10 0 8
  rw [erratum3Z_re] at hg; rw [erratum3Z_im] at hx
  rw [evOperationCost_apply, singlePhase_inner, singlePhase_inner]
  simp only [dotProduct, Fin.sum_univ_one, diskCharger, psiDualVec_apply, psiOp_apply,
    Pi.add_apply, voltSlackDualVec_apply, hg.1, hg.2, hx.1, hx.2, hw.1, hw.2]
  ring

private lemma erratum3_dualNodeObj_pos_of_nonneg
    (lam : DualVec (singlePhaseTwoNodeFeeder erratum3Z) 1)
    (hU : 0 ≤ lam.ofLp (rUpper erratum3Z)) (hL : 0 ≤ lam.ofLp (rLower erratum3Z)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : Fin 2,
      ((δ : ℝ) : EReal) ≤
        dualNodeObj (singlePhaseTwoNodeFeeder erratum3Z)
          (fun _ : Fin 2 ↦ singlePhaseSupplyA erratum3Z) 1
          (fun _ ↦ diskCharger 1 (1 / 10000)) 1 10 0 0 (fun _ ↦ 0) (fun _ ↦ 8)
          (fun _ ↦ 1) n lam := by
  set a : ℝ := lam.ofLp (rUpper erratum3Z)
  set b : ℝ := lam.ofLp (rLower erratum3Z)
  by_cases hab : a < b
  · refine ⟨(b - a) + 4 * b, by linarith, fun n ↦ ?_⟩
    let u : EVAdmmVar (singlePhaseTwoNodeFeeder erratum3Z) 1 := ((0, 0), 0)
    have hu : u ∈ admmLocalSet (singlePhaseTwoNodeFeeder erratum3Z) 1
        (diskCharger 1 (1 / 10000)) 1 := by
      rw [mem_admmLocalSet_iff, mem_evFeasibleSet_diskCharger (by norm_num), mem_slackCone_iff]
      exact ⟨by simp, fun _ ↦ le_rfl⟩
    rw [dualNodeObj_apply, Nat.cast_ofNat]
    have hle := add_le_add
      (le_dualPhi_of_mem (singlePhaseTwoNodeFeeder erratum3Z)
        (fun _ : Fin 2 ↦ singlePhaseSupplyA erratum3Z) 1 (fun _ ↦ diskCharger 1 (1 / 10000))
        1 (fun _ ↦ 1) n lam hu)
      (le_refl (((1 / (2 : ℝ)) * ⟪lam, voltSlackDualVec (singlePhaseTwoNodeFeeder erratum3Z)
        1 10 0 0 (fun _ ↦ 0) (fun _ ↦ 8)⟫_ℝ : ℝ) : EReal))
    rw [← EReal.coe_add, erratum3_dualNodeObj_term] at hle
    have heq : -u.1.1 0 - (1 / 10000) * u.1.1 0 ^ 2 +
        (a - b) * (u.1.2 0 - 1) + 4 * b - a * u.2 (rUpper erratum3Z) -
        b * u.2 (rLower erratum3Z) = (b - a) + 4 * b := by
      simp only [u, Pi.zero_apply]; ring
    simpa only [a, b, heq] using hle
  · push Not at hab
    let c : ℝ := a - b
    have hc : 0 ≤ c := by dsimp only [c]; linarith
    let d : ℝ := (1 / 10000 : ℝ) + c + 1
    have hd : 0 < d := by dsimp only [d]; positivity
    let ε : ℝ := min (1 / 2) (1 / (2 * d))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_d : ε ≤ 1 / (2 * d) := min_le_right _ _
    have h1sub : 0 ≤ 1 - ε ^ 2 := by nlinarith
    let p : Fin 1 → ℝ := fun _ ↦ -ε
    let q : Fin 1 → ℝ := fun _ ↦ Real.sqrt (1 - ε ^ 2)
    let u : EVAdmmVar (singlePhaseTwoNodeFeeder erratum3Z) 1 := ((p, q), 0)
    have hu : u ∈ admmLocalSet (singlePhaseTwoNodeFeeder erratum3Z) 1
        (diskCharger 1 (1 / 10000)) 1 := by
      rw [mem_admmLocalSet_iff, mem_evFeasibleSet_diskCharger (by norm_num), mem_slackCone_iff]
      exact ⟨by simp only [p, q, neg_sq, Real.sq_sqrt h1sub]; linarith, fun _ ↦ le_rfl⟩
    have hsqrt_ge : 1 - ε ^ 2 ≤ Real.sqrt (1 - ε ^ 2) := by
      calc
        1 - ε ^ 2 = Real.sqrt ((1 - ε ^ 2) ^ 2) := (Real.sqrt_sq h1sub).symm
        _ ≤ Real.sqrt (1 - ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hprod : ((1 / 10000 : ℝ) + c) * ε ≤ 1 / 2 := by
      have hcd : (1 / 10000 : ℝ) + c ≤ d := by dsimp only [d]; linarith
      have h1 : ((1 / 10000 : ℝ) + c) * ε ≤ d * (1 / (2 * d)) := by nlinarith
      have h2 : d * (1 / (2 * d)) = 1 / 2 := by field_simp [hd.ne']
      linarith
    refine ⟨ε / 2, by linarith, fun n ↦ ?_⟩
    rw [dualNodeObj_apply, Nat.cast_ofNat]
    have hle := add_le_add
      (le_dualPhi_of_mem (singlePhaseTwoNodeFeeder erratum3Z)
        (fun _ : Fin 2 ↦ singlePhaseSupplyA erratum3Z) 1 (fun _ ↦ diskCharger 1 (1 / 10000))
        1 (fun _ ↦ 1) n lam hu)
      (le_refl (((1 / (2 : ℝ)) * ⟪lam, voltSlackDualVec (singlePhaseTwoNodeFeeder erratum3Z)
        1 10 0 0 (fun _ ↦ 0) (fun _ ↦ 8)⟫_ℝ : ℝ) : EReal))
    rw [← EReal.coe_add, erratum3_dualNodeObj_term] at hle
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hle
    have hval : -u.1.1 0 - (1 / 10000) * u.1.1 0 ^ 2 +
        (a - b) * (u.1.2 0 - 1) + 4 * b - a * u.2 (rUpper erratum3Z) -
        b * u.2 (rLower erratum3Z) =
        ε - (1 / 10000) * ε ^ 2 + c * (Real.sqrt (1 - ε ^ 2) - 1) + 4 * b := by
      simp only [u, p, q, c, Pi.zero_apply]; ring
    rw [hval]
    have hqterm : -c * ε ^ 2 ≤ c * (Real.sqrt (1 - ε ^ 2) - 1) := by nlinarith
    nlinarith

private lemma erratum3_dualNodeObj_upper (M : ℝ) (hM : 0 < M) (n : Fin 2) :
    dualNodeObj (singlePhaseTwoNodeFeeder erratum3Z)
      (fun _ : Fin 2 ↦ singlePhaseSupplyA erratum3Z) 1 (fun _ ↦ diskCharger 1 (1 / 10000))
      1 10 0 0 (fun _ ↦ 0) (fun _ ↦ 8) (fun _ ↦ 1) n
      (WithLp.toLp 2 fun r ↦ if r.1 then 0 else M) ≤ ((1 / (2 * M) : ℝ) : EReal) := by
  let lam : DualVec (singlePhaseTwoNodeFeeder erratum3Z) 1 :=
    WithLp.toLp 2 fun r ↦ if r.1 then 0 else M
  have hlamU : lam.ofLp (rUpper erratum3Z) = M := by simp [lam]
  have hlamL : lam.ofLp (rLower erratum3Z) = 0 := by simp [lam]
  rw [dualNodeObj_apply, Nat.cast_ofNat]
  have hlin : (1 / (2 : ℝ)) * ⟪lam, voltSlackDualVec (singlePhaseTwoNodeFeeder erratum3Z) 1 10 0 0
      (fun _ ↦ 0) (fun _ ↦ 8)⟫_ℝ = -M := by
    have hw := singlePhase_voltSlackRhs_zeroBase erratum3Z 10 0 8
    rw [singlePhase_inner]; simp only [voltSlackDualVec_apply, hlamU, hlamL, hw.1, hw.2]; ring
  change dualPhi (singlePhaseTwoNodeFeeder erratum3Z)
    (fun _ : Fin 2 ↦ singlePhaseSupplyA erratum3Z) 1 (fun _ ↦ diskCharger 1 (1 / 10000))
    1 (fun _ ↦ 1) n lam +
    (((1 / (2 : ℝ)) * ⟪lam, voltSlackDualVec (singlePhaseTwoNodeFeeder erratum3Z) 1 10 0 0
      (fun _ ↦ 0) (fun _ ↦ 8)⟫_ℝ : ℝ) : EReal) ≤ ((1 / (2 * M) : ℝ) : EReal)
  rw [hlin]
  have hphi : dualPhi (singlePhaseTwoNodeFeeder erratum3Z)
      (fun _ : Fin 2 ↦ singlePhaseSupplyA erratum3Z) 1 (fun _ ↦ diskCharger 1 (1 / 10000))
      1 (fun _ ↦ 1) n lam ≤ ((M + 1 / (2 * M) : ℝ) : EReal) := by
    rw [dualPhi_le_iff]
    intro u hu
    rw [mem_admmLocalSet_iff, mem_evFeasibleSet_diskCharger (by norm_num), mem_slackCone_iff] at hu
    rw [EReal.coe_le_coe_iff]
    have hterm := erratum3_dualNodeObj_term n lam u
    rw [hlin, hlamU, hlamL] at hterm
    have hcs : (-u.1.1 0 + M * u.1.2 0) ^ 2 ≤ (M + 1 / (2 * M)) ^ 2 := by
      have h1 : (-u.1.1 0 + M * u.1.2 0) ^ 2 + (M * u.1.1 0 + u.1.2 0) ^ 2 =
          (1 + M ^ 2) * (u.1.1 0 ^ 2 + u.1.2 0 ^ 2) := by ring
      have h2 : (1 + M ^ 2) * (u.1.1 0 ^ 2 + u.1.2 0 ^ 2) ≤ 1 + M ^ 2 := by nlinarith [hu.1]
      have h3 : (M + 1 / (2 * M)) ^ 2 = M ^ 2 + 1 + 1 / (4 * M ^ 2) := by
        field_simp [hM.ne']; ring
      have h4 : 0 ≤ 1 / (4 * M ^ 2) := by positivity
      nlinarith [sq_nonneg (M * u.1.1 0 + u.1.2 0)]
    have hlin_cs : -u.1.1 0 + M * u.1.2 0 ≤ M + 1 / (2 * M) := by
      have hpos : 0 < M + 1 / (2 * M) := by positivity
      nlinarith
    have hsU : 0 ≤ u.2 (rUpper erratum3Z) := hu.2 (rUpper erratum3Z)
    nlinarith [sq_nonneg (u.1.1 0)]
  calc
    dualPhi (singlePhaseTwoNodeFeeder erratum3Z) (fun _ : Fin 2 ↦ singlePhaseSupplyA erratum3Z) 1
        (fun _ ↦ diskCharger 1 (1 / 10000)) 1 (fun _ ↦ 1) n lam + ((-M : ℝ) : EReal)
      ≤ ((M + 1 / (2 * M) : ℝ) : EReal) + ((-M : ℝ) : EReal) := add_le_add hphi le_rfl
    _ = ((1 / (2 * M) : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring

/-- Counterexample showing that Assumption 1 (`G.Connected`) and Assumption 2 (existence of an
optimal solution to `(P2)`) do not suffice for existence of an optimal dual solution to `(P3)`
when Slater's strict voltage-feasibility condition fails: on a single-phase lateral two-node
feeder with two EV chargers over `K_2`, `(P2)` has a unique optimal solution, yet `(P3)` has no
minimizer because the dual objective is strictly positive everywhere while its infimum is `0`. -/
theorem erratum_ass1_ass2_not_imply_p3Optimal :
    ∃ (F : RadialFeeder (Fin 2)) (supplyOf : Fin 2 → F.SupplyPoint) (ev : Fin 2 → EVCharger)
      (Δ v0 : ℝ) (pBase qBase : Fin 1 → F.SupplyPoint → ℝ)
      (vMin vMax : F.SupplyPoint → ℝ) (price : Fin 1 → ℝ) (G : SimpleGraph (Fin 2)),
      G.Connected ∧ 2 ≤ Fintype.card (Fin 2) ∧
      0 < Δ ∧ 0 < v0 ∧ (∀ k, vMin k < vMax k) ∧ (∀ t, 0 < price t) ∧
      (∀ n, 0 < (ev n).regCoeff) ∧
      (∀ n, (evFeasibleSet 1 (ev n) Δ).Nonempty) ∧
      (∃ uStar, IsP2Optimal F supplyOf 1 ev Δ v0 pBase qBase vMin vMax price uStar) ∧
      ¬ ∃ lamStar betaStar,
        IsP3Optimal F supplyOf 1 ev Δ v0 pBase qBase vMin vMax price G lamStar betaStar := by
  let F := singlePhaseTwoNodeFeeder erratum3Z
  let supplyOf : Fin 2 → F.SupplyPoint := fun _ ↦ singlePhaseSupplyA erratum3Z
  let ev : Fin 2 → EVCharger := fun _ ↦ diskCharger 1 (1 / 10000)
  let vMin : F.SupplyPoint → ℝ := fun _ ↦ 0
  let vMax : F.SupplyPoint → ℝ := fun _ ↦ 8
  let price : Fin 1 → ℝ := fun _ ↦ 1
  let G : SimpleGraph (Fin 2) := ⊤
  have hne : ∀ n : Fin 2, (evFeasibleSet 1 (ev n) 1).Nonempty := fun _ ↦
    ⟨(0, 0), (mem_evFeasibleSet_diskCharger (by norm_num)).mpr (by norm_num)⟩
  refine ⟨F, supplyOf, ev, 1, 10, 0, 0, vMin, vMax, price, G,
    SimpleGraph.connected_top, by simp, by norm_num, by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by change (0 : ℝ) < 1 / 10000; norm_num, hne, ?_, ?_⟩
  · let pStar : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
    let qStar : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    have hp1Opt : IsP1Optimal F supplyOf 1 ev 1 10 0 0 vMin vMax price pStar qStar := by
      rw [isP1Optimal_iff]
      refine ⟨?_, ?_⟩
      · rw [isP1Feasible_iff]
        refine ⟨fun _ ↦ (mem_evFeasibleSet_diskCharger (by norm_num)).mpr (by simp [pStar, qStar]),
          fun r ↦ ?_⟩
        have hw := singlePhase_voltSlackRhs_zeroBase erratum3Z 10 0 8
        rcases singlePhase_voltBoundIdx_cases erratum3Z r with rfl | rfl
        · simp only [Finset.sum_apply, Pi.add_apply, Fin.sum_univ_two, F, supplyOf, vMin, vMax,
            (singlePhase_gamma_mulVec erratum3Z _ _).1, (singlePhase_xi_mulVec erratum3Z _ _).1,
            erratum3Z_re, erratum3Z_im, hw.1, pStar, qStar]
          norm_num
        · simp only [Finset.sum_apply, Pi.add_apply, Fin.sum_univ_two, F, supplyOf, vMin, vMax,
            (singlePhase_gamma_mulVec erratum3Z _ _).2, (singlePhase_xi_mulVec erratum3Z _ _).2,
            erratum3Z_re, erratum3Z_im, hw.2, pStar, qStar]
          norm_num
      · intro p q hfeas
        rw [isP1Feasible_iff] at hfeas
        have h0 : p 0 0 ^ 2 + q 0 0 ^ 2 ≤ 1 ^ 2 :=
          (mem_evFeasibleSet_diskCharger (by norm_num)).mp (hfeas.1 0)
        have h1 : p 1 0 ^ 2 + q 1 0 ^ 2 ≤ 1 ^ 2 :=
          (mem_evFeasibleSet_diskCharger (by norm_num)).mp (hfeas.1 1)
        have hU := hfeas.2 (rUpper erratum3Z)
        have hw := singlePhase_voltSlackRhs_zeroBase erratum3Z 10 0 8
        simp only [Finset.sum_apply, Pi.add_apply, Fin.sum_univ_two, F, supplyOf, vMin, vMax,
          (singlePhase_gamma_mulVec erratum3Z _ _).1, (singlePhase_xi_mulVec erratum3Z _ _).1,
          erratum3Z_re, erratum3Z_im, hw.1] at hU
        have hq0_le : q 0 0 ≤ 1 := by nlinarith [sq_nonneg (p 0 0), sq_nonneg (q 0 0 - 1)]
        have hq1_le : q 1 0 ≤ 1 := by nlinarith [sq_nonneg (p 1 0), sq_nonneg (q 1 0 - 1)]
        have hp0 : p 0 0 = 0 := by nlinarith
        have hp1 : p 1 0 = 0 := by nlinarith
        simp [p1Objective_apply, Fin.sum_univ_two, evOperationCost_apply, dotProduct,
          pStar, hp0, hp1]
    obtain ⟨uStar, huStar, _⟩ :=
      exists_p2Optimal_of_p1Optimal F supplyOf 1 ev 1 10 0 0 vMin vMax price hp1Opt
    exact ⟨uStar, huStar⟩
  · rintro ⟨lamStar, betaStar, hopt⟩
    obtain ⟨lam, _, hmin⟩ :=
      (isP3Optimal_iff_isConsensusMin F supplyOf 1 ev 1 10 0 0 vMin vMax price
        (G := G) SimpleGraph.connected_top lamStar).mp ⟨betaStar, hopt⟩
    rw [Optimization.isConsensusMin_iff] at hmin
    by_cases hneg : lam.ofLp (rUpper erratum3Z) < 0 ∨ lam.ofLp (rLower erratum3Z) < 0
    · have hphi_top : dualPhi F supplyOf 1 ev 1 price 0 lam = ⊤ := by
        rcases hneg with hU | hL
        · exact dualPhi_eq_top_of_neg_coord F supplyOf 1 ev 1 price 0 (hne 0) hU
        · exact dualPhi_eq_top_of_neg_coord F supplyOf 1 ev 1 price 0 (hne 0) hL
      have hf0_top : dualNodeObj F supplyOf 1 ev 1 10 0 0 vMin vMax price 0 lam = ⊤ := by
        rw [dualNodeObj_apply, hphi_top, EReal.top_add_coe]
      have hf1_ne_bot := dualNodeObj_ne_bot F supplyOf 1 ev 1 10 0 0 vMin vMax price 1 (hne 1) lam
      let lam1 : DualVec F 1 := WithLp.toLp 2 fun r ↦ if r.1 then 0 else 1
      have hle := hmin lam1
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hf0_top, EReal.top_add_of_ne_bot hf1_ne_bot] at hle
      have hbound :
          dualNodeObj F supplyOf 1 ev 1 10 0 0 vMin vMax price 0 lam1 +
            dualNodeObj F supplyOf 1 ev 1 10 0 0 vMin vMax price 1 lam1 ≤ ((1 : ℝ) : EReal) :=
        calc
          _ ≤ ((1 / (2 * 1) : ℝ) : EReal) + ((1 / (2 * 1) : ℝ) : EReal) :=
              add_le_add (erratum3_dualNodeObj_upper 1 (by norm_num) 0)
                (erratum3_dualNodeObj_upper 1 (by norm_num) 1)
          _ = ((1 : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; norm_num
      exact not_le_of_gt (EReal.coe_lt_top (1 : ℝ)) (le_trans hle hbound)
    · push Not at hneg
      obtain ⟨δ, hδ_pos, hδ_le⟩ := erratum3_dualNodeObj_pos_of_nonneg lam hneg.1 hneg.2
      let M : ℝ := 1 / δ
      have hM_pos : 0 < M := by positivity
      let lamM : DualVec F 1 := WithLp.toLp 2 fun r ↦ if r.1 then 0 else M
      have hle := hmin lamM
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle
      have hlow : ((2 * δ : ℝ) : EReal) ≤
          dualNodeObj F supplyOf 1 ev 1 10 0 0 vMin vMax price 0 lam +
            dualNodeObj F supplyOf 1 ev 1 10 0 0 vMin vMax price 1 lam :=
        calc
          ((2 * δ : ℝ) : EReal) = ((δ : ℝ) : EReal) + ((δ : ℝ) : EReal) := by
            rw [← EReal.coe_add]; congr 1; ring
          _ ≤ _ := add_le_add (hδ_le 0) (hδ_le 1)
      have hhigh :
          dualNodeObj F supplyOf 1 ev 1 10 0 0 vMin vMax price 0 lamM +
            dualNodeObj F supplyOf 1 ev 1 10 0 0 vMin vMax price 1 lamM ≤ ((δ : ℝ) : EReal) :=
        calc
          _ ≤ ((1 / (2 * M) : ℝ) : EReal) + ((1 / (2 * M) : ℝ) : EReal) :=
              add_le_add (erratum3_dualNodeObj_upper M hM_pos 0)
                (erratum3_dualNodeObj_upper M hM_pos 1)
          _ = ((δ : ℝ) : EReal) := by
            rw [← EReal.coe_add]; congr 1; dsimp only [M]; field_simp [hδ_pos.ne']; ring
      have hcontra := EReal.coe_le_coe_iff.mp (le_trans (le_trans hlow hle) hhigh)
      linarith

/-! ### Erratum 4: Cardinality mismatch (`|N|` vs `|N_n|`) in the inner primal subproblem -/

private def erratum4Z : ℂ := ((1 / 2 : ℝ) : ℂ)

private lemma erratum4Z_re : erratum4Z.re = 1 / 2 := by simp [erratum4Z]
private lemma erratum4Z_im : erratum4Z.im = 0 := by simp [erratum4Z]

private lemma erratum4_yVec_coords (u : EVAdmmVar (singlePhaseTwoNodeFeeder erratum4Z) 1) :
    let y : DualVec (singlePhaseTwoNodeFeeder erratum4Z) 1 :=
      psiDualVec (singlePhaseTwoNodeFeeder erratum4Z)
        (fun _ : Fin 2 ↦ singlePhaseSupplyA erratum4Z) 1 0 u -
        (1 / (2 : ℝ)) • voltSlackDualVec (singlePhaseTwoNodeFeeder erratum4Z) 1 5 0 0
          (fun _ ↦ 1) (fun _ ↦ 3)
    y.ofLp (rUpper erratum4Z) = 1 - u.1.1 0 + u.2 (rUpper erratum4Z) ∧
      y.ofLp (rLower erratum4Z) = u.1.1 0 + u.2 (rLower erratum4Z) - 2 := by
  have hg := singlePhase_gamma_mulVec erratum4Z (N := 2) 0 u.1.1
  have hx := singlePhase_xi_mulVec erratum4Z (N := 2) 0 u.1.2
  have hw := singlePhase_voltSlackRhs_zeroBase erratum4Z 5 1 3
  rw [erratum4Z_re] at hg; rw [erratum4Z_im] at hx
  dsimp only
  constructor
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, psiDualVec_apply, psiOp_apply,
      Pi.add_apply, voltSlackDualVec_apply, hg.1, hx.1, hw.1]; ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, psiDualVec_apply, psiOp_apply,
      Pi.add_apply, voltSlackDualVec_apply, hg.2, hx.2, hw.2]; ring

private lemma erratum4_deg_zero : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by
  have hnb : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_singleton]
    fin_cases v <;> decide
  rw [SimpleGraph.degree, hnb, Finset.card_singleton]

/-- Counterexample showing that replacing the neighbor count `|N_n| = G.degree n` by the total
customer count `|N| = N` in the inner-minimization penalty `1 / (4 c |N|)` breaks equivalence
with the CC-ADMM dual update `Optimization.ccAdmmPrimalUpdate`: on `K_2` (`|N_0| = 1 ≠ 2 = N`)
with a single-phase lateral two-node feeder (satisfying Slater's strict feasibility condition
`HasP1Slater`), the paper's `1 / (4 c N)` subproblem has a strictly different minimizer `uPaper`
whose recovered dual iterate does not equal `Optimization.ccAdmmPrimalUpdate`, whereas the repaired
`1 / (4 c |N_0|)` subproblem minimizer `uTrue` recovers `Optimization.ccAdmmPrimalUpdate`
exactly. -/
theorem erratum_eq_lambda_sol2_cardinality_mismatch :
    ∃ (F : RadialFeeder (Fin 2)) (supplyOf : Fin 2 → F.SupplyPoint) (ev : Fin 2 → EVCharger)
      (Δ v0 c : ℝ) (pBase qBase : Fin 1 → F.SupplyPoint → ℝ)
      (vMin vMax : F.SupplyPoint → ℝ) (price : Fin 1 → ℝ) (G : SimpleGraph (Fin 2))
      (hdec : DecidableRel G.Adj) (s : Optimization.CcAdmmIterate (Fin 2) (DualVec F 1))
      (uPaper uTrue : EVAdmmVar F 1),
      have := hdec
      G.Connected ∧ 0 < Δ ∧ 0 < v0 ∧ 0 < c ∧
      (∀ k, vMin k < vMax k) ∧ (∀ t, 0 < price t) ∧
      (∀ n, 0 < (ev n).regCoeff) ∧
      HasP1Slater F supplyOf 1 ev Δ v0 pBase qBase vMin vMax ∧
      0 < G.degree 0 ∧ G.degree 0 ≠ 2 ∧
      let yOf : EVAdmmVar F 1 → DualVec F 1 := fun u ↦
        psiDualVec F supplyOf 1 0 u -
          (1 / (2 : ℝ)) • voltSlackDualVec F 1 v0 pBase qBase vMin vMax -
          s.nu 0 + c • Optimization.graphSignlessLapOp G s.xHat 0
      uPaper ∈ admmLocalSet F 1 (ev 0) Δ ∧
      (∀ u ∈ admmLocalSet F 1 (ev 0) Δ,
        evOperationCost 1 (ev 0) Δ price uPaper.1.1 +
          (1 / (4 * c * (2 : ℝ))) * ‖yOf uPaper‖ ^ 2 ≤
        evOperationCost 1 (ev 0) Δ price u.1.1 +
          (1 / (4 * c * (2 : ℝ))) * ‖yOf u‖ ^ 2) ∧
      uTrue ∈ admmLocalSet F 1 (ev 0) Δ ∧
      (∀ u ∈ admmLocalSet F 1 (ev 0) Δ,
        evOperationCost 1 (ev 0) Δ price uTrue.1.1 +
          (1 / (4 * c * (G.degree 0 : ℝ))) * ‖yOf uTrue‖ ^ 2 ≤
        evOperationCost 1 (ev 0) Δ price u.1.1 +
          (1 / (4 * c * (G.degree 0 : ℝ))) * ‖yOf u‖ ^ 2) ∧
      (1 / (2 * c * (G.degree 0 : ℝ))) • yOf uTrue =
        Optimization.ccAdmmPrimalUpdate G
          (dualNodeObj F supplyOf 1 ev Δ v0 pBase qBase vMin vMax price) c s 0 ∧
      (1 / (2 * c * (G.degree 0 : ℝ))) • yOf uPaper ≠
        Optimization.ccAdmmPrimalUpdate G
          (dualNodeObj F supplyOf 1 ev Δ v0 pBase qBase vMin vMax price) c s 0 := by
  let F := singlePhaseTwoNodeFeeder erratum4Z
  let supplyOf : Fin 2 → F.SupplyPoint := fun _ ↦ singlePhaseSupplyA erratum4Z
  let ev : Fin 2 → EVCharger := fun _ ↦ diskCharger 2 1
  let vMin : F.SupplyPoint → ℝ := fun _ ↦ 1
  let vMax : F.SupplyPoint → ℝ := fun _ ↦ 3
  let price : Fin 1 → ℝ := fun _ ↦ 1
  let G : SimpleGraph (Fin 2) := ⊤
  let s : Optimization.CcAdmmIterate (Fin 2) (DualVec F 1) := ⟨0, 0, 0⟩
  let uPaper : EVAdmmVar F 1 := ((fun _ ↦ -(1 / 3 : ℝ), 0), fun r ↦ if r.1 then 7 / 3 else 0)
  let uTrue : EVAdmmVar F 1 := ((fun _ ↦ -(1 / 5 : ℝ), 0), fun r ↦ if r.1 then 11 / 5 else 0)
  have hdeg0 : G.degree 0 = 1 := erratum4_deg_zero
  have hne : ∀ n : Fin 2, (evFeasibleSet 1 (ev n) 1).Nonempty := fun _ ↦
    ⟨(0, 0), (mem_evFeasibleSet_diskCharger (by norm_num)).mpr (by norm_num)⟩
  have hslater : HasP1Slater F supplyOf 1 ev 1 5 0 0 vMin vMax := by
    rw [hasP1Slater_iff]
    refine ⟨fun _ _ ↦ 3 / 2, fun _ _ ↦ 0,
      fun _ ↦ (mem_evFeasibleSet_diskCharger (by norm_num)).mpr (by norm_num), fun r ↦ ?_⟩
    have hw := singlePhase_voltSlackRhs_zeroBase erratum4Z 5 1 3
    rcases singlePhase_voltBoundIdx_cases erratum4Z r with rfl | rfl
    · simp only [Finset.sum_apply, Pi.add_apply, Fin.sum_univ_two, F, supplyOf, vMin, vMax,
        (singlePhase_gamma_mulVec erratum4Z _ _).1, (singlePhase_xi_mulVec erratum4Z _ _).1,
        erratum4Z_re, erratum4Z_im, hw.1]; norm_num
    · simp only [Finset.sum_apply, Pi.add_apply, Fin.sum_univ_two, F, supplyOf, vMin, vMax,
        (singlePhase_gamma_mulVec erratum4Z _ _).2, (singlePhase_xi_mulVec erratum4Z _ _).2,
        erratum4Z_re, erratum4Z_im, hw.2]; norm_num
  have huTrue_mem : uTrue ∈ admmLocalSet F 1 (ev 0) 1 := by
    rw [mem_admmLocalSet_iff, mem_evFeasibleSet_diskCharger (by norm_num), mem_slackCone_iff]
    refine ⟨by simp; norm_num, fun r ↦ ?_⟩
    dsimp only [uTrue]; split_ifs <;> norm_num
  let lamTrue : DualVec F 1 := WithLp.toLp 2 fun r ↦ if r.1 then 0 else 3 / 5
  have hupdate :
      lamTrue = Optimization.ccAdmmPrimalUpdate G
        (dualNodeObj F supplyOf 1 ev 1 5 0 0 vMin vMax price) 1 s 0 := by
    rw [← Optimization.isMin_ccAdmmPrimalObj_iff_eq_ccAdmmPrimalUpdate G
      (isProper_dualNodeObj F supplyOf 1 ev 1 5 0 0 vMin vMax price 0 (hne 0))
      (convex_epigraph_dualNodeObj F supplyOf 1 ev 1 5 0 0 vMin vMax price 0)
      (lowerSemicontinuous_dualNodeObj F supplyOf 1 ev 1 5 0 0 vMin vMax price 0)
      (by norm_num) (by rw [hdeg0]; norm_num)]
    have hs_zero : ∀ z : DualVec F 1,
        Optimization.ccAdmmPrimalObj G
          (dualNodeObj F supplyOf 1 ev 1 5 0 0 vMin vMax price) 1 s 0 z =
          dualNodeObj F supplyOf 1 ev 1 5 0 0 vMin vMax price 0 z + ((‖z‖ ^ 2 : ℝ) : EReal) := by
      intro z; rw [Optimization.ccAdmmPrimalObj_apply, hdeg0]; simp [s]
    have hupper : Optimization.ccAdmmPrimalObj G
        (dualNodeObj F supplyOf 1 ev 1 5 0 0 vMin vMax price) 1 s 0 lamTrue ≤
        ((-(1 / 5 : ℝ) : ℝ) : EReal) := by
      rw [hs_zero, dualNodeObj_apply, Nat.cast_ofNat]
      have hlin : (1 / (2 : ℝ)) * ⟪lamTrue, voltSlackDualVec F 1 5 0 0 vMin vMax⟫_ℝ = -(3 / 5) := by
        have hw := singlePhase_voltSlackRhs_zeroBase erratum4Z 5 1 3
        rw [singlePhase_inner]
        simp only [voltSlackDualVec_apply, lamTrue, F, vMin, vMax, hw.1, hw.2,
          Bool.false_eq_true, ↓reduceIte]; ring
      have hnorm : ‖lamTrue‖ ^ 2 = 9 / 25 := by
        rw [singlePhase_norm_sq]; simp only [lamTrue, Bool.false_eq_true, ↓reduceIte]; norm_num
      have hphi : dualPhi F supplyOf 1 ev 1 price 0 lamTrue ≤ ((1 / 25 : ℝ) : EReal) := by
        rw [dualPhi_le_iff]
        intro u hu
        rw [mem_admmLocalSet_iff, mem_slackCone_iff] at hu
        rw [EReal.coe_le_coe_iff, evOperationCost_apply, singlePhase_inner]
        have hg := singlePhase_gamma_mulVec erratum4Z (N := 2) 0 u.1.1
        have hx := singlePhase_xi_mulVec erratum4Z (N := 2) 0 u.1.2
        rw [erratum4Z_re] at hg; rw [erratum4Z_im] at hx
        simp only [dotProduct, Fin.sum_univ_one, ev, diskCharger, price, psiDualVec_apply,
          psiOp_apply, Pi.add_apply, lamTrue, F, supplyOf, hg.1, hg.2, hx.1, hx.2,
          Bool.false_eq_true, ↓reduceIte]
        have hsU : 0 ≤ u.2 (rUpper erratum4Z) := hu.2 (rUpper erratum4Z)
        nlinarith [sq_nonneg (u.1.1 0 + 1 / 5)]
      rw [hlin, hnorm]
      calc
        _ ≤ ((1 / 25 : ℝ) : EReal) + ((-(3 / 5 : ℝ) : ℝ) : EReal) + ((9 / 25 : ℝ) : EReal) :=
            add_le_add (add_le_add hphi le_rfl) le_rfl
        _ = ((-(1 / 5 : ℝ) : ℝ) : EReal) := by
            rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; norm_num
    intro z
    refine le_trans hupper ?_
    rw [hs_zero, dualNodeObj_apply, Nat.cast_ofNat]
    have hphi_ge := le_dualPhi_of_mem F supplyOf 1 ev 1 price 0 z huTrue_mem
    have hstep := add_le_add
      (add_le_add hphi_ge
        (le_refl (((1 / (2 : ℝ)) * ⟪z, voltSlackDualVec F 1 5 0 0 vMin vMax⟫_ℝ : ℝ) : EReal)))
      (le_refl ((‖z‖ ^ 2 : ℝ) : EReal))
    refine le_trans ?_ hstep
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hg := singlePhase_gamma_mulVec erratum4Z (N := 2) 0 uTrue.1.1
    have hx := singlePhase_xi_mulVec erratum4Z (N := 2) 0 uTrue.1.2
    have hw := singlePhase_voltSlackRhs_zeroBase erratum4Z 5 1 3
    rw [erratum4Z_re] at hg; rw [erratum4Z_im] at hx
    rw [evOperationCost_apply, singlePhase_inner, singlePhase_inner, singlePhase_norm_sq]
    simp only [dotProduct, Fin.sum_univ_one, ev, diskCharger, price, psiDualVec_apply,
      psiOp_apply, Pi.add_apply, voltSlackDualVec_apply, F, supplyOf, vMin, vMax,
      hg.1, hg.2, hx.1, hx.2, hw.1, hw.2, uTrue, Bool.false_eq_true, ↓reduceIte]
    nlinarith [sq_nonneg (z.ofLp (rUpper erratum4Z) - 3 / 5), sq_nonneg (z.ofLp (rLower erratum4Z))]
  refine ⟨F, supplyOf, ev, 1, 5, 1, 0, 0, vMin, vMax, price, G, inferInstance, s, uPaper, uTrue,
    SimpleGraph.connected_top, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by change (0 : ℝ) < 1; norm_num, hslater,
    by rw [hdeg0]; norm_num, by rw [hdeg0]; norm_num, ?_⟩
  dsimp only
  have hy_simp : ∀ u : EVAdmmVar F 1,
      psiDualVec F supplyOf 1 0 u - (1 / (2 : ℝ)) • voltSlackDualVec F 1 5 0 0 vMin vMax -
        s.nu 0 + (1 : ℝ) • Optimization.graphSignlessLapOp G s.xHat 0 =
      psiDualVec F supplyOf 1 0 u - (1 / (2 : ℝ)) • voltSlackDualVec F 1 5 0 0 vMin vMax := by
    intro u; simp [s]
  refine ⟨?_, ?_, huTrue_mem, ?_, ?_, ?_⟩
  · rw [mem_admmLocalSet_iff, mem_evFeasibleSet_diskCharger (by norm_num), mem_slackCone_iff]
    refine ⟨by simp; norm_num, fun r ↦ ?_⟩
    dsimp only [uPaper]; split_ifs <;> norm_num
  · intro u hu
    rw [mem_admmLocalSet_iff, mem_slackCone_iff] at hu
    rw [hy_simp, hy_simp, singlePhase_norm_sq, singlePhase_norm_sq,
      evOperationCost_apply, evOperationCost_apply]
    have hyP := erratum4_yVec_coords uPaper
    have hyU := erratum4_yVec_coords u
    dsimp only at hyP hyU
    rw [hyP.1, hyP.2, hyU.1, hyU.2]
    simp only [dotProduct, Fin.sum_univ_one, ev, diskCharger, price, uPaper,
      Bool.false_eq_true, ↓reduceIte]
    have hsU : 0 ≤ u.2 (rUpper erratum4Z) := hu.2 (rUpper erratum4Z)
    by_cases hp1 : u.1.1 0 ≤ 1
    · have h1 : (1 - u.1.1 0) ^ 2 ≤ (1 - u.1.1 0 + u.2 (rUpper erratum4Z)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (u.1.1 0 + 1 / 3), sq_nonneg (u.1.1 0 + u.2 (rLower erratum4Z) - 2)]
    · nlinarith [sq_nonneg (1 - u.1.1 0 + u.2 (rUpper erratum4Z)),
        sq_nonneg (u.1.1 0 + u.2 (rLower erratum4Z) - 2)]
  · intro u hu
    rw [mem_admmLocalSet_iff, mem_slackCone_iff] at hu
    rw [hdeg0, hy_simp, hy_simp, singlePhase_norm_sq, singlePhase_norm_sq,
      evOperationCost_apply, evOperationCost_apply]
    have hyT := erratum4_yVec_coords uTrue
    have hyU := erratum4_yVec_coords u
    dsimp only at hyT hyU
    rw [hyT.1, hyT.2, hyU.1, hyU.2]
    simp only [dotProduct, Fin.sum_univ_one, ev, diskCharger, price, uTrue,
      Bool.false_eq_true, ↓reduceIte, Nat.cast_one]
    have hsU : 0 ≤ u.2 (rUpper erratum4Z) := hu.2 (rUpper erratum4Z)
    by_cases hp1 : u.1.1 0 ≤ 1
    · have h1 : (1 - u.1.1 0) ^ 2 ≤ (1 - u.1.1 0 + u.2 (rUpper erratum4Z)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (u.1.1 0 + 1 / 5), sq_nonneg (u.1.1 0 + u.2 (rLower erratum4Z) - 2)]
    · nlinarith [sq_nonneg (1 - u.1.1 0 + u.2 (rUpper erratum4Z)),
        sq_nonneg (u.1.1 0 + u.2 (rLower erratum4Z) - 2)]
  · rw [← hupdate, hdeg0, hy_simp]
    ext r
    have hyT := erratum4_yVec_coords uTrue
    dsimp only at hyT
    rcases singlePhase_voltBoundIdx_cases erratum4Z r with rfl | rfl
    · simp only [PiLp.smul_apply, smul_eq_mul, F, supplyOf, vMin, vMax, hyT.1, uTrue, lamTrue,
        Bool.false_eq_true, ↓reduceIte, Nat.cast_one]; norm_num
    · simp only [PiLp.smul_apply, smul_eq_mul, F, supplyOf, vMin, vMax, hyT.2, uTrue, lamTrue,
        ↓reduceIte, Nat.cast_one]; norm_num
  · rw [← hupdate, hdeg0, hy_simp]
    intro heq
    have hcoord := congrArg (fun v : DualVec F 1 ↦ v.ofLp (rUpper erratum4Z)) heq
    have hyP := erratum4_yVec_coords uPaper
    dsimp only at hyP
    simp only [PiLp.smul_apply, smul_eq_mul, F, supplyOf, vMin, vMax, hyP.1, uPaper, lamTrue,
      Bool.false_eq_true, ↓reduceIte, Nat.cast_one] at hcoord
    norm_num at hcoord

end Papers.arxiv_2207_12664
