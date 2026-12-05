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

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2207_12664.DistributionGrid
public import Papers.arxiv_2207_12664.EVBattery

import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Centralized Problem (P1) and Slack ADMM Reformulation (P2)

Formalization of Section III (`eq:EVmodel`, problem `(P1)`) and the slack reformulation Section IV-B
(`eq:EVmodel_ADMM`, problem `(P2)`, `(P1) ↔ (P2)` equivalence) from `arXiv:2207.12664v1`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `DualVec`, `EVAdmmVar`: dual Euclidean space $\mathbb{R}^{2KT}$ and local primal-slack vector
  `((p_n, q_n), s_n)`.
- `(P1)` (`eq:EVmodel`): `p1Objective`, `IsP1Feasible`, `isP1Feasible_iff_voltageBounded`,
  `IsP1Optimal`, `isCompact_p1Feasible`, `exists_isP1Optimal_of_feasible`,
  `eq_of_isP1Optimal_of_regCoeff_pos`.
- `(P2)` (`eq:EVmodel_ADMM`): `psiOp`, `psiDualVec`, `voltSlackDualVec`, `slackCone`,
  `admmLocalSet`, `admmLocalIndicator`, `admmLocalObj`, `isProper_admmLocalObj`,
  `convex_epigraph_admmLocalObj`, `IsP2Feasible`, `IsP2Optimal`.
- Equivalence `(P1) ↔ (P2)` (Section IV-B): `p1Feasible_of_p2Feasible`,
  `exists_p2Feasible_of_p1Feasible`, `p1Optimal_of_p2Optimal`, `exists_p2Optimal_of_p1Optimal`,
  `p1Optimal_iff_exists_p2Optimal` (for `0 < N`).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2207_12664

section Carriers

/-- Dual Euclidean space $\mathbb{R}^{2KT}$ indexed by `VoltBoundIdx F T`. -/
abbrev DualVec {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) : Type _ :=
  EuclideanSpace ℝ (VoltBoundIdx F T)

/-- Per-customer extended decision vector $u_n = ((p_n, q_n), s_n) \in \mathbb{R}^{2T+2KT}$. -/
abbrev EVAdmmVar {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) : Type _ :=
  ((Fin T → ℝ) × (Fin T → ℝ)) × (VoltBoundIdx F T → ℝ)

end Carriers

section PrimalP1

/-- Total operational cost objective $\sum_{n=1}^N \Omega_n(p_n)$ of problem `(P1)`. -/
def p1Objective {N : ℕ} (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ) (price : Fin T → ℝ)
    (p : Fin N → Fin T → ℝ) : ℝ :=
  ∑ n : Fin N, evOperationCost T (ev n) Δ price (p n)

theorem p1Objective_def {N : ℕ} (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ) (price : Fin T → ℝ) :
    p1Objective T ev Δ price = fun p ↦ ∑ n : Fin N, evOperationCost T (ev n) Δ price (p n) := by
  rfl

@[simp, grind =]
theorem p1Objective_apply {N : ℕ} (T : ℕ) (ev : Fin N → EVCharger) (Δ : ℝ) (price : Fin T → ℝ)
    (p : Fin N → Fin T → ℝ) :
    p1Objective T ev Δ price p = ∑ n : Fin N, evOperationCost T (ev n) Δ price (p n) := by rfl

/-- Feasibility for centralized problem `(P1)` (`eq:p1.2`--`eq:p1.3`). -/
def IsP1Feasible {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (p q : Fin N → Fin T → ℝ) : Prop :=
  (∀ n : Fin N, (p n, q n) ∈ evFeasibleSet T (ev n) Δ) ∧
    ∀ r : VoltBoundIdx F T,
      (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p n + xiMat F supplyOf T n *ᵥ q n)) r ≤
        voltSlackRhs F T v0 pBase qBase vMin vMax r

theorem isP1Feasible_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (p q : Fin N → Fin T → ℝ) :
    IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q ↔
      (∀ n : Fin N, (p n, q n) ∈ evFeasibleSet T (ev n) Δ) ∧
        ∀ r : VoltBoundIdx F T,
          (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p n + xiMat F supplyOf T n *ᵥ q n)) r ≤
            voltSlackRhs F T v0 pBase qBase vMin vMax r :=
  Iff.rfl

@[simp]
theorem isP1Feasible_iff {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (p q : Fin N → Fin T → ℝ) :
    IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q ↔
      (∀ n : Fin N, (p n, q n) ∈ evFeasibleSet T (ev n) Δ) ∧
        ∀ r : VoltBoundIdx F T,
          (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p n + xiMat F supplyOf T n *ᵥ q n)) r ≤
            voltSlackRhs F T v0 pBase qBase vMin vMax r :=
  Iff.rfl

/-- Characterization of `(P1)` feasibility directly via nodal voltage bounds `eq:cons_volt`. -/
theorem isP1Feasible_iff_voltageBounded {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (p q : Fin N → Fin T → ℝ) :
    IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q ↔
      (∀ n : Fin N, (p n, q n) ∈ evFeasibleSet T (ev n) Δ) ∧
        ∀ (t : Fin T) (k : F.SupplyPoint),
          vMin k ≤ concatVoltage F supplyOf T v0 pBase qBase p q (t, k) ∧
            concatVoltage F supplyOf T v0 pBase qBase p q (t, k) ≤ vMax k := by
  rw [isP1Feasible_iff,
    voltageBounded_iff_gamma_xi_le_w F supplyOf T v0 pBase qBase vMin vMax p q]

/-- Global optimality for centralized problem `(P1)` (`eq:EVmodel`). -/
def IsP1Optimal {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (pStar qStar : Fin N → Fin T → ℝ) : Prop :=
  IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax pStar qStar ∧
    ∀ p q : Fin N → Fin T → ℝ,
      IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q →
        p1Objective T ev Δ price pStar ≤ p1Objective T ev Δ price p

theorem isP1Optimal_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (pStar qStar : Fin N → Fin T → ℝ) :
    IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price pStar qStar ↔
      IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax pStar qStar ∧
        ∀ p q : Fin N → Fin T → ℝ,
          IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q →
            p1Objective T ev Δ price pStar ≤ p1Objective T ev Δ price p :=
  Iff.rfl

@[simp]
theorem isP1Optimal_iff {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (pStar qStar : Fin N → Fin T → ℝ) :
    IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price pStar qStar ↔
      IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax pStar qStar ∧
        ∀ p q : Fin N → Fin T → ℝ,
          IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q →
            p1Objective T ev Δ price pStar ≤ p1Objective T ev Δ price p :=
  Iff.rfl

private def p1PairHomeomorph (N T : ℕ) :
    (Fin N → (Fin T → ℝ) × (Fin T → ℝ)) ≃ₜ ((Fin N → Fin T → ℝ) × (Fin N → Fin T → ℝ)) where
  toFun x := (fun n ↦ (x n).1, fun n ↦ (x n).2)
  invFun pq n := (pq.1 n, pq.2 n)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi fun n ↦ continuous_fst.comp (continuous_apply n)).prodMk
      (continuous_pi fun n ↦ continuous_snd.comp (continuous_apply n))
  continuous_invFun :=
    continuous_pi fun n ↦
      ((continuous_apply n).comp continuous_fst).prodMk
        ((continuous_apply n).comp continuous_snd)

private theorem continuous_p1VoltageRow {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (r : VoltBoundIdx F T) :
    Continuous fun pq : (Fin N → Fin T → ℝ) × (Fin N → Fin T → ℝ) ↦
      (∑ n : Fin N,
        (gammaMat F supplyOf T n *ᵥ pq.1 n + xiMat F supplyOf T n *ᵥ pq.2 n)) r := by
  have hrow : ∀ n : Fin N, Continuous fun pq : (Fin N → Fin T → ℝ) × (Fin N → Fin T → ℝ) ↦
      (gammaMat F supplyOf T n *ᵥ pq.1 n) r + (xiMat F supplyOf T n *ᵥ pq.2 n) r := fun n ↦ by
    simp only [Matrix.mulVec, dotProduct]
    refine (continuous_finsetSum _ fun s _ ↦ continuous_const.mul
      ((continuous_apply s).comp ((continuous_apply n).comp continuous_fst))).add
      (continuous_finsetSum _ fun s _ ↦ continuous_const.mul
        ((continuous_apply s).comp ((continuous_apply n).comp continuous_snd)))
  simpa [Finset.sum_apply, Pi.add_apply] using continuous_finsetSum Finset.univ fun n _ ↦ hrow n

/-- The feasible set of problem `(P1)` is compact. -/
theorem isCompact_p1Feasible {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ) :
    IsCompact {pq : (Fin N → Fin T → ℝ) × (Fin N → Fin T → ℝ) |
      IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax pq.1 pq.2} := by
  let box : Set ((Fin N → Fin T → ℝ) × (Fin N → Fin T → ℝ)) :=
    (p1PairHomeomorph N T) '' (Set.univ.pi fun n ↦ evFeasibleSet T (ev n) Δ)
  have hbox_comp : IsCompact box :=
    (isCompact_univ_pi fun n ↦ isCompact_evFeasibleSet T (ev n) Δ).image
      (p1PairHomeomorph N T).continuous
  have hset_eq : {pq : (Fin N → Fin T → ℝ) × (Fin N → Fin T → ℝ) |
      IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax pq.1 pq.2} =
      box ∩ ⋂ r : VoltBoundIdx F T,
        {pq : (Fin N → Fin T → ℝ) × (Fin N → Fin T → ℝ) |
          (∑ n : Fin N,
            (gammaMat F supplyOf T n *ᵥ pq.1 n + xiMat F supplyOf T n *ᵥ pq.2 n)) r ≤
            voltSlackRhs F T v0 pBase qBase vMin vMax r} := by
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, isP1Feasible_iff, Set.mem_inter_iff, Set.mem_iInter, box]
    constructor
    · rintro ⟨hF, hV⟩
      refine ⟨⟨fun n ↦ (p n, q n), fun n _ ↦ hF n, rfl⟩, hV⟩
    · rintro ⟨⟨x, hx, hxq⟩, hV⟩
      have hpq : ∀ n, (p n, q n) = x n := fun n ↦ by
        have h := congrFun (congrArg Prod.fst hxq) n
        have h2 := congrFun (congrArg Prod.snd hxq) n
        exact Prod.ext h.symm h2.symm
      exact ⟨fun n ↦ by rw [hpq n]; exact hx n trivial, hV⟩
  rw [hset_eq]
  refine hbox_comp.inter_right (isClosed_iInter fun r ↦ ?_)
  exact isClosed_le (continuous_p1VoltageRow F supplyOf T r) continuous_const

/-- If `(P1)` is feasible, then `(P1)` attains a global minimum `(pStar, qStar)`. -/
theorem exists_isP1Optimal_of_feasible {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ)
    (hfeas : ∃ p q : Fin N → Fin T → ℝ,
      IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q) :
    ∃ pStar qStar : Fin N → Fin T → ℝ,
      IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price pStar qStar := by
  let S : Set ((Fin N → Fin T → ℝ) × (Fin N → Fin T → ℝ)) :=
    {pq | IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax pq.1 pq.2}
  obtain ⟨p₀, q₀, hpq₀⟩ := hfeas
  have hS_ne : S.Nonempty := ⟨(p₀, q₀), hpq₀⟩
  have hcont : Continuous fun pq : (Fin N → Fin T → ℝ) × (Fin N → Fin T → ℝ) ↦
      p1Objective T ev Δ price pq.1 := by
    simp only [p1Objective_def]
    exact continuous_finsetSum Finset.univ fun n _ ↦
      (continuous_evOperationCost T (ev n) Δ price).comp ((continuous_apply n).comp continuous_fst)
  obtain ⟨⟨pStar, qStar⟩, hpqStar, hmin⟩ :=
    (isCompact_p1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax).exists_isMinOn hS_ne
      hcont.continuousOn
  exact ⟨pStar, qStar, hpqStar, fun p q hpq ↦ hmin (show (p, q) ∈ S from hpq)⟩

/-- When `0 < (ev n).regCoeff` for all `n`, any two `(P1)` optimal solutions have the same active
power profiles `p₁ = p₂`. -/
theorem eq_of_isP1Optimal_of_regCoeff_pos {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ)
    (hreg : ∀ n : Fin N, 0 < (ev n).regCoeff) {p₁ q₁ p₂ q₂ : Fin N → Fin T → ℝ}
    (h₁ : IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price p₁ q₁)
    (h₂ : IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price p₂ q₂) :
    p₁ = p₂ := by
  by_contra hne
  let pm : Fin N → Fin T → ℝ := fun n ↦ (1 / 2 : ℝ) • p₁ n + (1 / 2 : ℝ) • p₂ n
  let qm : Fin N → Fin T → ℝ := fun n ↦ (1 / 2 : ℝ) • q₁ n + (1 / 2 : ℝ) • q₂ n
  have hfeas_m : IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax pm qm := by
    refine ⟨fun n ↦ ?_, fun r ↦ ?_⟩
    · exact convex_evFeasibleSet T (ev n) Δ (h₁.1.1 n) (h₂.1.1 n)
        (by norm_num) (by norm_num) (by norm_num)
    · have h1r := h₁.1.2 r
      have h2r := h₂.1.2 r
      have hlin : (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ pm n +
          xiMat F supplyOf T n *ᵥ qm n)) r =
          (1 / 2 : ℝ) * (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p₁ n +
            xiMat F supplyOf T n *ᵥ q₁ n)) r +
          (1 / 2 : ℝ) * (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p₂ n +
            xiMat F supplyOf T n *ᵥ q₂ n)) r := by
        simp only [Finset.sum_apply, Pi.add_apply, Matrix.mulVec, dotProduct, pm, qm,
          Pi.smul_apply, smul_eq_mul]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        ring_nf
      rw [hlin]; linarith
  have hobj_lt : p1Objective T ev Δ price pm < p1Objective T ev Δ price p₁ := by
    obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hne
    have hle : ∀ n : Fin N, evOperationCost T (ev n) Δ price (pm n) ≤
        (1 / 2 : ℝ) * evOperationCost T (ev n) Δ price (p₁ n) +
          (1 / 2 : ℝ) * evOperationCost T (ev n) Δ price (p₂ n) := fun n ↦ by
      simpa only [smul_eq_mul] using (strictConvexOn_evOperationCost T (ev n) Δ price
        (hreg n)).convexOn.2 trivial trivial (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hlt : evOperationCost T (ev n₀) Δ price (pm n₀) <
        (1 / 2 : ℝ) * evOperationCost T (ev n₀) Δ price (p₁ n₀) +
          (1 / 2 : ℝ) * evOperationCost T (ev n₀) Δ price (p₂ n₀) := by
      simpa only [smul_eq_mul] using (strictConvexOn_evOperationCost T (ev n₀) Δ price
        (hreg n₀)).2 trivial trivial hn₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hsum_lt : ∑ n : Fin N, evOperationCost T (ev n) Δ price (pm n) <
        ∑ n : Fin N, ((1 / 2 : ℝ) * evOperationCost T (ev n) Δ price (p₁ n) +
          (1 / 2 : ℝ) * evOperationCost T (ev n) Δ price (p₂ n)) :=
      Finset.sum_lt_sum (fun n _ ↦ hle n) ⟨n₀, Finset.mem_univ n₀, hlt⟩
    have heq : ∑ n : Fin N, ((1 / 2 : ℝ) * evOperationCost T (ev n) Δ price (p₁ n) +
          (1 / 2 : ℝ) * evOperationCost T (ev n) Δ price (p₂ n)) =
        (1 / 2 : ℝ) * p1Objective T ev Δ price p₁ +
          (1 / 2 : ℝ) * p1Objective T ev Δ price p₂ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    have h12 := le_antisymm (h₁.2 p₂ q₂ h₂.1) (h₂.2 p₁ q₁ h₁.1)
    change ∑ n : Fin N, evOperationCost T (ev n) Δ price (pm n) < p1Objective T ev Δ price p₁
    linarith
  exact not_lt_of_ge (h₁.2 pm qm hfeas_m) hobj_lt

end PrimalP1

section ReformulationP2

/-- Linear coupling operator $\Psi_n u_n = \Gamma_n p_n + \Xi_n q_n + s_n$ (`eq:EVmodel_ADMM`). -/
noncomputable def psiOp {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    EVAdmmVar F T →ₗ[ℝ] (VoltBoundIdx F T → ℝ) where
  toFun u := gammaMat F supplyOf T n *ᵥ u.1.1 + xiMat F supplyOf T n *ᵥ u.1.2 + u.2
  map_add' u₁ u₂ := by
    ext r
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.add_apply]
    ring
  map_smul' c u := by
    ext r
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, RingHom.id_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem psiOp_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    (psiOp F supplyOf T n : EVAdmmVar F T → VoltBoundIdx F T → ℝ) =
      fun u ↦ gammaMat F supplyOf T n *ᵥ u.1.1 + xiMat F supplyOf T n *ᵥ u.1.2 + u.2 := by
  rfl

@[simp, grind =]
theorem psiOp_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) (u : EVAdmmVar F T) :
    psiOp F supplyOf T n u =
      gammaMat F supplyOf T n *ᵥ u.1.1 + xiMat F supplyOf T n *ᵥ u.1.2 + u.2 := by
  rfl

/-- Hilbert-space embedding $\Psi_n u_n \in \mathrm{DualVec}\, F\, T$. -/
noncomputable def psiDualVec {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) (u : EVAdmmVar F T) :
    DualVec F T :=
  WithLp.toLp 2 (psiOp F supplyOf T n u)

theorem psiDualVec_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    psiDualVec F supplyOf T n = fun u ↦ WithLp.toLp 2 (psiOp F supplyOf T n u) := by rfl

@[simp, grind =]
theorem psiDualVec_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) (u : EVAdmmVar F T)
    (r : VoltBoundIdx F T) :
    (psiDualVec F supplyOf T n u).ofLp r = psiOp F supplyOf T n u r := by rfl

/-- Voltage slack right-hand side `voltSlackRhs` embedded in `DualVec F T`. -/
noncomputable def voltSlackDualVec {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) (T : ℕ) (v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) : DualVec F T :=
  WithLp.toLp 2 (voltSlackRhs F T v0 pBase qBase vMin vMax)

theorem voltSlackDualVec_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    (T : ℕ) (v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) :
    voltSlackDualVec F T v0 pBase qBase vMin vMax =
      WithLp.toLp 2 (voltSlackRhs F T v0 pBase qBase vMin vMax) := by rfl

@[simp, grind =]
theorem voltSlackDualVec_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    (T : ℕ) (v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (r : VoltBoundIdx F T) :
    (voltSlackDualVec F T v0 pBase qBase vMin vMax).ofLp r =
      voltSlackRhs F T v0 pBase qBase vMin vMax r := by rfl

/-- Nonnegative slack cone $\mathcal{S}_n = \{s \in \mathbb{R}^{2KT} \mid 0 \le s\}$. -/
def slackCone {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) : Set (VoltBoundIdx F T → ℝ) :=
  {s | ∀ r : VoltBoundIdx F T, 0 ≤ s r}

theorem slackCone_def {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) :
    slackCone F T = {s : VoltBoundIdx F T → ℝ | ∀ r, 0 ≤ s r} := by rfl

@[simp]
theorem mem_slackCone_iff {V0 : Type*} (F : RadialFeeder V0) (T : ℕ)
    {s : VoltBoundIdx F T → ℝ} :
    s ∈ slackCone F T ↔ ∀ r : VoltBoundIdx F T, 0 ≤ s r := Iff.rfl

theorem convex_slackCone {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) :
    Convex ℝ (slackCone F T) := by
  intro s₁ h₁ s₂ h₂ a b ha hb _ r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (h₁ r)) (mul_nonneg hb (h₂ r))

theorem isClosed_slackCone {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) :
    IsClosed (slackCone F T) := by
  have heq : slackCone F T = ⋂ r : VoltBoundIdx F T, {s | (0 : ℝ) ≤ s r} := by
    ext s; simp
  rw [heq]
  exact isClosed_iInter fun r ↦ isClosed_le continuous_const (continuous_apply r)

/-- Local ADMM constraint set $\mathcal{U}_n = \mathcal{F}_n \times \mathcal{S}_n$. -/
def admmLocalSet {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger) (Δ : ℝ) :
    Set (EVAdmmVar F T) :=
  evFeasibleSet T ev Δ ×ˢ slackCone F T

theorem admmLocalSet_def {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger) (Δ : ℝ) :
    admmLocalSet F T ev Δ = evFeasibleSet T ev Δ ×ˢ slackCone F T := by rfl

@[simp]
theorem mem_admmLocalSet_iff {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger) (Δ : ℝ)
    {u : EVAdmmVar F T} :
    u ∈ admmLocalSet F T ev Δ ↔ u.1 ∈ evFeasibleSet T ev Δ ∧ u.2 ∈ slackCone F T :=
  Iff.rfl

theorem convex_admmLocalSet {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger) (Δ : ℝ) :
    Convex ℝ (admmLocalSet F T ev Δ) :=
  (convex_evFeasibleSet T ev Δ).prod (convex_slackCone F T)

theorem isClosed_admmLocalSet {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger)
    (Δ : ℝ) : IsClosed (admmLocalSet F T ev Δ) :=
  (isCompact_evFeasibleSet T ev Δ).isClosed.prod (isClosed_slackCone F T)

theorem nonempty_admmLocalSet_iff {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger)
    (Δ : ℝ) :
    (admmLocalSet F T ev Δ).Nonempty ↔ (evFeasibleSet T ev Δ).Nonempty :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, hu.1⟩, fun ⟨pq, hpq⟩ ↦ ⟨(pq, 0), hpq, fun _ ↦ le_rfl⟩⟩

/-- Indicator $\mathcal{I}_n(u_n)$ on $\mathcal{U}_n$ via `VariationalAnalysis.charIndicator`. -/
noncomputable def admmLocalIndicator {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger)
    (Δ : ℝ) (u : EVAdmmVar F T) : EReal :=
  VariationalAnalysis.charIndicator (admmLocalSet F T ev Δ) u

theorem admmLocalIndicator_def {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger)
    (Δ : ℝ) :
    admmLocalIndicator F T ev Δ = VariationalAnalysis.charIndicator (admmLocalSet F T ev Δ) := by
  rfl

@[simp, grind =]
theorem admmLocalIndicator_apply {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger)
    (Δ : ℝ) (u : EVAdmmVar F T) :
    admmLocalIndicator F T ev Δ u =
      VariationalAnalysis.charIndicator (admmLocalSet F T ev Δ) u := by rfl

/-- Local extended-real objective $f_n(u_n) = \Omega_n(p_n) + \mathcal{I}_n(u_n)$ in `(P2)`. -/
noncomputable def admmLocalObj {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger)
    (Δ : ℝ) (price : Fin T → ℝ) (u : EVAdmmVar F T) : EReal :=
  ((evOperationCost T ev Δ price u.1.1 : ℝ) : EReal) + admmLocalIndicator F T ev Δ u

theorem admmLocalObj_def {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger) (Δ : ℝ)
    (price : Fin T → ℝ) :
    admmLocalObj F T ev Δ price =
      fun u ↦ ((evOperationCost T ev Δ price u.1.1 : ℝ) : EReal) +
        admmLocalIndicator F T ev Δ u := by rfl

@[simp, grind =]
theorem admmLocalObj_apply {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger) (Δ : ℝ)
    (price : Fin T → ℝ) (u : EVAdmmVar F T) :
    admmLocalObj F T ev Δ price u =
      ((evOperationCost T ev Δ price u.1.1 : ℝ) : EReal) + admmLocalIndicator F T ev Δ u := by
  rfl

theorem admmLocalObj_of_mem {V0 : Type*} {F : RadialFeeder V0} {T : ℕ} {ev : EVCharger}
    {Δ : ℝ} {price : Fin T → ℝ} {u : EVAdmmVar F T} (hu : u ∈ admmLocalSet F T ev Δ) :
    admmLocalObj F T ev Δ price u = (evOperationCost T ev Δ price u.1.1 : EReal) := by
  rw [admmLocalObj_apply, admmLocalIndicator_apply, VariationalAnalysis.charIndicator_of_mem hu,
    add_zero]

theorem admmLocalObj_of_notMem {V0 : Type*} {F : RadialFeeder V0} {T : ℕ} {ev : EVCharger}
    {Δ : ℝ} {price : Fin T → ℝ} {u : EVAdmmVar F T} (hu : u ∉ admmLocalSet F T ev Δ) :
    admmLocalObj F T ev Δ price u = ⊤ := by
  rw [admmLocalObj_apply, admmLocalIndicator_apply, VariationalAnalysis.charIndicator_of_notMem hu,
    EReal.coe_add_top]

theorem admmLocalObj_ne_bot {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) (ev : EVCharger)
    (Δ : ℝ) (price : Fin T → ℝ) (u : EVAdmmVar F T) :
    admmLocalObj F T ev Δ price u ≠ ⊥ := by
  by_cases hu : u ∈ admmLocalSet F T ev Δ
  · rw [admmLocalObj_of_mem hu]; exact EReal.coe_ne_bot _
  · rw [admmLocalObj_of_notMem hu]; simp

theorem isProper_admmLocalObj {V0 : Type*} {F : RadialFeeder V0} {T : ℕ} {ev : EVCharger}
    {Δ : ℝ} {price : Fin T → ℝ} (hne : (evFeasibleSet T ev Δ).Nonempty) :
    TauCeti.IsProper (admmLocalObj F T ev Δ price) := by
  rw [TauCeti.isProper_iff]
  refine ⟨admmLocalObj_ne_bot F T ev Δ price, ?_⟩
  obtain ⟨u, hu⟩ := (nonempty_admmLocalSet_iff F T ev Δ).2 hne
  exact ⟨u, by rw [admmLocalObj_of_mem hu]; exact EReal.coe_ne_top _⟩

theorem convex_epigraph_admmLocalObj {V0 : Type*} (F : RadialFeeder V0) (T : ℕ)
    (ev : EVCharger) (Δ : ℝ) (price : Fin T → ℝ) (hreg : 0 ≤ ev.regCoeff) :
    Convex ℝ {p : EVAdmmVar F T × ℝ | admmLocalObj F T ev Δ price p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨u₁, r₁⟩ hu₁ ⟨u₂, r₂⟩ hu₂ a b ha hb hab
  have hu₁_mem : u₁ ∈ admmLocalSet F T ev Δ := by
    by_contra h
    simp only [Set.mem_ofPred_eq, admmLocalObj_of_notMem h, top_le_iff] at hu₁
    exact EReal.coe_ne_top r₁ hu₁
  have hu₂_mem : u₂ ∈ admmLocalSet F T ev Δ := by
    by_contra h
    simp only [Set.mem_ofPred_eq, admmLocalObj_of_notMem h, top_le_iff] at hu₂
    exact EReal.coe_ne_top r₂ hu₂
  rw [Set.mem_ofPred_eq, admmLocalObj_of_mem hu₁_mem] at hu₁
  rw [Set.mem_ofPred_eq, admmLocalObj_of_mem hu₂_mem] at hu₂
  rw [EReal.coe_le_coe_iff] at hu₁ hu₂
  have hmem : a • u₁ + b • u₂ ∈ admmLocalSet F T ev Δ :=
    convex_admmLocalSet F T ev Δ hu₁_mem hu₂_mem ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [admmLocalObj_of_mem hmem, EReal.coe_le_coe_iff]
  have hconv := (convexOn_evOperationCost T ev Δ price hreg).2 (Set.mem_univ u₁.1.1)
    (Set.mem_univ u₂.1.1) ha hb hab
  simp only [smul_eq_mul] at hconv
  change evOperationCost T ev Δ price (a • u₁.1.1 + b • u₂.1.1) ≤ a * r₁ + b * r₂
  nlinarith

/-- Feasibility for slack-reformulated problem `(P2)` (`eq:EVmodel_ADMM`). -/
def IsP2Feasible {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (u : Fin N → EVAdmmVar F T) : Prop :=
  (∀ n : Fin N, u n ∈ admmLocalSet F T (ev n) Δ) ∧
    ∑ n : Fin N, psiOp F supplyOf T n (u n) = voltSlackRhs F T v0 pBase qBase vMin vMax

theorem isP2Feasible_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (u : Fin N → EVAdmmVar F T) :
    IsP2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax u ↔
      (∀ n : Fin N, u n ∈ admmLocalSet F T (ev n) Δ) ∧
        ∑ n : Fin N, psiOp F supplyOf T n (u n) = voltSlackRhs F T v0 pBase qBase vMin vMax :=
  Iff.rfl

@[simp]
theorem isP2Feasible_iff {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (u : Fin N → EVAdmmVar F T) :
    IsP2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax u ↔
      (∀ n : Fin N, u n ∈ admmLocalSet F T (ev n) Δ) ∧
        ∑ n : Fin N, psiOp F supplyOf T n (u n) = voltSlackRhs F T v0 pBase qBase vMin vMax :=
  Iff.rfl

/-- Global optimality for `(P2)` (`eq:EVmodel_ADMM`): `uStar` is `(P2)`-feasible and minimizes
$\sum_n f_n(u_n)$ over all `u` satisfying $\sum_n \Psi_n u_n = w$. -/
def IsP2Optimal {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (uStar : Fin N → EVAdmmVar F T) : Prop :=
  IsP2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax uStar ∧
    ∀ u : Fin N → EVAdmmVar F T,
      ∑ n : Fin N, psiOp F supplyOf T n (u n) = voltSlackRhs F T v0 pBase qBase vMin vMax →
        ∑ n : Fin N, admmLocalObj F T (ev n) Δ price (uStar n) ≤
          ∑ n : Fin N, admmLocalObj F T (ev n) Δ price (u n)

theorem isP2Optimal_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (uStar : Fin N → EVAdmmVar F T) :
    IsP2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar ↔
      IsP2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax uStar ∧
        ∀ u : Fin N → EVAdmmVar F T,
          ∑ n : Fin N, psiOp F supplyOf T n (u n) = voltSlackRhs F T v0 pBase qBase vMin vMax →
            ∑ n : Fin N, admmLocalObj F T (ev n) Δ price (uStar n) ≤
              ∑ n : Fin N, admmLocalObj F T (ev n) Δ price (u n) :=
  Iff.rfl

@[simp]
theorem isP2Optimal_iff {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) (uStar : Fin N → EVAdmmVar F T) :
    IsP2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar ↔
      IsP2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax uStar ∧
        ∀ u : Fin N → EVAdmmVar F T,
          ∑ n : Fin N, psiOp F supplyOf T n (u n) = voltSlackRhs F T v0 pBase qBase vMin vMax →
            ∑ n : Fin N, admmLocalObj F T (ev n) Δ price (uStar n) ≤
              ∑ n : Fin N, admmLocalObj F T (ev n) Δ price (u n) :=
  Iff.rfl

theorem sum_admmLocalObj_of_feasible {V0 : Type*} {F : RadialFeeder V0} {N T : ℕ}
    {ev : Fin N → EVCharger} {Δ : ℝ} {price : Fin T → ℝ} {u : Fin N → EVAdmmVar F T}
    (hu : ∀ n : Fin N, u n ∈ admmLocalSet F T (ev n) Δ) :
    ∑ n : Fin N, admmLocalObj F T (ev n) Δ price (u n) =
      (p1Objective T ev Δ price (fun n ↦ (u n).1.1) : EReal) := by
  have hterm : ∀ n : Fin N, admmLocalObj F T (ev n) Δ price (u n) =
      ((evOperationCost T (ev n) Δ price (u n).1.1 : ℝ) : EReal) := fun n ↦
    admmLocalObj_of_mem (hu n)
  simp_rw [hterm, ← EReal.coe_finsetSum, p1Objective_apply]

/-- Any `(P2)`-feasible profile projects to a `(P1)`-feasible profile. -/
theorem p1Feasible_of_p2Feasible {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) {u : Fin N → EVAdmmVar F T}
    (hu : IsP2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax u) :
    IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax
      (fun n ↦ (u n).1.1) (fun n ↦ (u n).1.2) := by
  refine ⟨fun n ↦ (hu.1 n).1, fun r ↦ ?_⟩
  have hsum := congrFun hu.2 r
  simp only [Finset.sum_apply, psiOp_apply, Pi.add_apply] at hsum
  have hs : 0 ≤ ∑ n : Fin N, (u n).2 r := Finset.sum_nonneg fun n _ ↦ (hu.1 n).2 r
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_apply, Pi.add_apply]
  linarith

/-- For `N ≥ 1`, any `(P1)`-feasible profile lifts to a `(P2)`-feasible profile by placing the
voltage slack on customer `0`. -/
theorem exists_p2Feasible_of_p1Feasible {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} [NeZero N] (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) {p q : Fin N → Fin T → ℝ}
    (hpq : IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q) :
    ∃ u : Fin N → EVAdmmVar F T,
      IsP2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax u ∧
        (∀ n, (u n).1 = (p n, q n)) := by
  let slack : VoltBoundIdx F T → ℝ := fun r ↦
    voltSlackRhs F T v0 pBase qBase vMin vMax r -
      (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p n + xiMat F supplyOf T n *ᵥ q n)) r
  let u : Fin N → EVAdmmVar F T := fun n ↦
    ((p n, q n), if n = (0 : Fin N) then slack else 0)
  refine ⟨u, ⟨fun n ↦ ⟨hpq.1 n, fun r ↦ ?_⟩, ?_⟩, fun _ ↦ rfl⟩
  · dsimp only [u]
    split_ifs
    · exact sub_nonneg.mpr (hpq.2 r)
    · exact le_rfl
  · ext r
    have hs : ∑ n : Fin N, (u n).2 r = slack r := by
      simp only [u]
      rw [Finset.sum_eq_single (0 : Fin N)]
      · simp
      · intro n _ hn; simp [hn]
      · intro h0; exact absurd (Finset.mem_univ (0 : Fin N)) h0
    simp only [Finset.sum_apply, psiOp_apply, Pi.add_apply, Finset.sum_add_distrib]
    rw [hs]
    dsimp only [u, slack]
    simp only [Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib]
    ring

private theorem ereal_finset_sum_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal)
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hg i (Finset.mem_insert_self i s), ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)⟩

private theorem ereal_finset_sum_eq_top_of_mem {ι : Type*} (s : Finset ι)
    (g : ι → EReal) (hg : ∀ i ∈ s, g i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : g i₀ = ⊤) :
    ∑ i ∈ s, g i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s g hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (ereal_finset_sum_ne_bot _ g fun j hj ↦ hg j (Finset.mem_of_mem_erase hj))

/-- Proposition (`main.tex`:1428--1437): any optimal solution of `(P2)` projects to an optimal
solution of `(P1)` when `N ≥ 1`. -/
theorem p1Optimal_of_p2Optimal {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} [NeZero N] (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger)
    (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) {uStar : Fin N → EVAdmmVar F T}
    (huStar : IsP2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar) :
    IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price
      (fun n ↦ (uStar n).1.1) (fun n ↦ (uStar n).1.2) := by
  refine ⟨p1Feasible_of_p2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax huStar.1, ?_⟩
  intro p q hpq
  obtain ⟨u, hu_feas, hu_pq⟩ :=
    exists_p2Feasible_of_p1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax hpq
  have hle := huStar.2 u hu_feas.2
  rw [sum_admmLocalObj_of_feasible huStar.1.1, sum_admmLocalObj_of_feasible hu_feas.1] at hle
  rw [EReal.coe_le_coe_iff] at hle
  simpa [p1Objective_apply, hu_pq] using hle

/-- Proposition (`main.tex`:1428--1437): for `N ≥ 1`, any optimal solution `(pStar, qStar)` of
`(P1)` lifts to an optimal solution `uStar` of `(P2)`. -/
theorem exists_p2Optimal_of_p1Optimal {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} [NeZero N] (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) {pStar qStar : Fin N → Fin T → ℝ}
    (hpqStar : IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price pStar qStar) :
    ∃ uStar : Fin N → EVAdmmVar F T,
      IsP2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar ∧
        (∀ n, (uStar n).1 = (pStar n, qStar n)) := by
  obtain ⟨uStar, huStar_feas, huStar_pq⟩ :=
    exists_p2Feasible_of_p1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax hpqStar.1
  refine ⟨uStar, ⟨huStar_feas, fun u hu_eq ↦ ?_⟩, huStar_pq⟩
  by_cases hu_mem : ∀ n : Fin N, u n ∈ admmLocalSet F T (ev n) Δ
  · have hu_feas : IsP2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax u := ⟨hu_mem, hu_eq⟩
    have hp1_feas := p1Feasible_of_p2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax hu_feas
    have hle := hpqStar.2 (fun n ↦ (u n).1.1) (fun n ↦ (u n).1.2) hp1_feas
    rw [sum_admmLocalObj_of_feasible huStar_feas.1, sum_admmLocalObj_of_feasible hu_mem,
      EReal.coe_le_coe_iff]
    simpa [p1Objective_apply, huStar_pq] using hle
  · push Not at hu_mem
    obtain ⟨n₀, hn₀⟩ := hu_mem
    have hbot : ∀ n ∈ (Finset.univ : Finset (Fin N)),
        admmLocalObj F T (ev n) Δ price (u n) ≠ ⊥ := fun n _ ↦
      admmLocalObj_ne_bot F T (ev n) Δ price (u n)
    have htop : ∑ n : Fin N, admmLocalObj F T (ev n) Δ price (u n) = ⊤ :=
      ereal_finset_sum_eq_top_of_mem Finset.univ _ hbot (Finset.mem_univ n₀)
        (admmLocalObj_of_notMem hn₀)
    rw [htop]
    exact le_top

/-- Full equivalence `(P1) ↔ (P2)` for `N ≥ 1` (`main.tex`:1428--1437). -/
theorem p1Optimal_iff_exists_p2Optimal {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} [NeZero N] (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) {pStar qStar : Fin N → Fin T → ℝ} :
    IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price pStar qStar ↔
      ∃ uStar : Fin N → EVAdmmVar F T,
        IsP2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar ∧
          ∀ n, (uStar n).1 = (pStar n, qStar n) := by
  constructor
  · exact exists_p2Optimal_of_p1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price
  · rintro ⟨uStar, huStar, heq⟩
    have hopt := p1Optimal_of_p2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price huStar
    have hp : (fun n ↦ (uStar n).1.1) = pStar := funext fun n ↦ congrArg Prod.fst (heq n)
    have hq : (fun n ↦ (uStar n).1.2) = qStar := funext fun n ↦ congrArg Prod.snd (heq n)
    rwa [hp, hq] at hopt

end ReformulationP2

end Papers.arxiv_2207_12664
