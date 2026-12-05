module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Guarda, Sean Qian, "Statistical
   inference of travelers' route choice preferences with system-level data", arXiv:2204.10964
   (v1), https://arxiv.org/abs/2204.10964. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10964.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Multi-Attribute SUE-Logit Inner Optimization and Illustrative Example

This module formalizes the multi-attribute Stochastic User Equilibrium with Logit assignment
(`SUE-Logit`) inner optimization problem (Section 2.2.2 and Appendix A.2) and the illustrative
two-link network example (Section 1 / Section 2.1 and Section 2.3.2):

1. `SUELogitProblem` extending `Network` with monotone continuous link performance functions,
   exogenous link attributes, nonpositive travel-time coefficient `θ_t ≤ 0`, and exogenous
   coefficients `θ_Z`; feasible path-flow polytope `feasibleFlows` (nonempty, convex, compact);
   and equivalence between `sueObjective` and `sueMinObjective` when `θ_t < 0`.
2. Continuity and strict convexity of `-sueObjective` on `feasibleFlows`
   (`prop:uniqueness-sue-logit-multi-attribute utility function`), yielding existence and
   uniqueness of the optimal path flow `f⋆`.
3. Positivity (`0 < f⋆ h`) and the exact multinomial logit fixed-point equation at `f⋆` via
   first-order variational optimality (`eq:sue-logit-path-flows-solution`), together with the
   closed-form Gibbs variational characterization in the uncongested (constant travel-time) case
   via `Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff`.
4. The illustrative two-parallel-link uncongested network (`sec:illustrative-example` and
   `sssec:identifiability-illustrative-example`): `Real.sigmoid` link-flow formulas,
   non-identifiability of `θ_t`, exact global minimizer `θ_c⋆ = log (x̄₁ / (q - x̄₁))` (noting
   the sign discrepancy in Eq. `eq:objective-function-illustrative-example`), and linear dependence
   of the two-sensor no-noise system.
-/

public section

namespace Papers.arxiv_2204_10964

open scoped BigOperators Topology Interval
open Finset MeasureTheory Set

section Helpers

private lemma continuousOn_intervalIntegral_Ici {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) :
    ContinuousOn (fun u : ℝ => ∫ s in (0 : ℝ)..u, g s) (Set.Ici 0) := by
  intro u hu
  have hsub : Set.Icc (0 : ℝ) (u + 1) ⊆ Set.Ici 0 := fun x hx => hx.1
  have hint : IntegrableOn g (Set.uIcc 0 (u + 1)) volume := by
    rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hu])]
    exact (hg.mono hsub).integrableOn_Icc
  have hcont_icc : ContinuousOn (fun v => ∫ s in (0 : ℝ)..v, g s) (Set.uIcc 0 (u + 1)) :=
    intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hu])] at hcont_icc
  have hu_icc : u ∈ Set.Icc 0 (u + 1) := ⟨hu, by linarith⟩
  have hnhds : Set.Icc 0 (u + 1) ∈ 𝓝[Set.Ici 0] u := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio (u + 1), isOpen_Iio, by simp, ?_⟩
    rintro x ⟨hxlt, hxge⟩
    exact ⟨hxge, le_of_lt hxlt⟩
  exact (hcont_icc u hu_icc).mono_of_mem_nhdsWithin hnhds

private lemma hasDerivAt_intervalIntegral_Ioi {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => ∫ s in (0 : ℝ)..v, g s) (g u) u := by
  have hint : IntervalIntegrable g volume 0 u := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hu.le]
    exact hg.mono fun _ hx => hx.1
  have hcontAt : ContinuousAt g u :=
    (hg u hu.le).continuousAt (Filter.mem_of_superset (Ioi_mem_nhds hu) Set.Ioi_subset_Ici_self)
  have hmeas : StronglyMeasurableAtFilter g (𝓝 u) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (hg.mono Set.Ioi_subset_Ici_self) u (Set.mem_Ioi.mpr hu)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

private lemma convexOn_intervalIntegral_Ici {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ici 0)) (hg_cont : ContinuousOn g (Set.Ici 0)) :
    ConvexOn ℝ (Set.Ici 0) (fun u : ℝ => ∫ s in (0 : ℝ)..u, g s) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (continuousOn_intervalIntegral_Ici hg_cont) ?_ ?_
  · rw [interior_Ici]
    intro u hu
    exact (hasDerivAt_intervalIntegral_Ioi hg_cont hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hasDerivAt_intervalIntegral_Ioi hg_cont hx).deriv,
      (hasDerivAt_intervalIntegral_Ioi hg_cont hy).deriv]
    exact hg_mono hx.le hy.le hxy

private lemma continuousOn_intervalIntegral_linear_comp {E : Type*} [TopologicalSpace E]
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) {L : E → ℝ} {S : Set E}
    (hLcont : Continuous L) (hLnonneg : ∀ x ∈ S, 0 ≤ L x) :
    ContinuousOn (fun x => ∫ s in (0 : ℝ)..(L x), g s) S :=
  (continuousOn_intervalIntegral_Ici hg).comp hLcont.continuousOn fun x hx => hLnonneg x hx

private lemma convexOn_finsetSum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} {S : Set E} (hS : Convex ℝ S) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (convexOn_const (0 : ℝ) hS)
  | insert i s hi ih =>
    have hadd : (fun x => ∑ j ∈ insert i s, f j x) = (fun x => f i x + ∑ j ∈ s, f j x) := by
      ext x
      simp [Finset.sum_insert hi]
    rw [hadd]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Helpers

section SUELogitProblemDefs

/-- A multi-attribute SUE-Logit inner optimization problem (Section 2.2.2,
Eq. `eq:multi-attribute-sue-logit`, and Appendix A.2, Table 2) extending `Network` with
monotone, continuous link travel-time functions `linkTime`, exogenous link attributes `exogAttr`,
nonpositive travel-time parameter `thetaTime ≤ 0`, and exogenous utility coefficients
`thetaExog`. -/
structure SUELogitProblem (A W H K : Type*)
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    extends Network A W H where
  /-- Endogenous link travel-time function `t_a(u)` on link `a`. -/
  linkTime : A → ℝ → ℝ
  /-- Each link travel-time function is nondecreasing on `[0, ∞)`
  (Assumption `assumption:link-performance-functions`). -/
  linkTime_mono : ∀ a : A, MonotoneOn (linkTime a) (Set.Ici 0)
  /-- Each link travel-time function is continuous on `[0, ∞)`. -/
  linkTime_cont : ∀ a : A, ContinuousOn (linkTime a) (Set.Ici 0)
  /-- Exogenous link attributes `Z_{a,k}` for `a ∈ A`, `k ∈ K`. -/
  exogAttr : A → K → ℝ
  /-- Travel-time coefficient `θ_t ≤ 0` (Table 2). -/
  thetaTime : ℝ
  /-- Nonpositivity of the travel-time coefficient `θ_t ≤ 0`. -/
  thetaTime_nonpos : thetaTime ≤ 0
  /-- Exogenous attribute utility coefficients `θ_Z ∈ ℝ^{|K|}`. -/
  thetaExog : K → ℝ

variable {A W H K : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

/-- The feasible path-flow polytope `{f | (∀ h, 0 ≤ f h) ∧ ∀ w, ∑ h ∈ P.pathsOf w, f h = q_w}`
for Problem `eq:multi-attribute-sue-logit`. -/
def SUELogitProblem.feasibleFlows (P : SUELogitProblem A W H K) : Set (H → ℝ) :=
  {f | (∀ h : H, 0 ≤ f h) ∧ ∀ w : W, ∑ h ∈ P.pathsOf w, f h = P.demand w}

lemma SUELogitProblem.feasibleFlows_def (P : SUELogitProblem A W H K) :
    P.feasibleFlows =
      {f | (∀ h : H, 0 ≤ f h) ∧ ∀ w : W, ∑ h ∈ P.pathsOf w, f h = P.demand w} := by
  rfl

/-- Membership characterization for `SUELogitProblem.feasibleFlows`. -/
lemma SUELogitProblem.mem_feasibleFlows (P : SUELogitProblem A W H K) {f : H → ℝ} :
    f ∈ P.feasibleFlows ↔
      (∀ h : H, 0 ≤ f h) ∧ ∀ w : W, ∑ h ∈ P.pathsOf w, f h = P.demand w := by
  rfl

/-- A strictly positive feasible flow obtained by splitting each O-D demand uniformly across its
available paths, proving `P.feasibleFlows.Nonempty`. -/
theorem SUELogitProblem.feasibleFlows_nonempty (P : SUELogitProblem A W H K) :
    P.feasibleFlows.Nonempty := by
  let f0 : H → ℝ := fun h => P.demand (P.od h) / ((P.pathsOf (P.od h)).card : ℝ)
  refine ⟨f0, fun h => ?_, fun w => ?_⟩
  · exact div_nonneg (P.demand_pos (P.od h)).le (Nat.cast_nonneg _)
  · have hne : ((P.pathsOf w).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (P.pathsOf_nonempty w).card_pos.ne'
    have hcongr : ∑ h ∈ P.pathsOf w, f0 h =
        ∑ _ ∈ P.pathsOf w, P.demand w / ((P.pathsOf w).card : ℝ) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      simp [f0, P.mem_pathsOf.mp hh]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hne]

/-- The feasible path-flow polytope `P.feasibleFlows` is convex. -/
theorem SUELogitProblem.feasibleFlows_convex (P : SUELogitProblem A W H K) :
    Convex ℝ P.feasibleFlows := by
  intro f hf g hg a b ha hb hab
  rw [SUELogitProblem.mem_feasibleFlows] at hf hg ⊢
  refine ⟨fun h => ?_, fun w => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf.1 h)) (mul_nonneg hb (hg.1 h))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hf.2 w, hg.2 w]
    rw [← add_mul, hab, one_mul]

/-- The feasible path-flow polytope `P.feasibleFlows` is compact in `H → ℝ`. -/
theorem SUELogitProblem.feasibleFlows_isCompact (P : SUELogitProblem A W H K) :
    IsCompact P.feasibleFlows := by
  let box : Set (H → ℝ) := Set.pi Set.univ fun h : H => Set.Icc 0 (P.demand (P.od h))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : P.feasibleFlows ⊆ box := by
    intro f hf h _
    rw [SUELogitProblem.mem_feasibleFlows] at hf
    refine ⟨hf.1 h, ?_⟩
    calc
      f h ≤ ∑ j ∈ P.pathsOf (P.od h), f j :=
        Finset.single_le_sum (fun j _ => hf.1 j) (P.mem_pathsOf_self h)
      _ = P.demand (P.od h) := hf.2 (P.od h)
  have hclosed : IsClosed P.feasibleFlows := by
    have heq : P.feasibleFlows =
        (⋂ h : H, {f : H → ℝ | 0 ≤ f h}) ∩
          (⋂ w : W, {f : H → ℝ | ∑ h ∈ P.pathsOf w, f h = P.demand w}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        SUELogitProblem.mem_feasibleFlows]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_apply h)
    · exact isClosed_iInter fun w =>
        isClosed_eq (continuous_finsetSum _ fun h _ => continuous_apply h) continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

/-- Link flow `x_a(f) = ∑_{h ∈ H} δ_{a,h} f_h` induced by path flows `f`. -/
def SUELogitProblem.inducedLinkFlow (P : SUELogitProblem A W H K) (f : H → ℝ) (a : A) : ℝ :=
  ∑ h : H, P.delta a h * f h

lemma SUELogitProblem.inducedLinkFlow_def (P : SUELogitProblem A W H K) (f : H → ℝ) (a : A) :
    P.inducedLinkFlow f a = ∑ h : H, P.delta a h * f h := by
  rfl

lemma SUELogitProblem.inducedLinkFlow_nonneg (P : SUELogitProblem A W H K)
    {f : H → ℝ} (hf : f ∈ P.feasibleFlows) (a : A) :
    0 ≤ P.inducedLinkFlow f a := by
  rw [SUELogitProblem.inducedLinkFlow_def]
  exact Finset.sum_nonneg fun h _ => mul_nonneg (P.delta_nonneg a h) (hf.1 h)

lemma SUELogitProblem.inducedLinkFlow_le_totalDemand (P : SUELogitProblem A W H K)
    {f : H → ℝ} (hf : f ∈ P.feasibleFlows) (a : A) :
    P.inducedLinkFlow f a ≤ P.totalDemand := by
  rw [SUELogitProblem.inducedLinkFlow_def, Network.totalDemand_def]
  calc
    ∑ h : H, P.delta a h * f h ≤ ∑ h : H, 1 * f h :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (P.delta_le_one a h) (hf.1 h)
    _ = ∑ w : W, ∑ h ∈ P.pathsOf w, f h := by
      simp only [one_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := P.od) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Network.pathsOf_def]
    _ = ∑ w : W, P.demand w := Finset.sum_congr rfl fun w _ => hf.2 w

lemma SUELogitProblem.continuous_inducedLinkFlow (P : SUELogitProblem A W H K) (a : A) :
    Continuous (fun f : H → ℝ => P.inducedLinkFlow f a) := by
  simp_rw [SUELogitProblem.inducedLinkFlow_def]
  exact continuous_finsetSum Finset.univ fun h _ => continuous_const.mul (continuous_apply h)

private def inducedLinkFlowLinear (P : SUELogitProblem A W H K) (a : A) : (H → ℝ) →ₗ[ℝ] ℝ where
  toFun f := P.inducedLinkFlow f a
  map_add' f g := by
    simp only [SUELogitProblem.inducedLinkFlow_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [SUELogitProblem.inducedLinkFlow_def, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring

/-- Multi-attribute link utility `v_a(u) = θ_t t_a(u) + ∑_{k ∈ K} θ_k Z_{a,k}`
(Section 2.2.2, `eq:multi-attribute-sue-logit`). -/
def SUELogitProblem.linkUtility (P : SUELogitProblem A W H K) (a : A) (u : ℝ) : ℝ :=
  P.thetaTime * P.linkTime a u + ∑ k : K, P.thetaExog k * P.exogAttr a k

lemma SUELogitProblem.linkUtility_def (P : SUELogitProblem A W H K) (a : A) (u : ℝ) :
    P.linkUtility a u = P.thetaTime * P.linkTime a u + ∑ k : K, P.thetaExog k * P.exogAttr a k := by
  rfl

lemma SUELogitProblem.linkUtility_continuousOn (P : SUELogitProblem A W H K) (a : A) :
    ContinuousOn (P.linkUtility a) (Set.Ici 0) := by
  change ContinuousOn (fun u => P.linkUtility a u) (Set.Ici 0)
  simp_rw [SUELogitProblem.linkUtility_def]
  exact (continuousOn_const.mul (P.linkTime_cont a)).add continuousOn_const

/-- The SUE-Logit inner maximization objective
`g(f) = ∑_{a ∈ A} ∫_0^{x_a(f)} v_a(u) du - ∑_{h ∈ H} f_h ln f_h`
(Section 2.2.2, Problem `eq:multi-attribute-sue-logit`). -/
noncomputable def SUELogitProblem.sueObjective (P : SUELogitProblem A W H K) (f : H → ℝ) : ℝ :=
  (∑ a : A, ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u) -
    ∑ h : H, f h * Real.log (f h)

lemma SUELogitProblem.sueObjective_def (P : SUELogitProblem A W H K) (f : H → ℝ) :
    P.sueObjective f =
      (∑ a : A, ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u) -
        ∑ h : H, f h * Real.log (f h) := by
  rfl

/-- The equivalent travel-time-unit SUE-Logit minimization objective
`∑_{a ∈ A} ∫_0^{x_a(f)} (v_a(u) / θ_t) du - (1 / θ_t) ∑_{h ∈ H} f_h ln f_h`
(Appendix A.2.3, Problem `eq:multi-attributes-sue-logit-minimization`). -/
noncomputable def SUELogitProblem.sueMinObjective (P : SUELogitProblem A W H K) (f : H → ℝ) : ℝ :=
  (∑ a : A, ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u / P.thetaTime) -
    (1 / P.thetaTime) * ∑ h : H, f h * Real.log (f h)

lemma SUELogitProblem.sueMinObjective_def (P : SUELogitProblem A W H K) (f : H → ℝ) :
    P.sueMinObjective f =
      (∑ a : A, ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u / P.thetaTime) -
        (1 / P.thetaTime) * ∑ h : H, f h * Real.log (f h) := by
  rfl

/-- When `θ_t ≠ 0`, `sueMinObjective f = sueObjective f / θ_t` (Appendix A.2.3). -/
theorem SUELogitProblem.sueMinObjective_eq_div_thetaTime (P : SUELogitProblem A W H K)
    (hθt : P.thetaTime ≠ 0) (f : H → ℝ) :
    P.sueMinObjective f = P.sueObjective f / P.thetaTime := by
  rw [SUELogitProblem.sueMinObjective_def, SUELogitProblem.sueObjective_def]
  have hint : ∀ a : A,
      (∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u / P.thetaTime) =
        (∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u) / P.thetaTime := fun a => by
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  simp_rw [hint, ← Finset.sum_div]
  field_simp [hθt]

/-- When `θ_t < 0`, minimizing `sueMinObjective` on `P.feasibleFlows` is equivalent to maximizing
`sueObjective` on `P.feasibleFlows` (Appendix A.2.3). -/
theorem SUELogitProblem.isMinOn_sueMinObjective_iff_isMaxOn_sueObjective
    (P : SUELogitProblem A W H K) (hθt : P.thetaTime < 0) (f : H → ℝ) :
    IsMinOn P.sueMinObjective P.feasibleFlows f ↔ IsMaxOn P.sueObjective P.feasibleFlows f := by
  have hneg : 0 < -P.thetaTime := neg_pos.mpr hθt
  refine ⟨fun hmin g hg => ?_, fun hmax g hg => ?_⟩
  · have hle : P.sueMinObjective f ≤ P.sueMinObjective g := hmin hg
    rw [P.sueMinObjective_eq_div_thetaTime hθt.ne,
      P.sueMinObjective_eq_div_thetaTime hθt.ne] at hle
    have h1 : P.sueObjective g / (-P.thetaTime) ≤ P.sueObjective f / (-P.thetaTime) := by
      rw [div_neg, div_neg]
      linarith
    exact (div_le_div_iff_of_pos_right hneg).mp h1
  · have hle : P.sueObjective g ≤ P.sueObjective f := hmax hg
    change P.sueMinObjective f ≤ P.sueMinObjective g
    rw [P.sueMinObjective_eq_div_thetaTime hθt.ne,
      P.sueMinObjective_eq_div_thetaTime hθt.ne]
    have h1 : P.sueObjective g / (-P.thetaTime) ≤ P.sueObjective f / (-P.thetaTime) :=
      div_le_div_of_nonneg_right hle hneg.le
    rw [div_neg, div_neg] at h1
    linarith

end SUELogitProblemDefs

section ExistenceAndUniqueness

variable {A W H K : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

/-- Continuity of `f ↦ -P.sueObjective f` on the feasible path-flow polytope `P.feasibleFlows`. -/
theorem SUELogitProblem.continuousOn_neg_sueObjective (P : SUELogitProblem A W H K) :
    ContinuousOn (fun f => -P.sueObjective f) P.feasibleFlows := by
  have heq : (fun f : H → ℝ => -P.sueObjective f) = fun f =>
      (∑ h : H, f h * Real.log (f h)) -
        ∑ a : A, ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u := by
    ext f
    rw [SUELogitProblem.sueObjective_def]
    ring
  rw [heq]
  refine ContinuousOn.sub ?_ (continuousOn_finsetSum Finset.univ fun a _ => ?_)
  · exact (continuous_finsetSum Finset.univ fun h _ =>
      Real.continuous_mul_log.comp (continuous_apply h)).continuousOn
  · exact continuousOn_intervalIntegral_linear_comp (P.linkUtility_continuousOn a)
      (P.continuous_inducedLinkFlow a) fun f hf => P.inducedLinkFlow_nonneg hf a

/-- Continuity of `P.sueObjective` on `P.feasibleFlows`. -/
theorem SUELogitProblem.continuousOn_sueObjective (P : SUELogitProblem A W H K) :
    ContinuousOn P.sueObjective P.feasibleFlows := by
  simpa using P.continuousOn_neg_sueObjective.neg

private lemma sueObjective_split_on_feasible (P : SUELogitProblem A W H K)
    {f : H → ℝ} (hf : f ∈ P.feasibleFlows) :
    -P.sueObjective f =
      (∑ a : A, (-P.thetaTime) * ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkTime a u) +
        (∑ a : A, (-∑ k : K, P.thetaExog k * P.exogAttr a k) * P.inducedLinkFlow f a) +
        (∑ h : H, f h * Real.log (f h)) := by
  rw [SUELogitProblem.sueObjective_def]
  have hint : ∀ a : A,
      (∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u) =
        P.thetaTime * (∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkTime a u) +
          (∑ k : K, P.thetaExog k * P.exogAttr a k) * P.inducedLinkFlow f a := fun a => by
    have hx_nonneg : 0 ≤ P.inducedLinkFlow f a := P.inducedLinkFlow_nonneg hf a
    have hsub : Set.uIcc 0 (P.inducedLinkFlow f a) ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hx_nonneg]
      exact fun _ hx => hx.1
    have hi1 : IntervalIntegrable (fun u => P.thetaTime * P.linkTime a u) volume 0
        (P.inducedLinkFlow f a) :=
      (ContinuousOn.const_mul (P.linkTime_cont a) P.thetaTime |>.mono hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun _ => ∑ k : K, P.thetaExog k * P.exogAttr a k) volume 0
        (P.inducedLinkFlow f a) :=
      intervalIntegrable_const
    simp_rw [SUELogitProblem.linkUtility_def]
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (P.inducedLinkFlow f a)]
  simp_rw [hint, Finset.sum_add_distrib]
  have hs1 : -(∑ a : A, P.thetaTime * ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkTime a u) =
      ∑ a : A, (-P.thetaTime) * ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkTime a u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hs2 : -(∑ a : A, (∑ k : K, P.thetaExog k * P.exogAttr a k) * P.inducedLinkFlow f a) =
      ∑ a : A, (-∑ k : K, P.thetaExog k * P.exogAttr a k) * P.inducedLinkFlow f a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  linarith [hs1, hs2]

private lemma strictConvexOn_sum_mul_log (P : SUELogitProblem A W H K) :
    StrictConvexOn ℝ P.feasibleFlows (fun f : H → ℝ => ∑ h : H, f h * Real.log (f h)) := by
  refine ⟨P.feasibleFlows_convex, fun f hf g hg hne a b ha hb hab => ?_⟩
  have hdiff : ∃ h0 : H, f h0 ≠ g h0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hdiff with ⟨h0, hh0⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ h : H, (a * f h + b * g h) * Real.log (a * f h + b * g h)
      < ∑ h : H, (a * (f h * Real.log (f h)) + b * (g h * Real.log (g h))) := by
        refine Finset.sum_lt_sum ?_ ⟨h0, Finset.mem_univ h0, ?_⟩
        · intro h _
          exact Real.convexOn_mul_log.2 (hf.1 h) (hg.1 h) ha.le hb.le hab
        · exact Real.strictConvexOn_mul_log.2 (hf.1 h0) (hg.1 h0) hh0 ha hb hab
    _ = a * (∑ h : H, f h * Real.log (f h)) + b * (∑ h : H, g h * Real.log (g h)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Strict convexity of `f ↦ -P.sueObjective f` on the feasible path-flow polytope
`P.feasibleFlows` (Proposition `prop:uniqueness-sue-logit-multi-attribute utility function`,
Section 3.2.1). -/
theorem SUELogitProblem.strictConvexOn_neg_sueObjective (P : SUELogitProblem A W H K) :
    StrictConvexOn ℝ P.feasibleFlows (fun f => -P.sueObjective f) := by
  let g1 : (H → ℝ) → ℝ := fun f =>
    (∑ a : A, (-P.thetaTime) * ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkTime a u) +
      (∑ a : A, (-∑ k : K, P.thetaExog k * P.exogAttr a k) * P.inducedLinkFlow f a)
  let g2 : (H → ℝ) → ℝ := fun f => ∑ h : H, f h * Real.log (f h)
  have hg1_conv : ConvexOn ℝ P.feasibleFlows g1 := by
    refine ConvexOn.add ?_ ?_
    · refine convexOn_finsetSum P.feasibleFlows_convex fun a _ => ?_
      have hconv_a : ConvexOn ℝ (Set.Ici 0) (fun u => ∫ s in (0 : ℝ)..u, P.linkTime a s) :=
        convexOn_intervalIntegral_Ici (P.linkTime_mono a) (P.linkTime_cont a)
      have hcomp : ConvexOn ℝ (inducedLinkFlowLinear P a ⁻¹' Set.Ici 0)
          (fun f => ∫ s in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkTime a s) :=
        hconv_a.comp_linearMap (inducedLinkFlowLinear P a)
      have hsub : P.feasibleFlows ⊆ inducedLinkFlowLinear P a ⁻¹' Set.Ici 0 :=
        fun f hf => P.inducedLinkFlow_nonneg hf a
      exact (hcomp.subset hsub P.feasibleFlows_convex).smul (neg_nonneg.mpr P.thetaTime_nonpos)
    · let L : (H → ℝ) →ₗ[ℝ] ℝ :=
        ∑ a : A, (-∑ k : K, P.thetaExog k * P.exogAttr a k) • inducedLinkFlowLinear P a
      have hL_conv : ConvexOn ℝ P.feasibleFlows (fun f => L f) := by
        refine ⟨P.feasibleFlows_convex, fun x _ y _ a b _ _ _ => ?_⟩
        simp only [map_add, map_smul, smul_eq_mul, le_refl]
      simpa [L, inducedLinkFlowLinear] using hL_conv
  have hsum : StrictConvexOn ℝ P.feasibleFlows (g1 + g2) :=
    hg1_conv.add_strictConvexOn (strictConvexOn_sum_mul_log P)
  refine ⟨P.feasibleFlows_convex, fun f hf g hg hne a b ha hb hab => ?_⟩
  have hlt := hsum.2 hf hg hne ha hb hab
  have hadd : a • f + b • g ∈ P.feasibleFlows := P.feasibleFlows_convex hf hg ha.le hb.le hab
  simp only [Pi.add_apply] at hlt
  rw [← sueObjective_split_on_feasible P hadd, ← sueObjective_split_on_feasible P hf,
    ← sueObjective_split_on_feasible P hg] at hlt
  exact hlt

/-- Existence and uniqueness of the optimal path flow `fOpt ∈ P.feasibleFlows` maximizing
`P.sueObjective` (Proposition `prop:uniqueness-sue-logit-multi-attribute utility function`,
Section 3.2.1). -/
theorem SUELogitProblem.existsUnique_isMaxOn_sueObjective (P : SUELogitProblem A W H K) :
    ∃! fOpt : H → ℝ, fOpt ∈ P.feasibleFlows ∧ IsMaxOn P.sueObjective P.feasibleFlows fOpt := by
  obtain ⟨fOpt, hfOpt_mem, hfOpt_min⟩ :=
    P.feasibleFlows_isCompact.exists_isMinOn P.feasibleFlows_nonempty
      P.continuousOn_neg_sueObjective
  refine ⟨fOpt, ⟨hfOpt_mem, fun g hg => neg_le_neg_iff.mp (hfOpt_min hg)⟩, ?_⟩
  rintro g ⟨hg_mem, hg_max⟩
  have hg_min : IsMinOn (fun f => -P.sueObjective f) P.feasibleFlows g :=
    fun f hf => neg_le_neg (hg_max hf)
  exact P.strictConvexOn_neg_sueObjective.eq_of_isMinOn hg_min hfOpt_min hg_mem hfOpt_mem

/-- When `θ_t < 0`, existence and uniqueness of the optimal path flow minimizing
`P.sueMinObjective` on `P.feasibleFlows`. -/
theorem SUELogitProblem.existsUnique_isMinOn_sueMinObjective (P : SUELogitProblem A W H K)
    (hθt : P.thetaTime < 0) :
    ∃! fOpt : H → ℝ, fOpt ∈ P.feasibleFlows ∧ IsMinOn P.sueMinObjective P.feasibleFlows fOpt := by
  simpa only [P.isMinOn_sueMinObjective_iff_isMaxOn_sueObjective hθt] using
    P.existsUnique_isMaxOn_sueObjective

end ExistenceAndUniqueness

section LogitAssignment

private def flowDir {H : Type*} [DecidableEq H] (h₁ h₂ j : H) : ℝ :=
  (if j = h₁ then 1 else 0) - (if j = h₂ then 1 else 0)

private lemma flowDir_apply {H : Type*} [DecidableEq H] (h₁ h₂ j : H) :
    flowDir h₁ h₂ j = (if j = h₁ then 1 else 0) - (if j = h₂ then 1 else 0) := by
  rfl

private lemma flowDir_self_left {H : Type*} [DecidableEq H] {h₁ h₂ : H} (hne : h₁ ≠ h₂) :
    flowDir h₁ h₂ h₁ = 1 := by
  simp [flowDir_apply, hne]

private lemma flowDir_self_right {H : Type*} [DecidableEq H] {h₁ h₂ : H} (hne : h₁ ≠ h₂) :
    flowDir h₁ h₂ h₂ = -1 := by
  simp [flowDir_apply, hne.symm]

private lemma flowDir_of_ne {H : Type*} [DecidableEq H] {h₁ h₂ j : H}
    (hn1 : j ≠ h₁) (hn2 : j ≠ h₂) : flowDir h₁ h₂ j = 0 := by
  simp [flowDir_apply, hn1, hn2]

variable {A W H K : Type*}
  [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

private lemma linkUtility_bound (P : SUELogitProblem A W H K) (a : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc (0 : ℝ) P.totalDemand, |P.linkUtility a u| ≤ C := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((P.linkUtility_continuousOn a).mono fun _ hx => hx.1)
  refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
  exact (Real.norm_eq_abs _ ▸ hC u hu).trans (le_max_left _ _)

private lemma exists_pos_in_pathsOf_of_feasible (P : SUELogitProblem A W H K)
    {f : H → ℝ} (hf : f ∈ P.feasibleFlows) (w : W) :
    ∃ h' ∈ P.pathsOf w, 0 < f h' := by
  by_contra hall
  push Not at hall
  have hzero : ∀ h ∈ P.pathsOf w, f h = 0 := fun h hh => le_antisymm (hall h hh) (hf.1 h)
  have hsum : ∑ h ∈ P.pathsOf w, f h = 0 := Finset.sum_eq_zero hzero
  rw [hf.2 w] at hsum
  exact (P.demand_pos w).ne' hsum

private lemma perturb_mem_feasibleFlows (P : SUELogitProblem A W H K)
    {f : H → ℝ} (hf : f ∈ P.feasibleFlows) {w : W} {h₁ h₂ : H}
    (hh₁ : h₁ ∈ P.pathsOf w) (hh₂ : h₂ ∈ P.pathsOf w) (hne : h₁ ≠ h₂)
    {t : ℝ} (ht₁ : -f h₁ ≤ t) (ht₂ : t ≤ f h₂) :
    f + t • flowDir h₁ h₂ ∈ P.feasibleFlows := by
  refine ⟨fun h => ?_, fun w' => ?_⟩
  · by_cases h1 : h = h₁
    · subst h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, flowDir_self_left hne, mul_one]
      linarith
    · by_cases h2 : h = h₂
      · subst h2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, flowDir_self_right hne, mul_neg,
          mul_one]
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, flowDir_of_ne h1 h2, mul_zero,
          add_zero]
        exact hf.1 h
  · have hdelta : ∀ j : H,
        (f + t • flowDir h₁ h₂) j =
          f j + t * (if j = h₁ then 1 else 0) - t * (if j = h₂ then 1 else 0) := fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, flowDir_apply]
      ring
    simp_rw [hdelta, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum1 : ∑ j ∈ P.pathsOf w', (if j = h₁ then (1 : ℝ) else 0) =
        if h₁ ∈ P.pathsOf w' then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    have hsum2 : ∑ j ∈ P.pathsOf w', (if j = h₂ then (1 : ℝ) else 0) =
        if h₂ ∈ P.pathsOf w' then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    rw [hsum1, hsum2, hf.2 w']
    by_cases hw : w' = w
    · subst hw
      simp [hh₁, hh₂]
    · have hn1 : h₁ ∉ P.pathsOf w' := fun hm => hw ((P.mem_pathsOf.mp hm).symm.trans
        (P.mem_pathsOf.mp hh₁))
      have hn2 : h₂ ∉ P.pathsOf w' := fun hm => hw ((P.mem_pathsOf.mp hm).symm.trans
        (P.mem_pathsOf.mp hh₂))
      simp [hn1, hn2]

/-- At the optimal path flow `fOpt ∈ P.feasibleFlows` maximizing `P.sueObjective`, every path
carries strictly positive flow (`0 < fOpt h`), because `-f_h ln f_h` has infinite upward slope at
`0` (Appendix A.2.4, Eq. `eq:sue-logit-path-flows-solution`). -/
theorem SUELogitProblem.isMaxOn_sueObjective_pos (P : SUELogitProblem A W H K)
    {fOpt : H → ℝ} (hfOpt : fOpt ∈ P.feasibleFlows)
    (hmax : IsMaxOn P.sueObjective P.feasibleFlows fOpt) (h : H) :
    0 < fOpt h := by
  by_contra hle
  have hf0 : fOpt h = 0 := le_antisymm (not_lt.mp hle) (hfOpt.1 h)
  obtain ⟨h', hh', hf'⟩ := exists_pos_in_pathsOf_of_feasible P hfOpt (P.od h)
  have hne : h ≠ h' := by
    intro heq
    subst heq
    linarith
  choose C hC_nonneg hC using fun a : A => linkUtility_bound P a
  let Ctot : ℝ := ∑ a : A, C a
  let b : ℝ := fOpt h'
  let eps : ℝ := min (b / 2) (Real.exp (-Ctot + Real.log b - 1))
  have heps_pos : 0 < eps := lt_min (half_pos hf') (Real.exp_pos _)
  have heps_le_b : eps ≤ b := (min_le_left _ _).trans (by linarith)
  have heps_lt_b : eps < b := (min_le_left _ _).trans_lt (by linarith)
  have heps_le_exp : eps ≤ Real.exp (-Ctot + Real.log b - 1) := min_le_right _ _
  let g : H → ℝ := fOpt + eps • flowDir h h'
  have hg_mem : g ∈ P.feasibleFlows :=
    perturb_mem_feasibleFlows P hfOpt (P.mem_pathsOf_self h) hh' hne
      (by linarith [hf0, heps_pos]) heps_le_b
  have hobj_le : P.sueObjective g ≤ P.sueObjective fOpt := hmax hg_mem
  have hint_diff : ∀ a : A,
      -C a * eps ≤ (∫ u in (0 : ℝ)..(P.inducedLinkFlow g a), P.linkUtility a u) -
        (∫ u in (0 : ℝ)..(P.inducedLinkFlow fOpt a), P.linkUtility a u) := fun a => by
    have hxa : 0 ≤ P.inducedLinkFlow fOpt a := P.inducedLinkFlow_nonneg hfOpt a
    have hxb : 0 ≤ P.inducedLinkFlow g a := P.inducedLinkFlow_nonneg hg_mem a
    have hxa_top : P.inducedLinkFlow fOpt a ≤ P.totalDemand :=
      P.inducedLinkFlow_le_totalDemand hfOpt a
    have hxb_top : P.inducedLinkFlow g a ≤ P.totalDemand :=
      P.inducedLinkFlow_le_totalDemand hg_mem a
    have hint_a : IntervalIntegrable (P.linkUtility a) volume 0 (P.inducedLinkFlow fOpt a) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hxa]
      exact (P.linkUtility_continuousOn a).mono fun _ hx => hx.1
    have hint_ab : IntervalIntegrable (P.linkUtility a) volume
        (P.inducedLinkFlow fOpt a) (P.inducedLinkFlow g a) := by
      refine ContinuousOn.intervalIntegrable ((P.linkUtility_continuousOn a).mono fun u hu => ?_)
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxa.trans h1
      · exact hxb.trans h1
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_a hint_ab
    have hsub_eq : (∫ u in (0 : ℝ)..(P.inducedLinkFlow g a), P.linkUtility a u) -
        (∫ u in (0 : ℝ)..(P.inducedLinkFlow fOpt a), P.linkUtility a u) =
        ∫ u in (P.inducedLinkFlow fOpt a)..(P.inducedLinkFlow g a), P.linkUtility a u := by
      linarith
    rw [hsub_eq]
    have hbound : ‖∫ u in (P.inducedLinkFlow fOpt a)..(P.inducedLinkFlow g a), P.linkUtility a u‖ ≤
        C a * |P.inducedLinkFlow g a - P.inducedLinkFlow fOpt a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      have hu_icc : u ∈ Set.Icc (0 : ℝ) P.totalDemand := by
        rcases Set.mem_uIoc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hxa.trans h1.le, h2.trans hxb_top⟩
        · exact ⟨hxb.trans h1.le, h2.trans hxa_top⟩
      simpa only [Real.norm_eq_abs] using hC a u hu_icc
    have hdx : |P.inducedLinkFlow g a - P.inducedLinkFlow fOpt a| ≤ eps := by
      have hdiff_x : P.inducedLinkFlow g a - P.inducedLinkFlow fOpt a =
          eps * (P.delta a h - P.delta a h') := by
        simp only [SUELogitProblem.inducedLinkFlow_def, g, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, add_sub_cancel_left]
        have hterm_x : ∀ j : H,
            P.delta a j * (eps * flowDir h h' j) =
              (if j = h then P.delta a h * eps else 0) -
                (if j = h' then P.delta a h' * eps else 0) := fun j => by
          rw [flowDir_apply]
          by_cases h1 : j = h
          · subst h1
            simp only [ite_true, hne, ite_false, sub_zero, mul_one]
          · by_cases h2 : j = h'
            · subst h2
              simp only [h1, ite_false, ite_true, zero_sub, mul_neg, mul_one]
            · simp only [h1, h2, ite_false, sub_zero, mul_zero]
        simp only [hterm_x, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [hdiff_x, abs_mul, abs_of_pos heps_pos]
      have hd1 : |P.delta a h - P.delta a h'| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [P.delta_nonneg a h, P.delta_le_one a h,
          P.delta_nonneg a h', P.delta_le_one a h']
      exact mul_le_of_le_one_right heps_pos.le hd1
    have hnorm : |∫ u in (P.inducedLinkFlow fOpt a)..(P.inducedLinkFlow g a), P.linkUtility a u| ≤
        C a * eps := by
      simpa only [Real.norm_eq_abs] using hbound.trans (mul_le_mul_of_nonneg_left hdx (hC_nonneg a))
    linarith [neg_le_of_abs_le hnorm]
  have hent_diff :
      eps * Real.log b - eps * Real.log eps ≤
        (∑ j : H, fOpt j * Real.log (fOpt j)) - ∑ j : H, g j * Real.log (g j) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : H,
        fOpt j * Real.log (fOpt j) - g j * Real.log (g j) =
          if j = h then -(eps * Real.log eps)
          else if j = h' then b * Real.log b - (b - eps) * Real.log (b - eps)
          else 0 := fun j => by
      by_cases hj1 : j = h
      · subst hj1
        have hgj : g j = eps := by simp [g, flowDir_self_left hne, hf0]
        simp [hgj, hf0]
      · by_cases hj2 : j = h'
        · subst hj2
          have hgj : g j = b - eps := by simp [g, flowDir_self_right hne, b, sub_eq_add_neg]
          simp [hgj, hj1, b]
        · have hgj : g j = fOpt j := by simp [g, flowDir_of_ne hj1 hj2]
          simp [hgj, hj1, hj2]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    have hsplit : ∑ j : H, (if j = h then -(eps * Real.log eps)
        else if j = h' then b * Real.log b - (b - eps) * Real.log (b - eps)
        else 0) =
        -(eps * Real.log eps) + (b * Real.log b - (b - eps) * Real.log (b - eps)) := by
      have h1 : (∑ j : H, (if j = h then -(eps * Real.log eps)
          else if j = h' then b * Real.log b - (b - eps) * Real.log (b - eps)
          else 0)) =
          (-(eps * Real.log eps)) + ∑ j ∈ Finset.univ.erase h,
            (if j = h' then b * Real.log b - (b - eps) * Real.log (b - eps) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
        simp only [↓reduceIte, add_right_inj]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [Finset.ne_of_mem_erase hj]
      rw [h1, Finset.sum_ite_eq']
      simp [Finset.mem_erase, hne.symm]
    have hlog_cmp : (b - eps) * Real.log (b - eps) ≤ (b - eps) * Real.log b := by
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (sub_pos.mpr heps_lt_b) (by linarith)) ?_
      linarith
    have hdiff_b : eps * Real.log b ≤ b * Real.log b - (b - eps) * Real.log (b - eps) := by
      linarith
    linarith [hsplit]
  have hobj_pos : eps ≤ P.sueObjective g - P.sueObjective fOpt := by
    rw [SUELogitProblem.sueObjective_def, SUELogitProblem.sueObjective_def]
    have hs_int : -Ctot * eps ≤
        (∑ a : A, ∫ u in (0 : ℝ)..(P.inducedLinkFlow g a), P.linkUtility a u) -
          (∑ a : A, ∫ u in (0 : ℝ)..(P.inducedLinkFlow fOpt a), P.linkUtility a u) := by
      rw [← Finset.sum_sub_distrib]
      calc
        -Ctot * eps = ∑ a : A, -C a * eps := by simp [Ctot, Finset.sum_mul]
        _ ≤ ∑ a : A, ((∫ u in (0 : ℝ)..(P.inducedLinkFlow g a), P.linkUtility a u) -
            (∫ u in (0 : ℝ)..(P.inducedLinkFlow fOpt a), P.linkUtility a u)) :=
          Finset.sum_le_sum fun a _ => hint_diff a
    have hlog_eps : Real.log eps ≤ -Ctot + Real.log b - 1 := by
      calc
        Real.log eps ≤ Real.log (Real.exp (-Ctot + Real.log b - 1)) :=
          Real.log_le_log heps_pos heps_le_exp
        _ = -Ctot + Real.log b - 1 := Real.log_exp _
    have hineq : eps ≤ (-Ctot * eps) + (eps * Real.log b - eps * Real.log eps) := by
      nlinarith
    linarith [hs_int, hent_diff]
  linarith

/-- At the optimal path flow `fOpt ∈ P.feasibleFlows` maximizing `P.sueObjective`, `fOpt`
satisfies the exact multinomial logit fixed-point equation
`fOpt h = q_{od(h)} * softmax(j ↦ ∑ a, δ_{a,j} v_a(x_a(fOpt))) h`
(Section 2.2.2, Eq. `eq:sue-logit-path-flows-solution`, Appendix A.2.4). -/
theorem SUELogitProblem.isMaxOn_sueObjective_eq_softmax (P : SUELogitProblem A W H K)
    {fOpt : H → ℝ} (hfOpt : fOpt ∈ P.feasibleFlows)
    (hmax : IsMaxOn P.sueObjective P.feasibleFlows fOpt) (h : H) :
    fOpt h = P.demand (P.od h) *
      (P.pathsOf (P.od h)).softmax
        (fun j => ∑ a : A, P.delta a j * P.linkUtility a (P.inducedLinkFlow fOpt a)) h := by
  let VOpt : H → ℝ := fun j => ∑ a : A, P.delta a j * P.linkUtility a (P.inducedLinkFlow fOpt a)
  have hpos : ∀ j : H, 0 < fOpt j := P.isMaxOn_sueObjective_pos hfOpt hmax
  have hpair : ∀ {h₁ h₂ : H}, h₁ ∈ P.pathsOf (P.od h) → h₂ ∈ P.pathsOf (P.od h) →
      Real.log (fOpt h₁) - VOpt h₁ = Real.log (fOpt h₂) - VOpt h₂ := by
    intro h₁ h₂ hh₁ hh₂
    by_cases heq : h₁ = h₂
    · subst heq; rfl
    · let m : ℝ := min (fOpt h₁) (fOpt h₂)
      have hm : 0 < m := lt_min (hpos h₁) (hpos h₂)
      let γ : ℝ → H → ℝ := fun t => fOpt + t • flowDir h₁ h₂
      have hmem_nhds : ∀ t ∈ Set.Ioo (-m) m, γ t ∈ P.feasibleFlows := fun t ht =>
        perturb_mem_feasibleFlows P hfOpt hh₁ hh₂ heq
          (by linarith [ht.1, min_le_left (fOpt h₁) (fOpt h₂)])
          (by linarith [ht.2, min_le_right (fOpt h₁) (fOpt h₂)])
      have hloc : IsLocalMax (fun t : ℝ => P.sueObjective (γ t)) 0 := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hm) hm) fun t ht => ?_
        simpa [γ] using hmax (hmem_nhds t ht)
      have hderiv_int : ∀ a : A,
          HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..(P.inducedLinkFlow (γ t) a),
              P.linkUtility a u)
            ((P.delta a h₁ - P.delta a h₂) * P.linkUtility a (P.inducedLinkFlow fOpt a)) 0 := by
        intro a
        have hflow : ∀ t : ℝ,
            P.inducedLinkFlow (γ t) a =
              P.inducedLinkFlow fOpt a + t * (P.delta a h₁ - P.delta a h₂) := fun t => by
          simp only [SUELogitProblem.inducedLinkFlow_def, γ, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, flowDir_apply]
          have heq1 : ∑ x : H, P.delta a x * (fOpt x + t * ((if x = h₁ then 1 else 0) -
              (if x = h₂ then 1 else 0))) =
              (∑ x : H, P.delta a x * fOpt x) +
                t * ∑ x : H, (P.delta a x * (if x = h₁ then 1 else 0) -
                  P.delta a x * (if x = h₂ then 1 else 0)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [heq1, Finset.sum_sub_distrib]
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hflow]
        by_cases hd0 : P.delta a h₁ - P.delta a h₂ = 0
        · simp only [hd0, mul_zero, add_zero, zero_mul]
          exact hasDerivAt_const 0 _
        · have hxa_pos : 0 < P.inducedLinkFlow fOpt a := by
            have hd_cases : P.delta a h₁ = 1 ∨ P.delta a h₂ = 1 := by
              have h1 := P.delta_def a h₁
              have h2 := P.delta_def a h₂
              by_cases b1 : P.inPath a h₁ <;> by_cases b2 : P.inPath a h₂ <;> simp_all
            rcases hd_cases with hd1 | hd2
            · calc
                0 < P.delta a h₁ * fOpt h₁ := by rw [hd1, one_mul]; exact hpos h₁
                _ ≤ ∑ x : H, P.delta a x * fOpt x :=
                  Finset.single_le_sum (fun x _ => mul_nonneg (P.delta_nonneg a x) (hpos x).le)
                    (Finset.mem_univ h₁)
            · calc
                0 < P.delta a h₂ * fOpt h₂ := by rw [hd2, one_mul]; exact hpos h₂
                _ ≤ ∑ x : H, P.delta a x * fOpt x :=
                  Finset.single_le_sum (fun x _ => mul_nonneg (P.delta_nonneg a x) (hpos x).le)
                    (Finset.mem_univ h₂)
          have hI := hasDerivAt_intervalIntegral_Ioi (P.linkUtility_continuousOn a) hxa_pos
          have hlin : HasDerivAt (fun t : ℝ => P.inducedLinkFlow fOpt a +
              t * (P.delta a h₁ - P.delta a h₂)) (P.delta a h₁ - P.delta a h₂) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
              (P.delta a h₁ - P.delta a h₂)).const_add (P.inducedLinkFlow fOpt a)
          have hcomp : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..(P.inducedLinkFlow fOpt a +
              t * (P.delta a h₁ - P.delta a h₂)), P.linkUtility a s)
              ((P.delta a h₁ - P.delta a h₂) * P.linkUtility a (P.inducedLinkFlow fOpt a)) 0 := by
            have h1 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..(P.inducedLinkFlow fOpt a +
                t * (P.delta a h₁ - P.delta a h₂)), P.linkUtility a s)
                (P.linkUtility a (P.inducedLinkFlow fOpt a) *
                  (P.delta a h₁ - P.delta a h₂)) 0 := by
              simpa only [Function.comp_def] using hI.comp_of_eq 0 hlin (by simp)
            exact h1.congr_deriv (mul_comm _ _)
          exact hcomp
      have hderiv_ent :
          HasDerivAt (fun t : ℝ => ∑ j : H, γ t j * Real.log (γ t j))
            (Real.log (fOpt h₁) - Real.log (fOpt h₂)) 0 := by
        have hterm : ∀ j : H,
            HasDerivAt (fun t : ℝ => γ t j * Real.log (γ t j))
              (if j = h₁ then Real.log (fOpt h₁) + 1
               else if j = h₂ then -(Real.log (fOpt h₂) + 1)
               else 0) 0 := fun j => by
          by_cases hj1 : j = h₁
          · subst hj1
            have hγ : ∀ t : ℝ, γ t j = fOpt j + t := fun t => by
              simp [γ, flowDir_apply, heq]
            simp_rw [hγ]
            have hlin : HasDerivAt (fun t : ℝ => fOpt j + t) 1 0 :=
              (hasDerivAt_id' (0 : ℝ)).const_add (fOpt j)
            have hml := (Real.hasDerivAt_mul_log (hpos j).ne').comp_of_eq 0 hlin (by simp)
            simpa only [Function.comp_def, mul_one, ite_true] using hml
          · by_cases hj2 : j = h₂
            · subst hj2
              have hγ : ∀ t : ℝ, γ t j = fOpt j - t := fun t => by
                simp [γ, flowDir_apply, hj1, sub_eq_add_neg]
              simp_rw [hγ]
              have hlin : HasDerivAt (fun t : ℝ => fOpt j - t) (-1) 0 := by
                simpa [sub_eq_add_neg] using (hasDerivAt_id' (0 : ℝ)).neg.const_add (fOpt j)
              have hml := (Real.hasDerivAt_mul_log (hpos j).ne').comp_of_eq 0 hlin (by simp)
              simpa only [Function.comp_def, mul_neg, mul_one, hj1, ite_false, ite_true]
                using hml
            · have hγ : ∀ t : ℝ, γ t j = fOpt j := fun t => by
                simp [γ, flowDir_apply, hj1, hj2]
              simp_rw [hγ]
              simp only [hj1, hj2, ↓reduceIte]
              exact hasDerivAt_const 0 _
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
        refine hsum.congr_deriv ?_
        have hs1 : (∑ j : H, if j = h₁ then Real.log (fOpt h₁) + 1
            else if j = h₂ then -(Real.log (fOpt h₂) + 1) else 0) =
            (Real.log (fOpt h₁) + 1) + ∑ j ∈ Finset.univ.erase h₁,
              if j = h₂ then -(Real.log (fOpt h₂) + 1) else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h₁)]
          simp only [↓reduceIte, add_right_inj]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [Finset.ne_of_mem_erase hj]
        rw [hs1, Finset.sum_ite_eq']
        simp [Ne.symm heq]
        ring
      have hderiv_obj :
          HasDerivAt (fun t : ℝ => P.sueObjective (γ t))
            ((∑ a : A, (P.delta a h₁ - P.delta a h₂) *
                P.linkUtility a (P.inducedLinkFlow fOpt a)) -
              (Real.log (fOpt h₁) - Real.log (fOpt h₂))) 0 := by
        simp_rw [SUELogitProblem.sueObjective_def]
        exact (HasDerivAt.fun_sum fun a _ => hderiv_int a).sub hderiv_ent
      have h0 := hloc.hasDerivAt_eq_zero hderiv_obj
      have hv : ∑ a : A, (P.delta a h₁ - P.delta a h₂) *
          P.linkUtility a (P.inducedLinkFlow fOpt a) = VOpt h₁ - VOpt h₂ := by
        simp only [VOpt, sub_mul, Finset.sum_sub_distrib]
      linarith
  have hexp_eq : ∀ j ∈ P.pathsOf (P.od h),
      fOpt j = (fOpt h / Real.exp (VOpt h)) * Real.exp (VOpt j) := fun j hj => by
    have hlog := hpair hj (P.mem_pathsOf_self h)
    have h1 := congrArg Real.exp hlog
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hpos j), Real.exp_log (hpos h)] at h1
    rw [div_eq_iff (Real.exp_ne_zero _)] at h1
    linarith [h1]
  have hdemand : P.demand (P.od h) =
      (fOpt h / Real.exp (VOpt h)) * ∑ j ∈ P.pathsOf (P.od h), Real.exp (VOpt j) := by
    rw [← hfOpt.2 (P.od h), Finset.sum_congr rfl hexp_eq, ← Finset.mul_sum]
  have hden_pos : 0 < ∑ j ∈ P.pathsOf (P.od h), Real.exp (VOpt j) :=
    Finset.sum_exp_pos (P.pathsOf_nonempty (P.od h)) VOpt
  rw [Finset.softmax_apply]
  have hratio : fOpt h / Real.exp (VOpt h) =
      P.demand (P.od h) / ∑ j ∈ P.pathsOf (P.od h), Real.exp (VOpt j) := by
    rw [hdemand]
    field_simp [hden_pos.ne']
  calc
    fOpt h = (fOpt h / Real.exp (VOpt h)) * Real.exp (VOpt h) := by
      field_simp [(Real.exp_pos (VOpt h)).ne']
    _ = P.demand (P.od h) * (Real.exp (VOpt h) / ∑ j ∈ P.pathsOf (P.od h), Real.exp (VOpt j)) := by
      rw [hratio]
      ring

/-- Corollary for `sueMinObjective` when `θ_t < 0`: its unique minimizer satisfies the exact MNL
logit fixed-point equation `eq:sue-logit-path-flows-solution`. -/
theorem SUELogitProblem.isMinOn_sueMinObjective_eq_softmax (P : SUELogitProblem A W H K)
    (hθt : P.thetaTime < 0) {fOpt : H → ℝ} (hfOpt : fOpt ∈ P.feasibleFlows)
    (hmin : IsMinOn P.sueMinObjective P.feasibleFlows fOpt) (h : H) :
    fOpt h = P.demand (P.od h) *
      (P.pathsOf (P.od h)).softmax
        (fun j => ∑ a : A, P.delta a j * P.linkUtility a (P.inducedLinkFlow fOpt a)) h :=
  P.isMaxOn_sueObjective_eq_softmax hfOpt
    ((P.isMinOn_sueMinObjective_iff_isMaxOn_sueObjective hθt fOpt).mp hmin) h

private lemma linkUtility_zero_of_const (P : SUELogitProblem A W H K)
    {t₀ : A → ℝ} (hconst : ∀ a : A, ∀ u ∈ Set.Ici (0 : ℝ), P.linkTime a u = t₀ a) (a : A) :
    P.linkUtility a 0 = P.thetaTime * t₀ a + ∑ k : K, P.thetaExog k * P.exogAttr a k := by
  rw [SUELogitProblem.linkUtility_def, hconst a 0 Set.self_mem_Ici]

private lemma sueObjective_eq_sum_od_of_const (P : SUELogitProblem A W H K)
    {t₀ : A → ℝ} (hconst : ∀ a : A, ∀ u ∈ Set.Ici (0 : ℝ), P.linkTime a u = t₀ a)
    {f : H → ℝ} (hf : f ∈ P.feasibleFlows) :
    let V₀ : H → ℝ := fun j => ∑ a : A, P.delta a j * P.linkUtility a 0
    let p : H → ℝ := fun j => f j / P.demand (P.od j)
    P.sueObjective f =
      ∑ w : W, (P.demand w *
        (∑ j ∈ P.pathsOf w, p j * V₀ j - ∑ j ∈ P.pathsOf w, p j * Real.log (p j)) -
        P.demand w * Real.log (P.demand w)) := by
  intro V₀ p
  rw [SUELogitProblem.sueObjective_def]
  have hint : ∀ a : A,
      (∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u) =
        P.inducedLinkFlow f a * P.linkUtility a 0 := fun a => by
    have hx_nonneg : 0 ≤ P.inducedLinkFlow f a := P.inducedLinkFlow_nonneg hf a
    have hcongr : Set.EqOn (P.linkUtility a) (fun _ => P.linkUtility a 0)
        (Set.uIcc 0 (P.inducedLinkFlow f a)) := by
      intro u hu
      rw [Set.uIcc_of_le hx_nonneg] at hu
      simp only [SUELogitProblem.linkUtility_def, hconst a u hu.1, hconst a 0 Set.self_mem_Ici]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  have hutil_sum :
      (∑ a : A, ∫ u in (0 : ℝ)..(P.inducedLinkFlow f a), P.linkUtility a u) =
        ∑ w : W, P.demand w * ∑ j ∈ P.pathsOf w, p j * V₀ j := by
    simp_rw [hint, SUELogitProblem.inducedLinkFlow_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hpath : ∑ j : H, ∑ a : A, P.delta a j * f j * P.linkUtility a 0 =
        ∑ j : H, f j * V₀ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [V₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hpath, ← Finset.sum_fiberwise_of_maps_to (g := P.od) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Network.pathsOf_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hq_ne : P.demand w ≠ 0 := (P.demand_pos w).ne'
    have hjw : P.od j = w := by simpa using (Finset.mem_filter.mp hj).2
    simp only [p, hjw]
    field_simp [hq_ne]
  have hent_sum :
      (∑ j : H, f j * Real.log (f j)) =
        ∑ w : W, (P.demand w * ∑ j ∈ P.pathsOf w, p j * Real.log (p j) +
          P.demand w * Real.log (P.demand w)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := P.od) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Network.pathsOf_def]
    have hq_pos : 0 < P.demand w := P.demand_pos w
    have hterm : ∀ j ∈ P.pathsOf w,
        f j * Real.log (f j) =
          P.demand w * (p j * Real.log (p j)) + P.demand w * Real.log (P.demand w) * p j :=
      fun j hj => by
      have hw : P.od j = w := P.mem_pathsOf.mp hj
      by_cases hfj : f j = 0
      · simp [p, hfj]
      · have hpj : p j ≠ 0 := div_ne_zero hfj (hw ▸ hq_pos.ne')
        have hf_eq : f j = P.demand w * p j := by
          simp only [p, hw]
          field_simp [hq_pos.ne']
        conv_lhs => rw [hf_eq]
        rw [Real.log_mul hq_pos.ne' hpj]
        ring
    rw [Finset.sum_congr rfl fun j hj => hterm j (by simpa [Network.pathsOf_def] using hj),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hp_sum : ∑ j ∈ Finset.univ.filter (fun h => P.od h = w), p j = 1 := by
      have hc : ∑ j ∈ Finset.univ.filter (fun h => P.od h = w), p j =
          ∑ j ∈ P.pathsOf w, f j / P.demand w := by
        rw [← Network.pathsOf_def]
        exact Finset.sum_congr rfl fun j hj => by simp [p, P.mem_pathsOf.mp hj]
      rw [hc, ← Finset.sum_div, hf.2 w, div_self hq_pos.ne']
    rw [hp_sum, mul_one]
  rw [hutil_sum, hent_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => by ring

private lemma isSimplexWeightOn_of_feasible (P : SUELogitProblem A W H K)
    {f : H → ℝ} (hf : f ∈ P.feasibleFlows) (w : W) :
    (P.pathsOf w).IsSimplexWeightOn (fun j => f j / P.demand (P.od j)) := by
  refine ⟨fun j _ => div_nonneg (hf.1 j) (P.demand_pos _).le, ?_⟩
  have hc : ∑ j ∈ P.pathsOf w, f j / P.demand (P.od j) = ∑ j ∈ P.pathsOf w, f j / P.demand w :=
    Finset.sum_congr rfl fun j hj => by rw [P.mem_pathsOf.mp hj]
  rw [hc, ← Finset.sum_div, hf.2 w, div_self (P.demand_pos w).ne']

/-- In the uncongested (constant link travel-time) case, the SUE-Logit objective on
`P.feasibleFlows` is directly upper-bounded by the demand-weighted sum of `Finset.logSumExp`
duals (via `Finset.sum_mul_sub_sum_mul_log_le_logSumExp`). -/
theorem SUELogitProblem.sueObjective_le_sum_logSumExp_of_const (P : SUELogitProblem A W H K)
    {t₀ : A → ℝ} (hconst : ∀ a : A, ∀ u ∈ Set.Ici (0 : ℝ), P.linkTime a u = t₀ a)
    {f : H → ℝ} (hf : f ∈ P.feasibleFlows) :
    P.sueObjective f ≤
      ∑ w : W, (P.demand w *
        (P.pathsOf w).logSumExp (fun j => ∑ a : A, P.delta a j * P.linkUtility a 0) -
        P.demand w * Real.log (P.demand w)) := by
  rw [sueObjective_eq_sum_od_of_const P hconst hf]
  refine Finset.sum_le_sum fun w _ => ?_
  refine sub_le_sub_right ?_ _
  refine mul_le_mul_of_nonneg_left ?_ (P.demand_pos w).le
  exact Finset.sum_mul_sub_sum_mul_log_le_logSumExp (isSimplexWeightOn_of_feasible P hf w) _

/-- In the uncongested (constant link travel-time) case,
`Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff` directly characterizes the unique maximizer of
`P.sueObjective` on `P.feasibleFlows` as the closed-form MNL logit flow. -/
theorem SUELogitProblem.isMaxOn_sueObjective_iff_eq_softmax_of_const
    (P : SUELogitProblem A W H K) {t₀ : A → ℝ}
    (hconst : ∀ a : A, ∀ u ∈ Set.Ici (0 : ℝ), P.linkTime a u = t₀ a)
    {f : H → ℝ} (hf : f ∈ P.feasibleFlows) :
    IsMaxOn P.sueObjective P.feasibleFlows f ↔
      ∀ h : H, f h = P.demand (P.od h) *
        (P.pathsOf (P.od h)).softmax (fun j => ∑ a : A, P.delta a j * P.linkUtility a 0) h := by
  let V₀ : H → ℝ := fun j => ∑ a : A, P.delta a j * P.linkUtility a 0
  let fmnl : H → ℝ := fun j => P.demand (P.od j) * (P.pathsOf (P.od j)).softmax V₀ j
  have hfmnl_mem : fmnl ∈ P.feasibleFlows := by
    refine ⟨fun j => mul_nonneg (P.demand_pos _).le (Finset.softmax_nonneg _ _ _), fun w => ?_⟩
    have hc : ∑ j ∈ P.pathsOf w, fmnl j =
        P.demand w * ∑ j ∈ P.pathsOf w, (P.pathsOf w).softmax V₀ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => by simp [fmnl, P.mem_pathsOf.mp hj]
    rw [hc, Finset.sum_softmax (P.pathsOf_nonempty w), mul_one]
  have hfmnl_val : P.sueObjective fmnl =
      ∑ w : W, (P.demand w * (P.pathsOf w).logSumExp V₀ -
        P.demand w * Real.log (P.demand w)) := by
    rw [sueObjective_eq_sum_od_of_const P hconst hfmnl_mem]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 2
    have hq_ne : P.demand w ≠ 0 := (P.demand_pos w).ne'
    have hp : ∀ j ∈ P.pathsOf w, fmnl j / P.demand (P.od j) = (P.pathsOf w).softmax V₀ j :=
      fun j hj => by
      simp only [fmnl, P.mem_pathsOf.mp hj]
      field_simp [hq_ne]
    have hc1 : ∑ j ∈ P.pathsOf w, (fmnl j / P.demand (P.od j)) * V₀ j =
        ∑ j ∈ P.pathsOf w, (P.pathsOf w).softmax V₀ j * V₀ j :=
      Finset.sum_congr rfl fun j hj => by rw [hp j hj]
    have hc2 : ∑ j ∈ P.pathsOf w, (fmnl j / P.demand (P.od j)) *
        Real.log (fmnl j / P.demand (P.od j)) =
        ∑ j ∈ P.pathsOf w, (P.pathsOf w).softmax V₀ j * Real.log ((P.pathsOf w).softmax V₀ j) :=
      Finset.sum_congr rfl fun j hj => by rw [hp j hj]
    rw [hc1, hc2]
    exact (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (Finset.isSimplexWeightOn_softmax (P.pathsOf_nonempty w) V₀) V₀).mpr fun _ _ => rfl
  constructor
  · intro hmax
    have hle1 : P.sueObjective fmnl ≤ P.sueObjective f := hmax hfmnl_mem
    have hle2 : P.sueObjective f ≤ P.sueObjective fmnl :=
      hfmnl_val ▸ P.sueObjective_le_sum_logSumExp_of_const hconst hf
    have heq : P.sueObjective f = P.sueObjective fmnl := le_antisymm hle2 hle1
    rw [hfmnl_val, sueObjective_eq_sum_od_of_const P hconst hf] at heq
    have hterm_le : ∀ w ∈ (Finset.univ : Finset W),
        P.demand w * (∑ j ∈ P.pathsOf w, (f j / P.demand (P.od j)) * V₀ j -
          ∑ j ∈ P.pathsOf w, (f j / P.demand (P.od j)) * Real.log (f j / P.demand (P.od j))) -
          P.demand w * Real.log (P.demand w) ≤
        P.demand w * (P.pathsOf w).logSumExp V₀ - P.demand w * Real.log (P.demand w) :=
      fun w _ => sub_le_sub_right (mul_le_mul_of_nonneg_left
        (Finset.sum_mul_sub_sum_mul_log_le_logSumExp (isSimplexWeightOn_of_feasible P hf w) V₀)
        (P.demand_pos w).le) _
    have hterm_eq : ∀ w ∈ (Finset.univ : Finset W),
        P.demand w * (∑ j ∈ P.pathsOf w, (f j / P.demand (P.od j)) * V₀ j -
          ∑ j ∈ P.pathsOf w, (f j / P.demand (P.od j)) * Real.log (f j / P.demand (P.od j))) -
          P.demand w * Real.log (P.demand w) =
        P.demand w * (P.pathsOf w).logSumExp V₀ - P.demand w * Real.log (P.demand w) :=
      (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq
    intro h
    have hw := hterm_eq (P.od h) (Finset.mem_univ _)
    have hq_ne : P.demand (P.od h) ≠ 0 := (P.demand_pos (P.od h)).ne'
    have hgibbs : ∑ j ∈ P.pathsOf (P.od h), (f j / P.demand (P.od j)) * V₀ j -
        ∑ j ∈ P.pathsOf (P.od h), (f j / P.demand (P.od j)) * Real.log (f j / P.demand (P.od j)) =
        (P.pathsOf (P.od h)).logSumExp V₀ := by
      have hw1 : P.demand (P.od h) *
          (∑ j ∈ P.pathsOf (P.od h), (f j / P.demand (P.od j)) * V₀ j -
            ∑ j ∈ P.pathsOf (P.od h),
              (f j / P.demand (P.od j)) * Real.log (f j / P.demand (P.od j))) =
          P.demand (P.od h) * (P.pathsOf (P.od h)).logSumExp V₀ := by linarith
      exact mul_left_cancel₀ hq_ne hw1
    have hsoft := ((Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (isSimplexWeightOn_of_feasible P hf (P.od h)) V₀).mp hgibbs) h (P.mem_pathsOf_self h)
    calc
      f h = P.demand (P.od h) * (f h / P.demand (P.od h)) := by field_simp [hq_ne]
      _ = P.demand (P.od h) * (P.pathsOf (P.od h)).softmax V₀ h := by rw [hsoft]
  · intro heq g hg
    have hfg : f = fmnl := funext heq
    rw [hfg, hfmnl_val]
    exact P.sueObjective_le_sum_logSumExp_of_const hconst hg

end LogitAssignment

section IllustrativeExample

/-- General two-parallel-link uncongested network (`Fin 2` links, `Unit` O-D pair, `Fin 2` paths,
`Fin 2` attributes `(t, c)`) with travel times `(t₁, t₂)`, monetary costs `(c₁, c₂)`, O-D demand
`q > 0`, observed link subset `obs`, and nonnegative observed counts `xbar`
(Section 1, Figure `fig:illustrative-example`, and Section 2.3.2,
Eqs. `eq:sue-solution-small-uncongested-network` to
`eq:inverse-sue-solution-uncongested-small-network`). -/
def twoLinkLUE (t₁ t₂ c₁ c₂ q : ℝ) (hq : 0 < q) (obs : Finset (Fin 2)) (xbar : Fin 2 → ℝ)
    (hxbar : ∀ a ∈ obs, 0 ≤ xbar a) :
    ExogenousLUE (Fin 2) Unit (Fin 2) (Fin 2) where
  od := fun _ => ()
  paths_nonempty := fun _ => ⟨0, by simp⟩
  inPath := fun a h => decide (a = h)
  obsLinks := obs
  demand := fun _ => q
  demand_pos := fun _ => hq
  obsCount := xbar
  obsCount_nonneg := hxbar
  linkAttr := fun a d => if d = 0 then (if a = 0 then t₁ else t₂) else (if a = 0 then c₁ else c₂)

/-- The illustrative example network of Section 1 (`sec:illustrative-example`,
Eqs. `eq:link-flow-solution-illustrative-example`–`eq:objective-function-illustrative-example`):
equal free-flow travel times `t₁ = t₂ = t₀`, toll `c₁ = 1, c₂ = 0`, single sensor on link `0`
recording `x̄₁ ≥ 0`. -/
def illustrativeLUE (t₀ q xbar₁ : ℝ) (hq : 0 < q) (hxbar₁ : 0 ≤ xbar₁) :
    ExogenousLUE (Fin 2) Unit (Fin 2) (Fin 2) :=
  twoLinkLUE t₀ t₀ 1 0 q hq {0} (fun a => if a = 0 then xbar₁ else 0) (by simp [hxbar₁])

/-- The two-sensor two-parallel-link network of Section 2.3.2
(`sssec:identifiability-illustrative-example`,
Eq. `eq:inverse-sue-solution-uncongested-small-network`) observing both links `(x̄₁, x̄₂)`. -/
def twoSensorTwoLinkLUE (t₁ t₂ c₁ c₂ q xbar₁ xbar₂ : ℝ) (hq : 0 < q)
    (hxbar₁ : 0 ≤ xbar₁) (hxbar₂ : 0 ≤ xbar₂) :
    ExogenousLUE (Fin 2) Unit (Fin 2) (Fin 2) :=
  twoLinkLUE t₁ t₂ c₁ c₂ q hq Finset.univ (fun a => if a = 0 then xbar₁ else xbar₂)
    (by intro a _; fin_cases a <;> simp [hxbar₁, hxbar₂])

private lemma twoLinkLUE_pathsOf (t₁ t₂ c₁ c₂ q : ℝ) (hq : 0 < q) (obs : Finset (Fin 2))
    (xbar : Fin 2 → ℝ) (hxbar : ∀ a ∈ obs, 0 ≤ xbar a) :
    (twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar).pathsOf () = {0, 1} := by
  ext h
  fin_cases h <;> simp [Network.pathsOf_def, twoLinkLUE]

private lemma twoLinkLUE_pathUtility_zero (t₁ t₂ c₁ c₂ q : ℝ) (hq : 0 < q) (obs : Finset (Fin 2))
    (xbar : Fin 2 → ℝ) (hxbar : ∀ a ∈ obs, 0 ≤ xbar a) (θ : Fin 2 → ℝ) :
    (twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar).pathUtility θ 0 = θ 0 * t₁ + θ 1 * c₁ := by
  simp [ExogenousLUE.pathUtility_def, ExogenousLUE.pathAttr_def, Network.delta_def,
    twoLinkLUE, Fin.sum_univ_two]

private lemma twoLinkLUE_pathUtility_one (t₁ t₂ c₁ c₂ q : ℝ) (hq : 0 < q) (obs : Finset (Fin 2))
    (xbar : Fin 2 → ℝ) (hxbar : ∀ a ∈ obs, 0 ≤ xbar a) (θ : Fin 2 → ℝ) :
    (twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar).pathUtility θ 1 = θ 0 * t₂ + θ 1 * c₂ := by
  simp [ExogenousLUE.pathUtility_def, ExogenousLUE.pathAttr_def, Network.delta_def,
    twoLinkLUE, Fin.sum_univ_two]

private lemma mul_sigmoid_log_ratio {q x : ℝ} (hx_pos : 0 < x) (hx_lt : x < q) :
    q * Real.sigmoid (Real.log (x / (q - x))) = x := by
  have hqsub : 0 < q - x := sub_pos.mpr hx_lt
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hx_pos hqsub), inv_div]
  field_simp [hx_pos.ne', hqsub.ne']
  ring

/-- Closed-form sigmoid link-flow formula on link `0` for `twoLinkLUE`
(Section 2.3.2, corrected sign convention matching `eq:link-flow-solution-illustrative-example`). -/
theorem twoLinkLUE_linkFlow_zero (t₁ t₂ c₁ c₂ q : ℝ) (hq : 0 < q) (obs : Finset (Fin 2))
    (xbar : Fin 2 → ℝ) (hxbar : ∀ a ∈ obs, 0 ≤ xbar a) (θ : Fin 2 → ℝ) :
    (twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar).linkFlow θ 0 =
      q * Real.sigmoid (θ 0 * (t₁ - t₂) + θ 1 * (c₁ - c₂)) := by
  let M := twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar
  have hprob : M.pathProb θ 0 = Real.sigmoid (θ 0 * (t₁ - t₂) + θ 1 * (c₁ - c₂)) := by
    have hp := M.pathProb_eq_sigmoid_of_pair θ (h₁ := (0 : Fin 2)) (h₂ := (1 : Fin 2))
      (by decide) (by simpa [M] using twoLinkLUE_pathsOf t₁ t₂ c₁ c₂ q hq obs xbar hxbar)
    rw [twoLinkLUE_pathUtility_zero, twoLinkLUE_pathUtility_one] at hp
    simpa [show (θ 0 * t₁ + θ 1 * c₁) - (θ 0 * t₂ + θ 1 * c₂) =
      θ 0 * (t₁ - t₂) + θ 1 * (c₁ - c₂) by ring] using hp
  rw [ExogenousLUE.linkFlow_def, Fin.sum_univ_two]
  have hd0 : M.delta 0 0 = 1 := by simp [M, Network.delta_def, twoLinkLUE]
  have hd1 : M.delta 0 1 = 0 := by simp [M, Network.delta_def, twoLinkLUE]
  rw [hd0, hd1, one_mul, zero_mul, add_zero]
  change q * M.pathProb θ 0 = _
  rw [hprob]

/-- Closed-form sigmoid link-flow formula on link `1` for `twoLinkLUE`. -/
theorem twoLinkLUE_linkFlow_one (t₁ t₂ c₁ c₂ q : ℝ) (hq : 0 < q) (obs : Finset (Fin 2))
    (xbar : Fin 2 → ℝ) (hxbar : ∀ a ∈ obs, 0 ≤ xbar a) (θ : Fin 2 → ℝ) :
    (twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar).linkFlow θ 1 =
      q * Real.sigmoid (-(θ 0 * (t₁ - t₂) + θ 1 * (c₁ - c₂))) := by
  let M := twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar
  have hprob : M.pathProb θ 1 = Real.sigmoid (-(θ 0 * (t₁ - t₂) + θ 1 * (c₁ - c₂))) := by
    have hpair : M.pathsOf (M.od (1 : Fin 2)) = {1, 0} := by
      have hp := twoLinkLUE_pathsOf t₁ t₂ c₁ c₂ q hq obs xbar hxbar
      simpa [M, twoLinkLUE, Finset.pair_comm] using hp
    have hp := M.pathProb_eq_sigmoid_of_pair θ (h₁ := (1 : Fin 2)) (h₂ := (0 : Fin 2))
      (by decide) hpair
    rw [twoLinkLUE_pathUtility_zero, twoLinkLUE_pathUtility_one] at hp
    simpa [show (θ 0 * t₂ + θ 1 * c₂) - (θ 0 * t₁ + θ 1 * c₁) =
      -(θ 0 * (t₁ - t₂) + θ 1 * (c₁ - c₂)) by ring] using hp
  rw [ExogenousLUE.linkFlow_def, Fin.sum_univ_two]
  have hd0 : M.delta 1 0 = 0 := by simp [M, Network.delta_def, twoLinkLUE]
  have hd1 : M.delta 1 1 = 1 := by simp [M, Network.delta_def, twoLinkLUE]
  rw [hd0, hd1, zero_mul, one_mul, zero_add]
  change q * M.pathProb θ 1 = _
  rw [hprob]

/-- Link-flow conservation `x_1 + x_2 = q` in `twoLinkLUE`. -/
theorem twoLinkLUE_linkFlow_add (t₁ t₂ c₁ c₂ q : ℝ) (hq : 0 < q) (obs : Finset (Fin 2))
    (xbar : Fin 2 → ℝ) (hxbar : ∀ a ∈ obs, 0 ≤ xbar a) (θ : Fin 2 → ℝ) :
    (twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar).linkFlow θ 0 +
      (twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar).linkFlow θ 1 = q := by
  rw [twoLinkLUE_linkFlow_zero, twoLinkLUE_linkFlow_one, Real.sigmoid_neg]
  ring

/-- In the illustrative example (`sec:illustrative-example`,
Eq. `eq:link-flow-solution-illustrative-example`), `x₁(θ_t, θ_c) = q * Real.sigmoid θ_c`. -/
theorem illustrativeLUE_linkFlow_zero (t₀ q xbar₁ : ℝ) (hq : 0 < q) (hxbar₁ : 0 ≤ xbar₁)
    (θ_t θ_c : ℝ) :
    (illustrativeLUE t₀ q xbar₁ hq hxbar₁).linkFlow ![θ_t, θ_c] 0 = q * Real.sigmoid θ_c := by
  rw [illustrativeLUE, twoLinkLUE_linkFlow_zero]
  simp

/-- In the illustrative example (`sec:illustrative-example`,
Eq. `eq:link-flow-solution-illustrative-example`), `x₂(θ_t, θ_c) = q * Real.sigmoid (-θ_c)`. -/
theorem illustrativeLUE_linkFlow_one (t₀ q xbar₁ : ℝ) (hq : 0 < q) (hxbar₁ : 0 ≤ xbar₁)
    (θ_t θ_c : ℝ) :
    (illustrativeLUE t₀ q xbar₁ hq hxbar₁).linkFlow ![θ_t, θ_c] 1 = q * Real.sigmoid (-θ_c) := by
  rw [illustrativeLUE, twoLinkLUE_linkFlow_one]
  simp

/-- Non-identifiability of `θ_t` in the illustrative example (`sec:illustrative-example`):
every predicted link flow is independent of `θ_t`. -/
theorem illustrativeLUE_linkFlow_indep_thetaTime (t₀ q xbar₁ : ℝ) (hq : 0 < q)
    (hxbar₁ : 0 ≤ xbar₁) (θ_t₁ θ_t₂ θ_c : ℝ) (a : Fin 2) :
    (illustrativeLUE t₀ q xbar₁ hq hxbar₁).linkFlow ![θ_t₁, θ_c] a =
      (illustrativeLUE t₀ q xbar₁ hq hxbar₁).linkFlow ![θ_t₂, θ_c] a := by
  fin_cases a <;> simp [illustrativeLUE_linkFlow_zero, illustrativeLUE_linkFlow_one]

/-- Non-identifiability of `θ_t` in the illustrative example: the LUE objective `ℓ` is completely
independent of `θ_t`. -/
theorem illustrativeLUE_lueObjective_indep_thetaTime (t₀ q xbar₁ : ℝ) (hq : 0 < q)
    (hxbar₁ : 0 ≤ xbar₁) (θ_t₁ θ_t₂ θ_c : ℝ) :
    (illustrativeLUE t₀ q xbar₁ hq hxbar₁).lueObjective ![θ_t₁, θ_c] =
      (illustrativeLUE t₀ q xbar₁ hq hxbar₁).lueObjective ![θ_t₂, θ_c] := by
  simp only [ExogenousLUE.lueObjective_def, illustrativeLUE, twoLinkLUE, Finset.sum_singleton]
  have h0 := illustrativeLUE_linkFlow_indep_thetaTime t₀ q xbar₁ hq hxbar₁ θ_t₁ θ_t₂ θ_c 0
  simp only [illustrativeLUE, twoLinkLUE] at h0
  rw [h0]

/-- Vanishing partial derivative with respect to `θ_t` in the illustrative example. -/
theorem illustrativeLUE_partialDeriv_thetaTime_zero (t₀ q xbar₁ : ℝ) (hq : 0 < q)
    (hxbar₁ : 0 ≤ xbar₁) (θ_t θ_c : ℝ) :
    partialDeriv (illustrativeLUE t₀ q xbar₁ hq hxbar₁).lueObjective ![θ_t, θ_c] 0 = 0 := by
  have hconst : coordSlice (illustrativeLUE t₀ q xbar₁ hq hxbar₁).lueObjective ![θ_t, θ_c] 0 =
      fun _ => (illustrativeLUE t₀ q xbar₁ hq hxbar₁).lueObjective ![θ_t, θ_c] := by
    ext t
    have hupd : Function.update ![θ_t, θ_c] 0 t = ![t, θ_c] := by
      ext i
      fin_cases i <;> simp
    rw [coordSlice_apply, hupd]
    exact illustrativeLUE_lueObjective_indep_thetaTime t₀ q xbar₁ hq hxbar₁ t θ_t θ_c
  rw [partialDeriv_def, hconst, deriv_const]

/-- Explicit formula `ℓ(![θ_t, θ_c]) = (q * Real.sigmoid θ_c - x̄₁)^2` for the illustrative
example LUE objective. -/
theorem illustrativeLUE_lueObjective_eq (t₀ q xbar₁ : ℝ) (hq : 0 < q) (hxbar₁ : 0 ≤ xbar₁)
    (θ_t θ_c : ℝ) :
    (illustrativeLUE t₀ q xbar₁ hq hxbar₁).lueObjective ![θ_t, θ_c] =
      (q * Real.sigmoid θ_c - xbar₁) ^ 2 := by
  have h0 := illustrativeLUE_linkFlow_zero t₀ q xbar₁ hq hxbar₁ θ_t θ_c
  simp only [ExogenousLUE.lueObjective_def]
  have hobs : (illustrativeLUE t₀ q xbar₁ hq hxbar₁).obsLinks = {0} := rfl
  have hcnt : (illustrativeLUE t₀ q xbar₁ hq hxbar₁).obsCount 0 = xbar₁ := rfl
  rw [hobs, Finset.sum_singleton, hcnt, h0]

private lemma log_ratio_eq_neg_log {q xbar₁ : ℝ} (hx_pos : 0 < xbar₁) (hx_lt : xbar₁ < q) :
    Real.log (xbar₁ / (q - xbar₁)) = -Real.log (q / xbar₁ - 1) := by
  have hqsub : 0 < q - xbar₁ := sub_pos.mpr hx_lt
  have hratio : q / xbar₁ - 1 = (q - xbar₁) / xbar₁ := by
    field_simp [hx_pos.ne']
  rw [hratio, Real.log_div hqsub.ne' hx_pos.ne', Real.log_div hx_pos.ne' hqsub.ne']
  ring

/-- In the illustrative example (`sec:illustrative-example`), for `x̄₁ ∈ (0, q)`,
`θ_c⋆ = Real.log (x̄₁ / (q - x̄₁)) = -Real.log (q / x̄₁ - 1)` achieves `lueObjective = 0` for
every `θ_t`. Note that Eq. `eq:objective-function-illustrative-example` in `methodology.tex`
(line 52) omits the minus sign and writes `ln(q / x̄₁ - 1)`. -/
theorem illustrativeLUE_lueObjective_opt_eq_zero (t₀ q xbar₁ : ℝ) (hq : 0 < q)
    (hx_pos : 0 < xbar₁) (hx_lt : xbar₁ < q) (θ_t : ℝ) :
    (illustrativeLUE t₀ q xbar₁ hq hx_pos.le).lueObjective
      ![θ_t, Real.log (xbar₁ / (q - xbar₁))] = 0 := by
  rw [illustrativeLUE_lueObjective_eq, mul_sigmoid_log_ratio hx_pos hx_lt, sub_self,
    sq_eq_zero_iff]

/-- Exact global optimality of `-Real.log (q / x̄₁ - 1)` in the illustrative example
(`sec:illustrative-example`), together with the algebraic identity
`Real.log (x̄₁ / (q - x̄₁)) = -Real.log (q / x̄₁ - 1)`. -/
theorem illustrativeLUE_opt_eq_neg_log (t₀ q xbar₁ : ℝ) (hq : 0 < q)
    (hx_pos : 0 < xbar₁) (hx_lt : xbar₁ < q) (θ_t : ℝ) :
    Real.log (xbar₁ / (q - xbar₁)) = -Real.log (q / xbar₁ - 1) ∧
      (illustrativeLUE t₀ q xbar₁ hq hx_pos.le).lueObjective
        ![θ_t, -Real.log (q / xbar₁ - 1)] = 0 := by
  refine ⟨log_ratio_eq_neg_log hx_pos hx_lt, ?_⟩
  rw [← log_ratio_eq_neg_log hx_pos hx_lt]
  exact illustrativeLUE_lueObjective_opt_eq_zero t₀ q xbar₁ hq hx_pos hx_lt θ_t

/-- Global optimality of `![θ_t, Real.log (x̄₁ / (q - x̄₁))]` in `illustrativeLUE`. -/
theorem illustrativeLUE_isMinOn_opt (t₀ q xbar₁ : ℝ) (hq : 0 < q)
    (hx_pos : 0 < xbar₁) (hx_lt : xbar₁ < q) (θ_t : ℝ) :
    IsMinOn (illustrativeLUE t₀ q xbar₁ hq hx_pos.le).lueObjective Set.univ
      ![θ_t, Real.log (xbar₁ / (q - xbar₁))] := by
  intro θ _
  rw [illustrativeLUE_lueObjective_opt_eq_zero t₀ q xbar₁ hq hx_pos hx_lt θ_t]
  exact (illustrativeLUE t₀ q xbar₁ hq hx_pos.le).lueObjective_nonneg θ

/-- Exact characterization of global minimizers in `illustrativeLUE`: `lueObjective ![θ_t, θ_c] = 0`
if and only if `θ_c = Real.log (x̄₁ / (q - x̄₁))`. -/
theorem illustrativeLUE_lueObjective_eq_zero_iff (t₀ q xbar₁ : ℝ) (hq : 0 < q)
    (hx_pos : 0 < xbar₁) (hx_lt : xbar₁ < q) (θ_t θ_c : ℝ) :
    (illustrativeLUE t₀ q xbar₁ hq hx_pos.le).lueObjective ![θ_t, θ_c] = 0 ↔
      θ_c = Real.log (xbar₁ / (q - xbar₁)) := by
  constructor
  · intro h0
    have h0' := h0
    rw [illustrativeLUE_lueObjective_eq, sq_eq_zero_iff, sub_eq_zero] at h0'
    have hopt := illustrativeLUE_lueObjective_opt_eq_zero t₀ q xbar₁ hq hx_pos hx_lt θ_t
    rw [illustrativeLUE_lueObjective_eq, sq_eq_zero_iff, sub_eq_zero] at hopt
    have hsig : Real.sigmoid θ_c = Real.sigmoid (Real.log (xbar₁ / (q - xbar₁))) :=
      mul_left_cancel₀ hq.ne' (h0'.trans hopt.symm)
    exact Real.sigmoid_inj.mp hsig
  · rintro rfl
    exact illustrativeLUE_lueObjective_opt_eq_zero t₀ q xbar₁ hq hx_pos hx_lt θ_t

/-- Sign discrepancy in `methodology.tex` line 52
(Eq. `eq:objective-function-illustrative-example`): the unnegated formula `Real.log (q / x̄₁ - 1)`
fails to minimize the objective whenever `x̄₁ ≠ q / 2`. -/
theorem illustrativeLUE_paper_sign_discrepancy (t₀ q xbar₁ : ℝ) (hq : 0 < q)
    (hx_pos : 0 < xbar₁) (hx_lt : xbar₁ < q) (hne : xbar₁ ≠ q / 2) (θ_t : ℝ) :
    (illustrativeLUE t₀ q xbar₁ hq hx_pos.le).lueObjective
      ![θ_t, Real.log (q / xbar₁ - 1)] ≠ 0 := by
  rw [ne_eq, illustrativeLUE_lueObjective_eq_zero_iff t₀ q xbar₁ hq hx_pos hx_lt,
    log_ratio_eq_neg_log hx_pos hx_lt]
  intro heq
  have hlog0 : Real.log (q / xbar₁ - 1) = 0 := by linarith
  have hpos_arg : 0 < q / xbar₁ - 1 := sub_pos.mpr ((one_lt_div hx_pos).mpr hx_lt)
  have hexp := congrArg Real.exp hlog0
  rw [Real.exp_log hpos_arg, Real.exp_zero] at hexp
  have : xbar₁ = q / 2 := by
    field_simp [hx_pos.ne'] at hexp
    linarith
  exact hne this

/-- Inverse link-flow equation for link `0` in `twoLinkLUE`:
`x₁(![θ_t, θ_c]) = x̄₁ ↔ θ_t * (t₁ - t₂) + θ_c * (c₁ - c₂) = Real.log (x̄₁ / (q - x̄₁))`. -/
theorem twoLinkLUE_linkFlow_zero_eq_iff (t₁ t₂ c₁ c₂ q xbar₁ : ℝ) (hq : 0 < q)
    (hx_pos : 0 < xbar₁) (hx_lt : xbar₁ < q) (obs : Finset (Fin 2)) (xbar : Fin 2 → ℝ)
    (hxbar : ∀ a ∈ obs, 0 ≤ xbar a) (θ_t θ_c : ℝ) :
    (twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar).linkFlow ![θ_t, θ_c] 0 = xbar₁ ↔
      θ_t * (t₁ - t₂) + θ_c * (c₁ - c₂) = Real.log (xbar₁ / (q - xbar₁)) := by
  rw [twoLinkLUE_linkFlow_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsig_val := mul_sigmoid_log_ratio hx_pos hx_lt
  constructor
  · intro heq
    exact Real.sigmoid_inj.mp (mul_left_cancel₀ hq.ne' (heq.trans hsig_val.symm))
  · intro heq
    rw [heq, hsig_val]

/-- Inverse link-flow equation for link `1` in `twoLinkLUE`:
`x₂(![θ_t, θ_c]) = x̄₂ ↔ θ_t * (t₂ - t₁) + θ_c * (c₂ - c₁) = Real.log (x̄₂ / (q - x̄₂))`. -/
theorem twoLinkLUE_linkFlow_one_eq_iff (t₁ t₂ c₁ c₂ q xbar₂ : ℝ) (hq : 0 < q)
    (hx_pos : 0 < xbar₂) (hx_lt : xbar₂ < q) (obs : Finset (Fin 2)) (xbar : Fin 2 → ℝ)
    (hxbar : ∀ a ∈ obs, 0 ≤ xbar a) (θ_t θ_c : ℝ) :
    (twoLinkLUE t₁ t₂ c₁ c₂ q hq obs xbar hxbar).linkFlow ![θ_t, θ_c] 1 = xbar₂ ↔
      θ_t * (t₂ - t₁) + θ_c * (c₂ - c₁) = Real.log (xbar₂ / (q - xbar₂)) := by
  rw [twoLinkLUE_linkFlow_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsig_val := mul_sigmoid_log_ratio hx_pos hx_lt
  have hneg : -(θ_t * (t₁ - t₂) + θ_c * (c₁ - c₂)) = θ_t * (t₂ - t₁) + θ_c * (c₂ - c₁) := by ring
  rw [hneg]
  constructor
  · intro heq
    exact Real.sigmoid_inj.mp (mul_left_cancel₀ hq.ne' (heq.trans hsig_val.symm))
  · intro heq
    rw [heq, hsig_val]

/-- Linear dependence of the two-sensor no-noise inverse system
(`sssec:identifiability-illustrative-example`, Eq.
`eq:inverse-sue-solution-uncongested-small-network`): when `x̄₁, x̄₂ > 0` and `x̄₁ + x̄₂ = q`, the
two equations are exact negatives of one another, so matching sensor `0` is equivalent to matching
sensor `1`. -/
theorem twoSensorTwoLinkLUE_system_dependent (t₁ t₂ c₁ c₂ q xbar₁ xbar₂ : ℝ)
    (hq : 0 < q) (hx₁ : 0 < xbar₁) (hx₂ : 0 < xbar₂) (hsum : xbar₁ + xbar₂ = q)
    (θ_t θ_c : ℝ) :
    (θ_t * (t₂ - t₁) + θ_c * (c₂ - c₁) = -(θ_t * (t₁ - t₂) + θ_c * (c₁ - c₂))) ∧
      (Real.log (xbar₂ / xbar₁) = -Real.log (xbar₁ / xbar₂)) ∧
      ((twoSensorTwoLinkLUE t₁ t₂ c₁ c₂ q xbar₁ xbar₂ hq hx₁.le hx₂.le).linkFlow
          ![θ_t, θ_c] 0 = xbar₁ ↔
        (twoSensorTwoLinkLUE t₁ t₂ c₁ c₂ q xbar₁ xbar₂ hq hx₁.le hx₂.le).linkFlow
          ![θ_t, θ_c] 1 = xbar₂) := by
  have hx₁_lt : xbar₁ < q := by linarith
  have hx₂_lt : xbar₂ < q := by linarith
  have hq1 : q - xbar₁ = xbar₂ := by linarith
  have hq2 : q - xbar₂ = xbar₁ := by linarith
  refine ⟨by ring, ?_, ?_⟩
  · rw [Real.log_div hx₂.ne' hx₁.ne', Real.log_div hx₁.ne' hx₂.ne']
    ring
  · simp only [twoSensorTwoLinkLUE]
    rw [twoLinkLUE_linkFlow_zero_eq_iff t₁ t₂ c₁ c₂ q xbar₁ hq hx₁ hx₁_lt _ _ _ θ_t θ_c,
      twoLinkLUE_linkFlow_one_eq_iff t₁ t₂ c₁ c₂ q xbar₂ hq hx₂ hx₂_lt _ _ _ θ_t θ_c,
      hq1, hq2, Real.log_div hx₁.ne' hx₂.ne', Real.log_div hx₂.ne' hx₁.ne']
    constructor <;> intro h <;> linarith

end IllustrativeExample

section CongestedBPRWitness

/-- Bureau of Public Roads (BPR) link travel-time function
`t(u) = t₀ * (1 + 0.15 * (u / γ) ^ 4)` (`sec:illustrative-example`, `α = 0.15`, `β = 4`). -/
noncomputable def bprLinkTime (t₀ γ u : ℝ) : ℝ :=
  t₀ * (1 + (3 / 20 : ℝ) * (u / γ) ^ 4)

lemma bprLinkTime_def (t₀ γ u : ℝ) :
    bprLinkTime t₀ γ u = t₀ * (1 + (3 / 20 : ℝ) * (u / γ) ^ 4) := by
  rfl

/-- Evaluation of `bprLinkTime`. -/
lemma bprLinkTime_apply (t₀ γ u : ℝ) :
    bprLinkTime t₀ γ u = t₀ * (1 + (3 / 20 : ℝ) * (u / γ) ^ 4) := by
  rfl

private lemma bprLinkTime_monoOn {t₀ γ : ℝ} (ht : 0 ≤ t₀) (hγ : 0 < γ) :
    MonotoneOn (bprLinkTime t₀ γ) (Set.Ici 0) := by
  intro u hu v _ huv
  simp only [bprLinkTime_apply]
  have hdiv : 0 ≤ u / γ := div_nonneg hu hγ.le
  have hpow : (u / γ) ^ 4 ≤ (v / γ) ^ 4 :=
    pow_le_pow_left₀ hdiv (div_le_div_of_nonneg_right huv hγ.le) 4
  gcongr

private lemma bprLinkTime_continuousOn (t₀ γ : ℝ) :
    ContinuousOn (bprLinkTime t₀ γ) (Set.Ici 0) := by
  have hfun : bprLinkTime t₀ γ = fun u => t₀ * (1 + (3 / 20 : ℝ) * (u / γ) ^ 4) := rfl
  rw [hfun]
  exact (continuous_const.mul (continuous_const.add
    (continuous_const.mul ((continuous_id.div_const γ).pow 4)))).continuousOn

/-- Two-parallel-link congested SUE-Logit problem with BPR link travel-time functions
`t_a(u) = t₀_a * (1 + 0.15 * (u / γ_a) ^ 4)`, exogenous monetary costs `(c₁, c₂)`, O-D demand
`q > 0`, and utility coefficients `(θ_t, θ_c)` with `θ_t ≤ 0` (`sec:illustrative-example`,
`ssec:sue-logit-multi-attribute-utility-function`). -/
noncomputable def twoLinkBPRProblem (t₀₁ t₀₂ γ₁ γ₂ c₁ c₂ q θt θc : ℝ)
    (ht₁ : 0 ≤ t₀₁) (ht₂ : 0 ≤ t₀₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hq : 0 < q) (hθt : θt ≤ 0) :
    SUELogitProblem (Fin 2) Unit (Fin 2) Unit where
  od := fun _ => ()
  paths_nonempty := fun _ => ⟨0, by simp⟩
  inPath := fun a h => decide (a = h)
  obsLinks := {0}
  demand := fun _ => q
  demand_pos := fun _ => hq
  obsCount := fun _ => 0
  obsCount_nonneg := by simp
  linkTime := fun a => if a = 0 then bprLinkTime t₀₁ γ₁ else bprLinkTime t₀₂ γ₂
  linkTime_mono := fun a => by
    fin_cases a
    · simpa using bprLinkTime_monoOn ht₁ hγ₁
    · simpa using bprLinkTime_monoOn ht₂ hγ₂
  linkTime_cont := fun a => by
    fin_cases a
    · simpa using bprLinkTime_continuousOn t₀₁ γ₁
    · simpa using bprLinkTime_continuousOn t₀₂ γ₂
  exogAttr := fun a _ => if a = 0 then c₁ else c₂
  thetaTime := θt
  thetaTime_nonpos := hθt
  thetaExog := fun _ => θc

/-- Non-vacuity of `SUELogitProblem` on a non-degenerate congested two-link BPR network
(`t₀ = (1, 2)`, capacities `γ = (10, 15)`, costs `c = (1, 0)`, demand `q = 5`, `θ_t = -1 < 0`,
`θ_c = -1/2`): there exists a unique feasible minimizer of `sueMinObjective`, which is strictly
positive on every path and satisfies the exact multinomial logit fixed-point equation. -/
theorem twoLinkBPRProblem_nonvacuous :
    let P := twoLinkBPRProblem 1 2 10 15 1 0 5 (-1) (-1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ∃! fOpt : Fin 2 → ℝ, fOpt ∈ P.feasibleFlows ∧
      IsMinOn P.sueMinObjective P.feasibleFlows fOpt ∧
      (∀ h : Fin 2, 0 < fOpt h) ∧
      (∀ h : Fin 2, fOpt h = P.demand (P.od h) *
        (P.pathsOf (P.od h)).softmax
          (fun j => ∑ a : Fin 2, P.delta a j * P.linkUtility a (P.inducedLinkFlow fOpt a)) h) := by
  intro P
  have hθt : P.thetaTime < 0 := by norm_num [P, twoLinkBPRProblem]
  obtain ⟨fOpt, ⟨hf_mem, hf_min⟩, hf_uniq⟩ := P.existsUnique_isMinOn_sueMinObjective hθt
  have hf_max : IsMaxOn P.sueObjective P.feasibleFlows fOpt :=
    (P.isMinOn_sueMinObjective_iff_isMaxOn_sueObjective hθt fOpt).mp hf_min
  refine ⟨fOpt, ⟨hf_mem, hf_min, P.isMaxOn_sueObjective_pos hf_mem hf_max,
    P.isMaxOn_sueObjective_eq_softmax hf_mem hf_max⟩, ?_⟩
  rintro g ⟨hg_mem, hg_min, _, _⟩
  exact hf_uniq g ⟨hg_mem, hg_min⟩

end CongestedBPRWitness

end Papers.arxiv_2204_10964
