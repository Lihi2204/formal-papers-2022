module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eike Cramer, Leonard Paeleke, Alexander
   Mitsos, and Manuel Dahmen, "Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for
   Profitable and Reliable Delivery Commitments by Wind Farm Operators", arXiv:2204.02242 (v1),
   https://arxiv.org/abs/2204.02242. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2204_02242.StorageAndCurtailment

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of Optima, Two-Stage Separation, and Convexity for Problem `(WP)` (`arXiv:2204.02242v1`)

Compactness of the feasible bid and battery trajectory sets, existence of global optimal
second-stage and two-stage schedules, two-stage value separation, nonpositivity of the perfect
information profit gap (PIPG), convexity of the feasible region, and concavity of optimal recourse
profits in the day-ahead bid for Problem `(WP)` in Sections 5.1 and 5.3 of Eike Cramer, Leonard
Paeleke, Alexander Mitsos, and Manuel Dahmen, *Normalizing Flow-based Day-Ahead Wind Power Scenario
Generation for Profitable and Reliable Delivery Commitments by Wind Farm Operators*
(`arXiv:2204.02242v1`).

All declarations live in `namespace Papers.arxiv_2204_02242` and use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_02242.isCompact_feasibleBidSet`,
  `Papers.arxiv_2204_02242.isCompact_feasibleBatterySet`,
  `Papers.arxiv_2204_02242.exists_isSecondStageOptimal`,
  `Papers.arxiv_2204_02242.exists_isOptimal`:
  compactness of feasible decision sets and existence of global optima for Problem `(WP)`.
- `Papers.arxiv_2204_02242.optimalScenarioProfit`,
  `Papers.arxiv_2204_02242.optimalObjective`,
  `Papers.arxiv_2204_02242.IsSecondStageOptimal.scenarioProfit_eq_optimalScenarioProfit`,
  `Papers.arxiv_2204_02242.IsSecondStageFeasible.scenarioProfit_le_optimalScenarioProfit`,
  `Papers.arxiv_2204_02242.IsOptimal.objective_eq_optimalObjective`,
  `Papers.arxiv_2204_02242.IsFeasible.objective_le_expected_optimalScenarioProfit`,
  `Papers.arxiv_2204_02242.exists_isFeasible_objective_eq_expected_optimalScenarioProfit`,
  `Papers.arxiv_2204_02242.perfectForesightSpec`,
  `Papers.arxiv_2204_02242.IsWellPosed.perfectForesightSpec`,
  `Papers.arxiv_2204_02242.optimalScenarioProfit_le_perfectForesight`:
  two-stage value separation, perfect-foresight specialization, and nonpositivity of PIPG.
- `Papers.arxiv_2204_02242.SecondStagePlan.convexCombo`,
  `Papers.arxiv_2204_02242.BiddingPlan.convexCombo`,
  `Papers.arxiv_2204_02242.convex_feasibleBidSet`,
  `Papers.arxiv_2204_02242.isSecondStageFeasible_convexCombo`,
  `Papers.arxiv_2204_02242.isFeasible_convexCombo`,
  `Papers.arxiv_2204_02242.scenarioProfit_convexCombo`,
  `Papers.arxiv_2204_02242.objective_convexCombo`,
  `Papers.arxiv_2204_02242.concaveOn_optimalScenarioProfit`,
  `Papers.arxiv_2204_02242.concaveOn_expectedOptimalProfit`:
  convexity of the feasible region and concavity of optimal recourse profits in the day-ahead bid.

## Source correspondence

From `ms.tex`:

- Section 5.1, Problem  (`(WP)`, lines 380–404):
  `isCompact_feasibleBidSet`, `isCompact_feasibleBatterySet`, `exists_isSecondStageOptimal`,
  `exists_isOptimal`, `isFeasible_convexCombo`, `concaveOn_optimalScenarioProfit`,
  `concaveOn_expectedOptimalProfit`.
- Section 5.3, realized profit re-optimization and perfect information profit gap
  (, lines 537–575): `optimalScenarioProfit`, `optimalObjective`,
  `perfectForesightSpec`, `optimalScenarioProfit_le_perfectForesight`.
-/

public section

namespace Papers.arxiv_2204_02242

/-! ### Section 1: Compactness, Existence of Optimal Schedules, and Two-Stage Value -/

private lemma continuous_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have heq : (fun x : X ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_evolveSoc_apply {nT nQ : ℕ} (η δq soc0 : ℝ) (t : Fin nT) (q : Fin nQ) :
    Continuous fun u : (Fin nT → Fin nQ → ℝ) × (Fin nT → Fin nQ → ℝ) ↦
      evolveSoc η δq soc0 u.1 u.2 t q := by
  let U := (Fin nT → Fin nQ → ℝ) × (Fin nT → Fin nQ → ℝ)
  have hfun : (fun u : U ↦ evolveSoc η δq soc0 u.1 u.2 t q) =
      fun u : U ↦ soc0 + ∑ k : Fin (nT * nQ) with k ≤ finProdFinEquiv (t, q),
        let p := finProdFinEquiv.symm k
        η * δq * u.1 p.1 p.2 - (1 / η) * δq * u.2 p.1 p.2 := by
    funext u
    simp only [evolveSoc_def, socDelta_def]
  rw [hfun]
  refine continuous_const.add (continuous_sum_real _ fun k _ ↦ ?_)
  set p := finProdFinEquiv.symm k
  have h1 : Continuous fun u : U ↦ u.1 p.1 p.2 :=
    (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_fst)
  have h2 : Continuous fun u : U ↦ u.2 p.1 p.2 :=
    (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_snd)
  exact (continuous_const.mul h1).sub (continuous_const.mul h2)

/-- The set of feasible first-stage day-ahead bids `[0, bidMax]^{nT}` is compact. -/
theorem isCompact_feasibleBidSet {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) :
    IsCompact (feasibleBidSet spec) := by
  have heq : feasibleBidSet spec = Set.univ.pi (fun _ : Fin nT ↦ Set.Icc 0 spec.bidMax) := by
    ext bid
    simp only [mem_feasibleBidSet, isFeasibleBid_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The reduced set of feasible single-scenario battery trajectories is compact. -/
theorem isCompact_feasibleBatterySet {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) :
    IsCompact (feasibleBatterySet spec) := by
  let U := (Fin nT → Fin nQ → ℝ) × (Fin nT → Fin nQ → ℝ)
  set box1 : Set (Fin nT → Fin nQ → ℝ) :=
    Set.univ.pi (fun _ : Fin nT ↦ Set.univ.pi (fun _ : Fin nQ ↦ Set.Icc 0 spec.rateMax))
  have hbox : IsCompact (box1 ×ˢ box1) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  set termSet : Set U := {u : U | ∀ (ht : 0 < nT) (hq : 0 < nQ),
    evolveSoc spec.η spec.δq spec.soc0 u.1 u.2
      ⟨nT - 1, Nat.sub_lt ht Nat.one_pos⟩ ⟨nQ - 1, Nat.sub_lt hq Nat.one_pos⟩ = spec.soc0}
  have hclosed1 : IsClosed (⋂ t : Fin nT, ⋂ q : Fin nQ,
      (fun u : U ↦ evolveSoc spec.η spec.δq spec.soc0 u.1 u.2 t q) ⁻¹' Set.Icc 0 spec.socMax) :=
    isClosed_iInter fun t ↦ isClosed_iInter fun q ↦
      isClosed_Icc.preimage (continuous_evolveSoc_apply spec.η spec.δq spec.soc0 t q)
  have hclosed2 : IsClosed termSet := by
    by_cases h : 0 < nT ∧ 0 < nQ
    · have heq : termSet = (fun u : U ↦ evolveSoc spec.η spec.δq spec.soc0 u.1 u.2
          ⟨nT - 1, Nat.sub_lt h.1 Nat.one_pos⟩ ⟨nQ - 1, Nat.sub_lt h.2 Nat.one_pos⟩) ⁻¹'
          {spec.soc0} := by ext u; simp [termSet, h.1, h.2]
      rw [heq]
      exact isClosed_singleton.preimage (continuous_evolveSoc_apply spec.η spec.δq spec.soc0 _ _)
    · have heq : termSet = Set.univ := by
        ext u; simp only [termSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro ht hq; exact (h ⟨ht, hq⟩).elim
      rw [heq]; exact isClosed_univ
  have hset : feasibleBatterySet spec = (box1 ×ˢ box1) ∩
      ((⋂ t : Fin nT, ⋂ q : Fin nQ,
        (fun u : U ↦ evolveSoc spec.η spec.δq spec.soc0 u.1 u.2 t q) ⁻¹' Set.Icc 0 spec.socMax) ∩
        termSet) := by
    ext u
    rw [mem_feasibleBatterySet]
    simp only [box1, Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Icc, Set.mem_iInter, Set.mem_preimage, and_assoc]
    rfl
  rw [hset]; exact hbox.inter_right (hclosed1.inter hclosed2)

private lemma zero_mem_feasibleBatterySet {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) :
    ((fun (_ : Fin nT) (_ : Fin nQ) ↦ (0 : ℝ)),
      (fun (_ : Fin nT) (_ : Fin nQ) ↦ (0 : ℝ))) ∈ feasibleBatterySet spec := by
  have hzero : ∀ (t : Fin nT) (q : Fin nQ),
      evolveSoc spec.η spec.δq spec.soc0
        (fun (_ : Fin nT) (_ : Fin nQ) ↦ (0 : ℝ))
        (fun (_ : Fin nT) (_ : Fin nQ) ↦ (0 : ℝ)) t q = spec.soc0 :=
    fun _ _ ↦ by simp [evolveSoc_def, socDelta_def]
  rw [mem_feasibleBatterySet]
  exact ⟨fun _ _ ↦ ⟨le_rfl, hspec.rateMax_nonneg⟩, fun _ _ ↦ ⟨le_rfl, hspec.rateMax_nonneg⟩,
    fun t q ↦ by rw [hzero t q]; exact ⟨hspec.soc0_nonneg, hspec.soc0_le_socMax⟩,
    fun _ _ ↦ hzero _ _⟩

private lemma secondStageFeasible_mem_feasibleBatterySet {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} {prod_s : Fin nT → Fin nQ → ℝ} {bid : Fin nT → ℝ}
    {y : SecondStagePlan nT nQ} (hy : IsSecondStageFeasible spec prod_s bid y) :
    (y.pIn, y.pOut) ∈ feasibleBatterySet spec := by
  have hsoc := soc_eq_evolveSoc spec.η spec.δq spec.soc0 y.pIn y.pOut y.soc hy.soc_recurrence
  rw [mem_feasibleBatterySet]
  exact ⟨fun t q ↦ ⟨hy.pIn_nonneg t q, hy.pIn_le_rateMax t q⟩,
    fun t q ↦ ⟨hy.pOut_nonneg t q, hy.pOut_le_rateMax t q⟩,
    fun t q ↦ by rw [← hsoc t q]; exact ⟨hy.soc_nonneg t q, hy.soc_le_socMax t q⟩,
    fun ht hq ↦ by rw [← hsoc _ _]; exact hy.soc_terminal ht hq⟩

private noncomputable def secondStageOfBattery {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ)
    (u : (Fin nT → Fin nQ → ℝ) × (Fin nT → Fin nQ → ℝ)) : SecondStagePlan nT nQ :=
  ⟨u.1, u.2, evolveSoc spec.η spec.δq spec.soc0 u.1 u.2,
    fun t ↦ max 0 (shortfall spec prod_s bid u.1 u.2 t)⟩

private lemma isSecondStageFeasible_ofBattery {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} {prod_s : Fin nT → Fin nQ → ℝ} {bid : Fin nT → ℝ}
    {u : (Fin nT → Fin nQ → ℝ) × (Fin nT → Fin nQ → ℝ)} (hu : u ∈ feasibleBatterySet spec) :
    IsSecondStageFeasible spec prod_s bid (secondStageOfBattery spec prod_s bid u) := by
  rw [mem_feasibleBatterySet] at hu
  exact ⟨fun t q ↦ evolveSoc_recurrence spec.η spec.δq spec.soc0 u.1 u.2 t q,
    fun ht hq ↦ hu.2.2.2 ht hq, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_left _ _,
    fun t q ↦ (hu.1 t q).1, fun t q ↦ (hu.1 t q).2,
    fun t q ↦ (hu.2.1 t q).1, fun t q ↦ (hu.2.1 t q).2,
    fun t q ↦ (hu.2.2.1 t q).1, fun t q ↦ (hu.2.2.1 t q).2⟩

/-- Existence of a global optimal second-stage recourse plan for every `(prod_s, bid)`. -/
theorem exists_isSecondStageOptimal {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ) :
    ∃ y : SecondStagePlan nT nQ, IsSecondStageOptimal spec prod_s bid y := by
  let U := (Fin nT → Fin nQ → ℝ) × (Fin nT → Fin nQ → ℝ)
  let f : U → ℝ := fun u ↦ scenarioProfit spec bid (secondStageOfBattery spec prod_s bid u)
  have hf_eq : f = fun u : U ↦ bidRevenue spec bid - ∑ t : Fin nT, spec.ω * |spec.price t| *
      max 0 (spec.δh * bid t - spec.δq * ∑ q : Fin nQ, (prod_s t q + u.2 t q - u.1 t q)) := by
    funext u
    simp only [f, scenarioProfit_def, scenarioPenalty_def, secondStageOfBattery, shortfall_def,
      deliveredEnergy_def]
  have hf : Continuous f := by
    rw [hf_eq]
    refine continuous_const.sub (continuous_sum_real _ fun t _ ↦ continuous_const.mul ?_)
    refine continuous_const.max (continuous_const.sub (continuous_const.mul ?_))
    refine continuous_sum_real _ fun q _ ↦ ?_
    have h1 : Continuous fun u : U ↦ u.1 t q :=
      (continuous_apply q).comp ((continuous_apply t).comp continuous_fst)
    have h2 : Continuous fun u : U ↦ u.2 t q :=
      (continuous_apply q).comp ((continuous_apply t).comp continuous_snd)
    exact (continuous_const.add h2).sub h1
  obtain ⟨uStar, huStar, hmax⟩ := (isCompact_feasibleBatterySet spec).exists_isMaxOn
    ⟨_, zero_mem_feasibleBatterySet hspec⟩ hf.continuousOn
  refine ⟨secondStageOfBattery spec prod_s bid uStar,
    isSecondStageFeasible_ofBattery huStar, fun y hy ↦ ?_⟩
  have htight : scenarioProfit spec bid y ≤ f (y.pIn, y.pOut) := by
    dsimp only [f, secondStageOfBattery]
    rw [scenarioProfit_def, scenarioProfit_def, scenarioPenalty_def, scenarioPenalty_def]
    have hpen : ∑ t : Fin nT, spec.ω * |spec.price t| *
        max 0 (shortfall spec prod_s bid y.pIn y.pOut t) ≤
        ∑ t : Fin nT, spec.ω * |spec.price t| * y.negImb t :=
      Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
        (max_le (hy.negImb_nonneg t) (hy.shortfall_le_negImb t))
        (mul_nonneg (le_of_lt hspec.ω_pos) (abs_nonneg (spec.price t)))
    linarith
  exact le_trans htight (hmax (secondStageFeasible_mem_feasibleBatterySet hy))

/-- Existence of a global optimal two-stage bidding plan for every well-posed instance of `(WP)`. -/
theorem exists_isOptimal {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) : ∃ x : BiddingPlan nS nT nQ, IsOptimal spec x := by
  let V := (Fin nT → ℝ) × (Fin nS → (Fin nT → Fin nQ → ℝ) × (Fin nT → Fin nQ → ℝ))
  set K : Set V := feasibleBidSet spec ×ˢ Set.univ.pi (fun _ : Fin nS ↦ feasibleBatterySet spec)
  have hK_compact : IsCompact K := (isCompact_feasibleBidSet spec).prod
    (isCompact_univ_pi fun _ ↦ isCompact_feasibleBatterySet spec)
  have hK_nonempty : K.Nonempty :=
    ⟨(fun _ ↦ 0, fun _ ↦ (fun _ _ ↦ 0, fun _ _ ↦ 0)),
      ⟨fun _ ↦ ⟨le_rfl, hspec.bidMax_nonneg⟩, fun _ _ ↦ zero_mem_feasibleBatterySet hspec⟩⟩
  let toPlan : V → BiddingPlan nS nT nQ :=
    fun v ↦ BiddingPlan.ofStages v.1 (fun s ↦ secondStageOfBattery spec (spec.prod s) v.1 (v.2 s))
  let F : V → ℝ := fun v ↦ objective spec (toPlan v)
  have hF_eq : F = fun v : V ↦ ∑ t : Fin nT, (spec.price t * v.1 t * spec.δh -
      spec.ω * |spec.price t| * ∑ s : Fin nS, spec.prob s *
        max 0 (spec.δh * v.1 t - spec.δq *
          ∑ q : Fin nQ, (spec.prod s t q + (v.2 s).2 t q - (v.2 s).1 t q))) := by
    funext v
    simp only [F, toPlan, objective_def, BiddingPlan.ofStages_bid, BiddingPlan.ofStages_negImb,
      secondStageOfBattery, shortfall_def, deliveredEnergy_def]
  have hF : Continuous F := by
    rw [hF_eq]
    refine continuous_sum_real _ fun t _ ↦ ?_
    have hbid : Continuous fun v : V ↦ v.1 t := (continuous_apply t).comp continuous_fst
    refine ((continuous_const.mul hbid).mul continuous_const).sub
      (continuous_const.mul (continuous_sum_real _ fun s _ ↦ continuous_const.mul ?_))
    refine continuous_const.max
      ((continuous_const.mul hbid).sub (continuous_const.mul (continuous_sum_real _ fun q _ ↦ ?_)))
    have hpIn : Continuous fun v : V ↦ (v.2 s).1 t q := (continuous_apply q).comp
      ((continuous_apply t).comp (continuous_fst.comp ((continuous_apply s).comp continuous_snd)))
    have hpOut : Continuous fun v : V ↦ (v.2 s).2 t q := (continuous_apply q).comp
      ((continuous_apply t).comp (continuous_snd.comp ((continuous_apply s).comp continuous_snd)))
    exact (continuous_const.add hpOut).sub hpIn
  obtain ⟨vStar, hvStar, hmax⟩ := hK_compact.exists_isMaxOn hK_nonempty hF.continuousOn
  refine ⟨toPlan vStar, ⟨fun t ↦ (hvStar.1 t).1, fun t ↦ (hvStar.1 t).2,
    fun s ↦ isSecondStageFeasible_ofBattery (hvStar.2 s (Set.mem_univ _))⟩, fun x hx ↦ ?_⟩
  have hmem : (x.bid, fun s ↦ (x.pIn s, x.pOut s)) ∈ K :=
    ⟨fun t ↦ ⟨hx.bid_nonneg t, hx.bid_le_bidMax t⟩,
      fun s _ ↦ secondStageFeasible_mem_feasibleBatterySet (hx.stage2 s)⟩
  have htight_eq : objective spec (tightenImb spec x) = F (x.bid, fun s ↦ (x.pIn s, x.pOut s)) := by
    simp only [F, toPlan, objective_def, tightenImb_bid, tightenImb_negImb,
      BiddingPlan.ofStages_bid, BiddingPlan.ofStages_negImb, secondStageOfBattery]
  exact le_trans (objective_le_tightenImb hspec hx) (htight_eq ▸ hmax hmem)

/-- Optimal single-scenario realized profit given wind realization `prod_s` and bid `bid`. -/
noncomputable def optimalScenarioProfit {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ y : SecondStagePlan nT nQ,
    IsSecondStageFeasible spec prod_s bid y ∧ r = scenarioProfit spec bid y}

/-- Definitional unfolding of `optimalScenarioProfit`. -/
theorem optimalScenarioProfit_def {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ) :
    optimalScenarioProfit spec prod_s bid =
      sSup {r : ℝ | ∃ y : SecondStagePlan nT nQ,
        IsSecondStageFeasible spec prod_s bid y ∧ r = scenarioProfit spec bid y} := by
  simp only [optimalScenarioProfit]

/-- Optimal expected profit of Problem `(WP)`. -/
noncomputable def optimalObjective {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) : ℝ :=
  sSup {r : ℝ | ∃ x : BiddingPlan nS nT nQ, IsFeasible spec x ∧ r = objective spec x}

/-- Definitional unfolding of `optimalObjective`. -/
theorem optimalObjective_def {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) :
    optimalObjective spec =
      sSup {r : ℝ | ∃ x : BiddingPlan nS nT nQ, IsFeasible spec x ∧ r = objective spec x} := by
  simp only [optimalObjective]

/-- Every optimal second-stage plan attains `optimalScenarioProfit`. -/
theorem IsSecondStageOptimal.scenarioProfit_eq_optimalScenarioProfit {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} {prod_s : Fin nT → Fin nQ → ℝ} {bid : Fin nT → ℝ}
    {y : SecondStagePlan nT nQ} (hy : IsSecondStageOptimal spec prod_s bid y) :
    scenarioProfit spec bid y = optimalScenarioProfit spec prod_s bid := by
  rw [optimalScenarioProfit_def]; apply le_antisymm
  · exact le_csSup ⟨scenarioProfit spec bid y, by rintro r ⟨y', hy', rfl⟩; exact hy.2 y' hy'⟩
      ⟨y, hy.1, rfl⟩
  · exact csSup_le ⟨scenarioProfit spec bid y, y, hy.1, rfl⟩
      (by rintro r ⟨y', hy', rfl⟩; exact hy.2 y' hy')

/-- Every feasible second-stage plan earns at most `optimalScenarioProfit`. -/
theorem IsSecondStageFeasible.scenarioProfit_le_optimalScenarioProfit {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {prod_s : Fin nT → Fin nQ → ℝ} {bid : Fin nT → ℝ} {y : SecondStagePlan nT nQ}
    (hy : IsSecondStageFeasible spec prod_s bid y) :
    scenarioProfit spec bid y ≤ optimalScenarioProfit spec prod_s bid := by
  obtain ⟨yStar, hyStar⟩ := exists_isSecondStageOptimal hspec prod_s bid
  rw [← hyStar.scenarioProfit_eq_optimalScenarioProfit]; exact hyStar.2 y hy

/-- Every optimal two-stage plan attains `optimalObjective`. -/
theorem IsOptimal.objective_eq_optimalObjective {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} {x : BiddingPlan nS nT nQ} (hx : IsOptimal spec x) :
    objective spec x = optimalObjective spec := by
  rw [optimalObjective_def]; apply le_antisymm
  · exact le_csSup ⟨objective spec x, by rintro r ⟨x', hx', rfl⟩; exact hx.2 x' hx'⟩ ⟨x, hx.1, rfl⟩
  · exact csSup_le ⟨objective spec x, x, hx.1, rfl⟩ (by rintro r ⟨x', hx', rfl⟩; exact hx.2 x' hx')

/-- Every feasible two-stage plan earns at most the expected optimal second-stage profit. -/
theorem IsFeasible.objective_le_expected_optimalScenarioProfit {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) :
    objective spec x ≤
      ∑ s : Fin nS, spec.prob s * optimalScenarioProfit spec (spec.prod s) x.bid := by
  rw [objective_eq_expected_scenarioProfit spec hspec.sum_prob_eq_one]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left ((hx.stage2 s).scenarioProfit_le_optimalScenarioProfit hspec)
      (hspec.prob_nonneg s)

/-- Two-stage separation: every feasible bid extends to a plan achieving expected
`optimalScenarioProfit`. -/
theorem exists_isFeasible_objective_eq_expected_optimalScenarioProfit {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {bid : Fin nT → ℝ} (hbid : IsFeasibleBid spec bid) :
    ∃ x : BiddingPlan nS nT nQ, IsFeasible spec x ∧ x.bid = bid ∧
      objective spec x =
        ∑ s : Fin nS, spec.prob s * optimalScenarioProfit spec (spec.prod s) bid := by
  choose stage2 hstage2 using fun s : Fin nS ↦ exists_isSecondStageOptimal hspec (spec.prod s) bid
  refine ⟨BiddingPlan.ofStages bid stage2,
    ⟨fun t ↦ (hbid t).1, fun t ↦ (hbid t).2, fun s ↦ (hstage2 s).1⟩, rfl, ?_⟩
  rw [objective_eq_expected_scenarioProfit spec hspec.sum_prob_eq_one]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [BiddingPlan.ofStages_bid, BiddingPlan.scenarioPlan_ofStages,
    (hstage2 s).scenarioProfit_eq_optimalScenarioProfit]

/-- Single-scenario perfect-foresight specification for wind realization `prod_real`
(Section 5.3). -/
@[expose] def perfectForesightSpec {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_real : Fin nT → Fin nQ → ℝ) : WindProducerSpec 1 nT nQ :=
  ⟨spec.δh, spec.δq, spec.η, spec.price, spec.ω, fun _ ↦ 1, spec.bidMax, spec.rateMax,
    fun _ ↦ prod_real, spec.socMax, spec.soc0⟩

/-- Perfect-foresight specialization preserves physical well-posedness. -/
theorem IsWellPosed.perfectForesightSpec {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) (prod_real : Fin nT → Fin nQ → ℝ) :
    IsWellPosed (Papers.arxiv_2204_02242.perfectForesightSpec spec prod_real) :=
  ⟨hspec.δh_pos, hspec.δq_pos, hspec.η_pos, hspec.η_lt_one, hspec.ω_pos, hspec.bidMax_nonneg,
    hspec.rateMax_nonneg, hspec.soc0_nonneg, hspec.soc0_le_socMax, fun _ ↦ zero_le_one,
    by simp [Papers.arxiv_2204_02242.perfectForesightSpec]⟩

/-- Nonpositivity of the perfect information profit gap (PIPG, Section 5.3): actual re-optimized
profit under any feasible bid never exceeds the perfect-foresight optimal profit. -/
theorem optimalScenarioProfit_le_perfectForesight {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    (prod_real : Fin nT → Fin nQ → ℝ) {bid : Fin nT → ℝ} (hbid : IsFeasibleBid spec bid) :
    optimalScenarioProfit spec prod_real bid ≤
      optimalObjective (perfectForesightSpec spec prod_real) := by
  obtain ⟨yStar, hyStar⟩ := exists_isSecondStageOptimal hspec prod_real bid
  have hPF := hspec.perfectForesightSpec prod_real
  obtain ⟨xPF, hxPF⟩ := exists_isOptimal hPF
  rw [← hyStar.scenarioProfit_eq_optimalScenarioProfit, ← hxPF.objective_eq_optimalObjective]
  let xCand : BiddingPlan 1 nT nQ := BiddingPlan.ofStages bid (fun _ ↦ yStar)
  have hxCand_feas : IsFeasible (perfectForesightSpec spec prod_real) xCand :=
    ⟨fun t ↦ (hbid t).1, fun t ↦ (hbid t).2, fun _ ↦
      ⟨hyStar.1.soc_recurrence, hyStar.1.soc_terminal, hyStar.1.shortfall_le_negImb,
        hyStar.1.negImb_nonneg, hyStar.1.pIn_nonneg, hyStar.1.pIn_le_rateMax,
        hyStar.1.pOut_nonneg, hyStar.1.pOut_le_rateMax, hyStar.1.soc_nonneg,
        hyStar.1.soc_le_socMax⟩⟩
  have hobj_eq :
      objective (perfectForesightSpec spec prod_real) xCand = scenarioProfit spec bid yStar := by
    rw [objective_eq_expected_scenarioProfit _ hPF.sum_prob_eq_one]
    simp [perfectForesightSpec, xCand, scenarioProfit_def, bidRevenue_def, scenarioPenalty_def]
  rw [← hobj_eq]; exact hxPF.2 xCand hxCand_feas

/-! ### Section 2: Convexity of Feasible Region and Concavity of Recourse Profit -/

/-- Pointwise convex combination of two second-stage recourse plans. -/
@[expose] def SecondStagePlan.convexCombo {nT nQ : ℕ} (a b : ℝ)
    (y₁ y₂ : SecondStagePlan nT nQ) : SecondStagePlan nT nQ :=
  ⟨fun t q ↦ a * y₁.pIn t q + b * y₂.pIn t q, fun t q ↦ a * y₁.pOut t q + b * y₂.pOut t q,
    fun t q ↦ a * y₁.soc t q + b * y₂.soc t q, fun t ↦ a * y₁.negImb t + b * y₂.negImb t⟩

/-- Pointwise convex combination of two complete two-stage bidding plans. -/
@[expose] def BiddingPlan.convexCombo {nS nT nQ : ℕ} (a b : ℝ)
    (x₁ x₂ : BiddingPlan nS nT nQ) : BiddingPlan nS nT nQ :=
  ⟨fun t ↦ a * x₁.bid t + b * x₂.bid t,
    fun s t q ↦ a * x₁.pIn s t q + b * x₂.pIn s t q,
    fun s t q ↦ a * x₁.pOut s t q + b * x₂.pOut s t q,
    fun s t q ↦ a * x₁.soc s t q + b * x₂.soc s t q,
    fun s t ↦ a * x₁.negImb s t + b * x₂.negImb s t⟩

private lemma convexCombo_le_bound {a b x y M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ M) (hy : y ≤ M) : a * x + b * y ≤ M := by
  calc a * x + b * y ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * M := by ring
    _ = M := by rw [hab, one_mul]

/-- The set of feasible first-stage day-ahead bids is convex. -/
theorem convex_feasibleBidSet {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) :
    Convex ℝ (feasibleBidSet spec) := fun _ h₁ _ h₂ _ _ ha hb hab t ↦
  ⟨add_nonneg (mul_nonneg ha (h₁ t).1) (mul_nonneg hb (h₂ t).1),
    convexCombo_le_bound ha hb hab (h₁ t).2 (h₂ t).2⟩

private lemma prevSoc_convexCombo {nT nQ : ℕ} (soc0 a b : ℝ) (hab : a + b = 1)
    (soc₁ soc₂ : Fin nT → Fin nQ → ℝ) (t : Fin nT) (q : Fin nQ) :
    prevSoc soc0 (fun t' q' ↦ a * soc₁ t' q' + b * soc₂ t' q') t q =
      a * prevSoc soc0 soc₁ t q + b * prevSoc soc0 soc₂ t q := by
  simp only [prevSoc_def]; split_ifs <;> [rfl; rfl; linear_combination soc0 * hab.symm]

/-- Joint convexity of the second-stage feasible set in `(bid, y)`. -/
theorem isSecondStageFeasible_convexCombo {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} {prod_s : Fin nT → Fin nQ → ℝ}
    {bid₁ bid₂ : Fin nT → ℝ} {y₁ y₂ : SecondStagePlan nT nQ}
    (hy₁ : IsSecondStageFeasible spec prod_s bid₁ y₁)
    (hy₂ : IsSecondStageFeasible spec prod_s bid₂ y₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsSecondStageFeasible spec prod_s (fun t ↦ a * bid₁ t + b * bid₂ t)
      (SecondStagePlan.convexCombo a b y₁ y₂) where
  soc_recurrence t q := by
    change a * y₁.soc t q + b * y₂.soc t q =
      prevSoc spec.soc0 (fun t' q' ↦ a * y₁.soc t' q' + b * y₂.soc t' q') t q +
        socDelta spec.η spec.δq (a * y₁.pIn t q + b * y₂.pIn t q)
          (a * y₁.pOut t q + b * y₂.pOut t q)
    rw [prevSoc_convexCombo spec.soc0 a b hab y₁.soc y₂.soc t q,
      hy₁.soc_recurrence t q, hy₂.soc_recurrence t q, socDelta_def, socDelta_def, socDelta_def]
    ring
  soc_terminal ht hq := by
    change a * y₁.soc _ _ + b * y₂.soc _ _ = spec.soc0
    rw [hy₁.soc_terminal ht hq, hy₂.soc_terminal ht hq]; linear_combination spec.soc0 * hab
  shortfall_le_negImb t := by
    have hsf : shortfall spec prod_s (fun t' ↦ a * bid₁ t' + b * bid₂ t')
        (SecondStagePlan.convexCombo a b y₁ y₂).pIn
        (SecondStagePlan.convexCombo a b y₁ y₂).pOut t =
        a * shortfall spec prod_s bid₁ y₁.pIn y₁.pOut t +
          b * shortfall spec prod_s bid₂ y₂.pIn y₂.pOut t := by
      simp only [shortfall_def, deliveredEnergy_def, SecondStagePlan.convexCombo]
      have hsum : ∑ q : Fin nQ, (prod_s t q + (a * y₁.pOut t q + b * y₂.pOut t q) -
            (a * y₁.pIn t q + b * y₂.pIn t q)) =
          a * ∑ q : Fin nQ, (prod_s t q + y₁.pOut t q - y₁.pIn t q) +
            b * ∑ q : Fin nQ, (prod_s t q + y₂.pOut t q - y₂.pIn t q) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by linear_combination -(prod_s t q) * hab
      rw [hsum]; ring
    rw [hsf]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy₁.shortfall_le_negImb t) ha)
      (mul_le_mul_of_nonneg_left (hy₂.shortfall_le_negImb t) hb)
  negImb_nonneg t := add_nonneg (mul_nonneg ha (hy₁.negImb_nonneg t))
    (mul_nonneg hb (hy₂.negImb_nonneg t))
  pIn_nonneg t q := add_nonneg (mul_nonneg ha (hy₁.pIn_nonneg t q))
    (mul_nonneg hb (hy₂.pIn_nonneg t q))
  pIn_le_rateMax t q :=
    convexCombo_le_bound ha hb hab (hy₁.pIn_le_rateMax t q) (hy₂.pIn_le_rateMax t q)
  pOut_nonneg t q := add_nonneg (mul_nonneg ha (hy₁.pOut_nonneg t q))
    (mul_nonneg hb (hy₂.pOut_nonneg t q))
  pOut_le_rateMax t q :=
    convexCombo_le_bound ha hb hab (hy₁.pOut_le_rateMax t q) (hy₂.pOut_le_rateMax t q)
  soc_nonneg t q := add_nonneg (mul_nonneg ha (hy₁.soc_nonneg t q))
    (mul_nonneg hb (hy₂.soc_nonneg t q))
  soc_le_socMax t q :=
    convexCombo_le_bound ha hb hab (hy₁.soc_le_socMax t q) (hy₂.soc_le_socMax t q)

/-- Convexity of the feasible region of Problem `(WP)`. -/
theorem isFeasible_convexCombo {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    {x₁ x₂ : BiddingPlan nS nT nQ} (hx₁ : IsFeasible spec x₁) (hx₂ : IsFeasible spec x₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasible spec (BiddingPlan.convexCombo a b x₁ x₂) :=
  ⟨fun t ↦ add_nonneg (mul_nonneg ha (hx₁.bid_nonneg t)) (mul_nonneg hb (hx₂.bid_nonneg t)),
    fun t ↦ convexCombo_le_bound ha hb hab (hx₁.bid_le_bidMax t) (hx₂.bid_le_bidMax t),
    fun s ↦ isSecondStageFeasible_convexCombo (hx₁.stage2 s) (hx₂.stage2 s) ha hb hab⟩

/-- Linearity of `scenarioProfit` under convex combinations. -/
theorem scenarioProfit_convexCombo {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (bid₁ bid₂ : Fin nT → ℝ) (y₁ y₂ : SecondStagePlan nT nQ) (a b : ℝ) :
    scenarioProfit spec (fun t ↦ a * bid₁ t + b * bid₂ t)
      (SecondStagePlan.convexCombo a b y₁ y₂) =
      a * scenarioProfit spec bid₁ y₁ + b * scenarioProfit spec bid₂ y₂ := by
  simp only [scenarioProfit_def, bidRevenue_def, scenarioPenalty_def, SecondStagePlan.convexCombo]
  have h1 : ∑ t : Fin nT, spec.price t * (a * bid₁ t + b * bid₂ t) * spec.δh =
      a * ∑ t : Fin nT, spec.price t * bid₁ t * spec.δh +
        b * ∑ t : Fin nT, spec.price t * bid₂ t * spec.δh := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ t : Fin nT, spec.ω * |spec.price t| * (a * y₁.negImb t + b * y₂.negImb t) =
      a * ∑ t : Fin nT, spec.ω * |spec.price t| * y₁.negImb t +
        b * ∑ t : Fin nT, spec.ω * |spec.price t| * y₂.negImb t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

/-- Linearity of the `(WP)` objective under convex combinations. -/
theorem objective_convexCombo {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x₁ x₂ : BiddingPlan nS nT nQ) (a b : ℝ) :
    objective spec (BiddingPlan.convexCombo a b x₁ x₂) =
      a * objective spec x₁ + b * objective spec x₂ := by
  simp only [objective_def, BiddingPlan.convexCombo]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsum : ∑ s : Fin nS, spec.prob s * (a * x₁.negImb s t + b * x₂.negImb s t) =
      a * ∑ s : Fin nS, spec.prob s * x₁.negImb s t +
        b * ∑ s : Fin nS, spec.prob s * x₂.negImb s t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Concavity of single-scenario optimal recourse profit in the day-ahead bid. -/
theorem concaveOn_optimalScenarioProfit {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) (prod_s : Fin nT → Fin nQ → ℝ) :
    ConcaveOn ℝ Set.univ (optimalScenarioProfit spec prod_s) := by
  refine ⟨convex_univ, fun bid₁ _ bid₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨y₁, hy₁⟩ := exists_isSecondStageOptimal hspec prod_s bid₁
  obtain ⟨y₂, hy₂⟩ := exists_isSecondStageOptimal hspec prod_s bid₂
  rw [smul_eq_mul, smul_eq_mul, ← hy₁.scenarioProfit_eq_optimalScenarioProfit,
    ← hy₂.scenarioProfit_eq_optimalScenarioProfit]
  have hbid_eq : a • bid₁ + b • bid₂ = fun t ↦ a * bid₁ t + b * bid₂ t := by
    ext t; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hbid_eq, ← scenarioProfit_convexCombo spec bid₁ bid₂ y₁ y₂ a b]
  have hfeas := isSecondStageFeasible_convexCombo hy₁.1 hy₂.1 ha hb hab
  exact hfeas.scenarioProfit_le_optimalScenarioProfit hspec

/-- Concavity of scenario-expected optimal recourse profit on `feasibleBidSet spec`. -/
theorem concaveOn_expectedOptimalProfit {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) :
    ConcaveOn ℝ (feasibleBidSet spec)
      (fun bid ↦ ∑ s : Fin nS, spec.prob s * optimalScenarioProfit spec (spec.prod s) bid) := by
  refine ⟨convex_feasibleBidSet spec, fun bid₁ _ bid₂ _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hc := (concaveOn_optimalScenarioProfit hspec (spec.prod s)).2
    (Set.mem_univ bid₁) (Set.mem_univ bid₂) ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hc
  calc a * (spec.prob s * optimalScenarioProfit spec (spec.prod s) bid₁) +
        b * (spec.prob s * optimalScenarioProfit spec (spec.prod s) bid₂)
      = spec.prob s * (a * optimalScenarioProfit spec (spec.prod s) bid₁ +
          b * optimalScenarioProfit spec (spec.prod s) bid₂) := by ring
    _ ≤ spec.prob s * optimalScenarioProfit spec (spec.prod s) (a • bid₁ + b • bid₂) :=
        mul_le_mul_of_nonneg_left hc (hspec.prob_nonneg s)

end Papers.arxiv_2204_02242
