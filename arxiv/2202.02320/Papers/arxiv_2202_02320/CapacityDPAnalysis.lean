module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, "A dynamic program to
   achieve capacity of multiple access channel with noiseless feedback", arXiv:2202.02320 (v1),
   https://arxiv.org/abs/2202.02320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02320.CapacityBridge

/-!
# Capacity DP Analysis: Average-Reward Refutations, Reachability, and Entropy Gap

This module formalizes Section IV and Section IV.A analytical counterexamples and capacity-gap
results of `arXiv:2202.02320v1` under standard Lean axioms (building on `CapacityBridge.lean`):
- Part 1 (`AverageRewardCounterexamples`): average-reward Bellman refutations (Theorem 1,
  Eqs. (31a)–(31b); Theorem 2, Eq. (33)), non-existence of an equivariant marginal section, and
  reachability of an absorbing pure-Dirac state (`reachable_pure_dirac_counterexampleMAC`).
- Part 2 (`FixedMessageBoundAndGap`): fixed-message entropy bound, totalization-free
  average-reward gain gap
  (`isJointAverageRewardBellmanSolution_gain_lt_supWeightedDirectedInfo_counterexampleMAC`), and
  strict capacity gap vs `supWeightedDirectedInfo` on `counterexampleMAC` for horizon `n ≥ 3`.
- Part 3 (`StandingNonVacuity`): joint non-vacuity of the standing hypotheses.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2202_02320

section SharedEntropyHelpers

private lemma sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a,
    ← tsum_fintype (L := SummationFilter.unconditional _), p.tsum_coe, ENNReal.toReal_one]

private lemma mscTop (α : Type*) : @MeasurableSingletonClass α ⊤ :=
  @MeasurableSingletonClass.mk α ⊤ fun _ ↦ trivial

private lemma prod_top_eq_top (α β : Type*) [Finite α] [Finite β] :
    @Prod.instMeasurableSpace α β ⊤ ⊤ = ⊤ := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace β := ⊤
  ext s; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩; classical
  rw [show s = ↑(Finset.univ.filter (· ∈ s)) by ext x; simp]; exact Finset.measurableSet _

private lemma condEntropyRVReal_eq_of_mutual_comp
    {Ω α γ₁ γ₂ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Fintype α] [Fintype γ₁]
    [Fintype γ₂] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace γ₁]
    [MeasurableSingletonClass γ₁] [MeasurableSpace γ₂] [MeasurableSingletonClass γ₂]
    (U : Ω → α) (Z₁ : Ω → γ₁) (Z₂ : Ω → γ₂) (P : Measure Ω) [IsProbabilityMeasure P]
    (h12 : ∃ h : γ₂ → γ₁, Z₁ = h ∘ Z₂) (h21 : ∃ h : γ₁ → γ₂, Z₂ = h ∘ Z₁) :
    condEntropyRVReal U Z₁ P = condEntropyRVReal U Z₂ P := by
  rcases h12 with ⟨h, rfl⟩; rcases h21 with ⟨g, hg⟩
  refine le_antisymm ?_ (condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete)
  conv_rhs => rw [hg]
  exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete

private lemma condMutualInfoBase2_mul_log_eq_sub_left {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    @condMutualInfoBase2 Ω α β γ ⊤ _ _ _ ⊤ ⊤ ⊤ U V W (@PMF.toMeasure Ω ⊤ p) * Real.log 2 =
      @condEntropyRVReal Ω α γ ⊤ _ _ ⊤ ⊤ U W (@PMF.toMeasure Ω ⊤ p) -
        @condEntropyRVReal Ω α (β × γ) ⊤ _ _ ⊤ ⊤ U (fun ω ↦ (V ω, W ω))
          (@PMF.toMeasure Ω ⊤ p) := by
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤; let _ : MeasurableSpace γ := ⊤
  have _ := mscTop α; have _ := mscTop β; have _ := mscTop γ
  have _ := PMF.toMeasure.isProbabilityMeasure p
  rw [condMutualInfoBase2_def, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
    condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        ← prod_top_eq_top β γ]

private lemma condMutualInfoBase2_mul_log_eq_sub_right {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    @condMutualInfoBase2 Ω α β γ ⊤ _ _ _ ⊤ ⊤ ⊤ U V W (@PMF.toMeasure Ω ⊤ p) * Real.log 2 =
      @condEntropyRVReal Ω β γ ⊤ _ _ ⊤ ⊤ V W (@PMF.toMeasure Ω ⊤ p) -
        @condEntropyRVReal Ω β (α × γ) ⊤ _ _ ⊤ ⊤ V (fun ω ↦ (U ω, W ω))
          (@PMF.toMeasure Ω ⊤ p) := by
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤; let _ : MeasurableSpace γ := ⊤
  have _ := mscTop α; have _ := mscTop β; have _ := mscTop γ
  have _ := PMF.toMeasure.isProbabilityMeasure p
  rw [condMutualInfoBase2_def, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
    condMutualInfoRVReal_comm Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        ← prod_top_eq_top α γ]

private lemma condMutualInfoBase2_const_snd_eq {Ω α₁ α₂ β γ γ₂ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β] [Fintype γ] [Fintype γ₂] (p : PMF Ω) (U : Ω → α₁) (V : Ω → β) (Z : Ω → γ)
    (a₂ : α₂) (c₂ : γ₂) :
    @condMutualInfoBase2 Ω (α₁ × α₂) β γ ⊤ _ _ _ ⊤ ⊤ ⊤ (fun ω ↦ (U ω, a₂)) V Z
        (@PMF.toMeasure Ω ⊤ p) =
      @condMutualInfoBase2 Ω α₁ β (γ₂ × γ) ⊤ _ _ _ ⊤ ⊤ ⊤ U V (fun ω ↦ (c₂, Z ω))
        (@PMF.toMeasure Ω ⊤ p) := by
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace α₁ := ⊤; let _ : MeasurableSpace α₂ := ⊤
  let _ : MeasurableSpace β := ⊤; let _ : MeasurableSpace γ := ⊤; let _ : MeasurableSpace γ₂ := ⊤
  have _ := mscTop α₁; have _ := mscTop α₂; have _ := mscTop β
  have _ := mscTop γ; have _ := mscTop γ₂; have _ := PMF.toMeasure.isProbabilityMeasure p
  rw [← mul_left_inj' (Real.log_pos one_lt_two).ne', condMutualInfoBase2_mul_log_eq_sub_right p,
    condMutualInfoBase2_mul_log_eq_sub_right p, ← prod_top_eq_top (α₁ × α₂) γ,
    ← prod_top_eq_top α₁ α₂, ← prod_top_eq_top γ₂ γ, ← prod_top_eq_top α₁ (γ₂ × γ),
    ← prod_top_eq_top γ₂ γ]
  exact congrArg₂ (· - ·)
    (condEntropyRVReal_eq_of_mutual_comp V Z (fun ω ↦ (c₂, Z ω)) (@PMF.toMeasure Ω ⊤ p)
      ⟨Prod.snd, rfl⟩ ⟨fun z ↦ (c₂, z), rfl⟩)
    (condEntropyRVReal_eq_of_mutual_comp V (fun ω ↦ ((U ω, a₂), Z ω)) (fun ω ↦ (U ω, (c₂, Z ω)))
      (@PMF.toMeasure Ω ⊤ p) ⟨fun t ↦ ((t.1, a₂), t.2.2), rfl⟩ ⟨fun t ↦ (t.1.1, (c₂, t.2)), rfl⟩)

private lemma condEntropyRVReal_map_equiv {Ω Ω' α γ γ' : Type*} [Fintype α] [Fintype γ]
    [Fintype γ'] (p : PMF Ω) (p' : PMF Ω') (g : Ω → Ω') (hg : p.map g = p') (U' : Ω' → α)
    (W' : Ω' → γ') (W : Ω → γ) (eW : γ ≃ γ') (hW : ∀ ω, W' (g ω) = eW (W ω)) :
    let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace Ω' := ⊤
    let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace γ := ⊤; let _ : MeasurableSpace γ' := ⊤
    @condEntropyRVReal Ω' α γ' ⊤ _ _ ⊤ ⊤ U' W' (@PMF.toMeasure Ω' ⊤ p') =
      @condEntropyRVReal Ω α γ ⊤ _ _ ⊤ ⊤ (U' ∘ g) W (@PMF.toMeasure Ω ⊤ p) := by
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace Ω' := ⊤
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace γ := ⊤; let _ : MeasurableSpace γ' := ⊤
  have _ := mscTop α; have _ := mscTop γ'
  have hP' : @PMF.toMeasure Ω' ⊤ p' = (@PMF.toMeasure Ω ⊤ p).map g := by
    rw [← hg, PMF.toMeasure_map g p Measurable.of_discrete]
  let meW : γ ≃ᵐ γ' := ⟨eW, Measurable.of_discrete, Measurable.of_discrete⟩; dsimp only
  rw [condEntropyRVReal_def, hP', Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    show (fun ω' ↦ (U' ω', W' ω')) ∘ g = fun ω ↦ ((U' ∘ g) ω, (meW ∘ W) ω) from
      funext fun ω ↦ by simp [meW, hW ω], ← condEntropyRVReal_def]
  exact condEntropyRVReal_comp_equiv_right meW
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

private lemma condMutualInfoBase2_eq_of_map_equiv {Ω Ω' α β γ γ' : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype γ'] (p : PMF Ω) (p' : PMF Ω') (g : Ω → Ω') (hg : p.map g = p')
    (U' : Ω' → α) (V' : Ω' → β) (W' : Ω' → γ') (W : Ω → γ) (eW : γ ≃ γ')
    (hW : ∀ ω, W' (g ω) = eW (W ω)) :
    @condMutualInfoBase2 Ω α β γ ⊤ _ _ _ ⊤ ⊤ ⊤ (U' ∘ g) (V' ∘ g) W (@PMF.toMeasure Ω ⊤ p) =
      @condMutualInfoBase2 Ω' α β γ' ⊤ _ _ _ ⊤ ⊤ ⊤ U' V' W' (@PMF.toMeasure Ω' ⊤ p') := by
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace Ω' := ⊤; let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤; let _ : MeasurableSpace γ := ⊤; let _ : MeasurableSpace γ' := ⊤
  have h1 := condEntropyRVReal_map_equiv p p' g hg U' W' W eW hW
  have h2 := condEntropyRVReal_map_equiv p p' g hg V' W' W eW hW
  have h3 := condEntropyRVReal_map_equiv p p' g hg (fun ω' ↦ (U' ω', V' ω')) W' W eW hW
  rw [← prod_top_eq_top α β] at h3
  rw [condMutualInfoBase2_def, condMutualInfoBase2_def, condMutualInfoRVReal_def,
    condMutualInfoRVReal_def, h1, h2, h3]; rfl

end SharedEntropyHelpers

/-! ### Part 1: Average-Reward Bellman Counterexamples (Theorem 1 & Theorem 2) -/

section AverageRewardCounterexamples

private lemma condMessage1PMF_pure {M₁ M₂ : Type*} [Fintype M₁] (m₀ : M₁ × M₂) (m₂ : M₂) :
    condMessage1PMF (PMF.pure m₀) m₂ = PMF.pure m₀.1 := by
  classical
  by_cases h : ∑ m₁ : M₁, PMF.pure m₀ (m₁, m₂) = 0
  · rw [condMessage1PMF_of_sum_eq_zero _ h, PMF.pure_map]
  · have hm₂ : m₂ = m₀.2 := by_contra fun hm₂ ↦
      h (Finset.sum_eq_zero fun m₁ _ ↦ by simp [Prod.ext_iff, hm₂])
    have hs : (∑ m₁ : M₁, PMF.pure m₀ (m₁, m₂)) = 1 := by
      rw [Finset.sum_eq_single m₀.1] <;> simp [hm₂, Prod.ext_iff]
    ext m₁; rw [condMessage1PMF_apply_of_ne_zero _ h m₁, hs, div_one]
    by_cases hm : m₁ = m₀.1 <;> simp [hm, hm₂, Prod.ext_iff]

private lemma condMessage2PMF_pure {M₁ M₂ : Type*} [Fintype M₂] (m₀ : M₁ × M₂) (m₁ : M₁) :
    condMessage2PMF (PMF.pure m₀) m₁ = PMF.pure m₀.2 := by
  classical
  by_cases h : ∑ m₂ : M₂, PMF.pure m₀ (m₁, m₂) = 0
  · rw [condMessage2PMF_of_sum_eq_zero _ h, PMF.pure_map]
  · have hm₁ : m₁ = m₀.1 := by_contra fun hm₁ ↦
      h (Finset.sum_eq_zero fun m₂ _ ↦ by simp [Prod.ext_iff, hm₁])
    have hs : (∑ m₂ : M₂, PMF.pure m₀ (m₁, m₂)) = 1 := by
      rw [Finset.sum_eq_single m₀.2] <;> simp [hm₁, Prod.ext_iff]
    ext m₂; rw [condMessage2PMF_apply_of_ne_zero _ h m₂, hs, div_one]
    by_cases hm : m₂ = m₀.2 <;> simp [hm, hm₁, Prod.ext_iff]

private lemma condMutualInfoBase2_eq_zero_of_map_fst_pure {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (μ : PMF (α × β × γ)) (a₀ : α) (hfst : μ.map Prod.fst = PMF.pure a₀) :
    @condMutualInfoBase2 (α × β × γ) α β γ ⊤ _ _ _ ⊤ ⊤ ⊤
      (fun z ↦ z.1) (fun z ↦ z.2.1) (fun z ↦ z.2.2) (@PMF.toMeasure (α × β × γ) ⊤ μ) = 0 := by
  let _ : MeasurableSpace (α × β × γ) := ⊤; let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤; let _ : MeasurableSpace γ := ⊤
  have _ := mscTop α; have _ := mscTop β; have _ := mscTop γ
  let P := @PMF.toMeasure (α × β × γ) ⊤ μ; have _ := PMF.toMeasure.isProbabilityMeasure μ
  have hnn : 0 ≤ condMutualInfoRVReal (fun z : α × β × γ ↦ z.1) (fun z ↦ z.2.1)
      (fun z ↦ z.2.2) P := condMutualInfoRVReal_nonneg Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hsub := condMutualInfoBase2_mul_log_eq_sub_left μ (fun z ↦ z.1) (fun z ↦ z.2.1)
    (fun z ↦ z.2.2)
  have hle1 := condEntropyRVReal_le_shannonEntropyRVReal (U := fun z : α × β × γ ↦ z.1)
    (V := fun z ↦ z.2.2) (P := P) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have h0 : shannonEntropyRVReal (fun z : α × β × γ ↦ z.1) P = 0 := by
    rw [shannonEntropyRVReal_def, show (fun z : α × β × γ ↦ z.1) = Prod.fst from rfl,
      PMF.toMeasure_map Prod.fst μ Measurable.of_discrete, hfst, PMF.toMeasure_pure,
      shannonEntropyReal_dirac]
  have hge0 : 0 ≤ condEntropyRVReal (fun z : α × β × γ ↦ z.1) (fun z ↦ (z.2.1, z.2.2)) P :=
    condEntropyRVReal_nonneg _ _ P
  rw [condMutualInfoBase2_def, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
    ← prod_top_eq_top β γ] at hsub
  have hle0 : condMutualInfoRVReal (fun z : α × β × γ ↦ z.1) (fun z ↦ z.2.1)
      (fun z ↦ z.2.2) P ≤ 0 :=
    calc condMutualInfoRVReal (fun z : α × β × γ ↦ z.1) (fun z ↦ z.2.1) (fun z ↦ z.2.2) P
        = _ := hsub
      _ ≤ 0 - 0 := sub_le_sub (hle1.trans_eq h0) hge0
      _ = 0 := sub_zero 0
  rw [condMutualInfoBase2_def, le_antisymm hle0 hnn, zero_div]

/-- When `jointBeliefMarginal πtilde = PMF.pure m₀`, all four instantaneous mutual information
quantities vanish identically. -/
theorem jointInstWeightedMutualInfo_eq_zero_of_marginal_pure
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (πtilde : JointBeliefState M₁ M₂) (m₀ : M₁ × M₂)
    (hm₀ : jointBeliefMarginal πtilde = PMF.pure m₀) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointInstMutualInfo1 Q πtilde e = 0 ∧ jointInstMutualInfo2 Q πtilde e = 0 ∧
      jointInstMutualInfo3 Q πtilde e = 0 ∧ jointInstWeightedMutualInfo Q lam πtilde e = 0 := by
  have hi1 : ∀ πhat₂ : PMF M₂, instMutualInfo1 Q πhat₂ (PMF.pure m₀) e = 0 := fun πhat₂ ↦ by
    refine condMutualInfoBase2_eq_zero_of_map_fst_pure _ (e.1 m₀.1) ?_
    simp only [condStepPMF1_def, condMessage1PMF_pure, PMF.pure_bind, PMF.map_bind, PMF.map_comp]
    rw [show (fun m₂ ↦ (Q (e.1 m₀.1, e.2 m₂)).map (Prod.fst ∘ fun y ↦ (e.1 m₀.1, y, e.2 m₂))) =
      fun _ ↦ PMF.pure (e.1 m₀.1) from funext fun m₂ ↦ PMF.map_const _ _, PMF.bind_const]
  have hi2 : ∀ πhat₁ : PMF M₁, instMutualInfo2 Q πhat₁ (PMF.pure m₀) e = 0 := fun πhat₁ ↦ by
    refine condMutualInfoBase2_eq_zero_of_map_fst_pure _ (e.2 m₀.2) ?_
    simp only [condStepPMF2_def, condMessage2PMF_pure, PMF.pure_bind, PMF.map_bind, PMF.map_comp]
    rw [show (fun m₁ ↦ (Q (e.1 m₁, e.2 m₀.2)).map (Prod.fst ∘ fun y ↦ (e.2 m₀.2, y, e.1 m₁))) =
      fun _ ↦ PMF.pure (e.2 m₀.2) from funext fun m₁ ↦ PMF.map_const _ _, PMF.bind_const]
  have h1 : jointInstMutualInfo1 Q πtilde e = 0 := by simp [jointInstMutualInfo1_def, hm₀, hi1]
  have h2 : jointInstMutualInfo2 Q πtilde e = 0 := by simp [jointInstMutualInfo2_def, hm₀, hi2]
  have h3 : jointInstMutualInfo3 Q πtilde e = 0 := by
    rw [jointInstMutualInfo3_def, hm₀, instMutualInfo3_def, jointInputPMF_def, PMF.pure_map]
    exact channelMutualInfo_pure (e.1 m₀.1, e.2 m₀.2) Q
  refine ⟨h1, h2, h3, ?_⟩
  rw [jointInstWeightedMutualInfo_def, h1, h2, h3, mul_zero, mul_zero, mul_zero, add_zero, add_zero]

private lemma privateBeliefUpdate_pure {M X : Type*} [Fintype M] (a : M) (f : M → X) (x : X) :
    privateBeliefUpdate (PMF.pure a) f x = PMF.pure a := by
  classical
  rw [privateBeliefUpdate_def]; split_ifs with h
  · have hfa : f a = x := by_contra fun hfa ↦ h (by
      rw [privateFiberProb_def]; exact Finset.sum_eq_zero fun m _ ↦ by
        rw [privateBeliefNum_def]; by_cases hm : m = a <;> simp [hm, hfa])
    have hfib : privateFiberProb (PMF.pure a) f x = 1 := by
      rw [privateFiberProb_def, Finset.sum_eq_single a]
      · simp [privateBeliefNum_def, hfa]
      · intro m _ hm; simp [privateBeliefNum_def, hm]
      · intro hn; exact False.elim (hn (Finset.mem_univ _))
    ext m; rw [PMF.ofFintype_apply, hfib, div_one, privateBeliefNum_def]
    by_cases hm : m = a <;> simp [hm, hfa]
  · rfl

private lemma commonBeliefUpdate_pure {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂]
    (Q : DiscreteMAC X₁ X₂ Y) (m₀ : M₁ × M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) :
    commonBeliefUpdate Q (PMF.pure m₀) e y = PMF.pure m₀ := by
  classical
  rw [commonBeliefUpdate_def]
  have hobs : commonObsProb Q (PMF.pure m₀) e y = Q (e.1 m₀.1, e.2 m₀.2) y := by
    rw [commonObsProb_def, Finset.sum_eq_single m₀] <;> simp_all [commonBeliefNum_def]
  split_ifs with h
  · ext m; rw [PMF.ofFintype_apply, hobs, commonBeliefNum_def]
    by_cases hm : m = m₀ <;> simp [hm, ENNReal.div_self (hobs ▸ h) ((Q _).apply_ne_top y)]
  · rfl

/-- Updating `PMF.pure (m₀, (PMF.pure m₀.1, PMF.pure m₀.2))` under any partial encoder pair `e`
and positive-probability observation `y` leaves it invariant. -/
theorem jointBeliefUpdate_pure_dirac_of_ne_zero
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂]
    (Q : DiscreteMAC X₁ X₂ Y) (m₀ : M₁ × M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) {y : Y}
    (hy : Q (e.1 m₀.1, e.2 m₀.2) y ≠ 0) :
    let πtilde₀ : JointBeliefState M₁ M₂ := PMF.pure (m₀, (PMF.pure m₀.1, PMF.pure m₀.2))
    jointBeliefUpdate Q πtilde₀ e y = πtilde₀ := by
  intro πtilde₀
  have hdirac : πtilde₀ = diracJointBelief (PMF.pure m₀)
      (fun _ ↦ (PMF.pure m₀.1, PMF.pure m₀.2)) :=
    (PMF.pure_map (fun m : M₁ × M₂ ↦ (m, (PMF.pure m₀.1, PMF.pure m₀.2))) m₀).symm
  have hobs : commonObsProb Q (PMF.pure m₀) e y ≠ 0 := by
    rw [commonObsProb_def, Finset.sum_eq_single m₀] <;> simp_all [commonBeliefNum_def]
  rw [hdirac, jointBeliefUpdate_diracJointBelief_of_ne_zero Q _ _ e hobs, commonBeliefUpdate_pure]
  have hprof : privateProfileUpdate (fun _ : M₁ × M₂ ↦ (PMF.pure m₀.1, PMF.pure m₀.2)) e =
      fun _ ↦ (PMF.pure m₀.1, PMF.pure m₀.2) := by
    ext m : 1
    exact Prod.ext (privateBeliefUpdate_pure m₀.1 e.1 _) (privateBeliefUpdate_pure m₀.2 e.2 _)
  rw [hprof, ← hdirac]

/-- Any Bellman fixed point at an absorbing Dirac state
`PMF.pure (m₀, (PMF.pure m₀.1, PMF.pure m₀.2))` forces the average-reward gain `J = 0`. -/
theorem bellman_gain_eq_zero_at_absorbing
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq M₁] [DecidableEq M₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (m₀ : M₁ × M₂) {J : ℝ}
    {V : JointBeliefState M₁ M₂ → ℝ}
    (hEq : J + V (PMF.pure (m₀, (PMF.pure m₀.1, PMF.pure m₀.2))) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦
          jointCapacityQValue Q lam V (PMF.pure (m₀, (PMF.pure m₀.1, PMF.pure m₀.2))) e)) :
    J = 0 := by
  let πtilde₀ : JointBeliefState M₁ M₂ := PMF.pure (m₀, (PMF.pure m₀.1, PMF.pure m₀.2))
  have hmarg : jointBeliefMarginal πtilde₀ = PMF.pure m₀ := PMF.pure_map _ _
  have hQ : ∀ e, jointCapacityQValue Q lam V πtilde₀ e = V πtilde₀ := fun e ↦ by
    rw [jointCapacityQValue_eq_expectation,
      (jointInstWeightedMutualInfo_eq_zero_of_marginal_pure Q lam πtilde₀ m₀ hmarg e).2.2.2,
      zero_add, hmarg]
    have hterm : ∀ y : Y,
        (commonObsPMF Q (PMF.pure m₀) e y).toReal * V (jointBeliefUpdate Q πtilde₀ e y) =
          (commonObsPMF Q (PMF.pure m₀) e y).toReal * V πtilde₀ := fun y ↦ by
      by_cases hy : Q (e.1 m₀.1, e.2 m₀.2) y = 0
      · have h0 : commonObsPMF Q (PMF.pure m₀) e y = 0 := by
          rw [commonObsPMF_apply, commonObsProb_def, Finset.sum_eq_single m₀] <;>
            simp_all [commonBeliefNum_def]
        rw [h0, ENNReal.toReal_zero, zero_mul, zero_mul]
      · rw [jointBeliefUpdate_pure_dirac_of_ne_zero Q m₀ e hy]
    simp_rw [hterm, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
  have hbell : J + V πtilde₀ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦ jointCapacityQValue Q lam V πtilde₀ e) := hEq
  simp_rw [hQ, Finset.sup'_const] at hbell; linarith

/-- Every solution `(J, V)` to `IsJointAverageRewardBellmanSolution` has gain `J = 0`. -/
theorem isJointAverageRewardBellmanSolution_gain_eq_zero
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq M₁] [DecidableEq M₂] [Nonempty M₁] [Nonempty M₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) {J : ℝ} {V : JointBeliefState M₁ M₂ → ℝ}
    (hSol : IsJointAverageRewardBellmanSolution Q lam J V) : J = 0 :=
  bellman_gain_eq_zero_at_absorbing Q lam (Classical.arbitrary M₁, Classical.arbitrary M₂) (hSol _)

/-- Every solution `(J, V)` to `IsReducedAverageRewardBellmanSolution` has gain `J = 0`. -/
theorem isReducedAverageRewardBellmanSolution_gain_eq_zero
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq M₁] [DecidableEq M₂] [Nonempty M₁] [Nonempty M₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (σ : PMF (M₁ × M₂) → JointBeliefState M₁ M₂)
    (hσ_marg : ∀ π, jointBeliefMarginal (σ π) = π) {J : ℝ} {V : PMF (M₁ × M₂) → ℝ}
    (hSol : IsReducedAverageRewardBellmanSolution Q lam σ J V) : J = 0 := by
  let m₀ : M₁ × M₂ := (Classical.arbitrary M₁, Classical.arbitrary M₂)
  have hQ : ∀ e : PartialEncoderPair M₁ M₂ X₁ X₂,
      jointInstWeightedMutualInfo Q lam (σ (PMF.pure m₀)) e +
        ∑ y : Y, (commonObsPMF Q (PMF.pure m₀) e y).toReal *
          V (commonBeliefUpdate Q (PMF.pure m₀) e y) = V (PMF.pure m₀) := fun e ↦ by
    rw [(jointInstWeightedMutualInfo_eq_zero_of_marginal_pure Q lam (σ (PMF.pure m₀)) m₀
      (hσ_marg (PMF.pure m₀)) e).2.2.2, zero_add]
    simp_rw [commonBeliefUpdate_pure, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
  have hbell := hSol (PMF.pure m₀); simp_rw [hQ, Finset.sup'_const] at hbell; linarith

private lemma channelMutualInfo_uniformFin2_pure :
    channelMutualInfo uniformFin2PMF (PMF.pure : DiscreteChannel (Fin 2) (Fin 2)) = 1 := by
  rw [channelMutualInfo_def, show channelOutputPMF uniformFin2PMF
      (PMF.pure : DiscreteChannel (Fin 2) (Fin 2)) = uniformFin2PMF from by
        ext y; rw [channelOutputPMF_apply_fintype, Fin.sum_univ_two]
        fin_cases y <;> simp [uniformFin2PMF_apply],
    show pmfShannonEntropyReal uniformFin2PMF = Real.log 2 from by
      rw [pmfShannonEntropyReal_def, Fin.sum_univ_two]
      simp [uniformFin2PMF_apply, Real.negMulLog, Real.log_inv]; ring]
  simp [pmfShannonEntropyReal_pure, div_self (Real.log_pos one_lt_two).ne']

/-- There does not exist an update-equivariant marginal section passing through
`initialJointBeliefFin2`. -/
theorem not_exists_equivariant_section_through_initialJointBeliefFin2 :
    ¬ ∃ σ : PMF (Fin 2 × Fin 2) → JointBeliefState (Fin 2) (Fin 2),
      (∀ π, jointBeliefMarginal (σ π) = π) ∧
      (∀ π e y, jointBeliefUpdate counterexampleMAC (σ π) e y =
          σ (commonBeliefUpdate counterexampleMAC π e y)) ∧
      σ uniformPairFin2PMF = initialJointBeliefFin2 := by
  rintro ⟨σ, _, hequiv, hinit⟩
  rcases errata_sec4A_not_injective_marginal with ⟨_, _, hmarg_eq, hne⟩
  rw [jointBeliefMarginal_jointBeliefUpdate, jointBeliefMarginal_jointBeliefUpdate,
    show jointBeliefMarginal initialJointBeliefFin2 = uniformPairFin2PMF from
      jointBeliefMarginal_diracJointBelief _ _] at hmarg_eq
  exact hne (by rw [← hinit, hequiv uniformPairFin2PMF encoderPairConst0 0,
    hequiv uniformPairFin2PMF encoderPairId1Const0 0, hmarg_eq])

private lemma rolloutPrivateBelief1_def {M₁ X₁ Y : Type*} [Fintype M₁] {t : ℕ} (πhat₀₁ : PMF M₁)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (m₁ : M₁) (y : Fin t → Y) :
    rolloutPrivateBelief1 πhat₀₁ f₁ m₁ y =
      iteratedPrivateBelief πhat₀₁ (encoderHistory1 f₁ y) (transmittedWord f₁ m₁ y) := rfl

private lemma rolloutPrivateBelief2_def {M₂ X₂ Y : Type*} [Fintype M₂] {t : ℕ} (πhat₀₂ : PMF M₂)
    (f₂ : FeedbackEncoder M₂ X₂ Y t) (m₂ : M₂) (y : Fin t → Y) :
    rolloutPrivateBelief2 πhat₀₂ f₂ m₂ y =
      iteratedPrivateBelief πhat₀₂ (encoderHistory2 f₂ y) (transmittedWord f₂ m₂ y) := rfl

/-- Starting from `initialJointBeliefFin2` on `counterexampleMAC`, a concrete 2-step feedback
encoder pair reaches the absorbing pure Dirac state
`PMF.pure ((0, 0), (PMF.pure 0, PMF.pure 0))` with positive probability `8⁻¹ ≠ 0`. -/
theorem reachable_pure_dirac_counterexampleMAC :
    ∃ (f₁ : FeedbackEncoder (Fin 2) (Fin 2) (Fin 2) 2)
      (f₂ : FeedbackEncoder (Fin 2) (Fin 2) (Fin 2) 2)
      (y : Fin 2 → Fin 2),
      schemeOutputPMF counterexampleMAC uniformPairFin2PMF f₁ f₂ y ≠ 0 ∧
      rolloutJointBelief counterexampleMAC initialJointBeliefFin2 f₁ f₂ y =
        PMF.pure ((0, 0), (PMF.pure (0 : Fin 2), PMF.pure (0 : Fin 2))) := by
  let f₁ : FeedbackEncoder (Fin 2) (Fin 2) (Fin 2) 2 :=
    fun t m₁ _ ↦ if t.val = 0 then m₁ else 1
  let f₂ : FeedbackEncoder (Fin 2) (Fin 2) (Fin 2) 2 :=
    fun t m₂ _ ↦ if t.val = 0 then 1 else m₂
  let y : Fin 2 → Fin 2 := fun _ ↦ 0
  have hlik : ∀ m : Fin 2 × Fin 2,
      outputLikelihood counterexampleMAC f₁ f₂ m y = if m = (0, 0) then 2⁻¹ else 0 :=
    fun ⟨m₁, m₂⟩ ↦ by
      rw [outputLikelihood_def, Fin.prod_univ_two]
      fin_cases m₁ <;> fin_cases m₂ <;>
        simp [f₁, f₂, y, counterexampleMAC_apply, uniformFin2PMF_apply]
  have hout_eq : schemeOutputPMF counterexampleMAC uniformPairFin2PMF f₁ f₂ y = 8⁻¹ := by
    rw [schemeOutputPMF_apply_fintype, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [hlik, uniformPairFin2PMF_apply]
    have h42 : (4⁻¹ : ℝ≥0∞) * 2⁻¹ = 8⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
    simp [h42]
  have hout : schemeOutputPMF counterexampleMAC uniformPairFin2PMF f₁ f₂ y ≠ 0 := by
    rw [hout_eq]; simp
  refine ⟨f₁, f₂, y, hout, ?_⟩
  rw [initialJointBeliefFin2_eq,
    rolloutJointBelief_diracJointBelief_of_ne_zero counterexampleMAC uniformPairFin2PMF
      (uniformFin2PMF, uniformFin2PMF) f₁ f₂ hout]
  have hcomm : rolloutCommonBelief counterexampleMAC uniformPairFin2PMF f₁ f₂ y =
      PMF.pure (0, 0) := by
    ext m
    have hmul := schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief
      counterexampleMAC uniformPairFin2PMF f₁ f₂ m y
    rw [schemeJointPMF_apply, hlik m, uniformPairFin2PMF_apply, hout_eq] at hmul
    by_cases hm : m = (0, 0)
    · subst hm; simp only [PMF.pure_apply, ↓reduceIte] at hmul ⊢
      have h42 : (4⁻¹ : ℝ≥0∞) * 2⁻¹ = 8⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
      rw [h42] at hmul
      have h8 : (8⁻¹ : ℝ≥0∞) * 1 = 8⁻¹ *
          rolloutCommonBelief counterexampleMAC uniformPairFin2PMF f₁ f₂ y (0, 0) := by
        simpa using hmul
      exact ((ENNReal.mul_right_inj (by simp) (by simp)).mp h8).symm
    · simp only [PMF.pure_apply, hm, ↓reduceIte, mul_zero] at hmul ⊢
      exact (mul_eq_zero.mp hmul.symm).resolve_left (by simp)
  have hpriv1 : rolloutPrivateBelief1 uniformFin2PMF f₁ 0 y = PMF.pure 0 := by
    classical
    ext m₁
    have hw : transmittedWord f₁ 0 y = fun τ : Fin 2 ↦ encoderHistory1 f₁ y τ 0 :=
      funext fun τ ↦ by simp [transmittedWord_apply, encoderHistory1_apply]
    rw [rolloutPrivateBelief1_def, hw,
      iteratedPrivateBelief_apply_of_true_message uniformFin2PMF (encoderHistory1 f₁ y) (by simp),
      Fin.sum_univ_two, PMF.pure_apply]
    have h0 : ∀ τ : Fin 2, encoderHistory1 f₁ y τ 0 = encoderHistory1 f₁ y τ 0 := fun _ ↦ rfl
    have h1 : ¬ ∀ τ : Fin 2, encoderHistory1 f₁ y τ 1 = encoderHistory1 f₁ y τ 0 := fun h ↦ by
      have h0' := h 0; simp [encoderHistory1_apply, f₁] at h0'
    rw [iteratedPrivateBeliefNum_apply_of_eq _ _ _ h0,
      iteratedPrivateBeliefNum_apply_of_ne _ _ _ h1, add_zero]
    rcases (by fin_cases m₁ <;> simp : m₁ = 0 ∨ m₁ = 1) with rfl | rfl
    · rw [iteratedPrivateBeliefNum_apply_of_eq _ _ _ h0,
        ENNReal.div_self (by simp [uniformFin2PMF_apply]) (by simp [uniformFin2PMF_apply])]
      simp
    · rw [iteratedPrivateBeliefNum_apply_of_ne _ _ _ h1, ENNReal.zero_div]; simp
  have hpriv2 : rolloutPrivateBelief2 uniformFin2PMF f₂ 0 y = PMF.pure 0 := by
    classical
    ext m₂
    have hw : transmittedWord f₂ 0 y = fun τ : Fin 2 ↦ encoderHistory2 f₂ y τ 0 :=
      funext fun τ ↦ by simp [transmittedWord_apply, encoderHistory2_apply]
    rw [rolloutPrivateBelief2_def, hw,
      iteratedPrivateBelief_apply_of_true_message uniformFin2PMF (encoderHistory2 f₂ y) (by simp),
      Fin.sum_univ_two, PMF.pure_apply]
    have h0 : ∀ τ : Fin 2, encoderHistory2 f₂ y τ 0 = encoderHistory2 f₂ y τ 0 := fun _ ↦ rfl
    have h1 : ¬ ∀ τ : Fin 2, encoderHistory2 f₂ y τ 1 = encoderHistory2 f₂ y τ 0 := fun h ↦ by
      have h1' := h 1; simp [encoderHistory2_apply, f₂] at h1'
    rw [iteratedPrivateBeliefNum_apply_of_eq _ _ _ h0,
      iteratedPrivateBeliefNum_apply_of_ne _ _ _ h1, add_zero]
    rcases (by fin_cases m₂ <;> simp : m₂ = 0 ∨ m₂ = 1) with rfl | rfl
    · rw [iteratedPrivateBeliefNum_apply_of_eq _ _ _ h0,
        ENNReal.div_self (by simp [uniformFin2PMF_apply]) (by simp [uniformFin2PMF_apply])]
      simp
    · rw [iteratedPrivateBeliefNum_apply_of_ne _ _ _ h1, ENNReal.zero_div]; simp
  rw [hcomm]
  classical
  ext ⟨m, πhat⟩
  rw [diracJointBelief_apply, PMF.pure_apply, PMF.pure_apply]
  by_cases hm : m = (0, 0)
  · subst hm; rw [hpriv1, hpriv2]
    by_cases hp : πhat = (PMF.pure (0 : Fin 2), PMF.pure (0 : Fin 2)) <;> simp [hp]
  · simp [hm]

end AverageRewardCounterexamples

/-! ### Part 2: Fixed-Message Entropy Bound and Capacity Gap vs `supWeightedDirectedInfo` -/

section FixedMessageBoundAndGap


private lemma schemeJointPMF_map_init {M₁ M₂ X₁ X₂ Y : Type*} [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y (n + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (n + 1)) :
    (schemeJointPMF Q π₀ f₁ f₂).map (fun my ↦ (my.1, Fin.init my.2)) =
      schemeJointPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) := by
  classical
  ext ⟨m, yPrev⟩; rw [PMF.map_apply, tsum_prod', tsum_eq_single m]
  · rw [tsum_fintype (L := SummationFilter.unconditional _),
      ← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Y)).sum_comp, Fintype.sum_prod_type_right,
      Finset.sum_eq_single yPrev]
    · trans ∑ yLast : Y,
          schemeJointPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) (m, yPrev) *
            Q (f₁ (Fin.last n) m.1 yPrev, f₂ (Fin.last n) m.2 yPrev) yLast
      · refine Finset.sum_congr rfl fun yLast _ ↦ ?_
        dsimp only; simp only [Fin.snocEquiv_apply, @Fin.init_snoc n (fun _ ↦ Y), ite_true]
        rw [schemeJointPMF_apply, outputLikelihood_snoc, ← mul_assoc, ← schemeJointPMF_apply]
      · rw [← Finset.mul_sum, show (∑ yLast : Y,
          Q (f₁ (Fin.last n) m.1 yPrev, f₂ (Fin.last n) m.2 yPrev) yLast) = 1 from by
            rw [← tsum_fintype (L := SummationFilter.unconditional _), (Q _).tsum_coe], mul_one]
    · intro yPrev' _ hyPrev'; exact Finset.sum_eq_zero fun yLast _ ↦ ite_eq_right fun h ↦ by
        simp only [Fin.snocEquiv_apply, @Fin.init_snoc n (fun _ ↦ Y)] at h
        exact hyPrev' (Prod.ext_iff.mp h).2.symm
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro m' hm'; exact (tsum_congr fun y ↦ ite_eq_right fun h ↦ hm'
      (Prod.ext_iff.mp h).1.symm).trans tsum_zero

private lemma schemeJointPMF_map_prefix_add {M₁ M₂ X₁ X₂ Y : Type*} [Fintype Y] :
    ∀ {d k : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
      (f₁ : FeedbackEncoder M₁ X₁ Y (k + d)) (f₂ : FeedbackEncoder M₂ X₂ Y (k + d)),
      (schemeJointPMF Q π₀ f₁ f₂).map
          (fun my ↦ (my.1, fun j : Fin k ↦ my.2 (j.castLE (Nat.le_add_right k d)))) =
        schemeJointPMF Q π₀ (fun τ ↦ f₁ (τ.castLE (Nat.le_add_right k d)))
          (fun τ ↦ f₂ (τ.castLE (Nat.le_add_right k d)))
  | 0, k, Q, π₀, f₁, f₂ => by
      rw [show (fun my : (M₁ × M₂) × (Fin (k + 0) → Y) ↦
          (my.1, fun j : Fin k ↦ my.2 (j.castLE (Nat.le_add_right k 0)))) = id from
          funext fun ⟨m, y⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl), PMF.map_id]; rfl
  | d + 1, k, Q, π₀, f₁, f₂ => by
      rw [show (fun my : (M₁ × M₂) × (Fin (k + (d + 1)) → Y) ↦
          (my.1, fun j : Fin k ↦ my.2 (j.castLE (Nat.le_add_right k (d + 1))))) =
          (fun my : (M₁ × M₂) × (Fin (k + d) → Y) ↦
            (my.1, fun j : Fin k ↦ my.2 (j.castLE (Nat.le_add_right k d)))) ∘
          (fun my ↦ (my.1, Fin.init my.2)) from by ext my <;> rfl,
        ← PMF.map_comp, show (schemeJointPMF Q π₀ f₁ f₂).map (fun my ↦ (my.1, Fin.init my.2)) =
          schemeJointPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) from
          schemeJointPMF_map_init Q π₀ f₁ f₂]
      exact schemeJointPMF_map_prefix_add Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂)

private lemma schemeJointPMF_map_prefix {M₁ M₂ X₁ X₂ Y : Type*} [Fintype Y] {k n : ℕ}
    (hk : k ≤ n) (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    (schemeJointPMF Q π₀ f₁ f₂).map (fun my ↦ (my.1, fun j : Fin k ↦ my.2 (j.castLE hk))) =
      schemeJointPMF Q π₀ (fun τ ↦ f₁ (τ.castLE hk)) (fun τ ↦ f₂ (τ.castLE hk)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; exact schemeJointPMF_map_prefix_add Q π₀ f₁ f₂

private lemma causalTrajectoryPMF_map_encoders {M₁ M₂ X₁ X₂ Y : Type*}
    [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    (schemeJointPMF Q π₀ f₁ f₂).map
        (fun my ↦ (transmittedWord f₁ my.1.1 my.2, transmittedWord f₂ my.1.2 my.2, my.2)) =
      causalTrajectoryPMF Q (encodersToCausalInputPair πhat₀ f₁ f₂) := by
  classical
  ext ⟨x₁, x₂, y⟩
  rw [causalTrajectoryPMF_encodersToCausalInputPair Q π₀ πhat₀ hπ₀ f₁ f₂ x₁ x₂ y,
    PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
    Fintype.sum_prod_type_right, Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : transmittedWord f₁ m.1 y = x₁ ∧ transmittedWord f₂ m.2 y = x₂
    · rw [ite_eq_left h, ite_eq_left (by simp [h.1, h.2])]
    · rw [ite_eq_right h, ite_eq_right (by simpa [eq_comm] using h)]
  · intro y' _ hy'; exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun heq ↦
      hy' (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2.symm
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma condMutualInfoBase2_traj_to_prefix {Ω Ω' Ω'' α β γ₀ γ₁ γ₂ : Type*}
    [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂] (p : PMF Ω) (p' : PMF Ω') (p'' : PMF Ω'')
    (g' : Ω → Ω') (hg' : p.map g' = p') (g'' : Ω → Ω'') (hg'' : p.map g'' = p'')
    (U' : Ω' → α) (V' : Ω' → β) (W' : Ω' → γ₁) (U'' : Ω'' → α) (V'' : Ω'' → β) (W'' : Ω'' → γ₂)
    (W : Ω → γ₀) (e₁ : γ₀ ≃ γ₁) (e₂ : γ₀ ≃ γ₂) (hU : U' ∘ g' = U'' ∘ g'')
    (hV : V' ∘ g' = V'' ∘ g'') (hW₁ : ∀ ω, W' (g' ω) = e₁ (W ω))
    (hW₂ : ∀ ω, W'' (g'' ω) = e₂ (W ω)) :
    @condMutualInfoBase2 Ω' α β γ₁ ⊤ _ _ _ ⊤ ⊤ ⊤ U' V' W' (@PMF.toMeasure Ω' ⊤ p') =
      @condMutualInfoBase2 Ω'' α β γ₂ ⊤ _ _ _ ⊤ ⊤ ⊤ U'' V'' W'' (@PMF.toMeasure Ω'' ⊤ p'') := by
  let _ := Fintype.ofEquiv γ₁ e₁.symm
  exact (condMutualInfoBase2_eq_of_map_equiv p p' g' hg' U' V' W' W e₁ hW₁).symm.trans
    (by rw [hU, hV]; exact condMutualInfoBase2_eq_of_map_equiv p p'' g'' hg'' U'' V'' W'' W e₂ hW₂)

private lemma stepDirectedInfo_encodersToCausalInputPair_eq_prefix
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) (t : Fin n) :
    let q := encodersToCausalInputPair πhat₀ f₁ f₂
    let f₁s : FeedbackEncoder M₁ X₁ Y (t.val + 1) := fun τ ↦ f₁ (τ.castLE t.isLt)
    let f₂s : FeedbackEncoder M₂ X₂ Y (t.val + 1) := fun τ ↦ f₂ (τ.castLE t.isLt)
    let P_t := @PMF.toMeasure ((M₁ × M₂) × (Fin (t.val + 1) → Y)) ⊤ (schemeJointPMF Q π₀ f₁s f₂s)
    stepDirectedInfoUser1 Q q t =
      @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t.val + 1) → Y))
        X₁ Y (X₂ × ((Fin t.val → X₂) × (Fin t.val → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
        (fun ω ↦ f₁s (Fin.last t.val) ω.1.1 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t.val))
        (fun ω ↦ (f₂s (Fin.last t.val) ω.1.2 (Fin.init ω.2),
          (transmittedWord (initFeedbackEncoder f₂s) ω.1.2 (Fin.init ω.2), Fin.init ω.2))) P_t ∧
    stepDirectedInfoUser2 Q q t =
      @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t.val + 1) → Y))
        X₂ Y (X₁ × ((Fin t.val → X₁) × (Fin t.val → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
        (fun ω ↦ f₂s (Fin.last t.val) ω.1.2 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t.val))
        (fun ω ↦ (f₁s (Fin.last t.val) ω.1.1 (Fin.init ω.2),
          (transmittedWord (initFeedbackEncoder f₁s) ω.1.1 (Fin.init ω.2), Fin.init ω.2))) P_t ∧
    stepDirectedInfoSum Q q t =
      @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t.val + 1) → Y))
        (X₁ × X₂) Y (Fin t.val → Y) ⊤ _ _ _ ⊤ ⊤ ⊤
        (fun ω ↦ (f₁s (Fin.last t.val) ω.1.1 (Fin.init ω.2),
          f₂s (Fin.last t.val) ω.1.2 (Fin.init ω.2)))
        (fun ω ↦ ω.2 (Fin.last t.val)) (fun ω ↦ Fin.init ω.2) P_t := by
  intro q f₁s f₂s P_t
  let g_t : (M₁ × M₂) × (Fin n → Y) → (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) :=
    fun my ↦ (transmittedWord f₁ my.1.1 my.2, transmittedWord f₂ my.1.2 my.2, my.2)
  let g_p : (M₁ × M₂) × (Fin n → Y) → (M₁ × M₂) × (Fin (t.val + 1) → Y) :=
    fun my ↦ (my.1, inclusivePrefix t my.2)
  have hg_t := causalTrajectoryPMF_map_encoders Q π₀ πhat₀ hπ₀ f₁ f₂
  have hg_p := schemeJointPMF_map_prefix t.isLt Q π₀ f₁ f₂
  let eW₁ := ((Fin.snocEquiv (fun _ : Fin (t.val + 1) ↦ X₂)).symm.prodCongr
    (Equiv.refl (Fin t.val → Y))).trans (Equiv.prodAssoc _ _ _)
  let eW₂ := ((Fin.snocEquiv (fun _ : Fin (t.val + 1) ↦ X₁)).symm.prodCongr
    (Equiv.refl (Fin t.val → Y))).trans (Equiv.prodAssoc _ _ _)
  refine ⟨condMutualInfoBase2_traj_to_prefix (schemeJointPMF Q π₀ f₁ f₂)
      (causalTrajectoryPMF Q q) (schemeJointPMF Q π₀ f₁s f₂s) g_t hg_t g_p hg_p
      _ _ _ _ _ _ _ (Equiv.refl _) eW₁ rfl rfl (fun _ ↦ rfl)
      (fun _ ↦ Prod.ext rfl (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))),
    condMutualInfoBase2_traj_to_prefix (schemeJointPMF Q π₀ f₁ f₂)
      (causalTrajectoryPMF Q q) (schemeJointPMF Q π₀ f₁s f₂s) g_t hg_t g_p hg_p
      _ _ _ _ _ _ _ (Equiv.refl _) eW₂ rfl rfl (fun _ ↦ rfl)
      (fun _ ↦ Prod.ext rfl (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))),
    condMutualInfoBase2_traj_to_prefix (schemeJointPMF Q π₀ f₁ f₂)
      (causalTrajectoryPMF Q q) (schemeJointPMF Q π₀ f₁s f₂s) g_t hg_t g_p hg_p
      _ _ _ _ _ _ _ (Equiv.refl _) (Equiv.refl _) rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

private lemma causalTrajectoryMeasure_def {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    causalTrajectoryMeasure Q q = @PMF.toMeasure _ ⊤ (causalTrajectoryPMF Q q) := rfl

private lemma stepDirectedInfoUser1_def {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    stepDirectedInfoUser1 Q q t =
      @condMutualInfoBase2 ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y))
        X₁ Y ((Fin (t.val + 1) → X₂) × (Fin t.val → Y)) ⊤ _ _ _ ⊤ ⊤ ⊤
        (fun w ↦ w.1 t) (fun w ↦ w.2.2 t)
        (fun w ↦ (inclusivePrefix t w.2.1, historyPrefix t w.2.2))
        (causalTrajectoryMeasure Q q) := rfl

private lemma stepDirectedInfoSum_def {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    stepDirectedInfoSum Q q t =
      @condMutualInfoBase2 ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y))
        (X₁ × X₂) Y (Fin t.val → Y) ⊤ _ _ _ ⊤ ⊤ ⊤
        (fun w ↦ (w.1 t, w.2.1 t)) (fun w ↦ w.2.2 t) (fun w ↦ historyPrefix t w.2.2)
        (causalTrajectoryMeasure Q q) := rfl

private lemma toMeasure_map_singleton_eq_sum {Ω S : Type*} [Fintype Ω] [DecidableEq S]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF Ω) (g : Ω → S) (s : S) :
    ((PMF.toMeasure p).map g).real {s} = (∑ ω : Ω, if g ω = s then p ω else 0).toReal := by
  rw [Measure.real_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton s),
    PMF.toMeasure_apply_fintype]
  congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : g ω = s <;> simp [Set.mem_preimage, h]

private lemma condEntropyRVReal_channel_eq_sum
    {Ω α₁ α₂ β δ : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β] [Fintype δ]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β] [DecidableEq δ] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSingletonClass α₁]
    [MeasurableSpace α₂] [MeasurableSingletonClass α₂] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (p : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) (W : Ω → δ)
    (Wch : DiscreteChannel (α₁ × α₂) β)
    (hfac : ∀ (a : α₁ × α₂) (c : δ) (b : β),
      (∑ ω : Ω, if V ω = b ∧ U₁ ω = a.1 ∧ U₂ ω = a.2 ∧ W ω = c then p ω else 0) =
        (∑ ω : Ω, if U₁ ω = a.1 ∧ U₂ ω = a.2 ∧ W ω = c then p ω else 0) * Wch a b) :
    condEntropyRVReal V (fun ω ↦ ((U₁ ω, U₂ ω), W ω)) (PMF.toMeasure p) =
      ∑ a : α₁ × α₂, ((PMF.toMeasure p).map fun ω ↦ (U₁ ω, U₂ ω)).real {a} *
        pmfShannonEntropyReal (Wch a) :=
  condEntropyRVReal_of_channel_factorization Wch Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable fun a c b ↦ by
      rw [toMeasure_map_singleton_eq_sum p, toMeasure_map_singleton_eq_sum p, ← ENNReal.toReal_mul]
      congr 1
      rw [show (∑ ω : Ω, if (V ω, ((U₁ ω, U₂ ω), W ω)) = (b, (a, c)) then p ω else 0) =
          ∑ ω : Ω, if V ω = b ∧ U₁ ω = a.1 ∧ U₂ ω = a.2 ∧ W ω = c then p ω else 0 from
        Finset.sum_congr rfl fun ω _ ↦ by simp [Prod.ext_iff, and_assoc],
        show (∑ ω : Ω, if ((U₁ ω, U₂ ω), W ω) = (a, c) then p ω else 0) =
          ∑ ω : Ω, if U₁ ω = a.1 ∧ U₂ ω = a.2 ∧ W ω = c then p ω else 0 from
        Finset.sum_congr rfl fun ω _ ↦ by simp [Prod.ext_iff, and_assoc], hfac a c b]

private lemma condMutualInfoBase2_le_of_channel
    {Ω α₁ α₂ β γ γ₀ : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β] [Fintype γ]
    [Fintype γ₀] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β] [DecidableEq γ]
    [DecidableEq γ₀] (p : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) (Z : Ω → γ)
    (Z₀ : Ω → γ₀) (Wch : DiscreteChannel (α₁ × α₂) β) (proj : γ → γ₀)
    (hproj : ∀ ω, Z₀ ω = proj (Z ω))
    (hfacZ : ∀ (a : α₁ × α₂) (c : γ) (b : β),
      (∑ ω : Ω, if V ω = b ∧ U₁ ω = a.1 ∧ U₂ ω = a.2 ∧ Z ω = c then p ω else 0) =
        (∑ ω : Ω, if U₁ ω = a.1 ∧ U₂ ω = a.2 ∧ Z ω = c then p ω else 0) * Wch a b)
    (hfacZ₀ : ∀ (a : α₁ × α₂) (c : γ₀) (b : β),
      (∑ ω : Ω, if V ω = b ∧ U₁ ω = a.1 ∧ U₂ ω = a.2 ∧ Z₀ ω = c then p ω else 0) =
        (∑ ω : Ω, if U₁ ω = a.1 ∧ U₂ ω = a.2 ∧ Z₀ ω = c then p ω else 0) * Wch a b) :
    @condMutualInfoBase2 Ω α₁ β (α₂ × γ) ⊤ _ _ _ ⊤ ⊤ ⊤ U₁ V (fun ω ↦ (U₂ ω, Z ω))
        (@PMF.toMeasure Ω ⊤ p) ≤
      @condMutualInfoBase2 Ω (α₁ × α₂) β γ₀ ⊤ _ _ _ ⊤ ⊤ ⊤ (fun ω ↦ (U₁ ω, U₂ ω)) V Z₀
        (@PMF.toMeasure Ω ⊤ p) := by
  let _ : MeasurableSpace Ω := ⊤; have _ := mscTop Ω
  let _ : MeasurableSpace α₁ := ⊤; let _ : MeasurableSpace α₂ := ⊤; let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤; let _ : MeasurableSpace γ₀ := ⊤
  have _ := mscTop α₁; have _ := mscTop α₂; have _ := mscTop β
  have _ := mscTop γ; have _ := mscTop γ₀; have _ := PMF.toMeasure.isProbabilityMeasure p
  have hdrop : condEntropyRVReal V (fun ω ↦ (U₂ ω, Z ω)) (@PMF.toMeasure Ω ⊤ p) ≤
      condEntropyRVReal V Z₀ (@PMF.toMeasure Ω ⊤ p) := by
    rw [show Z₀ = (fun q : α₂ × γ ↦ proj q.2) ∘ (fun ω ↦ (U₂ ω, Z ω)) from funext hproj]
    exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have heq : condEntropyRVReal V (fun ω ↦ (U₁ ω, (U₂ ω, Z ω))) (@PMF.toMeasure Ω ⊤ p) =
      condEntropyRVReal V (fun ω ↦ ((U₁ ω, U₂ ω), Z₀ ω)) (@PMF.toMeasure Ω ⊤ p) := by
    rw [condEntropyRVReal_eq_of_mutual_comp V (fun ω ↦ (U₁ ω, (U₂ ω, Z ω)))
        (fun ω ↦ ((U₁ ω, U₂ ω), Z ω)) (@PMF.toMeasure Ω ⊤ p)
        ⟨fun t ↦ (t.1.1, (t.1.2, t.2)), rfl⟩ ⟨fun t ↦ ((t.1, t.2.1), t.2.2), rfl⟩,
      condEntropyRVReal_channel_eq_sum p U₁ U₂ V Z Wch hfacZ,
      condEntropyRVReal_channel_eq_sum p U₁ U₂ V Z₀ Wch hfacZ₀]
  rw [← mul_le_mul_iff_left₀ (Real.log_pos one_lt_two),
    condMutualInfoBase2_mul_log_eq_sub_right p U₁ V (fun ω ↦ (U₂ ω, Z ω)),
    condMutualInfoBase2_mul_log_eq_sub_right p (fun ω ↦ (U₁ ω, U₂ ω)) V Z₀,
    ← prod_top_eq_top α₂ γ, ← prod_top_eq_top α₁ (α₂ × γ), ← prod_top_eq_top α₂ γ,
    ← prod_top_eq_top (α₁ × α₂) γ₀, ← prod_top_eq_top α₁ α₂]
  exact sub_le_sub hdrop heq.symm.le

private lemma condMutualInfoBase2_prod_comm {Ω α₁ α₂ β γ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β] [Fintype γ] (p : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) (W : Ω → γ) :
    @condMutualInfoBase2 Ω (α₁ × α₂) β γ ⊤ _ _ _ ⊤ ⊤ ⊤ (fun ω ↦ (U₁ ω, U₂ ω)) V W
        (@PMF.toMeasure Ω ⊤ p) =
      @condMutualInfoBase2 Ω (α₂ × α₁) β γ ⊤ _ _ _ ⊤ ⊤ ⊤ (fun ω ↦ (U₂ ω, U₁ ω)) V W
        (@PMF.toMeasure Ω ⊤ p) := by
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace α₁ := ⊤; let _ : MeasurableSpace α₂ := ⊤
  let _ : MeasurableSpace β := ⊤; let _ : MeasurableSpace γ := ⊤
  have _ := mscTop α₁; have _ := mscTop α₂; have _ := mscTop β; have _ := mscTop γ
  rw [← prod_top_eq_top α₁ α₂, ← prod_top_eq_top α₂ α₁, condMutualInfoBase2_def,
    condMutualInfoBase2_def, condMutualInfoRVReal_def, condMutualInfoRVReal_def]
  let eSw : (α₁ × α₂) ≃ᵐ (α₂ × α₁) :=
    ⟨Equiv.prodComm α₁ α₂, Measurable.of_discrete, Measurable.of_discrete⟩
  let eSw' : ((α₁ × α₂) × β) ≃ᵐ ((α₂ × α₁) × β) :=
    ⟨(Equiv.prodComm α₁ α₂).prodCongr (Equiv.refl β), Measurable.of_discrete,
      Measurable.of_discrete⟩
  rw [← condEntropyRVReal_comp_equiv_left eSw (U := fun ω ↦ (U₁ ω, U₂ ω)) (V := W)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    ← condEntropyRVReal_comp_equiv_left eSw' (U := fun ω ↦ ((U₁ ω, U₂ ω), V ω)) (V := W)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]; rfl

private lemma schemeJointPMF_channel_sum {M₁ M₂ X₁ X₂ Y γ : Type*} [Fintype M₁] [Fintype M₂]
    [Fintype Y] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y] [DecidableEq γ] {k : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (f₁s : FeedbackEncoder M₁ X₁ Y (k + 1))
    (f₂s : FeedbackEncoder M₂ X₂ Y (k + 1)) (Z : (M₁ × M₂) × (Fin k → Y) → γ)
    (a₁ : X₁) (a₂ : X₂) (c : γ) (b : Y) :
    (∑ ω : (M₁ × M₂) × (Fin (k + 1) → Y),
      if ω.2 (Fin.last k) = b ∧ f₁s (Fin.last k) ω.1.1 (Fin.init ω.2) = a₁ ∧
          f₂s (Fin.last k) ω.1.2 (Fin.init ω.2) = a₂ ∧ Z (ω.1, Fin.init ω.2) = c then
        schemeJointPMF Q π₀ f₁s f₂s ω else 0) =
      (∑ ω : (M₁ × M₂) × (Fin (k + 1) → Y),
        if f₁s (Fin.last k) ω.1.1 (Fin.init ω.2) = a₁ ∧
            f₂s (Fin.last k) ω.1.2 (Fin.init ω.2) = a₂ ∧ Z (ω.1, Fin.init ω.2) = c then
          schemeJointPMF Q π₀ f₁s f₂s ω else 0) * Q (a₁, a₂) b := by
  let e := Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Y)
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun yPrev _ ↦ ?_; rw [Finset.sum_eq_single b]
  · simp only [e, Fin.snocEquiv_apply, @Fin.snoc_last k (fun _ ↦ Y),
      @Fin.init_snoc k (fun _ ↦ Y)]
    by_cases hc : f₁s (Fin.last k) m.1 yPrev = a₁ ∧ f₂s (Fin.last k) m.2 yPrev = a₂ ∧
        Z (m, yPrev) = c
    · rw [ite_eq_left ⟨trivial, hc⟩]
      have hR : (∑ yLast : Y, if f₁s (Fin.last k) m.1 yPrev = a₁ ∧
            f₂s (Fin.last k) m.2 yPrev = a₂ ∧ Z (m, yPrev) = c then
          schemeJointPMF Q π₀ f₁s f₂s (m, Fin.snoc yPrev yLast) else 0) =
          schemeJointPMF Q π₀ (initFeedbackEncoder f₁s) (initFeedbackEncoder f₂s) (m, yPrev) := by
        simp_rw [ite_eq_left hc, schemeJointPMF_apply, outputLikelihood_snoc, ← mul_assoc,
          ← schemeJointPMF_apply, hc.1, hc.2.1, ← Finset.mul_sum, show (∑ yLast : Y,
          Q (a₁, a₂) yLast) = 1 from by rw [← tsum_fintype (L := SummationFilter.unconditional _),
          (Q _).tsum_coe], mul_one]
      rw [hR, schemeJointPMF_apply, outputLikelihood_snoc, ← mul_assoc,
        ← schemeJointPMF_apply, hc.1, hc.2.1]
    · rw [ite_eq_right (fun h ↦ hc h.2)]
      exact (mul_eq_zero_of_left (Finset.sum_eq_zero fun yLast _ ↦ ite_eq_right hc) _).symm
  · intro yLast _ hyLast; exact ite_eq_right fun h ↦ hyLast (by simpa [e] using h.1)
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma schemeJointPMF_channel_sum_swap {M₁ M₂ X₁ X₂ Y γ : Type*} [Fintype M₁] [Fintype M₂]
    [Fintype Y] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y] [DecidableEq γ] {k : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (f₁s : FeedbackEncoder M₁ X₁ Y (k + 1))
    (f₂s : FeedbackEncoder M₂ X₂ Y (k + 1)) (Z : (M₁ × M₂) × (Fin k → Y) → γ)
    (a₂ : X₂) (a₁ : X₁) (c : γ) (b : Y) :
    (∑ ω : (M₁ × M₂) × (Fin (k + 1) → Y),
      if ω.2 (Fin.last k) = b ∧ f₂s (Fin.last k) ω.1.2 (Fin.init ω.2) = a₂ ∧
          f₁s (Fin.last k) ω.1.1 (Fin.init ω.2) = a₁ ∧ Z (ω.1, Fin.init ω.2) = c then
        schemeJointPMF Q π₀ f₁s f₂s ω else 0) =
      (∑ ω : (M₁ × M₂) × (Fin (k + 1) → Y),
        if f₂s (Fin.last k) ω.1.2 (Fin.init ω.2) = a₂ ∧
            f₁s (Fin.last k) ω.1.1 (Fin.init ω.2) = a₁ ∧ Z (ω.1, Fin.init ω.2) = c then
          schemeJointPMF Q π₀ f₁s f₂s ω else 0) * Q (a₁, a₂) b := by
  refine (Finset.sum_congr rfl fun ω _ ↦ if_congr ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h3, h2, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h3, h2, h4⟩⟩ rfl rfl).trans
    ((schemeJointPMF_channel_sum Q π₀ f₁s f₂s Z a₁ a₂ c b).trans ?_)
  exact congrArg (· * Q (a₁, a₂) b) (Finset.sum_congr rfl fun ω _ ↦ if_congr
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩ rfl rfl)

private lemma stepDirectedInfo_le_sum
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) (t : Fin n) :
    stepDirectedInfoUser1 Q (encodersToCausalInputPair πhat₀ f₁ f₂) t ≤
        stepDirectedInfoSum Q (encodersToCausalInputPair πhat₀ f₁ f₂) t ∧
      stepDirectedInfoUser2 Q (encodersToCausalInputPair πhat₀ f₁ f₂) t ≤
        stepDirectedInfoSum Q (encodersToCausalInputPair πhat₀ f₁ f₂) t := by
  classical
  have hpref := stepDirectedInfo_encodersToCausalInputPair_eq_prefix Q π₀ πhat₀ hπ₀ f₁ f₂ t
  dsimp only at hpref
  set f₁s : FeedbackEncoder M₁ X₁ Y (t.val + 1) := fun τ ↦ f₁ (τ.castLE t.isLt)
  set f₂s : FeedbackEncoder M₂ X₂ Y (t.val + 1) := fun τ ↦ f₂ (τ.castLE t.isLt)
  rw [hpref.1, hpref.2.1, hpref.2.2]
  refine ⟨condMutualInfoBase2_le_of_channel (schemeJointPMF Q π₀ f₁s f₂s)
      (fun ω ↦ f₁s (Fin.last t.val) ω.1.1 (Fin.init ω.2))
      (fun ω ↦ f₂s (Fin.last t.val) ω.1.2 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t.val))
      (fun ω ↦ (transmittedWord (initFeedbackEncoder f₂s) ω.1.2 (Fin.init ω.2), Fin.init ω.2))
      (fun ω ↦ Fin.init ω.2) Q Prod.snd (fun _ ↦ rfl)
      (fun a c b ↦ schemeJointPMF_channel_sum Q π₀ f₁s f₂s
        (fun p ↦ (transmittedWord (initFeedbackEncoder f₂s) p.1.2 p.2, p.2)) a.1 a.2 c b)
      (fun a c b ↦ schemeJointPMF_channel_sum Q π₀ f₁s f₂s Prod.snd a.1 a.2 c b), ?_⟩
  rw [condMutualInfoBase2_prod_comm]
  exact condMutualInfoBase2_le_of_channel (schemeJointPMF Q π₀ f₁s f₂s)
    (fun ω ↦ f₂s (Fin.last t.val) ω.1.2 (Fin.init ω.2))
    (fun ω ↦ f₁s (Fin.last t.val) ω.1.1 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t.val))
    (fun ω ↦ (transmittedWord (initFeedbackEncoder f₁s) ω.1.1 (Fin.init ω.2), Fin.init ω.2))
    (fun ω ↦ Fin.init ω.2) (fun p ↦ Q (p.2, p.1)) Prod.snd (fun _ ↦ rfl)
    (fun a c b ↦ schemeJointPMF_channel_sum_swap Q π₀ f₁s f₂s
      (fun p ↦ (transmittedWord (initFeedbackEncoder f₁s) p.1.1 p.2, p.2)) a.1 a.2 c b)
    (fun a c b ↦ schemeJointPMF_channel_sum_swap Q π₀ f₁s f₂s Prod.snd a.1 a.2 c b)

private lemma sum_stepDirectedInfoSum_encoders_le_log_card
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    ∑ t : Fin n, stepDirectedInfoSum Q (encodersToCausalInputPair πhat₀ f₁ f₂) t ≤
      Real.logb 2 (Fintype.card (M₁ × M₂)) := by
  classical
  have hne : Nonempty (M₁ × M₂) := ⟨π₀.support_nonempty.some⟩
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)).trans' (by simp)
  · let q := encodersToCausalInputPair πhat₀ f₁ f₂
    let g_t : (M₁ × M₂) × (Fin n → Y) → (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) :=
      fun my ↦ (transmittedWord f₁ my.1.1 my.2, transmittedWord f₂ my.1.2 my.2, my.2)
    have hg_t := causalTrajectoryPMF_map_encoders Q π₀ πhat₀ hπ₀ f₁ f₂
    let _ : MeasurableSpace ((M₁ × M₂) × (Fin n → Y)) := ⊤
    let _ : MeasurableSpace (M₁ × M₂) := ⊤; let _ : MeasurableSpace (X₁ × X₂) := ⊤
    let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSpace (Fin n → Option Y) := ⊤
    have _ := mscTop ((M₁ × M₂) × (Fin n → Y)); have _ := mscTop (M₁ × M₂)
    have _ := mscTop (X₁ × X₂); have _ := mscTop Y; have _ := mscTop (Fin n → Option Y)
    let P := @PMF.toMeasure ((M₁ × M₂) × (Fin n → Y)) ⊤ (schemeJointPMF Q π₀ f₁ f₂)
    have _ := PMF.toMeasure.isProbabilityMeasure (schemeJointPMF Q π₀ f₁ f₂)
    let y₀ : Fin n → Y := (schemeJointPMF Q π₀ f₁ f₂).support_nonempty.some.2
    let Z : ℕ → (M₁ × M₂) × (Fin n → Y) → Fin n → Option Y := fun k ω j ↦
      if j.val < k then some (ω.2 j) else none
    let H : ℕ → ℝ := fun k ↦ condEntropyRVReal Prod.fst (Z k) P
    have hstep : ∀ t : Fin n, stepDirectedInfoSum Q q t * Real.log 2 ≤ H t.val - H (t.val + 1) :=
        fun t ↦ by
      have htr := condMutualInfoBase2_eq_of_map_equiv (schemeJointPMF Q π₀ f₁ f₂)
        (causalTrajectoryPMF Q q) g_t hg_t (fun w ↦ (w.1 t, w.2.1 t)) (fun w ↦ w.2.2 t)
        (fun w ↦ historyPrefix t w.2.2) (fun my ↦ historyPrefix t my.2)
        (Equiv.refl _) (fun _ ↦ rfl)
      let _ : MeasurableSpace (Fin t.val → Y) := ⊤; have _ := mscTop (Fin t.val → Y)
      let X_t : (M₁ × M₂) × (Fin n → Y) → X₁ × X₂ :=
        fun ω ↦ (f₁ t ω.1.1 (historyPrefix t ω.2), f₂ t ω.1.2 (historyPrefix t ω.2))
      let Y_t : (M₁ × M₂) × (Fin n → Y) → Y := fun ω ↦ ω.2 t
      let Y_p : (M₁ × M₂) × (Fin n → Y) → Fin t.val → Y := fun ω ↦ historyPrefix t ω.2
      rw [stepDirectedInfoSum_def, causalTrajectoryMeasure_def, ← htr]
      have hdet : condEntropyRVReal Y_t (fun ω ↦ (ω.1, Y_p ω)) P ≤
          condEntropyRVReal Y_t (fun ω ↦ (X_t ω, Y_p ω)) P :=
        condEntropyRVReal_le_comp_right (h := fun mp : (M₁ × M₂) × (Fin t.val → Y) ↦
          ((f₁ t mp.1.1 mp.2, f₂ t mp.1.2 mp.2), mp.2))
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete
      have hHt : H t.val = condEntropyRVReal Prod.fst Y_p P :=
        condEntropyRVReal_eq_of_mutual_comp Prod.fst (Z t.val) Y_p P
          ⟨fun yp j ↦ if h : j.val < t.val then some (yp ⟨j.val, h⟩) else none,
            funext fun ω ↦ funext fun j ↦ by simp [Z, Y_p, historyPrefix_apply]⟩
          ⟨fun z j ↦ (z ⟨j.val, j.isLt.trans t.isLt⟩).getD (y₀ ⟨j.val, j.isLt.trans t.isLt⟩),
            funext fun ω ↦ funext fun j ↦ by
              dsimp only [Function.comp_apply, Z, Y_p]
              rw [historyPrefix_apply, ite_eq_left j.isLt]; rfl⟩
      have hHs : H (t.val + 1) = condEntropyRVReal Prod.fst (fun ω ↦ (Y_t ω, Y_p ω)) P :=
        condEntropyRVReal_eq_of_mutual_comp Prod.fst (Z (t.val + 1)) (fun ω ↦ (Y_t ω, Y_p ω)) P
          ⟨fun yyp j ↦ if h : j.val < t.val then some (yyp.2 ⟨j.val, h⟩)
            else if j = t then some yyp.1 else none,
            funext fun ω ↦ funext fun j ↦ by
              dsimp [Z, Y_t, Y_p]
              by_cases h1 : j.val < t.val
              · simp [h1, Nat.lt_succ_of_lt h1]
              · by_cases h2 : j = t
                · subst h2; simp
                · have h3 : ¬ j.val < t.val + 1 := by simp [Fin.ext_iff] at h2; omega
                  simp [h1, h2, h3]⟩
          ⟨fun z ↦ ((z t).getD (y₀ t),
              fun j ↦ (z ⟨j.val, j.isLt.trans t.isLt⟩).getD (y₀ ⟨j.val, j.isLt.trans t.isLt⟩)),
            funext fun ω ↦ Prod.ext (by simp [Z, Y_t]) (funext fun j ↦ by
              dsimp only [Function.comp_apply, Z, Y_p]
              rw [historyPrefix_apply, ite_eq_left (Nat.lt_succ_of_lt j.isLt)]; rfl)⟩
      have hsub₁ := condMutualInfoBase2_mul_log_eq_sub_right (schemeJointPMF Q π₀ f₁ f₂) X_t Y_t Y_p
      have hsub₂ := condMutualInfoBase2_mul_log_eq_sub_right (schemeJointPMF Q π₀ f₁ f₂)
        Prod.fst Y_t Y_p
      have hsub₃ := condMutualInfoBase2_mul_log_eq_sub_left (schemeJointPMF Q π₀ f₁ f₂)
        Prod.fst Y_t Y_p
      calc @condMutualInfoBase2 _ (X₁ × X₂) Y (Fin t.val → Y) ⊤ _ _ _ ⊤ ⊤ ⊤ X_t Y_t Y_p P *
              Real.log 2
          = @condEntropyRVReal _ Y (Fin t.val → Y) ⊤ _ _ ⊤ ⊤ Y_t Y_p P -
              @condEntropyRVReal _ Y ((X₁ × X₂) × (Fin t.val → Y)) ⊤ _ _ ⊤ ⊤ Y_t
                (fun ω ↦ (X_t ω, Y_p ω)) P := hsub₁
        _ ≤ @condEntropyRVReal _ Y (Fin t.val → Y) ⊤ _ _ ⊤ ⊤ Y_t Y_p P -
              @condEntropyRVReal _ Y ((M₁ × M₂) × (Fin t.val → Y)) ⊤ _ _ ⊤ ⊤ Y_t
                (fun ω ↦ (ω.1, Y_p ω)) P := by
            rw [← prod_top_eq_top (X₁ × X₂) (Fin t.val → Y),
              ← prod_top_eq_top (M₁ × M₂) (Fin t.val → Y)]
            exact sub_le_sub_left hdet _
        _ = @condMutualInfoBase2 _ (M₁ × M₂) Y (Fin t.val → Y) ⊤ _ _ _ ⊤ ⊤ ⊤ Prod.fst Y_t Y_p P *
              Real.log 2 := hsub₂.symm
        _ = @condEntropyRVReal _ (M₁ × M₂) (Fin t.val → Y) ⊤ _ _ ⊤ ⊤ Prod.fst Y_p P -
              @condEntropyRVReal _ (M₁ × M₂) (Y × (Fin t.val → Y)) ⊤ _ _ ⊤ ⊤ Prod.fst
                (fun ω ↦ (Y_t ω, Y_p ω)) P := hsub₃
        _ = H t.val - H (t.val + 1) := by
            rw [← prod_top_eq_top Y _]; exact congrArg₂ (· - ·) hHt.symm hHs.symm
    have hsum : (∑ t : Fin n, stepDirectedInfoSum Q q t) * Real.log 2 ≤ H 0 - H n := by
      rw [Finset.sum_mul]; refine (Finset.sum_le_sum fun t _ ↦ hstep t).trans ?_
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ H k - H (k + 1)), Finset.sum_range_sub']
    have hH0 : H 0 ≤ Real.log (Fintype.card (M₁ × M₂)) := by
      dsimp [H]; rw [show Z 0 = fun _ _ ↦ none from funext fun _ ↦ funext fun _ ↦ rfl,
        condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable,
        shannonEntropyRVReal_def]; exact shannonEntropyReal_le_log_card _
    have hHn : 0 ≤ H n := condEntropyRVReal_nonneg _ _ P
    rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]; linarith

/-- **Fixed-message entropy upper bound**: for `n ≥ 1`, product prior `π₀`, and feedback encoders
`(f₁, f₂)`, `weightedDirectedInfo Q (encodersToCausalInputPair πhat₀ f₁ f₂) lam ≤
(lam.lam₁ + lam.lam₂ + lam.lam₃) * Real.logb 2 (Fintype.card (M₁ × M₂)) / n`. -/
theorem weightedDirectedInfo_encoders_le_log_card
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂) (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    weightedDirectedInfo Q (encodersToCausalInputPair πhat₀ f₁ f₂) lam ≤
      (lam.lam₁ + lam.lam₂ + lam.lam₃) * Real.logb 2 (Fintype.card (M₁ × M₂)) / (n : ℝ) := by
  rw [weightedDirectedInfo_eq_sum_steps]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  set q := encodersToCausalInputPair πhat₀ f₁ f₂
  refine ((Finset.sum_le_sum fun t _ ↦ by
      have hle := stepDirectedInfo_le_sum Q π₀ πhat₀ hπ₀ f₁ f₂ t
      nlinarith [lam.lam₁_nonneg, lam.lam₂_nonneg, lam.lam₃_nonneg] :
    ∑ t : Fin n, (lam.lam₁ * stepDirectedInfoUser1 Q q t + lam.lam₂ * stepDirectedInfoUser2 Q q t +
      lam.lam₃ * stepDirectedInfoSum Q q t) ≤
    ∑ t : Fin n, (lam.lam₁ + lam.lam₂ + lam.lam₃) * stepDirectedInfoSum Q q t)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_stepDirectedInfoSum_encoders_le_log_card Q π₀ πhat₀ hπ₀ f₁ f₂)
    (by linarith [lam.lam₁_nonneg, lam.lam₂_nonneg, lam.lam₃_nonneg])

/-- Corollary: `jointCapacityBellmanValue Q lam n (diracJointBelief π₀ (fun _ ↦ πhat₀)) / n ≤
(lam.lam₁ + lam.lam₂ + lam.lam₃) * Real.logb 2 (Fintype.card (M₁ × M₂)) / n`. -/
theorem jointCapacityBellmanValue_div_le_log_card
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq M₁] [DecidableEq M₂] [Nonempty X₁] [Nonempty X₂] {n : ℕ} (hn : 1 ≤ n)
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2) :
    jointCapacityBellmanValue Q lam n (diracJointBelief π₀ (fun _ ↦ πhat₀)) / (n : ℝ) ≤
      (lam.lam₁ + lam.lam₂ + lam.lam₃) * Real.logb 2 (Fintype.card (M₁ × M₂)) / (n : ℝ) := by
  obtain ⟨f₁, f₂, heq, _⟩ := exists_encoders_attaining_bellman hn Q lam π₀ πhat₀ hπ₀
  rw [← heq]; exact weightedDirectedInfo_encoders_le_log_card Q lam π₀ πhat₀ hπ₀ f₁ f₂

private lemma condMutualInfoBase2_le_logb_card_right
    {Ω α β γ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
      [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P] :
    condMutualInfoBase2 U V W P ≤ Real.logb 2 (Fintype.card β) := by
  have hU : AEMeasurable U P := Measurable.of_discrete.aemeasurable
  have hV : AEMeasurable V P := Measurable.of_discrete.aemeasurable
  have hW : AEMeasurable W P := Measurable.of_discrete.aemeasurable
  have _ : IsProbabilityMeasure (P.map V) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hV MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have h1 : condMutualInfoRVReal U V W P ≤ Real.log (Fintype.card β) := by
    rw [condMutualInfoRVReal_comm hU hV hW, condMutualInfoRVReal_eq_cond_sub hV hU hW]
    have hnn := condEntropyRVReal_nonneg V (fun ω ↦ (U ω, W ω)) P
    have hle1 := condEntropyRVReal_le_shannonEntropyRVReal hV hW
    have hle2 : shannonEntropyRVReal V P ≤ Real.log (Fintype.card β) := by
      rw [shannonEntropyRVReal_def]; exact shannonEntropyReal_le_log_card (P.map V)
    linarith
  rw [condMutualInfoBase2_def, Real.logb]
  exact div_le_div_of_nonneg_right h1 (Real.log_pos one_lt_two).le

private lemma weightedDirectedInfo_le_logb_card_right
    {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y] [Nonempty Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) (lam : RateWeights) :
    weightedDirectedInfo Q q lam ≤
      (lam.lam₁ + lam.lam₂ + lam.lam₃) * Real.logb 2 (Fintype.card Y) := by
  let _ : MeasurableSpace ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) := ⊤
  let _ : MeasurableSpace X₁ := ⊤; let _ : MeasurableSpace X₂ := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ := mscTop ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y))
  have _ := mscTop X₁; have _ := mscTop X₂; have _ := mscTop Y
  have _ : IsProbabilityMeasure (causalTrajectoryMeasure Q q) := by
    rw [causalTrajectoryMeasure_def]; infer_instance
  have hs : ∀ t : Fin n, stepDirectedInfoUser1 Q q t ≤ Real.logb 2 (Fintype.card Y) ∧
      stepDirectedInfoUser2 Q q t ≤ Real.logb 2 (Fintype.card Y) ∧
      stepDirectedInfoSum Q q t ≤ Real.logb 2 (Fintype.card Y) := fun t ↦ by
    let _ : MeasurableSpace (Fin t.val → Y) := ⊤; have _ := mscTop (Fin t.val → Y)
    let _ : MeasurableSpace ((Fin (t.val + 1) → X₁) × (Fin t.val → Y)) := ⊤
    let _ : MeasurableSpace ((Fin (t.val + 1) → X₂) × (Fin t.val → Y)) := ⊤
    have _ := mscTop ((Fin (t.val + 1) → X₁) × (Fin t.val → Y))
    have _ := mscTop ((Fin (t.val + 1) → X₂) × (Fin t.val → Y))
    refine ⟨condMutualInfoBase2_le_logb_card_right, condMutualInfoBase2_le_logb_card_right, ?_⟩
    rw [stepDirectedInfoSum_def, causalTrajectoryMeasure_def, ← prod_top_eq_top X₁ X₂]
    exact condMutualInfoBase2_le_logb_card_right
  have havg : ∀ f : Fin n → ℝ, (∀ t, f t ≤ Real.logb 2 (Fintype.card Y)) →
      (∑ t : Fin n, f t) / (n : ℝ) ≤ Real.logb 2 (Fintype.card Y) := fun f hf ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, div_zero]
      exact Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
      exact (Finset.sum_le_sum fun t _ ↦ hf t).trans_eq (by simp [mul_comm])
  rw [weightedDirectedInfo_eq_sum_steps, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, add_div, add_div, mul_div_assoc,
    mul_div_assoc, mul_div_assoc]
  have hm1 := mul_le_mul_of_nonneg_left (havg _ fun t ↦ (hs t).1) lam.lam₁_nonneg
  have hm2 := mul_le_mul_of_nonneg_left (havg _ fun t ↦ (hs t).2.1) lam.lam₂_nonneg
  have hm3 := mul_le_mul_of_nonneg_left (havg _ fun t ↦ (hs t).2.2) lam.lam₃_nonneg
  linarith

private lemma sum_pi_uniformFin2_split {n : ℕ} (t : Fin n) (a : Fin 2) (yp : Fin t.val → Fin 2) :
    (∑ x₁ : Fin n → Fin 2, if x₁ t = a ∧ historyPrefix t x₁ = yp then
        PMF.pi (fun _ : Fin n ↦ uniformFin2PMF) x₁ else 0) =
    (PMF.pi (fun _ : Fin n ↦ uniformFin2PMF)).map (historyPrefix t) yp * uniformFin2PMF a := by
  classical
  let Un := PMF.pi (fun _ : Fin n ↦ uniformFin2PMF)
  let S : Fin 2 → ℝ≥0∞ := fun b ↦
    ∑ x₁ : Fin n → Fin 2, if x₁ t = b ∧ historyPrefix t x₁ = yp then Un x₁ else 0
  have h01 : ∀ v : Fin 2, v = 0 ∨ v = 1 := fun v ↦ by
    by_cases hv : v = 0 <;> [exact Or.inl hv;
      exact Or.inr (Fin.ext (by have := v.isLt; have : v.val ≠ 0 := fun h ↦ hv (Fin.ext h); omega))]
  let sw : (Fin n → Fin 2) → (Fin n → Fin 2) := fun x₁ ↦ Function.update x₁ t (1 - x₁ t)
  have hsw_inv : Function.Involutive sw := fun x₁ ↦ by
    ext i; by_cases hi : i = t
    · subst hi; simp only [sw,
      Function.update_self]; rcases h01 (x₁ i) with h | h <;> rw [h] <;> decide
    · simp [sw, hi]
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) := hsw_inv.toPerm
  have hS_eq : S 0 = S 1 := Fintype.sum_equiv e _ _ fun x₁ ↦ by
    have hpref : historyPrefix t (e x₁) = historyPrefix t x₁ := by
      ext ⟨j, hj⟩; have hne : (⟨j, hj.trans t.isLt⟩ : Fin n) ≠ t := Fin.ne_of_lt hj
      simp [e, sw, historyPrefix_apply, hne]
    rw [hpref, show Un (e x₁) = Un x₁ from by simp [Un, PMF.pi_apply, uniformFin2PMF_apply],
      show e x₁ t = 1 - x₁ t from Function.update_self t _ x₁]
    rcases h01 (x₁ t) with h | h <;> simp [h]
  have hsum : S 0 + S 1 = Un.map (historyPrefix t) yp := by
    rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rcases h01 (x₁ t) with h | h <;> by_cases hp : historyPrefix t x₁ = yp <;>
      [simp [h, hp]; simp [h, hp, Ne.symm hp]; simp [h, hp]; simp [h, hp, Ne.symm hp]]
  have h2 : (2 : ℝ≥0∞) * S 0 = Un.map (historyPrefix t) yp := by
    rw [two_mul]; conv_lhs => rhs; rw [hS_eq]
    exact hsum
  change S a = Un.map (historyPrefix t) yp * uniformFin2PMF a
  rw [show S a = S 0 from by rcases h01 a with rfl | rfl <;> [rfl; exact hS_eq.symm],
    uniformFin2PMF_apply, mul_comm, ← h2, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- For any horizon `n ≥ 1`, `supWeightedDirectedInfo counterexampleMAC n lam001 = 1` and
`supWeightedDirectedInfo counterexampleMAC n lam100 = 1`. -/
theorem supWeightedDirectedInfo_counterexampleMAC_eq_one {n : ℕ} (hn : 1 ≤ n) :
    supWeightedDirectedInfo counterexampleMAC n ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩ = 1 ∧
      supWeightedDirectedInfo counterexampleMAC n ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl⟩ = 1 := by
  let lam001 : RateWeights := ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩
  let lam100 : RateWeights := ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl⟩
  let qStar : CausalInputPair (Fin 2) (Fin 2) (Fin 2) n :=
    ⟨fun _ _ _ ↦ uniformFin2PMF, fun _ _ _ ↦ PMF.pure (1 : Fin 2)⟩
  let Un : PMF (Fin n → Fin 2) := PMF.pi (fun _ : Fin n ↦ uniformFin2PMF)
  let emb : (Fin n → Fin 2) → (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) :=
    fun x₁ ↦ (x₁, fun _ ↦ (1 : Fin 2), x₁)
  have hemb : Un.map emb = causalTrajectoryPMF counterexampleMAC qStar := by
    classical
    ext ⟨x₁, x₂, y⟩
    rw [causalTrajectoryPMF_apply, causalTrajectoryLikelihood_def, PMF.map_apply, tsum_eq_single x₁]
    · by_cases hc : x₂ = (fun _ ↦ 1) ∧ y = x₁
      · rw [ite_eq_left (by simp [emb, hc.1, hc.2]), PMF.pi_apply]
        exact Finset.prod_congr rfl fun t _ ↦ by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp [qStar, counterexampleMAC_apply, hc.1, hc.2, h10]
      · rw [ite_eq_right fun h ↦ hc ⟨(Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1,
            (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2⟩]; symm
        by_cases hx2 : x₂ = fun _ ↦ 1
        · obtain ⟨t, ht⟩ : ∃ t : Fin n, y t ≠ x₁ t := by_contra fun h ↦
            hc ⟨hx2, funext fun t ↦ not_not.mp (not_exists.mp h t)⟩
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          exact Finset.prod_eq_zero (Finset.mem_univ t)
            (by simp [qStar, counterexampleMAC_apply, hx2, ht, h10])
        · obtain ⟨t, ht⟩ : ∃ t : Fin n, x₂ t ≠ 1 := by_contra fun h ↦
            hx2 (funext fun t ↦ not_not.mp (not_exists.mp h t))
          exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [qStar, ht])
    · intro x₁' hx₁'; exact ite_eq_right fun h ↦ hx₁' (Prod.ext_iff.mp h).1.symm
  have hstep : ∀ t : Fin n, stepDirectedInfoUser1 counterexampleMAC qStar t = 1 ∧
        stepDirectedInfoSum counterexampleMAC qStar t = 1 := fun t ↦ by
    have hU_eq : stepDirectedInfoUser1 counterexampleMAC qStar t =
        @condMutualInfoBase2 (Fin n → Fin 2) (Fin 2) (Fin 2)
          ((Fin (t.val + 1) → Fin 2) × (Fin t.val → Fin 2)) ⊤ _ _ _ ⊤ ⊤ ⊤
          (fun x₁ ↦ x₁ t) (fun x₁ ↦ x₁ t)
          (fun x₁ ↦ (fun _ : Fin (t.val + 1) ↦ (1 : Fin 2), historyPrefix t x₁))
          (@PMF.toMeasure (Fin n → Fin 2) ⊤ Un) := by
      rw [stepDirectedInfoUser1_def, causalTrajectoryMeasure_def]
      exact (condMutualInfoBase2_eq_of_map_equiv Un (causalTrajectoryPMF counterexampleMAC qStar)
        emb hemb (fun w ↦ w.1 t) (fun w ↦ w.2.2 t)
        (fun w ↦ (inclusivePrefix t w.2.1, historyPrefix t w.2.2))
        (fun x₁ ↦ (fun _ : Fin (t.val + 1) ↦ (1 : Fin 2), historyPrefix t x₁))
        (Equiv.refl _) (fun _ ↦ rfl)).symm
    have hsumU : stepDirectedInfoUser1 counterexampleMAC qStar t = 1 := by
      rw [hU_eq, condMutualInfoBase2_toMeasure_disintegration_channelMutualInfo Un
        (fun x₁ ↦ x₁ t) (fun x₁ ↦ x₁ t)
        (fun x₁ ↦ (fun _ : Fin (t.val + 1) ↦ (1 : Fin 2), historyPrefix t x₁))
        (fun c ↦ if c.1 = fun _ : Fin (t.val + 1) ↦ (1 : Fin 2) then
          (Un.map (historyPrefix t)) c.2 else 0)
        (fun _ ↦ uniformFin2PMF) PMF.pure (fun a b ⟨c₁, yp⟩ ↦ by
          dsimp only; by_cases hc₁ : c₁ = fun _ : Fin (t.val + 1) ↦ (1 : Fin 2)
          · subst hc₁; by_cases hab : a = b
            · subst hab; simp only [channelJointPMF_apply, PMF.pure_apply, ↓reduceIte, mul_one]
              dsimp only [Un]; convert sum_pi_uniformFin2_split t a yp using 1
              exact Finset.sum_congr rfl fun x₁ _ ↦ by
                by_cases h : x₁ t = a ∧ historyPrefix t x₁ = yp <;> simp [h]
            · rw [channelJointPMF_apply, PMF.pure_apply, ite_eq_right (Ne.symm hab),
                mul_zero, mul_zero]
              exact Finset.sum_eq_zero fun x₁ _ ↦ ite_eq_right fun h : x₁ t = a ∧ x₁ t = b ∧
                (fun _ : Fin (t.val + 1) ↦ (1 : Fin 2), historyPrefix t x₁) = (fun _ ↦ 1, yp) ↦
                hab (h.1.symm.trans h.2.1)
          · simp only [hc₁, ↓reduceIte, zero_mul]
            exact Finset.sum_eq_zero fun x₁ _ ↦ ite_eq_right fun h : x₁ t = a ∧ x₁ t = b ∧
              (fun _ : Fin (t.val + 1) ↦ (1 : Fin 2), historyPrefix t x₁) = (c₁, yp) ↦
              hc₁ (Prod.ext_iff.mp h.2.2).1.symm)]
      rw [channelMutualInfo_uniformFin2_pure, Fintype.sum_prod_type, Finset.sum_eq_single
        (fun _ : Fin (t.val + 1) ↦ (1 : Fin 2))]
      · simp only [↓reduceIte, mul_one, sum_toReal_pmf]
      · intro c₁ _ hc₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hc₁]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hsumS : stepDirectedInfoSum counterexampleMAC qStar t =
        stepDirectedInfoUser1 counterexampleMAC qStar t := by
      rw [hU_eq, stepDirectedInfoSum_def, causalTrajectoryMeasure_def]
      rw [← condMutualInfoBase2_eq_of_map_equiv Un (causalTrajectoryPMF counterexampleMAC qStar)
        emb hemb (fun w ↦ (w.1 t, w.2.1 t)) (fun w ↦ w.2.2 t)
        (fun w ↦ historyPrefix t w.2.2) (fun x₁ ↦ historyPrefix t x₁) (Equiv.refl _) (fun _ ↦ rfl)]
      exact condMutualInfoBase2_const_snd_eq Un (fun x₁ ↦ x₁ t) (fun x₁ ↦ x₁ t)
        (fun x₁ ↦ historyPrefix t x₁) (1 : Fin 2) (fun _ : Fin (t.val + 1) ↦ (1 : Fin 2))
    exact ⟨hsumU, hsumS.trans hsumU⟩
  have hcard : Real.logb 2 (Fintype.card (Fin 2)) = 1 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]; exact Real.logb_self_eq_one one_lt_two
  have hup : ∀ lam : RateWeights, lam.lam₁ + lam.lam₂ + lam.lam₃ = 1 →
      supWeightedDirectedInfo counterexampleMAC n lam ≤ 1 := fun lam hlam ↦ by
    rw [supWeightedDirectedInfo_def]
    refine csSup_le ⟨weightedDirectedInfo counterexampleMAC qStar lam, ⟨qStar, rfl⟩⟩ ?_
    rintro _ ⟨q, rfl⟩
    have hle := weightedDirectedInfo_le_logb_card_right counterexampleMAC q lam
    rw [hcard, hlam, one_mul] at hle; exact hle
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq001 : weightedDirectedInfo counterexampleMAC qStar lam001 = 1 := by
    rw [weightedDirectedInfo_eq_sum_steps]
    simp_rw [fun t ↦ (hstep t).2, lam001, zero_mul, one_mul, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hn_ne]
  have hq100 : weightedDirectedInfo counterexampleMAC qStar lam100 = 1 := by
    rw [weightedDirectedInfo_eq_sum_steps]
    simp_rw [fun t ↦ (hstep t).1, lam100, one_mul, zero_mul, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hn_ne]
  exact ⟨le_antisymm (hup lam001 (by simp [lam001])) (by
      conv_lhs => rw [← hq001]
      exact le_csSup (bddAbove_range_weightedDirectedInfo _ _ _) ⟨qStar, rfl⟩),
    le_antisymm (hup lam100 (by simp [lam100])) (by
      conv_lhs => rw [← hq100]
      exact le_csSup (bddAbove_range_weightedDirectedInfo _ _ _) ⟨qStar, rfl⟩)⟩

/-- Totalization-free refutation of positive average-reward gain for Theorem 1: on
`counterexampleMAC`, every solution `(J, V)` to `IsJointAverageRewardBellmanSolution` with weights
`lam001 = (0, 0, 1)` or `lam100 = (1, 0, 0)` has `J = 0 < 1 = supWeightedDirectedInfo` for all
horizons `n ≥ 1`. -/
theorem isJointAverageRewardBellmanSolution_gain_lt_supWeightedDirectedInfo_counterexampleMAC
    {n : ℕ} (hn : 1 ≤ n) :
    (∀ (J : ℝ) (V : JointBeliefState (Fin 2) (Fin 2) → ℝ),
      IsJointAverageRewardBellmanSolution counterexampleMAC
        ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩ J V →
      J < supWeightedDirectedInfo counterexampleMAC n ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩) ∧
    (∀ (J : ℝ) (V : JointBeliefState (Fin 2) (Fin 2) → ℝ),
      IsJointAverageRewardBellmanSolution counterexampleMAC
        ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl⟩ J V →
      J < supWeightedDirectedInfo counterexampleMAC n ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl⟩) := by
  have hsup := supWeightedDirectedInfo_counterexampleMAC_eq_one hn
  refine ⟨fun J V hSol ↦ ?_, fun J V hSol ↦ ?_⟩
  · rw [isJointAverageRewardBellmanSolution_gain_eq_zero counterexampleMAC _ hSol, hsup.1]
    exact zero_lt_one
  · rw [isJointAverageRewardBellmanSolution_gain_eq_zero counterexampleMAC _ hSol, hsup.2]
    exact zero_lt_one

/-- Strict gap between `jointCapacityBellmanValue / n` and `supWeightedDirectedInfo` (`C_n`) on
`counterexampleMAC` for `M₁ = M₂ = Fin 2`, any product prior `π₀`, and any horizon `n ≥ 3`. -/
theorem bellman_div_lt_supWeightedDirectedInfo_counterexampleMAC
    {n : ℕ} (hn : 3 ≤ n) (π₀ : PMF (Fin 2 × Fin 2)) (πhat₀ : PMF (Fin 2) × PMF (Fin 2))
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2) :
    let lam : RateWeights := ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩
    jointCapacityBellmanValue counterexampleMAC lam n (diracJointBelief π₀ (fun _ ↦ πhat₀)) /
        (n : ℝ) < supWeightedDirectedInfo counterexampleMAC n lam := by
  intro lam; have hn1 : 1 ≤ n := by omega
  have hle := jointCapacityBellmanValue_div_le_log_card hn1 counterexampleMAC lam π₀ πhat₀ hπ₀
  have hcard : Real.logb 2 (Fintype.card (Fin 2 × Fin 2)) = 2 := by
    rw [Fintype.card_prod, Fintype.card_fin,
      show ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num [Real.logb_self_eq_one one_lt_two]
  rw [hcard, show lam.lam₁ + lam.lam₂ + lam.lam₃ = 1 by simp [lam], one_mul] at hle
  have hsup := (supWeightedDirectedInfo_counterexampleMAC_eq_one hn1).1
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : 2 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

end FixedMessageBoundAndGap

/-! ### Part 3: Standing-Hypothesis Non-Vacuity Theorem -/

section StandingNonVacuity

/-- Joint non-vacuity of the standing hypotheses on `counterexampleMAC`. -/
theorem nonvacuity_standingHypotheses_counterexampleMAC :
    let lam001 : RateWeights := ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩
    let lam100 : RateWeights := ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl⟩
    (∀ m : Fin 2 × Fin 2, uniformPairFin2PMF m = uniformFin2PMF m.1 * uniformFin2PMF m.2) ∧
      supWeightedDirectedInfo counterexampleMAC 1 lam001 = 1 ∧
      supWeightedDirectedInfo counterexampleMAC 1 lam100 = 1 ∧
      0 < jointCapacityBellmanValue counterexampleMAC lam001 1 initialJointBeliefFin2 ∧
      dsahtBellmanValue counterexampleMAC 1 uniformPairFin2PMF =
        dsahtMinErrorProb counterexampleMAC uniformPairFin2PMF 1 ∧
      factoredCapacityBellmanValue counterexampleMAC lam001 1
          (uniformPairFin2PMF, fun _ ↦ (uniformFin2PMF, uniformFin2PMF)) =
        jointCapacityBellmanValue counterexampleMAC lam001 1 initialJointBeliefFin2 := by
  intro lam001 lam100
  have hsup := supWeightedDirectedInfo_counterexampleMAC_eq_one (n := 1) le_rfl
  exact ⟨fun m ↦ by rw [uniformPairFin2PMF_apply, uniformFin2PMF_apply, uniformFin2PMF_apply,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)],
    hsup.1, hsup.2, nonvacuity_counterexampleMAC_bellman.1, nonvacuity_counterexampleMAC_bellman.2,
    factoredCapacityBellmanValue_eq_jointCapacityBellmanValue counterexampleMAC lam001 1
      (uniformPairFin2PMF, fun _ ↦ (uniformFin2PMF, uniformFin2PMF))⟩

end StandingNonVacuity

end Papers.arxiv_2202_02320
