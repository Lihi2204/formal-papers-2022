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

public import Papers.arxiv_2202_02320.DynamicProgram

/-!
# Feedback-Encoder Bridge to `CausalInputPair` and Bellman Dynamic Program

This module formalizes the bridge between fixed-message deterministic `FeedbackEncoder` pairs
`(f₁, f₂)`, causal feedback input ensembles `CausalInputPair` via `encodersToCausalInputPair`, and
the finite-horizon backward Bellman dynamic program `jointCapacityBellmanValue` from
`arXiv:2202.02320v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_02320.encodersToCausalInputPair`: maps deterministic feedback encoders
  `(f₁, f₂)` and initial private beliefs `πhat₀` to a `CausalInputPair X₁ X₂ Y n`.
- `Papers.arxiv_2202_02320.causalTrajectoryPMF_encodersToCausalInputPair`: exact law equivalence
  between `causalTrajectoryPMF Q (encodersToCausalInputPair πhat₀ f₁ f₂)` and the pushforward of
  `schemeJointPMF Q π₀ f₁ f₂`.
- `Papers.arxiv_2202_02320.weightedDirectedInfo_encodersToCausalInputPair_eq_rollout`: equates
  `n * weightedDirectedInfo` to the cumulative rollout expectation of `jointInstWeightedMutualInfo`.
- `Papers.arxiv_2202_02320.weightedDirectedInfo_encodersToCausalInputPair_le_bellman`,
  `Papers.arxiv_2202_02320.jointCapacityOptimalEncoders`,
  `Papers.arxiv_2202_02320.exists_encoders_attaining_bellman`: upper bound and attainment of
  `jointCapacityBellmanValue / n` by Markovian feedback encoders.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2202_02320

section SharedHelpers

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

end SharedHelpers

/-! ### Part 2: Feedback Encoder Bridge to `CausalInputPair` and `jointCapacityBellmanValue` -/

section CausalBridgeAndOptimality

/-- Converts fixed-message deterministic feedback encoders `(f₁, f₂)` and initial private beliefs
`πhat₀` into a `CausalInputPair X₁ X₂ Y n`. -/
@[expose] def encodersToCausalInputPair {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] {n : ℕ}
    (πhat₀ : PMF M₁ × PMF M₂) (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    CausalInputPair X₁ X₂ Y n where
  kernel₁ t xPrev₁ yPrev := (iteratedPrivateBelief πhat₀.1
    (fun τ m₁ ↦ f₁ ⟨τ.val, τ.isLt.trans t.isLt⟩ m₁ (fun j ↦ yPrev ⟨j.val, j.isLt.trans τ.isLt⟩))
    xPrev₁).map (fun m₁ ↦ f₁ t m₁ yPrev)
  kernel₂ t xPrev₂ yPrev := (iteratedPrivateBelief πhat₀.2
    (fun τ m₂ ↦ f₂ ⟨τ.val, τ.isLt.trans t.isLt⟩ m₂ (fun j ↦ yPrev ⟨j.val, j.isLt.trans τ.isLt⟩))
    xPrev₂).map (fun m₂ ↦ f₂ t m₂ yPrev)

private lemma iteratedPrivateFiberProb_snoc_eq {M X : Type*} [Fintype M] {k : ℕ}
    (πhat₀ : PMF M) (ePrev : Fin k → (M → X)) (xPrev : Fin k → X) (eLast : M → X) (xLast : X) :
    iteratedPrivateFiberProb πhat₀ ePrev xPrev *
        ((iteratedPrivateBelief πhat₀ ePrev xPrev).map eLast) xLast =
      iteratedPrivateFiberProb πhat₀ (Fin.snoc ePrev eLast) (Fin.snoc xPrev xLast) := by
  classical
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _), Finset.mul_sum]
  conv_rhs => rw [← sum_iteratedPrivateBeliefNum_eq_iteratedPrivateFiberProb]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have heq : (xLast = eLast m ∧ ∀ τ : Fin k, ePrev τ m = xPrev τ) ↔ ∀ τ : Fin (k + 1),
      @Fin.snoc k (fun _ ↦ M → X) ePrev eLast τ m = @Fin.snoc k (fun _ ↦ X) xPrev xLast τ :=
    ⟨fun ⟨hl, hp⟩ τ ↦ Fin.lastCases (by simp [hl.symm]) (fun j ↦ by simp [hp j]) τ,
      fun h ↦ ⟨by simpa using (h (Fin.last k)).symm, fun j ↦ by simpa using h j.castSucc⟩⟩
  by_cases hlast : xLast = eLast m
  · rw [ite_eq_left hlast, iteratedPrivateFiberProb_mul_iteratedPrivateBelief_apply]
    by_cases hp : ∀ τ : Fin k, ePrev τ m = xPrev τ
    · rw [iteratedPrivateBeliefNum_apply_of_eq _ _ _ hp,
        iteratedPrivateBeliefNum_apply_of_eq _ _ _ (heq.mp ⟨hlast, hp⟩)]
    · rw [iteratedPrivateBeliefNum_apply_of_ne _ _ _ hp,
        iteratedPrivateBeliefNum_apply_of_ne _ _ _ (fun h ↦ hp (heq.mpr h).2)]
  · rw [ite_eq_right hlast, mul_zero,
      iteratedPrivateBeliefNum_apply_of_ne _ _ _ (fun h ↦ hlast (heq.mpr h).1)]

private lemma causalTrajectoryLikelihood_encodersToCausalInputPair
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] :
    ∀ {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (πhat₀ : PMF M₁ × PMF M₂)
      (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
      (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y),
      causalTrajectoryLikelihood Q (encodersToCausalInputPair πhat₀ f₁ f₂) (x₁, x₂, y) =
        (∏ t : Fin n, Q (x₁ t, x₂ t) (y t)) *
          iteratedPrivateFiberProb πhat₀.1 (encoderHistory1 f₁ y) x₁ *
          iteratedPrivateFiberProb πhat₀.2 (encoderHistory2 f₂ y) x₂
  | 0, Q, πhat₀, f₁, f₂, x₁, x₂, y => by
      have h1 : iteratedPrivateFiberProb πhat₀.1 (encoderHistory1 f₁ y) x₁ = 1 := rfl
      have h2 : iteratedPrivateFiberProb πhat₀.2 (encoderHistory2 f₂ y) x₂ = 1 := rfl
      rw [causalTrajectoryLikelihood_zero, h1, h2]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | k + 1, Q, πhat₀, f₁, f₂, x₁, x₂, y => by
      rw [← @Fin.snoc_init_self k (fun _ ↦ X₁) x₁, ← @Fin.snoc_init_self k (fun _ ↦ X₂) x₂,
        ← @Fin.snoc_init_self k (fun _ ↦ Y) y, causalTrajectoryLikelihood_snoc]
      set xP₁ := Fin.init x₁; set xP₂ := Fin.init x₂; set yP := Fin.init y
      have hinit : initCausalInputPair (encodersToCausalInputPair πhat₀ f₁ f₂) =
          encodersToCausalInputPair πhat₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) := rfl
      rw [hinit, causalTrajectoryLikelihood_encodersToCausalInputPair Q πhat₀
        (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) xP₁ xP₂ yP]
      have he1 : encoderHistory1 f₁ (Fin.snoc yP (y (Fin.last k))) =
          Fin.snoc (encoderHistory1 (initFeedbackEncoder f₁) yP)
            (fun m₁ ↦ f₁ (Fin.last k) m₁ yP) := by ext τ m₁; refine Fin.lastCases ?_ ?_ τ <;>
        simp [encoderHistory1_apply, historyPrefix_last_snoc, historyPrefix_castSucc_snoc]
      have he2 : encoderHistory2 f₂ (Fin.snoc yP (y (Fin.last k))) =
          Fin.snoc (encoderHistory2 (initFeedbackEncoder f₂) yP)
            (fun m₂ ↦ f₂ (Fin.last k) m₂ yP) := by ext τ m₂; refine Fin.lastCases ?_ ?_ τ <;>
        simp [encoderHistory2_apply, historyPrefix_last_snoc, historyPrefix_castSucc_snoc]
      rw [show (encodersToCausalInputPair πhat₀ f₁ f₂).kernel₁ (Fin.last k) xP₁ yP =
          (iteratedPrivateBelief πhat₀.1 (encoderHistory1 (initFeedbackEncoder f₁) yP) xP₁).map
            (fun m₁ ↦ f₁ (Fin.last k) m₁ yP) from rfl,
        show (encodersToCausalInputPair πhat₀ f₁ f₂).kernel₂ (Fin.last k) xP₂ yP =
          (iteratedPrivateBelief πhat₀.2 (encoderHistory2 (initFeedbackEncoder f₂) yP) xP₂).map
            (fun m₂ ↦ f₂ (Fin.last k) m₂ yP) from rfl,
        he1, he2, ← iteratedPrivateFiberProb_snoc_eq, ← iteratedPrivateFiberProb_snoc_eq,
        Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

/-- Exact trajectory law equivalence between `causalTrajectoryPMF Q (encodersToCausalInputPair ...)`
and the pushforward of `schemeJointPMF Q π₀ f₁ f₂`. -/
theorem causalTrajectoryPMF_encodersToCausalInputPair
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (πhat₀ : PMF M₁ × PMF M₂) (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y) :
    causalTrajectoryPMF Q (encodersToCausalInputPair πhat₀ f₁ f₂) (x₁, x₂, y) =
      ∑ m : M₁ × M₂, if transmittedWord f₁ m.1 y = x₁ ∧ transmittedWord f₂ m.2 y = x₂ then
        schemeJointPMF Q π₀ f₁ f₂ (m, y) else 0 := by
  classical
  rw [causalTrajectoryPMF_apply, causalTrajectoryLikelihood_encodersToCausalInputPair,
    ← sum_iteratedPrivateBeliefNum_eq_iteratedPrivateFiberProb,
    ← sum_iteratedPrivateBeliefNum_eq_iteratedPrivateFiberProb, Fintype.sum_prod_type]
  conv_lhs => arg 1; rw [Finset.mul_sum]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  have hw1 : transmittedWord f₁ m₁ y = x₁ ↔ ∀ τ : Fin n, encoderHistory1 f₁ y τ m₁ = x₁ τ :=
    ⟨fun h τ ↦ congrFun h τ, fun h ↦ funext h⟩
  have hw2 : transmittedWord f₂ m₂ y = x₂ ↔ ∀ τ : Fin n, encoderHistory2 f₂ y τ m₂ = x₂ τ :=
    ⟨fun h τ ↦ congrFun h τ, fun h ↦ funext h⟩
  by_cases h1 : transmittedWord f₁ m₁ y = x₁ <;> by_cases h2 : transmittedWord f₂ m₂ y = x₂
  · rw [ite_eq_left ⟨h1, h2⟩, schemeJointPMF_apply, hπ₀ (m₁, m₂), outputLikelihood_def,
      show (∏ t : Fin n, Q (f₁ t m₁ (historyPrefix t y), f₂ t m₂ (historyPrefix t y)) (y t)) =
        ∏ t : Fin n, Q (x₁ t, x₂ t) (y t) from Finset.prod_congr rfl fun t _ ↦ by
          rw [← congrFun h1 t, ← congrFun h2 t]; rfl,
      iteratedPrivateBeliefNum_apply_of_eq _ _ _ (hw1.mp h1),
      iteratedPrivateBeliefNum_apply_of_eq _ _ _ (hw2.mp h2)]
    ring
  · rw [ite_eq_right (fun h ↦ h2 h.2),
      iteratedPrivateBeliefNum_apply_of_ne _ _ _ (fun h ↦ h2 (hw2.mpr h)), mul_zero]
  · rw [ite_eq_right (fun h ↦ h1 h.1),
      iteratedPrivateBeliefNum_apply_of_ne _ _ _ (fun h ↦ h1 (hw1.mpr h)), mul_zero, zero_mul]
  · rw [ite_eq_right (fun h ↦ h1 h.1),
      iteratedPrivateBeliefNum_apply_of_ne _ _ _ (fun h ↦ h1 (hw1.mpr h)), mul_zero, zero_mul]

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

/-- **Bridge identity**: `n * weightedDirectedInfo` for `encodersToCausalInputPair πhat₀ f₁ f₂`
equals the cumulative rollout expectation of `jointInstWeightedMutualInfo` over `t : Fin n`. -/
theorem weightedDirectedInfo_encodersToCausalInputPair_eq_rollout
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (π₀ : PMF (M₁ × M₂))
    (πhat₀ : PMF M₁ × PMF M₂) (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    (n : ℝ) * weightedDirectedInfo Q (encodersToCausalInputPair πhat₀ f₁ f₂) lam =
      ∑ t : Fin n,
        let f₁' : FeedbackEncoder M₁ X₁ Y t.val := fun τ ↦ f₁ (τ.castLE t.isLt.le)
        let f₂' : FeedbackEncoder M₂ X₂ Y t.val := fun τ ↦ f₂ (τ.castLE t.isLt.le)
        ∑ yPrev : Fin t.val → Y,
          (schemeOutputPMF Q π₀ f₁' f₂' yPrev).toReal *
            jointInstWeightedMutualInfo Q lam
              (rolloutJointBelief Q (diracJointBelief π₀ (fun _ ↦ πhat₀)) f₁' f₂' yPrev)
              (fun m₁ ↦ f₁ t m₁ yPrev, fun m₂ ↦ f₂ t m₂ yPrev) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty]
  · rw [weightedDirectedInfo_eq_sum_steps, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hstep := stepDirectedInfo_encodersToCausalInputPair_eq_prefix Q π₀ πhat₀ hπ₀ f₁ f₂ t
    dsimp only at hstep; rw [hstep.1, hstep.2.1, hstep.2.2]
    exact lemma2_step_weighted_condMutualInfo_eq Q lam π₀ πhat₀ hπ₀
      (fun τ ↦ f₁ (τ.castLE t.isLt)) (fun τ ↦ f₂ (τ.castLE t.isLt))

private def rolloutWeightedInfoSum {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂]
    [Fintype X₁] [Fintype X₂] [Fintype Y] (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    {n : ℕ} (πtilde₀ : JointBeliefState M₁ M₂)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) : ℝ :=
  ∑ t : Fin n,
    let f₁' : FeedbackEncoder M₁ X₁ Y t.val := fun τ ↦ f₁ (τ.castLE t.isLt.le)
    let f₂' : FeedbackEncoder M₂ X₂ Y t.val := fun τ ↦ f₂ (τ.castLE t.isLt.le)
    ∑ yPrev : Fin t.val → Y,
      (schemeOutputPMF Q (jointBeliefMarginal πtilde₀) f₁' f₂' yPrev).toReal *
        jointInstWeightedMutualInfo Q lam (rolloutJointBelief Q πtilde₀ f₁' f₂' yPrev)
          (fun m₁ ↦ f₁ t m₁ yPrev, fun m₂ ↦ f₂ t m₂ yPrev)

private lemma outputLikelihood_cons' {M₁ M₂ X₁ X₂ Y : Type*} {k : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y (k + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (k + 1))
    (m : M₁ × M₂) (y₀ : Y) (yTail : Fin k → Y) :
    outputLikelihood Q f₁ f₂ m (Fin.cons y₀ yTail) =
      Q (f₁ 0 m.1 Fin.elim0, f₂ 0 m.2 Fin.elim0) y₀ *
        outputLikelihood Q (tailFeedbackEncoder f₁ y₀) (tailFeedbackEncoder f₂ y₀) m yTail := by
  rw [outputLikelihood_def, Fin.prod_univ_succ]; congr 1
  · rw [show historyPrefix (0 : Fin (k + 1)) (Fin.cons y₀ yTail) = Fin.elim0 from
      funext fun j ↦ Fin.elim0 j, Fin.cons_zero]
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hpref : historyPrefix t.succ (Fin.cons y₀ yTail) =
        Fin.cons y₀ (historyPrefix t yTail) := by ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    simp only [tailFeedbackEncoder_apply, hpref, Fin.cons_succ]

private lemma rolloutJointBelief_cons {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] :
    ∀ {k : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (πtilde₀ : JointBeliefState M₁ M₂)
      (f₁ : FeedbackEncoder M₁ X₁ Y (k + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (k + 1))
      (y₀ : Y) (yTail : Fin k → Y),
      rolloutJointBelief Q πtilde₀ f₁ f₂ (Fin.cons y₀ yTail) =
        rolloutJointBelief Q (jointBeliefUpdate Q πtilde₀
            (fun m₁ ↦ f₁ 0 m₁ Fin.elim0, fun m₂ ↦ f₂ 0 m₂ Fin.elim0) y₀)
          (tailFeedbackEncoder f₁ y₀) (tailFeedbackEncoder f₂ y₀) yTail
  | 0, Q, πtilde₀, f₁, f₂, y₀, yTail => by
      rw [show @Fin.cons 0 (fun _ ↦ Y) y₀ yTail = Fin.snoc (Fin.elim0 : Fin 0 → Y) y₀ from
          funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i,
        rolloutJointBelief_snoc, rolloutJointBelief_zero,
        Subsingleton.elim yTail (Fin.elim0 : Fin 0 → Y), rolloutJointBelief_zero]
      rfl
  | k + 1, Q, πtilde₀, f₁, f₂, y₀, yTail => by
      have hinit : Fin.init (@Fin.cons (k + 1) (fun _ ↦ Y) y₀ yTail) =
          @Fin.cons k (fun _ ↦ Y) y₀ (Fin.init yTail) := by
        ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
      have hsnoc : @Fin.cons (k + 1) (fun _ ↦ Y) y₀ yTail =
          Fin.snoc (@Fin.cons k (fun _ ↦ Y) y₀ (Fin.init yTail)) (yTail (Fin.last k)) := by
        rw [← hinit]; exact (@Fin.snoc_init_self (k + 1) (fun _ ↦ Y) _).symm
      rw [hsnoc, rolloutJointBelief_snoc,
        rolloutJointBelief_cons Q πtilde₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂)
          y₀ (Fin.init yTail)]
      conv_rhs => rw [← @Fin.snoc_init_self k (fun _ ↦ Y) yTail, rolloutJointBelief_snoc]
      rfl

private lemma rolloutWeightedInfoSum_succ {M₁ M₂ X₁ X₂ Y : Type*}
    [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y] {k : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (πtilde₀ : JointBeliefState M₁ M₂)
    (f₁ : FeedbackEncoder M₁ X₁ Y (k + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (k + 1)) :
    let e₀ : PartialEncoderPair M₁ M₂ X₁ X₂ :=
      (fun m₁ ↦ f₁ 0 m₁ Fin.elim0, fun m₂ ↦ f₂ 0 m₂ Fin.elim0)
    rolloutWeightedInfoSum Q lam πtilde₀ f₁ f₂ =
      jointInstWeightedMutualInfo Q lam πtilde₀ e₀ +
        ∑ y₀ : Y, (commonObsPMF Q (jointBeliefMarginal πtilde₀) e₀ y₀).toReal *
          rolloutWeightedInfoSum Q lam (jointBeliefUpdate Q πtilde₀ e₀ y₀)
            (tailFeedbackEncoder f₁ y₀) (tailFeedbackEncoder f₂ y₀) := by
  intro e₀; rw [rolloutWeightedInfoSum, Fin.sum_univ_succ]; congr 1
  · let g₀₁ : FeedbackEncoder M₁ X₁ Y 0 := fun τ ↦ f₁ (τ.castLE (0 : Fin (k + 1)).isLt.le)
    let g₀₂ : FeedbackEncoder M₂ X₂ Y 0 := fun τ ↦ f₂ (τ.castLE (0 : Fin (k + 1)).isLt.le)
    change (∑ yP : Fin 0 → Y, (schemeOutputPMF Q (jointBeliefMarginal πtilde₀) g₀₁ g₀₂ yP).toReal *
      jointInstWeightedMutualInfo Q lam (rolloutJointBelief Q πtilde₀ g₀₁ g₀₂ yP)
        (fun m₁ ↦ f₁ 0 m₁ yP, fun m₂ ↦ f₂ 0 m₂ yP)) = jointInstWeightedMutualInfo Q lam πtilde₀ e₀
    rw [Fintype.sum_unique,
      show (schemeOutputPMF Q (jointBeliefMarginal πtilde₀) g₀₁ g₀₂ default).toReal = 1 from by
        simpa [Fintype.sum_unique] using
          sum_toReal_pmf (schemeOutputPMF Q (jointBeliefMarginal πtilde₀) g₀₁ g₀₂),
      one_mul, show (default : Fin 0 → Y) = Fin.elim0 from Subsingleton.elim _ _,
      rolloutJointBelief_zero]
  · dsimp only [rolloutWeightedInfoSum]
    trans ∑ s : Fin k, ∑ y₀ : Y, (commonObsPMF Q (jointBeliefMarginal πtilde₀) e₀ y₀).toReal *
        ∑ yTail : Fin s.val → Y,
          (schemeOutputPMF Q (jointBeliefMarginal (jointBeliefUpdate Q πtilde₀ e₀ y₀))
            (fun τ ↦ tailFeedbackEncoder f₁ y₀ (τ.castLE s.isLt.le))
            (fun τ ↦ tailFeedbackEncoder f₂ y₀ (τ.castLE s.isLt.le)) yTail).toReal *
          jointInstWeightedMutualInfo Q lam
            (rolloutJointBelief Q (jointBeliefUpdate Q πtilde₀ e₀ y₀)
              (fun τ ↦ tailFeedbackEncoder f₁ y₀ (τ.castLE s.isLt.le))
              (fun τ ↦ tailFeedbackEncoder f₂ y₀ (τ.castLE s.isLt.le)) yTail)
            (fun m₁ ↦ tailFeedbackEncoder f₁ y₀ s m₁ yTail,
             fun m₂ ↦ tailFeedbackEncoder f₂ y₀ s m₂ yTail)
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      set g₁ : FeedbackEncoder M₁ X₁ Y (s.val + 1) := fun τ ↦ f₁ (τ.castLE s.succ.isLt.le)
      set g₂ : FeedbackEncoder M₂ X₂ Y (s.val + 1) := fun τ ↦ f₂ (τ.castLE s.succ.isLt.le)
      change (∑ yP : Fin (s.val + 1) → Y, (schemeOutputPMF Q (jointBeliefMarginal πtilde₀) g₁ g₂
          yP).toReal * jointInstWeightedMutualInfo Q lam (rolloutJointBelief Q πtilde₀ g₁ g₂ yP)
          (fun m₁ ↦ f₁ s.succ m₁ yP, fun m₂ ↦ f₂ s.succ m₂ yP)) = _
      rw [← (Fin.consEquiv (fun _ : Fin (s.val + 1) ↦ Y)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun yTail _ ↦ ?_
      have hout : schemeOutputPMF Q (jointBeliefMarginal πtilde₀) g₁ g₂ (Fin.cons y₀ yTail) =
          commonObsPMF Q (jointBeliefMarginal πtilde₀) e₀ y₀ *
            schemeOutputPMF Q (jointBeliefMarginal (jointBeliefUpdate Q πtilde₀ e₀ y₀))
              (tailFeedbackEncoder g₁ y₀) (tailFeedbackEncoder g₂ y₀) yTail := by
        rw [schemeOutputPMF_apply_fintype, schemeOutputPMF_apply_fintype,
          jointBeliefMarginal_jointBeliefUpdate, commonObsPMF_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [outputLikelihood_cons' Q g₁ g₂, show g₁ 0 m.1 Fin.elim0 = e₀.1 m.1 from rfl,
          show g₂ 0 m.2 Fin.elim0 = e₀.2 m.2 from rfl, mul_left_comm, ← mul_assoc,
          ← commonObsProb_mul_commonBeliefUpdate_apply, mul_assoc]
      change (schemeOutputPMF Q (jointBeliefMarginal πtilde₀) g₁ g₂ (Fin.cons y₀ yTail)).toReal *
          jointInstWeightedMutualInfo Q lam (rolloutJointBelief Q πtilde₀ g₁ g₂ (Fin.cons y₀ yTail))
            _ = _
      rw [hout, ENNReal.toReal_mul, rolloutJointBelief_cons Q πtilde₀ g₁ g₂ y₀ yTail,
        mul_assoc]; rfl
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₀ _ ↦ ?_; rw [← Finset.mul_sum]

private lemma rolloutWeightedInfoSum_le_bellman {M₁ M₂ X₁ X₂ Y : Type*}
    [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq M₁] [DecidableEq M₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) :
    ∀ {n : ℕ} (πtilde₀ : JointBeliefState M₁ M₂)
      (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n),
      rolloutWeightedInfoSum Q lam πtilde₀ f₁ f₂ ≤ jointCapacityBellmanValue Q lam n πtilde₀
  | 0, _, _, _ => by simp [rolloutWeightedInfoSum]
  | k + 1, πtilde₀, f₁, f₂ => by
      rw [rolloutWeightedInfoSum_succ]
      set e₀ := (fun m₁ ↦ f₁ 0 m₁ Fin.elim0, fun m₂ ↦ f₂ 0 m₂ Fin.elim0)
      refine le_trans ?_ (le_jointCapacityBellmanValue_succ Q lam k πtilde₀ e₀)
      rw [jointCapacityQValue_eq_expectation]
      exact add_le_add le_rfl (Finset.sum_le_sum fun y₀ _ ↦ mul_le_mul_of_nonneg_left
        (rolloutWeightedInfoSum_le_bellman Q lam (jointBeliefUpdate Q πtilde₀ e₀ y₀)
          (tailFeedbackEncoder f₁ y₀) (tailFeedbackEncoder f₂ y₀)) ENNReal.toReal_nonneg)

/-- Every fixed-message feedback encoder pair `(f₁, f₂)` satisfies
`weightedDirectedInfo Q (encodersToCausalInputPair πhat₀ f₁ f₂) lam ≤
jointCapacityBellmanValue Q lam n (diracJointBelief π₀ (fun _ ↦ πhat₀)) / n`. -/
theorem weightedDirectedInfo_encodersToCausalInputPair_le_bellman
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq M₁] [DecidableEq M₂] [Nonempty X₁] [Nonempty X₂] {n : ℕ} (hn : 1 ≤ n)
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    weightedDirectedInfo Q (encodersToCausalInputPair πhat₀ f₁ f₂) lam ≤
      jointCapacityBellmanValue Q lam n (diracJointBelief π₀ (fun _ ↦ πhat₀)) / (n : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm,
    weightedDirectedInfo_encodersToCausalInputPair_eq_rollout Q lam π₀ πhat₀ hπ₀ f₁ f₂]
  simpa [rolloutWeightedInfoSum, jointBeliefMarginal_diracJointBelief] using
    rolloutWeightedInfoSum_le_bellman Q lam (diracJointBelief π₀ (fun _ ↦ πhat₀)) f₁ f₂

private def consJointEncoder {S M X Y : Type*} {k : ℕ} (upd : Y → S) (e₀ : M → X)
    (F : S → FeedbackEncoder M X Y k) : FeedbackEncoder M X Y (k + 1) :=
  Fin.cases (fun m _ ↦ e₀ m) (fun t m yPrev ↦
    F (upd (yPrev ⟨0, Nat.zero_lt_succ t.val⟩)) t m (fun j ↦ yPrev j.succ))

/-- Optimal horizon-`n` Markovian feedback encoder pair constructed recursively from Theorem 1's
`jointOptimalAction` on `JointBeliefState M₁ M₂`. -/
def jointCapacityOptimalEncoders {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁]
    [Fintype X₂] [Fintype Y] [DecidableEq M₁] [DecidableEq M₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) :
    ∀ (n : ℕ), JointBeliefState M₁ M₂ → FeedbackEncoder M₁ X₁ Y n × FeedbackEncoder M₂ X₂ Y n
  | 0, _ => (fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t)
  | k + 1, πtilde₀ =>
      let e₀ := jointOptimalAction Q lam k πtilde₀
      (consJointEncoder (jointBeliefUpdate Q πtilde₀ e₀) e₀.1
        (fun πtilde ↦ (jointCapacityOptimalEncoders Q lam k πtilde).1),
       consJointEncoder (jointBeliefUpdate Q πtilde₀ e₀) e₀.2
        (fun πtilde ↦ (jointCapacityOptimalEncoders Q lam k πtilde).2))

private lemma rolloutWeightedInfoSum_jointCapacityOptimalEncoders
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq M₁] [DecidableEq M₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) :
    ∀ (n : ℕ) (πtilde₀ : JointBeliefState M₁ M₂),
      rolloutWeightedInfoSum Q lam πtilde₀ (jointCapacityOptimalEncoders Q lam n πtilde₀).1
          (jointCapacityOptimalEncoders Q lam n πtilde₀).2 =
        jointCapacityBellmanValue Q lam n πtilde₀
  | 0, _ => by simp [rolloutWeightedInfoSum]
  | k + 1, πtilde₀ => by
      rw [rolloutWeightedInfoSum_succ]
      set e₀ := jointOptimalAction Q lam k πtilde₀
      rw [show (fun m₁ ↦ (jointCapacityOptimalEncoders Q lam (k + 1) πtilde₀).1 0 m₁ Fin.elim0,
          fun m₂ ↦ (jointCapacityOptimalEncoders Q lam (k + 1) πtilde₀).2 0 m₂ Fin.elim0) = e₀
          from rfl, ← jointCapacityQValue_jointOptimalAction Q lam k πtilde₀,
        jointCapacityQValue_eq_expectation]
      congr 1; refine Finset.sum_congr rfl fun y₀ _ ↦ ?_; congr 1
      exact rolloutWeightedInfoSum_jointCapacityOptimalEncoders Q lam k
        (jointBeliefUpdate Q πtilde₀ e₀ y₀)

/-- Optimal feedback encoders `(f₁, f₂) = jointCapacityOptimalEncoders Q lam n πtilde₀` attain
`jointCapacityBellmanValue Q lam n (diracJointBelief π₀ (fun _ ↦ πhat₀)) / n`. -/
theorem exists_encoders_attaining_bellman
    {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq M₁] [DecidableEq M₂] [Nonempty X₁] [Nonempty X₂] {n : ℕ} (hn : 1 ≤ n)
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2) :
    ∃ (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n),
      weightedDirectedInfo Q (encodersToCausalInputPair πhat₀ f₁ f₂) lam =
        jointCapacityBellmanValue Q lam n (diracJointBelief π₀ (fun _ ↦ πhat₀)) / (n : ℝ) ∧
      jointCapacityBellmanValue Q lam n (diracJointBelief π₀ (fun _ ↦ πhat₀)) / (n : ℝ) ≤
        supWeightedDirectedInfo Q n lam := by
  let πtilde₀ := diracJointBelief π₀ (fun _ ↦ πhat₀)
  let f₁ := (jointCapacityOptimalEncoders Q lam n πtilde₀).1
  let f₂ := (jointCapacityOptimalEncoders Q lam n πtilde₀).2
  have heq : weightedDirectedInfo Q (encodersToCausalInputPair πhat₀ f₁ f₂) lam =
      jointCapacityBellmanValue Q lam n πtilde₀ / (n : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega)), mul_comm,
      weightedDirectedInfo_encodersToCausalInputPair_eq_rollout Q lam π₀ πhat₀ hπ₀ f₁ f₂]
    simpa [rolloutWeightedInfoSum, πtilde₀, jointBeliefMarginal_diracJointBelief] using
      rolloutWeightedInfoSum_jointCapacityOptimalEncoders Q lam n πtilde₀
  refine ⟨f₁, f₂, heq, ?_⟩
  rw [← heq, supWeightedDirectedInfo_def]
  exact le_csSup (bddAbove_range_weightedDirectedInfo Q n lam)
    ⟨encodersToCausalInputPair πhat₀ f₁ f₂, rfl⟩

end CausalBridgeAndOptimality

end Papers.arxiv_2202_02320
