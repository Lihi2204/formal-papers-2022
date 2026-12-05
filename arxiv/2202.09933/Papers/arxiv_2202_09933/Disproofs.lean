module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09933.CapacityExponentDisproofs
public import Papers.arxiv_2202_09933.DriftLemmas

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Refutation of Conditional Linear Drift and Pruned Submartingale Lemmas (`arXiv:2202.09933v1`)

Formalizes standard-Lean-axiom refutations of the two key intermediate drift lemmas in
`main_arxiv.tex`:

- **Refutation of `lem: linear drift`** (`main_arxiv.tex:272-278`): constructs the 2-message,
  2-step code `linearDriftCounterexampleVLC` on `(delayChannel, delayStateKernel)` with
  `errorProb = delayDelta < 1 / 2`, proves `condMutualInfoAtom (P.map Prod.snd) ⟨1, _⟩ yPrev = 0`
  for all `yPrev`, computes `H₁ = Real.log 2` and `H₂ = Real.binEntropy delayDelta`, and deduces
  `disproof_lem_linear_drift` and `disproof_lem_linear_drift_eq`.
- **Refutation of `lem:pruned sub martingale 1`** (`main_arxiv.tex:248-267`): constructs an
  explicit 2-point probability space `(Bool, counterexampleMeasure)` with filtration
  `counterexampleFiltration` and positive entropy process `counterexampleEntropy < 1 / 4`,
  verifies all hypotheses of `lem:pruned sub martingale 1`, explicitly constructs the stopped
  pruned filtration `counterexamplePrunedFiltration` and proves it equals `fun n ↦ ℱ (min n 2)`,
  shows `∫ L 2 < ∫ L 1` for every `lam > 0`, and deduces `disproof_lem_pruned_submartingale_1`.

All results use only standard Lean axioms.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for full mathematical explanations of the refutations.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Refutation of `lem: linear drift` (`main_arxiv.tex:272-278`) -/

section LinearDriftDisproof

/-- 2-message, 2-step variable-length code refuting `lem: linear drift`: encodes `W` into `X₀`
(stored by `delayStateKernel` into `S₁ = X₀`), sends constant `false` at `t = 1`, stops at
`T ≡ 2`, and decodes `W` from `Y₁`. -/
def linearDriftCounterexampleVLC : VLC Bool Bool 2 2 where
  encoder t w _ := if t.1 = 0 then decide (w.1 = 1) else false
  decoder t y := if h : 1 < t.1 + 1 then (if y ⟨1, h⟩ then 1 else 0) else 0
  stopTime _ := 2
  stopTime_pos _ := by decide
  stopTime_le _ := by decide
  stopTime_causal _ _ _ _ _ := Iff.rfl

/-- Decoding rule of `linearDriftCounterexampleVLC`. -/
@[simp]
lemma linearDriftCounterexampleVLC_decode (y : Fin 2 → Bool) :
    linearDriftCounterexampleVLC.decode y = if y ⟨1, by decide⟩ then 1 else 0 := by
  rw [VLC.decode_def]; rfl

private def fin2EquivProd (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun z := (z 0, z 1)
  invFun p i := if i.1 = 0 then p.1 else p.2
  left_inv z := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

private lemma linearDrift_vlcJointPMF_apply (w : Fin 2) (z : Fin 2 → Bool × Bool × Bool) :
    vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC (w, z) =
      if (z 0).1 = decide (w.1 = 1) ∧ (z 0).2.1 = false ∧ (z 1).1 = false ∧
          (z 1).2.1 = decide (w.1 = 1) then
        (2 : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (if (z 0).2.2 = false then 1 - delayDelta else delayDelta) *
          ENNReal.ofReal (if (z 1).2.2 = decide (w.1 = 1) then 1 - delayDelta else delayDelta)
      else 0 := by
  have hz : z = Fin.snoc (Fin.snoc Fin.elim0 ((z 0).1, (z 0).2.1, (z 0).2.2))
      ((z 1).1, (z 1).2.1, (z 1).2.2) := funext fun i ↦ by fin_cases i <;> rfl
  rw [vlcJointPMF_apply]
  conv_lhs => rw [hz]
  rw [vlcConditionalPathPMF_snoc, vlcConditionalPathPMF_snoc, vlcConditionalPathPMF_zero,
    delayStateKernel_zero, delayStateKernel_succ]
  dsimp only [linearDriftCounterexampleVLC]
  change (2 : ℝ≥0∞)⁻¹ *
      (if (z 1).1 = false then
        (if (z 0).1 = decide (w.1 = 1) then
          (PMF.pure Fin.elim0) Fin.elim0 * (PMF.pure false) (z 0).2.1 *
            (delayChannel (z 0).2.1 (z 0).1) (z 0).2.2
        else 0) * (PMF.pure (z 0).1) (z 1).2.1 * (delayChannel (z 1).2.1 (z 1).1) (z 1).2.2
      else 0) = _
  rw [PMF.pure_apply_self, one_mul]
  by_cases hcond : (z 0).1 = decide (w.1 = 1) ∧ (z 0).2.1 = false ∧ (z 1).1 = false ∧
      (z 1).2.1 = decide (w.1 = 1)
  · rcases hcond with ⟨hx0, hs0, hx1, hs1⟩
    simp [hx0, hs0, hx1, hs1, delayChannel_apply, mul_assoc]
  · simp only [hcond, ite_false]
    by_cases hx1 : (z 1).1 = false
    · by_cases hs1 : (z 1).2.1 = (z 0).1
      · by_cases hx0 : (z 0).1 = decide (w.1 = 1)
        · have hs0 : (z 0).2.1 ≠ false := fun h ↦ hcond ⟨hx0, h, hx1, hs1.trans hx0⟩
          simp [hx1, hs1, hx0, hs0, PMF.pure_apply]
        · simp [hx1, hx0, PMF.pure_apply]
      · simp [hx1, hs1, PMF.pure_apply]
    · simp [hx1]

private lemma sum_fin2 {α : Type*} [Fintype α] (F : α → α → ℝ) :
    (∑ z : Fin 2 → α, F (z 0) (z 1)) = ∑ a : α, ∑ b : α, F a b := by
  rw [Fintype.sum_equiv (fin2EquivProd α) (fun z ↦ F (z 0) (z 1)) (fun p ↦ F p.1 p.2)
    fun _ ↦ rfl, Fintype.sum_prod_type]

private lemma linearDrift_sum_z (w : Fin 2) (g : Bool → Bool → ℝ) :
    (∑ z : Fin 2 → Bool × Bool × Bool,
      (vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC (w, z)).toReal *
        g (z 0).2.2 (z 1).2.2) =
      (1 / 2 : ℝ) * ∑ y₀ : Bool, ∑ y₁ : Bool,
        (if y₀ = false then 1 - delayDelta else delayDelta) *
        (if y₁ = decide (w.1 = 1) then 1 - delayDelta else delayDelta) * g y₀ y₁ := by
  have h1d : 0 ≤ 1 - delayDelta := by linarith [delayDelta_lt_half]
  simp_rw [linearDrift_vlcJointPMF_apply]
  rw [sum_fin2 (fun a b : Bool × Bool × Bool ↦
    (if a.1 = decide (w.1 = 1) ∧ a.2.1 = false ∧ b.1 = false ∧ b.2.1 = decide (w.1 = 1) then
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (if a.2.2 = false then 1 - delayDelta else delayDelta) *
        ENNReal.ofReal (if b.2.2 = decide (w.1 = 1) then 1 - delayDelta else delayDelta)
    else 0).toReal * g a.2.2 b.2.2)]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases w <;> simp [ENNReal.toReal_ofReal delayDelta_pos.le, ENNReal.toReal_ofReal h1d] <;>
    ring

private lemma linearDrift_condPMF_eq {β : Type*} [DecidableEq β]
    (f : Fin 2 × (Fin 2 → Bool × Bool × Bool) → β) (ω : Fin 2 × (Fin 2 → Bool × Bool × Bool))
    (c : Fin 2 → ℝ) (hcpos : 0 < c 0 + c 1)
    (hc : ∀ w : Fin 2,
      (∑ z : Fin 2 → Bool × Bool × Bool,
        (vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC (w, z)).toReal *
          (if f (w, z) = f ω then (1 : ℝ) else 0)) = c w) :
    ∀ w : Fin 2,
      (condPMF (vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC)
        Prod.fst f (f ω) w).toReal = c w / (c 0 + c 1) := by
  classical
  let P := vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC
  have hjoint : ∀ w : Fin 2,
      (∑ ω', if ω'.1 = w ∧ f ω' = f ω then (P ω').toReal else 0) = c w := fun w ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single w
      (fun w' _ hw' ↦ Finset.sum_eq_zero fun z _ ↦ by simp [hw'])
      (fun h ↦ absurd (Finset.mem_univ w) h), ← hc w]
    exact Finset.sum_congr rfl fun z _ ↦ by
      dsimp only [P]
      by_cases h : f (w, z) = f ω <;>
        simp only [h, and_self, and_false, ite_true, ite_false, mul_one, mul_zero]
  have hmarg : (P.map f (f ω)).toReal = c 0 + c 1 := by
    rw [toReal_map_eq_sum_fiber, Fintype.sum_prod_type, Fin.sum_univ_two, ← hc 0, ← hc 1]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun z _ ↦ by
        dsimp only [P]
        by_cases h : f (0, z) = f ω <;> simp only [h, ite_true, ite_false, mul_one, mul_zero]
    · exact Finset.sum_congr rfl fun z _ ↦ by
        dsimp only [P]
        by_cases h : f (1, z) = f ω <;> simp only [h, ite_true, ite_false, mul_one, mul_zero]
  have hne : P.map f (f ω) ≠ 0 := fun h0 ↦
    absurd (hmarg.symm.trans (by rw [h0, ENNReal.toReal_zero])) hcpos.ne'
  intro w
  rw [toReal_condPMF_apply P Prod.fst f hne w, hjoint w, hmarg]

/-- Exact error probability of `linearDriftCounterexampleVLC` on
`(delayChannel, delayStateKernel)` equals `delayDelta`. -/
theorem linearDriftCounterexampleVLC_errorProb_eq :
    linearDriftCounterexampleVLC.errorProb delayChannel delayStateKernel = delayDelta := by
  rw [VLC.errorProb_def, Fintype.sum_prod_type]
  have hdec : ∀ (w : Fin 2) (z : Fin 2 → Bool × Bool × Bool),
      (if linearDriftCounterexampleVLC.decode (fun i ↦ (z i).2.2) ≠ w then
        (vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC (w, z)).toReal
      else 0) =
      (vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC (w, z)).toReal *
        (if (z 1).2.2 ≠ decide (w.1 = 1) then (1 : ℝ) else 0) := fun w z ↦ by
    have heqv : (linearDriftCounterexampleVLC.decode (fun i ↦ (z i).2.2) ≠ w) ↔
        (z 1).2.2 ≠ decide (w.1 = 1) := by
      rw [linearDriftCounterexampleVLC_decode, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      fin_cases w <;> cases (z 1).2.2 <;> simp
    simp only [heqv]; split_ifs <;> simp
  simp_rw [hdec]
  rw [Fin.sum_univ_two, show decide ((0 : Fin 2).1 = 1) = false by decide,
    show decide ((1 : Fin 2).1 = 1) = true by decide,
    linearDrift_sum_z 0 (fun _ y₁ ↦ if y₁ ≠ false then 1 else 0),
    linearDrift_sum_z 1 (fun _ y₁ ↦ if y₁ ≠ true then 1 else 0)]
  simp only [Fintype.sum_bool]
  norm_num; ring

/-- `linearDriftCounterexampleVLC` achieves `errorProb < 1 / 2` on
`(delayChannel, delayStateKernel)`. -/
theorem linearDriftCounterexampleVLC_errorProb_lt_half :
    linearDriftCounterexampleVLC.errorProb delayChannel delayStateKernel < 1 / 2 :=
  linearDriftCounterexampleVLC_errorProb_eq.symm ▸ delayDelta_lt_half

/-- On the induced feasible joint distribution `P_XYS = P.map Prod.snd`, the time-1 conditional
mutual information `I(X₁; Y₁ | Y₀ = yPrev)` vanishes for every `yPrev : Fin 1 → Bool`. -/
theorem linearDriftCounterexampleVLC_condMutualInfoAtom_eq_zero (yPrev : Fin 1 → Bool) :
    condMutualInfoAtom
      ((vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC).map Prod.snd)
      ⟨1, by decide⟩ yPrev = 0 := by
  classical
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin 2 → Bool × Bool × Bool) := ⊤
  let P := vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC
  let P_XYS := P.map Prod.snd
  let r : Fin 2 := ⟨1, by decide⟩
  let yPref : (Fin 2 → Bool × Bool × Bool) → Fin 1 → Bool :=
    fun z ↦ takePrefix 1 (by decide) (fun i ↦ (z i).2.2)
  rw [condMutualInfoAtom_def]
  dsimp only
  split_ifs with h
  · rw [ENNReal.toReal_eq_zero_iff]
    left
    have hae : (fun z : Fin 2 → Bool × Bool × Bool ↦ (z r).1) =ᵐ[
        (P_XYS.fiberCond yPref yPrev h).toMeasure] fun _ ↦ false := by
      rw [Filter.EventuallyEq, ae_iff,
        PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSpace.measurableSet_top), Set.disjoint_left]
      intro z hz hne
      have hne' : (z 1).1 ≠ false := hne
      have hPXYS0 : P_XYS z = 0 := by
        dsimp only [P_XYS]
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
        intro ⟨w, z'⟩
        by_cases hzz' : z = z'
        · subst hzz'
          have hP0 : P (w, z) = 0 := by
            dsimp only [P]
            rw [linearDrift_vlcJointPMF_apply,
              ite_eq_right_iff.mpr (fun hc ↦ absurd hc.2.2.1 hne')]
          simp [hP0]
        · simp [hzz']
      apply hz
      rw [PMF.fiberCond_apply, Set.indicator_apply]
      split_ifs <;> simp [hPXYS0]
    exact (mutualInfoRV_eq_zero_iff_indepFun AEMeasurable.of_discrete
      AEMeasurable.of_discrete).mpr
      ((ProbabilityTheory.indepFun_const_left false (fun z ↦ (z r).2.2)).congr hae.symm
        EventuallyEq.rfl)
  · rfl

/-- At `t = 1`, the conditional message entropy `H₁ ω` of `linearDriftCounterexampleVLC` equals
`Real.log 2` for every sample point `ω`. -/
theorem linearDriftCounterexampleVLC_condMsgEntropy_one
    (ω : Fin 2 × (Fin 2 → Bool × Bool × Bool)) :
    condMsgEntropy delayChannel delayStateKernel linearDriftCounterexampleVLC 1 ω =
      Real.log 2 := by
  let P := vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC
  let yPref : Fin 2 × (Fin 2 → Bool × Bool × Bool) → Fin 1 → Bool :=
    fun ω' ↦ takePrefix 1 (by decide) (fun i ↦ (ω'.2 i).2.2)
  let y₀ := (ω.2 0).2.2
  let p₀ : ℝ := if y₀ = false then 1 - delayDelta else delayDelta
  have hp₀ : 0 < p₀ := by
    dsimp only [p₀]; split_ifs <;> linarith [delayDelta_lt_half, delayDelta_pos]
  have hcond :=
    linearDrift_condPMF_eq yPref ω (fun _ ↦ (1 / 2 : ℝ) * p₀) (by positivity) fun w ↦ by
      have heqv : ∀ z, (if yPref (w, z) = yPref ω then (1 : ℝ) else 0) =
          if (z 0).2.2 = y₀ then 1 else 0 := fun z ↦ by
        have h : yPref (w, z) = yPref ω ↔ (z 0).2.2 = y₀ :=
          ⟨fun h ↦ by simpa [yPref, y₀, takePrefix_apply] using congrFun h 0,
           fun h ↦ funext fun i ↦ by fin_cases i; simpa [yPref, y₀, takePrefix_apply] using h⟩
        simp [h]
      simp_rw [heqv]
      rw [linearDrift_sum_z w (fun y _ ↦ if y = y₀ then 1 else 0),
        Fintype.sum_bool, Fintype.sum_bool]
      rcases Bool.dichotomy y₀ with hy₀ | hy₀ <;> fin_cases w <;> simp [p₀, hy₀] <;> ring
  have hhalf : ∀ w : Fin 2, (condPMF P Prod.fst yPref (yPref ω) w).toReal = 1 / 2 := fun w ↦ by
    rw [hcond w]; field_simp [hp₀.ne']; norm_num
  rw [condMsgEntropy_def]
  change pmfShannonEntropyReal (condPMF P Prod.fst yPref (yPref ω)) = Real.log 2
  rw [pmfShannonEntropyReal_def, Fin.sum_univ_two, hhalf 0, hhalf 1]
  simp only [Real.negMulLog_def, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
  ring

/-- At `t = 2`, the conditional message entropy `H₂ ω` of `linearDriftCounterexampleVLC` equals
`Real.binEntropy delayDelta` for every sample point `ω`. -/
theorem linearDriftCounterexampleVLC_condMsgEntropy_two
    (ω : Fin 2 × (Fin 2 → Bool × Bool × Bool)) :
    condMsgEntropy delayChannel delayStateKernel linearDriftCounterexampleVLC 2 ω =
      Real.binEntropy delayDelta := by
  let P := vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC
  let yPref : Fin 2 × (Fin 2 → Bool × Bool × Bool) → Fin 2 → Bool :=
    fun ω' ↦ takePrefix 2 (by decide) (fun i ↦ (ω'.2 i).2.2)
  let y₀ := (ω.2 0).2.2
  let y₁ := (ω.2 1).2.2
  let p₀ : ℝ := if y₀ = false then 1 - delayDelta else delayDelta
  let c : Fin 2 → ℝ := fun w ↦
    (1 / 2 : ℝ) * p₀ * (if y₁ = decide (w.1 = 1) then 1 - delayDelta else delayDelta)
  have hp₀ : 0 < p₀ := by
    dsimp only [p₀]; split_ifs <;> linarith [delayDelta_lt_half, delayDelta_pos]
  have hcpos : 0 < c 0 + c 1 := by
    dsimp only [c]; rcases Bool.dichotomy y₁ with hy₁ | hy₁ <;> simp [hy₁] <;> linarith
  have hcond := linearDrift_condPMF_eq yPref ω c hcpos fun w ↦ by
    have heqv : ∀ z, (if yPref (w, z) = yPref ω then (1 : ℝ) else 0) =
        if (z 0).2.2 = y₀ ∧ (z 1).2.2 = y₁ then 1 else 0 := fun z ↦ by
      have h : yPref (w, z) = yPref ω ↔ (z 0).2.2 = y₀ ∧ (z 1).2.2 = y₁ :=
        ⟨fun h ↦ ⟨by simpa [yPref, y₀, takePrefix_apply] using congrFun h 0,
            by simpa [yPref, y₁, takePrefix_apply] using congrFun h 1⟩,
         fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> simpa [yPref, takePrefix_apply]⟩
      simp [h]
    simp_rw [heqv]
    rw [linearDrift_sum_z w (fun y y' ↦ if y = y₀ ∧ y' = y₁ then 1 else 0),
      Fintype.sum_bool, Fintype.sum_bool]
    rcases Bool.dichotomy y₀ with hy₀ | hy₀ <;> rcases Bool.dichotomy y₁ with hy₁ | hy₁ <;>
      fin_cases w <;> simp [c, p₀, hy₀, hy₁] <;> ring
  have hhalf : ∀ w : Fin 2, (condPMF P Prod.fst yPref (yPref ω) w).toReal =
      if y₁ = decide (w.1 = 1) then 1 - delayDelta else delayDelta := fun w ↦ by
    rw [hcond w]; dsimp only [c]
    have hsum : (1 / 2 : ℝ) * p₀ * (if y₁ = false then 1 - delayDelta else delayDelta) +
        (1 / 2 : ℝ) * p₀ * (if y₁ = true then 1 - delayDelta else delayDelta) =
        (1 / 2 : ℝ) * p₀ := by rcases Bool.dichotomy y₁ with hy₁ | hy₁ <;> simp [hy₁] <;> ring
    rw [show c 0 + c 1 = (1 / 2 : ℝ) * p₀ from by simpa [c] using hsum]
    have hpos : (1 / 2 : ℝ) * p₀ ≠ 0 := by positivity
    field_simp [hpos]
  rw [condMsgEntropy_def]
  change pmfShannonEntropyReal (condPMF P Prod.fst yPref (yPref ω)) = Real.binEntropy delayDelta
  rw [pmfShannonEntropyReal_def, Fin.sum_univ_two, hhalf 0, hhalf 1,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  rcases Bool.dichotomy y₁ with hy₁ | hy₁ <;> simp [hy₁, add_comm]

/-- The expected conditional entropy step `E[H₂ - H₁]` for `linearDriftCounterexampleVLC` equals
`Real.binEntropy delayDelta - Real.log 2 < 0`. -/
theorem linearDriftCounterexampleVLC_expected_drift :
    let _ : MeasurableSpace (Fin 2 × (Fin 2 → Bool × Bool × Bool)) := ⊤
    (∫ ω, (condMsgEntropy delayChannel delayStateKernel linearDriftCounterexampleVLC 2 ω -
      condMsgEntropy delayChannel delayStateKernel linearDriftCounterexampleVLC 1 ω)
      ∂(vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC).toMeasure) =
      Real.binEntropy delayDelta - Real.log 2 ∧
    Real.binEntropy delayDelta - Real.log 2 < 0 := by
  let _ : MeasurableSpace (Fin 2 × (Fin 2 → Bool × Bool × Bool)) := ⊤
  dsimp only
  have hfn : (fun ω : Fin 2 × (Fin 2 → Bool × Bool × Bool) ↦
      condMsgEntropy delayChannel delayStateKernel linearDriftCounterexampleVLC 2 ω -
        condMsgEntropy delayChannel delayStateKernel linearDriftCounterexampleVLC 1 ω) =
      fun _ ↦ Real.binEntropy delayDelta - Real.log 2 := funext fun ω ↦ by
    rw [linearDriftCounterexampleVLC_condMsgEntropy_two,
      linearDriftCounterexampleVLC_condMsgEntropy_one]
  rw [hfn, integral_const, probReal_univ, one_smul]
  refine ⟨rfl, sub_lt_zero.mpr (Real.binEntropy_lt_log_two.mpr ?_)⟩
  rw [delayDelta_def]; norm_num

/-- **Refutation of `lem: linear drift`** (`main_arxiv.tex:272-278`, inequality form): it is false
that for every positive-everywhere channel `(Q, stateKernel)` and every `(M, N)`-VLC (`M ≥ 2`,
`N ≥ 2`, `errorProb < 1 / 2`),
`-condMutualInfoAtom (P.map Prod.snd) r ≤ᵐ[μ] E[H_{r+1} - H_r | ℱ_r]`. -/
theorem disproof_lem_linear_drift :
    ¬ (∀ (X Y S : Type) [Fintype X] [Fintype Y] [Fintype S]
      [Nonempty X] [Nonempty Y] [Nonempty S]
      (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
      {M N : ℕ} [NeZero M] (vlc : VLC X Y M N),
      2 ≤ M → 2 ≤ N → (∀ s x y, 0 < Q s x y) → vlc.errorProb Q stateKernel < 1 / 2 →
      ∀ r : Fin N,
        let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
        let P := vlcJointPMF Q stateKernel vlc
        (fun ω ↦ -condMutualInfoAtom (P.map Prod.snd) r
            (takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) ≤ᵐ[P.toMeasure]
          P.toMeasure[fun ω ↦ condMsgEntropy Q stateKernel vlc (r.1 + 1) ω -
            condMsgEntropy Q stateKernel vlc r.1 ω | outputFiltration M N r.1]) := by
  intro h
  let _ : MeasurableSpace (Fin 2 × (Fin 2 → Bool × Bool × Bool)) := ⊤
  let P := vlcJointPMF delayChannel delayStateKernel linearDriftCounterexampleVLC
  have hge := h Bool Bool Bool delayChannel delayStateKernel linearDriftCounterexampleVLC
    le_rfl le_rfl delayChannel_pos linearDriftCounterexampleVLC_errorProb_lt_half ⟨1, by decide⟩
  dsimp only at hge
  have h0 : (fun ω : Fin 2 × (Fin 2 → Bool × Bool × Bool) ↦
      -condMutualInfoAtom (P.map Prod.snd) ⟨1, by decide⟩
        (takePrefix 1 (by decide) (fun i ↦ (ω.2 i).2.2))) = fun _ ↦ 0 := funext fun ω ↦ by
    rw [linearDriftCounterexampleVLC_condMutualInfoAtom_eq_zero, neg_zero]
  rw [h0] at hge
  have hint := integral_mono_ae (integrable_zero _ ℝ _) integrable_condExp hge
  simp only [Pi.zero_apply, integral_zero, integral_condExp (outputFiltration_le 2 2 1)] at hint
  obtain ⟨heq, hlt⟩ := linearDriftCounterexampleVLC_expected_drift
  have heq' : (∫ ω,
      (condMsgEntropy delayChannel delayStateKernel linearDriftCounterexampleVLC 2 ω -
        condMsgEntropy delayChannel delayStateKernel linearDriftCounterexampleVLC 1 ω)
      ∂P.toMeasure) = Real.binEntropy delayDelta - Real.log 2 := heq
  linarith

/-- **Refutation of `lem: linear drift`** (`main_arxiv.tex:272-278`, equality form): it is also
false with `=ᵐ` in place of `≤ᵐ`. -/
theorem disproof_lem_linear_drift_eq :
    ¬ (∀ (X Y S : Type) [Fintype X] [Fintype Y] [Fintype S]
      [Nonempty X] [Nonempty Y] [Nonempty S]
      (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
      {M N : ℕ} [NeZero M] (vlc : VLC X Y M N),
      2 ≤ M → 2 ≤ N → (∀ s x y, 0 < Q s x y) → vlc.errorProb Q stateKernel < 1 / 2 →
      ∀ r : Fin N,
        let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
        let P := vlcJointPMF Q stateKernel vlc
        P.toMeasure[fun ω ↦ condMsgEntropy Q stateKernel vlc (r.1 + 1) ω -
            condMsgEntropy Q stateKernel vlc r.1 ω | outputFiltration M N r.1] =ᵐ[P.toMeasure]
          fun ω ↦ -condMutualInfoAtom (P.map Prod.snd) r
            (takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))) := fun h ↦
  disproof_lem_linear_drift fun X Y S _ _ _ _ _ _ Q stateKernel _ _ _ vlc hM hN hQ herr r ↦
    (h X Y S Q stateKernel vlc hM hN hQ herr r).symm.le

end LinearDriftDisproof

/-! ### Refutation of `lem:pruned sub martingale 1` (`main_arxiv.tex:248-267`) -/

section PrunedSubmartingaleDisproof

private lemma exp_add_exp_neg_sub_two (x : ℝ) :
    Real.exp (2 * x) + Real.exp (-(2 * x)) - 2 = (Real.exp x - Real.exp (-x)) ^ 2 := by
  rw [two_mul, Real.exp_add, neg_add, Real.exp_add, ← sq, ← sq]
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [sub_sq, show 2 * Real.exp x * Real.exp (-x) = 2 * (Real.exp x * Real.exp (-x)) by ring, h3]
  ring

/-- Uniform probability measure on `Bool` for the 2-point counterexample to
`lem:pruned sub martingale 1`. -/
def counterexampleMeasure : @Measure Bool ⊤ :=
  let _ : MeasurableSpace Bool := ⊤
  (PMF.uniformFintype Bool).toMeasure

/-- Definitional unfolding of `counterexampleMeasure`. -/
lemma counterexampleMeasure_def :
    counterexampleMeasure =
      let _ : MeasurableSpace Bool := ⊤
      (PMF.uniformFintype Bool).toMeasure := by rfl

local instance instIsProbabilityMeasureCounterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure := by
  rw [counterexampleMeasure_def]; infer_instance

/-- Filtration `ℱ` on `Bool` (`ℱ 0 = ⊥`, `ℱ 1 = ⊥`, `ℱ (n + 2) = ⊤`). -/
def counterexampleFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | 1 => ⊥
    | _ + 2 => ⊤
  mono' i j hij := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    all_goals first | exact le_rfl | exact bot_le | omega
  le' n := by rcases n with _ | _ | n <;> [exact bot_le; exact bot_le; exact le_top]

/-- Entropy counterexample process `H` (`H 0 = H 1 = exp (-1) / 8`,
`H (n + 2) ω = (exp (-1) / 8) * exp (±1/2)`). -/
def counterexampleEntropy : ℕ → Bool → ℝ
  | 0, _ => Real.exp (-1) / 8
  | 1, _ => Real.exp (-1) / 8
  | _ + 2, ω => (Real.exp (-1) / 8) * Real.exp (if ω then 1 / 2 else -(1 / 2))

/-- `0 < counterexampleEntropy t ω` for all `t, ω`. -/
lemma counterexampleEntropy_pos (t : ℕ) (ω : Bool) : 0 < counterexampleEntropy t ω := by
  rcases t with _ | _ | t <;> dsimp [counterexampleEntropy] <;> positivity

/-- `counterexampleEntropy t ω < 1 / 4` for all `t, ω`. -/
lemma counterexampleEntropy_lt_quarter (t : ℕ) (ω : Bool) :
    counterexampleEntropy t ω < 1 / 4 := by
  rcases t with _ | _ | t
  · have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [counterexampleEntropy]; linarith
  · have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [counterexampleEntropy]; linarith
  · dsimp [counterexampleEntropy]
    rw [show (Real.exp (-1) / 8) * Real.exp (if ω then 1 / 2 else -(1 / 2)) =
        Real.exp (-1 + if ω then 1 / 2 else -(1 / 2)) / 8 by rw [Real.exp_add]; ring]
    have hexp : Real.exp (-1 + if ω then (1 / 2 : ℝ) else -(1 / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by cases ω <;> norm_num)
    linarith

/-- `counterexampleEntropy` is strongly adapted to `counterexampleFiltration`. -/
lemma counterexampleEntropy_stronglyAdapted :
    StronglyAdapted counterexampleFiltration counterexampleEntropy := fun t ↦ by
  let _ : MeasurableSpace Bool := ⊤
  rcases t with _ | _ | t
  · exact stronglyMeasurable_const
  · exact stronglyMeasurable_const
  · exact (@Measurable.of_discrete Bool ℝ ⊤ Real.measurableSpace ⟨fun _ ↦ trivial⟩
      _).stronglyMeasurable

/-- `counterexampleEntropy t` is integrable under `counterexampleMeasure`. -/
lemma counterexampleEntropy_integrable (t : ℕ) :
    Integrable (counterexampleEntropy t) counterexampleMeasure := by
  let _ : MeasurableSpace Bool := ⊤; exact Integrable.of_finite

/-- `fun ω ↦ Real.log (counterexampleEntropy t ω)` is integrable under `counterexampleMeasure`. -/
lemma counterexampleEntropy_log_integrable (t : ℕ) :
    Integrable (fun ω ↦ Real.log (counterexampleEntropy t ω)) counterexampleMeasure := by
  let _ : MeasurableSpace Bool := ⊤; exact Integrable.of_finite

private lemma counterexampleMeasure_integral_eq (f : Bool → ℝ) :
    ∫ ω, f ω ∂counterexampleMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hreal : ∀ b : Bool, counterexampleMeasure.real {b} = (1 / 2 : ℝ) := fun b ↦ by
    rw [counterexampleMeasure_def, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformFintype_apply,
      Fintype.card_bool]
    simp [ENNReal.toReal_inv]
  rw [hreal true, hreal false, smul_eq_mul, smul_eq_mul]

/-- Conditional expectation drift `μ[H_{r+1} - H_r | ℱ r] ≥ᵐ 0` holds for all `r : ℕ`. -/
lemma counterexampleEntropy_condExp_sub_nonneg (r : ℕ) :
    let _ : MeasurableSpace Bool := ⊤
    (fun _ : Bool ↦ (0 : ℝ)) ≤ᵐ[counterexampleMeasure]
      counterexampleMeasure[fun ω ↦ counterexampleEntropy (r + 1) ω - counterexampleEntropy r ω |
        counterexampleFiltration r] := by
  let _ : MeasurableSpace Bool := ⊤
  rcases r with _ | _ | r
  · have hzero : (fun ω ↦ counterexampleEntropy 1 ω - counterexampleEntropy 0 ω) = 0 :=
      funext fun _ ↦ sub_self _
    rw [hzero, condExp_zero]; exact Filter.Eventually.of_forall fun _ ↦ le_rfl
  · change (fun _ : Bool ↦ (0 : ℝ)) ≤ᵐ[counterexampleMeasure]
      counterexampleMeasure[fun ω ↦ counterexampleEntropy 2 ω - counterexampleEntropy 1 ω | ⊥]
    rw [condExp_bot]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    rw [counterexampleMeasure_integral_eq]
    dsimp [counterexampleEntropy]
    have hid := exp_add_exp_neg_sub_two (1 / 4)
    norm_num at hid
    rw [show (1 / 2 : ℝ) * ((Real.exp (-1) / 8) * Real.exp (1 / 2) - Real.exp (-1) / 8) +
        (1 / 2 : ℝ) * ((Real.exp (-1) / 8) * Real.exp (-(1 / 2)) - Real.exp (-1) / 8) =
        (Real.exp (-1) / 16) * (Real.exp (1 / 2) + Real.exp (-(1 / 2)) - 2) by ring, hid]
    positivity
  · have hzero : (fun ω ↦ counterexampleEntropy (r + 3) ω - counterexampleEntropy (r + 2) ω) =
        0 := funext fun _ ↦ sub_self _
    rw [hzero, condExp_zero]; exact Filter.Eventually.of_forall fun _ ↦ le_rfl

/-- Conditional expectation log-drift `μ[log H_{r+1} - log H_r | ℱ r] ≥ᵐ 0` holds for all
`r : ℕ`. -/
lemma counterexampleEntropy_condExp_log_sub_nonneg (r : ℕ) :
    let _ : MeasurableSpace Bool := ⊤
    (fun _ : Bool ↦ (0 : ℝ)) ≤ᵐ[counterexampleMeasure]
      counterexampleMeasure[fun ω ↦ Real.log (counterexampleEntropy (r + 1) ω) -
        Real.log (counterexampleEntropy r ω) | counterexampleFiltration r] := by
  let _ : MeasurableSpace Bool := ⊤
  rcases r with _ | _ | r
  · have hzero : (fun ω ↦ Real.log (counterexampleEntropy 1 ω) -
        Real.log (counterexampleEntropy 0 ω)) = 0 := funext fun _ ↦ sub_self _
    rw [hzero, condExp_zero]; exact Filter.Eventually.of_forall fun _ ↦ le_rfl
  · change (fun _ : Bool ↦ (0 : ℝ)) ≤ᵐ[counterexampleMeasure]
      counterexampleMeasure[fun ω ↦ Real.log (counterexampleEntropy 2 ω) -
        Real.log (counterexampleEntropy 1 ω) | ⊥]
    rw [condExp_bot]
    have hint : (∫ ω, (Real.log (counterexampleEntropy 2 ω) -
        Real.log (counterexampleEntropy 1 ω)) ∂counterexampleMeasure) = 0 := by
      rw [counterexampleMeasure_integral_eq]
      have hdiff : ∀ ω, Real.log (counterexampleEntropy 2 ω) -
          Real.log (counterexampleEntropy 1 ω) = if ω then 1 / 2 else -(1 / 2) := fun ω ↦ by
        dsimp [counterexampleEntropy]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
      simp_rw [hdiff]; norm_num
    rw [hint]
  · have hzero : (fun ω ↦ Real.log (counterexampleEntropy (r + 3) ω) -
        Real.log (counterexampleEntropy (r + 2) ω)) = 0 := funext fun _ ↦ sub_self _
    rw [hzero, condExp_zero]; exact Filter.Eventually.of_forall fun _ ↦ le_rfl

/-- Stepwise log-jump bound `|log H_{r+1} - log H_r| ≤ 1` for all `r, ω`. -/
lemma counterexampleEntropy_log_step_abs_le (r : ℕ) (ω : Bool) :
    |Real.log (counterexampleEntropy (r + 1) ω) - Real.log (counterexampleEntropy r ω)| ≤ 1 := by
  rcases r with _ | _ | r
  · simp [counterexampleEntropy]
  · dsimp [counterexampleEntropy]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left]
    cases ω <;> norm_num
  · simp [counterexampleEntropy]

/-- Stepwise jump bound `|H_{r+1} - H_r| ≤ 1` for all `r, ω`. -/
lemma counterexampleEntropy_step_abs_le (r : ℕ) (ω : Bool) :
    |counterexampleEntropy (r + 1) ω - counterexampleEntropy r ω| ≤ 1 := by
  have h1 := counterexampleEntropy_pos (r + 1) ω
  have h2 := counterexampleEntropy_lt_quarter (r + 1) ω
  have h3 := counterexampleEntropy_pos r ω
  have h4 := counterexampleEntropy_lt_quarter r ω
  rw [abs_le]; constructor <;> linarith

/-- First hitting time `firstHitLE counterexampleEntropy (1 / 4) 2 ω = 1`. -/
lemma counterexample_firstHitLE (ω : Bool) :
    firstHitLE counterexampleEntropy (1 / 4) 2 ω = 1 := by
  rw [firstHitLE_def]
  dsimp only
  have h1 : (1 : ℕ) ∈ (Finset.Icc 1 2).filter (fun t ↦ counterexampleEntropy t ω ≤ 1 / 4) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩,
      (counterexampleEntropy_lt_quarter 1 ω).le⟩
  split_ifs with h
  · exact le_antisymm (Finset.min'_le _ 1 h1)
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · exact absurd ⟨1, h1⟩ h

/-- Last exit time `lastExitGE counterexampleEntropy (1 / 4) 2 ω = 0`. -/
lemma counterexample_lastExitGE (ω : Bool) :
    lastExitGE counterexampleEntropy (1 / 4) 2 ω = 0 := by
  rw [lastExitGE_def]
  dsimp only
  have hempty : (Finset.Icc 1 2).filter
      (fun t ↦ (1 / 4 : ℝ) ≤ counterexampleEntropy (t - 1) ω) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun t _ ↦ not_le_of_gt (counterexampleEntropy_lt_quarter _ _)
  split_ifs with h1 h2
  · obtain ⟨t, _, ht⟩ := h1
    exact absurd (counterexampleEntropy_lt_quarter (t - 1) ω) (not_lt.mpr ht)
  · exact absurd (hempty ▸ h2) Finset.not_nonempty_empty
  · rfl

/-- Pruned time `prunedTime counterexampleEntropy (1 / 4) 2 n ω = min n 2` for all `n, ω`. -/
lemma counterexample_prunedTime (n : ℕ) (ω : Bool) :
    prunedTime counterexampleEntropy (1 / 4) 2 n ω = min n 2 := by
  rw [prunedTime_def, counterexample_firstHitLE, counterexample_lastExitGE]
  rcases n with _ | _ | n <;> simp

/-- Explicit time-pruned filtration `{s | ∀ m, MeasurableSet[ℱ m] (s ∩ {ω | t_n ω = m})}` on
`Bool`. -/
def counterexamplePrunedFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq n :=
    { MeasurableSet' := fun s ↦ ∀ m : ℕ,
        MeasurableSet[counterexampleFiltration m]
          (s ∩ {ω | prunedTime counterexampleEntropy (1 / 4) 2 n ω = m})
      measurableSet_empty := fun m ↦ by
        rw [Set.empty_inter]; exact @MeasurableSet.empty _ (counterexampleFiltration m)
      measurableSet_compl := fun s hs m ↦ by
        have hcomp : sᶜ ∩ {ω | prunedTime counterexampleEntropy (1 / 4) 2 n ω = m} =
            {ω | prunedTime counterexampleEntropy (1 / 4) 2 n ω = m} \
              (s ∩ {ω | prunedTime counterexampleEntropy (1 / 4) 2 n ω = m}) := by
          ext ω; simp [and_comm]
        have hfiber : MeasurableSet[counterexampleFiltration m]
            {ω | prunedTime counterexampleEntropy (1 / 4) 2 n ω = m} := by
          simp_rw [counterexample_prunedTime]
          by_cases hm : min n 2 = m
          · rw [show {ω : Bool | min n 2 = m} = Set.univ from by ext; simp [hm]]
            exact @MeasurableSet.univ _ (counterexampleFiltration m)
          · rw [show {ω : Bool | min n 2 = m} = ∅ from by ext; simp [hm]]
            exact @MeasurableSet.empty _ (counterexampleFiltration m)
        rw [hcomp]; exact hfiber.diff (hs m)
      measurableSet_iUnion := fun f hf m ↦ by
        rw [Set.iUnion_inter]; exact MeasurableSet.iUnion fun i ↦ hf i m }
  mono' i j hij s hs m := by
    by_cases hm : min j 2 = m
    · subst hm
      have his := hs (min i 2)
      simp_rw [counterexample_prunedTime] at his ⊢
      rw [Set.ofPred_true, Set.inter_univ] at his ⊢
      exact counterexampleFiltration.mono (min_le_min_right 2 hij) s his
    · simp_rw [counterexample_prunedTime]
      rw [show {ω : Bool | min j 2 = m} = ∅ from by ext; simp [hm], Set.inter_empty]
      exact @MeasurableSet.empty _ (counterexampleFiltration m)
  le' _ _ _ := trivial

/-- The explicit stopped filtration `counterexamplePrunedFiltration n` equals `ℱ (min n 2)`. -/
theorem counterexamplePrunedFiltration_eq (n : ℕ) :
    counterexamplePrunedFiltration n = counterexampleFiltration (min n 2) := by
  ext s
  change (∀ m, MeasurableSet[counterexampleFiltration m]
    (s ∩ {ω | prunedTime counterexampleEntropy (1 / 4) 2 n ω = m})) ↔
    MeasurableSet[counterexampleFiltration (min n 2)] s
  simp_rw [counterexample_prunedTime]
  refine ⟨fun h ↦ ?_, fun hs m ↦ ?_⟩
  · have h' := h (min n 2)
    rwa [show {ω : Bool | min n 2 = min n 2} = Set.univ from by ext; simp, Set.inter_univ] at h'
  · by_cases hm : min n 2 = m
    · subst hm
      rwa [show {ω : Bool | min n 2 = min n 2} = Set.univ from by ext; simp, Set.inter_univ]
    · rw [show {ω : Bool | min n 2 = m} = ∅ from by ext; simp [hm], Set.inter_empty]
      exact @MeasurableSet.empty _ (counterexampleFiltration m)

/-- `counterexamplePrunedFiltration n` also equals Mathlib's `IsStoppingTime.measurableSpace` for
the constant stopping time `min n 2`. -/
theorem counterexamplePrunedFiltration_eq_stopping (n : ℕ) :
    counterexamplePrunedFiltration n =
      (isStoppingTime_const counterexampleFiltration (min n 2)).measurableSpace := by
  rw [counterexamplePrunedFiltration_eq, IsStoppingTime.measurableSpace_const]

/-- Compensator value `driftCompS ... 2 t ω = 1` for all `t, ω`. -/
lemma counterexample_driftCompS (t : ℕ) (ω : Bool) :
    driftCompS counterexampleEntropy (fun _ ↦ 0) (fun _ ↦ 0) 1 (1 / 4) 1 1 2 t ω = 1 := by
  rw [driftCompS_def, counterexample_firstHitLE, counterexample_lastExitGE]
  simp only [Nat.zero_le, ↓reduceIte, zero_div, Finset.sum_const_zero, add_zero, zero_add]
  have hIcc : Finset.Icc (min t 1 + 1) (min t 0) = ∅ := Finset.Icc_eq_empty_iff.mpr (by omega)
  rw [hIcc, Finset.sum_empty, zero_add,
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exact expectation drop `∫ L₂ - ∫ L₁` on the counterexample for any `lam > 0`. -/
theorem counterexample_prunedProcessL_integral_sub (lam : ℝ) (hlam : 0 < lam) :
    let _ : MeasurableSpace Bool := ⊤
    let L := prunedProcessL counterexampleEntropy (fun _ ↦ 0) (fun _ ↦ 0) 1 (1 / 4) 1 1 lam 2
    (∫ ω, L 2 ω ∂counterexampleMeasure) - (∫ ω, L 1 ω ∂counterexampleMeasure) =
      -(Real.exp (lam * Real.log (Real.exp (-1) / 2)) / (2 * lam)) *
        (Real.exp (lam / 4) - Real.exp (-(lam / 4))) ^ 2 := by
  let _ : MeasurableSpace Bool := ⊤
  dsimp only
  rw [← integral_sub Integrable.of_finite Integrable.of_finite, counterexampleMeasure_integral_eq]
  have hL : ∀ ω : Bool,
      prunedProcessL counterexampleEntropy (fun _ ↦ 0) (fun _ ↦ 0) 1 (1 / 4) 1 1 lam 2 2 ω -
        prunedProcessL counterexampleEntropy (fun _ ↦ 0) (fun _ ↦ 0) 1 (1 / 4) 1 1 lam 2 1 ω =
      (if ω then (1 / 2 : ℝ) else -(1 / 2)) +
        (Real.exp (lam * Real.log (Real.exp (-1) / 2)) -
          Real.exp (lam * Real.log (Real.exp (-1) / 2)) *
            Real.exp (lam * (if ω then 1 / 2 else -(1 / 2)))) / lam := fun ω ↦ by
    rw [prunedProcessL_def, prunedProcessL_def, counterexample_prunedTime,
      counterexample_prunedTime, show min 2 2 = 2 by decide, show min 1 2 = 1 by decide,
      counterexample_driftCompS, counterexample_driftCompS, potentialZ_def, potentialZ_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd (counterexampleEntropy_lt_quarter 2 ω) (not_lt.mpr h)),
      ite_eq_right_iff.mpr (fun h ↦ absurd (counterexampleEntropy_lt_quarter 1 ω) (not_lt.mpr h))]
    have hlog1 : Real.log (counterexampleEntropy 1 ω / (1 / 4)) =
        Real.log (Real.exp (-1) / 2) := by dsimp [counterexampleEntropy]; congr 1; ring
    have hlog2 : Real.log (counterexampleEntropy 2 ω / (1 / 4)) =
        Real.log (Real.exp (-1) / 2) + (if ω then 1 / 2 else -(1 / 2)) := by
      dsimp [counterexampleEntropy]
      rw [show (Real.exp (-1) / 8) * Real.exp (if ω then 1 / 2 else -(1 / 2)) / (1 / 4) =
          (Real.exp (-1) / 2) * Real.exp (if ω then 1 / 2 else -(1 / 2)) by ring,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    rw [hlog1, hlog2, div_one, div_one, mul_one, mul_add, Real.exp_add]; ring
  simp only [hL, ↓reduceIte, Bool.false_eq_true]
  have hexp := exp_add_exp_neg_sub_two (lam / 4)
  rw [show 2 * (lam / 4) = lam / 2 by ring] at hexp
  have hne : lam ≠ 0 := hlam.ne'
  rw [← hexp]; field_simp [hne]; ring

/-- Strict expectation drop `∫ L 2 < ∫ L 1` for every `lam > 0`. -/
theorem counterexample_prunedProcessL_integral_lt (lam : ℝ) (hlam : 0 < lam) :
    let _ : MeasurableSpace Bool := ⊤
    let L := prunedProcessL counterexampleEntropy (fun _ ↦ 0) (fun _ ↦ 0) 1 (1 / 4) 1 1 lam 2
    ∫ ω, L 2 ω ∂counterexampleMeasure < ∫ ω, L 1 ω ∂counterexampleMeasure := by
  let _ : MeasurableSpace Bool := ⊤
  have hsub := counterexample_prunedProcessL_integral_sub lam hlam
  dsimp only at hsub
  have hsq : 0 < (Real.exp (lam / 4) - Real.exp (-(lam / 4))) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ by have := Real.exp_injective h; linarith)
  have hpos : 0 < (Real.exp (lam * Real.log (Real.exp (-1) / 2)) / (2 * lam)) *
      (Real.exp (lam / 4) - Real.exp (-(lam / 4))) ^ 2 := by positivity
  linarith

/-- For EVERY `lam > 0` and EVERY filtration `G : Filtration ℕ ⊤`, `prunedProcessL` fails the
submartingale conditional-expectation inequality even on positive indices (`m = 1 ≤ n = 2`). -/
theorem counterexample_not_submartingale_from_one (lam : ℝ) (hlam : 0 < lam)
    (G : Filtration ℕ (⊤ : MeasurableSpace Bool)) :
    let _ : MeasurableSpace Bool := ⊤
    let L := prunedProcessL counterexampleEntropy (fun _ ↦ 0) (fun _ ↦ 0) 1 (1 / 4) 1 1 lam 2
    ¬ (Integrable (L 2) counterexampleMeasure ∧
        L 1 ≤ᵐ[counterexampleMeasure] counterexampleMeasure[L 2 | G 1]) := by
  let _ : MeasurableSpace Bool := ⊤
  dsimp only
  rintro ⟨hint2, hle⟩
  have hint := integral_mono_ae Integrable.of_finite integrable_condExp hle
  rw [integral_condExp (G.le 1)] at hint
  linarith [counterexample_prunedProcessL_integral_lt lam hlam]

/-- For EVERY `lam > 0` and EVERY filtration `G : Filtration ℕ ⊤` (including
`counterexamplePrunedFiltration`), `prunedProcessL` fails to be a submartingale. -/
theorem counterexample_not_submartingale (lam : ℝ) (hlam : 0 < lam)
    (G : Filtration ℕ (⊤ : MeasurableSpace Bool)) :
    ¬ Submartingale
      (prunedProcessL counterexampleEntropy (fun _ ↦ 0) (fun _ ↦ 0) 1 (1 / 4) 1 1 lam 2)
      G counterexampleMeasure := fun hsub ↦
  counterexample_not_submartingale_from_one lam hlam G
    ⟨hsub.integrable 2, hsub.ae_le_condExp (by norm_num : (1 : ℕ) ≤ 2)⟩

/-- **Refutation of `lem:pruned sub martingale 1` (`n ≥ 1` index restriction)**
(`main_arxiv.tex:248-267`): even restricting the submartingale condition solely to `1 ≤ m ≤ n`,
there need not exist any `lam > 0` and filtration `G` making `L_n = Z_{t_n} + S_{t_n}` satisfy
`L_m ≤ᵐ E[L_n | G_m]`. -/
theorem disproof_lem_pruned_submartingale_1_from_one :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (H : ℕ → Ω → ℝ)
      (N : ℕ) (ε I D k₃ k₄ : ℝ) (k₁ k₂ : ℕ → ℝ),
      0 < N → (∀ t ω, 0 < H t ω) → (0 < ε ∧ ε < 1) → (0 < I ∧ I ≤ D) →
      (∀ r, 0 ≤ k₁ r ∧ k₁ r ≤ k₂ r) → (0 ≤ k₃ ∧ 0 ≤ k₄) → StronglyAdapted ℱ H →
      (∀ t, Integrable (H t) μ ∧ Integrable (fun ω ↦ Real.log (H t ω)) μ) →
      (∀ r, (fun _ ↦ -k₁ (r + 1)) ≤ᵐ[μ] μ[fun ω ↦ H (r + 1) ω - H r ω | ℱ r]) →
      (∀ r, (fun _ ↦ -k₂ (r + 1)) ≤ᵐ[μ]
        μ[fun ω ↦ Real.log (H (r + 1) ω) - Real.log (H r ω) | ℱ r]) →
      (∀ r ω, |Real.log (H (r + 1) ω) - Real.log (H r ω)| ≤ k₃) →
      (∀ r ω, |H (r + 1) ω - H r ω| ≤ k₄) →
      ∃ (G : Filtration ℕ ‹MeasurableSpace Ω›) (lam : ℝ), 0 < lam ∧ ∀ m n, 1 ≤ m → m ≤ n →
        Integrable (prunedProcessL H k₁ k₂ k₄ ε I D lam N n) μ ∧
        prunedProcessL H k₁ k₂ k₄ ε I D lam N m ≤ᵐ[μ]
          μ[prunedProcessL H k₁ k₂ k₄ ε I D lam N n | G m]) := by
  intro h
  let _ : MeasurableSpace Bool := ⊤
  obtain ⟨G, lam, hlam, hsub⟩ := h Bool counterexampleMeasure counterexampleFiltration
    counterexampleEntropy 2 (1 / 4) 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
    (by decide) counterexampleEntropy_pos (by norm_num) (by norm_num)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num) counterexampleEntropy_stronglyAdapted
    (fun t ↦ ⟨counterexampleEntropy_integrable t, counterexampleEntropy_log_integrable t⟩)
    (fun r ↦ by simpa only [neg_zero] using counterexampleEntropy_condExp_sub_nonneg r)
    (fun r ↦ by simpa only [neg_zero] using counterexampleEntropy_condExp_log_sub_nonneg r)
    counterexampleEntropy_log_step_abs_le counterexampleEntropy_step_abs_le
  exact counterexample_not_submartingale_from_one lam hlam G (hsub 1 2 le_rfl (by decide))

/-- **Refutation of `lem:pruned sub martingale 1`** (`main_arxiv.tex:248-267`): it is false that
every positive process `H` satisfying all hypotheses of `lem:pruned sub martingale 1` admits a
`lam > 0` and filtration `G` (in particular the time-pruned filtration) making
`L_n = Z_{t_n} + S_{t_n}` a submartingale. -/
theorem disproof_lem_pruned_submartingale_1 :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (H : ℕ → Ω → ℝ)
      (N : ℕ) (ε I D k₃ k₄ : ℝ) (k₁ k₂ : ℕ → ℝ),
      0 < N → (∀ t ω, 0 < H t ω) → (0 < ε ∧ ε < 1) → (0 < I ∧ I ≤ D) →
      (∀ r, 0 ≤ k₁ r ∧ k₁ r ≤ k₂ r) → (0 ≤ k₃ ∧ 0 ≤ k₄) → StronglyAdapted ℱ H →
      (∀ t, Integrable (H t) μ ∧ Integrable (fun ω ↦ Real.log (H t ω)) μ) →
      (∀ r, (fun _ ↦ -k₁ (r + 1)) ≤ᵐ[μ] μ[fun ω ↦ H (r + 1) ω - H r ω | ℱ r]) →
      (∀ r, (fun _ ↦ -k₂ (r + 1)) ≤ᵐ[μ]
        μ[fun ω ↦ Real.log (H (r + 1) ω) - Real.log (H r ω) | ℱ r]) →
      (∀ r ω, |Real.log (H (r + 1) ω) - Real.log (H r ω)| ≤ k₃) →
      (∀ r ω, |H (r + 1) ω - H r ω| ≤ k₄) →
      ∃ (G : Filtration ℕ ‹MeasurableSpace Ω›) (lam : ℝ), 0 < lam ∧
        Submartingale (prunedProcessL H k₁ k₂ k₄ ε I D lam N) G μ) := fun h ↦
  disproof_lem_pruned_submartingale_1_from_one fun Ω _ μ _ ℱ H N ε I D k₃ k₄ k₁ k₂
      hN hH hε hID hk12 hk34 hadp hint hlin hlog hk3 hk4 ↦
    let ⟨G, lam, hlam, hsub⟩ :=
      h Ω μ ℱ H N ε I D k₃ k₄ k₁ k₂ hN hH hε hID hk12 hk34 hadp hint hlin hlog hk3 hk4
    ⟨G, lam, hlam, fun _ n _ hmn ↦ ⟨hsub.integrable n, hsub.ae_le_condExp hmn⟩⟩

end PrunedSubmartingaleDisproof

end Papers.arxiv_2202_09933

end
