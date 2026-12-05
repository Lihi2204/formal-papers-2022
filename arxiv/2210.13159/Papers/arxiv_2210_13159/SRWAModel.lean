module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_13159.ProbabilityPrelim
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.PMF
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# SRWA Markov Chain Model

Canonical state space, transition probabilities, Markov kernel, and initial/path laws of
Schöning's random walk algorithm (`SRWA`).

## Main declarations

- `SRWAState`, `uniformFinsetPMF`, `uniformFintypePMF`, `srwaStepPMF`, `srwaKernel`,
  `srwaInitLaw`, `srwaUniformInitLaw`, `srwaPathLaw`, `srwaUniformPathLaw`.

## Source correspondence

`main.tex`: `\label{algo:schoening}`, `\label{convention:probs}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_13159

open BooleanFunction

section StateAndUniform

/-- State of Schöning's random walk algorithm (`assign`, and `chosen` clause if any). -/
@[ext] structure SRWAState (n : ℕ) : Type where
  /-- Current complete Boolean assignment. -/
  assign : Fin n → Bool
  /-- Clause selected in the previous step, or `none` initially or upon satisfaction. -/
  chosen : Option (Clause n)
  deriving DecidableEq

/-- Equivalence between `SRWAState n` and `(Fin n → Bool) × Option (Clause n)`. -/
def SRWAState.equivProd (n : ℕ) : SRWAState n ≃ (Fin n → Bool) × Option (Clause n) :=
  ⟨fun s ↦ (s.assign, s.chosen), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
lemma SRWAState.equivProd_def (n : ℕ) : SRWAState.equivProd n =
    ⟨fun s ↦ (s.assign, s.chosen), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rw [SRWAState.equivProd]
instance instFintypeSRWAState (n : ℕ) : Fintype (SRWAState n) :=
  Fintype.ofEquiv _ (SRWAState.equivProd n).symm
instance instInhabitedSRWAState (n : ℕ) : Inhabited (SRWAState n) := ⟨⟨fun _ ↦ false, none⟩⟩
instance instMeasurableSpaceSRWAState (n : ℕ) : MeasurableSpace (SRWAState n) := ⊤
instance instMeasurableSingletonClassSRWAState (n : ℕ) :
    MeasurableSingletonClass (SRWAState n) := ⟨fun _ ↦ trivial⟩

/-- Uniform `PMF` over a nonempty finite set `S : Finset α`. -/
def uniformFinsetPMF {α : Type*} (S : Finset α) (hS : S.Nonempty) : PMF α :=
  PMF.ofFinset ((S : Set α).indicator fun _ ↦ (S.card : ℝ≥0∞)⁻¹) S
    (by rw [Finset.sum_congr rfl fun _ hx ↦ Set.indicator_of_mem hx _, Finset.sum_const,
        nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
          (ENNReal.natCast_ne_top _)])
    (fun _ hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _)
lemma uniformFinsetPMF_def {α : Type*} (S : Finset α) (hS : S.Nonempty) :
    uniformFinsetPMF S hS = PMF.ofFinset ((S : Set α).indicator fun _ ↦ (S.card : ℝ≥0∞)⁻¹) S
      (by rw [Finset.sum_congr rfl fun _ hx ↦ Set.indicator_of_mem hx _, Finset.sum_const,
          nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
            (ENNReal.natCast_ne_top _)])
      (fun _ hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _) := by
  rw [uniformFinsetPMF]
@[simp] lemma uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : S.Nonempty) (x : α) :
    uniformFinsetPMF S hS x = if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformFinsetPMF_def, PMF.ofFinset_apply]; by_cases hx : x ∈ S <;> simp [hx]
lemma uniformFinsetPMF_support {α : Type*} (S : Finset α) (hS : S.Nonempty) :
    (uniformFinsetPMF S hS).support = (S : Set α) := by
  classical ext x; simp [PMF.mem_support_iff]

/-- Uniform `PMF` over a nonempty finite type `α`. -/
def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)])
lemma uniformFintypePMF_def (α : Type*) [Fintype α] [Nonempty α] :
    uniformFintypePMF α = PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹)
      (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]) := by rw [uniformFintypePMF]
@[simp] lemma uniformFintypePMF_apply (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    uniformFintypePMF α x = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformFintypePMF_def, PMF.ofFintype_apply]

lemma satisfiableCNF_of_logicallyEquivCNF {n : ℕ} {F G : CNFFormula n}
    (heq : LogicallyEquivCNF F G) (hF : SatisfiableCNF F) : SatisfiableCNF G := by
  rcases (satisfiableCNF_iff F).mp hF with ⟨α, hα⟩
  exact (satisfiableCNF_iff G).mpr ⟨α, ((logicallyEquivCNF_iff F G).mp heq α).symm.trans hα⟩
lemma satisfiableCNF_union_of_entailsSet {n : ℕ} {F L : CNFFormula n}
    (hF : SatisfiableCNF F) (hL : EntailsSet F L) : SatisfiableCNF (F ∪ L) :=
  satisfiableCNF_of_logicallyEquivCNF (logicallyEquivCNF_union_of_entailsSet hL) hF

end StateAndUniform

section MarkovModel

variable {n : ℕ}

/-- Every clause falsified under a satisfiable CNF formula is nonempty. -/
lemma clauseNonempty_of_mem_unsatClauses {G : CNFFormula n} (hG : SatisfiableCNF G)
    {β : Fin n → Bool} {K : Clause n} (hK : K ∈ unsatClauses G β) : K.Nonempty := by
  rcases (satisfiableCNF_iff G).mp hG with ⟨α, hα⟩
  have hKα := evalCNF_eq_true_iff.mp hα K (mem_unsatClauses_iff.mp hK).1
  rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [evalClause_empty] at hKα

/-- One-step transition `PMF` of `SRWA` on a satisfiable formula `G`. -/
def srwaStepPMF (G : CNFFormula n) (hG : SatisfiableCNF G) (s : SRWAState n) :
    PMF (SRWAState n) :=
  if hsat : evalCNF G s.assign = true then PMF.pure ⟨s.assign, none⟩
  else let U := unsatClauses G s.assign
    have hU : U.Nonempty :=
      (evalCNF_eq_false_iff_unsatClauses_nonempty G s.assign).mp (Bool.eq_false_iff.mpr hsat)
    (uniformFinsetPMF U hU).bind fun K ↦ if hK : K ∈ U then
      (uniformFinsetPMF K (clauseNonempty_of_mem_unsatClauses hG hK)).map
        fun u ↦ ⟨flipVar s.assign u.var, some K⟩ else PMF.pure ⟨s.assign, none⟩
lemma srwaStepPMF_def (G : CNFFormula n) (hG : SatisfiableCNF G) (s : SRWAState n) :
    srwaStepPMF G hG s = if hsat : evalCNF G s.assign = true then PMF.pure ⟨s.assign, none⟩
      else let U := unsatClauses G s.assign
        have hU : U.Nonempty :=
          (evalCNF_eq_false_iff_unsatClauses_nonempty G s.assign).mp (Bool.eq_false_iff.mpr hsat)
        (uniformFinsetPMF U hU).bind fun K ↦ if hK : K ∈ U then
          (uniformFinsetPMF K (clauseNonempty_of_mem_unsatClauses hG hK)).map
            fun u ↦ ⟨flipVar s.assign u.var, some K⟩ else PMF.pure ⟨s.assign, none⟩ := by
  rw [srwaStepPMF]
lemma srwaStepPMF_of_evalCNF_true {G : CNFFormula n} (hG : SatisfiableCNF G) {s : SRWAState n}
    (hsat : evalCNF G s.assign = true) : srwaStepPMF G hG s = PMF.pure ⟨s.assign, none⟩ := by
  rw [srwaStepPMF_def]; split_ifs; rfl
lemma srwaStepPMF_of_evalCNF_false {G : CNFFormula n} (hG : SatisfiableCNF G) {s : SRWAState n}
    (hunsat : evalCNF G s.assign = false) : srwaStepPMF G hG s =
      (uniformFinsetPMF (unsatClauses G s.assign)
        ((evalCNF_eq_false_iff_unsatClauses_nonempty G s.assign).mp hunsat)).bind fun K ↦
        if hK : K ∈ unsatClauses G s.assign then
          (uniformFinsetPMF K (clauseNonempty_of_mem_unsatClauses hG hK)).map
            fun u ↦ ⟨flipVar s.assign u.var, some K⟩ else PMF.pure ⟨s.assign, none⟩ := by
  rw [srwaStepPMF_def]; split_ifs with h <;> [simp [h] at hunsat; rfl]
lemma srwaStepPMF_congr_assign (G : CNFFormula n) (hG : SatisfiableCNF G)
    {s₁ s₂ : SRWAState n} (h : s₁.assign = s₂.assign) :
    srwaStepPMF G hG s₁ = srwaStepPMF G hG s₂ := by rw [srwaStepPMF_def, srwaStepPMF_def, h]
lemma srwaStepPMF_apply_of_evalCNF_true {G : CNFFormula n} (hG : SatisfiableCNF G)
    {s s' : SRWAState n} (hsat : evalCNF G s.assign = true) :
    srwaStepPMF G hG s s' = if s' = ⟨s.assign, none⟩ then 1 else 0 := by
  rw [srwaStepPMF_of_evalCNF_true hG hsat, PMF.pure_apply]; split_ifs <;> rfl
lemma srwaStepPMF_apply_none_of_evalCNF_false {G : CNFFormula n} (hG : SatisfiableCNF G)
    {s : SRWAState n} (hunsat : evalCNF G s.assign = false) (β : Fin n → Bool) :
    srwaStepPMF G hG s ⟨β, none⟩ = 0 := by
  rw [srwaStepPMF_of_evalCNF_false hG hunsat, PMF.bind_apply, tsum_eq_zero_iff]; intro K
  split_ifs with hK
  · rw [PMF.map_apply]; exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun _ ↦ by simp))
  · simp [hK]

lemma lintegral_srwaStepPMF_of_evalCNF_false {G : CNFFormula n} (hG : SatisfiableCNF G)
    {s : SRWAState n} (hunsat : evalCNF G s.assign = false) (f : SRWAState n → ℝ≥0∞) :
    ∫⁻ s', f s' ∂(srwaStepPMF G hG s).toMeasure = ((unsatClauses G s.assign).card : ℝ≥0∞)⁻¹ *
      ∑ K ∈ unsatClauses G s.assign, (K.card : ℝ≥0∞)⁻¹ *
        ∑ u ∈ K, f ⟨flipVar s.assign u.var, some K⟩ := by
  rw [srwaStepPMF_of_evalCNF_false hG hunsat, PMF.toMeasure_bind,
    Measure.lintegral_bind (Kernel.ofPMF _).aemeasurable measurable_from_top.aemeasurable,
    lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Kernel.ofPMF_apply]
  rw [tsum_eq_sum (s := unsatClauses G s.assign) (fun K hK ↦ by simp [hK]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hdite : (if hK' : K ∈ unsatClauses G s.assign then
        (uniformFinsetPMF K (clauseNonempty_of_mem_unsatClauses hG hK')).map
          fun u ↦ (⟨flipVar s.assign u.var, some K⟩ : SRWAState n)
      else PMF.pure (⟨s.assign, none⟩ : SRWAState n)) =
      (uniformFinsetPMF K (clauseNonempty_of_mem_unsatClauses hG hK)).map
        fun u ↦ (⟨flipVar s.assign u.var, some K⟩ : SRWAState n) := by split_ifs <;> simp_all
  let _ : MeasurableSpace (Literal n) := ⊤
  let _ : MeasurableSingletonClass (Literal n) := ⟨fun _ ↦ trivial⟩
  rw [uniformFinsetPMF_apply, ite_eq_left_iff.mpr fun nh ↦ (nh hK).elim, hdite,
    ← PMF.toMeasure_map _ _ measurable_from_top,
    lintegral_map measurable_from_top measurable_from_top, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformFinsetPMF_apply]
  rw [tsum_eq_sum (s := K) (fun u hu ↦ by simp [hu]), mul_comm]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u hu ↦ by
    rw [ite_eq_left_iff.mpr fun nh ↦ (nh hu).elim, mul_comm]

private lemma eq_of_mem_unsatClauses_var_eq {G : CNFFormula n} {β : Fin n → Bool} {K : Clause n}
    (hK : K ∈ unsatClauses G β) {u₁ u₂ : Literal n} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (hvar : u₁.var = u₂.var) : u₁ = u₂ := by
  have hKf := (mem_unsatClauses_iff.mp hK).2
  have h1 := (Literal.eval_eq_false_iff u₁ β).mp (evalClause_eq_false_iff.mp hKf u₁ hu₁)
  have h2 := (Literal.eval_eq_false_iff u₂ β).mp (evalClause_eq_false_iff.mp hKf u₂ hu₂)
  refine Literal.ext hvar ?_
  cases hb : β u₁.var <;> cases hp1 : u₁.polarity <;> cases hp2 : u₂.polarity <;> simp_all

/-- Markov transition kernel of `SRWA` on a satisfiable CNF formula `G`. -/
def srwaKernel (G : CNFFormula n) (hG : SatisfiableCNF G) : Kernel (SRWAState n) (SRWAState n) :=
  Kernel.ofPMF (srwaStepPMF G hG)
lemma srwaKernel_def (G : CNFFormula n) (hG : SatisfiableCNF G) :
    srwaKernel G hG = Kernel.ofPMF (srwaStepPMF G hG) := by rw [srwaKernel]
@[simp] lemma srwaKernel_apply (G : CNFFormula n) (hG : SatisfiableCNF G) (s : SRWAState n) :
    srwaKernel G hG s = (srwaStepPMF G hG s).toMeasure := by
  rw [srwaKernel_def, Kernel.ofPMF_apply]
lemma srwaKernel_apply_singleton (G : CNFFormula n) (hG : SatisfiableCNF G)
    (s s' : SRWAState n) : srwaKernel G hG s {s'} = srwaStepPMF G hG s s' := by
  rw [srwaKernel_def, Kernel.ofPMF_apply_singleton]
lemma srwaKernel_congr_assign (G : CNFFormula n) (hG : SatisfiableCNF G)
    {s₁ s₂ : SRWAState n} (h : s₁.assign = s₂.assign) :
    srwaKernel G hG s₁ = srwaKernel G hG s₂ := by
  rw [srwaKernel_apply, srwaKernel_apply, srwaStepPMF_congr_assign G hG h]
instance instIsMarkovKernelSrwaKernel (G : CNFFormula n) (hG : SatisfiableCNF G) :
    IsMarkovKernel (srwaKernel G hG) := by rw [srwaKernel_def]; infer_instance

/-- One-step probability of selecting a clause from `L` in `F ∪ L` when `Disjoint F L`. -/
lemma srwaKernel_chosen_mem_union {F L : CNFFormula n} (hFL : SatisfiableCNF (F ∪ L))
    (hdisj : Disjoint F L) {s : SRWAState n} (hunsat : evalCNF (F ∪ L) s.assign = false) :
    srwaKernel (F ∪ L) hFL s {s' | ∃ K ∈ L, s'.chosen = some K} =
      ((unsatClauses L s.assign).card : ℝ≥0∞) /
        ((unsatClauses (F ∪ L) s.assign).card : ℝ≥0∞) := by
  let S : Set (SRWAState n) := {s' | ∃ K ∈ L, s'.chosen = some K}
  rw [srwaKernel_apply, ← setLIntegral_one, ← lintegral_indicator (MeasurableSet.of_discrete),
    lintegral_srwaStepPMF_of_evalCNF_false hFL hunsat (S.indicator fun _ ↦ 1)]
  have hKterm : ∀ K ∈ unsatClauses (F ∪ L) s.assign, (K.card : ℝ≥0∞)⁻¹ *
      ∑ u ∈ K, (S.indicator fun _ ↦ (1 : ℝ≥0∞)) ⟨flipVar s.assign u.var, some K⟩ =
        if K ∈ L then 1 else 0 := fun K hK ↦ by
    by_cases hKL : K ∈ L
    · simp [S, hKL, ENNReal.inv_mul_cancel
        (Nat.cast_ne_zero.mpr (clauseNonempty_of_mem_unsatClauses hFL hK).card_ne_zero)
        (ENNReal.natCast_ne_top _)]
    · simp [S, hKL]
  have hfilt : (unsatClauses (F ∪ L) s.assign).filter (· ∈ L) = unsatClauses L s.assign := by
    rw [(unsatClauses_union_of_disjoint hdisj s.assign).2]
    ext K; simp only [Finset.mem_filter, Finset.mem_union, mem_unsatClauses_iff]
    exact ⟨fun ⟨h, hKL⟩ ↦ h.elim (fun hF ↦ (Finset.disjoint_left.mp hdisj hF.1 hKL).elim) id,
      fun h ↦ ⟨Or.inr h, h.1⟩⟩
  rw [Finset.sum_congr rfl hKterm, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
    mul_one, mul_comm, ENNReal.div_eq_inv_mul, mul_comm]

/-- One-step probability of NOT selecting a clause from `L` in `F ∪ L` when `Disjoint F L`. -/
lemma srwaKernel_chosen_notMem_union {F L : CNFFormula n} (hFL : SatisfiableCNF (F ∪ L))
    (hdisj : Disjoint F L) {s : SRWAState n} (hunsat : evalCNF (F ∪ L) s.assign = false) :
    srwaKernel (F ∪ L) hFL s {s' | ¬ ∃ K ∈ L, s'.chosen = some K} =
      ((unsatClauses F s.assign).card : ℝ≥0∞) /
        ((unsatClauses (F ∪ L) s.assign).card : ℝ≥0∞) := by
  change srwaKernel (F ∪ L) hFL s ({s' : SRWAState n | ∃ K ∈ L, s'.chosen = some K}ᶜ) = _
  rw [prob_compl_eq_one_sub .of_discrete, srwaKernel_chosen_mem_union hFL hdisj hunsat]
  have hne : (unsatClauses (F ∪ L) s.assign).card ≠ 0 :=
    ((evalCNF_eq_false_iff_unsatClauses_nonempty (F ∪ L) s.assign).mp hunsat).card_ne_zero
  have hsum : (1 : ℝ≥0∞) =
      ((unsatClauses F s.assign).card : ℝ≥0∞) / ((unsatClauses (F ∪ L) s.assign).card : ℝ≥0∞) +
      ((unsatClauses L s.assign).card : ℝ≥0∞) /
        ((unsatClauses (F ∪ L) s.assign).card : ℝ≥0∞) := by
    rw [← ENNReal.add_div, ← Nat.cast_add, ← card_unsatClauses_union_of_disjoint hdisj s.assign]
    exact (ENNReal.div_self (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _)).symm
  exact ENNReal.sub_eq_of_eq_add
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hne)) hsum

/-- One-step probability of selecting a clause from `L` and flipping `x` in `F ∪ L`. -/
lemma srwaKernel_chosen_mem_and_flip {F L : CNFFormula n} (hFL : SatisfiableCNF (F ∪ L))
    {s : SRWAState n} (hunsat : evalCNF (F ∪ L) s.assign = false) (x : Fin n) :
    srwaKernel (F ∪ L) hFL s
        {s' | (∃ K ∈ L, s'.chosen = some K) ∧ s'.assign = flipVar s.assign x} =
      ((unsatClauses (F ∪ L) s.assign).card : ℝ≥0∞)⁻¹ *
        ∑ K ∈ unsatClausesWithVar L s.assign x, (K.card : ℝ≥0∞)⁻¹ := by
  let S : Set (SRWAState n) :=
    {s' | (∃ K ∈ L, s'.chosen = some K) ∧ s'.assign = flipVar s.assign x}
  rw [srwaKernel_apply, ← setLIntegral_one, ← lintegral_indicator (MeasurableSet.of_discrete),
    lintegral_srwaStepPMF_of_evalCNF_false hFL hunsat (S.indicator fun _ ↦ 1)]; congr 1
  have hKterm : ∀ K ∈ unsatClauses (F ∪ L) s.assign, (K.card : ℝ≥0∞)⁻¹ *
      ∑ u ∈ K, (S.indicator fun _ ↦ (1 : ℝ≥0∞)) ⟨flipVar s.assign u.var, some K⟩ =
        if K ∈ unsatClausesWithVar L s.assign x then (K.card : ℝ≥0∞)⁻¹ else 0 := fun K hK ↦ by
    by_cases hKW : K ∈ unsatClausesWithVar L s.assign x
    · rcases mem_unsatClausesWithVar_iff.mp hKW with ⟨hKL, _, hxK⟩
      rcases mem_clauseVars_iff.mp hxK with ⟨u₀, hu₀, hu₀x⟩
      have hsum1 : (∑ u ∈ K, (S.indicator fun _ ↦ (1 : ℝ≥0∞))
          ⟨flipVar s.assign u.var, some K⟩) = 1 := by
        rw [Finset.sum_eq_single u₀ _ (fun hno ↦ (hno hu₀).elim)]
        · exact Set.indicator_of_mem (show (⟨flipVar s.assign u₀.var, some K⟩ : SRWAState n) ∈ S
            from ⟨⟨K, hKL, rfl⟩, hu₀x ▸ rfl⟩) _
        · intro u hu hne; rw [Set.indicator_of_notMem]; intro ⟨_, hfl⟩
          exact hne (eq_of_mem_unsatClauses_var_eq hK hu hu₀
            ((eq_of_flipVar_eq hfl).trans hu₀x.symm))
      rw [ite_eq_left_iff.mpr fun nh ↦ (nh hKW).elim, hsum1, mul_one]
    · have hout : ∀ u ∈ K, (S.indicator fun _ ↦ (1 : ℝ≥0∞))
          ⟨flipVar s.assign u.var, some K⟩ = 0 := fun u hu ↦ by
        rw [Set.indicator_of_notMem]; rintro ⟨⟨_, hK', heq⟩, hfl⟩
        exact hKW (mem_unsatClausesWithVar_iff.mpr ⟨(Option.some.inj heq) ▸ hK',
          (mem_unsatClauses_iff.mp hK).2, mem_clauseVars_iff.mpr ⟨u, hu, eq_of_flipVar_eq hfl⟩⟩)
      rw [ite_eq_right_iff.mpr fun hh ↦ (hKW hh).elim, Finset.sum_congr rfl hout,
        Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_congr rfl hKterm, ← Finset.sum_filter]; congr 1; ext K
  simp only [Finset.mem_filter, mem_unsatClauses_iff, mem_unsatClausesWithVar_iff,
    Finset.mem_union]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Or.inr h.1, h.2.1⟩, h⟩⟩

/-- Dirac initial law starting SRWA at assignment `α` with `chosen = none`. -/
def srwaInitLaw (α : Fin n → Bool) : Measure (SRWAState n) := Measure.dirac ⟨α, none⟩
lemma srwaInitLaw_def (α : Fin n → Bool) : srwaInitLaw α = Measure.dirac ⟨α, none⟩ := by
  rw [srwaInitLaw]
instance instIsProbabilityMeasureSrwaInitLaw (α : Fin n → Bool) :
    IsProbabilityMeasure (srwaInitLaw α) := by rw [srwaInitLaw_def]; infer_instance

/-- Uniform initial law starting SRWA at a uniformly random assignment with `chosen = none`. -/
def srwaUniformInitLaw (n : ℕ) : Measure (SRWAState n) :=
  (uniformFintypePMF (Fin n → Bool)).toMeasure.map fun α ↦ ⟨α, none⟩
lemma srwaUniformInitLaw_def (n : ℕ) : srwaUniformInitLaw n =
    (uniformFintypePMF (Fin n → Bool)).toMeasure.map fun α ↦ ⟨α, none⟩ := by
  rw [srwaUniformInitLaw]
instance instIsProbabilityMeasureSrwaUniformInitLaw (n : ℕ) :
    IsProbabilityMeasure (srwaUniformInitLaw n) := by
  rw [srwaUniformInitLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance
lemma srwaUniformInitLaw_apply_singleton (s : SRWAState n) :
    srwaUniformInitLaw n {s} = if s.chosen = none then (2 ^ n : ℝ≥0∞)⁻¹ else 0 := by
  rw [srwaUniformInitLaw_def, Measure.map_apply (measurable_of_countable _) .of_discrete]
  rcases s with ⟨α, _ | K⟩
  · rw [show (fun γ : Fin n → Bool ↦ (⟨γ, none⟩ : SRWAState n)) ⁻¹' {⟨α, none⟩} = {α} by
        ext; simp [SRWAState.ext_iff],
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton α), uniformFintypePMF_apply]
    simp
  · rw [show (fun γ : Fin n → Bool ↦ (⟨γ, none⟩ : SRWAState n)) ⁻¹' {⟨α, some K⟩} = ∅ by
        ext; simp [SRWAState.ext_iff], measure_empty]; simp

/-- Path law of SRWA started deterministically from initial assignment `α`. -/
def srwaPathLaw (G : CNFFormula n) (hG : SatisfiableCNF G) (α : Fin n → Bool) :
    Measure (ℕ → SRWAState n) :=
  TauCeti.Probability.markovChainLaw (srwaInitLaw α) (srwaKernel G hG)
lemma srwaPathLaw_def (G : CNFFormula n) (hG : SatisfiableCNF G) (α : Fin n → Bool) :
    srwaPathLaw G hG α =
      TauCeti.Probability.markovChainLaw (srwaInitLaw α) (srwaKernel G hG) := by
  rw [srwaPathLaw]
instance instIsProbabilityMeasureSrwaPathLaw (G : CNFFormula n) (hG : SatisfiableCNF G)
    (α : Fin n → Bool) : IsProbabilityMeasure (srwaPathLaw G hG α) := by
  rw [srwaPathLaw_def]; infer_instance

/-- Path law of SRWA started from a uniformly random initial assignment. -/
def srwaUniformPathLaw (G : CNFFormula n) (hG : SatisfiableCNF G) : Measure (ℕ → SRWAState n) :=
  TauCeti.Probability.markovChainLaw (srwaUniformInitLaw n) (srwaKernel G hG)
lemma srwaUniformPathLaw_def (G : CNFFormula n) (hG : SatisfiableCNF G) :
    srwaUniformPathLaw G hG =
      TauCeti.Probability.markovChainLaw (srwaUniformInitLaw n) (srwaKernel G hG) := by
  rw [srwaUniformPathLaw]
instance instIsProbabilityMeasureSrwaUniformPathLaw (G : CNFFormula n)
    (hG : SatisfiableCNF G) : IsProbabilityMeasure (srwaUniformPathLaw G hG) := by
  rw [srwaUniformPathLaw_def]; infer_instance

end MarkovModel

end Papers.arxiv_2210_13159
