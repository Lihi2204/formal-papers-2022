module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yuan, Shaojie Tang, "Worst-Case
   Adaptive Submodular Cover", arXiv:2210.13694, https://arxiv.org/abs/2210.13694. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13694.Maximization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Applications and Non-Degenerate Intended-Domain Witnesses

This module formalizes the paper's motivating applications and verifies joint non-vacuity of all
main theorem hypotheses on genuinely stochastic, non-degenerate instances of Jing Yuan and
Shaojie Tang, *Worst-Case Adaptive Submodular Cover* (`arXiv:2210.13694`):

* **Deterministic Submodular Special Case (`main.tex:386, 514`)**: `deterministicUtility_properties`
  embeds any monotone submodular set function `g : Finset E → ℝ`
  (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`) as a worst-case monotone, worst-case
  submodular, and minimal dependent stochastic utility.
* **Pool-Based Active Learning / Medical Diagnosis (`main.tex:107, 111, 113, 218`)**:
  `activeLearningUtility_properties` proves unconditionally that the number of fake hypotheses
  ruled out by a set of tests is nonnegative, worst-case monotone, worst-case submodular, and
  minimal dependent for every hypothesis matrix and positive prior.
* **Joint Non-Vacuity Witness**: `medicalDiagnosis_joint_witness` instantiates all hypotheses
  of Lemma 1 (`lem:aaa`), Lemma 3 (`lem:museum`), Theorem 1 (`thm:2`), Theorem 2 (`thm:21`),
  repaired Theorem 3 (`thm:2-1`), Corollary 1 (`cor:2`), and Theorem 4 (`thm:22`) simultaneously
  on a genuinely stochastic 3-test, 3-disease medical diagnosis instance with non-uniform positive
  probabilities `(1/2, 1/4, 1/4)`.
-/

public section

namespace Papers.arxiv_2210_13694

/-! ## Deterministic Submodular Special Case (`main.tex:386, 514`) -/

section DeterministicEmbedding

variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]

/-- Lift a deterministic set function `g : Finset E → ℝ` to a state-independent stochastic utility
`f(S, ϕ) = g(S)`. -/
@[expose] def deterministicUtility (g : Finset E → ℝ) (S : Finset E) (_ : E → O) : ℝ :=
  g S

/-- Every monotone submodular set function `g : Finset E → ℝ` (in the sense of
`Cslib.Algorithms.Lean.Submodular.IsSubmodular`) yields a worst-case monotone, worst-case
submodular, and minimal dependent utility under any prior `p` (`main.tex:386, 514`). -/
theorem deterministicUtility_properties (p : PMF (E → O)) {g : Finset E → ℝ}
    (hmono : Monotone g) (hsub : Cslib.Algorithms.Lean.Submodular.IsSubmodular g) :
    WorstCaseMonotone p (deterministicUtility g) ∧
      WorstCaseSubmodular p (deterministicUtility g) ∧
      MinimalDependent p (deterministicUtility g) := by
  have hcond : ∀ ψ : PartialRealization E O, Realizable p ψ →
      condExpectedUtility p (deterministicUtility g) ψ = g ψ.dom := fun ψ hreal ↦
    condExpectedUtility_eq_const hreal fun _ _ _ ↦ rfl
  have hmarg : ∀ ψ : PartialRealization E O, Realizable p ψ → ∀ e : E,
      worstCaseMarginal p (deterministicUtility g) e ψ =
        Cslib.Algorithms.Lean.Submodular.marginalGain g ψ.dom e := by
    intro ψ hreal e
    obtain ⟨o, ho, hEq⟩ := exists_eq_worstCaseMarginal (f := deterministicUtility g) (e := e) hreal
    have hreal_ins := realizable_insert_of_mem_possibleStates ho
    rw [hEq, hcond _ hreal_ins, hcond _ hreal, PartialRealization.dom_insert]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [worstCaseMonotone_iff]
    intro ψ hreal e _
    rw [hmarg ψ hreal e]
    exact Cslib.Algorithms.Lean.Submodular.marginalGain_nonneg_of_monotone hmono ψ.dom e
  · rw [worstCaseSubmodular_iff]
    intro ψ ψ' hle hreal' e he'
    rw [hmarg ψ' hreal' e, hmarg ψ (hreal'.mono hle) e]
    exact hsub.marginalGain_le e (PartialRealization.dom_mono hle) he'
  · rw [minimalDependent_iff]
    intro ψ hreal ϕ _ _
    exact hcond ψ hreal

end DeterministicEmbedding

/-! ## Pool-Based Active Learning / Medical Diagnosis (`main.tex:107, 111, 113`) -/

section ActiveLearning

/-- The version space of hypotheses `h : H` consistent with the observed outcomes of tests `S`
under realization `ϕ`. -/
def versionSpace {E O H : Type*} [DecidableEq O] [Fintype H]
    (testOutcome : H → E → O) (S : Finset E) (ϕ : E → O) : Finset H :=
  Finset.univ.filter fun h ↦ ∀ e ∈ S, testOutcome h e = ϕ e

/-- The pool-based active learning / medical diagnosis utility (`main.tex:107`): the number of
fake hypotheses ruled out by performing tests `S` and observing `ϕ|_S`. -/
def activeLearningUtility {E O H : Type*} [DecidableEq O] [Fintype H]
    (testOutcome : H → E → O) (S : Finset E) (ϕ : E → O) : ℝ :=
  (Fintype.card H : ℝ) - ((versionSpace testOutcome S ϕ).card : ℝ)

/-- Version space of a partial realization `ψ`: hypotheses consistent with `ψ`. -/
def partialVersionSpace {E O H : Type*} [Fintype E] [DecidableEq O] [Fintype H]
    (testOutcome : H → E → O) (ψ : PartialRealization E O) : Finset H :=
  Finset.univ.filter fun h ↦ ∀ e ∈ ψ.dom, ψ.toFun e = some (testOutcome h e)

private theorem mem_partialVersionSpace {E O H : Type*} [Fintype E] [DecidableEq O] [Fintype H]
    {testOutcome : H → E → O} {ψ : PartialRealization E O} {h : H} :
    h ∈ partialVersionSpace testOutcome ψ ↔ ψ.Consistent (testOutcome h) := by
  simp only [partialVersionSpace, Finset.mem_filter, Finset.mem_univ, true_and,
    PartialRealization.consistent_iff_dom]

private theorem versionSpace_eq_partialVersionSpace {E O H : Type*}
    [Fintype E] [DecidableEq O] [Fintype H]
    (testOutcome : H → E → O)
    {ψ : PartialRealization E O} {ϕ : E → O} (hcons : ψ.Consistent ϕ) :
    versionSpace testOutcome ψ.dom ϕ = partialVersionSpace testOutcome ψ := by
  ext h
  rw [mem_partialVersionSpace]
  simp only [versionSpace, Finset.mem_filter, Finset.mem_univ, true_and,
    PartialRealization.consistent_iff_dom]
  constructor
  · intro hag e he
    rw [PartialRealization.consistent_iff_dom.mp hcons e he, hag e he]
  · intro hcons_h e he
    have h1 := hcons_h e he
    have h2 := PartialRealization.consistent_iff_dom.mp hcons e he
    rw [h2] at h1
    exact (Option.some.inj h1).symm

/-- **Pool-Based Active Learning (`main.tex:107, 111, 113`)**: whenever the positive-probability
realizations `U⁺ = p.support` coincide with the set of hypothesis realizations
`{testOutcome h | h : H}`, the ruled-out-hypotheses utility `activeLearningUtility testOutcome` is
nonnegative, minimal dependent, worst-case monotone, and worst-case submodular with respect to
`p`. -/
theorem activeLearningUtility_properties {E O H : Type*}
    [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O] [Fintype H]
    (testOutcome : H → E → O) (p : PMF (E → O))
    (hsupp : ∀ ϕ : E → O, ϕ ∈ p.support ↔ ∃ h : H, testOutcome h = ϕ) :
    (∀ S, ∀ ϕ ∈ p.support, 0 ≤ activeLearningUtility testOutcome S ϕ) ∧
    MinimalDependent p (activeLearningUtility testOutcome) ∧
    WorstCaseMonotone p (activeLearningUtility testOutcome) ∧
    WorstCaseSubmodular p (activeLearningUtility testOutcome) := by
  have hnonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ activeLearningUtility testOutcome S ϕ := by
    intro S ϕ _
    unfold activeLearningUtility
    have hcard : (versionSpace testOutcome S ϕ).card ≤ Fintype.card H :=
      Finset.card_le_univ _
    have hcast : ((versionSpace testOutcome S ϕ).card : ℝ) ≤ (Fintype.card H : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hmd : MinimalDependent p (activeLearningUtility testOutcome) := by
    rw [minimalDependent_iff_eq_on_agree]
    intro S ϕ₁ _ ϕ₂ _ hagree
    unfold activeLearningUtility versionSpace
    congr 3
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro hh e he
    · rw [← hagree e he]; exact hh e he
    · rw [hagree e he]; exact hh e he
  have hcond_eq : ∀ ψ : PartialRealization E O, Realizable p ψ →
      condExpectedUtility p (activeLearningUtility testOutcome) ψ =
        (Fintype.card H : ℝ) - ((partialVersionSpace testOutcome ψ).card : ℝ) := by
    intro ψ hreal
    obtain ⟨ϕ, hϕ, hcons⟩ := realizable_iff.mp hreal
    rw [hmd.apply hreal hϕ hcons, activeLearningUtility,
      versionSpace_eq_partialVersionSpace testOutcome hcons]
  have hdiff_eq : ∀ ψ : PartialRealization E O, Realizable p ψ →
      ∀ e : E, e ∉ ψ.dom → ∀ o ∈ possibleStates p e ψ,
        condExpectedUtility p (activeLearningUtility testOutcome) (ψ.insert e o) -
          condExpectedUtility p (activeLearningUtility testOutcome) ψ =
        (((partialVersionSpace testOutcome ψ).filter fun h ↦ testOutcome h e ≠ o).card : ℝ) := by
    intro ψ hreal e he o ho
    have hreal_ins := realizable_insert_of_mem_possibleStates ho
    rw [hcond_eq _ hreal_ins, hcond_eq _ hreal]
    have hpart : partialVersionSpace testOutcome (ψ.insert e o) =
        (partialVersionSpace testOutcome ψ).filter fun h ↦ testOutcome h e = o := by
      ext h
      rw [mem_partialVersionSpace, Finset.mem_filter, mem_partialVersionSpace,
        PartialRealization.consistent_insert_of_notMem_dom he]
    rw [hpart]
    have hadd :
        ((partialVersionSpace testOutcome ψ).filter fun h ↦ testOutcome h e = o).card +
          ((partialVersionSpace testOutcome ψ).filter fun h ↦ testOutcome h e ≠ o).card =
        (partialVersionSpace testOutcome ψ).card := by
      classical
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      congr 1
      ext h
      simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left, ne_eq, em, and_true]
    have hcast :
        (((partialVersionSpace testOutcome ψ).filter fun h ↦ testOutcome h e = o).card : ℝ) +
          (((partialVersionSpace testOutcome ψ).filter fun h ↦ testOutcome h e ≠ o).card : ℝ) =
        ((partialVersionSpace testOutcome ψ).card : ℝ) := by
      exact_mod_cast hadd
    linarith
  have hmono : WorstCaseMonotone p (activeLearningUtility testOutcome) := by
    rw [worstCaseMonotone_iff]
    intro ψ hreal e he
    rw [le_worstCaseMarginal_iff hreal]
    intro o ho
    rw [hdiff_eq ψ hreal e he o ho]
    exact Nat.cast_nonneg _
  have hsub : WorstCaseSubmodular p (activeLearningUtility testOutcome) := by
    rw [worstCaseSubmodular_iff]
    intro ψ ψ' hle hreal' e he'
    have hreal : Realizable p ψ := hreal'.mono hle
    have he : e ∉ ψ.dom := fun h ↦ he' (PartialRealization.dom_mono hle h)
    obtain ⟨o_star, ho_star, hmarg_eq⟩ :=
      exists_eq_worstCaseMarginal (f := activeLearningUtility testOutcome) (e := e) hreal
    rw [hmarg_eq, hdiff_eq ψ hreal e he o_star ho_star]
    have hV_sub : partialVersionSpace testOutcome ψ' ⊆ partialVersionSpace testOutcome ψ := by
      intro h hh
      rw [mem_partialVersionSpace] at hh ⊢
      exact hh.mono hle
    by_cases ho_star' : o_star ∈ possibleStates p e ψ'
    · have hle' := worstCaseMarginal_le (f := activeLearningUtility testOutcome) ho_star'
      rw [hdiff_eq ψ' hreal' e he' o_star ho_star'] at hle'
      have hfilt_sub :
          ((partialVersionSpace testOutcome ψ').filter fun h ↦ testOutcome h e ≠ o_star) ⊆
          ((partialVersionSpace testOutcome ψ).filter fun h ↦ testOutcome h e ≠ o_star) :=
        Finset.filter_subset_filter _ hV_sub
      exact hle'.trans (Nat.cast_le.mpr (Finset.card_le_card hfilt_sub))
    · obtain ⟨o', ho'⟩ := possibleStates_nonempty (e := e) hreal'
      have hle' := worstCaseMarginal_le (f := activeLearningUtility testOutcome) ho'
      rw [hdiff_eq ψ' hreal' e he' o' ho'] at hle'
      have hsub_all :
          ((partialVersionSpace testOutcome ψ').filter fun h ↦ testOutcome h e ≠ o') ⊆
          ((partialVersionSpace testOutcome ψ).filter fun h ↦ testOutcome h e ≠ o_star) := by
        intro h hh
        have hmem' : h ∈ partialVersionSpace testOutcome ψ' := (Finset.mem_filter.mp hh).1
        refine Finset.mem_filter.mpr ⟨hV_sub hmem', fun hEq ↦ ho_star' ?_⟩
        refine mem_possibleStates_iff.mpr ⟨testOutcome h, (hsupp _).mpr ⟨h, rfl⟩, ?_, hEq⟩
        exact mem_partialVersionSpace.mp hmem'
      exact hle'.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_all))
  exact ⟨hnonneg, hmd, hmono, hsub⟩

end ActiveLearning

/-! ## Concrete Non-Degenerate Stochastic Witness (Medical Diagnosis) -/

section JointWitness

/-- Outcome matrix for 3 medical tests (`Fin 3`) and 3 diseases (`Fin 3`):
* Disease 0: `(true, true, false)`
* Disease 1: `(true, false, true)`
* Disease 2: `(false, false, false)` -/
def diagOutcome : Fin 3 → Fin 3 → Bool
  | 0 => ![true, true, false]
  | 1 => ![true, false, true]
  | 2 => ![false, false, false]

/-- Non-uniform prior over the 3 disease realizations with positive probabilities
`(1/2, 1/4, 1/4)`. -/
noncomputable def diagPMF : PMF (Fin 3 → Bool) :=
  ⟨fun ϕ ↦ if ϕ = diagOutcome 0 then (1 / 2 : ENNReal)
    else if ϕ = diagOutcome 1 then (1 / 4 : ENNReal)
    else if ϕ = diagOutcome 2 then (1 / 4 : ENNReal)
    else 0, by
    have h01 : diagOutcome 0 ≠ diagOutcome 1 := by
      intro h; have := congrFun h 1; simp [diagOutcome] at this
    have h02 : diagOutcome 0 ≠ diagOutcome 2 := by
      intro h; have := congrFun h 0; simp [diagOutcome] at this
    have h12 : diagOutcome 1 ≠ diagOutcome 2 := by
      intro h; have := congrFun h 0; simp [diagOutcome] at this
    have hsum1 : HasSum (fun ϕ : Fin 3 → Bool ↦
        ((if ϕ = diagOutcome 0 then (1 / 2 : ENNReal) else 0) +
         (if ϕ = diagOutcome 1 then (1 / 4 : ENNReal) else 0)) +
         (if ϕ = diagOutcome 2 then (1 / 4 : ENNReal) else 0)) 1 := by
      have h := ((hasSum_ite_eq (diagOutcome 0) (1 / 2 : ENNReal)).add
        (hasSum_ite_eq (diagOutcome 1) (1 / 4 : ENNReal))).add
        (hasSum_ite_eq (diagOutcome 2) (1 / 4 : ENNReal))
      have h1 : ((1 / 2 : ENNReal) + 1 / 4) + 1 / 4 = 1 := by
        have hhalf : (1 / 4 : ENNReal) + 1 / 4 = 1 / 2 := by
          have hnum : (1 : ENNReal) + 1 = 2 * 1 := by norm_num
          have hden : (4 : ENNReal) = 2 * 2 := by norm_num
          rw [← ENNReal.add_div, hnum, hden,
            ENNReal.mul_div_mul_left 1 2 (by norm_num) (by norm_num)]
        rw [add_assoc, hhalf, ENNReal.add_halves]
      rwa [h1] at h
    refine hsum1.congr_fun fun ϕ ↦ ?_
    by_cases h0 : ϕ = diagOutcome 0
    · subst h0; simp only [↓reduceIte, h01, h02, add_zero]
    · by_cases h1 : ϕ = diagOutcome 1
      · subst h1; simp only [h0, ↓reduceIte, h12, zero_add, add_zero]
      · by_cases h2 : ϕ = diagOutcome 2
        · subst h2; simp only [h0, h1, ↓reduceIte, zero_add]
        · simp only [h0, h1, h2, ↓reduceIte, add_zero]⟩

/-- Test costs `c = ![2, 1, 1]` for the medical diagnosis witness. -/
def diagCost : Fin 3 → ℕ := ![2, 1, 1]

/-- **Joint Non-Vacuity Witness**: the genuinely stochastic 3-test, 3-disease medical diagnosis
instance `(diagPMF, activeLearningUtility diagOutcome, diagCost)` with goal `Q = 2`, gap `η = 1`,
and budget `B = 2` jointly satisfies all hypotheses of Lemma 1 (`lem:aaa`), Lemma 3 (`lem:museum`),
Theorem 1 (`thm:2`), Theorem 2 (`thm:21`), repaired Theorem 3 (`thm:2-1`), Corollary 1 (`cor:2`),
and Theorem 4 (`thm:22`) simultaneously, and yields concrete non-degenerate bounds for each. -/
theorem medicalDiagnosis_joint_witness :
    let f := activeLearningUtility diagOutcome
    (∀ S, ∀ ϕ ∈ diagPMF.support, 0 ≤ f S ϕ) ∧
    (∀ e : Fin 3, 0 < diagCost e ∧ diagCost e ≤ 2) ∧
    WorstCaseMonotone diagPMF f ∧
    WorstCaseSubmodular diagPMF f ∧
    MinimalDependent diagPMF f ∧
    (∀ ϕ ∈ diagPMF.support, f Finset.univ ϕ = 2) ∧
    (∀ S, ∀ ϕ ∈ diagPMF.support, (2 : ℝ) - 1 < f S ϕ → f S ϕ = 2) ∧
    0 < optimalCoverCost diagPMF f diagCost 2 ∧
    (worstCaseCost diagPMF diagCost (coverGreedyPolicy diagPMF f diagCost 2) : ℝ) ≤
      (Real.log (2 / 1) + 1) * (optimalCoverCost diagPMF f diagCost 2 : ℝ) ∧
    (1 - Real.exp (-(2 : ℝ) / (optimalCoverCost diagPMF f diagCost 2 : ℝ))) * 2 ≤
      levelTruncationUtility diagPMF f diagCost (coverGreedyPolicy diagPMF f diagCost 2) 2
        (diagOutcome 0) ∧
    worstCaseCost diagPMF diagCost (budgetMaxPolicy diagPMF f diagCost 2) ≤ 2 ∧
    ((1 - Real.exp (-1)) / 2) * optimalBudgetUtility diagPMF f diagCost 2 ≤
      worstCaseUtility diagPMF f (budgetMaxPolicy diagPMF f diagCost 2) := by
  have hsupp : ∀ ϕ : Fin 3 → Bool, ϕ ∈ diagPMF.support ↔ ∃ h : Fin 3, diagOutcome h = ϕ := by
    intro ϕ
    rw [PMF.mem_support_iff]
    change (if ϕ = diagOutcome 0 then (1 / 2 : ENNReal)
      else if ϕ = diagOutcome 1 then (1 / 4 : ENNReal)
      else if ϕ = diagOutcome 2 then (1 / 4 : ENNReal)
      else 0) ≠ 0 ↔ ∃ h : Fin 3, diagOutcome h = ϕ
    constructor
    · intro hne
      by_cases h0 : ϕ = diagOutcome 0
      · exact ⟨0, h0.symm⟩
      · by_cases h1 : ϕ = diagOutcome 1
        · exact ⟨1, h1.symm⟩
        · by_cases h2 : ϕ = diagOutcome 2
          · exact ⟨2, h2.symm⟩
          · simp [h0, h1, h2] at hne
    · rintro ⟨h, rfl⟩
      fin_cases h
      · simp
      · have h10 : diagOutcome 1 ≠ diagOutcome 0 := by
          intro heq; have := congrFun heq 1; simp [diagOutcome] at this
        simp [h10]
      · have h20 : diagOutcome 2 ≠ diagOutcome 0 := by
          intro heq; have := congrFun heq 0; simp [diagOutcome] at this
        have h21 : diagOutcome 2 ≠ diagOutcome 1 := by
          intro heq; have := congrFun heq 0; simp [diagOutcome] at this
        simp [h20, h21]
  obtain ⟨hnonneg, hmd, hmono, hsub⟩ := activeLearningUtility_properties diagOutcome diagPMF hsupp
  have hc_bounds : ∀ e : Fin 3, 0 < diagCost e ∧ diagCost e ≤ 2 := by
    intro e
    fin_cases e <;> simp [diagCost]
  have hc_pos : ∀ e : Fin 3, 0 < diagCost e := fun e ↦ (hc_bounds e).1
  have hc_le : ∀ e : Fin 3, diagCost e ≤ 2 := fun e ↦ (hc_bounds e).2
  have hgoal : ∀ ϕ ∈ diagPMF.support, activeLearningUtility diagOutcome Finset.univ ϕ = 2 := by
    intro ϕ hϕ
    obtain ⟨h, rfl⟩ := (hsupp ϕ).mp hϕ
    unfold activeLearningUtility
    have hcard : (versionSpace diagOutcome Finset.univ (diagOutcome h)).card = 1 := by
      fin_cases h <;> decide
    rw [hcard]
    norm_num
  have hgap : ∀ S, ∀ ϕ ∈ diagPMF.support,
      (2 : ℝ) - 1 < activeLearningUtility diagOutcome S ϕ →
        activeLearningUtility diagOutcome S ϕ = 2 := by
    intro S ϕ hϕ hgt
    obtain ⟨h, rfl⟩ := (hsupp ϕ).mp hϕ
    have hmem : h ∈ versionSpace diagOutcome S (diagOutcome h) := by
      simp [versionSpace]
    have hpos_card : 1 ≤ (versionSpace diagOutcome S (diagOutcome h)).card :=
      Finset.card_pos.mpr ⟨h, hmem⟩
    unfold activeLearningUtility at hgt ⊢
    have hlt2 : (versionSpace diagOutcome S (diagOutcome h)).card < 2 := by
      have hcard_cast : ((versionSpace diagOutcome S (diagOutcome h)).card : ℝ) < 2 := by
        have h3 : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
        linarith
      exact_mod_cast hcard_cast
    have hEq1 : (versionSpace diagOutcome S (diagOutcome h)).card = 1 := by omega
    rw [hEq1]
    norm_num
  have hopt_pos : 0 < optimalCoverCost diagPMF (activeLearningUtility diagOutcome) diagCost 2 := by
    obtain ⟨π, hπ_feas, hπ_cost⟩ := exists_optimalCoverPolicy (c := diagCost)
      (fun ϕ hϕ ↦ le_of_eq (hgoal ϕ hϕ).symm)
    rw [← hπ_cost]
    have h0_mem : diagOutcome 0 ∈ diagPMF.support := (hsupp _).mpr ⟨0, rfl⟩
    have hcov0 := (le_worstCaseUtility_iff.mp hπ_feas) (diagOutcome 0) h0_mem
    have hne : (π.selectedSet (diagOutcome 0)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hcov0
      have hzero : activeLearningUtility diagOutcome ∅ (diagOutcome 0) = 0 := by
        unfold activeLearningUtility
        have hcard : (versionSpace diagOutcome ∅ (diagOutcome 0)).card = 3 := by decide
        rw [hcard]
        norm_num
      linarith
    obtain ⟨e, he⟩ := hne
    have hle_sum : diagCost e ≤ ∑ x ∈ π.selectedSet (diagOutcome 0), diagCost x :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he
    have hle_wc := sum_cost_le_worstCaseCost (p := diagPMF) (c := diagCost) (π := π) h0_mem
    have hpos_e := hc_pos e
    omega
  have hcov_bound := coverGreedy_worstCaseCost_le_optimal (Q := 2) (η := 1)
    hnonneg hc_pos hmono hsub hmd hgoal zero_lt_one (by norm_num) hgap
    (coverGreedyPolicy_isCoverGreedy diagPMF (activeLearningUtility diagOutcome) diagCost 2)
  have htrunc_bound := coverGreedy_levelTruncation_lower_bound_optimal (Q := 2)
    hnonneg hc_pos hmono hsub hmd hgoal
    (coverGreedyPolicy_isCoverGreedy diagPMF (activeLearningUtility diagOutcome) diagCost 2)
    hopt_pos 2 ((hsupp _).mpr ⟨0, rfl⟩)
  have hmax_bound := budgetMaxPolicy_worstCaseUtility_ge_optimal (B := 2)
    hnonneg hc_pos (by norm_num) hc_le hmono hsub hmd
  exact ⟨hnonneg, hc_bounds, hmono, hsub, hmd, hgoal, hgap, hopt_pos,
    hcov_bound, htrunc_bound, hmax_bound.1, hmax_bound.2⟩

end JointWitness

end Papers.arxiv_2210_13694
