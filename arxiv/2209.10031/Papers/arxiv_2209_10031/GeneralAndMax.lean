module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumaila Dembele, Gane Samb Lo, "The exact
   probability law for the approximated similarity from the Minhashing method",
   arXiv:2209.10031v2, https://arxiv.org/abs/2209.10031v2, DOI:
   https://doi.org/10.16929/as/2017.1199.100. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10031.ProbabilisticLaw
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.HasLaw
import TauCeti.Probability.UniformSampling

/-!
# General Collision Bounds, Conditional Laws, and Max-MinHash Equivalence

Formalizes Sections 3.IV.C(b), 3.IV.D, and 3.IV.E of Dembele and Lo (`arXiv:2209.10031`) under
standard Lean axioms: pairwise row non-collision probabilities and sharp Bonferroni lower bounds for
the injectivity/distinctness event `D_n`, general conditional Binomial and total-probability
Chebyshev bounds given `D_n`, and the order-reversal equivalence between Max-MinHash and MinHash.

## Main declarations

- `Papers.«arxiv-2209.10031».allHashInjectiveEvent`,
  `Papers.«arxiv-2209.10031».allRowsDistinctEvent`,
  `Papers.«arxiv-2209.10031».prob_disjointRows_pair_eq`,
  `Papers.«arxiv-2209.10031».prob_allHashInjectiveEvent_ge`,
  `Papers.«arxiv-2209.10031».prob_allRowsDistinctEvent_ge`,
  `Papers.«arxiv-2209.10031».uniformMap_prob_allHashInjectiveEvent_ge`.
- `Papers.«arxiv-2209.10031».matchEvent_iff_globalMin_in_inter_of_injective`,
  `Papers.«arxiv-2209.10031».minHashVal_fin_eq_iff_zero_in_inter_of_injective`,
  `Papers.«arxiv-2209.10031».general_cond_matchProb_eq_zero_in_inter`,
  `Papers.«arxiv-2209.10031».general_cond_matchCount_hasLaw_binomial`,
  `Papers.«arxiv-2209.10031».general_cond_simRU_chebyshev`,
  `Papers.«arxiv-2209.10031».general_total_simRU_chebyshev`.
- `Papers.«arxiv-2209.10031».maxHashVal`,
  `Papers.«arxiv-2209.10031».maxHashSignature`,
  `Papers.«arxiv-2209.10031».simRUMax`,
  `Papers.«arxiv-2209.10031».minHashVal_revPerm_eq_sub_maxHashVal`,
  `Papers.«arxiv-2209.10031».uniformMeasure_maxHashVal_eq_eq_jaccardSim`,
  `Papers.«arxiv-2209.10031».maxHashVal_perm_eq_iff_last_mem_inter`,
  `Papers.«arxiv-2209.10031».uniformPerm_max_matchCount_hasLaw_binomial`,
  `Papers.«arxiv-2209.10031».uniformPerm_max_simRU_integral`.

## Source correspondence

`main.tex`:
- Section 3.IV.C, Point (b) & Eq. (`\label{conditionEstimRum}`): `allHashInjectiveEvent`,
  `allRowsDistinctEvent`, `prob_disjointRows_pair_eq`, `prob_allHashInjectiveEvent_ge`,
  `prob_allRowsDistinctEvent_ge`, `uniformMap_prob_allHashInjectiveEvent_ge`.
- Section 3.IV.D (General Case): `matchEvent_iff_globalMin_in_inter_of_injective`,
  `minHashVal_fin_eq_iff_zero_in_inter_of_injective`, `general_cond_matchCount_hasLaw_binomial`,
  `general_cond_simRU_chebyshev`, `general_total_simRU_chebyshev`.
- Section 3.IV.E (Interesting Remark): `maxHashVal`, `maxHashSignature`, `simRUMax`,
  `minHashVal_revPerm_eq_sub_maxHashVal`, `uniformMeasure_maxHashVal_eq_eq_jaccardSim`,
  `maxHashVal_perm_eq_iff_last_mem_inter`, `uniformPerm_max_matchCount_hasLaw_binomial`,
  `uniformPerm_max_simRU_integral`.

## Formalization notes

- Eq. (`\label{conditionEstimRum}`) states an equality involving random collision classes
  `𝒞_{n,r}`; `prob_allHashInjectiveEvent_ge` and `prob_allRowsDistinctEvent_ge` supply the sharp
  Bonferroni lower bound.
- Section 3.IV.D requires `S₁ ∪ S₂ = univ` (or replacing `z₀` by the minimum on `S₁ ∪ S₂`) for
  the global-minimum characterization, and requires `+ P.real D_nᶜ` (plus `≤` rather than `=`) in
  the total-probability Chebyshev inequality (`general_total_simRU_chebyshev`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2209_10031

section Helpers

private lemma measurable_of_countable_dom {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.to_countable (f ⁻¹' s)).measurableSet

private lemma measurableSet_of_countable_dom {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s :=
  (Set.to_countable s).measurableSet

private lemma simRU_eq_inv_mul_matchCount {k : ℕ} {β : Type*} [DecidableEq β]
    (U₁ U₂ : Fin k → β) :
    simRU U₁ U₂ =
      (k : ℝ)⁻¹ * ((∑ α : Fin k, if U₁ α = U₂ α then (1 : ℕ) else 0 : ℕ) : ℝ) := by
  rw [simRU_def, div_eq_inv_mul, Finset.card_filter]

private lemma measurable_simRU_fun {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {U₁ U₂ : Ω → Fin k → ℕ}
    (hU₁ : Measurable U₁) (hU₂ : Measurable U₂) : Measurable (fun ω ↦ simRU (U₁ ω) (U₂ ω)) := by
  rw [show (fun ω ↦ simRU (U₁ ω) (U₂ ω)) = fun ω ↦
      (k : ℝ)⁻¹ * ((∑ α : Fin k, if U₁ ω α = U₂ ω α then (1 : ℕ) else 0 : ℕ) : ℝ) from
    funext fun ω ↦ simRU_eq_inv_mul_matchCount _ _]
  exact measurable_const.mul (Measurable.of_discrete.comp (Finset.measurable_sum Finset.univ
    fun α _ ↦ (measurable_of_countable_dom (α := ℕ × ℕ) (fun p ↦
      if p.1 = p.2 then (1 : ℕ) else 0)).comp
      (((measurable_pi_apply α).comp hU₁).prodMk ((measurable_pi_apply α).comp hU₂))))

end Helpers

section Section3IVD_E

/-- Event `D_n` that every hash function `Z α ω` (`α : Fin k`) is injective on `Fin n`. -/
def allHashInjectiveEvent {n k : ℕ} {Ω D : Type*} (Z : Fin k → Ω → (Fin n → D)) : Set Ω :=
  {ω | ∀ α : Fin k, Function.Injective (Z α ω)}

/-- Definitional unfolding lemma for `allHashInjectiveEvent`. -/
theorem allHashInjectiveEvent_def {n k : ℕ} {Ω D : Type*} (Z : Fin k → Ω → (Fin n → D)) :
    allHashInjectiveEvent Z = {ω | ∀ α : Fin k, Function.Injective (Z α ω)} := rfl

/-- Event that every pair of distinct rows `i ≠ j` differs in at least one coordinate `α`. -/
def allRowsDistinctEvent {n k : ℕ} {Ω D : Type*} (Z : Fin k → Ω → (Fin n → D)) : Set Ω :=
  {ω | ∀ i j : Fin n, i ≠ j → ∃ α : Fin k, Z α ω i ≠ Z α ω j}

/-- Definitional unfolding lemma for `allRowsDistinctEvent`. -/
theorem allRowsDistinctEvent_def {n k : ℕ} {Ω D : Type*} (Z : Fin k → Ω → (Fin n → D)) :
    allRowsDistinctEvent Z = {ω | ∀ i j : Fin n, i ≠ j → ∃ α : Fin k, Z α ω i ≠ Z α ω j} := rfl

private lemma measurableSet_allHashInjectiveEvent {n k : ℕ} {Ω D : Type*} [Finite D]
    [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Ω]
    {Z : Fin k → Ω → (Fin n → D)} (hZm : ∀ α, Measurable (Z α)) :
    MeasurableSet (allHashInjectiveEvent Z) :=
  (show allHashInjectiveEvent Z = ⋂ α : Fin k, Z α ⁻¹' {f : Fin n → D | Function.Injective f}
      from by ext ω; simp [allHashInjectiveEvent_def]) ▸
    MeasurableSet.iInter fun α ↦ hZm α (Set.toFinite _).measurableSet

/-- Under `0 < k` i.i.d. measurable hash maps `Z α : Ω → (Fin n → D)` into a finite codomain `D`,
rows `i` and `j` differ on all `k` coordinates with probability
`(1 - P.real {ω | Z 0 ω i = Z 0 ω j}) ^ k`. -/
theorem prob_disjointRows_pair_eq {n k : ℕ} [NeZero k] {Ω D : Type*} [Finite D]
    [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Fin k → Ω → (Fin n → D)} (hZm : ∀ α, Measurable (Z α))
    (hindep : iIndepFun Z P) (hident : ∀ α, IdentDistrib (Z α) (Z 0) P P) (i j : Fin n) :
    P.real {ω | ∀ α : Fin k, Z α ω i ≠ Z α ω j} =
      (1 - P.real {ω | Z 0 ω i = Z 0 ω j}) ^ k := by
  let S : Set (Fin n → D) := {f : Fin n → D | f i ≠ f j}
  rw [show {ω | ∀ α : Fin k, Z α ω i ≠ Z α ω j} = ⋂ α ∈ Finset.univ, Z α ⁻¹' S from by
      ext ω; simp [S],
    measureReal_def, hindep.measure_inter_preimage_eq_mul Finset.univ
      (fun _ _ ↦ (Set.toFinite S).measurableSet), ENNReal.toReal_prod]
  have hfac : ∀ α : Fin k, (P (Z α ⁻¹' S)).toReal = 1 - P.real {ω | Z 0 ω i = Z 0 ω j} := fun α ↦ by
    have hm0 : MeasurableSet {ω | Z α ω i = Z α ω j} :=
      hZm α (Set.toFinite {f : Fin n → D | f i = f j}).measurableSet
    have heq0 : P {ω | Z α ω i = Z α ω j} = P {ω | Z 0 ω i = Z 0 ω j} := by
      simpa [Set.preimage] using (hident α).measure_mem_eq (s := {f : Fin n → D | f i = f j})
        (Set.toFinite _).measurableSet
    rw [show Z α ⁻¹' S = {ω | Z α ω i = Z α ω j}ᶜ from by ext ω; simp [S],
      ← measureReal_def, probReal_compl_eq_one_sub hm0, measureReal_def, heq0, ← measureReal_def]
  rw [Finset.prod_congr rfl fun α _ ↦ hfac α, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Bonferroni union lower bound on `P.real (allHashInjectiveEvent Z)` for `0 < k` i.i.d.
measurable hash maps `Z α : Ω → (Fin n → D)` into a finite codomain `D`, summed over `i < j`. -/
theorem prob_allHashInjectiveEvent_ge {n k : ℕ} [NeZero k] {Ω D : Type*} [Finite D]
    [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Fin k → Ω → (Fin n → D)} (hZm : ∀ α, Measurable (Z α))
    (hindep : iIndepFun Z P) (hident : ∀ α, IdentDistrib (Z α) (Z 0) P P) :
    1 - ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (1 - (1 - P.real {ω | Z 0 ω p.1 = Z 0 ω p.2}) ^ k) ≤
      P.real (allHashInjectiveEvent Z) := by
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hcompl_sub : (allHashInjectiveEvent Z)ᶜ ⊆
      ⋃ p ∈ pairs, {ω | ∀ α : Fin k, Z α ω p.1 ≠ Z α ω p.2}ᶜ := fun ω hω ↦ by
    simp only [allHashInjectiveEvent_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨α, hninj⟩ := hω; obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hninj
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not,
      exists_prop]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, α, hij⟩
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, α, hij.symm⟩
  have hcompl_le : P.real (allHashInjectiveEvent Z)ᶜ ≤
      ∑ p ∈ pairs, (1 - (1 - P.real {ω | Z 0 ω p.1 = Z 0 ω p.2}) ^ k) := by
    have hbi := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      (measure_biUnion_finset_le pairs fun p ↦ {ω | ∀ α : Fin k, Z α ω p.1 ≠ Z α ω p.2}ᶜ)
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _), ← measureReal_def] at hbi
    refine (measureReal_mono hcompl_sub (measure_ne_top P _)).trans (hbi.trans_eq ?_)
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hm : MeasurableSet {ω | ∀ α : Fin k, Z α ω p.1 ≠ Z α ω p.2} :=
      (show {ω | ∀ α : Fin k, Z α ω p.1 ≠ Z α ω p.2} =
          ⋂ α : Fin k, Z α ⁻¹' {f : Fin n → D | f p.1 ≠ f p.2} from by ext ω; simp) ▸
        MeasurableSet.iInter fun α ↦ hZm α (Set.toFinite _).measurableSet
    rw [← measureReal_def, probReal_compl_eq_one_sub hm,
      prob_disjointRows_pair_eq hZm hindep hident]
  rw [probReal_compl_eq_one_sub (measurableSet_allHashInjectiveEvent hZm)] at hcompl_le; linarith

/-- Sharp Bonferroni lower bound for `allRowsDistinctEvent Z` when `k > 0`. -/
theorem prob_allRowsDistinctEvent_ge {n k : ℕ} [NeZero k] {Ω D : Type*} [Finite D]
    [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Fin k → Ω → (Fin n → D)} (hZm : ∀ α, Measurable (Z α))
    (hindep : iIndepFun Z P) (hident : ∀ α, IdentDistrib (Z α) (Z 0) P P) :
    1 - ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (1 - (1 - P.real {ω | Z 0 ω p.1 = Z 0 ω p.2}) ^ k) ≤
      P.real (allRowsDistinctEvent Z) :=
  (prob_allHashInjectiveEvent_ge hZm hindep hident).trans
    (measureReal_mono (fun _ hω _ _ hij ↦ ⟨0, fun h ↦ hij (hω 0 h)⟩))

/-- Union-bound lower bound for `k` i.i.d. uniform maps `Fin n → D`. -/
theorem uniformMap_prob_allHashInjectiveEvent_ge {n k : ℕ} (D : Type*) [Fintype D] [Nonempty D]
    [MeasurableSpace D] [MeasurableSingletonClass D] :
    1 - (k : ℝ) * ((n.choose 2 : ℝ) / Fintype.card D) ≤
      (Measure.pi fun _ : Fin k ↦
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → D)))).real
          (allHashInjectiveEvent (fun (α : Fin k) (ω : Fin k → (Fin n → D)) ↦ ω α)) := by
  let Q := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → D))
  let P := Measure.pi fun _ : Fin k ↦ Q
  have _ : IsProbabilityMeasure Q :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hm := measurableSet_allHashInjectiveEvent (Z := fun (α : Fin k) (ω : Fin k → (Fin n → D)) ↦
    ω α) fun α ↦ measurable_pi_apply α
  have hle : P.real (allHashInjectiveEvent
      (fun (α : Fin k) (ω : Fin k → (Fin n → D)) ↦ ω α))ᶜ ≤
      (k : ℝ) * ((n.choose 2 : ℝ) / Fintype.card D) := by
    rw [show (allHashInjectiveEvent (fun (α : Fin k) (ω : Fin k → (Fin n → D)) ↦ ω α))ᶜ =
        ⋃ α ∈ (Finset.univ : Finset (Fin k)),
          (fun ω : Fin k → (Fin n → D) ↦ ω α) ⁻¹' {f : Fin n → D | ¬ Function.Injective f} from
        by ext ω; simp [allHashInjectiveEvent_def], measureReal_def]
    have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      (measure_biUnion_finset_le (Finset.univ : Finset (Fin k)) fun α ↦
        (fun ω : Fin k → (Fin n → D) ↦ ω α) ⁻¹' {f : Fin n → D | ¬ Function.Injective f})
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)] at hreal
    have hterm : ∀ α : Fin k, (P ((fun ω : Fin k → (Fin n → D) ↦ ω α) ⁻¹'
          {f : Fin n → D | ¬ Function.Injective f})).toReal ≤
          (n.choose 2 : ℝ) / Fintype.card D := fun α ↦ by
      rw [(measurePreserving_eval (fun _ : Fin k ↦ Q) α).measure_preimage
        (Set.toFinite _).measurableSet.nullMeasurableSet]
      simpa only [Q, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast] using
        ENNReal.toReal_mono (by simp [ENNReal.div_eq_top])
          (TauCeti.Probability.uniformOn_not_injective_le (ι := Fin n) (κ := D))
    exact hreal.trans ((Finset.sum_le_sum fun α _ ↦ hterm α).trans_eq (by simp))
  rw [probReal_compl_eq_one_sub hm] at hle; linarith

/-- For `f : Fin n → ℕ` injective and strictly bounded by `topVal` on `(S₁ ∪ S₂).Nonempty`,
attaining its minimum `z₀` on `S₁ ∪ S₂`, the MinHash values of `S₁` and `S₂` agree iff `z₀` is
attained at some element of `S₁ ∩ S₂`. -/
theorem matchEvent_iff_globalMin_in_inter_of_injective {n topVal z₀ : ℕ} (f : Fin n → ℕ)
    (S₁ S₂ : Finset (Fin n)) (hne : (S₁ ∪ S₂).Nonempty)
    (hf_lt : ∀ i ∈ S₁ ∪ S₂, f i < topVal) (hf_inj : Set.InjOn f ↑(S₁ ∪ S₂))
    (hz_le : ∀ i ∈ S₁ ∪ S₂, z₀ ≤ f i) (hz_att : ∃ i ∈ S₁ ∪ S₂, f i = z₀) :
    minHashVal topVal f S₁ = minHashVal topVal f S₂ ↔ ∃ i ∈ S₁ ∩ S₂, f i = z₀ := by
  have hcrit := minHashVal_eq_iff_min_inter_lt_min_symmDiff topVal f S₁ S₂ 1 hne
    (by simpa only [gammaSet_one] using hf_lt)
    (by simpa only [gammaSet_one, Finset.coe_union] using hf_inj)
  simp only [gammaSet_one] at hcrit; rw [hcrit]; obtain ⟨i₀, hi₀U, hi₀eq⟩ := hz_att
  refine ⟨fun hlt ↦ ⟨i₀, by
    by_contra hnot
    have hm_symm_le : minHashVal topVal f ((S₁ \ S₂) ∪ (S₂ \ S₁)) ≤ z₀ := hi₀eq ▸
      minHashVal_le_of_mem topVal f (by
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hi₀U hnot ⊢; tauto)
    have hm_inter_ge : z₀ ≤ minHashVal topVal f (S₁ ∩ S₂) := by
      by_cases hI₂ : (S₁ ∩ S₂).Nonempty
      · obtain ⟨j, hj, hj_eq⟩ := exists_mem_eq_minHashVal topVal f hI₂
        exact hj_eq ▸ hz_le j (Finset.mem_union_left S₂ (Finset.mem_inter.mp hj).1)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hI₂, minHashVal_empty]
        exact (hz_le i₀ hi₀U).trans (hi₀eq ▸ (hf_lt i₀ hi₀U).le)
    omega, hi₀eq⟩, fun ⟨i, hi, heq⟩ ↦ ?_⟩
  have hm_inter_le : minHashVal topVal f (S₁ ∩ S₂) ≤ z₀ := heq ▸ minHashVal_le_of_mem topVal f hi
  have hiU : i ∈ S₁ ∪ S₂ := Finset.mem_union_left S₂ (Finset.mem_inter.mp hi).1
  have hz_lt_top : z₀ < topVal := heq ▸ hf_lt i hiU
  by_cases hsymm : ((S₁ \ S₂) ∪ (S₂ \ S₁)).Nonempty
  · obtain ⟨j, hj, hj_eq⟩ := exists_mem_eq_minHashVal topVal f hsymm
    have hjU : j ∈ S₁ ∪ S₂ := by simp only [Finset.mem_union, Finset.mem_sdiff] at hj ⊢; tauto
    have hne_ji : j ≠ i := fun hji ↦ by
      subst hji; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hi hj
      rcases hj with ⟨_, h2⟩ | ⟨_, h1⟩ <;> [exact h2 hi.2; exact h1 hi.1]
    have hfj_gt : z₀ < f j := lt_of_le_of_ne (hz_le j hjU)
      fun hfz ↦ hne_ji (hf_inj hjU hiU (hfz.symm.trans heq.symm))
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hsymm, minHashVal_empty]; omega

/-- Exact `0`-value characterization when `S₁ ∪ S₂ = Finset.univ` (`0 < n`) and `Z` is injective. -/
theorem minHashVal_fin_eq_iff_zero_in_inter_of_injective {n : ℕ} (hn : 0 < n)
    (Z : Fin n → Fin n) (hZ : Function.Injective Z) (S₁ S₂ : Finset (Fin n))
    (hU : S₁ ∪ S₂ = Finset.univ) :
    minHashVal n (fun i ↦ (Z i).1) S₁ = minHashVal n (fun i ↦ (Z i).1) S₂ ↔
      ∃ i ∈ S₁ ∩ S₂, (Z i).1 = 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := ((Fintype.bijective_iff_injective_and_card Z).mpr ⟨hZ, rfl⟩).2 ⟨0, hn⟩
  exact matchEvent_iff_globalMin_in_inter_of_injective (topVal := n) (z₀ := 0)
    (fun i ↦ (Z i).1) S₁ S₂ (hU ▸ Finset.univ_nonempty) (fun i _ ↦ (Z i).isLt)
    (fun i _ j _ hij ↦ hZ (Fin.ext hij)) (fun _ _ ↦ Nat.zero_le _)
    ⟨i₀, hU ▸ Finset.mem_univ i₀, by simp [hi₀]⟩

/-- Conditional match probability given `allHashInjectiveEvent Z` when `M = n > 0` and
`S₁ ∪ S₂ = Finset.univ`: equals the conditional probability that `0 ∈ Z 0 (S₁ ∩ S₂)`. -/
theorem general_cond_matchProb_eq_zero_in_inter {n k : ℕ} [NeZero k] (hn : 0 < n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → (Fin n → Fin n)}
    (hZm : ∀ α, Measurable (Z α)) (S₁ S₂ : Finset (Fin n)) (hU : S₁ ∪ S₂ = Finset.univ) :
    (P[|allHashInjectiveEvent Z]).real
        {ω | minHashVal n (fun i ↦ (Z 0 ω i).1) S₁ = minHashVal n (fun i ↦ (Z 0 ω i).1) S₂} =
      (P[|allHashInjectiveEvent Z]).real {ω | ∃ i ∈ S₁ ∩ S₂, (Z 0 ω i).1 = 0} := by
  have hmDn : MeasurableSet (allHashInjectiveEvent Z) := measurableSet_allHashInjectiveEvent hZm
  have hinter :
      allHashInjectiveEvent Z ∩
          {ω | minHashVal n (fun i ↦ (Z 0 ω i).1) S₁ = minHashVal n (fun i ↦ (Z 0 ω i).1) S₂} =
        allHashInjectiveEvent Z ∩ {ω | ∃ i ∈ S₁ ∩ S₂, (Z 0 ω i).1 = 0} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, allHashInjectiveEvent_def]
    exact and_congr_right fun hω ↦
      minHashVal_fin_eq_iff_zero_in_inter_of_injective hn (Z 0 ω) (hω 0) S₁ S₂ hU
  rw [measureReal_def, cond_apply hmDn, hinter, ← cond_apply hmDn, ← measureReal_def]

private lemma cond_allHashInjective_iIndepFun {n k : ℕ} [NeZero k] {Ω D : Type*} [Finite D]
    [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Fin k → Ω → (Fin n → D)} (hZm : ∀ α, Measurable (Z α))
    (hindep : iIndepFun Z P) (hident : ∀ α, IdentDistrib (Z α) (Z 0) P P)
    (hDn : P (allHashInjectiveEvent Z) ≠ 0) :
    let P_cond := P[|allHashInjectiveEvent Z]
    iIndepFun Z P_cond ∧
      ∀ α : Fin k, HasLaw (Z α) ((P.map (Z 0))[|{f : Fin n → D | Function.Injective f}])
        P_cond := by
  intro P_cond; let I : Set (Fin n → D) := {f : Fin n → D | Function.Injective f}
  have hIm : MeasurableSet I := (Set.toFinite I).measurableSet
  let Φ : Ω → (Fin k → (Fin n → D)) := fun ω α ↦ Z α ω
  have hΦ_law : HasLaw Φ (Measure.pi fun α ↦ P.map (Z α)) P := ⟨(measurable_pi_iff.mpr
    hZm).aemeasurable, hindep.map_fun_eq_pi_map fun α ↦ (hZm α).aemeasurable⟩
  have hpi_m : MeasurableSet (Set.univ.pi fun _ : Fin k ↦ I) := MeasurableSet.univ_pi fun _ ↦ hIm
  have hcond_law : HasLaw Φ ((Measure.pi fun α ↦ P.map (Z α))[|Set.univ.pi fun _ ↦ I]) P_cond := by
    simpa only [P_cond, show allHashInjectiveEvent Z = Φ ⁻¹' (Set.univ.pi fun _ ↦ I) from by
      ext ω; simp [allHashInjectiveEvent_def, Φ, I]] using hΦ_law.cond hpi_m
  have _ : IsProbabilityMeasure P_cond := cond_isProbabilityMeasure hDn
  have _ : ∀ α : Fin k, IsProbabilityMeasure ((P.map (Z α))[|I]) := fun α ↦
    cond_isProbabilityMeasure fun h0 ↦ hDn <| by
      rw [Measure.map_apply (hZm α) hIm] at h0; exact measure_mono_null (fun ω hω ↦ hω α) h0
  have hpi_cond : (Measure.pi fun α ↦ P.map (Z α))[|Set.univ.pi fun _ ↦ I] =
      Measure.pi fun α ↦ (P.map (Z α))[|I] := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [cond_apply hpi_m, ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi,
      ENNReal.prod_inv_distrib (fun _ _ j _ _ ↦ Or.inr (measure_ne_top (P.map (Z j)) I)),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ ↦ by rw [cond_apply hIm, Set.inter_comm]
  have hsame : ∀ α : Fin k, (P.map (Z α))[|I] = (P.map (Z 0))[|I] := fun α ↦ by
    rw [(hident α).map_eq]
  rw [hpi_cond] at hcond_law
  have hcoord : ∀ α : Fin k, HasLaw (Z α) ((P.map (Z 0))[|I]) P_cond := fun α ↦ by
    simpa only [Function.comp_def, hsame α] using
      ((measurePreserving_eval (fun α ↦ (P.map (Z α))[|I]) α).hasLaw).comp hcond_law
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hcoord).mpr (by simpa only [hsame] using hcond_law), hcoord⟩

/-- Conditioned on `allHashInjectiveEvent Z` (assuming positive probability), the coordinate match
count of `0 < k` i.i.d. measurable hash maps `Z α : Ω → (Fin n → Fin M)` follows a Binomial
distribution with parameter equal to the conditional match probability at coordinate `0`. -/
theorem general_cond_matchCount_hasLaw_binomial {n k M : ℕ} [NeZero k] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin k → Ω → (Fin n → Fin M)} (hZm : ∀ α, Measurable (Z α))
    (hindep : iIndepFun Z P) (hident : ∀ α, IdentDistrib (Z α) (Z 0) P P)
    (hDn : P (allHashInjectiveEvent Z) ≠ 0) (S₁ S₂ : Finset (Fin n)) :
    let P_cond := P[|allHashInjectiveEvent Z]
    let pCond := P_cond.real
      {ω | minHashVal M (fun i ↦ (Z 0 ω i).1) S₁ = minHashVal M (fun i ↦ (Z 0 ω i).1) S₂}
    HasLaw (fun ω ↦ ∑ α : Fin k, if minHashVal M (fun i ↦ (Z α ω i).1) S₁ =
          minHashVal M (fun i ↦ (Z α ω i).1) S₂ then (1 : ℕ) else 0)
      (ProbabilityTheory.binomial k ⟨pCond, measureReal_nonneg, measureReal_le_one⟩) P_cond := by
  intro P_cond pCond; have _ : IsProbabilityMeasure P_cond := cond_isProbabilityMeasure hDn
  obtain ⟨hind_cond, hlaw_cond⟩ := cond_allHashInjective_iIndepFun hZm hindep hident hDn
  let q : (Fin n → Fin M) → Prop :=
    fun f ↦ minHashVal M (fun i ↦ (f i).1) S₁ = minHashVal M (fun i ↦ (f i).1) S₂
  refine hasLaw_matchCount_binomial_of_iIndepFun P_cond hZm hind_cond q
    (Set.toFinite _).measurableSet measureReal_nonneg measureReal_le_one fun α ↦ ?_
  rw [measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal (((hlaw_cond α).identDistrib (hlaw_cond 0)).measure_mem_eq
    (s := {f | q f}) (Set.toFinite _).measurableSet)

/-- Conditional Chebyshev inequality given `allHashInjectiveEvent Z` in the general case. -/
theorem general_cond_simRU_chebyshev {n k M : ℕ} [NeZero k] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin k → Ω → (Fin n → Fin M)} (hZm : ∀ α, Measurable (Z α))
    (hindep : iIndepFun Z P) (hident : ∀ α, IdentDistrib (Z α) (Z 0) P P)
    (hDn : P (allHashInjectiveEvent Z) ≠ 0) (S₁ S₂ : Finset (Fin n)) {c : ℝ} (hc : 0 < c) :
    let P_cond := P[|allHashInjectiveEvent Z]
    let pCond := P_cond.real
      {ω | minHashVal M (fun i ↦ (Z 0 ω i).1) S₁ = minHashVal M (fun i ↦ (Z 0 ω i).1) S₂}
    P_cond.real {ω | c ≤ |simRU (fun α ↦ minHashVal M (fun i ↦ (Z α ω i).1) S₁)
                        (fun α ↦ minHashVal M (fun i ↦ (Z α ω i).1) S₂) - pCond|} ≤
      pCond * (1 - pCond) / (k * c ^ 2) := by
  intro P_cond pCond; have _ : IsProbabilityMeasure P_cond := cond_isProbabilityMeasure hDn
  exact simRU_chebyshev_of_hasLaw_binomial P_cond _ _
    (measurable_pi_iff.mpr fun α ↦ (measurable_of_countable_dom (fun f : Fin n → Fin M ↦
      minHashVal M (fun i ↦ (f i).1) S₁)).comp (hZm α))
    (measurable_pi_iff.mpr fun α ↦ (measurable_of_countable_dom (fun f : Fin n → Fin M ↦
      minHashVal M (fun i ↦ (f i).1) S₂)).comp (hZm α))
    (Nat.pos_of_ne_zero (NeZero.ne k)) ⟨pCond, measureReal_nonneg, measureReal_le_one⟩
    (general_cond_matchCount_hasLaw_binomial hZm hindep hident hDn S₁ S₂) hc

/-- Total-probability Chebyshev bound for `0 < k` i.i.d. measurable hash maps
`Z α : Ω → (Fin n → Fin M)` around the conditional match probability `pCond` given
`D_n := allHashInjectiveEvent Z`, bounding `P.real {|simRU - pCond| ≥ c}` by
`P.real D_n * (pCond * (1 - pCond) / (k * c ^ 2)) + P.real D_nᶜ`. -/
theorem general_total_simRU_chebyshev {n k M : ℕ} [NeZero k] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin k → Ω → (Fin n → Fin M)} (hZm : ∀ α, Measurable (Z α))
    (hindep : iIndepFun Z P) (hident : ∀ α, IdentDistrib (Z α) (Z 0) P P)
    (S₁ S₂ : Finset (Fin n)) {c : ℝ} (hc : 0 < c) :
    let D_n := allHashInjectiveEvent Z
    let pCond := (P[|D_n]).real
      {ω | minHashVal M (fun i ↦ (Z 0 ω i).1) S₁ = minHashVal M (fun i ↦ (Z 0 ω i).1) S₂}
    P.real {ω | c ≤ |simRU (fun α ↦ minHashVal M (fun i ↦ (Z α ω i).1) S₁)
                        (fun α ↦ minHashVal M (fun i ↦ (Z α ω i).1) S₂) - pCond|} ≤
      P.real D_n * (pCond * (1 - pCond) / (k * c ^ 2)) + P.real D_nᶜ := by
  intro D_n pCond; have hmDn := measurableSet_allHashInjectiveEvent hZm
  let A := {ω | c ≤ |simRU (fun α ↦ minHashVal M (fun i ↦ (Z α ω i).1) S₁)
                           (fun α ↦ minHashVal M (fun i ↦ (Z α ω i).1) S₂) - pCond|}
  by_cases hDn : P D_n = 0
  · have hDn_r : P.real D_n = 0 := by rw [measureReal_def, hDn, ENNReal.toReal_zero]
    rw [hDn_r, zero_mul, zero_add, probReal_compl_eq_one_sub hmDn, hDn_r, sub_zero]
    exact measureReal_le_one
  · have hreal := congrArg ENNReal.toReal (cond_add_cond_compl_eq (t := A) hmDn P)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal; simp_rw [← measureReal_def] at hreal
    have hcomp_le : (P[|D_nᶜ]).real A * P.real D_nᶜ ≤ P.real D_nᶜ :=
      mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
    have hmain_le : (P[|D_n]).real A * P.real D_n ≤
        P.real D_n * (pCond * (1 - pCond) / (k * c ^ 2)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left
        (general_cond_simRU_chebyshev hZm hindep hident hDn S₁ S₂ hc) measureReal_nonneg
    linarith

/-- Maximum of `f` over a finite row set `Γ ⊆ Fin n`, defaulting to `botVal` when `Γ = ∅`. -/
def maxHashVal {n : ℕ} (botVal : ℕ) (f : Fin n → ℕ) (Γ : Finset (Fin n)) : ℕ :=
  if h : Γ.Nonempty then Γ.sup' h f else botVal

/-- Definitional unfolding lemma for `maxHashVal`. -/
theorem maxHashVal_def {n : ℕ} (botVal : ℕ) (f : Fin n → ℕ) (Γ : Finset (Fin n)) :
    maxHashVal botVal f Γ = if h : Γ.Nonempty then Γ.sup' h f else botVal := rfl

@[simp] theorem maxHashVal_empty {n : ℕ} (botVal : ℕ) (f : Fin n → ℕ) :
    maxHashVal botVal f ∅ = botVal := by simp [maxHashVal_def]

/-- When `Γ` is nonempty, `maxHashVal botVal f Γ` equals `Γ.sup' h f`. -/
theorem maxHashVal_of_nonempty {n : ℕ} (botVal : ℕ) (f : Fin n → ℕ) {Γ : Finset (Fin n)}
    (h : Γ.Nonempty) : maxHashVal botVal f Γ = Γ.sup' h f := by simp [maxHashVal_def, h]

/-- `maxHashVal botVal f Γ` bounds `f i` from above for every `i ∈ Γ`. -/
theorem le_maxHashVal_of_mem {n : ℕ} (botVal : ℕ) (f : Fin n → ℕ) {Γ : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ Γ) : f i ≤ maxHashVal botVal f Γ :=
  (maxHashVal_of_nonempty botVal f ⟨i, hi⟩) ▸ Finset.le_sup' f hi

/-- When `Γ` is nonempty, `maxHashVal botVal f Γ` is attained at some `i ∈ Γ`. -/
theorem exists_mem_eq_maxHashVal {n : ℕ} (botVal : ℕ) (f : Fin n → ℕ) {Γ : Finset (Fin n)}
    (h : Γ.Nonempty) : ∃ i ∈ Γ, f i = maxHashVal botVal f Γ :=
  let ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' h f
  ⟨i, hi, heq.symm.trans (maxHashVal_of_nonempty botVal f h).symm⟩

/-- Max-MinHash signature vector of subset `S` under hash family `Z` and row permutation `σ`. -/
def maxHashSignature {k n : ℕ} (Z : Fin k → Fin n → ℕ) (botVal : ℕ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Fin k → ℕ :=
  fun α ↦ maxHashVal botVal (Z α) (gammaSet S σ)

/-- Definitional unfolding lemma for `maxHashSignature`. -/
theorem maxHashSignature_def {k n : ℕ} (Z : Fin k → Fin n → ℕ) (botVal : ℕ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    maxHashSignature Z botVal S σ = fun α ↦ maxHashVal botVal (Z α) (gammaSet S σ) := rfl

@[simp] theorem maxHashSignature_apply {k n : ℕ} (Z : Fin k → Fin n → ℕ) (botVal : ℕ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (α : Fin k) :
    maxHashSignature Z botVal S σ α = maxHashVal botVal (Z α) (gammaSet S σ) := rfl

/-- Empirical Max-MinHash similarity between `S₁` and `S₂` under hash family `Z`, default value
`botVal`, and row permutation `σ`, defined via `simRU` of their `maxHashSignature`s. -/
noncomputable def simRUMax {k n : ℕ} (Z : Fin k → Fin n → ℕ) (botVal : ℕ)
    (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : ℝ :=
  simRU (maxHashSignature Z botVal S₁ σ) (maxHashSignature Z botVal S₂ σ)

/-- Definitional unfolding lemma for `simRUMax`. -/
theorem simRUMax_def {k n : ℕ} (Z : Fin k → Fin n → ℕ) (botVal : ℕ)
    (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    simRUMax Z botVal S₁ S₂ σ =
      simRU (maxHashSignature Z botVal S₁ σ) (maxHashSignature Z botVal S₂ σ) := rfl

/-- Order-reversal identity connecting `minHashVal` under `Fin.revPerm * τ` to `maxHashVal`. -/
theorem minHashVal_revPerm_eq_sub_maxHashVal {n : ℕ} (τ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    minHashVal (n + 1) (fun i ↦ ((Fin.revPerm (n := n) * τ) i).1 + 1) S =
      (n + 1) - maxHashVal 0 (fun i ↦ (τ i).1 + 1) S := by
  have hval : ∀ i : Fin n, ((Fin.revPerm (n := n) * τ) i).1 + 1 = (n + 1) - ((τ i).1 + 1) :=
    fun i ↦ by
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]; have := (τ i).isLt; omega
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀, heq0⟩ := exists_mem_eq_maxHashVal 0 (fun i ↦ (τ i).1 + 1) hS
    refine le_antisymm (heq0 ▸ hval i₀ ▸ minHashVal_le_of_mem (n + 1) _ hi₀) ?_
    obtain ⟨j, hj, heqj⟩ :=
      exists_mem_eq_minHashVal (n + 1) (fun i ↦ ((Fin.revPerm (n := n) * τ) i).1 + 1) hS
    rw [← heqj, hval j]; have hle := le_maxHashVal_of_mem 0 (fun i ↦ (τ i).1 + 1) hj; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, minHashVal_empty, maxHashVal_empty, Nat.sub_zero]

private lemma maxHashVal_perm_eq_iff_revPerm {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) :
    (maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₁ = maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₂) ↔
      (minHashVal (n + 1) (fun i ↦ ((Fin.revPerm (n := n) * τ) i).1 + 1) S₁ =
        minHashVal (n + 1) (fun i ↦ ((Fin.revPerm (n := n) * τ) i).1 + 1) S₂) := by
  have hle : ∀ S : Finset (Fin n), maxHashVal 0 (fun i ↦ (τ i).1 + 1) S ≤ n := fun S ↦ by
    by_cases hS : S.Nonempty
    · obtain ⟨i, _, heq⟩ := exists_mem_eq_maxHashVal 0 (fun i ↦ (τ i).1 + 1) hS
      exact heq ▸ (τ i).isLt
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, maxHashVal_empty]; exact Nat.zero_le n
  rw [minHashVal_revPerm_eq_sub_maxHashVal, minHashVal_revPerm_eq_sub_maxHashVal]
  have h1 := hle S₁; have h2 := hle S₂; omega

/-- Under `Equiv.Perm.uniformMeasure (Fin n)` and `(S₁ ∪ S₂).Nonempty`, the probability that two
sets have equal 1-based `maxHashVal` equals `jaccardSim S₁ S₂`. -/
theorem uniformMeasure_maxHashVal_eq_eq_jaccardSim {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {τ : Equiv.Perm (Fin n) |
          maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₁ = maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₂} =
      jaccardSim S₁ S₂ := by
  have hpre : ((Fin.revPerm (n := n) * ·) : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) ⁻¹'
      {τ : Equiv.Perm (Fin n) | minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₁ =
          minHashVal (n + 1) (fun i ↦ (τ i).1 + 1) S₂} =
      {τ : Equiv.Perm (Fin n) | maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₁ =
        maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₂} := by
    ext τ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, maxHashVal_perm_eq_iff_revPerm]
  rw [← uniformMeasure_minHashVal_eq_eq_jaccardSim S₁ S₂ hne, ← hpre, measureReal_def,
    measureReal_def]
  conv_rhs => rw [← Equiv.Perm.map_mulLeft_uniformMeasure (α := Fin n) (Fin.revPerm (n := n)),
    Measure.map_apply (measurable_of_countable_dom _) (measurableSet_of_countable_dom _)]

/-- When `0 < n` and `S₁ ∪ S₂ = Finset.univ`, two sets have equal 1-based `maxHashVal` under a
permutation `τ : Equiv.Perm (Fin n)` iff some element of `S₁ ∩ S₂` maps to `n`. -/
theorem maxHashVal_perm_eq_iff_last_mem_inter {n : ℕ} (hn : 0 < n) (S₁ S₂ : Finset (Fin n))
    (hU : S₁ ∪ S₂ = Finset.univ) (τ : Equiv.Perm (Fin n)) :
    maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₁ = maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₂ ↔
      ∃ i ∈ S₁ ∩ S₂, (τ i).1 + 1 = n := by
  rw [maxHashVal_perm_eq_iff_revPerm]
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := (Fin.revPerm (n := n) * τ).surjective ⟨0, hn⟩
  have hcrit := matchEvent_iff_globalMin_in_inter_of_injective (topVal := n + 1) (z₀ := 1)
    (fun i ↦ ((Fin.revPerm (n := n) * τ) i).1 + 1) S₁ S₂ (hU ▸ Finset.univ_nonempty)
    (fun i _ ↦ Nat.succ_lt_succ ((Fin.revPerm (n := n) * τ) i).isLt)
    (fun i _ j _ hij ↦ (Fin.revPerm (n := n) * τ).injective (Fin.ext (Nat.succ.inj hij)))
    (fun i _ ↦ Nat.succ_le_succ (Nat.zero_le _)) ⟨i₀, hU ▸ Finset.mem_univ i₀, by simp [hi₀]⟩
  rw [hcrit]; refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]; have := (τ i).isLt; omega

/-- Under `k` independent uniform permutations of `Fin n` and `(S₁ ∪ S₂).Nonempty`, the
Max-MinHash coordinate match count follows `binomial k (jaccardSim S₁ S₂)`. -/
theorem uniformPerm_max_matchCount_hasLaw_binomial {n k : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (S₁ S₂ : Finset (Fin n)) (hne : (S₁ ∪ S₂).Nonempty) :
    HasLaw
      (fun τs : Fin k → Equiv.Perm (Fin n) ↦
        ∑ α : Fin k,
          if maxHashVal 0 (fun i ↦ (τs α i).1 + 1) S₁ =
              maxHashVal 0 (fun i ↦ (τs α i).1 + 1) S₂ then (1 : ℕ) else 0)
      (ProbabilityTheory.binomial k
        ⟨jaccardSim S₁ S₂, jaccardSim_nonneg S₁ S₂, jaccardSim_le_one S₁ S₂⟩)
      (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n)) := by
  let q : Equiv.Perm (Fin n) → Prop :=
    fun τ ↦ maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₁ = maxHashVal 0 (fun i ↦ (τ i).1 + 1) S₂
  refine hasLaw_matchCount_binomial_of_iIndepFun
    (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
    (fun α ↦ measurable_pi_apply α) (iIndepFun_pi fun _ ↦ aemeasurable_id) q
    (measurableSet_of_countable_dom _) (jaccardSim_nonneg S₁ S₂) (jaccardSim_le_one S₁ S₂)
    fun α ↦ ?_
  have hmp := (measurePreserving_eval (fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n)) α).map_eq
  change ((Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
      ((Function.eval α) ⁻¹' {τ | q τ})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply α) (measurableSet_of_countable_dom _), hmp,
    ← measureReal_def]; exact uniformMeasure_maxHashVal_eq_eq_jaccardSim S₁ S₂ hne

/-- Expectation of `simRU` under `k` independent uniform permutations using Max-MinHash equals
`jaccardSim S₁ S₂`. -/
theorem uniformPerm_max_simRU_integral {n k : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hk : 0 < k) (S₁ S₂ : Finset (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty) :
    ∫ τs, simRU (fun α ↦ maxHashVal 0 (fun i ↦ (τs α i).1 + 1) S₁)
        (fun α ↦ maxHashVal 0 (fun i ↦ (τs α i).1 + 1) S₂)
        ∂(Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n)) =
      jaccardSim S₁ S₂ :=
  simRU_integral_of_hasLaw_binomial (Measure.pi fun _ : Fin k ↦ Equiv.Perm.uniformMeasure (Fin n))
    _ _ hk ⟨jaccardSim S₁ S₂, jaccardSim_nonneg S₁ S₂, jaccardSim_le_one S₁ S₂⟩
    (uniformPerm_max_matchCount_hasLaw_binomial S₁ S₂ hne)

end Section3IVD_E

end Papers.arxiv_2209_10031
