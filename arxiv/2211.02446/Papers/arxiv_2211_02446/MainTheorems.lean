module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski,
   "Contradictory predictions with multiple agents", arXiv:2211.02446,
   https://arxiv.org/abs/2211.02446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2211_02446.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Papers.arxiv_2211_02446.BellmanEvaluation
import Papers.arxiv_2211_02446.StepFunctions
import Papers.arxiv_2211_02446.StepReduction
import Papers.arxiv_2211_02446.Symmetrization

/-!
# Sharp Tail Inequalities for Contradictory Coherent Predictions

This module combines the discretization, symmetrization, step-function rearrangement, and Bellman
forest estimates with an explicit finite-partition sharpness construction and universe-polymorphic
finite-state law realization to establish the main tail-probability theorems of Stanisław
Cichomski and Adam Osękowski, *"Contradictory predictions with multiple agents"*
(`arXiv:2211.02446v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02446».exists_typeZero_coherent_eq_law`: any bounded-cardinality coherent
  `n`-tuple on a probability space in an arbitrary universe admits a bounded-cardinality coherent
  `n`-tuple on a `Type 0` probability space with identical joint distribution and `maxDiff` tail
  probabilities.
- `Papers.«arxiv-2211.02446».exists_boundedCardCoherent_maxDiff_ge_eq`: sharpness attainment by a
  `4`-valued coherent `n`-tuple on a `2(n + 1)`-point probability space.
- `Papers.«arxiv-2211.02446».boundedCardProbSup_eq`: exact evaluation
  `boundedCardProbSup n δ = min ((n : ℝ) * (1 - δ) / (2 - δ)) 1` for `2 ≤ n` and `δ ∈ (1 / 2, 1]`.
- `Papers.«arxiv-2211.02446».boundedCardProbSup_eq_two_mul_symmProbSup`: exact equality
  `boundedCardProbSup n δ = 2 * symmProbSup n δ` for `2 ≤ n` and `δ ∈ (1 / 2, 1]`.
- `Papers.«arxiv-2211.02446».thm_contrN`: exact multi-agent supremum
  `contradictoryProbSup n δ = min ((n : ℝ) * (1 - δ) / (2 - δ)) 1` for `2 ≤ n` and
  `δ ∈ (1 / 2, 1]`.
- `Papers.«arxiv-2211.02446».prob_maxDiff_ge_le`: universe-polymorphic individual coherent tail
  bound `P.real {ω | δ ≤ maxDiff X ω} ≤ min ((n : ℝ) * (1 - δ) / (2 - δ)) 1`.
- `Papers.«arxiv-2211.02446».thm_contr`: exact two-agent supremum
  `contradictoryProbSup 2 δ = 2 * (1 - δ) / (2 - δ)` for `δ ∈ (1 / 2, 1]`.
- `Papers.«arxiv-2211.02446».prob_abs_sub_ge_le`: universe-polymorphic two-agent coherent tail
  bound `P.real {ω | δ ≤ |X ω - Y ω|} ≤ 2 * (1 - δ) / (2 - δ)` for `IsCoherent P ![X, Y]`.

## Source correspondence

- `Contradictory.tex` (`arXiv:2211.02446v1`):
  - Section 1, Theorem 1.1 (`\label{contr}`, `\eqref{Eq2}`): `thm_contr`, `prob_abs_sub_ge_le`.
  - Section 1, Theorem 1.2 (`\label{contrN}`, `\eqref{EqN}`): `thm_contrN`, `prob_maxDiff_ge_le`.
  - Section 2, Proposition 2.1 (`\eqref{EqNM}`): `boundedCardProbSup_eq`.
  - Section 2, Corollary 2.4 (`\eqref{red-iden}`, line 213 equality remark):
    `boundedCardProbSup_eq_two_mul_symmProbSup`, `symmProbSup_eq`.
  - Section 2 (lines 308–335, upper-bound combination and cyclic `(2n + 2)`-atom sharpness
    construction): `exists_boundedCardCoherent_maxDiff_ge_eq`.
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2211_02446

/-! ### Finite-Fiber Coherence and Universe-Polymorphic Law Realization -/

section TypeZeroRealization

private lemma finsetWeight_real_setOf {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp_nn : ∀ x ∈ s, 0 ≤ p x) (hp_sum : ∑ x ∈ s, p x = 1)
    (Q : α → Prop) [DecidablePred Q] :
    @Measure.real (↥s) ⊤ (ProbabilityTheory.finsetWeightMeasure s p hp_nn hp_sum)
        {x : ↥s | Q x.1} =
      ∑ x ∈ s, if Q x then p x else 0 := by
  rw [ProbabilityTheory.finsetWeightMeasure_real_setOf s p hp_nn hp_sum Q]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Q x <;> simp [hx]

private lemma isCoherent_of_fintype_fibers {Ω₀ : Type} [MeasurableSpace Ω₀]
    (h_disc : ∀ U : Set Ω₀, MeasurableSet U) (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {n : ℕ} {ι : Fin n → Type} [∀ i, Finite (ι i)]
    (label : ∀ i, Ω₀ → ι i) (val : ∀ i, ι i → ℝ) (A₀ : Set Ω₀)
    (h_bal : ∀ i (l : ι i),
      P₀.real {q | label i q = l} * val i l = P₀.real ({q | label i q = l} ∩ A₀)) :
    IsCoherent P₀ (fun i q ↦ val i (label i q)) := by
  classical
  let _ : ∀ i, Fintype (ι i) := fun i ↦ Fintype.ofFinite (ι i)
  let X₀ : Fin n → Ω₀ → ℝ := fun i q ↦ val i (label i q)
  let G₀ : Fin n → MeasurableSpace Ω₀ := fun i ↦ MeasurableSpace.comap (label i) ⊤
  have hXm : ∀ i, Measurable (X₀ i) := fun _ _ _ ↦ h_disc _
  have hGm : ∀ i, G₀ i ≤ ‹MeasurableSpace Ω₀› := fun _ U _ ↦ h_disc U
  have hAm : MeasurableSet A₀ := h_disc A₀
  have hX_measG : ∀ i, Measurable[G₀ i] (X₀ i) := fun i U _ ↦
    MeasurableSpace.measurableSet_comap.mpr ⟨val i ⁻¹' U, trivial, rfl⟩
  have hX_int : ∀ i, Integrable (X₀ i) P₀ := by
    intro i
    refine Integrable.of_bound (hXm i).aestronglyMeasurable
      (∑ l : ι i, |val i l|) (ae_of_all P₀ fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun l : ι i ↦ |val i l|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (label i q))
  refine (isCoherent_def P₀ X₀).mpr ⟨G₀, A₀, (isCoherentWitness_def P₀ X₀ G₀ A₀).mpr
    ⟨hXm, hGm, hAm, fun i ↦ ?_⟩⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (hGm i)
    ((integrable_const (1 : ℝ)).indicator hAm)
    (fun _ _ _ ↦ (hX_int i).integrableOn) (fun U hU _ ↦ ?_)
    (hX_measG i).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨t, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
  let F : Finset (ι i) := Finset.univ.filter (· ∈ t)
  let B : ι i → Set Ω₀ := fun l ↦ {q | label i q = l}
  have hpre : label i ⁻¹' t = ⋃ l ∈ F, B l := by ext q; simp [F, B]
  have hdisj : Set.PairwiseDisjoint (↑F : Set (ι i)) B := fun l₁ _ l₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hpre, integral_biUnion_finset F (fun l _ ↦ h_disc (B l)) hdisj
      (fun _ _ ↦ (hX_int i).integrableOn),
    integral_biUnion_finset F (fun l _ ↦ h_disc (B l)) hdisj
      (fun _ _ ↦ ((integrable_const (1 : ℝ)).indicator hAm).integrableOn)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hX_eq : ∫ q in B l, X₀ i q ∂P₀ = P₀.real (B l) * val i l := by
    have hc : ∫ q in B l, X₀ i q ∂P₀ = ∫ _ in B l, val i l ∂P₀ :=
      setIntegral_congr_fun (h_disc (B l)) fun q hq ↦ by
        dsimp [X₀]; rw [show label i q = l from hq]
    rw [hc, setIntegral_const, smul_eq_mul]
  have hA_eq : ∫ q in B l, A₀.indicator (fun _ ↦ (1 : ℝ)) q ∂P₀ = P₀.real (B l ∩ A₀) := by
    rw [setIntegral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rw [hX_eq, hA_eq]
  exact h_bal i l

private lemma measureReal_level_mul_eq_inter {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (hm₀ : m₀ ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ}
    (hX : X =ᵐ[P] P[A.indicator (fun _ ↦ (1 : ℝ)) | m₀]) (v : ℝ) :
    P.real {ω | X ω = v} * v = P.real ({ω | X ω = v} ∩ A) := by
  let Z : Ω → ℝ := P[A.indicator (fun _ ↦ (1 : ℝ)) | m₀]
  let E : Set Ω := {ω | Z ω = v}
  have hEm₀ : MeasurableSet[m₀] E :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton v)
  have hEm : MeasurableSet E := hm₀ E hEm₀
  have hae1 : ({ω | X ω = v} : Set Ω) =ᵐ[P] E := by
    filter_upwards [hX] with ω hω
    change (X ω = v) ↔ (Z ω = v)
    rw [hω]
  have hae2 : ({ω | X ω = v} ∩ A : Set Ω) =ᵐ[P] (E ∩ A : Set Ω) := by
    filter_upwards [hX] with ω hω
    change (X ω = v ∧ ω ∈ A) ↔ (Z ω = v ∧ ω ∈ A)
    rw [hω]
  have hP1 : P.real {ω | X ω = v} = P.real E := by
    rw [measureReal_def, measureReal_def, measure_congr hae1]
  have hP2 : P.real ({ω | X ω = v} ∩ A) = P.real (E ∩ A) := by
    rw [measureReal_def, measureReal_def, measure_congr hae2]
  have hintZ : ∫ ω in E, Z ω ∂P = P.real E * v := by
    have hc : ∫ ω in E, Z ω ∂P = ∫ _ in E, v ∂P :=
      setIntegral_congr_fun hEm fun _ hω ↦ hω
    rw [hc, setIntegral_const, smul_eq_mul]
  have hintA : ∫ ω in E, Z ω ∂P = P.real (E ∩ A) := by
    rw [setIntegral_condExp hm₀ ((integrable_const (1 : ℝ)).indicator hA) hEm₀,
      setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rw [hP1, hP2, ← hintZ, hintA]

/-- Any bounded-cardinality coherent `n`-tuple on a probability space in an arbitrary universe
admits a bounded-cardinality coherent `n`-tuple on a `Type 0` probability space with the exact
same joint distribution and `maxDiff` tail probabilities. -/
theorem exists_typeZero_coherent_eq_law {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n m : ℕ} {X : Fin n → Ω → ℝ}
    (hBC : IsBoundedCardCoherent P m X) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (X₀ : Fin n → Ω₀ → ℝ),
      IsBoundedCardCoherent P₀ m X₀ ∧
      (∀ Q : (Fin n → ℝ) → Prop,
        P₀.real {q | Q (fun j ↦ X₀ j q)} = P.real {ω | Q (fun j ↦ X j ω)}) ∧
      ∀ δ : ℝ, P₀.real {q | δ ≤ maxDiff X₀ q} = P.real {ω | δ ≤ maxDiff X ω} := by
  classical
  obtain ⟨hCoh, hCard⟩ := (isBoundedCardCoherent_def P m X).mp hBC
  obtain ⟨G, A, hW⟩ := (isCoherent_def P X).mp hCoh
  obtain ⟨hXm, hGm, hAm, hXcond⟩ := (isCoherentWitness_def P X G A).mp hW
  choose S hS_card hS_mem using hCard
  let s₀ : Finset ((Fin n → ℝ) × Bool) := Fintype.piFinset S ×ˢ Finset.univ
  let φ : Ω → (Fin n → ℝ) × Bool := fun ω ↦ (fun j ↦ X j ω, decide (ω ∈ A))
  let atom : (Fin n → ℝ) × Bool → Set Ω := fun r ↦
    (⋂ j : Fin n, {ω | X j ω = r.1 j}) ∩ if r.2 then A else Aᶜ
  have hφ_mem : ∀ ω, φ ω ∈ s₀ := fun ω ↦
    Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ hS_mem j ω, Finset.mem_univ _⟩
  have hmem_atom_iff : ∀ r ω, ω ∈ atom r ↔ φ ω = r := by
    rintro ⟨u, b⟩ ω
    simp only [atom, φ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Prod.ext_iff,
      funext_iff]
    refine and_congr Iff.rfl ?_
    cases b <;> by_cases hω : ω ∈ A <;> simp [hω]
  have hAtom_meas : ∀ r, MeasurableSet (atom r) := by
    rintro ⟨u, b⟩
    refine (MeasurableSet.iInter fun j ↦ hXm j (measurableSet_singleton (u j))).inter ?_
    cases b <;> simp [hAm, hAm.compl]
  have hAtom_disj : Set.PairwiseDisjoint (↑s₀ : Set ((Fin n → ℝ) × Bool)) atom := by
    intro r₁ _ r₂ _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    exact ((hmem_atom_iff r₁ ω).mp h1).symm.trans ((hmem_atom_iff r₂ ω).mp h2)
  let p : (Fin n → ℝ) × Bool → ℝ := fun r ↦ P.real (atom r)
  have hsum_filter : ∀ R : (Fin n → ℝ) × Bool → Prop,
      P.real {ω | R (φ ω)} = ∑ r ∈ s₀, if R r then p r else 0 := by
    intro R
    have hset : {ω | R (φ ω)} = ⋃ r ∈ s₀.filter R, atom r := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, hmem_atom_iff]
      exact ⟨fun hR ↦ ⟨φ ω, ⟨hφ_mem ω, hR⟩, rfl⟩, fun ⟨r, ⟨_, hR⟩, heq⟩ ↦ heq ▸ hR⟩
    have hdisjR : Set.PairwiseDisjoint (↑(s₀.filter R) : Set ((Fin n → ℝ) × Bool)) atom :=
      hAtom_disj.subset (Finset.coe_subset.mpr (Finset.filter_subset R s₀))
    rw [hset, measureReal_biUnion_finset hdisjR (fun r _ ↦ hAtom_meas r), Finset.sum_filter]
  have hp_nn : ∀ r ∈ s₀, 0 ≤ p r := fun _ _ ↦ measureReal_nonneg
  have hp_sum : ∑ r ∈ s₀, p r = 1 := by
    have h1 := hsum_filter (fun _ ↦ True)
    simp only [↓reduceIte, Set.ofPred_true, probReal_univ] at h1
    exact h1.symm
  let P₀ : @Measure (↥s₀) ⊤ := ProbabilityTheory.finsetWeightMeasure s₀ p hp_nn hp_sum
  have hprob₀ : @IsProbabilityMeasure (↥s₀) ⊤ P₀ :=
    ProbabilityTheory.instIsProbabilityMeasureFinsetWeightMeasure s₀ p hp_nn hp_sum
  have hP₀_eq : ∀ R : (Fin n → ℝ) × Bool → Prop,
      @Measure.real (↥s₀) ⊤ P₀ {q : ↥s₀ | R q.1} = P.real {ω | R (φ ω)} := by
    intro R
    rw [finsetWeight_real_setOf s₀ p hp_nn hp_sum R, hsum_filter R]
  let label : ∀ i : Fin n, ↥s₀ → ↥(S i) := fun i q ↦
    ⟨q.1.1 i, Fintype.mem_piFinset.mp (Finset.mem_product.mp q.2).1 i⟩
  let val : ∀ i : Fin n, ↥(S i) → ℝ := fun _ l ↦ l.1
  let X₀ : Fin n → ↥s₀ → ℝ := fun i q ↦ val i (label i q)
  let A₀ : Set (↥s₀) := {q | q.1.2 = true}
  have hCoh₀ : @IsCoherent (↥s₀) ⊤ P₀ n X₀ := by
    refine @isCoherent_of_fintype_fibers (↥s₀) ⊤ (fun _ ↦ trivial) P₀ hprob₀ n
      (fun i ↦ ↥(S i)) _ label val A₀ fun i l ↦ ?_
    have hset1 : {q : ↥s₀ | label i q = l} = {q : ↥s₀ | q.1.1 i = l.1} := by
      ext q; simp [label, Subtype.ext_iff]
    have hset2 : ({q : ↥s₀ | label i q = l} ∩ A₀) = {q : ↥s₀ | q.1.1 i = l.1 ∧ q.1.2 = true} := by
      ext q; simp [label, A₀, Subtype.ext_iff]
    have hset3 : {ω : Ω | (φ ω).1 i = l.1 ∧ (φ ω).2 = true} = {ω | X i ω = l.1} ∩ A := by
      ext ω; simp [φ]
    rw [hset2, hset1, hP₀_eq (fun r ↦ r.1 i = l.1), hP₀_eq (fun r ↦ r.1 i = l.1 ∧ r.2 = true),
      hset3]
    exact measureReal_level_mul_eq_inter P (hGm i) hAm (hXcond i) l.1
  have hBC₀ : @IsBoundedCardCoherent (↥s₀) ⊤ P₀ m n X₀ :=
    (isBoundedCardCoherent_def (mΩ := ⊤) P₀ m X₀).mpr
      ⟨hCoh₀, fun i ↦ ⟨S i, hS_card i, fun q ↦ (label i q).2⟩⟩
  have hLaw : ∀ Q : (Fin n → ℝ) → Prop,
      @Measure.real (↥s₀) ⊤ P₀ {q : ↥s₀ | Q (fun j ↦ X₀ j q)} =
        P.real {ω | Q (fun j ↦ X j ω)} :=
    fun Q ↦ hP₀_eq (fun r ↦ Q r.1)
  refine ⟨↥s₀, ⊤, P₀, hprob₀, X₀, hBC₀, hLaw, fun δ ↦ ?_⟩
  exact hLaw (fun u ↦ δ ≤ maxDiff (fun j (v : Fin n → ℝ) ↦ v j) u)

end TypeZeroRealization

/-! ### Upper Bounds on `\Lambda^\delta(n)`, `symmProbSup`, and `boundedCardProbSup` -/

section UpperBound

private lemma lambdaDeltaProbSup_le {n : ℕ} {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    lambdaDeltaProbSup n δ ≤ (n : ℝ) * (1 - δ) / (2 * (2 - δ)) := by
  rw [lambdaDeltaProbSup_def]
  refine csSup_le (lambdaDeltaProbSup_nonempty n hδ1) ?_
  rintro r ⟨H, L, hLD, rfl⟩
  obtain ⟨hHL, _, _, hset_eq⟩ := (isLambdaDeltaPair_def δ n H L).mp hLD
  rw [hset_eq]
  have hcentre := volume_L_lt_le_of_isLambdaDeltaPair hδ1 hδ2 hLD
  have hsum := hHL.volume_real_sum_le
  set a := volume.real {x : ℝ | 0 ≤ x ∧ L x < 1 / 2}
  set b := volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}
  have h2δ : 0 < 2 * (2 - δ) := by linarith
  have hmul : (1 - δ) * (b + a) ≤ (1 - δ) * ((n : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hδ2)
  rw [le_div_iff₀ h2δ]
  linarith

private lemma symmProbSup_le_half (n : ℕ) (δ : ℝ) :
    symmProbSup n δ ≤ 1 / 2 := by
  rw [symmProbSup_def]
  refine csSup_le (symmProbSup_nonempty n δ) ?_
  rintro r ⟨Ω, mΩ, P, hprob, m, _, X, A, hSymm, rfl⟩
  obtain ⟨_, _, hPA, _⟩ := (isSymmCoherent_def P m X A).mp hSymm
  have hle : P.real ({ω | δ ≤ maxDiff X ω} ∩ A) ≤ P.real A :=
    measureReal_mono Set.inter_subset_right
  have hPA_real : P.real A = 1 / 2 := by
    rw [measureReal_def, hPA]
    norm_num
  exact hle.trans_eq hPA_real

private lemma two_mul_symmProbSup_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    2 * symmProbSup n δ ≤ min ((n : ℝ) * (1 - δ) / (2 - δ)) 1 := by
  refine le_min ?_ ?_
  · have h1 : symmProbSup n δ ≤ (n : ℝ) * (1 - δ) / (2 * (2 - δ)) :=
      (prop_lamb hn hδ1).trans ((prop_lambDelta n hδ1 hδ2).trans_le
        (lambdaDeltaProbSup_le hδ1 hδ2))
    have h2δ : (2 - δ) ≠ 0 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 zero_le_two
    have hrhs : 2 * ((n : ℝ) * (1 - δ) / (2 * (2 - δ))) = (n : ℝ) * (1 - δ) / (2 - δ) := by
      field_simp [h2δ]
    exact hmul.trans_eq hrhs
  · linarith [symmProbSup_le_half n δ]

private lemma boundedCardProbSup_le_min {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    boundedCardProbSup n δ ≤ min ((n : ℝ) * (1 - δ) / (2 - δ)) 1 :=
  (cor_reduction n δ).trans (two_mul_symmProbSup_le hn hδ1 hδ2)

end UpperBound

/-! ### Explicit `(2n + 2)`-Atom Sharpness Construction -/

section Sharpness

private def cycSucc {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩

private def cycPred {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.1 = 0 then ⟨n - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩

private lemma cycSucc_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (cycSucc hn i).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  dsimp only [cycSucc]; split_ifs <;> rfl

private lemma cycPred_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (cycPred hn i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  dsimp only [cycPred]; split_ifs <;> rfl

private lemma cycSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cycSucc hn i ≠ i := by
  intro heq
  have hval : (cycSucc hn i).1 = i.1 := congrArg Fin.val heq
  rw [cycSucc_val] at hval
  have hi : i.1 < n := i.2
  split_ifs at hval <;> omega

private lemma cycPred_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    cycPred hn i ≠ i := by
  intro heq
  have hval : (cycPred hn i).1 = i.1 := congrArg Fin.val heq
  rw [cycPred_val] at hval
  have hi : i.1 < n := i.2
  split_ifs at hval <;> omega

private lemma cycSucc_cycPred {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    cycSucc hn (cycPred hn k) = k := by
  ext
  rw [cycSucc_val, cycPred_val]
  have hk : k.1 < n := k.2
  split_ifs <;> omega

private noncomputable def sharpWeight (n : ℕ) (δ : ℝ) (k : Fin (n + 1)) : ℝ :=
  if k = 0 then (1 / 2) * (1 - (n : ℝ) * (1 - δ) / (2 - δ))
  else (1 / 2) * ((1 - δ) / (2 - δ))

private lemma sharpWeight_nonneg {n : ℕ} {δ : ℝ} (hδ2 : δ ≤ 1)
    (hle1 : (n : ℝ) * (1 - δ) / (2 - δ) ≤ 1) (k : Fin (n + 1)) :
    0 ≤ sharpWeight n δ k := by
  dsimp [sharpWeight]
  split_ifs
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr hle1)
  · exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hδ2) (by linarith))

private lemma sum_sharpWeight (n : ℕ) (δ : ℝ) :
    (∑ k : Fin (n + 1), sharpWeight n δ k) = 1 / 2 := by
  rw [Fin.sum_univ_succ]
  have h0 : sharpWeight n δ 0 = (1 / 2) * (1 - (n : ℝ) * (1 - δ) / (2 - δ)) := by
    simp [sharpWeight]
  have hsucc : ∀ i : Fin n, sharpWeight n δ i.succ = (1 / 2) * ((1 - δ) / (2 - δ)) :=
    fun i ↦ by simp [sharpWeight, Fin.succ_ne_zero i]
  simp_rw [h0, hsucc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private def sharpLabel {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (x : Bool × Fin (n + 1)) : Fin 4 :=
  if x.2 = i.succ then
    if x.1 then 0 else 1
  else if x.2 = (cycSucc hn i).succ then
    if x.1 then 3 else 2
  else
    if x.1 then 2 else 3

private def sharpVal (δ : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => δ
  | 3 => 1 - δ

private lemma sum_ite_ne_pair {m : ℕ} {a b : Fin m} (hab : a ≠ b) (f : Fin m → ℝ) :
    (∑ k : Fin m, if k ≠ a ∧ k ≠ b then f k else 0) = (∑ k : Fin m, f k) - f a - f b := by
  have hpt : ∀ k : Fin m,
      (if k ≠ a ∧ k ≠ b then f k else 0) + (if k = a then f k else 0) +
        (if k = b then f k else 0) = f k := by
    intro k
    by_cases hka : k = a
    · subst hka; simp [hab]
    · by_cases hkb : k = b
      · subst hkb; simp [hka]
      · simp [hka, hkb]
  have hsum : (∑ k : Fin m, if k ≠ a ∧ k ≠ b then f k else 0) +
      (∑ k : Fin m, if k = a then f k else 0) +
      (∑ k : Fin m, if k = b then f k else 0) = ∑ k : Fin m, f k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hpt k
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  linarith

private lemma sharp_fiber_balance {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ2 : δ ≤ 1)
    (i : Fin n) (l : Fin 4) :
    (∑ x : Bool × Fin (n + 1),
        if sharpLabel hn i x = l then sharpWeight n δ x.2 else 0) * sharpVal δ l =
      ∑ x : Bool × Fin (n + 1),
        if sharpLabel hn i x = l ∧ x.1 = true then sharpWeight n δ x.2 else 0 := by
  have h2δ : (2 : ℝ) - δ ≠ 0 := by linarith
  have hcyc_ne : i ≠ cycSucc hn i := (cycSucc_ne_self hn i).symm
  let a : Fin (n + 1) := i.succ
  let b : Fin (n + 1) := (cycSucc hn i).succ
  have hab : a ≠ b := fun h ↦ hcyc_ne (Fin.succ_inj.mp h)
  have hwa : sharpWeight n δ a = (1 / 2) * ((1 - δ) / (2 - δ)) := by
    simp [sharpWeight, a, Fin.succ_ne_zero]
  have hwb : sharpWeight n δ b = (1 / 2) * ((1 - δ) / (2 - δ)) := by
    simp [sharpWeight, b, Fin.succ_ne_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [and_true, Bool.false_eq_true, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
  fin_cases l <;> dsimp [sharpVal]
  · rw [mul_one]
    have hf : (∑ k : Fin (n + 1),
        if sharpLabel hn i (false, k) = 0 then sharpWeight n δ k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by dsimp [sharpLabel]; split_ifs <;> simp_all
    rw [hf, add_zero]
  · rw [mul_zero]; symm
    exact Finset.sum_eq_zero fun k _ ↦ by dsimp [sharpLabel]; split_ifs <;> simp_all
  · have ht : (∑ k : Fin (n + 1),
        if sharpLabel hn i (true, k) = 2 then sharpWeight n δ k else 0) =
          (∑ k : Fin (n + 1), sharpWeight n δ k) - sharpWeight n δ a - sharpWeight n δ b := by
      rw [← sum_ite_ne_pair hab]
      refine Finset.sum_congr rfl fun k _ ↦ if_congr ?_ rfl rfl
      dsimp [sharpLabel, a, b]; split_ifs <;> simp_all
    have hf : (∑ k : Fin (n + 1),
        if sharpLabel hn i (false, k) = 2 then sharpWeight n δ k else 0) = sharpWeight n δ b := by
      have hc : (∑ k : Fin (n + 1),
          if sharpLabel hn i (false, k) = 2 then sharpWeight n δ k else 0) =
            ∑ k : Fin (n + 1), if k = b then sharpWeight n δ k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ if_congr ?_ rfl rfl
        dsimp [sharpLabel, a, b]; split_ifs <;> simp_all
      rw [hc]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [ht, hf, sum_sharpWeight, hwa, hwb]
    field_simp [h2δ]; ring
  · have ht : (∑ k : Fin (n + 1),
        if sharpLabel hn i (true, k) = 3 then sharpWeight n δ k else 0) = sharpWeight n δ b := by
      have hc : (∑ k : Fin (n + 1),
          if sharpLabel hn i (true, k) = 3 then sharpWeight n δ k else 0) =
            ∑ k : Fin (n + 1), if k = b then sharpWeight n δ k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ if_congr ?_ rfl rfl
        dsimp [sharpLabel, a, b]; split_ifs <;> simp_all
      rw [hc]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hf : (∑ k : Fin (n + 1),
        if sharpLabel hn i (false, k) = 3 then sharpWeight n δ k else 0) =
          (∑ k : Fin (n + 1), sharpWeight n δ k) - sharpWeight n δ a - sharpWeight n δ b := by
      rw [← sum_ite_ne_pair hab]
      refine Finset.sum_congr rfl fun k _ ↦ if_congr ?_ rfl rfl
      dsimp [sharpLabel, a, b]; split_ifs <;> simp_all
    rw [ht, hf, sum_sharpWeight, hwa, hwb]
    field_simp [h2δ]; ring

private lemma sharp_le_maxDiff {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ1 : 1 / 2 < δ)
    (b : Bool) (m : Fin n) :
    δ ≤ maxDiff (fun i (x : Bool × Fin (n + 1)) ↦ sharpVal δ (sharpLabel hn i x)) (b, m.succ) := by
  let Z : Fin n → (Bool × Fin (n + 1)) → ℝ := fun i x ↦ sharpVal δ (sharpLabel hn i x)
  change δ ≤ maxDiff Z (b, m.succ)
  let j : Fin n := cycPred hn m
  have hjm : j ≠ m := cycPred_ne_self hn m
  have hcyc : m.succ = (cycSucc hn j).succ := congrArg Fin.succ (cycSucc_cycPred hn m).symm
  have hZm : Z m (b, m.succ) = if b then 1 else 0 := by
    cases b <;> simp [Z, sharpLabel, sharpVal]
  have hZj : Z j (b, m.succ) = if b then 1 - δ else δ := by
    cases b <;> simp [Z, sharpLabel, hcyc, cycSucc_ne_self hn j, sharpVal]
  have habs : |Z m (b, m.succ) - Z j (b, m.succ)| = δ := by
    rw [hZm, hZj]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
      exact abs_of_pos (by linarith)
    · simp only [↓reduceIte, show (1 : ℝ) - (1 - δ) = δ by ring]
      exact abs_of_pos (by linarith)
  rcases lt_trichotomy m j with hlt | heq | hgt
  · rw [← habs]
    exact abs_sub_le_maxDiff Z (b, m.succ) hlt
  · exact absurd heq.symm hjm
  · rw [abs_sub_comm] at habs
    rw [← habs]
    exact abs_sub_le_maxDiff Z (b, m.succ) hgt

private lemma exists_sharp_witness_of_le_one {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) (hle1 : (n : ℝ) * (1 - δ) / (2 - δ) ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin n → Ω → ℝ),
      IsBoundedCardCoherent P 4 Z ∧
      (n : ℝ) * (1 - δ) / (2 - δ) ≤ P.real {ω | δ ≤ maxDiff Z ω} := by
  classical
  let s : Finset (Bool × Fin (n + 1)) := Finset.univ
  let p : Bool × Fin (n + 1) → ℝ := fun x ↦ sharpWeight n δ x.2
  have hp_nn : ∀ x ∈ s, 0 ≤ p x := fun x _ ↦ sharpWeight_nonneg hδ2 hle1 x.2
  have hp_sum : ∑ x ∈ s, p x = 1 := by
    dsimp [s, p]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, sum_sharpWeight]
    norm_num
  let P : @Measure (↥s) ⊤ := ProbabilityTheory.finsetWeightMeasure s p hp_nn hp_sum
  have hprob : @IsProbabilityMeasure (↥s) ⊤ P :=
    ProbabilityTheory.instIsProbabilityMeasureFinsetWeightMeasure s p hp_nn hp_sum
  let A : Set (↥s) := {ω | ω.1.1 = true}
  let Z : Fin n → ↥s → ℝ := fun i ω ↦ sharpVal δ (sharpLabel hn i ω.1)
  have hCoh : @IsCoherent (↥s) ⊤ P n Z := by
    refine @isCoherent_of_fintype_fibers (↥s) ⊤ (fun _ ↦ trivial) P hprob n
      (fun _ ↦ Fin 4) _ (fun i ω ↦ sharpLabel hn i ω.1) (fun _ ↦ sharpVal δ) A fun i l ↦ ?_
    have h1 : @Measure.real (↥s) ⊤ P {ω : ↥s | sharpLabel hn i ω.1 = l} =
        ∑ x ∈ s, if sharpLabel hn i x = l then p x else 0 :=
      finsetWeight_real_setOf s p hp_nn hp_sum (fun x ↦ sharpLabel hn i x = l)
    have h2 : @Measure.real (↥s) ⊤ P ({ω : ↥s | sharpLabel hn i ω.1 = l} ∩ A) =
        ∑ x ∈ s, if sharpLabel hn i x = l ∧ x.1 = true then p x else 0 :=
      finsetWeight_real_setOf s p hp_nn hp_sum (fun x ↦ sharpLabel hn i x = l ∧ x.1 = true)
    rw [h1, h2]
    exact sharp_fiber_balance hn hδ2 i l
  have hBC : @IsBoundedCardCoherent (↥s) ⊤ P 4 n Z := by
    refine (isBoundedCardCoherent_def (mΩ := ⊤) P 4 Z).mpr ⟨hCoh, fun i ↦ ?_⟩
    refine ⟨Finset.univ.image (sharpVal δ),
      Finset.card_image_le.trans_eq (Finset.card_fin 4),
      fun ω ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsub : ({ω : ↥s | ω.1.2 ≠ 0} : Set (↥s)) ⊆ {ω : ↥s | δ ≤ maxDiff Z ω} := by
    intro ω hne0
    change ω.1.2 ≠ 0 at hne0
    rcases hx : ω.1 with ⟨b, k⟩
    rw [hx] at hne0
    cases k using Fin.cases with
    | zero => exact absurd rfl hne0
    | succ m =>
        have hcomp : maxDiff Z ω =
            maxDiff (fun i (y : Bool × Fin (n + 1)) ↦ sharpVal δ (sharpLabel hn i y)) ω.1 :=
          maxDiff_comp (fun i (y : Bool × Fin (n + 1)) ↦ sharpVal δ (sharpLabel hn i y))
            Subtype.val ω
        change δ ≤ maxDiff Z ω
        rw [hcomp, hx]
        exact sharp_le_maxDiff hn hδ1 b m
  have hmass : @Measure.real (↥s) ⊤ P {ω : ↥s | ω.1.2 ≠ 0} = (n : ℝ) * (1 - δ) / (2 - δ) := by
    rw [finsetWeight_real_setOf s p hp_nn hp_sum (fun x ↦ x.2 ≠ 0)]
    dsimp [s, p]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ]
    simp only [not_true_eq_false, ↓reduceIte, zero_add, Fin.succ_ne_zero, not_false_eq_true,
      sharpWeight, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  refine ⟨↥s, ⊤, P, hprob, Z, hBC, ?_⟩
  rw [← hmass]
  have hfin : @IsFiniteMeasure (↥s) ⊤ P :=
    ⟨by rw [@measure_univ (↥s) ⊤ P hprob]; exact ENNReal.one_lt_top⟩
  exact @measureReal_mono (↥s) ⊤ P _ _ hsub (@measure_ne_top (↥s) ⊤ P hfin _)

/-- Sharpness attainment: for every `n ≥ 2` and `δ ∈ (1 / 2, 1]`, there exists a finite
probability space and a `4`-valued coherent `n`-tuple `Z` attaining
`P.real {ω | δ ≤ maxDiff Z ω} = min ((n : ℝ) * (1 - δ) / (2 - δ)) 1`. -/
theorem exists_boundedCardCoherent_maxDiff_ge_eq {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin n → Ω → ℝ),
      IsBoundedCardCoherent P 4 Z ∧
      P.real {ω | δ ≤ maxDiff Z ω} = min ((n : ℝ) * (1 - δ) / (2 - δ)) 1 := by
  have h_lower : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : Fin n → Ω → ℝ),
      IsBoundedCardCoherent P 4 Z ∧
      min ((n : ℝ) * (1 - δ) / (2 - δ)) 1 ≤ P.real {ω | δ ≤ maxDiff Z ω} := by
    rcases le_or_gt ((n : ℝ) * (1 - δ) / (2 - δ)) 1 with hle1 | hgt1
    · obtain ⟨Ω, mΩ, P, hprob, Z, hBC, hle⟩ := exists_sharp_witness_of_le_one hn hδ1 hδ2 hle1
      exact ⟨Ω, mΩ, P, hprob, Z, hBC, (min_le_left _ _).trans hle⟩
    · have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hn_ne : (n : ℝ) ≠ 0 := by linarith
      have h2δ_pos : (0 : ℝ) < 2 - δ := by linarith
      have hmul_gt : 2 - δ < (n : ℝ) * (1 - δ) := by linarith [(lt_div_iff₀ h2δ_pos).mp hgt1]
      let δ₀ : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 1)
      have hδ_lt : δ < δ₀ := by
        dsimp [δ₀]
        rw [lt_div_iff₀ hn1_pos]
        linarith
      have hδ₀_gt : 1 / 2 < δ₀ := hδ1.trans hδ_lt
      have hδ₀_le : δ₀ ≤ 1 := by
        dsimp [δ₀]
        rw [div_le_one hn1_pos]
        linarith
      have hδ₀_eq : (n : ℝ) * (1 - δ₀) / (2 - δ₀) = 1 := by
        dsimp [δ₀]
        have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
        have h1sub : 1 - ((n : ℝ) - 2) / ((n : ℝ) - 1) = 1 / ((n : ℝ) - 1) := by
          field_simp [hn1_ne]; ring
        have h2sub : 2 - ((n : ℝ) - 2) / ((n : ℝ) - 1) = (n : ℝ) / ((n : ℝ) - 1) := by
          field_simp [hn1_ne]; ring
        rw [h1sub, h2sub]
        field_simp [hn1_ne, hn_ne]
      obtain ⟨Ω, mΩ, P, hprob, Z, hBC, hle⟩ :=
        exists_sharp_witness_of_le_one hn hδ₀_gt hδ₀_le hδ₀_eq.le
      rw [hδ₀_eq] at hle
      have hsub : {ω : Ω | δ₀ ≤ maxDiff Z ω} ⊆ {ω : Ω | δ ≤ maxDiff Z ω} :=
        fun _ hω ↦ hδ_lt.le.trans hω
      refine ⟨Ω, mΩ, P, hprob, Z, hBC, ?_⟩
      exact (min_le_right _ _).trans (hle.trans (measureReal_mono hsub))
  obtain ⟨Ω, mΩ, P, hprob, Z, hBC, hlo⟩ := h_lower
  refine ⟨Ω, mΩ, P, hprob, Z, hBC, le_antisymm ?_ hlo⟩
  have hmem : P.real {ω | δ ≤ maxDiff Z ω} ≤ boundedCardProbSup n δ := by
    rw [boundedCardProbSup_def]
    exact le_csSup (boundedCardProbSup_bddAbove n δ) ⟨Ω, mΩ, P, hprob, 4, by omega, Z, hBC, rfl⟩
  exact hmem.trans (boundedCardProbSup_le_min hn hδ1 hδ2)

end Sharpness

/-! ### Exact Suprema and Individual Coherent Tail Inequalities -/

section MainResults

/-- Exact evaluation of the bounded-cardinality coherent tail supremum: for `n ≥ 2` and
`δ ∈ (1 / 2, 1]`, `boundedCardProbSup n δ = min ((n : ℝ) * (1 - δ) / (2 - δ)) 1`. -/
theorem boundedCardProbSup_eq {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    boundedCardProbSup n δ = min ((n : ℝ) * (1 - δ) / (2 - δ)) 1 := by
  apply le_antisymm (boundedCardProbSup_le_min hn hδ1 hδ2)
  obtain ⟨Ω, mΩ, P, hprob, Z, hBC, hZeq⟩ := exists_boundedCardCoherent_maxDiff_ge_eq hn hδ1 hδ2
  rw [← hZeq, boundedCardProbSup_def]
  exact le_csSup (boundedCardProbSup_bddAbove n δ) ⟨Ω, mΩ, P, hprob, 4, by omega, Z, hBC, rfl⟩

/-- Exact symmetrization identity: for `n ≥ 2` and `δ ∈ (1 / 2, 1]`, the bounded-cardinality
coherent tail supremum equals twice the symmetrized supremum `symmProbSup n δ`. -/
theorem boundedCardProbSup_eq_two_mul_symmProbSup {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    boundedCardProbSup n δ = 2 * symmProbSup n δ := by
  apply le_antisymm (cor_reduction n δ)
  rw [boundedCardProbSup_eq hn hδ1 hδ2]
  exact two_mul_symmProbSup_le hn hδ1 hδ2

/-- Exact evaluation of the symmetrized bounded-cardinality coherent tail supremum: for `n ≥ 2`
and `δ ∈ (1 / 2, 1]`, `symmProbSup n δ = (1 / 2) * min ((n : ℝ) * (1 - δ) / (2 - δ)) 1`. -/
theorem symmProbSup_eq {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    symmProbSup n δ = (1 / 2) * min ((n : ℝ) * (1 - δ) / (2 - δ)) 1 := by
  have h := boundedCardProbSup_eq_two_mul_symmProbSup hn hδ1 hδ2
  rw [boundedCardProbSup_eq hn hδ1 hδ2] at h
  linarith

/-- Sharp multi-agent contradictory prediction bound: for every `n ≥ 2` and threshold
`δ ∈ (1 / 2, 1]`, the supremum of `\mathbb{P}(\max_{1 \le i < j \le n} |X_i - X_j| \ge \delta)`
over all coherent `n`-tuples equals `\min\big(\frac{n(1 - \delta)}{2 - \delta},\, 1\big)`. -/
theorem thm_contrN {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    contradictoryProbSup n δ = min ((n : ℝ) * (1 - δ) / (2 - δ)) 1 :=
  prop_discr hn (fun _ ht ↦ boundedCardProbSup_eq hn ht.1 ht.2) δ ⟨hδ1, hδ2⟩

/-- Universe-polymorphic multi-agent coherent tail inequality: for any probability space
`(Ω, P)` in an arbitrary universe, any `n ≥ 2`, any coherent `n`-tuple `X`, and any threshold
`δ ∈ (1 / 2, 1]`, `P.real {ω | δ ≤ maxDiff X ω} ≤ min ((n : ℝ) * (1 - δ) / (2 - δ)) 1`. -/
theorem prob_maxDiff_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hX : IsCoherent P X) {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    P.real {ω | δ ≤ maxDiff X ω} ≤ min ((n : ℝ) * (1 - δ) / (2 - δ)) 1 := by
  let f : ℝ → ℝ := fun t ↦ min ((n : ℝ) * (1 - t) / (2 - t)) 1
  change P.real {ω | δ ≤ maxDiff X ω} ≤ f δ
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hcont : ContinuousAt f δ := by
    have hne : (2 : ℝ) - δ ≠ 0 := by linarith
    exact (((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt hne).min continuousAt_const)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨r, hr0, hr⟩ := hcont η hη
  let ε : ℝ := min (r / 2) ((δ - 1 / 2) / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (by linarith)
  have hε_lt : ε < δ - 1 / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hε_r : dist (δ - ε) δ < r := by
    rw [Real.dist_eq, show (δ - ε) - δ = -ε by ring, abs_neg, abs_of_pos hε0]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 / ε)
  have hm : 0 < m := Nat.cast_pos.mp ((div_pos two_pos hε0).trans hm_gt)
  have h2m : 2 * (1 / (m : ℝ)) ≤ ε := by
    rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hm), mul_comm]
    exact ((div_lt_iff₀ hε0).mp hm_gt).le
  obtain ⟨Y, hYbc, hXY⟩ := exists_boundedCardCoherent_approx P hX m hm
  have hae_sub : ({ω | δ ≤ maxDiff X ω} : Set Ω) ≤ᵐ[P] {ω | δ - ε ≤ maxDiff Y ω} := by
    filter_upwards [ae_all_iff.mpr hXY] with ω hω hδX
    have hmd := maxDiff_sub_maxDiff_le X Y ω (by positivity) hω
    linarith
  have hreal_le : P.real {ω | δ ≤ maxDiff X ω} ≤ P.real {ω | δ - ε ≤ maxDiff Y ω} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
  obtain ⟨Ω₀, mΩ₀, P₀, hprob₀, Y₀, hY₀bc, _, htail⟩ := exists_typeZero_coherent_eq_law P hYbc
  have hY₀_le : P₀.real {q | δ - ε ≤ maxDiff Y₀ q} ≤ boundedCardProbSup n (δ - ε) := by
    rw [boundedCardProbSup_def]
    exact le_csSup (boundedCardProbSup_bddAbove n (δ - ε))
      ⟨Ω₀, mΩ₀, P₀, hprob₀, m, hm, Y₀, hY₀bc, rfl⟩
  have hsup_eq : boundedCardProbSup n (δ - ε) = f (δ - ε) :=
    boundedCardProbSup_eq hn (by linarith) (by linarith)
  have hf_le : f (δ - ε) ≤ f δ + η := by
    have hdist := hr hε_r
    rw [Real.dist_eq] at hdist
    linarith [le_abs_self (f (δ - ε) - f δ)]
  calc P.real {ω | δ ≤ maxDiff X ω}
      ≤ P.real {ω | δ - ε ≤ maxDiff Y ω} := hreal_le
    _ = P₀.real {q | δ - ε ≤ maxDiff Y₀ q} := (htail (δ - ε)).symm
    _ ≤ boundedCardProbSup n (δ - ε) := hY₀_le
    _ = f (δ - ε) := hsup_eq
    _ ≤ f δ + η := hf_le

/-- Sharp two-agent contradictory prediction bound: for any threshold `δ ∈ (1 / 2, 1]`, the
supremum of `\mathbb{P}(|X_0 - X_1| \ge \delta)` over all coherent pairs equals
`\frac{2(1 - \delta)}{2 - \delta}`. -/
theorem thm_contr {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    contradictoryProbSup 2 δ = 2 * (1 - δ) / (2 - δ) := by
  rw [thm_contrN le_rfl hδ1 hδ2, Nat.cast_ofNat]
  refine min_eq_left ?_
  rw [div_le_one (by linarith : (0 : ℝ) < 2 - δ)]
  linarith

/-- Universe-polymorphic two-agent coherent tail inequality: for any probability space `(Ω, P)`
in an arbitrary universe, any coherent pair `(X, Y)` (`IsCoherent P ![X, Y]`), and any threshold
`δ ∈ (1 / 2, 1]`, `P.real {ω | δ ≤ |X ω - Y ω|} ≤ 2 * (1 - δ) / (2 - δ)`. -/
theorem prob_abs_sub_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IsCoherent P ![X, Y])
    {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ ≤ 1) :
    P.real {ω | δ ≤ |X ω - Y ω|} ≤ 2 * (1 - δ) / (2 - δ) := by
  have hset : {ω : Ω | δ ≤ |X ω - Y ω|} = {ω : Ω | δ ≤ maxDiff ![X, Y] ω} := by
    ext ω
    simp [maxDiff_fin_two]
  have hmin : min ((2 : ℝ) * (1 - δ) / (2 - δ)) 1 = 2 * (1 - δ) / (2 - δ) := by
    refine min_eq_left ?_
    rw [div_le_one (by linarith : (0 : ℝ) < 2 - δ)]
    linarith
  rw [hset, ← hmin]
  exact prob_maxDiff_ge_le P le_rfl hXY hδ1 hδ2

end MainResults

end Papers.arxiv_2211_02446
