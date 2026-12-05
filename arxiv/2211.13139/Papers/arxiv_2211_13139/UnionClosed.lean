module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Extension of a Method of
   Gilmer", arXiv:2211.13139, https://arxiv.org/abs/2211.13139. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import Papers.arxiv_2211_13139.BinaryChainRule
public import Papers.arxiv_2211_13139.MainLemma

/-!
# Section 1 Entropy Inequalities, Union-Closed Sets Bound, and Discrepancy Witnesses

Formalization of Section 1 and the Abstract conditional-entropy bound of Luke Pebody's *Extension
of a method of Gilmer* (`arXiv:2211.13139v1`, `GilmerPaper.tex`), together with formal
counterexamples for the three discrepancies noted in Sections 1 and 4 of `GilmerPaper.tex` and
non-degenerate positive witnesses. All results hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_13139.shannonEntropyRVReal_union_ge_strong_fin`,
  `shannonEntropyRVReal_union_ge_strong`, `shannonEntropyRVReal_union_ge`, and
  `shannonEntropyRVReal_union_ge_fin`: strong repaired (`H(2α - α^2) / H(α)`) and literal printed
  (`H(α^2) / H(α)`) forms of `\label{T:main}` for i.i.d. random subsets of `Fin n` and of any
  finite type `ι`.
* `Papers.arxiv_2211_13139.pmfShannonEntropyReal_union_ge_strong`,
  `pmfShannonEntropyReal_union_ge`, `pmfShannonEntropyReal_union_ge_strong_fin`, and
  `pmfShannonEntropyReal_union_ge_fin`: `PMF (Finset ι)` and `PMF (Finset (Fin n))` forms of
  `\label{T:main}`.
* `Papers.arxiv_2211_13139.condEntropyRVReal_bool_or_ge`: conditional-entropy lower bound
  for Boolean OR of i.i.d. pairs `(X₁, S₁)` and `(X₂, S₂)` matching the Abstract
  (`GilmerPaper.tex:35-38`).
* `Papers.arxiv_2211_13139.exists_mem_card_filter_ge_of_unionClosed`,
  `exists_mem_freq_ge_of_unionClosed`, and `exists_mem_card_filter_ge_of_unionClosed_fin`:
  union-closed sets theorem (`(3 - √5) / 2` bound on `Finset.memberFreq`) for any nonempty
  `Finset.IsUnionClosed` family `F ≠ {∅}`.
* `Papers.arxiv_2211_13139.exists_unionClosed_singleton_empty_counterexample`,
  `exists_counterexample_tmain_strict_ineq`, and `not_differentiableWithinAt_binEntropyDiv_one`:
  counterexamples for the three wording discrepancies in Sections 1 and 4 of `GilmerPaper.tex`.
* `Papers.arxiv_2211_13139.exists_nondegenerate_tmain_witness` and
  `exists_nondegenerate_unionClosed_witness`: unconditional positive joint-hypothesis witnesses for
  the entropy inequalities and union-closed frequency bounds.

## Source correspondence

* `GilmerPaper.tex` (`arXiv:2211.13139v1`):
  * Abstract (`GilmerPaper.tex:35-38`): `condEntropyRVReal_bool_or_ge`.
  * Section 1, `\label{T:main}` (`GilmerPaper.tex:43-47` & `72-74`):
    `shannonEntropyRVReal_union_ge_strong_fin`, `shannonEntropyRVReal_union_ge_strong`,
    `shannonEntropyRVReal_union_ge`, `shannonEntropyRVReal_union_ge_fin`,
    `pmfShannonEntropyReal_union_ge_strong`, `pmfShannonEntropyReal_union_ge`,
    `pmfShannonEntropyReal_union_ge_strong_fin`, `pmfShannonEntropyReal_union_ge_fin`.
  * Section 1, second theorem (`GilmerPaper.tex:50-54`, proof `56-63`):
    `exists_mem_card_filter_ge_of_unionClosed`, `exists_mem_freq_ge_of_unionClosed`,
    `exists_mem_card_filter_ge_of_unionClosed_fin`.

## Formalization notes

* `GilmerPaper.tex:43-47` & `59-60`: `\label{T:main}` prints `(H(α^2) / H(α)) * H(A)` in place
  of the stronger factor `(H(2α - α^2) / H(α)) * H(A)` yielded by `\label{L:main}`; since
  `H(α^2) / H(α) < 1` on `(0, (3 - √5)/2]`, the printed factor cannot imply `> H(A)` at
  `GilmerPaper.tex:60` (witnessed by `exists_counterexample_tmain_strict_ineq`).
* `GilmerPaper.tex:50-54`: the union-closed sets theorem omits the hypothesis `F ≠ {∅}`
  (witnessed by `exists_unionClosed_singleton_empty_counterexample`).
* `GilmerPaper.tex:116-118`: the inverse derivative formula `1 / f'(g(y))` fails at `y = 0`,
  where `g(0) = 1` and `f(x) = H(x) / x` has slope tending to `-∞` as `x → 1⁻`
  (witnessed by `not_differentiableWithinAt_binEntropyDiv_one`).
-/

public section

namespace Papers.arxiv_2211_13139

open Filter Set Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

section MainEntropyInequality

/-- Strong repaired version of `\label{T:main}` for i.i.d. random subsets of `Fin n`:
`H(A ∪ B) ≥ (H(2α - α^2) / H(α)) * H(A)`. -/
theorem shannonEntropyRVReal_union_ge_strong_fin
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → Finset (Fin n)} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hind : A ⟂ᵢ[P] B) (hid : IdentDistrib A B P P)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmem : ∀ i : Fin n, P.real {ω | i ∈ A ω} ≤ α) :
    Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α *
        InformationTheory.shannonEntropyRVReal A P ≤
      InformationTheory.shannonEntropyRVReal (fun ω ↦ A ω ∪ B ω) P := by
  have hAB : AEMeasurable (fun ω ↦ A ω ∪ B ω) P :=
    (Measurable.of_discrete
      (f := fun z : Finset (Fin n) × Finset (Fin n) ↦ z.1 ∪ z.2)).comp_aemeasurable
      (hA.prodMk hB)
  rw [shannonEntropyRVReal_finset_fin_eq_sum_condEntropy hA,
    shannonEntropyRVReal_finset_fin_eq_sum_condEntropy hAB, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  obtain ⟨p, v, hp₀, hp₁, hv, hmean, hcondA, hcondAB⟩ :=
    condEntropyRVReal_union_coord_reduction hA hB hind hid k
  have hmain := sum_binEntropy_union_prob_ge hp₀ hp₁ hv hα₀ hα₁ (hmean.trans_le (hmem k))
  rw [← hcondA] at hmain
  exact hmain.trans hcondAB

/-- Strong repaired version of `\label{T:main}` for i.i.d. random subsets of any finite type
`ι`. -/
theorem shannonEntropyRVReal_union_ge_strong
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → Finset ι} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hind : A ⟂ᵢ[P] B) (hid : IdentDistrib A B P P)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmem : ∀ i : ι, P.real {ω | i ∈ A ω} ≤ α) :
    Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α *
        InformationTheory.shannonEntropyRVReal A P ≤
      InformationTheory.shannonEntropyRVReal (fun ω ↦ A ω ∪ B ω) P := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let _ : MeasurableSpace (Finset (Fin (Fintype.card ι))) := ⊤
  have _ : MeasurableSingletonClass (Finset (Fin (Fintype.card ι))) := ⟨fun _ ↦ trivial⟩
  let em : Finset ι ≃ᵐ Finset (Fin (Fintype.card ι)) :=
    { toFun := fun s ↦ s.map e.toEmbedding
      invFun := fun t ↦ t.map e.symm.toEmbedding
      left_inv := fun s ↦ by ext x; simp
      right_inv := fun t ↦ by ext k; simp
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hAB : AEMeasurable (fun ω ↦ A ω ∪ B ω) P :=
    (Measurable.of_discrete
      (f := fun z : Finset ι × Finset ι ↦ z.1 ∪ z.2)).comp_aemeasurable (hA.prodMk hB)
  have hA' : AEMeasurable (em ∘ A) P := em.measurable.comp_aemeasurable hA
  have hB' : AEMeasurable (em ∘ B) P := em.measurable.comp_aemeasurable hB
  have hind' : (em ∘ A) ⟂ᵢ[P] (em ∘ B) := hind.comp em.measurable em.measurable
  have hid' : IdentDistrib (em ∘ A) (em ∘ B) P P := hid.comp em.measurable
  have hmem' : ∀ k : Fin (Fintype.card ι), P.real {ω | k ∈ (em ∘ A) ω} ≤ α := fun k ↦ by
    have hset : {ω | k ∈ (em ∘ A) ω} = {ω | e.symm k ∈ A ω} := by ext ω; simp [em]
    rw [hset]
    exact hmem (e.symm k)
  have hfin := shannonEntropyRVReal_union_ge_strong_fin hA' hB' hind' hid' hα₀ hα₁ hmem'
  have hcomp : (fun ω ↦ (em ∘ A) ω ∪ (em ∘ B) ω) = em ∘ (fun ω ↦ A ω ∪ B ω) := by
    ext ω k; simp [em]
  rw [hcomp, InformationTheory.shannonEntropyRVReal_comp_equiv em hA,
    InformationTheory.shannonEntropyRVReal_comp_equiv em hAB] at hfin
  exact hfin

/-- Literal weaker inequality printed in `\label{T:main}`, following from
`shannonEntropyRVReal_union_ge_strong` because `H(α^2) / H(α) < 1 ≤ H(2α - α^2) / H(α)`. -/
theorem shannonEntropyRVReal_union_ge
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → Finset ι} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hind : A ⟂ᵢ[P] B) (hid : IdentDistrib A B P P)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmem : ∀ i : ι, P.real {ω | i ∈ A ω} ≤ α) :
    Real.binEntropy (α ^ 2) / Real.binEntropy α *
        InformationTheory.shannonEntropyRVReal A P ≤
      InformationTheory.shannonEntropyRVReal (fun ω ↦ A ω ∪ B ω) P := by
  have hstrong := shannonEntropyRVReal_union_ge_strong hA hB hind hid hα₀ hα₁ hmem
  have hlt : Real.binEntropy (α ^ 2) / Real.binEntropy α < 1 :=
    binEntropy_sq_div_lt_one ⟨hα₀, hα₁⟩
  have hge : 1 ≤ Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α :=
    one_le_binEntropy_two_mul_sub_sq_div ⟨hα₀, hα₁⟩
  have _ : IsProbabilityMeasure (P.map A) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hA MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hnn : 0 ≤ InformationTheory.shannonEntropyRVReal A P :=
    InformationTheory.shannonEntropyReal_nonneg (P.map A)
  exact (mul_le_mul_of_nonneg_right (hlt.le.trans hge) hnn).trans hstrong

/-- Specialization of the literal printed inequality `\label{T:main}` to `Fin n`. -/
theorem shannonEntropyRVReal_union_ge_fin
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → Finset (Fin n)} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hind : A ⟂ᵢ[P] B) (hid : IdentDistrib A B P P)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmem : ∀ i : Fin n, P.real {ω | i ∈ A ω} ≤ α) :
    Real.binEntropy (α ^ 2) / Real.binEntropy α *
        InformationTheory.shannonEntropyRVReal A P ≤
      InformationTheory.shannonEntropyRVReal (fun ω ↦ A ω ∪ B ω) P :=
  shannonEntropyRVReal_union_ge hA hB hind hid hα₀ hα₁ hmem

private lemma toMeasure_prod_eq_prod_toMeasure {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : PMF α) (ν : PMF β) :
    (μ.prod ν).toMeasure = μ.toMeasure.prod ν.toMeasure := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  rcases z with ⟨a, b⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Strong repaired `\label{T:main}` for a `PMF (Finset ι)`. -/
theorem pmfShannonEntropyReal_union_ge_strong
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF (Finset ι))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmem : ∀ i : ι, ∑ S : Finset ι with i ∈ S, (μ S).toReal ≤ α) :
    Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α *
        InformationTheory.pmfShannonEntropyReal μ ≤
      InformationTheory.pmfShannonEntropyReal
        ((μ.prod μ).map fun z : Finset ι × Finset ι ↦ z.1 ∪ z.2) := by
  let _ : MeasurableSpace (Finset ι) := ⊤
  have _ : MeasurableSingletonClass (Finset ι) := ⟨fun _ ↦ trivial⟩
  let P : Measure (Finset ι × Finset ι) := μ.toMeasure.prod μ.toMeasure
  have hA : AEMeasurable (Prod.fst : Finset ι × Finset ι → Finset ι) P :=
    measurable_fst.aemeasurable
  have hB : AEMeasurable (Prod.snd : Finset ι × Finset ι → Finset ι) P :=
    measurable_snd.aemeasurable
  have hind : (Prod.fst : Finset ι × Finset ι → Finset ι) ⟂ᵢ[P] Prod.snd := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1 : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (Finset ι)) := by ext z; simp
    have h2 : Prod.snd ⁻¹' t = (Set.univ : Set (Finset ι)) ×ˢ t := by ext z; simp
    have h12 : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by ext z; simp
    rw [h12, h1, h2]
    dsimp only [P]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
  have hfst : P.map Prod.fst = μ.toMeasure := by simp [P]
  have hsnd : P.map Prod.snd = μ.toMeasure := by simp [P]
  have hid : IdentDistrib (Prod.fst : Finset ι × Finset ι → Finset ι) Prod.snd P P :=
    ⟨hA, hB, by rw [hfst, hsnd]⟩
  have hmem' : ∀ i : ι, P.real {ω : Finset ι × Finset ι | i ∈ ω.1} ≤ α := fun i ↦ by
    have hpre : {ω : Finset ι × Finset ι | i ∈ ω.1} =
        Prod.fst ⁻¹' {S : Finset ι | i ∈ S} := rfl
    have hm : MeasurableSet ({S : Finset ι | i ∈ S} : Set (Finset ι)) := trivial
    have hreal : P.real {ω : Finset ι × Finset ι | i ∈ ω.1} =
        ∑ S : Finset ι with i ∈ S, (μ S).toReal := by
      rw [hpre, Measure.real, ← Measure.map_apply measurable_fst hm, hfst,
        show ({S : Finset ι | i ∈ S} : Set (Finset ι)) =
          ((Finset.univ.filter fun S : Finset ι ↦ i ∈ S : Finset (Finset ι)) :
            Set (Finset ι)) by ext S; simp,
        ← sum_measure_singleton]
      rw [ENNReal.toReal_sum fun S _ ↦ by
        rw [μ.toMeasure_apply_singleton S (measurableSet_singleton S)]
        exact μ.apply_ne_top S]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [μ.toMeasure_apply_singleton S (measurableSet_singleton S)]
    exact hreal.le.trans (hmem i)
  have hrv := shannonEntropyRVReal_union_ge_strong hA hB hind hid hα₀ hα₁ hmem'
  have hA_ent : InformationTheory.shannonEntropyRVReal
      (Prod.fst : Finset ι × Finset ι → Finset ι) P =
      InformationTheory.pmfShannonEntropyReal μ := by
    rw [InformationTheory.shannonEntropyRVReal_def, hfst,
      InformationTheory.shannonEntropyReal_toMeasure]
  have hAB_ent : InformationTheory.shannonEntropyRVReal
      (fun ω : Finset ι × Finset ι ↦ ω.1 ∪ ω.2) P =
      InformationTheory.pmfShannonEntropyReal
        ((μ.prod μ).map fun z : Finset ι × Finset ι ↦ z.1 ∪ z.2) := by
    have hP : P = (μ.prod μ).toMeasure := (toMeasure_prod_eq_prod_toMeasure μ μ).symm
    rw [InformationTheory.shannonEntropyRVReal_def, hP,
      PMF.toMeasure_map _ _ Measurable.of_discrete,
      InformationTheory.shannonEntropyReal_toMeasure]
  rwa [hA_ent, hAB_ent] at hrv

/-- Literal weaker `\label{T:main}` for a `PMF (Finset ι)`. -/
theorem pmfShannonEntropyReal_union_ge
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF (Finset ι))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmem : ∀ i : ι, ∑ S : Finset ι with i ∈ S, (μ S).toReal ≤ α) :
    Real.binEntropy (α ^ 2) / Real.binEntropy α *
        InformationTheory.pmfShannonEntropyReal μ ≤
      InformationTheory.pmfShannonEntropyReal
        ((μ.prod μ).map fun z : Finset ι × Finset ι ↦ z.1 ∪ z.2) := by
  have hstrong := pmfShannonEntropyReal_union_ge_strong μ hα₀ hα₁ hmem
  have hlt : Real.binEntropy (α ^ 2) / Real.binEntropy α < 1 :=
    binEntropy_sq_div_lt_one ⟨hα₀, hα₁⟩
  have hge : 1 ≤ Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α :=
    one_le_binEntropy_two_mul_sub_sq_div ⟨hα₀, hα₁⟩
  have hnn : 0 ≤ InformationTheory.pmfShannonEntropyReal μ :=
    InformationTheory.pmfShannonEntropyReal_nonneg μ
  exact (mul_le_mul_of_nonneg_right (hlt.le.trans hge) hnn).trans hstrong

/-- Specialization of `pmfShannonEntropyReal_union_ge_strong` to `PMF (Finset (Fin n))`. -/
theorem pmfShannonEntropyReal_union_ge_strong_fin
    {n : ℕ} (μ : PMF (Finset (Fin n)))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmem : ∀ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S, (μ S).toReal ≤ α) :
    Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α *
        InformationTheory.pmfShannonEntropyReal μ ≤
      InformationTheory.pmfShannonEntropyReal
        ((μ.prod μ).map fun z : Finset (Fin n) × Finset (Fin n) ↦ z.1 ∪ z.2) :=
  pmfShannonEntropyReal_union_ge_strong μ hα₀ hα₁ hmem

/-- Specialization of `pmfShannonEntropyReal_union_ge` to `PMF (Finset (Fin n))`. -/
theorem pmfShannonEntropyReal_union_ge_fin
    {n : ℕ} (μ : PMF (Finset (Fin n)))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmem : ∀ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S, (μ S).toReal ≤ α) :
    Real.binEntropy (α ^ 2) / Real.binEntropy α *
        InformationTheory.pmfShannonEntropyReal μ ≤
      InformationTheory.pmfShannonEntropyReal
        ((μ.prod μ).map fun z : Finset (Fin n) × Finset (Fin n) ↦ z.1 ∪ z.2) :=
  pmfShannonEntropyReal_union_ge μ hα₀ hα₁ hmem

/-- Abstract conditional-entropy lower bound matching the Abstract (`GilmerPaper.tex:35-38`):
for i.i.d. pairs `(X₁, S₁)` and `(X₂, S₂)` with `X₁, X₂ : Ω → Bool` and finite-valued
`S₁, S₂ : Ω → ι`, `H(X₁ ∨ X₂ | S₁, S₂) ≥ (H(2α - α^2) / H(α)) * H(X₁ | S₁)` whenever
`P(X₁ = true) ≤ α` for `0 < α ≤ (3 - √5) / 2`. -/
theorem condEntropyRVReal_bool_or_ge
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → Bool} {S₁ S₂ : Ω → ι}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hS₁ : AEMeasurable S₁ P) (hS₂ : AEMeasurable S₂ P)
    (hind : (fun ω ↦ (X₁ ω, S₁ ω)) ⟂ᵢ[P] (fun ω ↦ (X₂ ω, S₂ ω)))
    (hid : IdentDistrib (fun ω ↦ (X₁ ω, S₁ ω)) (fun ω ↦ (X₂ ω, S₂ ω)) P P)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ (3 - Real.sqrt 5) / 2)
    (hmean : P.real {ω | X₁ ω = true} ≤ α) :
    Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α *
        InformationTheory.condEntropyRVReal X₁ S₁ P ≤
      InformationTheory.condEntropyRVReal
        (fun ω ↦ X₁ ω || X₂ ω) (fun ω ↦ (S₁ ω, S₂ ω)) P := by
  obtain ⟨p, v, hp₀, hp₁, hv, hsum, hcond₁, hcondOr⟩ :=
    condEntropyRVReal_bool_or_reduction hX₁ hX₂ hS₁ hS₂ hind hid
  have hmain := sum_binEntropy_union_prob_ge hp₀ hp₁ hv hα₀ hα₁ (hsum.trans_le hmean)
  rw [← hcond₁, hcondOr] at hmain
  exact hmain

end MainEntropyInequality

section UnionClosedSets

private lemma pmfShannonEntropyReal_le_log_card_of_support_subset
    {α : Type*} [Fintype α]
    {q : PMF α} {F : Finset α} (hsupp : q.support ⊆ (F : Set α)) :
    InformationTheory.pmfShannonEntropyReal q ≤ Real.log (F.card : ℝ) := by
  classical
  have hq0 : ∀ x : α, x ∉ F → q x = 0 := fun x hx ↦
    (q.apply_eq_zero_iff x).2 fun hmem ↦ hx (hsupp hmem)
  have hsum_sub : ∑ x : ↥F, q x.1 = 1 := by
    rw [Finset.sum_coe_sort F (fun x ↦ q x)]
    have huniv : ∑ x ∈ F, q x = ∑ x : α, q x :=
      Finset.sum_subset (Finset.subset_univ F) fun x _ hx ↦ hq0 x hx
    rw [huniv]
    exact (tsum_fintype fun x ↦ q x).symm.trans q.tsum_coe
  let q' : PMF ↥F := PMF.ofFintype (fun x : ↥F ↦ q x.1) hsum_sub
  have hmap : q'.map Subtype.val = q := by
    ext x
    rw [PMF.map_apply, tsum_fintype]
    by_cases hx : x ∈ F
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp [q']
      · intro y _ hy
        simp [show x ≠ y.1 from fun h ↦ hy (Subtype.ext h.symm)]
      · simp
    · rw [Finset.sum_eq_zero]
      · exact (hq0 x hx).symm
      · intro y _
        simp [show x ≠ y.1 from fun h ↦ hx (h ▸ y.2)]
  rw [← hmap, InformationTheory.pmfShannonEntropyReal_map_of_injective q' Subtype.val_injective]
  have hle := InformationTheory.pmfShannonEntropyReal_le_log_card q'
  rwa [Fintype.card_coe] at hle

/-- Union-closed sets theorem (repaired to exclude `F = {∅}`): in any nonempty union-closed
family `F : Finset (Finset ι)` other than `{∅}`, some element `i : ι` has member frequency
`F.memberFreq i` at least `(3 - √5) / 2 * F.card`. -/
theorem exists_mem_card_filter_ge_of_unionClosed
    {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : Finset (Finset ι)} (hne : F.Nonempty) (hns : F ≠ {∅})
    (huc : PaperLib.Finset.IsUnionClosed F) :
    ∃ i : ι, (3 - Real.sqrt 5) / 2 * (F.card : ℝ) ≤
      (PaperLib.Finset.memberFreq F i : ℝ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard_pos : 0 < F.card := hne.card_pos
  rcases Nat.eq_or_lt_of_le hcard_pos with hcard1 | hcard2
  · obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp hcard1.symm
    have hSne : S ≠ ∅ := fun hS ↦ hns (by simp [hS])
    obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    refine ⟨i, ?_⟩
    have hfilt : ({S} : Finset (Finset ι)).filter (fun T ↦ i ∈ T) = {S} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ hiS⟩⟩
    have hsqrt5 : 1 < Real.sqrt 5 := lt_sqrt_of_sq_lt (by norm_num)
    have hle1 : (3 - Real.sqrt 5) / 2 ≤ 1 := by linarith
    rw [PaperLib.Finset.memberFreq_def]
    simp [hfilt, hle1]
  · have hne_ι : Nonempty ι := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hsub : F.card ≤ 1 := Finset.card_le_one.mpr fun A _ B _ ↦ Subsingleton.elim A B
      omega
    have hcard_ne0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hsum_one : ∑ S : Finset ι, (if S ∈ F then (F.card : ℝ≥0∞)⁻¹ else 0) = 1 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel hcard_ne0 (ENNReal.natCast_ne_top _)
    let μ : PMF (Finset ι) := PMF.ofFintype
      (fun S ↦ if S ∈ F then (F.card : ℝ≥0∞)⁻¹ else 0) hsum_one
    have hcard_rpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hcard_rgt1 : (1 : ℝ) < (F.card : ℝ) := by exact_mod_cast hcard2
    have hμ_ent : InformationTheory.pmfShannonEntropyReal μ = Real.log (F.card : ℝ) := by
      rw [InformationTheory.pmfShannonEntropyReal_def]
      have hterm : ∀ S : Finset ι,
          Real.negMulLog (μ S).toReal =
            if S ∈ F then (F.card : ℝ)⁻¹ * Real.log (F.card : ℝ) else 0 := fun S ↦ by
        by_cases hSF : S ∈ F
        · simp only [μ, PMF.ofFintype_apply, hSF, ↓reduceIte, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, Real.negMulLog, Real.log_inv]
          ring
        · simp [μ, hSF]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hcard_rpos.ne', one_mul]
    have hμ_pos : 0 < InformationTheory.pmfShannonEntropyReal μ := by
      rw [hμ_ent]; exact Real.log_pos hcard_rgt1
    let q : PMF (Finset ι) := (μ.prod μ).map fun z : Finset ι × Finset ι ↦ z.1 ∪ z.2
    have hsupp : q.support ⊆ (F : Set (Finset ι)) := by
      intro S hS
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hS
      rw [PMF.mem_support_iff, PMF.prod_apply, mul_ne_zero_iff] at hz
      have hz1 : z.1 ∈ F := by by_contra h1; exact hz.1 (by simp [μ, h1])
      have hz2 : z.2 ∈ F := by by_contra h2; exact hz.2 (by simp [μ, h2])
      exact (PaperLib.Finset.isUnionClosed_iff.mp huc) z.1 hz1 z.2 hz2
    have hq_le : InformationTheory.pmfShannonEntropyReal q ≤
        InformationTheory.pmfShannonEntropyReal μ := by
      rw [hμ_ent]; exact pmfShannonEntropyReal_le_log_card_of_support_subset hsupp
    by_contra! hnot
    let m : ℕ := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ PaperLib.Finset.memberFreq F i)
    have hm_pos : 0 < m := by
      have hex_ne : ∃ S ∈ F, S ≠ ∅ := by
        by_contra! hall
        have hsub : F.card ≤ 1 :=
          Finset.card_le_one.mpr fun A hA B hB ↦ (hall A hA).trans (hall B hB).symm
        omega
      obtain ⟨S, hSF, hSne⟩ := hex_ne
      obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      have hle : PaperLib.Finset.memberFreq F i ≤ m :=
        Finset.le_sup' (fun j : ι ↦ PaperLib.Finset.memberFreq F j) (Finset.mem_univ i)
      rw [PaperLib.Finset.memberFreq_def] at hle
      exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, hiS⟩⟩) hle
    let α : ℝ := (m : ℝ) / (F.card : ℝ)
    have hα₀ : 0 < α := div_pos (Nat.cast_pos.mpr hm_pos) hcard_rpos
    have hα₁ : α < (3 - Real.sqrt 5) / 2 := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : ι ↦ PaperLib.Finset.memberFreq F i)
      have hm_lt : (m : ℝ) < (3 - Real.sqrt 5) / 2 * (F.card : ℝ) := by
        dsimp only [m]; rw [hi₀]; exact hnot i₀
      exact (div_lt_iff₀ hcard_rpos).mpr hm_lt
    have hmem : ∀ i : ι, ∑ S : Finset ι with i ∈ S, (μ S).toReal ≤ α := fun i ↦ by
      have hterm' : ∀ S : Finset ι,
          (if i ∈ S then (μ S).toReal else 0) =
            if S ∈ F.filter (fun T ↦ i ∈ T) then (F.card : ℝ)⁻¹ else 0 := fun S ↦ by
        by_cases hSF : S ∈ F <;> by_cases hiS : i ∈ S <;> simp [μ, hSF, hiS]
      have hsum_eq : ∑ S : Finset ι with i ∈ S, (μ S).toReal =
          (PaperLib.Finset.memberFreq F i : ℝ) / (F.card : ℝ) := by
        rw [PaperLib.Finset.memberFreq_def, Finset.sum_filter]
        simp_rw [hterm', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          div_eq_mul_inv]
      rw [hsum_eq]
      have hle_m : (PaperLib.Finset.memberFreq F i : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Finset.le_sup'
          (fun j : ι ↦ PaperLib.Finset.memberFreq F j) (Finset.mem_univ i)
      exact div_le_div_of_nonneg_right hle_m hcard_rpos.le
    have hmain := pmfShannonEntropyReal_union_ge_strong μ hα₀ hα₁.le hmem
    have hratio := one_lt_binEntropy_two_mul_sub_sq_div ⟨hα₀, hα₁⟩
    have hstrict : InformationTheory.pmfShannonEntropyReal μ <
        InformationTheory.pmfShannonEntropyReal q :=
      (lt_mul_of_one_lt_left hμ_pos hratio).trans_le hmain
    exact not_lt_of_ge hq_le hstrict

/-- Fraction form of the union-closed sets theorem (repaired to exclude `F = {∅}`). -/
theorem exists_mem_freq_ge_of_unionClosed
    {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : Finset (Finset ι)} (hne : F.Nonempty) (hns : F ≠ {∅})
    (huc : PaperLib.Finset.IsUnionClosed F) :
    ∃ i : ι, (3 - Real.sqrt 5) / 2 ≤
      (PaperLib.Finset.memberFreq F i : ℝ) / (F.card : ℝ) := by
  obtain ⟨i, hi⟩ := exists_mem_card_filter_ge_of_unionClosed hne hns huc
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact ⟨i, (le_div_iff₀ hpos).mpr hi⟩

/-- Specialization of `exists_mem_card_filter_ge_of_unionClosed` to `Fin n`. -/
theorem exists_mem_card_filter_ge_of_unionClosed_fin
    {n : ℕ} {F : Finset (Finset (Fin n))} (hne : F.Nonempty) (hns : F ≠ {∅})
    (huc : PaperLib.Finset.IsUnionClosed F) :
    ∃ i : Fin n, (3 - Real.sqrt 5) / 2 * (F.card : ℝ) ≤
      (PaperLib.Finset.memberFreq F i : ℝ) :=
  exists_mem_card_filter_ge_of_unionClosed hne hns huc

end UnionClosedSets

section DiscrepancyCounterexamples

/-- Counterexample showing that `F = {∅}` satisfies nonemptiness and `Finset.IsUnionClosed` yet
fails the `(3 - √5) / 2` frequency lower bound. -/
theorem exists_unionClosed_singleton_empty_counterexample :
    ∃ F : Finset (Finset (Fin 1)), F.Nonempty ∧ PaperLib.Finset.IsUnionClosed F ∧
      ∀ i : Fin 1, ¬ ((3 - Real.sqrt 5) / 2 * (F.card : ℝ) ≤
        (PaperLib.Finset.memberFreq F i : ℝ)) := by
  refine ⟨{(∅ : Finset (Fin 1))}, Finset.singleton_nonempty ∅,
    PaperLib.Finset.isUnionClosed_singleton ∅, fun i hle ↦ ?_⟩
  have hfilt : ({(∅ : Finset (Fin 1))} : Finset (Finset (Fin 1))).filter (fun S ↦ i ∈ S) = ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact Finset.notMem_empty i
  have hsqrt5 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [PaperLib.Finset.memberFreq_def, hfilt] at hle
  simp only [Finset.card_singleton, Nat.cast_one, mul_one,
    Finset.card_empty, Nat.cast_zero] at hle
  linarith

/-- Counterexample witnessing that the printed weaker RHS `(H(α^2) / H(α)) * H(A)` is strictly
smaller than `H(A)` (both in natural-log nats and in base-2 bits) at `α = 1 / 3` and
`μ = (2/3) δ_∅ + (1/3) δ_{0}`. -/
theorem exists_counterexample_tmain_strict_ineq :
    ∃ (μ : PMF (Finset (Fin 1))) (α : ℝ),
      α ∈ Set.Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2) ∧
      (∀ i : Fin 1, ∑ S : Finset (Fin 1) with i ∈ S, (μ S).toReal ≤ α) ∧
      0 < InformationTheory.pmfShannonEntropyReal μ ∧
      Real.binEntropy (α ^ 2) / Real.binEntropy α *
          InformationTheory.pmfShannonEntropyReal μ <
        InformationTheory.pmfShannonEntropyReal μ ∧
      (let H₂ : ℝ → ℝ := fun t ↦ Real.binEntropy t / Real.log 2
       let S₂ : ℝ := InformationTheory.pmfShannonEntropyReal μ / Real.log 2
       0 < S₂ ∧ H₂ (α ^ 2) / H₂ α * S₂ < S₂) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hne0 : (∅ : Finset (Fin 1)) ≠ {0} := by decide
  have hsum_one : ∑ S : Finset (Fin 1),
      (if S = ∅ then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) = 1 := by
    rw [huniv, Finset.sum_pair hne0]
    simp only [↓reduceIte, hne0.symm]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let μ : PMF (Finset (Fin 1)) := PMF.ofFintype
    (fun S ↦ if S = ∅ then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) hsum_one
  have hsqrt5 : Real.sqrt 5 < 7 / 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) ((3 - Real.sqrt 5) / 2) :=
    ⟨by norm_num, by linarith⟩
  have hmem : ∀ i : Fin 1, ∑ S : Finset (Fin 1) with i ∈ S, (μ S).toReal ≤ 1 / 3 := fun i ↦ by
    fin_cases i
    change ∑ S : Finset (Fin 1) with (0 : Fin 1) ∈ S, (μ S).toReal ≤ 1 / 3
    have hfilt : (Finset.univ.filter fun S : Finset (Fin 1) ↦ (0 : Fin 1) ∈ S) = {{0}} := by
      decide
    rw [hfilt, Finset.sum_singleton]
    simp [μ, hne0.symm]
  have hμ_empty : (μ ∅).toReal = 2 / 3 := by simp [μ]; norm_num
  have hμ_zero : (μ {0}).toReal = 1 / 3 := by simp [μ, hne0.symm]
  have hμ_ent : InformationTheory.pmfShannonEntropyReal μ = Real.binEntropy (1 / 3) := by
    rw [InformationTheory.pmfShannonEntropyReal_def, huniv, Finset.sum_pair hne0, hμ_empty,
      hμ_zero, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
    norm_num
  have hμ_pos : 0 < InformationTheory.pmfShannonEntropyReal μ := by
    rw [hμ_ent]; exact Real.binEntropy_pos (by norm_num) (by norm_num)
  have hlt : Real.binEntropy ((1 / 3 : ℝ) ^ 2) / Real.binEntropy (1 / 3) < 1 :=
    binEntropy_sq_div_lt_one ⟨hα.1, hα.2.le⟩
  have hnat : Real.binEntropy ((1 / 3 : ℝ) ^ 2) / Real.binEntropy (1 / 3) *
      InformationTheory.pmfShannonEntropyReal μ <
      InformationTheory.pmfShannonEntropyReal μ :=
    mul_lt_of_lt_one_left hμ_pos hlt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨μ, 1 / 3, hα, hmem, hμ_pos, hnat, ?_⟩
  dsimp only
  refine ⟨div_pos hμ_pos hlog2_pos, ?_⟩
  rw [div_div_div_cancel_right₀ hlog2_pos.ne']
  exact mul_lt_of_lt_one_left (div_pos hμ_pos hlog2_pos) hlt

/-- Witness that `binEntropyDiv` (`f(x) = H(x) / x`) is not differentiable from the left at
`x = g(0) = 1`, so the inverse derivative formula `1 / f'(g(y))` fails at `y = 0`. -/
theorem not_differentiableWithinAt_binEntropyDiv_one :
    ¬ DifferentiableWithinAt ℝ binEntropyDiv (Set.Ioc 0 1) 1 := by
  intro hdiff
  set d : ℝ := derivWithin binEntropyDiv (Set.Ioc 0 1) 1
  have hslope : Tendsto (slope binEntropyDiv 1) (𝓝[<] 1) (𝓝 d) := by
    have hhas := hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt
    have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Ioc 0 1 \ {1}] (1 : ℝ) :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
        fun x hx ↦ ⟨⟨hx.1, hx.2.le⟩, hx.2.ne⟩)
    exact hhas.mono_left hle
  have htend_one_sub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using hcont.continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr hx
  have htend_log : Tendsto (fun x : ℝ ↦ Real.log (1 - x)) (𝓝[<] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp htend_one_sub
  have hev_gt : ∀ᶠ x in 𝓝[<] 1, d - 1 < slope binEntropyDiv 1 x :=
    hslope.eventually (eventually_gt_nhds (by linarith))
  have hev_lt : ∀ᶠ x in 𝓝[<] 1, Real.log (1 - x) < d - 1 :=
    htend_log.eventually (eventually_lt_atBot (d - 1))
  have hev_Ioo : ∀ᶠ x in 𝓝[<] 1, x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨x, hx_Ioo, hgt, hlt⟩ := (hev_Ioo.and (hev_gt.and hev_lt)).exists
  have hx1m : 0 < 1 - x := sub_pos.mpr hx_Ioo.2
  have hlogx : Real.log x < 0 := Real.log_neg hx_Ioo.1 hx_Ioo.2
  have hlog1mx : Real.log (1 - x) < 0 := Real.log_neg hx1m (by linarith [hx_Ioo.1])
  have hbin_ge : -(1 - x) * Real.log (1 - x) ≤ Real.binEntropy x := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    nlinarith [hx_Ioo.1, hlogx]
  have hslope_eq : slope binEntropyDiv 1 x = (-Real.binEntropy x) / (x * (1 - x)) := by
    rw [slope_def_field, binEntropyDiv_one, sub_zero, binEntropyDiv_def]
    have hx_ne : x ≠ 0 := hx_Ioo.1.ne'
    have hxm1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx_Ioo.2.ne
    field_simp [hx_ne, hxm1_ne]
    ring
  have hslope_le : slope binEntropyDiv 1 x ≤ Real.log (1 - x) := by
    rw [hslope_eq]
    have hdiv_le : Real.log (1 - x) / x ≤ Real.log (1 - x) := by
      rw [div_le_iff₀ hx_Ioo.1]
      nlinarith [hx_Ioo.2, hlog1mx]
    have hbound : (-Real.binEntropy x) / (x * (1 - x)) ≤ Real.log (1 - x) / x := by
      have hpos : 0 < x * (1 - x) := mul_pos hx_Ioo.1 hx1m
      have hle1 : -Real.binEntropy x ≤ (1 - x) * Real.log (1 - x) := by linarith [hbin_ge]
      have hle2 : (-Real.binEntropy x) / (x * (1 - x)) ≤
          ((1 - x) * Real.log (1 - x)) / (x * (1 - x)) :=
        div_le_div_of_nonneg_right hle1 hpos.le
      rw [show ((1 - x) * Real.log (1 - x)) / (x * (1 - x)) = Real.log (1 - x) / x by
        field_simp [hx_Ioo.1.ne', hx1m.ne']] at hle2
      exact hle2
    exact hbound.trans hdiv_le
  linarith

end DiscrepancyCounterexamples

section NondegenerateWitnesses

/-- Unconditional non-degenerate positive joint-hypothesis witness for
`pmfShannonEntropyReal_union_ge_strong_fin`, `pmfShannonEntropyReal_union_ge_fin`,
`shannonEntropyRVReal_union_ge_strong_fin`, and `shannonEntropyRVReal_union_ge_fin` on `Fin 2`
at `α = 1 / 4` and `μ = (3/4) δ_∅ + (1/4) δ_{0}`. -/
theorem exists_nondegenerate_tmain_witness :
    ∃ (μ : PMF (Finset (Fin 2))) (P : Measure (Finset (Fin 2) × Finset (Fin 2))) (α : ℝ),
      IsProbabilityMeasure P ∧
      0 < α ∧ α ≤ (3 - Real.sqrt 5) / 2 ∧
      (∀ i : Fin 2, ∑ S : Finset (Fin 2) with i ∈ S, (μ S).toReal ≤ α) ∧
      (∀ i : Fin 2, P.real {ω | i ∈ ω.1} ≤ α) ∧
      0 < InformationTheory.pmfShannonEntropyReal μ ∧
      0 < InformationTheory.shannonEntropyRVReal Prod.fst P ∧
      Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α *
          InformationTheory.pmfShannonEntropyReal μ ≤
        InformationTheory.pmfShannonEntropyReal
          ((μ.prod μ).map fun z : Finset (Fin 2) × Finset (Fin 2) ↦ z.1 ∪ z.2) ∧
      Real.binEntropy (α ^ 2) / Real.binEntropy α *
          InformationTheory.pmfShannonEntropyReal μ ≤
        InformationTheory.pmfShannonEntropyReal
          ((μ.prod μ).map fun z : Finset (Fin 2) × Finset (Fin 2) ↦ z.1 ∪ z.2) ∧
      Real.binEntropy (2 * α - α ^ 2) / Real.binEntropy α *
          InformationTheory.shannonEntropyRVReal Prod.fst P ≤
        InformationTheory.shannonEntropyRVReal (fun ω ↦ ω.1 ∪ ω.2) P ∧
      Real.binEntropy (α ^ 2) / Real.binEntropy α *
          InformationTheory.shannonEntropyRVReal Prod.fst P ≤
        InformationTheory.shannonEntropyRVReal (fun ω ↦ ω.1 ∪ ω.2) P := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  let w : Finset (Fin 2) → ℝ≥0∞ :=
    fun S ↦ if S = ∅ then ENNReal.ofReal (3 / 4)
      else if S = {0} then ENNReal.ofReal (1 / 4) else 0
  have hsum_one : ∑ S : Finset (Fin 2), w S = 1 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h00 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    have h10 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
    have h11 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    have h010 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
    have h011 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
    simp only [w, ↓reduceIte, h00, h10, h11, h010, h011, add_zero]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let μ : PMF (Finset (Fin 2)) := PMF.ofFintype w hsum_one
  have hsqrt5 : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have hα₁ : (1 / 4 : ℝ) ≤ (3 - Real.sqrt 5) / 2 := by linarith
  have hμ_empty : (μ ∅).toReal = 3 / 4 := by simp [μ, w]; norm_num
  have hμ_zero : (μ {0}).toReal = 1 / 4 := by
    have h00 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    simp [μ, w, h00]
  have hμ_one : (μ {1}).toReal = 0 := by
    have h10 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
    have h11 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    simp [μ, w, h10, h11]
  have hμ_both : (μ {0, 1}).toReal = 0 := by
    have h010 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
    have h011 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
    simp [μ, w, h010, h011]
  have hmem_μ : ∀ i : Fin 2, ∑ S : Finset (Fin 2) with i ∈ S, (μ S).toReal ≤ 1 / 4 := fun i ↦ by
    fin_cases i
    · have hfilt : (Finset.univ.filter fun S : Finset (Fin 2) ↦ (0 : Fin 2) ∈ S) =
          {{0}, {0, 1}} := by decide
      change ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) ↦ (0 : Fin 2) ∈ S),
        (μ S).toReal ≤ 1 / 4
      rw [hfilt, Finset.sum_pair (by decide), hμ_zero, hμ_both]
      norm_num
    · have hfilt : (Finset.univ.filter fun S : Finset (Fin 2) ↦ (1 : Fin 2) ∈ S) =
          {{1}, {0, 1}} := by decide
      change ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) ↦ (1 : Fin 2) ∈ S),
        (μ S).toReal ≤ 1 / 4
      rw [hfilt, Finset.sum_pair (by decide), hμ_one, hμ_both]
      norm_num
  have hμ_ent : InformationTheory.pmfShannonEntropyReal μ = Real.binEntropy (1 / 4) := by
    rw [InformationTheory.pmfShannonEntropyReal_def, huniv,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hμ_empty, hμ_zero, hμ_one, hμ_both,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
    simp only [Real.negMulLog_zero, add_zero]
    norm_num
  have hμ_pos : 0 < InformationTheory.pmfShannonEntropyReal μ := by
    rw [hμ_ent]; exact Real.binEntropy_pos (by norm_num) (by norm_num)
  let P : Measure (Finset (Fin 2) × Finset (Fin 2)) := μ.toMeasure.prod μ.toMeasure
  have hA : AEMeasurable (Prod.fst : Finset (Fin 2) × Finset (Fin 2) → Finset (Fin 2)) P :=
    measurable_fst.aemeasurable
  have hB : AEMeasurable (Prod.snd : Finset (Fin 2) × Finset (Fin 2) → Finset (Fin 2)) P :=
    measurable_snd.aemeasurable
  have hind : (Prod.fst : Finset (Fin 2) × Finset (Fin 2) → Finset (Fin 2)) ⟂ᵢ[P] Prod.snd := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1 : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (Finset (Fin 2))) := by ext z; simp
    have h2 : Prod.snd ⁻¹' t = (Set.univ : Set (Finset (Fin 2))) ×ˢ t := by ext z; simp
    have h12 : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by ext z; simp
    rw [h12, h1, h2]
    dsimp only [P]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
  have hfst : P.map Prod.fst = μ.toMeasure := by simp [P]
  have hsnd : P.map Prod.snd = μ.toMeasure := by simp [P]
  have hid : IdentDistrib (Prod.fst : Finset (Fin 2) × Finset (Fin 2) → Finset (Fin 2))
      Prod.snd P P :=
    ⟨hA, hB, by rw [hfst, hsnd]⟩
  have hmem_P : ∀ i : Fin 2, P.real {ω : Finset (Fin 2) × Finset (Fin 2) | i ∈ ω.1} ≤ 1 / 4 :=
      fun i ↦ by
    have hpre : {ω : Finset (Fin 2) × Finset (Fin 2) | i ∈ ω.1} =
        Prod.fst ⁻¹' {S : Finset (Fin 2) | i ∈ S} := rfl
    have hm : MeasurableSet ({S : Finset (Fin 2) | i ∈ S} : Set (Finset (Fin 2))) :=
      MeasurableSet.of_discrete
    have hreal : P.real {ω : Finset (Fin 2) × Finset (Fin 2) | i ∈ ω.1} =
        ∑ S : Finset (Fin 2) with i ∈ S, (μ S).toReal := by
      rw [hpre, Measure.real, ← Measure.map_apply measurable_fst hm, hfst,
        show ({S : Finset (Fin 2) | i ∈ S} : Set (Finset (Fin 2))) =
          ((Finset.univ.filter fun S : Finset (Fin 2) ↦ i ∈ S : Finset (Finset (Fin 2))) :
            Set (Finset (Fin 2))) by ext S; simp,
        ← sum_measure_singleton]
      rw [ENNReal.toReal_sum fun S _ ↦ by
        rw [μ.toMeasure_apply_singleton S (measurableSet_singleton S)]
        exact μ.apply_ne_top S]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [μ.toMeasure_apply_singleton S (measurableSet_singleton S)]
    exact hreal.le.trans (hmem_μ i)
  have hP_ent : InformationTheory.shannonEntropyRVReal
      (Prod.fst : Finset (Fin 2) × Finset (Fin 2) → Finset (Fin 2)) P =
      InformationTheory.pmfShannonEntropyReal μ := by
    rw [InformationTheory.shannonEntropyRVReal_def, hfst,
      InformationTheory.shannonEntropyReal_toMeasure]
  have hP_pos : 0 < InformationTheory.shannonEntropyRVReal
      (Prod.fst : Finset (Fin 2) × Finset (Fin 2) → Finset (Fin 2)) P := by
    rw [hP_ent]; exact hμ_pos
  refine ⟨μ, P, 1 / 4, inferInstance, hα₀, hα₁, hmem_μ, hmem_P, hμ_pos, hP_pos,
    pmfShannonEntropyReal_union_ge_strong_fin μ hα₀ hα₁ hmem_μ,
    pmfShannonEntropyReal_union_ge_fin μ hα₀ hα₁ hmem_μ,
    shannonEntropyRVReal_union_ge_strong_fin hA hB hind hid hα₀ hα₁ hmem_P,
    shannonEntropyRVReal_union_ge_fin hA hB hind hid hα₀ hα₁ hmem_P⟩

/-- Unconditional non-degenerate positive joint-hypothesis witness for
`exists_mem_card_filter_ge_of_unionClosed_fin` and `exists_mem_freq_ge_of_unionClosed` on the
union-closed family `F = {{0}, {1}, {0, 1}}` in `Finset (Fin 2)`. -/
theorem exists_nondegenerate_unionClosed_witness :
    ∃ F : Finset (Finset (Fin 2)),
      F.Nonempty ∧ F ≠ {∅} ∧ PaperLib.Finset.IsUnionClosed F ∧ 2 ≤ F.card ∧
      ∃ i : Fin 2,
        (3 - Real.sqrt 5) / 2 * (F.card : ℝ) ≤ (PaperLib.Finset.memberFreq F i : ℝ) ∧
        (3 - Real.sqrt 5) / 2 ≤ (PaperLib.Finset.memberFreq F i : ℝ) / (F.card : ℝ) := by
  let F : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
  have hne : F.Nonempty := by decide
  have hns : F ≠ {∅} := by decide
  have huc : PaperLib.Finset.IsUnionClosed F := by
    rw [PaperLib.Finset.isUnionClosed_iff]
    decide
  have hcard : 2 ≤ F.card := by decide
  obtain ⟨i, hi⟩ := exists_mem_card_filter_ge_of_unionClosed_fin hne hns huc
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact ⟨F, hne, hns, huc, hcard, i, hi, (le_div_iff₀ hpos).mpr hi⟩

end NondegenerateWitnesses

end Papers.arxiv_2211_13139
