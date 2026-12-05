module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04103.TensorNorms
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.PostselectedInflationDefs

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Postselected Inflation Motivation on the Bilocal Network

Formalizes Section 5 of `arXiv:2202.04103v1`: global shared randomness
$\mathcal{I}_{\mathrm{GR}}(\mathcal{N}_{\mathrm{biloc}})$, strict separation
$\mathcal{L}(\mathcal{N}_{\mathrm{biloc}}) \subsetneq
\mathcal{I}_{\mathrm{GR}}(\mathcal{N}_{\mathrm{biloc}})$ via `ghzBilocalPMF`,
doubled-network equivalence $\mathcal{L}_{\mathrm{alt}}(\mathcal{N}_{\mathrm{biloc}}) =
\mathcal{L}(\mathcal{N}_{\mathrm{biloc}})$, discrete-source restriction
$\mathcal{I}_{\mathrm{restr}}^{(n)}(\mathcal{N}_{\mathrm{biloc}}) \subseteq
\mathcal{L}(\mathcal{N}_{\mathrm{biloc}})$, general pair-postselected set
$\mathcal{I}_f^{(n)}(\mathcal{N}_{\mathrm{biloc}})$, distinctness postselection
$\mathcal{I}_{\neq}^{(n)}(\mathcal{N}_{\mathrm{biloc}})$, and `lem:simple proof`
for $n = 2$ and all $2 \le n$.

## Main declarations

- `Papers.arxiv_2202_04103.bilocalGlobalRandSet`, `Papers.arxiv_2202_04103.ghzBilocalPMF`,
  `Papers.arxiv_2202_04103.exists_mem_bilocalGlobalRandSet_not_mem_causalCompatible`.
- `Papers.arxiv_2202_04103.bilocalDoubledSet`,
  `Papers.arxiv_2202_04103.bilocalDoubledSet_eq_singleCausalCompatibleSet`.
- `Papers.arxiv_2202_04103.bilocalRestrictedSet`,
  `Papers.arxiv_2202_04103.bilocalRestrictedSet_subset_singleCausalCompatibleSet`.
- `Papers.arxiv_2202_04103.postselectPairPMF`,
  `Papers.arxiv_2202_04103.bilocalGeneralPostselectedSet`.
- `Papers.arxiv_2202_04103.bilocalPostselectedDistinctSet`,
  `Papers.arxiv_2202_04103.toReal_uniformDistinctPMF_pair`.
- `Papers.arxiv_2202_04103.singleCausalCompatibleSet_subset_bilocalPostselectedDistinctSet_two`,
  `Papers.arxiv_2202_04103.singleCausalCompatibleSet_subset_bilocalPostselectedDistinctSet`.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- Section 5.1 (, eq (5.1)): `bilocalGlobalRandSet`,
  `singleCausalCompatibleSet_subset_bilocalGlobalRandSet`, `ghzBilocalPMF`,
  `exists_mem_bilocalGlobalRandSet_not_mem_causalCompatible`,
  `singleCausalCompatibleSet_ssubset_bilocalGlobalRandSet`.
- Section 5.1 (, eq (5.2)): `bilocalDoubledSet`,
  `bilocalDoubledSet_eq_singleCausalCompatibleSet`.
- Section 5.2 (eq (5.3)): `bilocalRestrictedSet`,
  `bilocalRestrictedSet_subset_singleCausalCompatibleSet`.
- Section 5.3 (eq (5.4)): `postselectPairPMF`, `bilocalPairSourceEval`,
  `bilocalPairSourcePMF`, `bilocalGeneralPostselectedSet`.
- Section 5.4 (, eqs (5.5)-(5.6)):
  `distinctPostselectTensor`, `toReal_uniformDistinctPMF_pair`,
  `bilocalPostselectedDistinctSet`, `bilocalPostselectedDistinctSet_eq_general`.
- Section 5.4 (, eqs (5.7)-(5.8)):
  `singleCausalCompatibleSet_subset_bilocalPostselectedDistinctSet_two`,
  `singleCausalCompatibleSet_subset_bilocalPostselectedDistinctSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory Set

universe u

section GlobalRandomness

/-- Global-randomness bilocal correlation set
$\mathcal{I}_{\mathrm{GR}}(\mathcal{N}_{\mathrm{biloc}})$: mixtures of causally compatible
bilocal distributions over a probability space `Ω`. -/
def bilocalGlobalRandSet (Out : Fin bilocalNetwork.numStrategies → Type u)
    [∀ k, Fintype (Out k)] : Set (PMF (SingleOutcome bilocalNetwork Out)) :=
  {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
      (f : Ω → ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k)
      (hf : ∀ ω k, IsMeasurableFiber (f ω k))
      (hq : ∀ a, Measurable (fun ω ↦ singleNetworkPMF bilocalNetwork (f ω) (hf ω) a)),
      mixPMF Λ hq = p}

/-- Definitional unfolding of `bilocalGlobalRandSet`. -/
theorem bilocalGlobalRandSet_def (Out : Fin bilocalNetwork.numStrategies → Type u)
    [∀ k, Fintype (Out k)] :
    bilocalGlobalRandSet Out =
      {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
          (f : Ω → ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k)
          (hf : ∀ ω k, IsMeasurableFiber (f ω k))
          (hq : ∀ a, Measurable (fun ω ↦ singleNetworkPMF bilocalNetwork (f ω) (hf ω) a)),
          mixPMF Λ hq = p} := by rfl

/-- Membership characterization for `bilocalGlobalRandSet`. -/
@[simp, grind =] theorem mem_bilocalGlobalRandSet_iff
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (p : PMF (SingleOutcome bilocalNetwork Out)) :
    p ∈ bilocalGlobalRandSet Out ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
        (f : Ω → ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k)
        (hf : ∀ ω k, IsMeasurableFiber (f ω k))
        (hq : ∀ a, Measurable (fun ω ↦ singleNetworkPMF bilocalNetwork (f ω) (hf ω) a)),
        mixPMF Λ hq = p := Iff.rfl

/-- Every causally compatible bilocal distribution belongs to `bilocalGlobalRandSet`. -/
theorem singleCausalCompatibleSet_subset_bilocalGlobalRandSet
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)] :
    singleCausalCompatibleSet bilocalNetwork Out ⊆ bilocalGlobalRandSet Out := by
  intro p hp
  rcases (mem_singleCausalCompatibleSet_iff _ _ _).mp hp with ⟨f, hf, hfp⟩
  refine ⟨PUnit.{u + 1}, inferInstance, Measure.dirac PUnit.unit, inferInstance,
    fun _ ↦ f, fun _ ↦ hf, fun _ ↦ measurable_const, ?_⟩
  ext a; rw [mixPMF_apply, lintegral_const, measure_univ, mul_one, hfp]

/-- Shared uniformly random bit across all three agents in the bilocal network. -/
def ghzBilocalPMF : PMF (SingleOutcome bilocalNetwork (fun _ ↦ Fin 2)) :=
  (PMF.uniformFintype (Fin 2)).map (fun b _ ↦ b)

/-- Definitional unfolding of `ghzBilocalPMF`. -/
theorem ghzBilocalPMF_def :
    ghzBilocalPMF = (PMF.uniformFintype (Fin 2)).map (fun b _ ↦ b) := by rfl

/-- Pointwise evaluation of `ghzBilocalPMF`. -/
@[simp, grind =] theorem ghzBilocalPMF_apply
    (a : SingleOutcome bilocalNetwork (fun _ ↦ Fin 2)) :
    ghzBilocalPMF a =
      if a ⟨0, by decide⟩ = a ⟨1, by decide⟩ ∧ a ⟨1, by decide⟩ = a ⟨2, by decide⟩ then
        (2 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [ghzBilocalPMF_def, PMF.map_apply, tsum_fintype]
  by_cases ha : a ⟨0, by decide⟩ = a ⟨1, by decide⟩ ∧ a ⟨1, by decide⟩ = a ⟨2, by decide⟩
  · have hconst : a = fun _ ↦ a ⟨0, by decide⟩ := by
      funext ⟨i, hi⟩; have hi3 : i < 3 := hi; interval_cases i
      · rfl
      · exact ha.1.symm
      · exact (ha.1.trans ha.2).symm
    have huniq : ∀ b : Fin 2, (a = fun _ ↦ b) ↔ b = a ⟨0, by decide⟩ := fun b ↦
      ⟨fun h ↦ (congrFun h ⟨0, by decide⟩).symm, fun h ↦ h ▸ hconst⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc ha).elim]
    trans ∑ b : Fin 2, (if b = a ⟨0, by decide⟩ then (2 : ℝ≥0∞)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [PMF.uniformFintype_apply, Fintype.card_fin]
      by_cases hb : a = fun _ ↦ b
      · have hb' := (huniq b).mp hb
        split_ifs
        simp
      · have hb' : b ≠ a ⟨0, by decide⟩ := fun hc ↦ hb ((huniq b).mpr hc)
        split_ifs; rfl
    · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (ha hc).elim]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : a ≠ fun _ ↦ b := fun h ↦ ha ⟨by simp [h], by simp [h]⟩
    simp only [hne, ↓reduceIte]

/-- `ghzBilocalPMF` is achievable using global randomness in `bilocalGlobalRandSet`. -/
theorem ghzBilocalPMF_mem_bilocalGlobalRandSet :
    ghzBilocalPMF ∈ bilocalGlobalRandSet (fun _ ↦ Fin 2) := by
  classical
  let Λ : Measure (Fin 2) := (PMF.uniformFintype (Fin 2)).toMeasure
  let f : Fin 2 → ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Fin 2 :=
    fun b _ _ ↦ b
  refine ⟨Fin 2, inferInstance, Λ, inferInstance, f, fun b _ ↦ isMeasurableFiber_const b,
    fun _ ↦ Measurable.of_discrete, ?_⟩
  ext a
  rw [mixPMF_apply, lintegral_fintype, ghzBilocalPMF_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton (PMF.uniformFintype (Fin 2)) b
    MeasurableSpace.measurableSet_top]
  by_cases ha : a = fun _ ↦ b
  · have huniv : {x : SourceSpace bilocalNetwork.numSources |
        singleNetworkEval bilocalNetwork (f b) x = a} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ha]
      funext p; rw [singleNetworkEval_apply]
    rw [singleNetworkPMF_apply, huniv, measure_univ, one_mul]; simp only [ha, ↓reduceIte]
  · have hempty : {x : SourceSpace bilocalNetwork.numSources |
        singleNetworkEval bilocalNetwork (f b) x = a} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; apply ha; funext p
      have := congrFun h p; rw [singleNetworkEval_apply] at this; exact this.symm
    rw [singleNetworkPMF_apply, hempty, measure_empty, zero_mul]; simp only [ha, ↓reduceIte]

private lemma singleNetworkPMF_map_apply (N : SingleNetwork)
    {Out : Fin N.numStrategies → Type*} [∀ k, Fintype (Out k)] {β : Type*}
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) (φ : SingleOutcome N Out → β) (y : β) :
    ((singleNetworkPMF N f hf).map φ) y =
      sourceMeasure N.numSources {x | φ (singleNetworkEval N f x) = y} := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  let T : Finset (SingleOutcome N Out) := Finset.univ.filter (fun a ↦ y = φ a)
  let S : SingleOutcome N Out → Set (SourceSpace N.numSources) :=
    fun a ↦ {x | singleNetworkEval N f x = a}
  have hdisj : (↑T : Set (SingleOutcome N Out)).PairwiseDisjoint S := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb; exact hab (hxa.symm.trans hxb)
  have hunion : (⋃ a ∈ T, S a) = {x | φ (singleNetworkEval N f x) = y} := by
    ext x
    simp only [Set.mem_iUnion, T, Finset.mem_filter, Finset.mem_univ, true_and,
      S, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨a, ha, hxa⟩ ↦ by rw [hxa, ← ha], fun hx ↦ ⟨singleNetworkEval N f x, hx.symm, rfl⟩⟩
  trans ∑ a ∈ T, sourceMeasure N.numSources (S a)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : y = φ a <;> simp [h, singleNetworkPMF_apply, S]
  · rw [← measure_biUnion_finset hdisj (fun a _ ↦ measurableSet_singleNetworkEval_eq N f hf a),
      hunion]

/-- Any causally compatible bilocal distribution satisfies marginal independence between the two
outer agents `0` and `2`. -/
theorem bilocal_marginal_indep {Out : Fin bilocalNetwork.numStrategies → Type*}
    [∀ k, Fintype (Out k)] {p : PMF (SingleOutcome bilocalNetwork Out)}
    (hp : p ∈ singleCausalCompatibleSet bilocalNetwork Out)
    (a₀ : Out (bilocalNetwork.strategyMap ⟨0, by decide⟩))
    (a₂ : Out (bilocalNetwork.strategyMap ⟨2, by decide⟩)) :
    (p.map (fun a ↦ (a ⟨0, by decide⟩, a ⟨2, by decide⟩))) (a₀, a₂) =
      (p.map (fun a ↦ a ⟨0, by decide⟩)) a₀ * (p.map (fun a ↦ a ⟨2, by decide⟩)) a₂ := by
  classical
  rcases (mem_singleCausalCompatibleSet_iff _ _ _).mp hp with ⟨f, hf, rfl⟩
  rw [singleNetworkPMF_map_apply, singleNetworkPMF_map_apply, singleNetworkPMF_map_apply]
  let S₀ : Set unitInterval := {u | f ⟨0, by decide⟩ (fun _ ↦ u) = a₀}
  let S₂ : Set unitInterval := {u | f ⟨2, by decide⟩ (fun _ ↦ u) = a₂}
  have hev0 : ∀ x : SourceSpace bilocalNetwork.numSources,
      singleNetworkEval bilocalNetwork f x ⟨0, by decide⟩ =
        f ⟨0, by decide⟩ (fun _ ↦ x ⟨0, by decide⟩) := fun x ↦ by rw [singleNetworkEval_apply]; rfl
  have hev2 : ∀ x : SourceSpace bilocalNetwork.numSources,
      singleNetworkEval bilocalNetwork f x ⟨2, by decide⟩ =
        f ⟨2, by decide⟩ (fun _ ↦ x ⟨1, by decide⟩) := fun x ↦ by rw [singleNetworkEval_apply]; rfl
  let rect : Set unitInterval → Set unitInterval → Set (SourceSpace bilocalNetwork.numSources) :=
    fun U₀ U₂ ↦ Set.univ.pi (fun i : Fin bilocalNetwork.numSources ↦ if i.1 = 0 then U₀ else U₂)
  have hrect : ∀ U₀ U₂, sourceMeasure bilocalNetwork.numSources (rect U₀ U₂) =
      volume U₀ * volume U₂ := fun U₀ U₂ ↦ by
    rw [sourceMeasure_def, Measure.pi_pi,
      ← Equiv.prod_comp (finCongr bilocalNetwork_numSources).symm, Fin.prod_univ_two]; rfl
  have h12 : {x : SourceSpace bilocalNetwork.numSources |
      (singleNetworkEval bilocalNetwork f x ⟨0, by decide⟩,
       singleNetworkEval bilocalNetwork f x ⟨2, by decide⟩) = (a₀, a₂)} = rect S₀ S₂ := by
    ext x
    simp only [Set.mem_ofPred_eq, hev0, hev2, rect, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun hx ↦ Prod.ext (hx ⟨0, by decide⟩) (hx ⟨1, by decide⟩)⟩
    have hi2 : i < 2 := hi; interval_cases i
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  have h0 : {x : SourceSpace bilocalNetwork.numSources |
      singleNetworkEval bilocalNetwork f x ⟨0, by decide⟩ = a₀} = rect S₀ Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, hev0, rect, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun hx ↦ hx ⟨0, by decide⟩⟩
    have hi2 : i < 2 := hi; interval_cases i
    · exact h
    · trivial
  have h2 : {x : SourceSpace bilocalNetwork.numSources |
      singleNetworkEval bilocalNetwork f x ⟨2, by decide⟩ = a₂} = rect Set.univ S₂ := by
    ext x
    simp only [Set.mem_ofPred_eq, hev2, rect, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun hx ↦ hx ⟨1, by decide⟩⟩
    have hi2 : i < 2 := hi; interval_cases i
    · trivial
    · exact h
  rw [h12, h0, h2, hrect, hrect, hrect, measure_univ, mul_one, one_mul]

/-- `ghzBilocalPMF` is not causally compatible with the bilocal network. -/
theorem ghzBilocalPMF_not_mem_causalCompatible :
    ghzBilocalPMF ∉ singleCausalCompatibleSet bilocalNetwork (fun _ ↦ Fin 2) := by
  intro hp
  have hindep := bilocal_marginal_indep hp (0 : Fin 2) (0 : Fin 2)
  have hm : ∀ (φ : SingleOutcome bilocalNetwork (fun _ ↦ Fin 2) → Fin 2)
      (h0 : φ (fun _ ↦ 0) = 0) (h1 : φ (fun _ ↦ 1) ≠ 0),
      (ghzBilocalPMF.map φ) 0 = (2 : ℝ≥0∞)⁻¹ := fun φ h0 h1 ↦ by
    rw [ghzBilocalPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp [PMF.uniformFintype_apply, h0, h1.symm]
  have h12 :
      (ghzBilocalPMF.map (fun a ↦ (a ⟨0, by decide⟩, a ⟨2, by decide⟩))) (0, 0) =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [ghzBilocalPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp [PMF.uniformFintype_apply]
  rw [h12, hm _ rfl (by decide), hm _ rfl (by decide)] at hindep
  have hreal := congrArg ENNReal.toReal hindep
  norm_num at hreal

/-- Strict separation: there exists a distribution in `bilocalGlobalRandSet` that is not
causally compatible with `bilocalNetwork`. -/
theorem exists_mem_bilocalGlobalRandSet_not_mem_causalCompatible :
    ∃ p : PMF (SingleOutcome bilocalNetwork (fun _ ↦ Fin 2)),
      p ∈ bilocalGlobalRandSet (fun _ ↦ Fin 2) ∧
        p ∉ singleCausalCompatibleSet bilocalNetwork (fun _ ↦ Fin 2) :=
  ⟨ghzBilocalPMF, ghzBilocalPMF_mem_bilocalGlobalRandSet, ghzBilocalPMF_not_mem_causalCompatible⟩

/-- Proper subset inclusion $\mathcal{L}(\mathcal{N}_{\mathrm{biloc}}) \subsetneq
\mathcal{I}_{\mathrm{GR}}(\mathcal{N}_{\mathrm{biloc}})$ for binary outcomes. -/
theorem singleCausalCompatibleSet_ssubset_bilocalGlobalRandSet :
    singleCausalCompatibleSet bilocalNetwork (fun _ ↦ Fin 2) ⊂
      bilocalGlobalRandSet (fun _ ↦ Fin 2) :=
  ⟨singleCausalCompatibleSet_subset_bilocalGlobalRandSet _,
    fun hsub ↦ ghzBilocalPMF_not_mem_causalCompatible (hsub ghzBilocalPMF_mem_bilocalGlobalRandSet)⟩

end GlobalRandomness

section DoubledBilocal

/-- Doubled-network bilocal set $\mathcal{L}_{\mathrm{alt}}(\mathcal{N}_{\mathrm{biloc}})$
matching `p.prod p` with a mixture of twofold products `mixProdPMF Λ hq`. -/
def bilocalDoubledSet (Out : Fin bilocalNetwork.numStrategies → Type u)
    [∀ k, Fintype (Out k)] : Set (PMF (SingleOutcome bilocalNetwork Out)) :=
  {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
      (f : Ω → ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k)
      (hf : ∀ ω k, IsMeasurableFiber (f ω k))
      (hq : ∀ a, Measurable (fun ω ↦ singleNetworkPMF bilocalNetwork (f ω) (hf ω) a)),
      mixProdPMF Λ hq = p.prod p}

/-- Definitional unfolding of `bilocalDoubledSet`. -/
theorem bilocalDoubledSet_def (Out : Fin bilocalNetwork.numStrategies → Type u)
    [∀ k, Fintype (Out k)] :
    bilocalDoubledSet Out =
      {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
          (f : Ω → ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k)
          (hf : ∀ ω k, IsMeasurableFiber (f ω k))
          (hq : ∀ a, Measurable (fun ω ↦ singleNetworkPMF bilocalNetwork (f ω) (hf ω) a)),
          mixProdPMF Λ hq = p.prod p} := by rfl

/-- Membership characterization for `bilocalDoubledSet`. -/
@[simp, grind =] theorem mem_bilocalDoubledSet_iff
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (p : PMF (SingleOutcome bilocalNetwork Out)) :
    p ∈ bilocalDoubledSet Out ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
        (f : Ω → ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k)
        (hf : ∀ ω k, IsMeasurableFiber (f ω k))
        (hq : ∀ a, Measurable (fun ω ↦ singleNetworkPMF bilocalNetwork (f ω) (hf ω) a)),
        mixProdPMF Λ hq = p.prod p := Iff.rfl

/-- Exact equivalence $\mathcal{L}_{\mathrm{alt}}(\mathcal{N}_{\mathrm{biloc}}) =
\mathcal{L}(\mathcal{N}_{\mathrm{biloc}})$ via the $L^2$-$L^1$ decoupling lemma. -/
theorem bilocalDoubledSet_eq_singleCausalCompatibleSet
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)] :
    bilocalDoubledSet Out = singleCausalCompatibleSet bilocalNetwork Out := by
  refine subset_antisymm ?_ ?_
  · intro p hp
    rcases (mem_bilocalDoubledSet_iff _ _).mp hp with ⟨Ω, _, Λ, _, f, hf, hq, heq⟩
    let q : Ω → PMF (SingleOutcome bilocalNetwork Out) :=
      fun ω ↦ singleNetworkPMF bilocalNetwork (f ω) (hf ω)
    have hle : ∫ ω, pmfL2Dist p (q ω) ^ 2 ∂Λ ≤
        3 * InformationTheory.pmfL1Dist (p.prod p) (mixProdPMF Λ hq) :=
      integral_pmfL2Dist_sq_le_three_mul_pmfL1Dist Λ p hq
    have hl1 : InformationTheory.pmfL1Dist (p.prod p) (mixProdPMF Λ hq) = 0 := by
      rw [heq, pmfL1Dist_eq_pNorm_one, pNorm_one_eq_sum]; simp
    rw [hl1, mul_zero] at hle
    have hint_eq0 : ∫ ω, pmfL2Dist p (q ω) ^ 2 ∂Λ = 0 :=
      le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
    have hint_sq : Integrable (fun ω ↦ pmfL2Dist p (q ω) ^ 2) Λ := by
      rw [show (fun ω ↦ pmfL2Dist p (q ω) ^ 2) =
          fun ω ↦ ∑ a : SingleOutcome bilocalNetwork Out, ((p a).toReal - (q ω a).toReal) ^ 2
        from funext fun ω ↦ pmfL2Dist_sq p (q ω)]
      refine integrable_finsetSum Finset.univ fun a _ ↦ Integrable.of_bound
        ((measurable_const.sub (hq a).ennreal_toReal).pow_const 2).aestronglyMeasurable 1
        (ae_of_all Λ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
      have hp1 : (p a).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one a)
      have hq0 : 0 ≤ (q ω a).toReal := ENNReal.toReal_nonneg
      have hq1 : (q ω a).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (q ω).coe_le_one a)
      have habs : |(p a).toReal - (q ω a).toReal| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs ((p a).toReal - (q ω a).toReal),
        abs_nonneg ((p a).toReal - (q ω a).toReal)]
    have hae : ∀ᵐ ω ∂Λ, pmfL2Dist p (q ω) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint_sq).mp hint_eq0
    have : (ae Λ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero Λ)
    obtain ⟨ω₀, hω₀⟩ := hae.exists
    rw [pmfL2Dist_sq] at hω₀
    have hq_eq : q ω₀ = p := by
      ext a
      have hterm : ((p a).toReal - (q ω₀ a).toReal) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hω₀ a (Finset.mem_univ a)
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top (q ω₀) a)
        (PMF.apply_ne_top p a)).mp (by linarith [sq_eq_zero_iff.mp hterm])
    exact (mem_singleCausalCompatibleSet_iff _ _ _).mpr ⟨f ω₀, hf ω₀, hq_eq⟩
  · intro p hp
    rcases (mem_singleCausalCompatibleSet_iff _ _ _).mp hp with ⟨f, hf, hfp⟩
    refine ⟨PUnit.{u + 1}, inferInstance, Measure.dirac PUnit.unit, inferInstance,
      fun _ ↦ f, fun _ ↦ hf, fun _ ↦ measurable_const, ?_⟩
    ext x; rw [mixProdPMF_apply, lintegral_const, measure_univ, mul_one, PMF.prod_apply, hfp]

end DoubledBilocal

section RestrictedBilocal

/-- Discrete-source doubled bilocal set
$\mathcal{I}_{\mathrm{restr}}^{(n)}(\mathcal{N}_{\mathrm{biloc}})$ over `Fin n` sources. -/
def bilocalRestrictedSet (Out : Fin bilocalNetwork.numStrategies → Type u)
    (n : ℕ) : Set (PMF (SingleOutcome bilocalNetwork Out)) :=
  {p | ∃ (hn : 0 < n) (Λ : PMF (DetInflationStrategy bilocalNetwork.toMultiNetwork Out n)),
      Λ.bind (fun f ↦
        (unpostselectedDetPMF bilocalNetwork.toMultiNetwork n hn 0 f).prod
          (unpostselectedDetPMF bilocalNetwork.toMultiNetwork n hn 0 f)) = p.prod p}

/-- Definitional unfolding of `bilocalRestrictedSet`. -/
theorem bilocalRestrictedSet_def (Out : Fin bilocalNetwork.numStrategies → Type u)
    (n : ℕ) :
    bilocalRestrictedSet Out n =
      {p | ∃ (hn : 0 < n)
          (Λ : PMF (DetInflationStrategy bilocalNetwork.toMultiNetwork Out n)),
          Λ.bind (fun f ↦
            (unpostselectedDetPMF bilocalNetwork.toMultiNetwork n hn 0 f).prod
              (unpostselectedDetPMF bilocalNetwork.toMultiNetwork n hn 0 f)) = p.prod p} := by
  rfl

/-- Membership characterization for `bilocalRestrictedSet`. -/
@[simp, grind =] theorem mem_bilocalRestrictedSet_iff
    (Out : Fin bilocalNetwork.numStrategies → Type u) (n : ℕ)
    (p : PMF (SingleOutcome bilocalNetwork Out)) :
    p ∈ bilocalRestrictedSet Out n ↔
      ∃ (hn : 0 < n) (Λ : PMF (DetInflationStrategy bilocalNetwork.toMultiNetwork Out n)),
        Λ.bind (fun f ↦
          (unpostselectedDetPMF bilocalNetwork.toMultiNetwork n hn 0 f).prod
            (unpostselectedDetPMF bilocalNetwork.toMultiNetwork n hn 0 f)) = p.prod p := by
  rfl

/-- Inclusion $\mathcal{I}_{\mathrm{restr}}^{(n)}(\mathcal{N}_{\mathrm{biloc}}) \subseteq
\mathcal{L}(\mathcal{N}_{\mathrm{biloc}})$. -/
theorem bilocalRestrictedSet_subset_singleCausalCompatibleSet
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)] (n : ℕ) :
    bilocalRestrictedSet Out n ⊆ singleCausalCompatibleSet bilocalNetwork Out := by
  classical
  intro p hp
  rcases (mem_bilocalRestrictedSet_iff _ _ _).mp hp with ⟨hn, Λ, heq⟩
  rw [← bilocalDoubledSet_eq_singleCausalCompatibleSet]
  let _ : MeasurableSpace (DetInflationStrategy bilocalNetwork.toMultiNetwork Out n) := ⊤
  have _ : MeasurableSingletonClass (DetInflationStrategy bilocalNetwork.toMultiNetwork Out n) :=
    ⟨fun _ ↦ trivial⟩
  let f : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n →
      ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k :=
    fun g ↦ liftDetStrategy bilocalNetwork.toMultiNetwork n hn g
  have hf : ∀ g k, IsMeasurableFiber (f g k) :=
    fun g ↦ isMeasurableFiber_liftDetStrategy bilocalNetwork.toMultiNetwork n hn g
  refine ⟨DetInflationStrategy bilocalNetwork.toMultiNetwork Out n, inferInstance, Λ.toMeasure,
    inferInstance, f, hf, fun _ ↦ Measurable.of_discrete, ?_⟩
  have hsingle : ∀ g : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n,
      singleNetworkPMF bilocalNetwork (f g) (hf g) =
        unpostselectedDetPMF bilocalNetwork.toMultiNetwork n hn 0 g := fun g ↦ by
    rw [← multiNetworkPMF_liftDetStrategy bilocalNetwork.toMultiNetwork n hn 0 g]
    ext a; rw [singleNetworkPMF_apply, multiNetworkPMF_apply]
    congr 1; ext x
    simp only [Set.mem_ofPred_eq, funext_iff, singleNetworkEval_apply, multiNetworkEval_apply]
    rfl
  ext x
  rw [mixProdPMF_apply, ← heq, PMF.bind_apply, tsum_fintype, MeasureTheory.lintegral_fintype]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton Λ g MeasurableSpace.measurableSet_top, hsingle g,
    PMF.prod_apply, mul_comm]

end RestrictedBilocal

section GeneralPostselection

private noncomputable def pairJointPMF (n : ℕ) [Nonempty (Fin n × Fin n)]
    (ps : (Fin n × Fin n) → PMF Bool) : PMF ((Fin n × Fin n) × Bool) :=
  (PMF.uniformFintype (Fin n × Fin n)).bind (fun u ↦ (ps u).map (fun b ↦ (u, b)))

private lemma pairJointPMF_apply (n : ℕ) [Nonempty (Fin n × Fin n)]
    (ps : (Fin n × Fin n) → PMF Bool) (u : Fin n × Fin n) (b : Bool) :
    pairJointPMF n ps (u, b) = (n ^ 2 : ℝ≥0∞)⁻¹ * ps u b := by
  classical
  rw [pairJointPMF, PMF.bind_apply, tsum_fintype]
  trans ∑ v : Fin n × Fin n, if v = u then (n ^ 2 : ℝ≥0∞)⁻¹ * ps u b else 0
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow,
      PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    by_cases hv : v = u
    · subst hv; cases b <;> simp
    · have hne : ∀ b' : Bool, (u, b) ≠ (v, b') := fun b' h ↦ hv (Prod.mk.inj h).1.symm
      simp [hv, hne]
  · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ u)).elim]

private lemma sum_pairJointPMF_true (n : ℕ) [Nonempty (Fin n × Fin n)]
    (ps : (Fin n × Fin n) → PMF Bool) :
    (∑ x : (Fin n × Fin n) × Bool, if x.2 = true then pairJointPMF n ps x else 0) =
      (n ^ 2 : ℝ≥0∞)⁻¹ * ∑ u : Fin n × Fin n, ps u true := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : Fin n × Fin n,
      (∑ b : Bool, if b = true then pairJointPMF n ps (u, b) else 0) =
        pairJointPMF n ps (u, true) := fun u ↦ by rw [Fintype.sum_bool]; simp
  simp_rw [hinner, pairJointPMF_apply, ← Finset.mul_sum]

private lemma exists_pairJointPMF_true_support (n : ℕ) [Nonempty (Fin n × Fin n)]
    (ps : (Fin n × Fin n) → PMF Bool) (hpos : (∑ u : Fin n × Fin n, ps u true) ≠ 0) :
    ∃ x ∈ {x : (Fin n × Fin n) × Bool | x.2 = true}, x ∈ (pairJointPMF n ps).support := by
  have hex : ∃ u : Fin n × Fin n, ps u true ≠ 0 := by
    by_contra! hzero
    exact hpos (Finset.sum_eq_zero fun u _ ↦ hzero u)
  rcases hex with ⟨u, hu⟩
  refine ⟨(u, true), rfl, (PMF.mem_support_iff _ (u, true)).mpr ?_⟩
  rw [pairJointPMF_apply]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))) hu

/-- Postselected distribution on `Fin n × Fin n` from two i.i.d. uniform `Fin n` sources
postselected on outcome `true` of `ps : (Fin n × Fin n) → PMF Bool`. -/
def postselectPairPMF (n : ℕ) (ps : (Fin n × Fin n) → PMF Bool)
    (hpos : (∑ u : Fin n × Fin n, ps u true) ≠ 0) : PMF (Fin n × Fin n) :=
  let hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hpos (by subst h0; simp)
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  ((pairJointPMF n ps).filter {x | x.2 = true}
    (exists_pairJointPMF_true_support n ps hpos)).map Prod.fst

/-- Pointwise evaluation of `postselectPairPMF`. -/
@[simp, grind =] theorem postselectPairPMF_apply (n : ℕ) (ps : (Fin n × Fin n) → PMF Bool)
    (hpos : (∑ u : Fin n × Fin n, ps u true) ≠ 0) (u : Fin n × Fin n) :
    postselectPairPMF n ps hpos u = (∑ v : Fin n × Fin n, ps v true)⁻¹ * ps u true := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hpos (by subst h0; simp)
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  change (((pairJointPMF n ps).filter {x | x.2 = true}
    (exists_pairJointPMF_true_support n ps hpos)).map Prod.fst) u = _
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  trans ∑ v : Fin n × Fin n, if u = v then
      (pairJointPMF n ps).filter {x | x.2 = true}
        (exists_pairJointPMF_true_support n ps hpos) (v, true) else 0
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_bool]
    by_cases huv : u = v <;> simp [huv, PMF.filter_apply]
  rw [Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ u)).elim, PMF.filter_apply, tsum_fintype]
  have hsum : ∑ x : (Fin n × Fin n) × Bool,
      ({x : (Fin n × Fin n) × Bool | x.2 = true}.indicator (pairJointPMF n ps)) x =
      ∑ x : (Fin n × Fin n) × Bool, if x.2 = true then pairJointPMF n ps x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [Set.indicator_apply]; rfl
  rw [hsum, sum_pairJointPMF_true, Set.indicator_of_mem rfl, pairJointPMF_apply]
  have hpow_ne : (n ^ 2 : ℝ≥0∞) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne')
  have hpow_top : (n ^ 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
  rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hpow_top)) (Or.inr hpos), inv_inv,
    mul_comm ((n ^ 2 : ℝ≥0∞)⁻¹ * ps u true), mul_assoc (n ^ 2 : ℝ≥0∞),
    mul_left_comm (n ^ 2 : ℝ≥0∞) (∑ v : Fin n × Fin n, ps v true)⁻¹
      ((n ^ 2 : ℝ≥0∞)⁻¹ * ps u true),
    ← mul_assoc (n ^ 2 : ℝ≥0∞), ENNReal.mul_inv_cancel hpow_ne hpow_top, one_mul]

/-- Definitional unfolding of `postselectPairPMF`. -/
theorem postselectPairPMF_def (n : ℕ) (ps : (Fin n × Fin n) → PMF Bool)
    (hpos : (∑ u : Fin n × Fin n, ps u true) ≠ 0) :
    postselectPairPMF n ps hpos = PMF.ofFintype
      (fun u ↦ (∑ v : Fin n × Fin n, ps v true)⁻¹ * ps u true)
      (by
        simpa [postselectPairPMF_apply, tsum_fintype] using
          (postselectPairPMF n ps hpos).tsum_coe) := by
  ext u; rw [postselectPairPMF_apply]; rfl

/-- Joint two-copy evaluation of a discrete-source strategy `g` on source pairs
`((i₁, i₂), (j₁, j₂))`. -/
def bilocalPairSourceEval {Out : Fin bilocalNetwork.numStrategies → Type*} {n : ℕ}
    (g : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n)
    (ij : (Fin n × Fin n) × (Fin n × Fin n)) :
    SingleOutcome bilocalNetwork Out × SingleOutcome bilocalNetwork Out :=
  (fun p ↦ g (bilocalNetwork.strategyMap p)
      (fun r ↦ if (bilocalNetwork.connMap p r).1 = 0 then ij.1.1 else ij.2.1),
   fun p ↦ g (bilocalNetwork.strategyMap p)
      (fun r ↦ if (bilocalNetwork.connMap p r).1 = 0 then ij.1.2 else ij.2.2))

/-- Definitional unfolding of `bilocalPairSourceEval`. -/
theorem bilocalPairSourceEval_def {Out : Fin bilocalNetwork.numStrategies → Type*} {n : ℕ}
    (g : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n) :
    bilocalPairSourceEval g = fun ij ↦
      (fun p ↦ g (bilocalNetwork.strategyMap p)
          (fun r ↦ if (bilocalNetwork.connMap p r).1 = 0 then ij.1.1 else ij.2.1),
       fun p ↦ g (bilocalNetwork.strategyMap p)
          (fun r ↦ if (bilocalNetwork.connMap p r).1 = 0 then ij.1.2 else ij.2.2)) := by rfl

/-- Componentwise evaluation of `bilocalPairSourceEval`. -/
@[simp, grind =] theorem bilocalPairSourceEval_apply
    {Out : Fin bilocalNetwork.numStrategies → Type*} {n : ℕ}
    (g : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n)
    (ij : (Fin n × Fin n) × (Fin n × Fin n)) :
    bilocalPairSourceEval g ij =
      (fun p ↦ g (bilocalNetwork.strategyMap p)
          (fun r ↦ if (bilocalNetwork.connMap p r).1 = 0 then ij.1.1 else ij.2.1),
       fun p ↦ g (bilocalNetwork.strategyMap p)
          (fun r ↦ if (bilocalNetwork.connMap p r).1 = 0 then ij.1.2 else ij.2.2)) := by rfl

/-- Two-copy outcome distribution induced by pair-source distribution `ν` and strategy `g`. -/
def bilocalPairSourcePMF {Out : Fin bilocalNetwork.numStrategies → Type*} (n : ℕ)
    (ν : PMF (Fin n × Fin n))
    (g : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n) :
    PMF (SingleOutcome bilocalNetwork Out × SingleOutcome bilocalNetwork Out) :=
  (ν.prod ν).map (bilocalPairSourceEval g)

/-- Definitional unfolding of `bilocalPairSourcePMF`. -/
theorem bilocalPairSourcePMF_def {Out : Fin bilocalNetwork.numStrategies → Type*} (n : ℕ)
    (ν : PMF (Fin n × Fin n))
    (g : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n) :
    bilocalPairSourcePMF n ν g = (ν.prod ν).map (bilocalPairSourceEval g) := by rfl

/-- Pointwise evaluation of `bilocalPairSourcePMF`. -/
@[simp, grind =] theorem bilocalPairSourcePMF_apply
    {Out : Fin bilocalNetwork.numStrategies → Type*} (n : ℕ)
    (ν : PMF (Fin n × Fin n))
    (g : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n)
    (x : SingleOutcome bilocalNetwork Out × SingleOutcome bilocalNetwork Out) :
    bilocalPairSourcePMF n ν g x =
      ∑ ij : (Fin n × Fin n) × (Fin n × Fin n),
        ({ij | x = bilocalPairSourceEval g ij}).indicator (fun ij ↦ ν ij.1 * ν ij.2) ij := by
  classical
  rw [bilocalPairSourcePMF_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  by_cases h : x = bilocalPairSourceEval g ij
  · rw [Set.indicator_of_mem h, PMF.prod_apply]; simp only [h, ↓reduceIte]
  · rw [Set.indicator_of_notMem h]; simp only [h, ↓reduceIte]

private lemma measurable_bilocalStrategyFiber
    {Out : Fin bilocalNetwork.numStrategies → Type u} {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (A : ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → Ω → Out k)
    (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a})
    (g : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n) :
    MeasurableSet {ω : Ω | (fun k u ↦ A k u ω) = g} := by
  rw [show {ω : Ω | (fun k u ↦ A k u ω) = g} =
      ⋂ k : Fin bilocalNetwork.numStrategies,
        ⋂ u : Fin (bilocalNetwork.inputArity k) → Fin n, {ω : Ω | A k u ω = g k u} by
    ext ω; simp [funext_iff]]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun u ↦ hA k u (g k u)

/-- Measurability of `ω ↦ bilocalPairSourcePMF n ν (fun k u ↦ A k u ω) x`. -/
theorem measurable_bilocalPairSourcePMF
    {Out : Fin bilocalNetwork.numStrategies → Type u} [∀ k, Finite (Out k)]
    (n : ℕ) (ν : PMF (Fin n × Fin n)) {Ω : Type u} [MeasurableSpace Ω]
    (A : ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → Ω → Out k)
    (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a})
    (x : SingleOutcome bilocalNetwork Out × SingleOutcome bilocalNetwork Out) :
    Measurable (fun ω ↦ bilocalPairSourcePMF n ν (fun k u ↦ A k u ω) x) := by
  classical
  let _ : ∀ k, Fintype (Out k) := fun k ↦ Fintype.ofFinite (Out k)
  rw [show (fun ω ↦ bilocalPairSourcePMF n ν (fun k u ↦ A k u ω) x) =
      fun ω ↦ ∑ g : DetInflationStrategy bilocalNetwork.toMultiNetwork Out n,
        ({ω' : Ω | (fun k u ↦ A k u ω') = g}).indicator
          (fun _ ↦ bilocalPairSourcePMF n ν g x) ω by
    ext ω; symm; rw [Finset.sum_eq_single (fun k u ↦ A k u ω)]
    · rw [Set.indicator_of_mem rfl]
    · intro g _ hne; rw [Set.indicator_of_notMem (fun (h : _ = g) ↦ hne h.symm)]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim]
  exact Finset.measurable_sum Finset.univ fun g _ ↦
    Measurable.indicator measurable_const (measurable_bilocalStrategyFiber A hA g)

/-- General postselected bilocal set $\mathcal{I}_f^{(n)}(\mathcal{N}_{\mathrm{biloc}})$
parameterized by a pair postselection tensor `ps : (Fin n × Fin n) → PMF Bool`. -/
def bilocalGeneralPostselectedSet (Out : Fin bilocalNetwork.numStrategies → Type u)
    [∀ k, Fintype (Out k)] (n : ℕ) (ps : (Fin n × Fin n) → PMF Bool)
    (hpos : (∑ u : Fin n × Fin n, ps u true) ≠ 0) :
    Set (PMF (SingleOutcome bilocalNetwork Out)) :=
  {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
      (A : ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → Ω → Out k)
      (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}),
      mixPMF Λ (fun x ↦
        measurable_bilocalPairSourcePMF n (postselectPairPMF n ps hpos) A hA x) =
        p.prod p}

/-- Definitional unfolding of `bilocalGeneralPostselectedSet`. -/
theorem bilocalGeneralPostselectedSet_def
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (n : ℕ) (ps : (Fin n × Fin n) → PMF Bool)
    (hpos : (∑ u : Fin n × Fin n, ps u true) ≠ 0) :
    bilocalGeneralPostselectedSet Out n ps hpos =
      {p | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
          (A : ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → Ω → Out k)
          (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}),
          mixPMF Λ (fun x ↦
            measurable_bilocalPairSourcePMF n (postselectPairPMF n ps hpos) A hA x) =
            p.prod p} := by rfl

/-- Membership characterization for `bilocalGeneralPostselectedSet`. -/
@[simp, grind =] theorem mem_bilocalGeneralPostselectedSet_iff
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)]
    (n : ℕ) (ps : (Fin n × Fin n) → PMF Bool)
    (hpos : (∑ u : Fin n × Fin n, ps u true) ≠ 0)
    (p : PMF (SingleOutcome bilocalNetwork Out)) :
    p ∈ bilocalGeneralPostselectedSet Out n ps hpos ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
        (A : ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → Ω → Out k)
        (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}),
        mixPMF Λ (fun x ↦
          measurable_bilocalPairSourcePMF n (postselectPairPMF n ps hpos) A hA x) =
          p.prod p := Iff.rfl

end GeneralPostselection

section DistinctPostselection

/-- Distinctness postselection tensor $f_{\neq}^{(2)}$ outputting `true` iff the two inputs are
distinct. -/
def distinctPostselectTensor (n : ℕ) : (Fin n × Fin n) → PMF Bool :=
  fun u ↦ PMF.pure (decide (u.1 ≠ u.2))

/-- Definitional unfolding of `distinctPostselectTensor`. -/
theorem distinctPostselectTensor_def (n : ℕ) :
    distinctPostselectTensor n = fun u ↦ PMF.pure (decide (u.1 ≠ u.2)) := by rfl

/-- Pointwise evaluation of `distinctPostselectTensor`. -/
@[simp, grind =] theorem distinctPostselectTensor_apply (n : ℕ) (u : Fin n × Fin n)
    (b : Bool) :
    distinctPostselectTensor n u b = if b = decide (u.1 ≠ u.2) then 1 else 0 := by
  classical
  rw [distinctPostselectTensor_def, PMF.pure_apply]
  by_cases h : b = decide (u.1 ≠ u.2) <;> simp [h]

/-- Exact sum of `true` weights of `distinctPostselectTensor n`: $n(n-1)$. -/
theorem sum_distinctPostselectTensor_eq (n : ℕ) :
    (∑ u : Fin n × Fin n, distinctPostselectTensor n u true) = ((n * (n - 1) : ℕ) : ℝ≥0∞) := by
  classical
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, distinctPostselectTensor n (i, j) true) = ((n - 1 : ℕ) : ℝ≥0∞) := by
    intro i
    have hrew : (∑ j : Fin n, distinctPostselectTensor n (i, j) true) =
        ∑ j : Fin n, (if j ≠ i then (1 : ℝ≥0∞) else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [distinctPostselectTensor_apply]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

/-- Nonvanishing of total acceptance probability of `distinctPostselectTensor n` for `2 ≤ n`. -/
theorem sum_distinctPostselectTensor_ne_zero (n : ℕ) (h2 : 2 ≤ n) :
    (∑ u : Fin n × Fin n, distinctPostselectTensor n u true) ≠ 0 := by
  rw [sum_distinctPostselectTensor_eq]
  exact Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'

/-- Pointwise `ENNReal` formula for `uniformDistinctPMF (Fin 2) n` on pairs `![i, j]`. -/
theorem uniformDistinctPMF_pair_apply (n : ℕ) (h2 : Fintype.card (Fin 2) ≤ n) (hn : 0 < n)
    (i j : Fin n) :
    uniformDistinctPMF (Fin 2) n h2 hn ![i, j] =
      if i ≠ j then ((n * (n - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformDistinctPMF_apply, Fintype.card_fin]
  have hdf : Nat.descFactorial n 2 = n * (n - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]
  have hinj : Function.Injective ![i, j] ↔ i ≠ j := by
    refine ⟨fun h heq ↦ Fin.zero_ne_one (h (by simp [heq])), fun hne x y hxy ↦ ?_⟩
    fin_cases x <;> fin_cases y
    · rfl
    · exact False.elim (hne (by simpa using hxy))
    · exact False.elim (hne (by simpa using hxy.symm))
    · rfl
  by_cases hij : i ≠ j
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hij).elim, Set.indicator_of_mem (hinj.mpr hij), hdf]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hij hc).elim, Set.indicator_of_notMem (mt hinj.mp hij)]

/-- Real-valued pair probability formula:
$\mathrm{P}(i, j) = \frac{1}{n(n - 1)}(1 - \delta_{ij})$. -/
theorem toReal_uniformDistinctPMF_pair (n : ℕ) (h2 : Fintype.card (Fin 2) ≤ n) (hn : 0 < n)
    (i j : Fin n) :
    (uniformDistinctPMF (Fin 2) n h2 hn ![i, j]).toReal =
      if i ≠ j then 1 / ((n : ℝ) * (n - 1)) else 0 := by
  rw [uniformDistinctPMF_pair_apply]
  have h1n : 1 ≤ n := by
    have h2' : 2 ≤ n := by simpa using h2
    omega
  split_ifs with hij
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_sub h1n,
      Nat.cast_one, one_div]
  · simp

/-- Equality between `postselectPairPMF` with `distinctPostselectTensor n` and the pair
marginal of `uniformDistinctPMF (Fin 2) n`. -/
theorem postselectPairPMF_distinctPostselectTensor (n : ℕ) (h2 : 2 ≤ n) :
    postselectPairPMF n (distinctPostselectTensor n)
        (sum_distinctPostselectTensor_ne_zero n h2) =
      (uniformDistinctPMF (Fin 2) n (by simpa using h2)
        (Nat.lt_of_lt_of_le (by decide) h2)).map (fun u ↦ (u 0, u 1)) := by
  classical
  ext ⟨i, j⟩
  rw [postselectPairPMF_apply, sum_distinctPostselectTensor_eq, PMF.map_apply, tsum_fintype]
  have huniq : ∀ u : Fin 2 → Fin n, ((i, j) = (u 0, u 1)) ↔ u = ![i, j] := fun u ↦ by
    refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ by subst h; rfl⟩
    fin_cases r
    · exact (Prod.mk.inj h).1.symm
    · exact (Prod.mk.inj h).2.symm
  trans if i ≠ j then ((n * (n - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0
  · by_cases hij : i ≠ j <;> simp [hij]
  · symm
    trans ∑ u : Fin 2 → Fin n,
        if u = ![i, j] then uniformDistinctPMF (Fin 2) n (by simpa using h2)
          (Nat.lt_of_lt_of_le (by decide) h2) u else 0
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h : (i, j) = (u 0, u 1)
      · have h' := (huniq u).mp h
        simp only [h, h', ↓reduceIte]
      · have h' : u ≠ ![i, j] := fun hc ↦ h ((huniq u).mpr hc)
        simp only [h, h', ↓reduceIte]
    · rw [Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ ![i, j])).elim,
        uniformDistinctPMF_pair_apply]

/-- Distinctness-postselected bilocal set $\mathcal{I}_{\neq}^{(n)}(\mathcal{N}_{\mathrm{biloc}})$,
specialized via `uniformDistinctPMF (Fin 2) n`. -/
def bilocalPostselectedDistinctSet (Out : Fin bilocalNetwork.numStrategies → Type u)
    [∀ k, Fintype (Out k)] (n : ℕ) : Set (PMF (SingleOutcome bilocalNetwork Out)) :=
  {p | ∃ (h2 : 2 ≤ n) (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω)
      (_ : IsProbabilityMeasure Λ)
      (A : ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → Ω → Out k)
      (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}),
      mixPMF Λ (fun x ↦ measurable_bilocalPairSourcePMF n
        ((uniformDistinctPMF (Fin 2) n (by simpa using h2)
          (Nat.lt_of_lt_of_le (by decide) h2)).map (fun u ↦ (u 0, u 1))) A hA x) =
        p.prod p}

/-- Definitional unfolding of `bilocalPostselectedDistinctSet`. -/
theorem bilocalPostselectedDistinctSet_def
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)] (n : ℕ) :
    bilocalPostselectedDistinctSet Out n =
      {p | ∃ (h2 : 2 ≤ n) (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω)
          (_ : IsProbabilityMeasure Λ)
          (A : ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → Ω → Out k)
          (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}),
          mixPMF Λ (fun x ↦ measurable_bilocalPairSourcePMF n
            ((uniformDistinctPMF (Fin 2) n (by simpa using h2)
              (Nat.lt_of_lt_of_le (by decide) h2)).map (fun u ↦ (u 0, u 1))) A hA x) =
            p.prod p} := by rfl

/-- Membership characterization for `bilocalPostselectedDistinctSet`. -/
@[simp, grind =] theorem mem_bilocalPostselectedDistinctSet_iff
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)] (n : ℕ)
    (p : PMF (SingleOutcome bilocalNetwork Out)) :
    p ∈ bilocalPostselectedDistinctSet Out n ↔
      ∃ (h2 : 2 ≤ n) (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω)
        (_ : IsProbabilityMeasure Λ)
        (A : ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → Ω → Out k)
        (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}),
        mixPMF Λ (fun x ↦ measurable_bilocalPairSourcePMF n
          ((uniformDistinctPMF (Fin 2) n (by simpa using h2)
            (Nat.lt_of_lt_of_le (by decide) h2)).map (fun u ↦ (u 0, u 1))) A hA x) =
          p.prod p := Iff.rfl

/-- For `2 ≤ n`, `bilocalPostselectedDistinctSet` equals the specialization of
`bilocalGeneralPostselectedSet` to `distinctPostselectTensor n`. -/
theorem bilocalPostselectedDistinctSet_eq_general
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)]
    {n : ℕ} (h2 : 2 ≤ n) :
    bilocalPostselectedDistinctSet Out n =
      bilocalGeneralPostselectedSet Out n (distinctPostselectTensor n)
        (sum_distinctPostselectTensor_ne_zero n h2) := by
  have hnu := (postselectPairPMF_distinctPostselectTensor n h2).symm
  ext p
  constructor
  · rintro ⟨_, Ω, hΩ, Λ, hΛ, A, hA, heq⟩; refine ⟨Ω, hΩ, Λ, hΛ, A, hA, ?_⟩
    ext x; simpa [mixPMF_apply, hnu] using congrArg (fun μ ↦ μ x) heq
  · rintro ⟨Ω, hΩ, Λ, hΛ, A, hA, heq⟩; refine ⟨h2, Ω, hΩ, Λ, hΛ, A, hA, ?_⟩
    ext x; simpa [mixPMF_apply, hnu] using congrArg (fun μ ↦ μ x) heq

private def leftSourceIdx (n : ℕ) (i : Fin n) : Fin (2 * n) := ⟨i.1, by omega⟩
private def rightSourceIdx (n : ℕ) (j : Fin n) : Fin (2 * n) := ⟨n + j.1, by omega⟩

private lemma leftSourceIdx_inj {n : ℕ} {i₁ i₂ : Fin n}
    (h : leftSourceIdx n i₁ = leftSourceIdx n i₂) : i₁ = i₂ :=
  Fin.ext (by simpa [leftSourceIdx] using congrArg Fin.val h)

private lemma rightSourceIdx_inj {n : ℕ} {j₁ j₂ : Fin n}
    (h : rightSourceIdx n j₁ = rightSourceIdx n j₂) : j₁ = j₂ :=
  Fin.ext (by have := congrArg Fin.val h; dsimp only [rightSourceIdx] at this; omega)

private lemma leftSourceIdx_ne_rightSourceIdx {n : ℕ} (i j : Fin n) :
    leftSourceIdx n i ≠ rightSourceIdx n j := fun h ↦ by
  have := congrArg Fin.val h; dsimp only [leftSourceIdx, rightSourceIdx] at this; omega

private def pairSelectEmbedding (n : ℕ) (i₁ i₂ j₁ j₂ : Fin n)
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    (Fin bilocalNetwork.numSources ⊕ Fin bilocalNetwork.numSources) ↪ Fin (2 * n) where
  toFun
    | Sum.inl ⟨0, _⟩ => leftSourceIdx n i₁
    | Sum.inl ⟨1, _⟩ => rightSourceIdx n j₁
    | Sum.inr ⟨0, _⟩ => leftSourceIdx n i₂
    | Sum.inr ⟨1, _⟩ => rightSourceIdx n j₂
  inj' s₁ s₂ h := by
    have hval := congrArg Fin.val h
    rcases s₁ with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases s₂ with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      have ha2 : a < 2 := ha <;> have hb2 : b < 2 := hb <;>
      interval_cases a <;> interval_cases b <;> dsimp only at h hval
    all_goals
      first
      | rfl
      | exact False.elim (hi (leftSourceIdx_inj h))
      | exact False.elim (hi (leftSourceIdx_inj h).symm)
      | exact False.elim (hj (rightSourceIdx_inj h))
      | exact False.elim (hj (rightSourceIdx_inj h).symm)
      | (dsimp only [leftSourceIdx, rightSourceIdx] at hval; omega)

private lemma measurePreserving_sourceMeasure_embedding {κ : Type*} [Fintype κ] {m : ℕ}
    (e : κ ↪ Fin m) :
    MeasurePreserving (fun (x : SourceSpace m) k ↦ x (e k)) (sourceMeasure m)
      (Measure.pi fun _ : κ ↦ (volume : Measure unitInterval)) := by
  classical
  have hm : Measurable (fun (x : SourceSpace m) k ↦ x (e k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (e k)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : Fin m → Set unitInterval :=
    fun i ↦ if hi : i ∈ Set.range e then s (Classical.choose hi) else Set.univ
  have hpre : ((fun (x : SourceSpace m) k ↦ x (e k)) ⁻¹' Set.univ.pi s) = Set.univ.pi t := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    constructor
    · intro hx i; split_ifs with hi
      · have hx' := hx (Classical.choose hi)
        rwa [Classical.choose_spec hi] at hx'
      · trivial
    · intro hx k
      have hk : e k ∈ Set.range e := ⟨k, rfl⟩
      have h := hx (e k)
      have heq : (if hi : e k ∈ Set.range e then s (Classical.choose hi) else Set.univ) =
          s (Classical.choose hk) := by split_ifs; rfl
      rw [heq] at h
      rwa [e.injective (Classical.choose_spec hk)] at h
  rw [hpre, sourceMeasure_def, Measure.pi_pi,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m ↦ i ∈ Set.range e)]
  have hnot : ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ Set.range e),
      (volume : Measure unitInterval) (t i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hni : i ∉ Set.range e := (Finset.mem_filter.mp hi).2
    have ht : t i = Set.univ := by dsimp only [t]; split_ifs; rfl
    rw [ht, measure_univ]
  have himg : Finset.univ.filter (fun i : Fin m ↦ i ∈ Set.range e) = Finset.univ.image e := by
    ext i; simp
  rw [hnot, mul_one, himg, Finset.prod_image (fun a _ b _ hab ↦ e.injective hab)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp only [t]; split_ifs with hk
  · rw [e.injective (Classical.choose_spec hk)]
  · exact (hk ⟨k, rfl⟩).elim

private lemma sourceMeasure_pair_embedding_prod {m : ℕ}
    (e : (Fin bilocalNetwork.numSources ⊕ Fin bilocalNetwork.numSources) ↪ Fin m)
    {E₁ E₂ : Set (SourceSpace bilocalNetwork.numSources)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    sourceMeasure m {x : SourceSpace m |
        (fun s : Fin bilocalNetwork.numSources ↦ x (e (Sum.inl s))) ∈ E₁ ∧
          (fun s : Fin bilocalNetwork.numSources ↦ x (e (Sum.inr s))) ∈ E₂} =
      sourceMeasure bilocalNetwork.numSources E₁ *
        sourceMeasure bilocalNetwork.numSources E₂ := by
  have h1 := measurePreserving_sourceMeasure_embedding e
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin bilocalNetwork.numSources ⊕ Fin bilocalNetwork.numSources ↦ unitInterval))
      (Measure.pi fun _ : Fin bilocalNetwork.numSources ⊕ Fin bilocalNetwork.numSources ↦
        (volume : Measure unitInterval))
      ((sourceMeasure bilocalNetwork.numSources).prod
        (sourceMeasure bilocalNetwork.numSources)) := by
    rw [sourceMeasure_def]; exact measurePreserving_sumPiEquivProdPi _
  have h12 := h2.comp h1
  have hpre : ((MeasurableEquiv.sumPiEquivProdPi _) ∘
      fun (x : SourceSpace m) k ↦ x (e k)) ⁻¹' (E₁ ×ˢ E₂) =
      {x : SourceSpace m |
        (fun s : Fin bilocalNetwork.numSources ↦ x (e (Sum.inl s))) ∈ E₁ ∧
          (fun s : Fin bilocalNetwork.numSources ↦ x (e (Sum.inr s))) ∈ E₂} := by ext x; rfl
  rw [← hpre, h12.measure_preimage (hE₁.prod hE₂).nullMeasurableSet, Measure.prod_prod]

private def simpleSelectorBase {Out : Fin bilocalNetwork.numStrategies → Type u}
    (n : ℕ) (f₀ : ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k) :
    ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → SourceSpace (2 * n) → Out k
  | ⟨0, _⟩ => fun u x ↦
      f₀ ⟨0, Nat.zero_lt_succ 2⟩ (fun _ ↦ x (leftSourceIdx n (u ⟨0, Nat.zero_lt_one⟩)))
  | ⟨1, _⟩ => fun u x ↦
      f₀ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (fun r ↦
        if r.1 = 0 then x (leftSourceIdx n (u ⟨0, Nat.zero_lt_two⟩))
        else x (rightSourceIdx n (u ⟨1, Nat.one_lt_two⟩)))
  | ⟨2, _⟩ => fun u x ↦
      f₀ ⟨2, Nat.succ_lt_succ (Nat.one_lt_succ_succ 0)⟩
        (fun _ ↦ x (rightSourceIdx n (u ⟨0, Nat.zero_lt_one⟩)))

private lemma measurable_simpleSelectorBase {Out : Fin bilocalNetwork.numStrategies → Type u}
    (n : ℕ) (f₀ : ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k)
    (hf₀ : ∀ k, IsMeasurableFiber (f₀ k))
    (k : Fin bilocalNetwork.numStrategies) (u : Fin (bilocalNetwork.inputArity k) → Fin n)
    (a : Out k) :
    MeasurableSet {x : SourceSpace (2 * n) | simpleSelectorBase n f₀ k u x = a} := by
  rcases k with ⟨k, hk⟩; have hk3 : k < 3 := hk; interval_cases k
  · have hm : Measurable (fun (x : SourceSpace (2 * n))
        (_ : Fin (bilocalNetwork.inputArity ⟨0, Nat.zero_lt_succ 2⟩)) ↦
        x (leftSourceIdx n (u ⟨0, Nat.zero_lt_one⟩))) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact hm ((isMeasurableFiber_iff _).mp (hf₀ ⟨0, Nat.zero_lt_succ 2⟩) a)
  · have hm : Measurable (fun (x : SourceSpace (2 * n))
        (r : Fin (bilocalNetwork.inputArity ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)) ↦
        if r.1 = 0 then x (leftSourceIdx n (u ⟨0, Nat.zero_lt_two⟩))
        else x (rightSourceIdx n (u ⟨1, Nat.one_lt_two⟩))) :=
      measurable_pi_iff.mpr fun _ ↦ by split_ifs <;> exact measurable_pi_apply _
    exact hm ((isMeasurableFiber_iff _).mp
      (hf₀ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) a)
  · have hm : Measurable (fun (x : SourceSpace (2 * n))
        (_ : Fin (bilocalNetwork.inputArity ⟨2, Nat.succ_lt_succ (Nat.one_lt_succ_succ 0)⟩)) ↦
        x (rightSourceIdx n (u ⟨0, Nat.zero_lt_one⟩))) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact hm ((isMeasurableFiber_iff _).mp
      (hf₀ ⟨2, Nat.succ_lt_succ (Nat.one_lt_succ_succ 0)⟩) a)

private lemma bilocalPairSourceEval_simpleSelectorBase
    {Out : Fin bilocalNetwork.numStrategies → Type u} {n : ℕ}
    (f₀ : ∀ k, (Fin (bilocalNetwork.inputArity k) → unitInterval) → Out k)
    (x : SourceSpace (2 * n)) (ij : (Fin n × Fin n) × (Fin n × Fin n)) :
    bilocalPairSourceEval (fun k u ↦ simpleSelectorBase n f₀ k u x) ij =
      (singleNetworkEval bilocalNetwork f₀
          (fun s : Fin bilocalNetwork.numSources ↦
            if s.1 = 0 then x (leftSourceIdx n ij.1.1) else x (rightSourceIdx n ij.2.1)),
       singleNetworkEval bilocalNetwork f₀
          (fun s : Fin bilocalNetwork.numSources ↦
            if s.1 = 0 then x (leftSourceIdx n ij.1.2) else x (rightSourceIdx n ij.2.2))) := by
  rw [bilocalPairSourceEval_apply]
  ext ⟨p, hp⟩ <;>
    (have hp3 : p < 3 := hp; interval_cases p <;> dsimp only <;> rw [singleNetworkEval_apply])
  · rfl
  · change f₀ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ _ =
      f₀ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ _
    congr 1; funext ⟨r, hr⟩; have hr2 : r < 2 := hr; interval_cases r <;> rfl
  · rfl
  · rfl
  · change f₀ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ _ =
      f₀ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ _
    congr 1; funext ⟨r, hr⟩; have hr2 : r < 2 := hr; interval_cases r <;> rfl
  · rfl

/-- **Lemma `lem:simple proof`** (general `2 ≤ n`): any causally compatible bilocal
distribution belongs to $\mathcal{I}_{\neq}^{(n)}(\mathcal{N}_{\mathrm{biloc}})$ via the
explicit continuous-source selector construction. -/
theorem singleCausalCompatibleSet_subset_bilocalPostselectedDistinctSet
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)]
    {n : ℕ} (h2 : 2 ≤ n) :
    singleCausalCompatibleSet bilocalNetwork Out ⊆ bilocalPostselectedDistinctSet Out n := by
  classical
  intro p hp
  rcases (mem_singleCausalCompatibleSet_iff _ _ _).mp hp with ⟨f₀, hf₀, hfp⟩
  let Ω : Type u := ULift.{u} (SourceSpace (2 * n))
  let hmeas_ulift : Measurable (ULift.up : SourceSpace (2 * n) → Ω) :=
    (MeasurableEquiv.ulift : Ω ≃ᵐ SourceSpace (2 * n)).symm.measurable
  let Λ : Measure Ω := (sourceMeasure (2 * n)).map ULift.up
  have hprob : IsProbabilityMeasure Λ :=
    (Measure.isProbabilityMeasure_map_iff hmeas_ulift.aemeasurable).mpr inferInstance
  let A : ∀ k, (Fin (bilocalNetwork.inputArity k) → Fin n) → Ω → Out k :=
    fun k u ω ↦ simpleSelectorBase n f₀ k u ω.down
  have hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a} := fun k u a ↦
    (MeasurableEquiv.ulift : Ω ≃ᵐ SourceSpace (2 * n)).measurable
      (measurable_simpleSelectorBase n f₀ hf₀ k u a)
  refine ⟨h2, Ω, inferInstance, Λ, hprob, A, hA, ?_⟩
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide) h2
  let hcard : Fintype.card (Fin 2) ≤ n := by simpa using h2
  let ν : PMF (Fin n × Fin n) :=
    (uniformDistinctPMF (Fin 2) n hcard hn).map (fun u ↦ (u 0, u 1))
  have hν_eq : ν = postselectPairPMF n (distinctPostselectTensor n)
      (sum_distinctPostselectTensor_ne_zero n h2) :=
    (postselectPairPMF_distinctPostselectTensor n h2).symm
  have hν_zero : ∀ i : Fin n, ν (i, i) = 0 := fun i ↦ by
    rw [hν_eq, postselectPairPMF_apply]; simp
  have hν_sum : ∑ u : Fin n × Fin n, ν u = 1 := (tsum_fintype ν).symm.trans ν.tsum_coe
  ext ⟨a₁, a₂⟩
  rw [mixPMF_apply, PMF.prod_apply, ← hfp]
  dsimp only [Λ]
  rw [lintegral_map (measurable_bilocalPairSourcePMF n _ A hA (a₁, a₂)) hmeas_ulift]
  have hsum_fn : (fun x : SourceSpace (2 * n) ↦
      bilocalPairSourcePMF n ν (fun k u ↦ A k u (ULift.up x)) (a₁, a₂)) =
      fun x : SourceSpace (2 * n) ↦
        ∑ ij : (Fin n × Fin n) × (Fin n × Fin n),
          ({x' : SourceSpace (2 * n) |
            bilocalPairSourceEval (fun k u ↦ simpleSelectorBase n f₀ k u x') ij =
              (a₁, a₂)}).indicator
            (fun _ ↦ ν ij.1 * ν ij.2) x := by
    ext x; rw [bilocalPairSourcePMF_apply]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases h : (a₁, a₂) = bilocalPairSourceEval (fun k u ↦ simpleSelectorBase n f₀ k u x) ij
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.symm]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun (hc : _ = (a₁, a₂)) ↦ h hc.symm)]
  have hmeas_fib : ∀ ij : (Fin n × Fin n) × (Fin n × Fin n),
      MeasurableSet {x : SourceSpace (2 * n) |
        bilocalPairSourceEval (fun k u ↦ simpleSelectorBase n f₀ k u x) ij = (a₁, a₂)} := by
    intro ij
    rw [show {x : SourceSpace (2 * n) |
        bilocalPairSourceEval (fun k u ↦ simpleSelectorBase n f₀ k u x) ij = (a₁, a₂)} =
        (⋂ p : Fin bilocalNetwork.numAgents,
          {x | simpleSelectorBase n f₀ (bilocalNetwork.strategyMap p)
            (fun r ↦ if (bilocalNetwork.connMap p r).1 = 0 then ij.1.1 else ij.2.1) x =
              a₁ p}) ∩
        (⋂ p : Fin bilocalNetwork.numAgents,
          {x | simpleSelectorBase n f₀ (bilocalNetwork.strategyMap p)
            (fun r ↦ if (bilocalNetwork.connMap p r).1 = 0 then ij.1.2 else ij.2.2) x =
              a₂ p}) by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        bilocalPairSourceEval_apply, Prod.mk.injEq, funext_iff]]
    exact (MeasurableSet.iInter fun p ↦ measurable_simpleSelectorBase n f₀ hf₀ _ _ (a₁ p)).inter
      (MeasurableSet.iInter fun p ↦ measurable_simpleSelectorBase n f₀ hf₀ _ _ (a₂ p))
  change (∫⁻ x, bilocalPairSourcePMF n ν (fun k u ↦ A k u (ULift.up x)) (a₁, a₂)
    ∂sourceMeasure (2 * n)) = _
  rw [hsum_fn, lintegral_finsetSum _ fun ij _ ↦
    Measurable.indicator measurable_const (hmeas_fib ij)]
  have hterm : ∀ ij : (Fin n × Fin n) × (Fin n × Fin n),
      (∫⁻ x, ({x' : SourceSpace (2 * n) |
          bilocalPairSourceEval (fun k u ↦ simpleSelectorBase n f₀ k u x') ij =
            (a₁, a₂)}).indicator
          (fun _ ↦ ν ij.1 * ν ij.2) x ∂sourceMeasure (2 * n)) =
        (ν ij.1 * ν ij.2) *
          (singleNetworkPMF bilocalNetwork f₀ hf₀ a₁ *
            singleNetworkPMF bilocalNetwork f₀ hf₀ a₂) := by
    intro ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩
    rw [lintegral_indicator (hmeas_fib _), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    by_cases hi : i₁ = i₂
    · subst hi; rw [hν_zero i₁, zero_mul, zero_mul, zero_mul]
    · by_cases hj : j₁ = j₂
      · subst hj; rw [hν_zero j₁, mul_zero, zero_mul, zero_mul]
      · let e := pairSelectEmbedding n i₁ i₂ j₁ j₂ hi hj
        let E₁ : Set (SourceSpace bilocalNetwork.numSources) :=
          {y | singleNetworkEval bilocalNetwork f₀ y = a₁}
        let E₂ : Set (SourceSpace bilocalNetwork.numSources) :=
          {y | singleNetworkEval bilocalNetwork f₀ y = a₂}
        have hset : {x : SourceSpace (2 * n) |
            bilocalPairSourceEval (fun k u ↦ simpleSelectorBase n f₀ k u x)
              ((i₁, i₂), (j₁, j₂)) = (a₁, a₂)} =
            {x : SourceSpace (2 * n) |
              (fun s : Fin bilocalNetwork.numSources ↦ x (e (Sum.inl s))) ∈ E₁ ∧
                (fun s : Fin bilocalNetwork.numSources ↦ x (e (Sum.inr s))) ∈ E₂} := by
          ext x
          rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, bilocalPairSourceEval_simpleSelectorBase,
            Prod.mk.injEq]
          have hs1 : (fun s : Fin bilocalNetwork.numSources ↦ x (e (Sum.inl s))) =
              fun s ↦ if s.1 = 0 then x (leftSourceIdx n i₁) else x (rightSourceIdx n j₁) := by
            funext ⟨s, hs⟩; have hs2 : s < 2 := hs; interval_cases s <;> rfl
          have hs2 : (fun s : Fin bilocalNetwork.numSources ↦ x (e (Sum.inr s))) =
              fun s ↦ if s.1 = 0 then x (leftSourceIdx n i₂) else x (rightSourceIdx n j₂) := by
            funext ⟨s, hs⟩; have hs2 : s < 2 := hs; interval_cases s <;> rfl
          simp only [E₁, E₂, Set.mem_ofPred_eq, hs1, hs2]
        rw [hset, sourceMeasure_pair_embedding_prod e
          (measurableSet_singleNetworkEval_eq bilocalNetwork f₀ hf₀ a₁)
          (measurableSet_singleNetworkEval_eq bilocalNetwork f₀ hf₀ a₂),
          singleNetworkPMF_apply, singleNetworkPMF_apply]
  have hsum1 : (∑ x : Fin n, ∑ y : Fin n, ν (x, y)) = 1 :=
    (Fintype.sum_prod_type _).symm.trans hν_sum
  have hnu : (∑ x : Fin n, ∑ y : Fin n, ∑ x₁ : Fin n, ∑ y₁ : Fin n,
      ν (x, y) * ν (x₁, y₁)) = 1 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum1, mul_one]
  simp_rw [hterm, ← Finset.sum_mul, Fintype.sum_prod_type]
  rw [hnu, one_mul]

/-- **Lemma `lem:simple proof`** (`n = 2`): any causally compatible bilocal distribution
belongs to $\mathcal{I}_{\neq}^{(2)}(\mathcal{N}_{\mathrm{biloc}})$ via the explicit
4-source (`ULift.{u} (SourceSpace 4)`) selector construction. -/
theorem singleCausalCompatibleSet_subset_bilocalPostselectedDistinctSet_two
    (Out : Fin bilocalNetwork.numStrategies → Type u) [∀ k, Fintype (Out k)] :
    singleCausalCompatibleSet bilocalNetwork Out ⊆ bilocalPostselectedDistinctSet Out 2 :=
  singleCausalCompatibleSet_subset_bilocalPostselectedDistinctSet Out le_rfl

end DistinctPostselection

end Papers.arxiv_2202_04103
