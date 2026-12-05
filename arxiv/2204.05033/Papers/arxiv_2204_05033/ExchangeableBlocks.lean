module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lampros Gavalakis, Ioannis Kontoyiannis,
   "Information in probability: Another information-theoretic proof of a finite de Finetti
   theorem", arXiv:2204.05033, https://arxiv.org/abs/2204.05033. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05033.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Logic.Equiv.Sum
import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Exchangeable Blocks, Type-Class Conditioning, and Joint Convexity Chain (`arXiv:2204.05033`)

Formalizes the finite-exchangeability conditioning and block-decomposition steps from
Subsection 2.1 of Gavalakis and Kontoyiannis (`arXiv:2204.05033`):

1. **Fiber permutation characterization**: equal empirical measures iff related by a permutation
   (`exists_perm_of_empiricalMeasure_eq`), defining `finTypeClass n Q`.
2. **Uniformity on type classes**: under `ExchangeableAt P X n`,
   `prefixLaw P X n` is constant on `finTypeClass n Q` and equals the conditional i.i.d. uniform
   law (`condPrefixLaw_eq_condPiUniform_finTypeClass`).
3. **The $k = 1$ identity**: `prefixLaw P X 1 = mixtureIID 1 (empiricalLaw P X n)`.
4. **Block equivalence and marginal set equivalence**: `blockSplitEquiv l k A` identifies
   `finTypeClass (l * k) Q` with block arrays whose empirical law lies in `avgMarginalSet k Q`,
   whose block-`0` projection yields the `iidBlockCondProb`-weighted mixture.
5. **Joint convexity chain**: two applications of
   `InformationTheory.klDiv_finset_sum_le` yield `klDiv_prefixLaw_le_condExp_klDiv`.

## Main declarations

* `Papers.arxiv_2204_05033.exists_perm_of_empiricalMeasure_eq`,
  `Papers.arxiv_2204_05033.finTypeClass`, `Papers.arxiv_2204_05033.finEmpiricalTypes`,
  `Papers.arxiv_2204_05033.avgMarginalTypes`, `Papers.arxiv_2204_05033.iidBlockCondProb`.
* `Papers.arxiv_2204_05033.condPrefixLaw_eq_uniformOn_finTypeClass`,
  `Papers.arxiv_2204_05033.condPrefixLaw_eq_condPiUniform_finTypeClass`,
  `Papers.arxiv_2204_05033.prefixLaw_one_eq_mixtureIID_one`,
  `Papers.arxiv_2204_05033.klDiv_prefixLaw_one_eq_zero`.
* `Papers.arxiv_2204_05033.blockSplitEquiv`,
  `Papers.arxiv_2204_05033.empiricalMeasure_mem_avgMarginalSet_iff`,
  `Papers.arxiv_2204_05033.map_blockSplitEquiv_uniformOn_finTypeClass`,
  `Papers.arxiv_2204_05033.condPiUniformProd_eq_uniformOn_avgMarginalSet`,
  `Papers.arxiv_2204_05033.map_eval_zero_uniformOn_finTypeClass`,
  `Papers.arxiv_2204_05033.map_eval_zero_uniformOn_avgMarginalSet`,
  `Papers.arxiv_2204_05033.klDiv_prefixLaw_le_condExp_klDiv`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & errata

Steps 1–3 and Subsection 2.1 of
`main.tex`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2204_05033

section Helpers

private lemma measurableSet_singleton_probabilityMeasure {A : Type*} [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (Q : ProbabilityMeasure A) :
    MeasurableSet ({Q} : Set (ProbabilityMeasure A)) := by
  have heq : ({Q} : Set (ProbabilityMeasure A)) =
      ⋂ a : A, (fun P : ProbabilityMeasure A ↦ (P : Measure A) {a}) ⁻¹'
        {(Q : Measure A) {a}} := by
    ext P; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h a ↦ by rw [h],
      fun h ↦ ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton h)⟩
  rw [heq]
  exact MeasurableSet.iInter fun a ↦ (measurableSet_singleton _).preimage
    ((Measure.measurable_coe (measurableSet_singleton a)).comp measurable_subtype_coe)

private lemma cond_eq_uniformOn_of_const_on_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ] {S : Set α}
    (hS_pos : 0 < μ S) (hconst : ∀ x ∈ S, ∀ y ∈ S, μ {x} = μ {y}) :
    μ[|S] = uniformOn S := by
  classical
  have hS_fin : S.Finite := Set.toFinite S
  have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hS_pos
  have ⟨x₀, hx₀⟩ := hS_ne
  let T : Finset α := hS_fin.toFinset
  have hT_coe : (T : Set α) = S := hS_fin.coe_toFinset
  have hμS_eq : μ S = (T.card : ℝ≥0∞) * μ {x₀} := by
    conv_lhs => rw [← hT_coe, ← sum_measure_singleton]
    rw [Finset.sum_congr rfl fun y hy ↦ hconst y (hS_fin.mem_toFinset.mp hy) x₀ hx₀,
      Finset.sum_const, nsmul_eq_mul]
  have hμx₀_ne0 : μ {x₀} ≠ 0 := fun h0 ↦ by simp [hμS_eq, h0] at hS_pos
  have hcard_ne0 : (T.card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x₀, hS_fin.mem_toFinset.mpr hx₀⟩).ne'
  have _ := cond_isProbabilityMeasure hS_pos.ne'
  have _ := isProbabilityMeasure_uniformOn hS_fin hS_ne
  refine Measure.ext_of_singleton fun x ↦ ?_
  by_cases hx : x ∈ S
  · have hxT : x ∈ T := hS_fin.mem_toFinset.mpr hx
    rw [cond_apply hS_fin.measurableSet,
      Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hx),
      hconst x hx x₀ hx₀, hμS_eq, ENNReal.mul_inv (Or.inl hcard_ne0) (Or.inl (by simp)),
      mul_assoc, ENNReal.inv_mul_cancel hμx₀_ne0 (measure_ne_top μ {x₀}), mul_one,
      ← hT_coe, ← Finset.coe_singleton x, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hxT), Finset.card_singleton,
      Nat.cast_one, one_div]
  · rw [cond_apply hS_fin.measurableSet, Set.inter_singleton_eq_empty.mpr hx, measure_empty,
      mul_zero, (uniformOn_eq_zero_iff hS_fin).mpr (Set.inter_singleton_eq_empty.mpr hx)]

private lemma map_equiv_uniformOn {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (e : α ≃ β) (he : Measurable e) (S : Set α) :
    (uniformOn S).map e = uniformOn (e '' S) := by
  classical
  have hS_fin : S.Finite := Set.toFinite S
  have heS_fin : (e '' S).Finite := Set.toFinite (e '' S)
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp
  have _ := isProbabilityMeasure_uniformOn hS_fin hS_ne
  have _ := isProbabilityMeasure_uniformOn heS_fin (hS_ne.image e)
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply he (measurableSet_singleton y),
    show e ⁻¹' {y} = {e.symm y} from by ext a; simp [Equiv.eq_symm_apply]]
  let T : Finset α := hS_fin.toFinset
  have hT : (T : Set α) = S := hS_fin.coe_toFinset
  have heT : ((T.image e : Finset β) : Set β) = e '' S := by rw [Finset.coe_image, hT]
  by_cases hy : e.symm y ∈ S
  · have hyT : e.symm y ∈ T := hS_fin.mem_toFinset.mpr hy
    have hy_eT : y ∈ T.image e := Finset.mem_image.mpr ⟨e.symm y, hyT, e.apply_symm_apply y⟩
    rw [← heT, ← hT, ← Finset.coe_singleton (e.symm y), uniformOn_apply_finset,
      ← Finset.coe_singleton y, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hyT),
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hy_eT),
      Finset.card_image_of_injective T e.injective, Finset.card_singleton, Finset.card_singleton]
  · have hy_nimg : y ∉ e '' S := fun ⟨a, ha, hae⟩ ↦ hy (by rwa [← hae, e.symm_apply_apply])
    rw [(uniformOn_eq_zero_iff hS_fin).mpr (Set.inter_singleton_eq_empty.mpr hy),
      (uniformOn_eq_zero_iff heS_fin).mpr (Set.inter_singleton_eq_empty.mpr hy_nimg)]

private lemma map_finset_sum_nnreal_smul {α β ι : Type*} [Finite β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {s : Finset ι} {w : ι → ℝ≥0}
    {μ : ι → Measure α} {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, w i • μ i).map f = ∑ i ∈ s, w i • (μ i).map f := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply hf (measurableSet_singleton b)]
  simp only [FunLike.coe_sum, Finset.sum_apply, Measure.coe_nnreal_smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Measure.map_apply hf (measurableSet_singleton b)]

private lemma coe_finset_sum_nnreal {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0) :
    ((∑ i ∈ s, w i : ℝ≥0) : ℝ≥0∞) = ∑ i ∈ s, (w i : ℝ≥0∞) := by
  push_cast; rfl

private lemma pi_uniformProd_singleton (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (l k : ℕ) (z : Fin l → (Fin k → A)) :
    (Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A))) {z} =
      (((Fintype.card A : ℝ≥0∞) ^ k)⁻¹) ^ l := by
  rw [Measure.pi_singleton]
  simp_rw [uniformProd_apply_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma pi_uniformProd_pos {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {l k : ℕ} {S : Set (Fin l → (Fin k → A))}
    (hS : S.Nonempty) :
    0 < (Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A))) S := by
  obtain ⟨z₀, hz₀⟩ := hS
  have hz₀_pos : 0 <
      (Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A))) {z₀} := by
    rw [pi_uniformProd_singleton, pos_iff_ne_zero]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
  exact lt_of_lt_of_le hz₀_pos (measure_mono (Set.singleton_subset_iff.mpr hz₀))

end Helpers

section FiberAndUniformity

/-- If two `Fin n`-tuples have the same empirical measure, one is a permutation of the other. -/
theorem exists_perm_of_empiricalMeasure_eq {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {n : ℕ} [NeZero n] {x y : Fin n → A}
    (hxy : empiricalMeasureOfFintype x = empiricalMeasureOfFintype y) :
    ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  classical
  have hcard (a : A) :
      (Finset.univ.filter fun i : Fin n ↦ x i = a).card =
        (Finset.univ.filter fun j : Fin n ↦ y j = a).card := by
    have hmeas := congrArg (fun Q : ProbabilityMeasure A ↦ (Q : Measure A) {a}) hxy
    rw [empiricalMeasureOfFintype_apply (measurableSet_singleton a),
      empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin] at hmeas
    have hsum := (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))).mp hmeas
    have hind (z : Fin n → A) :
        ∑ i : Fin n, ({a} : Set A).indicator (1 : A → ℝ≥0∞) (z i) =
          ((Finset.univ.filter fun i : Fin n ↦ z i = a).card : ℝ≥0∞) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : z i = a <;> simp [hi]
    rw [hind x, hind y] at hsum; exact_mod_cast hsum
  have hfib (a : A) :
      Fintype.card {j : Fin n // y j = a} = Fintype.card {i : Fin n // x i = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hcard a]
  let e : ∀ a : A, {j : Fin n // y j = a} ≃ {i : Fin n // x i = a} :=
    fun a ↦ Fintype.equivOfCardEq (hfib a)
  refine ⟨(Equiv.sigmaFiberEquiv y).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x)), funext fun j ↦ ?_⟩
  have hsy : (Equiv.sigmaFiberEquiv y).symm j = ⟨y j, ⟨j, rfl⟩⟩ := rfl
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, hsy,
    Equiv.sigmaFiberEquiv_apply]
  exact (e (y j) ⟨j, rfl⟩).2.symm

/-- The `Fin n`-type class of `n`-tuples with empirical measure `Q`. -/
def finTypeClass {A : Type*} [MeasurableSpace A] (n : ℕ) [NeZero n] (Q : ProbabilityMeasure A) :
    Set (Fin n → A) :=
  {x | empiricalMeasureOfFintype x = Q}

/-- Definitional unfolding of `finTypeClass`. -/
lemma finTypeClass_def {A : Type*} [MeasurableSpace A] (n : ℕ) [NeZero n]
    (Q : ProbabilityMeasure A) :
    finTypeClass n Q = {x | empiricalMeasureOfFintype x = Q} := by rfl

/-- Membership characterization for `finTypeClass`. -/
@[simp, grind =]
lemma mem_finTypeClass_iff {A : Type*} [MeasurableSpace A] {n : ℕ} [NeZero n]
    {Q : ProbabilityMeasure A} {x : Fin n → A} :
    x ∈ finTypeClass n Q ↔ empiricalMeasureOfFintype x = Q :=
  Iff.rfl

/-- Every `finTypeClass` over a finite alphabet is finite. -/
lemma finite_finTypeClass {A : Type*} [Finite A] [MeasurableSpace A] (n : ℕ) [NeZero n]
    (Q : ProbabilityMeasure A) : (finTypeClass n Q).Finite :=
  Set.toFinite _

/-- Every `finTypeClass` over a finite measurable-singleton alphabet is measurable. -/
lemma measurableSet_finTypeClass {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (n : ℕ) [NeZero n] (Q : ProbabilityMeasure A) :
    MeasurableSet (finTypeClass n Q) :=
  (finite_finTypeClass n Q).measurableSet

/-- Under finite exchangeability at `n`, `prefixLaw P X n` is constant on singletons in
`finTypeClass n Q`. -/
theorem prefixLaw_singleton_eq_const_on_finTypeClass {A Ω : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → A}
    {n : ℕ} [NeZero n] {Q : ProbabilityMeasure A} (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) {x y : Fin n → A}
    (hx : x ∈ finTypeClass n Q) (hy : y ∈ finTypeClass n Q) :
    prefixLaw P X n {x} = prefixLaw P X n {y} := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_empiricalMeasure_eq
    ((mem_finTypeClass_iff.mp hx).trans (mem_finTypeClass_iff.mp hy).symm)
  exact (hexch.prefixLaw_singleton_comp hX x σ).symm

private lemma empiricalLaw_singleton_eq {A Ω : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → A)
    (n : ℕ) [NeZero n] (Q : ProbabilityMeasure A) :
    empiricalLaw P X n {Q} = prefixLaw P X n (finTypeClass n Q) := by
  rw [empiricalLaw_def, Measure.map_apply measurable_empiricalMeasureOfFintype
    (measurableSet_singleton_probabilityMeasure Q), finTypeClass_def]; rfl

/-- Conditioning `prefixLaw P X n` on `finTypeClass n Q` yields `uniformOn (finTypeClass n Q)`
whenever `empiricalLaw P X n {Q} > 0`. -/
theorem condPrefixLaw_eq_uniformOn_finTypeClass {A Ω : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → A} {n : ℕ} [NeZero n] {Q : ProbabilityMeasure A}
    (hexch : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P)
    (hpos : 0 < empiricalLaw P X n {Q}) :
    (prefixLaw P X n)[|finTypeClass n Q] = uniformOn (finTypeClass n Q) := by
  rw [empiricalLaw_singleton_eq] at hpos
  exact cond_eq_uniformOn_of_const_on_singleton hpos
    fun x hx y hy ↦ prefixLaw_singleton_eq_const_on_finTypeClass hexch hX hx hy

/-- Conditioning the i.i.d. uniform measure on `Fin n → A` on `finTypeClass n Q` yields
`uniformOn (finTypeClass n Q)`. -/
theorem condPiUniform_eq_uniformOn_finTypeClass (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (n : ℕ) [NeZero n]
    (Q : ProbabilityMeasure A) :
    (Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype A).toMeasure)[|finTypeClass n Q] =
      uniformOn (finTypeClass n Q) := by
  let U := Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype A).toMeasure
  have hval (x : Fin n → A) : U {x} = ((Fintype.card A : ℝ≥0∞)⁻¹) ^ n := by
    rw [Measure.pi_singleton]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rcases (finTypeClass n Q).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  have hpos : 0 < U (finTypeClass n Q) := by
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hx₀))
    rw [hval x₀, pos_iff_ne_zero]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  exact cond_eq_uniformOn_of_const_on_singleton hpos fun x _ y _ ↦ (hval x).trans (hval y).symm

/-- Conditional uniformity equivalence: for an exchangeable sequence and any
`n`-type `Q` of positive empirical probability, the conditional prefix law given
`finTypeClass n Q` equals the conditional i.i.d. uniform law given `finTypeClass n Q`. -/
theorem condPrefixLaw_eq_condPiUniform_finTypeClass {A Ω : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → A} {n : ℕ} [NeZero n] {Q : ProbabilityMeasure A}
    (hexch : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P)
    (hpos : 0 < empiricalLaw P X n {Q}) :
    (prefixLaw P X n)[|finTypeClass n Q] =
      (Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype A).toMeasure)[|finTypeClass n Q] :=
  (condPrefixLaw_eq_uniformOn_finTypeClass hexch hX hpos).trans
    (condPiUniform_eq_uniformOn_finTypeClass A n Q).symm

end FiberAndUniformity

section DimensionOneIdentity

private lemma prefixLaw_eval_eq_eval_zero {A Ω : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → A}
    {n : ℕ} [NeZero n] (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) (i : Fin n) (a : A) :
    prefixLaw P X n ((fun x : Fin n → A ↦ x i) ⁻¹' {a}) =
      prefixLaw P X n ((fun x : Fin n → A ↦ x 0) ⁻¹' {a}) := by
  have hm (j : Fin n) : MeasurableSet ((fun x : Fin n → A ↦ x j) ⁻¹' {a}) :=
    (measurableSet_singleton a).preimage (measurable_pi_apply j)
  let σ : Equiv.Perm (Fin n) := Equiv.swap 0 i
  conv_lhs =>
    rw [prefixLaw_def, blockLaw_apply_of_measurable P X (fun j : Fin n ↦ j.val) hX (hm i)]
  conv_rhs =>
    rw [← hexch σ, blockLaw_apply_of_measurable P X (fun j : Fin n ↦ (σ j).val)
      (fun j ↦ hX (σ j)) (hm 0)]
  congr 1

private lemma prefixLaw_one_singleton_eq_eval_zero {A Ω : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → A}
    {n : ℕ} [NeZero n] (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) (a : A) :
    prefixLaw P X 1 {fun _ ↦ a} =
      prefixLaw P X n ((fun x : Fin n → A ↦ x 0) ⁻¹' {a}) := by
  have h1n : 1 ≤ n := NeZero.one_le
  rw [← map_prefixLaw_castLE P h1n hX,
    Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castLE h1n j))
      (measurableSet_singleton (fun _ : Fin 1 ↦ a))]
  congr 1; ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one]; rfl

/-- Singleton evaluation of `prefixLaw P X 1` as the `empiricalLaw P X n`-integral of `Q {a}`. -/
theorem prefixLaw_one_apply_const {A Ω : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → A} {n : ℕ} [NeZero n]
    (hexch : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) (a : A) :
    prefixLaw P X 1 {fun _ ↦ a} =
      ∫⁻ Q : ProbabilityMeasure A, (Q : Measure A) {a} ∂(empiricalLaw P X n) := by
  have hmQ : Measurable (fun Q : ProbabilityMeasure A ↦ (Q : Measure A) {a}) :=
    (Measure.measurable_coe (measurableSet_singleton a)).comp measurable_subtype_coe
  rw [empiricalLaw_def, lintegral_map hmQ measurable_empiricalMeasureOfFintype]
  have hpt (x : Fin n → A) :
      (empiricalMeasureOfFintype x : Measure A) {a} =
        ((n : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ({a} : Set A).indicator 1 (x i) := by
    rw [empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin]
  have hind_meas (i : Fin n) :
      Measurable (fun x : Fin n → A ↦ ({a} : Set A).indicator (1 : A → ℝ≥0∞) (x i)) :=
    (measurable_const.indicator (measurableSet_singleton a)).comp (measurable_pi_apply i)
  simp_rw [hpt]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hind_meas i),
    lintegral_finsetSum _ fun i _ ↦ hind_meas i]
  have hterm (i : Fin n) :
      ∫⁻ x : Fin n → A, ({a} : Set A).indicator (1 : A → ℝ≥0∞) (x i) ∂(prefixLaw P X n) =
        prefixLaw P X 1 {fun _ ↦ a} := by
    rw [show (fun x : Fin n → A ↦ ({a} : Set A).indicator (1 : A → ℝ≥0∞) (x i)) =
        ((fun x : Fin n → A ↦ x i) ⁻¹' {a}).indicator 1 from
          funext fun x ↦ by by_cases hxi : x i = a <;> simp [hxi],
      lintegral_indicator_one ((measurableSet_singleton a).preimage (measurable_pi_apply i)),
      prefixLaw_eval_eq_eval_zero hexch hX i a, prefixLaw_one_singleton_eq_eval_zero hX a]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n),
    one_mul]

/-- The $k = 1$ identity: under `ExchangeableAt P X n` with `1 ≤ n`, the one-coordinate law
`prefixLaw P X 1` coincides with `mixtureIID 1 (empiricalLaw P X n)`. -/
theorem prefixLaw_one_eq_mixtureIID_one {A Ω : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → A}
    {n : ℕ} [NeZero n] (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    prefixLaw P X 1 = mixtureIID 1 (empiricalLaw P X n) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hy : y = fun _ : Fin 1 ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hy, prefixLaw_one_apply_const hexch hX (y 0), mixtureIID_one_apply_const]

/-- For `k = 1`, the relative entropy between `prefixLaw P X 1` and
`mixtureIID 1 (empiricalLaw P X n)` vanishes. -/
theorem klDiv_prefixLaw_one_eq_zero {A Ω : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → A} {n : ℕ} [NeZero n] (hexch : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X 1) (mixtureIID 1 (empiricalLaw P X n)) = 0 := by
  conv_lhs => rw [← prefixLaw_one_eq_mixtureIID_one hexch hX]
  exact klDiv_self _

end DimensionOneIdentity

section BlockDecomposition

/-- Bijection splitting a length-`l * k` vector into `l` blocks of length `k` via
`finProdFinEquiv : Fin l × Fin k ≃ Fin (l * k)`. -/
@[expose]
def blockSplitEquiv (l k : ℕ) (A : Type*) : (Fin (l * k) → A) ≃ (Fin l → (Fin k → A)) where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun z r := z (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  left_inv x := by ext r; dsimp only; exact congrArg x (finProdFinEquiv.apply_symm_apply r)
  right_inv z := by ext i j; dsimp only; simp

/-- Evaluation of `blockSplitEquiv`. -/
@[simp, grind =]
lemma blockSplitEquiv_apply (l k : ℕ) (A : Type*) (x : Fin (l * k) → A) (i : Fin l) (j : Fin k) :
    blockSplitEquiv l k A x i j = x (finProdFinEquiv (i, j)) := rfl

/-- Evaluation of `(blockSplitEquiv l k A).symm`. -/
@[simp, grind =]
lemma blockSplitEquiv_symm_apply (l k : ℕ) (A : Type*) (z : Fin l → (Fin k → A))
    (r : Fin (l * k)) :
    (blockSplitEquiv l k A).symm z r =
      z (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 := rfl

/-- `blockSplitEquiv l k A` is measurable. -/
lemma measurable_blockSplitEquiv (l k : ℕ) (A : Type*) [MeasurableSpace A] :
    Measurable (blockSplitEquiv l k A) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- `(blockSplitEquiv l k A).symm` is measurable. -/
lemma measurable_blockSplitEquiv_symm (l k : ℕ) (A : Type*) [MeasurableSpace A] :
    Measurable (blockSplitEquiv l k A).symm :=
  Measurable.of_eval fun r ↦
    (measurable_pi_apply (finProdFinEquiv.symm r).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm r).1)

private lemma empiricalMeasure_real_singleton {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {m : ℕ} [NeZero m] (z : Fin m → A) (a : A) :
    (empiricalMeasureOfFintype z : Measure A).real {a} =
      (m : ℝ)⁻¹ * ∑ i : Fin m, if z i = a then (1 : ℝ) else 0 := by
  rw [measureReal_def, empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  rw [ENNReal.toReal_sum fun i _ ↦ by by_cases h : z i = a <;> simp [h]]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : z i = a <;> simp [h]

/-- Marginal-averaging equivalence: for `0 < l`, `0 < k`, a sequence
`x : Fin (l * k) → A` has empirical measure `Q` if and only if the empirical measure of its `l`
length-`k` blocks lies in `avgMarginalSet k Q`. -/
theorem empiricalMeasure_mem_avgMarginalSet_iff {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {l k : ℕ} [NeZero l] [NeZero k] (x : Fin (l * k) → A)
    (Q : ProbabilityMeasure A) :
    empiricalMeasureOfFintype x = Q ↔
      empiricalMeasureOfFintype (blockSplitEquiv l k A x) ∈ avgMarginalSet k Q := by
  classical
  have havg (a : A) :
      ((k : ℝ)⁻¹ * ∑ j : Fin k,
          (((empiricalMeasureOfFintype (blockSplitEquiv l k A x) :
              Measure (Fin k → A)).map (· j))).real {a}) =
        (empiricalMeasureOfFintype x : Measure A).real {a} := by
    have hmap (j : Fin k) :
        ((empiricalMeasureOfFintype (blockSplitEquiv l k A x) :
            Measure (Fin k → A)).map (· j)).real {a} =
          (l : ℝ)⁻¹ * ∑ i : Fin l, if x (finProdFinEquiv (i, j)) = a then (1 : ℝ) else 0 := by
      have hm := map_empiricalMeasureOfFintype (measurable_pi_apply j) (blockSplitEquiv l k A x)
      have hcoe : ((empiricalMeasureOfFintype (blockSplitEquiv l k A x) :
          Measure (Fin k → A)).map (· j)) =
          (empiricalMeasureOfFintype (fun i : Fin l ↦ x (finProdFinEquiv (i, j))) :
            Measure A) := by
        simpa [ProbabilityMeasure.toMeasure_map, Function.comp_def] using
          congrArg (fun ν : ProbabilityMeasure A ↦ (ν : Measure A)) hm
      rw [hcoe, empiricalMeasure_real_singleton]
    simp_rw [hmap, ← Finset.mul_sum]; rw [← mul_assoc, Finset.sum_comm]
    have hprod_sum :
        (∑ i : Fin l, ∑ j : Fin k, if x (finProdFinEquiv (i, j)) = a then (1 : ℝ) else 0) =
          ∑ r : Fin (l * k), if x r = a then (1 : ℝ) else 0 :=
      (Fintype.sum_prod_type' _).symm.trans
        (Equiv.sum_comp finProdFinEquiv fun r ↦ if x r = a then (1 : ℝ) else 0)
    rw [hprod_sum, show (k : ℝ)⁻¹ * (l : ℝ)⁻¹ = ((l * k : ℕ) : ℝ)⁻¹ by
        rw [Nat.cast_mul, mul_inv, mul_comm], ← empiricalMeasure_real_singleton]
  rw [mem_avgMarginalSet_iff]; simp_rw [havg]
  refine ⟨fun h a ↦ by rw [h], fun h ↦ ProbabilityMeasure.toMeasure_injective <|
    Measure.ext_of_singleton fun a ↦ ?_⟩
  have hr := h a
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hr

/-- Pushing `uniformOn (finTypeClass (l * k) Q)` forward by `blockSplitEquiv l k A` gives
the uniform measure on `l`-block arrays whose empirical block law lies in `avgMarginalSet k Q`. -/
theorem map_blockSplitEquiv_uniformOn_finTypeClass {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (l k : ℕ) [NeZero l] [NeZero k] (Q : ProbabilityMeasure A) :
    (uniformOn (finTypeClass (l * k) Q)).map (blockSplitEquiv l k A) =
      uniformOn {z : Fin l → (Fin k → A) |
        empiricalMeasureOfFintype z ∈ avgMarginalSet k Q} := by
  rw [map_equiv_uniformOn (blockSplitEquiv l k A) (measurable_blockSplitEquiv l k A)]
  congr 1; ext z
  simp only [Set.mem_image, mem_finTypeClass_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun hz ↦ ⟨(blockSplitEquiv l k A).symm z, ?_, by simp⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact (empiricalMeasure_mem_avgMarginalSet_iff x Q).mp hx
  · exact (empiricalMeasure_mem_avgMarginalSet_iff ((blockSplitEquiv l k A).symm z) Q).mpr
      (by simpa using hz)

/-- Conditioning the i.i.d. `(uniformProd A k)^⊗l` law on the block-marginal set
`{z | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}` equals the uniform distribution on that
set. -/
theorem condPiUniformProd_eq_uniformOn_avgMarginalSet (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (l k : ℕ) [NeZero l]
    (Q : ProbabilityMeasure A) :
    ProbabilityTheory.cond
        (Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A)))
        {z : Fin l → (Fin k → A) | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q} =
      uniformOn {z : Fin l → (Fin k → A) | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q} := by
  let U := Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A))
  let E : Set (Fin l → (Fin k → A)) :=
    {z | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}
  rcases E.eq_empty_or_nonempty with hemp | hE_ne
  · change U[|E] = uniformOn E; rw [hemp]; simp
  exact cond_eq_uniformOn_of_const_on_singleton (pi_uniformProd_pos hE_ne)
    fun z₁ _ z₂ _ ↦ (pi_uniformProd_singleton A l k z₁).trans
      (pi_uniformProd_singleton A l k z₂).symm

/-- The finite set of all length-`n` empirical types on `A` (for `0 < n`). -/
def finEmpiricalTypes (A : Type*) [Finite A] [MeasurableSpace A] (n : ℕ) [NeZero n] :
    Finset (ProbabilityMeasure A) :=
  (Set.finite_range (empiricalMeasureOfFintype : (Fin n → A) → ProbabilityMeasure A)).toFinset

/-- Definitional unfolding of `finEmpiricalTypes`. -/
lemma finEmpiricalTypes_def (A : Type*) [Finite A] [MeasurableSpace A] (n : ℕ) [NeZero n] :
    finEmpiricalTypes A n =
      (Set.finite_range
        (empiricalMeasureOfFintype : (Fin n → A) → ProbabilityMeasure A)).toFinset := by rfl

/-- Membership characterization for `finEmpiricalTypes`. -/
@[simp, grind =]
lemma mem_finEmpiricalTypes_iff {A : Type*} [Finite A] [MeasurableSpace A] {n : ℕ} [NeZero n]
    {Q : ProbabilityMeasure A} :
    Q ∈ finEmpiricalTypes A n ↔ ∃ x : Fin n → A, empiricalMeasureOfFintype x = Q := by
  rw [finEmpiricalTypes_def, Set.Finite.mem_toFinset, Set.mem_range]

/-- The finite set of `l`-types on `Fin k → A` lying in `avgMarginalSet k Q`, i.e.,
$\mathcal{P}_l(A^k) \cap E_k(Q)$. -/
def avgMarginalTypes (A : Type*) [Finite A] [MeasurableSpace A] (l k : ℕ) [NeZero l]
    (Q : ProbabilityMeasure A) : Finset (ProbabilityMeasure (Fin k → A)) :=
  @Finset.filter _ (fun W ↦ W ∈ avgMarginalSet k Q) (Classical.decPred _)
    (finEmpiricalTypes (Fin k → A) l)

/-- Definitional unfolding of `avgMarginalTypes`. -/
lemma avgMarginalTypes_def (A : Type*) [Finite A] [MeasurableSpace A] (l k : ℕ) [NeZero l]
    (Q : ProbabilityMeasure A) :
    avgMarginalTypes A l k Q =
      @Finset.filter _ (fun W ↦ W ∈ avgMarginalSet k Q) (Classical.decPred _)
        (finEmpiricalTypes (Fin k → A) l) := by rfl

/-- Membership characterization for `avgMarginalTypes`. -/
lemma mem_avgMarginalTypes_iff {A : Type*} [Finite A] [MeasurableSpace A] {l k : ℕ} [NeZero l]
    {Q : ProbabilityMeasure A} {W : ProbabilityMeasure (Fin k → A)} :
    W ∈ avgMarginalTypes A l k Q ↔
      (∃ z : Fin l → (Fin k → A), empiricalMeasureOfFintype z = W) ∧ W ∈ avgMarginalSet k Q := by
  classical
  rw [avgMarginalTypes_def, Finset.mem_filter, mem_finEmpiricalTypes_iff]

/-- Conditional probability weight $\pi_Q(W) = \mathbb{P}(\hat{P}_{Z_1^\ell} = W \mid
\hat{P}_{Z_1^\ell} \in E_k(Q))$ for $Z_1, \dots, Z_\ell \stackrel{\mathrm{i.i.d.}}{\sim} U_k$. -/
def iidBlockCondProb (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    (l k : ℕ) [NeZero l] (Q : ProbabilityMeasure A) (W : ProbabilityMeasure (Fin k → A)) : ℝ≥0 :=
  (ProbabilityTheory.cond
    (Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A)))
    {z : Fin l → (Fin k → A) | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}
    (finTypeClass l W)).toNNReal

/-- Definitional unfolding of `iidBlockCondProb`. -/
lemma iidBlockCondProb_def (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    (l k : ℕ) [NeZero l] (Q : ProbabilityMeasure A) (W : ProbabilityMeasure (Fin k → A)) :
    iidBlockCondProb A l k Q W =
      (ProbabilityTheory.cond
        (Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A)))
        {z : Fin l → (Fin k → A) | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}
        (finTypeClass l W)).toNNReal := by rfl

/-- Coercion of `iidBlockCondProb A l k Q W` to `ℝ≥0∞` equals the conditional probability. -/
@[simp, grind =]
lemma coe_iidBlockCondProb (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    (l k : ℕ) [NeZero l] (Q : ProbabilityMeasure A) (W : ProbabilityMeasure (Fin k → A)) :
    (iidBlockCondProb A l k Q W : ℝ≥0∞) =
      ProbabilityTheory.cond
        (Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A)))
        {z : Fin l → (Fin k → A) | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}
        (finTypeClass l W) := by
  rw [iidBlockCondProb_def, ENNReal.coe_toNNReal (measure_ne_top _ _)]

/-- For any `(l * k)`-type `Q`, the conditional weights `iidBlockCondProb A l k Q W` over
`W ∈ avgMarginalTypes A l k Q` sum to `1`. -/
theorem sum_iidBlockCondProb_eq_one {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {l k : ℕ} [NeZero l] [NeZero k] {Q : ProbabilityMeasure A}
    (hQ : (finTypeClass (l * k) Q).Nonempty) :
    ∑ W ∈ avgMarginalTypes A l k Q, iidBlockCondProb A l k Q W = 1 := by
  classical
  let U := Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A))
  let E : Set (Fin l → (Fin k → A)) :=
    {z | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}
  obtain ⟨x₀, hx₀⟩ := hQ
  have hE_pos : 0 < U E := pi_uniformProd_pos ⟨blockSplitEquiv l k A x₀,
    (empiricalMeasure_mem_avgMarginalSet_iff x₀ Q).mp (mem_finTypeClass_iff.mp hx₀)⟩
  have _ : IsProbabilityMeasure U[|E] := cond_isProbabilityMeasure hE_pos.ne'
  have hpart : E = ⋃ W ∈ avgMarginalTypes A l k Q, finTypeClass l W := by
    ext z; simp only [Set.mem_iUnion, mem_finTypeClass_iff, mem_avgMarginalTypes_iff]
    exact ⟨fun hz ↦ ⟨empiricalMeasureOfFintype z, ⟨⟨z, rfl⟩, hz⟩, rfl⟩,
      fun ⟨_, ⟨_, hW⟩, hz⟩ ↦ by
        change empiricalMeasureOfFintype z ∈ avgMarginalSet k Q; rw [hz]; exact hW⟩
  have hdisj : Set.Pairwise (avgMarginalTypes A l k Q : Set (ProbabilityMeasure (Fin k → A)))
      fun W₁ W₂ ↦ Disjoint (finTypeClass l W₁) (finTypeClass l W₂) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦
      hne ((mem_finTypeClass_iff.mp hz₁).symm.trans (mem_finTypeClass_iff.mp hz₂))
  rw [← ENNReal.coe_inj, coe_finset_sum_nnreal, ENNReal.coe_one]
  simp_rw [coe_iidBlockCondProb]
  rw [show ∑ W ∈ avgMarginalTypes A l k Q, U[finTypeClass l W | E] = U[E | E] from by
    rw [← measure_biUnion_finset hdisj fun W _ ↦ measurableSet_finTypeClass l W, ← hpart],
    cond_apply_self hE_pos.ne' (measure_ne_top U E)]

/-- Projecting `uniformOn (finTypeClass l W)` onto coordinate `0 : Fin l` recovers `W`. -/
theorem map_eval_zero_uniformOn_finTypeClass {B : Type*} [Finite B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {l : ℕ} [NeZero l] {W : ProbabilityMeasure B}
    (hW : (finTypeClass l W).Nonempty) :
    (uniformOn (finTypeClass l W)).map (fun z : Fin l → B ↦ z 0) = (W : Measure B) := by
  have _ := isProbabilityMeasure_uniformOn (finite_finTypeClass l W) hW
  have heval (i : Fin l) :
      (uniformOn (finTypeClass l W)).map (fun z : Fin l → B ↦ z 0) =
        (uniformOn (finTypeClass l W)).map (fun z : Fin l → B ↦ z i) := by
    let σ : Equiv.Perm (Fin l) := Equiv.swap 0 i
    let e : (Fin l → B) ≃ (Fin l → B) := Equiv.piCongrLeft' (fun _ ↦ B) σ
    have he_meas : Measurable e := Measurable.of_eval fun j ↦ by
      simp_rw [show ∀ z : Fin l → B, e z j = z (σ.symm j) from
        fun z ↦ Equiv.piCongrLeft'_apply (fun _ ↦ B) σ z j]; exact measurable_pi_apply _
    have he_img : e '' finTypeClass l W = finTypeClass l W := by
      ext z; simp only [Set.mem_image, mem_finTypeClass_iff]
      refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
      · rintro ⟨w, hw, rfl⟩
        rw [show e w = w ∘ σ.symm from
            funext fun j ↦ Equiv.piCongrLeft'_apply (fun _ ↦ B) σ w j,
          empiricalMeasureOfFintype_comp_equiv]; exact hw
      · rw [show e.symm z = z ∘ σ from funext fun j ↦ by
            change (Equiv.piCongrLeft' (fun _ ↦ B) σ).symm z j = z (σ j); simp,
          empiricalMeasureOfFintype_comp_equiv]; exact hz
    have hmap : (uniformOn (finTypeClass l W)).map e = uniformOn (finTypeClass l W) := by
      rw [map_equiv_uniformOn e he_meas, he_img]
    conv_lhs => rw [← hmap, Measure.map_map (measurable_pi_apply 0) he_meas]
    congr 1
  refine Measure.ext_of_singleton fun b ↦ ?_
  have hl0 : ((l : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hltop : ((l : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top l
  refine (ENNReal.mul_right_inj hl0 hltop).mp ?_
  have hsum : ((l : ℕ) : ℝ≥0∞) *
      ((uniformOn (finTypeClass l W)).map (fun z : Fin l → B ↦ z 0)) {b} =
      ∑ i : Fin l, ((uniformOn (finTypeClass l W)).map (fun z : Fin l → B ↦ z i)) {b} := by
    rw [Finset.sum_congr rfl fun i _ ↦ congrArg (fun ν : Measure B ↦ ν {b}) (heval i).symm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hind_meas (i : Fin l) :
      Measurable (fun z : Fin l → B ↦ ({b} : Set B).indicator (1 : B → ℝ≥0∞) (z i)) :=
    (measurable_const.indicator (measurableSet_singleton b)).comp (measurable_pi_apply i)
  have hterm (i : Fin l) :
      ((uniformOn (finTypeClass l W)).map (fun z : Fin l → B ↦ z i)) {b} =
        ∫⁻ z : Fin l → B, ({b} : Set B).indicator 1 (z i) ∂(uniformOn (finTypeClass l W)) := by
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b),
      show (fun z : Fin l → B ↦ ({b} : Set B).indicator (1 : B → ℝ≥0∞) (z i)) =
        ((fun z : Fin l → B ↦ z i) ⁻¹' {b}).indicator 1 from
          funext fun z ↦ by by_cases hzi : z i = b <;> simp [hzi],
      lintegral_indicator_one ((measurableSet_singleton b).preimage (measurable_pi_apply i))]
  rw [hsum]; simp_rw [hterm]
  rw [← lintegral_finsetSum Finset.univ
    (f := fun i (z : Fin l → B) ↦ ({b} : Set B).indicator (1 : B → ℝ≥0∞) (z i))
    fun i _ ↦ hind_meas i]
  have hfun (z : Fin l → B) :
      (∑ i : Fin l, ({b} : Set B).indicator (1 : B → ℝ≥0∞) (z i)) =
        ((l : ℕ) : ℝ≥0∞) * (empiricalMeasureOfFintype z : Measure B) {b} := by
    rw [empiricalMeasureOfFintype_apply (measurableSet_singleton b), Fintype.card_fin,
      ← mul_assoc, ENNReal.mul_inv_cancel hl0 hltop, one_mul]
  have hmeas_emp :
      Measurable (fun z : Fin l → B ↦ (empiricalMeasureOfFintype z : Measure B) {b}) :=
    (Measure.measurable_coe (measurableSet_singleton b)).comp
      (measurable_subtype_coe.comp measurable_empiricalMeasureOfFintype)
  simp_rw [hfun]; rw [lintegral_const_mul _ hmeas_emp]
  have hae : ∀ᵐ z ∂(uniformOn (finTypeClass l W)),
      (empiricalMeasureOfFintype z : Measure B) {b} = (W : Measure B) {b} := by
    filter_upwards [ae_cond_mem (measurableSet_finTypeClass l W)] with z hz
    rw [mem_finTypeClass_iff.mp hz]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Projecting `uniformOn {z | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}` onto block
`0 : Fin l` yields the `iidBlockCondProb`-weighted mixture of `l`-types in `avgMarginalSet k Q`.
-/
theorem map_eval_zero_uniformOn_avgMarginalSet (A : Type*) [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (l k : ℕ) [NeZero l]
    (Q : ProbabilityMeasure A) :
    (uniformOn {z : Fin l → (Fin k → A) |
        empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}).map
        (fun z : Fin l → (Fin k → A) ↦ z 0) =
      ∑ W ∈ avgMarginalTypes A l k Q,
        iidBlockCondProb A l k Q W • (W : Measure (Fin k → A)) := by
  classical
  let U := Measure.pi fun _ : Fin l ↦ (uniformProd A k : Measure (Fin k → A))
  let E : Set (Fin l → (Fin k → A)) :=
    {z | empiricalMeasureOfFintype z ∈ avgMarginalSet k Q}
  rcases E.eq_empty_or_nonempty with hemp | _
  · have hcond0 (W : ProbabilityMeasure (Fin k → A)) : iidBlockCondProb A l k Q W = 0 := by
      rw [← ENNReal.coe_inj, coe_iidBlockCondProb]
      change U[finTypeClass l W | E] = 0; rw [hemp]; simp
    change (uniformOn E).map _ = _
    rw [hemp, uniformOn_empty_meas, Measure.map_zero]; simp [hcond0]
  have hdecomp : uniformOn E =
      ∑ W ∈ avgMarginalTypes A l k Q,
        iidBlockCondProb A l k Q W • uniformOn (finTypeClass l W) := by
    rw [← condPiUniformProd_eq_uniformOn_avgMarginalSet A l k Q]
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
    by_cases hz : z ∈ E
    · let W₀ := empiricalMeasureOfFintype z
      have hW₀_mem : W₀ ∈ avgMarginalTypes A l k Q := mem_avgMarginalTypes_iff.mpr ⟨⟨z, rfl⟩, hz⟩
      have hz_W₀ : z ∈ finTypeClass l W₀ := rfl
      have hW₀_ne : (finTypeClass l W₀).Nonempty := ⟨z, hz_W₀⟩
      rw [Finset.sum_eq_single W₀ (fun W _ hne ↦ by
            have hz_nW : z ∉ finTypeClass l W := fun hm ↦ hne (mem_finTypeClass_iff.mp hm).symm
            rw [Measure.coe_nnreal_smul_apply,
              (uniformOn_eq_zero_iff (finite_finTypeClass l W)).mpr
                (Set.inter_singleton_eq_empty.mpr hz_nW), mul_zero])
          (fun h ↦ absurd hW₀_mem h),
        Measure.coe_nnreal_smul_apply, coe_iidBlockCondProb]
      change U[{z} | E] = U[finTypeClass l W₀ | E] * uniformOn (finTypeClass l W₀) {z}
      rw [← cond_eq_uniformOn_of_const_on_singleton (pi_uniformProd_pos hW₀_ne)
        fun z₁ _ z₂ _ ↦ (pi_uniformProd_singleton A l k z₁).trans
          (pi_uniformProd_singleton A l k z₂).symm]
      have hsub : finTypeClass l W₀ ⊆ E := fun w hw ↦ by
        change empiricalMeasureOfFintype w ∈ avgMarginalSet k Q
        rw [mem_finTypeClass_iff.mp hw]; exact (mem_avgMarginalTypes_iff.mp hW₀_mem).2
      rw [cond_apply hE_meas, cond_apply hE_meas, cond_apply (measurableSet_finTypeClass l W₀),
        Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hz),
        Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hz_W₀),
        Set.inter_eq_self_of_subset_right hsub, mul_assoc (U E)⁻¹,
        ← mul_assoc (U (finTypeClass l W₀)),
        ENNReal.mul_inv_cancel (pi_uniformProd_pos hW₀_ne).ne' (measure_ne_top _ _), one_mul]
    · rw [cond_apply hE_meas, Set.inter_singleton_eq_empty.mpr hz, measure_empty, mul_zero]
      symm; refine Finset.sum_eq_zero fun W hW ↦ ?_
      have hz_nW : z ∉ finTypeClass l W := fun hm ↦
        hz (show empiricalMeasureOfFintype z ∈ avgMarginalSet k Q by
          rw [mem_finTypeClass_iff.mp hm]; exact (mem_avgMarginalTypes_iff.mp hW).2)
      rw [Measure.coe_nnreal_smul_apply, (uniformOn_eq_zero_iff (finite_finTypeClass l W)).mpr
        (Set.inter_singleton_eq_empty.mpr hz_nW), mul_zero]
  rw [hdecomp, map_finset_sum_nnreal_smul (measurable_pi_apply 0)]
  exact Finset.sum_congr rfl fun W hW ↦ by
    rw [map_eval_zero_uniformOn_finTypeClass (mem_avgMarginalTypes_iff.mp hW).1]

end BlockDecomposition

section JointConvexityChain

private lemma sum_empiricalLaw_singleton_eq_one {A Ω : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → A} {n : ℕ} [NeZero n] (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    ∑ Q ∈ finEmpiricalTypes A n, empiricalLaw P X n {Q} = 1 := by
  have huniv : (Set.univ : Set (Fin n → A)) = ⋃ Q ∈ finEmpiricalTypes A n, finTypeClass n Q := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, mem_finEmpiricalTypes_iff,
      mem_finTypeClass_iff, true_iff]; exact ⟨empiricalMeasureOfFintype x, ⟨x, rfl⟩, rfl⟩
  have hdisj : Set.Pairwise (finEmpiricalTypes A n : Set (ProbabilityMeasure A))
      fun Q₁ Q₂ ↦ Disjoint (finTypeClass n Q₁) (finTypeClass n Q₂) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((mem_finTypeClass_iff.mp hx₁).symm.trans (mem_finTypeClass_iff.mp hx₂))
  simp_rw [empiricalLaw_singleton_eq]
  rw [← measure_biUnion_finset hdisj fun Q _ ↦ measurableSet_finTypeClass n Q, ← huniv]
  have _ : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff (AEMeasurable.of_eval hX)).mpr inferInstance
  exact measure_univ

private lemma prefixLaw_eq_sum_empiricalLaw_smul_cond {A Ω : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → A} {n : ℕ} [NeZero n] :
    prefixLaw P X n =
      ∑ Q ∈ finEmpiricalTypes A n,
        (empiricalLaw P X n {Q}).toNNReal • (prefixLaw P X n)[|finTypeClass n Q] := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  let Q₀ := empiricalMeasureOfFintype x
  have hQ₀_mem : Q₀ ∈ finEmpiricalTypes A n := mem_finEmpiricalTypes_iff.mpr ⟨x, rfl⟩
  rw [Finset.sum_eq_single Q₀ (fun Q _ hne ↦ by
        have hx_nQ : x ∉ finTypeClass n Q := fun hxQ ↦ hne (mem_finTypeClass_iff.mp hxQ).symm
        rw [Measure.coe_nnreal_smul_apply, cond_apply (measurableSet_finTypeClass n Q),
          Set.inter_singleton_eq_empty.mpr hx_nQ, measure_empty, mul_zero, mul_zero])
      (fun h ↦ absurd hQ₀_mem h),
    Measure.coe_nnreal_smul_apply, empiricalLaw_singleton_eq,
    ENNReal.coe_toNNReal (measure_ne_top (prefixLaw P X n) _), mul_comm,
    cond_mul_eq_inter (measurableSet_finTypeClass n Q₀) {x} (prefixLaw P X n),
    Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr rfl)]

private lemma mixtureIID_empiricalLaw_eq_sum {A Ω : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → A} (k n : ℕ) [NeZero n] :
    mixtureIID k (empiricalLaw P X n) =
      ∑ Q ∈ finEmpiricalTypes A n,
        (empiricalLaw P X n {Q}).toNNReal • Measure.pi fun _ : Fin k ↦ (Q : Measure A) := by
  classical
  cases nonempty_fintype A
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [mixtureIID_apply_singleton, FunLike.coe_sum, Finset.sum_apply]
  have hm : Measurable (fun Q : ProbabilityMeasure A ↦ ∏ i : Fin k, (Q : Measure A) {y i}) :=
    Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_coe (measurableSet_singleton (y i))).comp measurable_subtype_coe
  conv_lhs => rw [empiricalLaw_def]
  rw [lintegral_map hm measurable_empiricalMeasureOfFintype, lintegral_fintype,
    (Finset.sum_fiberwise_of_maps_to (g := empiricalMeasureOfFintype)
      (fun x _ ↦ mem_finEmpiricalTypes_iff.mpr ⟨x, rfl⟩) _).symm]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Measure.coe_nnreal_smul_apply, empiricalLaw_singleton_eq,
    ENNReal.coe_toNNReal (measure_ne_top (prefixLaw P X n) _),
    Measure.pi_singleton, mul_comm (prefixLaw P X n _)]
  have hterm :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → A ↦ empiricalMeasureOfFintype x = Q),
          (∏ i : Fin k, (empiricalMeasureOfFintype x : Measure A) {y i}) * prefixLaw P X n {x}) =
        (∏ i : Fin k, (Q : Measure A) {y i}) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → A ↦ empiricalMeasureOfFintype x = Q),
            prefixLaw P X n {x} := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hterm]; congr 1
  have hfin_eq : ((Finset.univ.filter (fun x : Fin n → A ↦ empiricalMeasureOfFintype x = Q) :
      Finset (Fin n → A)) : Set (Fin n → A)) = finTypeClass n Q := by ext x; simp
  conv_rhs => rw [← hfin_eq, ← sum_measure_singleton]

private lemma sum_nnreal_smul_const {α ι : Type*} [MeasurableSpace α] {s : Finset ι}
    {w : ι → ℝ≥0} (hw : ∑ i ∈ s, w i = 1) (μ : Measure α) :
    ∑ i ∈ s, w i • μ = μ := by
  ext t _; rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [Measure.coe_nnreal_smul_apply, ← Finset.sum_mul, ← coe_finset_sum_nnreal, hw,
    ENNReal.coe_one, one_mul]

/-- Joint convexity chain: for `0 < l`, `0 < k`, and a finite
exchangeable sequence `X` of length `l * k`, the relative entropy between `prefixLaw P X k` and
`mixtureIID k (empiricalLaw P X (l * k))` is at most the `empiricalLaw`-averaged conditional
expected divergence `klDiv W Q^k` over `W ∈ avgMarginalTypes A l k Q`. -/
theorem klDiv_prefixLaw_le_condExp_klDiv {A Ω : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → A} {l k : ℕ} [NeZero l] [NeZero k]
    (hexch : ExchangeableAt P X (l * k)) (hX : ∀ i : Fin (l * k), AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X k) (mixtureIID k (empiricalLaw P X (l * k))) ≤
      ∑ Q ∈ finEmpiricalTypes A (l * k),
        empiricalLaw P X (l * k) {Q} *
          ∑ W ∈ avgMarginalTypes A l k Q,
            (iidBlockCondProb A l k Q W : ℝ≥0∞) *
              klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) := by
  have _ := isProbabilityMeasure_empiricalLaw P X (l * k) hX
  let S_n := finEmpiricalTypes A (l * k)
  let wQ : ProbabilityMeasure A → ℝ≥0 := fun Q ↦ (empiricalLaw P X (l * k) {Q}).toNNReal
  let νQ : ProbabilityMeasure A → Measure (Fin k → A) := fun Q ↦
    ∑ W ∈ avgMarginalTypes A l k Q, iidBlockCondProb A l k Q W • (W : Measure (Fin k → A))
  let πQ : ProbabilityMeasure A → Measure (Fin k → A) := fun Q ↦
    Measure.pi fun _ : Fin k ↦ (Q : Measure A)
  have hwQ_sum : ∑ Q ∈ S_n, wQ Q = 1 := by
    rw [← ENNReal.coe_inj, coe_finset_sum_nnreal, ENNReal.coe_one]
    simp_rw [wQ, ENNReal.coe_toNNReal (measure_ne_top _ _)]
    exact sum_empiricalLaw_singleton_eq_one hX
  have hk_le : k ≤ l * k := Nat.le_mul_of_pos_left k (NeZero.pos l)
  have hproj_eq : (fun x : Fin (l * k) → A ↦ blockSplitEquiv l k A x 0) =
      fun x j ↦ x (Fin.castLE hk_le j) := by
    ext x j; rw [blockSplitEquiv_apply]; exact congrArg x (Fin.ext (by simp))
  have hpref_decomp : prefixLaw P X k = ∑ Q ∈ S_n, wQ Q • νQ Q := by
    calc prefixLaw P X k
        = (prefixLaw P X (l * k)).map (fun x j ↦ x (Fin.castLE hk_le j)) :=
          (map_prefixLaw_castLE P hk_le hX).symm
      _ = (prefixLaw P X (l * k)).map (fun x ↦ blockSplitEquiv l k A x 0) := by rw [hproj_eq]
      _ = (∑ Q ∈ S_n, wQ Q • (prefixLaw P X (l * k))[|finTypeClass (l * k) Q]).map
            (fun x ↦ blockSplitEquiv l k A x 0) := by
          nth_rw 1 [prefixLaw_eq_sum_empiricalLaw_smul_cond]
      _ = ∑ Q ∈ S_n, wQ Q •
            ((prefixLaw P X (l * k))[|finTypeClass (l * k) Q]).map
              (fun x ↦ blockSplitEquiv l k A x 0) :=
          map_finset_sum_nnreal_smul
            ((measurable_pi_apply 0).comp (measurable_blockSplitEquiv l k A))
      _ = ∑ Q ∈ S_n, wQ Q • νQ Q := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          rcases eq_or_ne (empiricalLaw P X (l * k) {Q}) 0 with h0 | hne
          · simp [wQ, h0]
          · have hpos : 0 < empiricalLaw P X (l * k) {Q} := pos_iff_ne_zero.mpr hne
            rw [condPrefixLaw_eq_uniformOn_finTypeClass hexch hX hpos,
              show (fun x ↦ blockSplitEquiv l k A x 0) =
                (fun z : Fin l → (Fin k → A) ↦ z 0) ∘ blockSplitEquiv l k A from rfl,
              ← Measure.map_map (measurable_pi_apply 0) (measurable_blockSplitEquiv l k A),
              map_blockSplitEquiv_uniformOn_finTypeClass, map_eval_zero_uniformOn_avgMarginalSet]
  have houter := InformationTheory.klDiv_finset_sum_le (s := S_n) (w := wQ) hwQ_sum
    (μ := νQ) (ν := πQ)
  rw [← hpref_decomp, ← mixtureIID_empiricalLaw_eq_sum k (l * k)] at houter
  refine houter.trans (Finset.sum_le_sum fun Q hQ ↦ ?_)
  rw [show (wQ Q : ℝ≥0∞) = empiricalLaw P X (l * k) {Q} from
    ENNReal.coe_toNNReal (measure_ne_top _ _)]
  gcongr
  have hπQ_sum : ∑ W ∈ avgMarginalTypes A l k Q, iidBlockCondProb A l k Q W = 1 :=
    sum_iidBlockCondProb_eq_one (mem_finEmpiricalTypes_iff.mp hQ)
  have hinner := InformationTheory.klDiv_finset_sum_le
    (s := avgMarginalTypes A l k Q) (w := iidBlockCondProb A l k Q) hπQ_sum
    (μ := fun W : ProbabilityMeasure (Fin k → A) ↦ (W : Measure (Fin k → A)))
    (ν := fun _ ↦ πQ Q)
  rwa [sum_nnreal_smul_const hπQ_sum (πQ Q)] at hinner

end JointConvexityChain

end Papers.arxiv_2204_05033
