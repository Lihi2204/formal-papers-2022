module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Kernel.ClosedClass.Invariance
public import TauCeti.Probability.MarkovChain.ClosedClass
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Occupation

/-!
# Finite Unichain Markov Kernels

This module provides a self-contained finite-state unichain Markov kernel API built directly on
`TauCeti.Probability.Kernel.ClosedClass.Invariance` and
`TauCeti.Probability.MarkovChain.{ClosedClass,Invariant,Occupation}` under standard Lean axioms,
supplying the unichain characterizations, unique stationary probability measure, positive
recurrence on the unique closed communicating class, and almost-sure Cesàro visit-frequency
ergodic convergence used by `Algo3Efficiency.lean`, `Latency.lean`, and `LossRate.lean`.

## Main definitions

* `Papers.arxiv_2202_09341.IsUnichainKernel`: a transition kernel with a unique closed
  communicating class.
* `Papers.arxiv_2202_09341.IsUnichainKernel.uniqueClosedClass`: the unique closed communicating
  class of a unichain kernel.
* `Papers.arxiv_2202_09341.IsUnichainKernel.stationary`: the unique invariant probability
  measure of a finite unichain Markov kernel.

## Main results

* `Papers.arxiv_2202_09341.isUnichainKernel_iff_existsUnique_invariant_probabilityMeasure`,
  `Papers.arxiv_2202_09341.isUnichainKernel_iff_exists_forall_reaches`: finite unichain
  equivalences.
* `Papers.arxiv_2202_09341.IsUnichainKernel.isPositiveRecurrent_of_mem_uniqueClosedClass`:
  positive recurrence on the unique closed communicating class.
* `Papers.arxiv_2202_09341.IsUnichainKernel.ae_tendsto_visitCount_div_markovChainLaw`:
  almost-sure Cesàro convergence of empirical visit frequencies to stationary probabilities.
-/

public section

namespace Papers.arxiv_2202_09341

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

section UnichainDef

variable {S : Type*} [MeasurableSpace S]

/-- A transition kernel `κ : Kernel S S` is **unichain** if it possesses a unique closed
communicating class. -/
def IsUnichainKernel (κ : Kernel S S) : Prop :=
  ∃! C : Set S, (∃ x : S, C = κ.communicatingClass x) ∧ κ.IsClosedSet C

/-- Definitional equality for `IsUnichainKernel`. -/
theorem isUnichainKernel_def (κ : Kernel S S) :
    IsUnichainKernel κ =
      (∃! C : Set S, (∃ x : S, C = κ.communicatingClass x) ∧ κ.IsClosedSet C) := by
  simp only [IsUnichainKernel]

/-- Unfolding equivalence for `IsUnichainKernel`. -/
theorem isUnichainKernel_iff (κ : Kernel S S) :
    IsUnichainKernel κ ↔
      ∃! C : Set S, (∃ x : S, C = κ.communicatingClass x) ∧ κ.IsClosedSet C := by
  simp only [IsUnichainKernel]

/-- The unique closed communicating class of a unichain kernel. -/
noncomputable def IsUnichainKernel.uniqueClosedClass {κ : Kernel S S} (hκ : IsUnichainKernel κ) :
    Set S :=
  Classical.choose hκ

/-- `hκ.uniqueClosedClass` is closed under `κ`. -/
theorem IsUnichainKernel.isClosedSet_uniqueClosedClass {κ : Kernel S S}
    (hκ : IsUnichainKernel κ) : κ.IsClosedSet hκ.uniqueClosedClass :=
  (Classical.choose_spec hκ).1.2

/-- Uniqueness of the closed communicating class of a unichain kernel. -/
theorem IsUnichainKernel.uniqueClosedClass_eq {κ : Kernel S S} (hκ : IsUnichainKernel κ)
    {C : Set S} (hC : (∃ x : S, C = κ.communicatingClass x) ∧ κ.IsClosedSet C) :
    C = hκ.uniqueClosedClass :=
  (Classical.choose_spec hκ).2 C hC

/-- `hκ.uniqueClosedClass` is nonempty. -/
theorem IsUnichainKernel.nonempty_uniqueClosedClass {κ : Kernel S S} (hκ : IsUnichainKernel κ) :
    hκ.uniqueClosedClass.Nonempty := by
  obtain ⟨x, hx⟩ := (Classical.choose_spec hκ).1.1
  refine ⟨x, ?_⟩
  rw [IsUnichainKernel.uniqueClosedClass, hx, Kernel.mem_communicatingClass_iff]
  exact Kernel.Communicates.refl x

private lemma measurableSet_uniqueClosedClass [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} (hκ : IsUnichainKernel κ) : MeasurableSet hκ.uniqueClosedClass := by
  obtain ⟨x, hx⟩ := (Classical.choose_spec hκ).1.1
  rw [IsUnichainKernel.uniqueClosedClass, hx]
  exact κ.measurableSet_communicatingClass x

private lemma isMarkovKernel_subtype_uniqueClosedClass [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] (hκ : IsUnichainKernel κ) :
    IsMarkovKernel (κ.subtype (measurableSet_uniqueClosedClass hκ)) :=
  (Kernel.isMarkovKernel_subtype_iff_isClosedSet (measurableSet_uniqueClosedClass hκ)).mpr
    hκ.isClosedSet_uniqueClosedClass

private lemma isIrreducible_subtype_uniqueClosedClass [Countable S] [MeasurableSingletonClass S]
    {κ : Kernel S S} (hκ : IsUnichainKernel κ) :
    Kernel.IsIrreducible Measure.count (κ.subtype (measurableSet_uniqueClosedClass hκ)) := by
  rw [Kernel.isIrreducible_subtype_iff (measurableSet_uniqueClosedClass hκ)
    hκ.isClosedSet_uniqueClosedClass]
  obtain ⟨z, hz⟩ := (Classical.choose_spec hκ).1.1
  intro a ha b hb
  rw [IsUnichainKernel.uniqueClosedClass, hz, Kernel.mem_communicatingClass_iff] at ha hb
  exact ha.symm.trans hb

private lemma communicatingClass_eq_or_disjoint (κ : Kernel S S) (z₁ z₂ : S) :
    κ.communicatingClass z₁ = κ.communicatingClass z₂ ∨
      Disjoint (κ.communicatingClass z₁) (κ.communicatingClass z₂) := by
  by_cases h : (κ.communicatingClass z₁ ∩ κ.communicatingClass z₂).Nonempty
  · left
    obtain ⟨w, hw1, hw2⟩ := h
    simp only [Kernel.mem_communicatingClass_iff] at hw1 hw2
    ext u
    simp only [Kernel.mem_communicatingClass_iff]
    exact ⟨fun h1 ↦ hw2.trans (hw1.symm.trans h1), fun h2 ↦ hw1.trans (hw2.symm.trans h2)⟩
  · right
    rw [Set.disjoint_iff_inter_eq_empty, Set.not_nonempty_iff_eq_empty] at *
    exact h

end UnichainDef

section FiniteUnichain

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Every state in the unique closed communicating class of a finite unichain Markov kernel is
positive recurrent. -/
theorem IsUnichainKernel.isPositiveRecurrent_of_mem_uniqueClosedClass {κ : Kernel S S}
    [IsMarkovKernel κ] (hκ : IsUnichainKernel κ) {z : S} (hz : z ∈ hκ.uniqueClosedClass) :
    κ.IsPositiveRecurrent z := by
  have hC_meas := measurableSet_uniqueClosedClass hκ
  have : IsMarkovKernel (κ.subtype hC_meas) := isMarkovKernel_subtype_uniqueClosedClass hκ
  have : Kernel.IsIrreducible Measure.count (κ.subtype hC_meas) :=
    isIrreducible_subtype_uniqueClosedClass hκ
  have hpos := (κ.subtype hC_meas).isPositiveRecurrent_of_finite ⟨z, hz⟩
  rw [Kernel.isPositiveRecurrent_iff, ← Kernel.meanReturnTime_subtype κ hC_meas ⟨z, hz⟩]
  exact hpos.meanReturnTime_lt_top

private lemma exists_invariant_on_closedClass (κ : Kernel S S) [IsMarkovKernel κ] {w : S}
    (hw_closed : κ.IsClosedSet (κ.communicatingClass w)) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π ∧ π (κ.communicatingClass w)ᶜ = 0 := by
  have hw_meas := κ.measurableSet_communicatingClass w
  have : Nonempty (κ.communicatingClass w) :=
    ⟨⟨w, (Kernel.mem_communicatingClass_iff w w).mpr (Kernel.Communicates.refl w)⟩⟩
  have : IsMarkovKernel (κ.subtype hw_meas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hw_meas).mpr hw_closed
  have : Kernel.IsIrreducible Measure.count (κ.subtype hw_meas) :=
    κ.isIrreducible_subtype_communicatingClass w
  obtain ⟨πw, ⟨hπw_prob, hπw_inv⟩, _⟩ :=
    (κ.subtype hw_meas).existsUnique_invariant_probability
  exact (Kernel.exists_invariant_probability_subtype_iff κ hw_meas hw_closed).mp
    ⟨πw, hπw_prob, hπw_inv⟩

omit [MeasurableSingletonClass S] in
private lemma isUnichainKernel_imp_exists_forall_reaches (κ : Kernel S S)
    (hκ : IsUnichainKernel κ) : ∃ y : S, ∀ x : S, κ.Reaches x y := by
  obtain ⟨y, hy⟩ := (Classical.choose_spec hκ).1.1
  refine ⟨y, fun x ↦ ?_⟩
  obtain ⟨z, hxz, hz_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass x
  have hzy : κ.communicatingClass z = κ.communicatingClass y :=
    (hκ.uniqueClosedClass_eq ⟨⟨z, rfl⟩, hz_closed⟩).trans hy
  have hyz : y ∈ κ.communicatingClass z := by
    rw [hzy, Kernel.mem_communicatingClass_iff]
    exact Kernel.Communicates.refl y
  exact hxz.trans
    ((Kernel.communicates_def z y).mp ((Kernel.mem_communicatingClass_iff z y).mp hyz)).1

private lemma exists_forall_reaches_imp_existsUnique_invariant (κ : Kernel S S)
    [IsMarkovKernel κ] (hreach : ∃ y : S, ∀ x : S, κ.Reaches x y) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨y₀, hy₀⟩ := hreach
  obtain ⟨z, hyz, hz_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass y₀
  have hreach_z : ∀ x : S, κ.Reaches x z := fun x ↦ (hy₀ x).trans hyz
  let C : Set S := κ.communicatingClass z
  have hC_meas : MeasurableSet C := κ.measurableSet_communicatingClass z
  have : Nonempty C :=
    ⟨⟨z, (Kernel.mem_communicatingClass_iff z z).mpr (Kernel.Communicates.refl z)⟩⟩
  have : IsMarkovKernel (κ.subtype hC_meas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC_meas).mpr hz_closed
  have : Kernel.IsIrreducible Measure.count (κ.subtype hC_meas) :=
    κ.isIrreducible_subtype_communicatingClass z
  obtain ⟨_, ⟨_, _⟩, hπC_uniq⟩ := (κ.subtype hC_meas).existsUnique_invariant_probability
  obtain ⟨π, hπ_prob, hπ_inv, hπ_compl⟩ := exists_invariant_on_closedClass κ hz_closed
  refine ⟨π, ⟨hπ_prob, hπ_inv⟩, fun π' ⟨hπ'_prob, hπ'_inv⟩ ↦ ?_⟩
  have hπ'_compl : π' Cᶜ = 0 := by
    rw [measure_null_iff_singleton (Set.to_countable Cᶜ)]
    intro x hx
    by_contra hx0
    have hrec : κ.IsRecurrent x :=
      (hπ'_inv.isPositiveRecurrent_of_apply_singleton_pos (pos_iff_ne_zero.mpr hx0)).isRecurrent
    have hx_closed : κ.IsClosedSet (κ.communicatingClass x) :=
      hrec.isClosedSet_communicatingClass
    have hz_mem : z ∈ κ.communicatingClass x :=
      hx_closed.mem_of_reaches (κ.measurableSet_communicatingClass x) (by simp) (hreach_z x)
    exact hx ((Kernel.mem_communicatingClass_iff z x).mpr
      ((Kernel.mem_communicatingClass_iff x z).mp hz_mem).symm)
  have h_emb := MeasurableEmbedding.subtype_coe hC_meas
  have hae : ∀ᵐ x ∂π, x ∈ Set.range (Subtype.val : C → S) := by
    simpa only [Subtype.range_coe] using (ae_iff.mpr hπ_compl : ∀ᵐ x ∂π, x ∈ C)
  have hae' : ∀ᵐ x ∂π', x ∈ Set.range (Subtype.val : C → S) := by
    simpa only [Subtype.range_coe] using (ae_iff.mpr hπ'_compl : ∀ᵐ x ∂π', x ∈ C)
  have : IsProbabilityMeasure (π.comap (Subtype.val : C → S)) :=
    h_emb.isProbabilityMeasure_comap hae
  have : IsProbabilityMeasure (π'.comap (Subtype.val : C → S)) :=
    h_emb.isProbabilityMeasure_comap hae'
  have hcomap_inv : (κ.subtype hC_meas).Invariant (π.comap (Subtype.val : C → S)) :=
    (Kernel.invariant_comap_subtype_iff κ hC_meas hz_closed π hπ_compl).2 hπ_inv
  have hcomap'_inv : (κ.subtype hC_meas).Invariant (π'.comap (Subtype.val : C → S)) :=
    (Kernel.invariant_comap_subtype_iff κ hC_meas hz_closed π' hπ'_compl).2 hπ'_inv
  have heq_comap : π'.comap (Subtype.val : C → S) = π.comap (Subtype.val : C → S) :=
    (hπC_uniq _ ⟨‹_›, hcomap'_inv⟩).trans (hπC_uniq _ ⟨‹_›, hcomap_inv⟩).symm
  have hmap := congrArg (Measure.map (Subtype.val : C → S)) heq_comap
  rw [h_emb.map_comap, h_emb.map_comap,
    Measure.restrict_eq_self_of_ae_mem hae', Measure.restrict_eq_self_of_ae_mem hae] at hmap
  exact hmap

private lemma existsUnique_invariant_imp_isUnichainKernel (κ : Kernel S S) [IsMarkovKernel κ]
    (huniq : ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π) :
    IsUnichainKernel κ := by
  obtain ⟨π, ⟨hπ_prob, _⟩, hπ_uniq⟩ := huniq
  have : Nonempty S := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h1 : π Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set S), measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨y₀, hy₀_closed⟩ := κ.exists_isClosedSet_communicatingClass
  refine ⟨κ.communicatingClass y₀, ⟨⟨y₀, rfl⟩, hy₀_closed⟩, fun C ⟨⟨z, hz⟩, hC_closed⟩ ↦ ?_⟩
  subst hz
  have h_compl_zero (w : S) (hw_closed : κ.IsClosedSet (κ.communicatingClass w)) :
      π (κ.communicatingClass w)ᶜ = 0 := by
    obtain ⟨π', hπ'_prob, hπ'_inv, hπ'_compl⟩ := exists_invariant_on_closedClass κ hw_closed
    rwa [← hπ_uniq π' ⟨hπ'_prob, hπ'_inv⟩]
  rcases communicatingClass_eq_or_disjoint κ z y₀ with heq | hdisj
  · exact heq
  · have huniv : (κ.communicatingClass z)ᶜ ∪ (κ.communicatingClass y₀)ᶜ = Set.univ := by
      rw [← Set.compl_inter, hdisj.inter_eq, Set.compl_empty]
    have hle : π Set.univ ≤ π (κ.communicatingClass z)ᶜ + π (κ.communicatingClass y₀)ᶜ :=
      huniv ▸ measure_union_le _ _
    rw [measure_univ, h_compl_zero z hC_closed, h_compl_zero y₀ hy₀_closed, add_zero] at hle
    exact absurd (le_antisymm hle zero_le) one_ne_zero

/-- A finite Markov kernel is unichain if and only if it admits a unique invariant probability
measure. -/
theorem isUnichainKernel_iff_existsUnique_invariant_probabilityMeasure (κ : Kernel S S)
    [IsMarkovKernel κ] :
    IsUnichainKernel κ ↔ ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π :=
  ⟨fun h ↦ exists_forall_reaches_imp_existsUnique_invariant κ
      (isUnichainKernel_imp_exists_forall_reaches κ h),
    existsUnique_invariant_imp_isUnichainKernel κ⟩

/-- A finite Markov kernel is unichain if and only if some state is reachable from every state. -/
theorem isUnichainKernel_iff_exists_forall_reaches (κ : Kernel S S) [IsMarkovKernel κ] :
    IsUnichainKernel κ ↔ ∃ y : S, ∀ x : S, κ.Reaches x y :=
  ⟨isUnichainKernel_imp_exists_forall_reaches κ,
    fun h ↦ existsUnique_invariant_imp_isUnichainKernel κ
      (exists_forall_reaches_imp_existsUnique_invariant κ h)⟩

/-- The unique invariant probability measure of a finite unichain Markov kernel. -/
noncomputable def IsUnichainKernel.stationary {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsUnichainKernel κ) : Measure S :=
  Classical.choose ((isUnichainKernel_iff_existsUnique_invariant_probabilityMeasure κ).mp hκ)

/-- `hκ.stationary` is a probability measure. -/
theorem IsUnichainKernel.isProbabilityMeasure_stationary {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsUnichainKernel κ) : IsProbabilityMeasure hκ.stationary :=
  (Classical.choose_spec
    ((isUnichainKernel_iff_existsUnique_invariant_probabilityMeasure κ).mp hκ)).1.1

/-- `hκ.stationary` is invariant for `κ`. -/
theorem IsUnichainKernel.invariant_stationary {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsUnichainKernel κ) : κ.Invariant hκ.stationary :=
  (Classical.choose_spec
    ((isUnichainKernel_iff_existsUnique_invariant_probabilityMeasure κ).mp hκ)).1.2

/-- Every `κ`-invariant probability measure on a finite unichain equals `hκ.stationary`. -/
theorem IsUnichainKernel.eq_stationary {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsUnichainKernel κ) {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    π = hκ.stationary :=
  (Classical.choose_spec
    ((isUnichainKernel_iff_existsUnique_invariant_probabilityMeasure κ).mp hκ)).2 π ⟨‹_›, hπ⟩

private lemma forall_reaches_of_mem_uniqueClosedClass {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsUnichainKernel κ) (x : S) {y : S} (hy : y ∈ hκ.uniqueClosedClass) :
    κ.Reaches x y := by
  obtain ⟨z, hz_reach⟩ := (isUnichainKernel_iff_exists_forall_reaches κ).mp hκ
  obtain ⟨w, hzw, hw_closed⟩ := κ.exists_reaches_isClosedSet_communicatingClass z
  have hCw : κ.communicatingClass w = hκ.uniqueClosedClass :=
    hκ.uniqueClosedClass_eq ⟨⟨w, rfl⟩, hw_closed⟩
  rw [← hCw, Kernel.mem_communicatingClass_iff] at hy
  exact ((hz_reach x).trans hzw).trans ((Kernel.communicates_def w y).mp hy).1

private lemma stationary_apply_compl_uniqueClosedClass {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsUnichainKernel κ) : hκ.stationary hκ.uniqueClosedClassᶜ = 0 := by
  have hC_meas := measurableSet_uniqueClosedClass hκ
  have : Nonempty hκ.uniqueClosedClass := hκ.nonempty_uniqueClosedClass.to_subtype
  have : IsMarkovKernel (κ.subtype hC_meas) := isMarkovKernel_subtype_uniqueClosedClass hκ
  have : Kernel.IsIrreducible Measure.count (κ.subtype hC_meas) :=
    isIrreducible_subtype_uniqueClosedClass hκ
  obtain ⟨πC, ⟨hπC_prob, hπC_inv⟩, _⟩ := (κ.subtype hC_meas).existsUnique_invariant_probability
  obtain ⟨π, hπ_prob, hπ_inv, hπ_compl⟩ :=
    (Kernel.exists_invariant_probability_subtype_iff κ hC_meas
      hκ.isClosedSet_uniqueClosedClass).mp ⟨πC, hπC_prob, hπC_inv⟩
  rwa [← hκ.eq_stationary hπ_inv]

private lemma inv_meanReturnTime_toReal_eq_stationary {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsUnichainKernel κ) (y : S) :
    (κ.meanReturnTime y)⁻¹.toReal = hκ.stationary.real {y} := by
  by_cases hy : y ∈ hκ.uniqueClosedClass
  · have : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
    have hC_meas := measurableSet_uniqueClosedClass hκ
    have hC_closed := hκ.isClosedSet_uniqueClosedClass
    have : IsMarkovKernel (κ.subtype hC_meas) := isMarkovKernel_subtype_uniqueClosedClass hκ
    have : Kernel.IsIrreducible Measure.count (κ.subtype hC_meas) :=
      isIrreducible_subtype_uniqueClosedClass hκ
    have h_emb := MeasurableEmbedding.subtype_coe hC_meas
    have hae : ∀ᵐ x ∂hκ.stationary, x ∈ Set.range (Subtype.val : hκ.uniqueClosedClass → S) := by
      simpa only [Subtype.range_coe] using ae_iff.mpr (stationary_apply_compl_uniqueClosedClass hκ)
    have : IsProbabilityMeasure (hκ.stationary.comap (Subtype.val : hκ.uniqueClosedClass → S)) :=
      h_emb.isProbabilityMeasure_comap hae
    have hπC_inv : (κ.subtype hC_meas).Invariant
        (hκ.stationary.comap (Subtype.val : hκ.uniqueClosedClass → S)) :=
      (Kernel.invariant_comap_subtype_iff κ hC_meas hC_closed hκ.stationary
        (stationary_apply_compl_uniqueClosedClass hκ)).2 hκ.invariant_stationary
    have hkac := hπC_inv.apply_singleton_eq_inv_meanReturnTime ⟨y, hy⟩
    rw [h_emb.comap_apply, Set.image_singleton,
      Kernel.meanReturnTime_subtype κ hC_meas ⟨y, hy⟩] at hkac
    rw [Measure.real_def, hkac]
  · have htrans : κ.IsTransient y := by
      rw [Kernel.isTransient_iff]
      intro hrec
      obtain ⟨z, hz⟩ := hκ.nonempty_uniqueClosedClass
      have hyz : κ.Reaches y z := forall_reaches_of_mem_uniqueClosedClass hκ y hz
      exact hy (hκ.isClosedSet_uniqueClosedClass.mem_of_reaches
        (measurableSet_uniqueClosedClass hκ) hz (hrec.reaches_of_reaches hyz))
    have h0 : hκ.stationary {y} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hy)).trans_eq
        (stationary_apply_compl_uniqueClosedClass hκ)) bot_le
    rw [htrans.meanReturnTime_eq_top, ENNReal.inv_top, ENNReal.toReal_zero, Measure.real_def, h0,
      ENNReal.toReal_zero]

/-- **Almost-sure visit-frequency convergence for finite unichains:** along `markovChainLaw ν κ`,
the empirical visit frequency to any state `y` converges almost surely to `hκ.stationary.real {y}`.
-/
theorem IsUnichainKernel.ae_tendsto_visitCount_div_markovChainLaw {κ : Kernel S S}
    [IsMarkovKernel κ] (hκ : IsUnichainKernel κ) (ν : Measure S) (y : S) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun N : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) y N : ℝ) / N)
        atTop (𝓝 (hκ.stationary.real {y})) := by
  have hae := Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ y
  by_cases hy : y ∈ hκ.uniqueClosedClass
  · have hhit : ∀ᵐ ω ∂markovChainLaw ν κ, hittingAfter (fun n ω ↦ ω n) {y} 0 ω ≠ ⊤ :=
      κ.ae_hittingAfter_ne_top_of_finite (measurableSet_singleton y)
        (fun x ↦ (Kernel.reaches_def x y).mp (forall_reaches_of_mem_uniqueClosedClass hκ x hy)) ν
    filter_upwards [hae, hhit] with ω hω hne
    simpa [hne, inv_meanReturnTime_toReal_eq_stationary hκ y] using hω
  · have h0 : hκ.stationary {y} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hy)).trans_eq
        (stationary_apply_compl_uniqueClosedClass hκ)) bot_le
    have hs_real : hκ.stationary.real {y} = 0 := by simp [Measure.real_def, h0]
    have hinv0 : (κ.meanReturnTime y)⁻¹.toReal = 0 := by
      rw [inv_meanReturnTime_toReal_eq_stationary hκ y, hs_real]
    filter_upwards [hae] with ω hω
    simpa [hinv0, hs_real] using hω

end FiniteUnichain

end Papers.arxiv_2202_09341
