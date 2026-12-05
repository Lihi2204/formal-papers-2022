module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zheng, Alex Infanger, and
   Peter W. Glynn, "A Short Proof of a Convex Representation for Stationary Distributions of Markov
   Chains with an Application to State Space Truncation", arXiv:2208.03446v1 (2022-08-06),
   https://arxiv.org/abs/2208.03446. Original paper copyright (c) 2022 Zeyu Zheng, Alex Infanger,
   and Peter W. Glynn, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_03446.EmbeddedChain
public import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# State-Space Truncation for Markov Chains

This module formalizes the state-space truncation kernel `G`, domination `P ≥ G` (`π ∈ Π_G`),
general-state-space Neumann-series block decomposition, and finite-matrix specialization
`G = P₁₁ + P₁₂ (I - P₂₂)⁻¹ P₂₁` from Section 3 of Zeyu Zheng, Alex Infanger, and Peter W. Glynn,
*"A Short Proof of a Convex Representation for Stationary Distributions of Markov Chains with an
Application to State Space Truncation"* (`arXiv:2208.03446v1`), on arbitrary measurable state spaces
`Sstar` together with the finite-matrix block-inversion formula.

## Main declarations

* `Papers.«arxiv-2208.03446».restrictedSubKernel` and
  `Papers.«arxiv-2208.03446».restrictedSubKernel_apply_singleton`: restriction `Pstar(x, · ∩ V)` as
  a subkernel from `↥U` to `↥V` and its singleton evaluation.
* `Papers.«arxiv-2208.03446».firstExitTime` and `Papers.«arxiv-2208.03446».truncationSubKernel`:
  the first exit time `T = inf {n ≥ 0 : Y_n ∈ Aᶜ}` from `A` and the truncation subkernel
  `G(x, B) = ℙ_x(T₁ < T, Y_{T₁} ∈ B)` on `↥S`.
* `Papers.«arxiv-2208.03446».truncationSubKernel_le_returnSubKernel`,
  `Papers.«arxiv-2208.03446».truncationSubKernel_le_inducedMarkovKernel`,
  `Papers.«arxiv-2208.03446».condProbOnSubset_mem_dominatedInvariantMeasures`, and
  `Papers.«arxiv-2208.03446».condProbOnSubset_eq_neumannMixture_of_lt_top`: `P ≥ G`, `π ∈ Π_G`,
  and the Courtois–Semal mixture representation `π = ∫ ν_x ∂η` when `neumannMass G x < ∞`.
* `Papers.«arxiv-2208.03446».truncationSubKernel_apply_eq_tsum`,
  `Papers.«arxiv-2208.03446».truncationSubKernelOfSubKernel`,
  `Papers.«arxiv-2208.03446».truncationSubKernel_apply_eq_ofSubKernel`, and
  `Papers.«arxiv-2208.03446».truncationSubKernel_eq_of_restrictedSubKernel_eq`: general-state-space
  Neumann-series block decomposition `G = P₁₁ + ∑' m, P₂₁ ∘ₖ P₂₂^m ∘ₖ P₁₂`, direct construction
  from a substochastic kernel `R` on `A`, and dependence of `G` solely on
  `R = restrictedSubKernel Pstar hA`.
* `Papers.«arxiv-2208.03446».realMatrix`,
  `Papers.«arxiv-2208.03446».realMatrix_restrictedSubKernel_apply`,
  `Papers.«arxiv-2208.03446».isUnit_one_sub_realMatrix_of_neumannMass_lt_top`,
  `Papers.«arxiv-2208.03446».neumannMass_lt_top_of_isUnit_one_sub_realMatrix`,
  `Papers.«arxiv-2208.03446».isUnit_one_sub_realMatrix_iff_neumannMass_lt_top`,
  `Papers.«arxiv-2208.03446».realMatrix_truncationSubKernel_eq`,
  `Papers.«arxiv-2208.03446».realMatrix_truncationSubKernel_eq_of_neumannMass_lt_top`, and
  `Papers.«arxiv-2208.03446».realMatrix_restrictedSubKernel_fromBlocks`: block-partitioned
  transition matrix `Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂`, equivalence between invertibility of
  `I - G` and finite Neumann mass on finite state spaces, and finite-matrix specialization
  `G = P₁₁ + P₁₂ (I - P₂₂)⁻¹ P₂₁`.

## Source correspondence

* `elsarticle-template.tex` (arXiv:2208.03446v1, lines 256–275):
  restricted kernels `R`, `P₁₁`, `P₁₂`, `P₂₁`, `P₂₂`, first exit time `T` from `A`, truncation
  subkernel `G`, `P ≥ G`, `π ∈ Π_G`, Courtois–Semal mixture representation, and block-partition
  formula `G = P₁₁ + P₁₂ (I - P₂₂)⁻¹ P₂₁`.

## Formalization notes

See `Papers/arxiv-2208.03446/README.md` for full discussion. In brief:

* `elsarticle-template.tex` (arXiv:2208.03446v1, lines 253–254): defining `P(x, ·)` via an
  arbitrary probability on `S` where `ℙ_x(T₁ < ∞) < 1` does not preserve `P ≥ G` if `G(x, ·)`
  has positive mass (`0 < G(x, S) ≤ ℙ_x(T₁ < ∞) < 1`); extending `returnSubKernel` by
  `inducedMarkovKernel` (`Q x + (1 - Q x Set.univ) • ρ`) preserves `P ≥ Q ≥ G`.
* `elsarticle-template.tex` (arXiv:2208.03446v1, line 256): `T = inf {n ≥ 0 : X_n ∈ Aᶜ}`
  writes `X_n` for the ambient chain `Y_n` (since `X_m ∈ S ⊆ A` and `T₁ < T | Y_0 = x`
  compares hitting times on `Y`).
* `elsarticle-template.tex` (arXiv:2208.03446v1, lines 270–272): the block formula
  `G = P₁₁ + P₁₂ (I - P₂₂)⁻¹ P₂₁` assumes `I - P₂₂` is invertible (equivalently, finite Neumann
  mass on `A \ S`), and applying the convex representation theorem to `π ∈ Π_G` requires
  `neumannMass G x < ∞` for all `x ∈ S`.
-/

@[expose] public section

namespace Papers.arxiv_2208_03446

open MeasureTheory Filter ProbabilityTheory ProbabilityTheory.Kernel TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory Matrix

section StateSpaceTruncation

/-- First exit time `T = inf {n ≥ 0 : Y_n ∈ Aᶜ}` of a path from a subset `A ⊆ Sstar`. -/
noncomputable def firstExitTime {Sstar : Type*} (A : Set Sstar) : (ℕ → Sstar) → WithTop ℕ :=
  hittingAfter (fun n (ω : ℕ → Sstar) ↦ ω n) Aᶜ 0

/-- Unfolding formula for `firstExitTime`. -/
theorem firstExitTime_def {Sstar : Type*} (A : Set Sstar) :
    firstExitTime A = hittingAfter (fun n (ω : ℕ → Sstar) ↦ ω n) Aᶜ 0 := rfl

variable {Sstar : Type*} [MeasurableSpace Sstar]

/-- Restriction of a transition kernel `Pstar` on `Sstar` to a subkernel from `U` to `V`. -/
noncomputable def restrictedSubKernel (Pstar : Kernel Sstar Sstar) {U V : Set Sstar}
    (hV : MeasurableSet V) : Kernel U V where
  toFun x := (Pstar (x : Sstar)).comap (Subtype.val : V → Sstar)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp_rw [(MeasurableEmbedding.subtype_coe hV).comap_apply]
    exact (Pstar.measurable_coe
      ((MeasurableEmbedding.subtype_coe hV).measurableSet_image.mpr hB)).comp
      measurable_subtype_coe

/-- Evaluation of `restrictedSubKernel` on any subset `B` of `V`. -/
theorem restrictedSubKernel_apply (Pstar : Kernel Sstar Sstar) {U V : Set Sstar}
    (hV : MeasurableSet V) (x : U) (B : Set V) :
    restrictedSubKernel Pstar hV x B = Pstar (x : Sstar) (Subtype.val '' B) :=
  (MeasurableEmbedding.subtype_coe hV).comap_apply _ _

/-- Singleton evaluation of `restrictedSubKernel`. -/
@[simp]
theorem restrictedSubKernel_apply_singleton (Pstar : Kernel Sstar Sstar) {U V : Set Sstar}
    (hV : MeasurableSet V) (x : U) (y : V) :
    restrictedSubKernel Pstar hV x {y} = Pstar (x : Sstar) {(y : Sstar)} := by
  rw [restrictedSubKernel_apply, Set.image_singleton]

/-- Restricting a substochastic kernel gives a substochastic kernel. -/
theorem IsSubMarkov.restrictedSubKernel {Pstar : Kernel Sstar Sstar} (hP : IsSubMarkov Pstar)
    {U V : Set Sstar} (hV : MeasurableSet V) :
    IsSubMarkov (restrictedSubKernel Pstar hV (U := U)) := fun x ↦ by
  rw [restrictedSubKernel_apply]
  exact (measure_mono (Set.subset_univ _)).trans (hP (x : Sstar))

/-- Restricting a Markov kernel gives a substochastic kernel. -/
theorem isSubMarkov_restrictedSubKernel (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {U V : Set Sstar} (hV : MeasurableSet V) :
    IsSubMarkov (restrictedSubKernel Pstar hV (U := U)) :=
  (isSubMarkov_of_isMarkovKernel (κ := Pstar)).restrictedSubKernel hV

/-- The event `{ω | returnVisitTime S 1 ω < firstExitTime A ω}` is measurable. -/
theorem measurableSet_return_lt_exit {S A : Set Sstar} (hS : MeasurableSet S)
    (hA : MeasurableSet A) :
    MeasurableSet {ω : ℕ → Sstar | returnVisitTime S 1 ω < firstExitTime A ω} := by
  have hτ : Measurable (returnVisitTime S 1) := measurable_returnVisitTime hS 1
  have hT : Measurable (firstExitTime A) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA.compl).measurable'
  have heq : {ω : ℕ → Sstar | returnVisitTime S 1 ω < firstExitTime A ω} =
      ⋃ k : ℕ, {ω | returnVisitTime S 1 ω = k} ∩ {ω | (k : WithTop ℕ) < firstExitTime A ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
      exact ⟨k, hk.symm, by simpa only [← hk, Nat.cast_withTop] using h⟩
    · rintro ⟨k, hk, h⟩
      simpa only [hk, Nat.cast_withTop] using h
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    ((measurableSet_singleton _).preimage hτ).inter
      ((measurableSet_Ioi : MeasurableSet (Set.Ioi (k : WithTop ℕ))).preimage hT)

/-- Truncation subkernel `G(x, B) = ℙ_x(T₁ < T, Y_{T₁} ∈ B)` on `↥S` counting returns to `S` before
exiting `A`. -/
noncomputable def truncationSubKernel (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A) : Kernel S S :=
  stoppedAtReturnOneSubKernel Pstar hS (measurableSet_return_lt_exit hS hA)

/-- Measurable-set evaluation of `truncationSubKernel`. -/
theorem truncationSubKernel_apply (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A) (x : S)
    {B : Set S} (hB : MeasurableSet B) :
    truncationSubKernel Pstar hS hA x B =
      markovChainLaw (Measure.dirac (x : Sstar)) Pstar
        {ω : ℕ → Sstar |
          returnVisitTime S 1 ω < firstExitTime A ω ∧
            ω ((returnVisitTime S 1 ω).untopA) ∈ Subtype.val '' B} :=
  stoppedAtReturnOneSubKernel_apply Pstar hS (measurableSet_return_lt_exit hS hA) x hB

/-- `truncationSubKernel` is pointwise dominated by `returnSubKernel`. -/
theorem truncationSubKernel_le_returnSubKernel (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A) :
    truncationSubKernel Pstar hS hA ≤ returnSubKernel Pstar hS :=
  stoppedAtReturnOneSubKernel_mono Pstar hS (measurableSet_return_lt_exit hS hA)
    ((measurableSet_singleton ⊤).compl.preimage (measurable_returnVisitTime hS 1))
    fun _ h ↦ ne_top_of_lt h

/-- `truncationSubKernel` is substochastic. -/
theorem isSubMarkov_truncationSubKernel (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A) :
    IsSubMarkov (truncationSubKernel Pstar hS hA) :=
  (isSubMarkov_returnSubKernel Pstar hS).of_le
    (truncationSubKernel_le_returnSubKernel Pstar hS hA)

/-- Any `inducedMarkovKernel` dominates `truncationSubKernel` (`P ≥ G`). -/
theorem truncationSubKernel_le_inducedMarkovKernel (Pstar : Kernel Sstar Sstar)
    [IsMarkovKernel Pstar] {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (ρ : ProbabilityMeasure S) :
    truncationSubKernel Pstar hS hA ≤ inducedMarkovKernel Pstar hS ρ :=
  (truncationSubKernel_le_returnSubKernel Pstar hS hA).trans
    (returnSubKernel_le_inducedMarkovKernel Pstar hS ρ)

/-- **Application to state-space truncation (`π ∈ Π_G`)**: the conditional stationary
distribution `π = condProbOnSubset πstar hS hπS` always belongs to
`dominatedInvariantMeasures (truncationSubKernel Pstar hS hA)`, without needing finiteness of
the Neumann mass or irreducibility. -/
theorem condProbOnSubset_mem_dominatedInvariantMeasures {Pstar : Kernel Sstar Sstar}
    [IsMarkovKernel Pstar] {πstar : ProbabilityMeasure Sstar}
    (hinv : Pstar.Invariant (πstar : Measure Sstar)) {S A : Set Sstar}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hπS : 0 < (πstar : Measure Sstar) S) :
    condProbOnSubset πstar hS hπS ∈
      dominatedInvariantMeasures (truncationSubKernel Pstar hS hA) := by
  let π := condProbOnSubset πstar hS hπS
  exact ⟨inducedMarkovKernel Pstar hS π, inferInstance,
    truncationSubKernel_le_inducedMarkovKernel Pstar hS hA π,
    invariant_condProbOnSubset_inducedMarkovKernel hinv hS hπS π⟩

/-- Whenever `truncationSubKernel Pstar hS hA` has everywhere finite Neumann mass, the conditional
stationary distribution `π` admits a Courtois–Semal mixture representation `∫ ν_x ∂η`. -/
theorem condProbOnSubset_eq_neumannMixture_of_lt_top {Pstar : Kernel Sstar Sstar}
    [IsMarkovKernel Pstar] {πstar : ProbabilityMeasure Sstar}
    (hinv : Pstar.Invariant (πstar : Measure Sstar)) {S A : Set Sstar}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hπS : 0 < (πstar : Measure Sstar) S)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤) :
    ∃ η : ProbabilityMeasure S,
      (condProbOnSubset πstar hS hπS : Measure S) =
        neumannMixture (truncationSubKernel Pstar hS hA) (η : Measure S) :=
  exists_probMeasure_eq_neumannMixture_of_invariant
    (isSubMarkov_truncationSubKernel Pstar hS hA) hfin
    (condProbOnSubset_mem_dominatedInvariantMeasures hinv hS hA hπS)

end StateSpaceTruncation

section BlockDecompositionAndMatrix

variable {Sstar : Type*} [MeasurableSpace Sstar]

private lemma measurableSet_firstExcursionEvent {S A : Set Sstar} (hS : MeasurableSet S)
    (hA : MeasurableSet A) {B : Set S} (hB : MeasurableSet B) (m : ℕ) :
    MeasurableSet
      {ω : ℕ → Sstar | (∀ j, 1 ≤ j → j ≤ m → ω j ∈ A \ S) ∧ ω (m + 1) ∈ Subtype.val '' B} := by
  have hB' : MeasurableSet (Subtype.val '' B) :=
    (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB
  have h1 : MeasurableSet {ω : ℕ → Sstar | ∀ j, 1 ≤ j → j ≤ m → ω j ∈ A \ S} := by
    have : {ω : ℕ → Sstar | ∀ j, 1 ≤ j → j ≤ m → ω j ∈ A \ S} =
        ⋂ j ∈ Finset.Icc 1 m, (fun ω : ℕ → Sstar ↦ ω j) ⁻¹' (A \ S) := by ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ ↦ (hA.diff hS).preimage (measurable_pi_apply j)
  exact h1.inter (hB'.preimage (measurable_pi_apply (m + 1)))

private lemma markovChainLaw_dirac_firstExcursion_succ
    (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    {B : Set S} (hB : MeasurableSet B) (m : ℕ) (u : Sstar) :
    markovChainLaw (Measure.dirac u) Pstar
        {ω : ℕ → Sstar |
          (∀ j, 1 ≤ j → j ≤ m + 1 → ω j ∈ A \ S) ∧ ω (m + 2) ∈ Subtype.val '' B} =
      ∫⁻ y : ↥(A \ S),
        markovChainLaw (Measure.dirac (y : Sstar)) Pstar
          {ω : ℕ → Sstar |
            (∀ j, 1 ≤ j → j ≤ m → ω j ∈ A \ S) ∧ ω (m + 1) ∈ Subtype.val '' B}
        ∂((Pstar u).comap (Subtype.val : ↥(A \ S) → Sstar)) := by
  have hA' : MeasurableSet (A \ S) := hA.diff hS
  let G_m : Set (ℕ → Sstar) :=
    {ω : ℕ → Sstar | (∀ j, 1 ≤ j → j ≤ m → ω j ∈ A \ S) ∧ ω (m + 1) ∈ Subtype.val '' B}
  have hG_m : MeasurableSet G_m := measurableSet_firstExcursionEvent hS hA hB m
  let τ : (ℕ → Sstar) → WithTop ℕ := fun _ ↦ WithTop.some 1
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Sstar)) τ :=
    isStoppingTime_const _ 1
  let A₁ : Set (ℕ → Sstar) := {ω : ℕ → Sstar | ω 1 ∈ A \ S}
  have hA₁ : MeasurableSet[hτ.measurableSpace] A₁ := by
    refine ⟨le_iSup (Filtration.piLE (X := fun _ : ℕ ↦ Sstar)) 1 _ (Filtration.adapted_piLE 1 hA'),
      fun i ↦ ?_⟩
    by_cases hi : (1 : ℕ) ≤ i
    · have hinter : A₁ ∩ {ω : ℕ → Sstar | τ ω ≤ WithTop.some i} = A₁ := by
        ext ω; simp [τ, hi]
      change MeasurableSet[Filtration.piLE i] (A₁ ∩ {ω : ℕ → Sstar | τ ω ≤ WithTop.some i})
      rw [hinter]
      exact Filtration.piLE.mono hi _ (Filtration.adapted_piLE 1 hA')
    · have hinter : A₁ ∩ {ω : ℕ → Sstar | τ ω ≤ WithTop.some i} = ∅ := by
        ext ω; simp [τ, hi]
      change MeasurableSet[Filtration.piLE i] (A₁ ∩ {ω : ℕ → Sstar | τ ω ≤ WithTop.some i})
      rw [hinter]
      exact @MeasurableSet.empty _ (Filtration.piLE i)
  have hsplit :
      {ω : ℕ → Sstar |
          (∀ j, 1 ≤ j → j ≤ m + 1 → ω j ∈ A \ S) ∧ ω (m + 2) ∈ Subtype.val '' B} =
        A₁ ∩ {ω : ℕ → Sstar | τ ω ≠ ⊤} ∩
          stoppedValue (fun n ↦ (shift Sstar)^[n]) τ ⁻¹' G_m := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, τ, stoppedValue,
      shift_iterate_apply, A₁, G_m]
    have huntop : (WithTop.some 1).untopA = 1 := rfl
    rw [huntop]
    constructor
    · rintro ⟨hnot, hmem⟩
      refine ⟨⟨hnot 1 le_rfl (Nat.le_add_left 1 m), WithTop.coe_ne_top⟩,
        fun j hj1 hjm ↦ ?_, hmem⟩
      simpa [Nat.add_comm] using hnot (j + 1) (Nat.le_add_left 1 j) (Nat.succ_le_succ hjm)
    · rintro ⟨⟨h1, _⟩, hnot, hmem⟩
      refine ⟨fun j hj1 hjm ↦ ?_, hmem⟩
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · exact h1
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hgt
        exact hnot (j' + 1) (Nat.le_add_left 1 j') (Nat.succ_le_succ_iff.mp hjm)
  rw [hsplit, Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate _ Pstar hτ hA₁ hG_m]
  have hsub : A₁ ∩ {ω : ℕ → Sstar | τ ω ≠ ⊤} = (fun ω : ℕ → Sstar ↦ ω 1) ⁻¹' (A \ S) := by
    ext ω; simp [τ, A₁]
  have hstop : (fun ω : ℕ → Sstar ↦ stoppedValue (fun n x ↦ x n) τ ω) = fun ω ↦ ω 1 := by
    funext ω; simp [τ, stoppedValue]
  rw [hsub]
  simp_rw [hstop]
  have hmeas_G : Measurable (fun y : Sstar ↦ markovChainLaw (Measure.dirac y) Pstar G_m) := by
    simpa only [← Kernel.markovChainKernel_apply] using Pstar.markovChainKernel.measurable_coe hG_m
  rw [← setLIntegral_map hA' hmeas_G (measurable_pi_apply 1)]
  have hmap1 :
      (markovChainLaw (Measure.dirac u) Pstar).map (fun ω : ℕ → Sstar ↦ ω 1) = Pstar u := by
    rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind Pstar.measurable]
  rw [hmap1]
  dsimp only [G_m]
  rw [← lintegral_subtype_comap hA']

private lemma dirac_excursion_eq_restrictedSubKernel_comp_pow (Pstar : Kernel Sstar Sstar)
    [IsMarkovKernel Pstar] {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    {B : Set S} (hB : MeasurableSet B) :
    ∀ m : ℕ, ∀ z : ↥(A \ S),
      markovChainLaw (Measure.dirac (z : Sstar)) Pstar
          {ω : ℕ → Sstar |
            (∀ j, 1 ≤ j → j ≤ m → ω j ∈ A \ S) ∧ ω (m + 1) ∈ Subtype.val '' B} =
        ((restrictedSubKernel Pstar hS) ∘ₖ ((restrictedSubKernel Pstar (hA.diff hS)) ^ m)) z B := by
  let hA' := hA.diff hS
  let P₂₁ : Kernel ↥(A \ S) S := restrictedSubKernel Pstar hS
  let P₂₂ : Kernel ↥(A \ S) ↥(A \ S) := restrictedSubKernel Pstar hA'
  intro m; induction m with
  | zero =>
    intro z
    have hev :
        {ω : ℕ → Sstar | (∀ j, 1 ≤ j → j ≤ 0 → ω j ∈ A \ S) ∧ ω 1 ∈ Subtype.val '' B} =
          (fun ω : ℕ → Sstar ↦ ω 1) ⁻¹' (Subtype.val '' B) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, and_iff_right_iff_imp]
      intro _ j; omega
    have hB' : MeasurableSet (Subtype.val '' B) :=
      (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB
    rw [hev, ← Measure.map_apply (measurable_pi_apply 1) hB',
      Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind Pstar.measurable]
    rw [pow_zero, one_def, Kernel.comp_id]
    exact (restrictedSubKernel_apply Pstar hS z B).symm
  | succ m ih =>
    intro z
    rw [markovChainLaw_dirac_firstExcursion_succ Pstar hS hA hB m (z : Sstar),
      show P₂₁ ∘ₖ (P₂₂ ^ (m + 1)) = (P₂₁ ∘ₖ (P₂₂ ^ m)) ∘ₖ P₂₂ by
        rw [Kernel.pow_add, pow_one, Kernel.comp_assoc],
      Kernel.comp_apply' _ _ _ hB]
    exact lintegral_congr fun y ↦ ih y

/-- **General-state-space Neumann-series block decomposition** for `G = truncationSubKernel`:
for `S ⊆ A` measurable,
`G(x, B) = P₁₁(x, B) + ∑' m, (P₂₁ ∘ₖ P₂₂^m ∘ₖ P₁₂)(x, B)`. -/
theorem truncationSubKernel_apply_eq_tsum (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hSA : S ⊆ A) (hS : MeasurableSet S) (hA : MeasurableSet A) (x : S)
    {B : Set S} (hB : MeasurableSet B) :
    (truncationSubKernel Pstar hS hA) x B =
      (restrictedSubKernel Pstar hS) x B +
        ∑' m : ℕ,
          ((restrictedSubKernel Pstar hS) ∘ₖ ((restrictedSubKernel Pstar (hA.diff hS)) ^ m) ∘ₖ
            (restrictedSubKernel Pstar (hA.diff hS))) x B := by
  have hB' : MeasurableSet (Subtype.val '' B) :=
    (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB
  have hB'S : Subtype.val '' B ⊆ S := Subtype.coe_image_subset S B
  let μ_x := markovChainLaw (Measure.dirac (x : Sstar)) Pstar
  have h0A : ∀ᵐ ω ∂μ_x, ω 0 ∈ A := by
    have hmap : (μ_x.map fun ω : ℕ → Sstar ↦ ω 0) A = 1 := by
      rw [markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hA]
      simp [hSA x.2]
    rw [Measure.map_apply (measurable_pi_apply 0) hA] at hmap
    have hcompl : μ_x ((fun ω : ℕ → Sstar ↦ ω 0) ⁻¹' A)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (μ := μ_x) ((measurable_pi_apply 0) hA), hmap, tsub_self]
    have h0_eq : {ω : ℕ → Sstar | ω 0 ∉ A} = ((fun ω : ℕ → Sstar ↦ ω 0) ⁻¹' A)ᶜ := rfl
    rwa [ae_iff, h0_eq]
  let E : ℕ → Set (ℕ → Sstar) := fun m ↦
    {ω : ℕ → Sstar | (∀ j, 1 ≤ j → j ≤ m → ω j ∈ A \ S) ∧ ω (m + 1) ∈ Subtype.val '' B}
  have hE_meas : ∀ m, MeasurableSet (E m) := fun m ↦
    measurableSet_firstExcursionEvent hS hA hB m
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · exact Set.disjoint_left.mpr fun ω hm hn ↦
        (hn.1 (m + 1) (Nat.le_add_left 1 m) hlt).2 (hB'S hm.2)
    · exact (hmn rfl).elim
    · exact Set.disjoint_left.mpr fun ω hm hn ↦
        (hm.1 (n + 1) (Nat.le_add_left 1 n) hlt).2 (hB'S hn.2)
  have hae_eq :
      {ω : ℕ → Sstar |
          returnVisitTime S 1 ω < firstExitTime A ω ∧
            ω ((returnVisitTime S 1 ω).untopA) ∈ Subtype.val '' B} =ᵐ[μ_x]
        ⋃ m : ℕ, E m := by
    filter_upwards [h0A] with ω hω0
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hlt, hmem⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      have hr1 : 1 ≤ r := by
        have hle : ((1 : ℕ) : WithTop ℕ) ≤ returnVisitTime S 1 ω := by
          rw [returnVisitTime_one]; exact le_hittingAfter ω
        rw [← hr] at hle; exact WithTop.coe_le_coe.mp hle
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr1
      have hT1 : returnVisitTime S 1 ω = ((m + 1 : ℕ) : WithTop ℕ) := hr.symm
      have huntop : (returnVisitTime S 1 ω).untopA = m + 1 := by rw [hT1]; rfl
      rw [huntop] at hmem
      refine ⟨m, fun j hj1 hjm ↦ ⟨?_, ?_⟩, hmem⟩
      · have hj_lt : (j : WithTop ℕ) < firstExitTime A ω :=
          lt_of_le_of_lt (hT1 ▸ WithTop.coe_le_coe.mpr (Nat.le_succ_of_le hjm)) hlt
        exact not_not.mp
          (notMem_of_lt_hittingAfter (u := fun n (x : ℕ → Sstar) ↦ x n) hj_lt (Nat.zero_le j))
      · have hj_lt : (j : WithTop ℕ) < returnVisitTime S 1 ω :=
          hT1 ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hjm)
        rw [returnVisitTime_one] at hj_lt
        exact notMem_of_lt_hittingAfter (u := fun n (x : ℕ → Sstar) ↦ x n) hj_lt hj1
    · rintro ⟨m, hnot, hmem⟩
      have hT1 : returnVisitTime S 1 ω = ((m + 1 : ℕ) : WithTop ℕ) := by
        refine le_antisymm ?_ ?_
        · rw [returnVisitTime_one]
          exact hittingAfter_le_of_mem (Nat.le_add_left 1 m) (hB'S hmem)
        · by_contra hlt
          rw [not_le, returnVisitTime_one, Nat.cast_withTop, hittingAfter_lt_iff] at hlt
          obtain ⟨j, ⟨hj1, hjm⟩, hjs⟩ := hlt
          exact (hnot j hj1 (Nat.lt_succ_iff.mp hjm)).2 hjs
      have hT_gt : ((m + 1 : ℕ) : WithTop ℕ) < firstExitTime A ω := by
        by_contra hle
        rw [not_lt, firstExitTime, Nat.cast_withTop, hittingAfter_le_iff] at hle
        obtain ⟨j, ⟨_, hjm⟩, hjAc⟩ := hle
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact hjAc hω0
        · rcases lt_or_eq_of_le hjm with hjlt | rfl
          · exact hjAc (hnot j hjpos (Nat.lt_succ_iff.mp hjlt)).1
          · exact hjAc (hSA (hB'S hmem))
      have huntop : (returnVisitTime S 1 ω).untopA = m + 1 := by rw [hT1]; rfl
      refine ⟨hT1 ▸ hT_gt, by rwa [huntop]⟩
  rw [truncationSubKernel_apply Pstar hS hA x hB, measure_congr hae_eq,
    measure_iUnion hE_disj hE_meas, tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · have hE0 : E 0 = (fun ω : ℕ → Sstar ↦ ω 1) ⁻¹' (Subtype.val '' B) := by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, and_iff_right_iff_imp]
      intro _ j; omega
    rw [hE0, ← Measure.map_apply (measurable_pi_apply 1) hB',
      Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind Pstar.measurable,
      restrictedSubKernel_apply]
  · refine tsum_congr fun m ↦ ?_
    rw [markovChainLaw_dirac_firstExcursion_succ Pstar hS hA hB m (x : Sstar),
      Kernel.comp_apply' _ _ _ hB]
    exact lintegral_congr fun z ↦ dirac_excursion_eq_restrictedSubKernel_comp_pow Pstar hS hA hB m z

/-- If two Markov kernels `Pstar₁` and `Pstar₂` induce the same restricted subkernel
`R = restrictedSubKernel _ hA` on `A`, then for any measurable `S ⊆ A` they induce the same
truncation subkernel `G` on `↥S`. -/
theorem truncationSubKernel_eq_of_restrictedSubKernel_eq {Pstar₁ Pstar₂ : Kernel Sstar Sstar}
    [IsMarkovKernel Pstar₁] [IsMarkovKernel Pstar₂] {S A : Set Sstar} (hSA : S ⊆ A)
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hR : restrictedSubKernel Pstar₁ hA (U := A) = restrictedSubKernel Pstar₂ hA (U := A)) :
    truncationSubKernel Pstar₁ hS hA = truncationSubKernel Pstar₂ hS hA := by
  have h_res : ∀ {U V : Set Sstar}, U ⊆ A → V ⊆ A → ∀ hV : MeasurableSet V,
      restrictedSubKernel Pstar₁ hV (U := U) = restrictedSubKernel Pstar₂ hV (U := U) := by
    intro U V hUA hVA hV
    ext x B hB
    rw [restrictedSubKernel_apply, restrictedSubKernel_apply]
    let B' : Set A := {a : A | (a : Sstar) ∈ Subtype.val '' B}
    have himg : Subtype.val '' B' = Subtype.val '' B := by
      ext y
      exact ⟨fun ⟨_, ha, hay⟩ ↦ hay ▸ ha,
        fun hy ↦ ⟨⟨y, hVA (Subtype.coe_image_subset V B hy)⟩, hy, rfl⟩⟩
    have hR' := congrArg (fun κ : Kernel A A ↦ κ ⟨x.1, hUA x.2⟩ B') hR
    simpa [restrictedSubKernel_apply, himg] using hR'
  ext x B hB
  rw [truncationSubKernel_apply_eq_tsum Pstar₁ hSA hS hA x hB,
    truncationSubKernel_apply_eq_tsum Pstar₂ hSA hS hA x hB,
    h_res hSA hSA hS, h_res Set.sdiff_subset Set.sdiff_subset (hA.diff hS),
    h_res hSA Set.sdiff_subset (hA.diff hS), h_res Set.sdiff_subset hSA hS]

/-- Truncation subkernel `G = R₁₁ + ∑' m, R₂₁ ∘ₖ R₂₂^m ∘ₖ R₁₂` constructed directly from a
kernel `R` on an ambient truncation region `α` and a measurable target subset `S ⊆ α`. -/
noncomputable def truncationSubKernelOfSubKernel {α : Type*} [MeasurableSpace α]
    (R : Kernel α α) {S : Set α} (hS : MeasurableSet S) : Kernel S S :=
  restrictedSubKernel R hS +
    Kernel.sum fun m : ℕ ↦
      (restrictedSubKernel R hS) ∘ₖ ((restrictedSubKernel R hS.compl) ^ m) ∘ₖ
        (restrictedSubKernel R hS.compl)

/-- Measurable-set evaluation of `truncationSubKernelOfSubKernel`. -/
theorem truncationSubKernelOfSubKernel_apply {α : Type*} [MeasurableSpace α]
    (R : Kernel α α) {S : Set α} (hS : MeasurableSet S) (x : S) {B : Set S}
    (hB : MeasurableSet B) :
    truncationSubKernelOfSubKernel R hS x B =
      (restrictedSubKernel R hS) x B +
        ∑' m : ℕ,
          ((restrictedSubKernel R hS) ∘ₖ ((restrictedSubKernel R hS.compl) ^ m) ∘ₖ
            (restrictedSubKernel R hS.compl)) x B := by
  simp only [truncationSubKernelOfSubKernel, add_apply, Kernel.sum_apply' _ _ hB]

/-- For measurable `S ⊆ A`, `truncationSubKernel Pstar hS hA` coincides with
`truncationSubKernelOfSubKernel` applied directly to `R = restrictedSubKernel Pstar hA (U := A)`
under the canonical identification `↥S ≃ ↥(Subtype.val ⁻¹' S : Set A)`. -/
theorem truncationSubKernel_apply_eq_ofSubKernel (Pstar : Kernel Sstar Sstar)
    [IsMarkovKernel Pstar] {S A : Set Sstar} (hSA : S ⊆ A) (hS : MeasurableSet S)
    (hA : MeasurableSet A) (x : S) {B : Set S} (hB : MeasurableSet B) :
    truncationSubKernel Pstar hS hA x B =
      truncationSubKernelOfSubKernel (restrictedSubKernel Pstar hA (U := A))
        (hS.preimage measurable_subtype_coe) ⟨⟨x.1, hSA x.2⟩, x.2⟩
        {y : ↥(Subtype.val ⁻¹' S : Set A) | (⟨y.1.1, y.2⟩ : S) ∈ B} := by
  let S_A : Set A := Subtype.val ⁻¹' S
  have hS_A : MeasurableSet S_A := hS.preimage measurable_subtype_coe
  let R : Kernel A A := restrictedSubKernel Pstar hA (U := A)
  let toSA : S → S_A := fun y ↦ ⟨⟨y.1, hSA y.2⟩, y.2⟩
  let fromSA : S_A → S := fun y ↦ ⟨y.1.1, y.2⟩
  let toDiffA : ↥(A \ S) → ↥S_Aᶜ := fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  have hfromSA : Measurable fromSA :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  have htoDiffA : Measurable toDiffA :=
    measurable_subtype_coe.subtype_mk.subtype_mk
  let B_A : Set S_A := fromSA ⁻¹' B
  have hB_A : MeasurableSet B_A := hB.preimage hfromSA
  have hB_img : Subtype.val '' (Subtype.val '' B_A) = Subtype.val '' B := by
    ext s
    constructor
    · rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨fromSA y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.1, hSA y.2⟩, ⟨toSA y, hy, rfl⟩, rfl⟩
  have hDiff_img : ∀ E : Set ↥S_Aᶜ,
      Subtype.val '' (Subtype.val '' E) = Subtype.val '' (toDiffA ⁻¹' E) := fun E ↦ by
    ext s
    constructor
    · rintro ⟨a, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨⟨w.1.1, w.1.2, w.2⟩, hw, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.1, z.2.1⟩, ⟨toDiffA z, hz, rfl⟩, rfl⟩
  let P₁₁ : Kernel S S := restrictedSubKernel Pstar hS
  let P₁₂ : Kernel S ↥(A \ S) := restrictedSubKernel Pstar (hA.diff hS)
  let P₂₂ : Kernel ↥(A \ S) ↥(A \ S) := restrictedSubKernel Pstar (hA.diff hS)
  let P₂₁ : Kernel ↥(A \ S) S := restrictedSubKernel Pstar hS
  let R₁₁ : Kernel S_A S_A := restrictedSubKernel R hS_A
  let R₁₂ : Kernel S_A ↥S_Aᶜ := restrictedSubKernel R hS_A.compl
  let R₂₂ : Kernel ↥S_Aᶜ ↥S_Aᶜ := restrictedSubKernel R hS_A.compl
  let R₂₁ : Kernel ↥S_Aᶜ S_A := restrictedSubKernel R hS_A
  have hP₁₁ : P₁₁ x B = R₁₁ (toSA x) B_A := by
    rw [restrictedSubKernel_apply, restrictedSubKernel_apply, restrictedSubKernel_apply, hB_img]
  have hP₁₂_map : (P₁₂ x).map toDiffA = R₁₂ (toSA x) := by
    ext E hE
    rw [Measure.map_apply htoDiffA hE, restrictedSubKernel_apply, restrictedSubKernel_apply,
      restrictedSubKernel_apply, hDiff_img]
  have hP₂₂_map : ∀ z : ↥(A \ S), (P₂₂ z).map toDiffA = R₂₂ (toDiffA z) := fun z ↦ by
    ext E hE
    rw [Measure.map_apply htoDiffA hE, restrictedSubKernel_apply, restrictedSubKernel_apply,
      restrictedSubKernel_apply, hDiff_img]
  have hpow : ∀ m : ℕ, ∀ z : ↥(A \ S),
      (P₂₁ ∘ₖ (P₂₂ ^ m)) z B = (R₂₁ ∘ₖ (R₂₂ ^ m)) (toDiffA z) B_A := by
    intro m
    induction m with
    | zero =>
      intro z
      simp only [pow_zero, one_def, Kernel.comp_id]
      rw [restrictedSubKernel_apply, restrictedSubKernel_apply, restrictedSubKernel_apply, hB_img]
    | succ m ih =>
      intro z
      rw [show P₂₁ ∘ₖ (P₂₂ ^ (m + 1)) = (P₂₁ ∘ₖ (P₂₂ ^ m)) ∘ₖ P₂₂ by
            rw [Kernel.pow_add, pow_one, Kernel.comp_assoc],
        show R₂₁ ∘ₖ (R₂₂ ^ (m + 1)) = (R₂₁ ∘ₖ (R₂₂ ^ m)) ∘ₖ R₂₂ by
            rw [Kernel.pow_add, pow_one, Kernel.comp_assoc],
        Kernel.comp_apply' _ _ _ hB, Kernel.comp_apply' _ _ _ hB_A]
      rw [lintegral_congr fun w ↦ ih w, ← hP₂₂_map z,
        lintegral_map ((R₂₁ ∘ₖ (R₂₂ ^ m)).measurable_coe hB_A) htoDiffA]
  change truncationSubKernel Pstar hS hA x B = truncationSubKernelOfSubKernel R hS_A (toSA x) B_A
  rw [truncationSubKernel_apply_eq_tsum Pstar hSA hS hA x hB,
    truncationSubKernelOfSubKernel_apply R hS_A (toSA x) hB_A]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [Kernel.comp_apply' _ _ _ hB, Kernel.comp_apply' _ _ _ hB_A]
  rw [lintegral_congr fun z ↦ hpow m z, ← hP₁₂_map,
    lintegral_map ((R₂₁ ∘ₖ (R₂₂ ^ m)).measurable_coe hB_A) htoDiffA]

section FiniteMatrix

/-- Real-valued transition matrix `(κ.toMatrix i j : ℝ)` of a kernel `κ : Kernel α β`. -/
noncomputable def realMatrix {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : Matrix α β ℝ :=
  fun i j ↦ ((κ.toMatrix i j : ℝ≥0) : ℝ)

/-- Entrywise evaluation of `realMatrix`. -/
@[simp, grind =]
theorem realMatrix_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (i : α) (j : β) :
    realMatrix κ i j = ((κ.toMatrix i j : ℝ≥0) : ℝ) := rfl

/-- Real matrix of the identity kernel. -/
@[simp]
theorem realMatrix_id {α : Type*} [MeasurableSpace α] [DecidableEq α]
    [MeasurableSingletonClass α] :
    realMatrix (Kernel.id : Kernel α α) = 1 := by
  ext i j
  rw [realMatrix_apply, toMatrix_id]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Composition of finite kernels corresponds to multiplication of their real matrices in
transition order. -/
@[simp]
theorem realMatrix_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Fintype β] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (κ : Kernel α β) (η : Kernel β γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    realMatrix (η ∘ₖ κ) = realMatrix κ * realMatrix η := by
  ext i j
  simp only [realMatrix_apply, toMatrix_comp, Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_mul]

/-- Powers of a finite kernel correspond to powers of its real matrix. -/
@[simp]
theorem realMatrix_pow {α : Type*} [MeasurableSpace α] [Fintype α] [DecidableEq α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsFiniteKernel κ] (n : ℕ) :
    realMatrix (κ ^ n) = realMatrix κ ^ n := by
  induction n with
  | zero => exact realMatrix_id
  | succ n ih => rw [Kernel.pow_add, pow_one, realMatrix_comp, ih, pow_succ']

private lemma one_sub_mul_geom_sum {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (K : ℕ) :
    (1 - M) * ∑ n ∈ Finset.range K, M ^ n = 1 - M ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma one_sub_mul_tsum_pow_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hsum : ∀ i j : α, Summable (fun n : ℕ ↦ (M ^ n) i j)) :
    (1 - M) * Matrix.of (fun i j ↦ ∑' n : ℕ, (M ^ n) i j) = 1 := by
  let N : Matrix α α ℝ := Matrix.of fun i j ↦ ∑' n : ℕ, (M ^ n) i j
  have hN_lim : ∀ i j : α,
      Tendsto (fun K : ℕ ↦ (∑ n ∈ Finset.range K, M ^ n) i j) atTop (𝓝 (N i j)) := fun i j ↦ by
    simpa [Matrix.sum_apply, N] using (hsum i j).hasSum.tendsto_sum_nat
  have h_prod_lim : ∀ i j : α,
      Tendsto (fun K : ℕ ↦ ((1 - M) * ∑ n ∈ Finset.range K, M ^ n) i j) atTop
        (𝓝 (((1 - M) * N) i j)) := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul (hN_lim k j)
  have h_rhs_lim : ∀ i j : α,
      Tendsto (fun K : ℕ ↦ ((1 - M) * ∑ n ∈ Finset.range K, M ^ n) i j) atTop
        (𝓝 ((1 : Matrix α α ℝ) i j)) := fun i j ↦ by
    simp_rw [one_sub_mul_geom_sum]
    simpa [Matrix.sub_apply] using tendsto_const_nhds.sub (hsum i j).tendsto_atTop_zero
  ext i j; exact tendsto_nhds_unique (h_prod_lim i j) (h_rhs_lim i j)

private lemma summable_pow_realMatrix_of_neumannMass_lt_top {α : Type*} [MeasurableSpace α]
    [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] {κ : Kernel α α}
    [IsFiniteKernel κ] (hfin : ∀ z : α, neumannMass κ z < ⊤) (i j : α) :
    Summable (fun n : ℕ ↦ (realMatrix κ ^ n) i j) := by
  refine summable_of_sum_range_le (c := (neumannMass κ i).toReal)
    (fun n ↦ by rw [← realMatrix_pow]; exact NNReal.coe_nonneg _) fun N ↦ ?_
  have hsum_enn :
      (∑ n ∈ Finset.range N, ((κ ^ n).toMatrix i j : ℝ≥0∞)) ≤ neumannMass κ i := by
    have hpow_le : ∀ n : ℕ, ((κ ^ n).toMatrix i j : ℝ≥0∞) ≤ (κ ^ n) i Set.univ := fun n ↦ by
      have := IsFiniteKernel.pow κ n
      rw [coe_toMatrix_apply]
      exact measure_mono (Set.subset_univ _)
    exact (Finset.sum_le_sum fun n _ ↦ hpow_le n).trans
      ((sum_le_tsum (Finset.range N)).trans (neumannMass_eq_tsum κ i).symm.le)
  have h1 : ENNReal.ofReal (∑ n ∈ Finset.range N, (realMatrix κ ^ n) i j) ≤ neumannMass κ i := by
    have h_eq : ∀ n : ℕ,
        ENNReal.ofReal ((realMatrix κ ^ n) i j) = ((κ ^ n).toMatrix i j : ℝ≥0∞) := fun n ↦ by
      rw [← realMatrix_pow, realMatrix_apply, ENNReal.ofReal_coe_nnreal]
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by
      rw [← realMatrix_pow]; exact NNReal.coe_nonneg _)]
    simp_rw [h_eq]; exact hsum_enn
  exact (ENNReal.ofReal_le_iff_le_toReal (hfin i).ne).mp h1

/-- On a finite state space, everywhere-finite Neumann mass implies `1 - realMatrix κ` is
invertible (`IsUnit (1 - realMatrix κ)`). -/
theorem isUnit_one_sub_realMatrix_of_neumannMass_lt_top {α : Type*} [MeasurableSpace α]
    [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] (κ : Kernel α α)
    [IsFiniteKernel κ] (hfin : ∀ z : α, neumannMass κ z < ⊤) :
    IsUnit (1 - realMatrix κ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <|
    Matrix.isUnit_det_of_right_inverse <|
      one_sub_mul_tsum_pow_eq_one (realMatrix κ)
        (summable_pow_realMatrix_of_neumannMass_lt_top hfin)

private lemma realMatrix_row_sum_le_one {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] {κ : Kernel α α} (hκ : IsSubMarkov κ) (i : α) :
    ∑ j : α, realMatrix κ i j ≤ 1 := by
  have := hκ.isFiniteKernel
  have h_enn : ENNReal.ofReal (∑ j ∈ Finset.univ, realMatrix κ i j) ≤ 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ show 0 ≤ realMatrix κ i j from
      NNReal.coe_nonneg _)]
    have h_eq : ∀ j : α, ENNReal.ofReal (realMatrix κ i j) = κ i {j} := fun j ↦ by
      rw [realMatrix_apply, ENNReal.ofReal_coe_nnreal, coe_toMatrix_apply]
    simp_rw [h_eq, sum_measure_singleton (μ := κ i) (s := Finset.univ), Finset.coe_univ]
    exact hκ i
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).mp (by simpa using h_enn)

private lemma summable_pow_realMatrix_of_isUnit {α : Type*} [MeasurableSpace α]
    [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] {κ : Kernel α α}
    (hκ : IsSubMarkov κ) (hunit : IsUnit (1 - realMatrix κ)) (a b : α) :
    Summable (fun m : ℕ ↦ (realMatrix κ ^ m) a b) := by
  have := hκ.isFiniteKernel
  let M : Matrix α α ℝ := realMatrix κ
  let B : Matrix α α ℝ := (1 - M)⁻¹
  have hB_mul : B * (1 - M) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  refine summable_of_sum_range_le (c := ∑ u : α, |B a u|)
    (fun m ↦ by rw [← realMatrix_pow]; exact NNReal.coe_nonneg _) fun K ↦ ?_
  let S_K : Matrix α α ℝ := ∑ m ∈ Finset.range K, M ^ m
  let v_K : α → ℝ := S_K *ᵥ 1
  have hv_bdd : ∀ u : α, |((1 - M) *ᵥ v_K) u| ≤ 1 := fun u ↦ by
    rw [show (1 - M) *ᵥ v_K = (1 - M ^ K) *ᵥ 1 by
      dsimp only [v_K, S_K]; rw [Matrix.mulVec_mulVec, one_sub_mul_geom_sum]]
    have h_row_sum : ∑ z : α, (M ^ K) u z ≤ 1 := by
      dsimp only [M]; rw [← realMatrix_pow]
      exact realMatrix_row_sum_le_one (hκ.pow K) u
    have h_row_nonneg : 0 ≤ ∑ z : α, (M ^ K) u z :=
      Finset.sum_nonneg fun z _ ↦ by rw [← realMatrix_pow]; exact NNReal.coe_nonneg _
    have hval : ((1 - M ^ K) *ᵥ 1) u = 1 - ∑ z : α, (M ^ K) u z := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp [Matrix.mulVec, dotProduct]
    rw [hval, abs_le]; constructor <;> linarith
  have hv_rec : v_K = B *ᵥ ((1 - M) *ᵥ v_K) := by
    rw [Matrix.mulVec_mulVec, hB_mul, Matrix.one_mulVec]
  have hv_le : v_K a ≤ ∑ u : α, |B a u| := calc
    v_K a = (B *ᵥ ((1 - M) *ᵥ v_K)) a := by rw [← hv_rec]
    _ = ∑ u : α, B a u * ((1 - M) *ᵥ v_K) u := rfl
    _ ≤ ∑ u : α, |B a u| * |((1 - M) *ᵥ v_K) u| := by
        simp_rw [← abs_mul]; exact Finset.sum_le_sum fun u _ ↦ le_abs_self _
    _ ≤ ∑ u : α, |B a u| * 1 :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hv_bdd u) (abs_nonneg _)
    _ = ∑ u : α, |B a u| := by simp
  calc
    ∑ m ∈ Finset.range K, (M ^ m) a b
        ≤ ∑ m ∈ Finset.range K, ∑ z : α, (M ^ m) a z :=
      Finset.sum_le_sum fun m _ ↦ Finset.single_le_sum
        (fun z _ ↦ by rw [← realMatrix_pow]; exact NNReal.coe_nonneg _) (Finset.mem_univ b)
    _ = v_K a := by
      simp only [v_K, S_K, Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.one_apply, mul_one]
      exact Finset.sum_comm
    _ ≤ ∑ u : α, |B a u| := hv_le

/-- On a finite state space, if `1 - realMatrix G` is invertible, then the substochastic kernel
`G` has everywhere finite Neumann mass. -/
theorem neumannMass_lt_top_of_isUnit_one_sub_realMatrix {α : Type*} [MeasurableSpace α]
    [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] {G : Kernel α α}
    (hG : IsSubMarkov G) (hunit : IsUnit (1 - realMatrix G)) (x : α) :
    neumannMass G x < ⊤ := by
  have := hG.isFiniteKernel
  have hsum : ∀ y : α, Summable (fun m : ℕ ↦ (realMatrix G ^ m) x y) :=
    fun y ↦ summable_pow_realMatrix_of_isUnit hG hunit x y
  rw [neumannMass_eq_tsum]
  have hpow : ∀ m : ℕ, (G ^ m) x Set.univ = ∑ y : α, ENNReal.ofReal ((realMatrix G ^ m) x y) := by
    intro m
    have := IsFiniteKernel.pow G m
    have h_eq : ∀ y : α, ENNReal.ofReal ((realMatrix G ^ m) x y) = (G ^ m) x {y} := fun y ↦ by
      rw [← realMatrix_pow, realMatrix_apply, ENNReal.ofReal_coe_nnreal, coe_toMatrix_apply]
    simp_rw [h_eq, sum_measure_singleton (μ := (G ^ m) x) (s := Finset.univ), Finset.coe_univ]
  simp_rw [hpow]
  rw [Summable.tsum_finsetSum fun y _ ↦ CompleteLattice.summable]
  refine ENNReal.sum_lt_top.mpr fun y _ ↦ ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by
    rw [← realMatrix_pow]; exact NNReal.coe_nonneg _) (hsum y)]
  exact ENNReal.ofReal_lt_top

/-- On a finite state space, `1 - realMatrix G` is invertible if and only if the substochastic
kernel `G` has everywhere finite Neumann mass. -/
theorem isUnit_one_sub_realMatrix_iff_neumannMass_lt_top {α : Type*} [MeasurableSpace α]
    [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] {G : Kernel α α}
    (hG : IsSubMarkov G) :
    IsUnit (1 - realMatrix G) ↔ ∀ x : α, neumannMass G x < ⊤ :=
  have := hG.isFiniteKernel
  ⟨fun hunit x ↦ neumannMass_lt_top_of_isUnit_one_sub_realMatrix hG hunit x,
    fun hfin ↦ isUnit_one_sub_realMatrix_of_neumannMass_lt_top G hfin⟩

/-- **Finite-matrix block decomposition `G = P₁₁ + P₁₂ (I - P₂₂)⁻¹ P₂₁`**: whenever `A \ S` is
finite and `I - P₂₂` is invertible, the transition matrix of `truncationSubKernel Pstar hS hA`
equals `realMatrix P₁₁ + realMatrix P₁₂ * (1 - realMatrix P₂₂)⁻¹ * realMatrix P₂₁`. -/
theorem realMatrix_truncationSubKernel_eq (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    [MeasurableSingletonClass Sstar] {S A : Set Sstar} (hSA : S ⊆ A)
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    [Fintype ↥(A \ S)] [DecidableEq ↥(A \ S)]
    (hunit : IsUnit (1 - realMatrix (restrictedSubKernel Pstar (hA.diff hS) (U := A \ S)))) :
    realMatrix (truncationSubKernel Pstar hS hA) =
      realMatrix (restrictedSubKernel Pstar hS (U := S)) +
        realMatrix (restrictedSubKernel Pstar (hA.diff hS) (U := S)) *
          (1 - realMatrix (restrictedSubKernel Pstar (hA.diff hS) (U := A \ S)))⁻¹ *
          realMatrix (restrictedSubKernel Pstar hS (U := A \ S)) := by
  let hA' := hA.diff hS
  let P₁₁ : Kernel S S := restrictedSubKernel Pstar hS
  let P₁₂ : Kernel S ↥(A \ S) := restrictedSubKernel Pstar hA'
  let P₂₂ : Kernel ↥(A \ S) ↥(A \ S) := restrictedSubKernel Pstar hA'
  let P₂₁ : Kernel ↥(A \ S) S := restrictedSubKernel Pstar hS
  let G := truncationSubKernel Pstar hS hA
  have hP₁₁_fin : IsFiniteKernel P₁₁ := (isSubMarkov_restrictedSubKernel Pstar hS).isFiniteKernel
  have hP₁₂_fin : IsFiniteKernel P₁₂ := (isSubMarkov_restrictedSubKernel Pstar hA').isFiniteKernel
  have hP₂₂_sub : IsSubMarkov P₂₂ := isSubMarkov_restrictedSubKernel Pstar hA'
  have hP₂₂_fin : IsFiniteKernel P₂₂ := hP₂₂_sub.isFiniteKernel
  have hP₂₁_fin : IsFiniteKernel P₂₁ := (isSubMarkov_restrictedSubKernel Pstar hS).isFiniteKernel
  have hG_fin : IsFiniteKernel G := (isSubMarkov_truncationSubKernel Pstar hS hA).isFiniteKernel
  let M : Matrix ↥(A \ S) ↥(A \ S) ℝ := realMatrix P₂₂
  let B : Matrix ↥(A \ S) ↥(A \ S) ℝ := (1 - M)⁻¹
  have hB_mul : B * (1 - M) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hsum_M : ∀ a b : ↥(A \ S), Summable (fun m : ℕ ↦ (M ^ m) a b) :=
    summable_pow_realMatrix_of_isUnit hP₂₂_sub hunit
  let N : Matrix ↥(A \ S) ↥(A \ S) ℝ := Matrix.of fun a b ↦ ∑' m : ℕ, (M ^ m) a b
  have hN_eq : N = B := calc
    N = 1 * N := (Matrix.one_mul N).symm
    _ = (B * (1 - M)) * N := by rw [hB_mul]
    _ = B * ((1 - M) * N) := Matrix.mul_assoc B (1 - M) N
    _ = B := by rw [one_sub_mul_tsum_pow_eq_one M hsum_M, Matrix.mul_one]
  ext i j
  have hG_enn :
      (G.toMatrix i j : ℝ≥0∞) =
        (P₁₁.toMatrix i j : ℝ≥0∞) + ∑' m : ℕ, ((P₂₁ ∘ₖ (P₂₂ ^ m) ∘ₖ P₁₂).toMatrix i j : ℝ≥0∞) := by
    have h_term : ∀ m : ℕ,
        ((P₂₁ ∘ₖ (P₂₂ ^ m) ∘ₖ P₁₂).toMatrix i j : ℝ≥0∞) = (P₂₁ ∘ₖ (P₂₂ ^ m) ∘ₖ P₁₂) i {j} :=
      fun m ↦ by have := IsFiniteKernel.pow P₂₂ m; exact coe_toMatrix_apply _ i j
    simpa only [coe_toMatrix_apply, h_term] using
      truncationSubKernel_apply_eq_tsum Pstar hSA hS hA i (measurableSet_singleton j)
  have h_real_term : ∀ m : ℕ,
      realMatrix (P₂₁ ∘ₖ (P₂₂ ^ m) ∘ₖ P₁₂) i j =
        (realMatrix P₁₂ * (M ^ m) * realMatrix P₂₁) i j := fun m ↦ by
    have := IsFiniteKernel.pow P₂₂ m
    rw [realMatrix_comp, realMatrix_comp, realMatrix_pow, Matrix.mul_assoc]
  have h_eq_term :
      (fun m : ℕ ↦ (realMatrix P₁₂ * (M ^ m) * realMatrix P₂₁) i j) =
        fun m : ℕ ↦ ∑ a : ↥(A \ S), ∑ b : ↥(A \ S),
          realMatrix P₁₂ i a * (M ^ m) a b * realMatrix P₂₁ b j := by
    funext m
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h_summable_ab : ∀ a b : ↥(A \ S),
      Summable (fun m : ℕ ↦ realMatrix P₁₂ i a * (M ^ m) a b * realMatrix P₂₁ b j) :=
    fun a b ↦ ((hsum_M a b).mul_left _).mul_right _
  have h_summable_a : ∀ a : ↥(A \ S),
      Summable (fun m : ℕ ↦
        ∑ b : ↥(A \ S), realMatrix P₁₂ i a * (M ^ m) a b * realMatrix P₂₁ b j) :=
    fun a ↦ (hasSum_sum fun b _ ↦ (h_summable_ab a b).hasSum).summable
  have h_summable_term :
      Summable (fun m : ℕ ↦ (realMatrix P₁₂ * (M ^ m) * realMatrix P₂₁) i j) := by
    rw [h_eq_term]
    exact (hasSum_sum fun a _ ↦ (h_summable_a a).hasSum).summable
  have h_enn_sum :
      ∑' m : ℕ, ((P₂₁ ∘ₖ (P₂₂ ^ m) ∘ₖ P₁₂).toMatrix i j : ℝ≥0∞) =
        ENNReal.ofReal (∑' m : ℕ, (realMatrix P₁₂ * (M ^ m) * realMatrix P₂₁) i j) := by
    have h_ofReal_term : ∀ m : ℕ,
        ((P₂₁ ∘ₖ (P₂₂ ^ m) ∘ₖ P₁₂).toMatrix i j : ℝ≥0∞) =
          ENNReal.ofReal ((realMatrix P₁₂ * (M ^ m) * realMatrix P₂₁) i j) := fun m ↦ by
      rw [← h_real_term m, realMatrix_apply, ENNReal.ofReal_coe_nnreal]
    simp_rw [h_ofReal_term]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by
      rw [← h_real_term m]; exact NNReal.coe_nonneg _) h_summable_term).symm
  have h_tsum_nn : 0 ≤ ∑' m : ℕ, (realMatrix P₁₂ * (M ^ m) * realMatrix P₂₁) i j :=
    tsum_nonneg fun m ↦ by rw [← h_real_term m]; exact NNReal.coe_nonneg _
  have hG_ofReal :
      ENNReal.ofReal (realMatrix G i j) =
        ENNReal.ofReal (realMatrix P₁₁ i j +
          ∑' m : ℕ, (realMatrix P₁₂ * (M ^ m) * realMatrix P₂₁) i j) := by
    rw [ENNReal.ofReal_add (show 0 ≤ realMatrix P₁₁ i j from NNReal.coe_nonneg _) h_tsum_nn,
      ← h_enn_sum, realMatrix_apply, ENNReal.ofReal_coe_nnreal, realMatrix_apply,
      ENNReal.ofReal_coe_nnreal]
    exact hG_enn
  have hG_real :
      realMatrix G i j =
        realMatrix P₁₁ i j + ∑' m : ℕ, (realMatrix P₁₂ * (M ^ m) * realMatrix P₂₁) i j := by
    have h := congrArg ENNReal.toReal hG_ofReal
    rwa [ENNReal.toReal_ofReal (show 0 ≤ realMatrix G i j from NNReal.coe_nonneg _),
      ENNReal.toReal_ofReal (add_nonneg (show 0 ≤ realMatrix P₁₁ i j from NNReal.coe_nonneg _)
        h_tsum_nn)] at h
  have h_tsum_factor :
      ∑' m : ℕ, (realMatrix P₁₂ * (M ^ m) * realMatrix P₂₁) i j =
        (realMatrix P₁₂ * N * realMatrix P₂₁) i j := by
    rw [h_eq_term, Summable.tsum_finsetSum (fun a _ ↦ h_summable_a a)]
    have h_inner : ∀ a : ↥(A \ S),
        (∑' m : ℕ, ∑ b : ↥(A \ S), realMatrix P₁₂ i a * (M ^ m) a b * realMatrix P₂₁ b j) =
          ∑ b : ↥(A \ S), realMatrix P₁₂ i a * N a b * realMatrix P₂₁ b j := fun a ↦ by
      rw [Summable.tsum_finsetSum (fun b _ ↦ h_summable_ab a b)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [mul_assoc, tsum_mul_left, tsum_mul_right, N, Matrix.of_apply]
    simp_rw [h_inner]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hG_real, h_tsum_factor, hN_eq]
  simp only [P₁₁, P₁₂, P₂₂, P₂₁, B, M, Matrix.add_apply]

/-- Finite-matrix block decomposition `G = P₁₁ + P₁₂ (I - P₂₂)⁻¹ P₂₁` under everywhere-finite
Neumann mass of `P₂₂` on `A \ S`. -/
theorem realMatrix_truncationSubKernel_eq_of_neumannMass_lt_top
    (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    [MeasurableSingletonClass Sstar] {S A : Set Sstar} (hSA : S ⊆ A)
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    [Fintype ↥(A \ S)] [DecidableEq ↥(A \ S)]
    (hfin : ∀ z : ↥(A \ S),
      neumannMass (restrictedSubKernel Pstar (hA.diff hS) (U := A \ S)) z < ⊤) :
    realMatrix (truncationSubKernel Pstar hS hA) =
      realMatrix (restrictedSubKernel Pstar hS (U := S)) +
        realMatrix (restrictedSubKernel Pstar (hA.diff hS) (U := S)) *
          (1 - realMatrix (restrictedSubKernel Pstar (hA.diff hS) (U := A \ S)))⁻¹ *
          realMatrix (restrictedSubKernel Pstar hS (U := A \ S)) :=
  have := (isSubMarkov_restrictedSubKernel Pstar (hA.diff hS) (U := A \ S)).isFiniteKernel
  realMatrix_truncationSubKernel_eq Pstar hSA hS hA
    (isUnit_one_sub_realMatrix_of_neumannMass_lt_top _ hfin)

/-- Entrywise evaluation of `realMatrix (restrictedSubKernel Pstar hV)` as
`(Pstar u {v}).toReal`. -/
theorem realMatrix_restrictedSubKernel_apply (Pstar : Kernel Sstar Sstar)
    {U V : Set Sstar} (hV : MeasurableSet V) (u : U) (v : V) :
    realMatrix (restrictedSubKernel Pstar hV (U := U)) u v =
      (Pstar (u : Sstar) {(v : Sstar)}).toReal := by
  rw [realMatrix_apply, toMatrix_apply, restrictedSubKernel_apply_singleton]
  rfl

/-- **Block-partitioned transition matrix of `P*_A`**: under the canonical partition
equivalence `↥S ⊕ ↥(A \ S) ≃ ↥A`, the restricted subkernel matrix
`realMatrix (restrictedSubKernel Pstar hA (U := A))` decomposes into `2 × 2` block form
`Matrix.fromBlocks (realMatrix P₁₁) (realMatrix P₁₂) (realMatrix P₂₁) (realMatrix P₂₂)`. -/
theorem realMatrix_restrictedSubKernel_fromBlocks (Pstar : Kernel Sstar Sstar)
    {S A : Set Sstar} (hSA : S ⊆ A) (hS : MeasurableSet S) (hA : MeasurableSet A) :
    let _ : DecidablePred (· ∈ S) := Classical.decPred _
    let e : ↥S ⊕ ↥(A \ S) ≃ ↥A :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, hSA x.2⟩) (fun z ↦ ⟨z.1, z.2.1⟩)
        invFun := fun a ↦ if ha : a.1 ∈ S then Sum.inl ⟨a.1, ha⟩ else Sum.inr ⟨a.1, a.2, ha⟩
        left_inv := by
          rintro (⟨x, hx⟩ | ⟨z, hz⟩)
          · simp [hx]
          · simp [hz.2]
        right_inv := by rintro ⟨a, ha⟩; by_cases h : a ∈ S <;> simp [h] }
    (realMatrix (restrictedSubKernel Pstar hA (U := A))).submatrix e e =
      Matrix.fromBlocks
        (realMatrix (restrictedSubKernel Pstar hS (U := S)))
        (realMatrix (restrictedSubKernel Pstar (hA.diff hS) (U := S)))
        (realMatrix (restrictedSubKernel Pstar hS (U := A \ S)))
        (realMatrix (restrictedSubKernel Pstar (hA.diff hS) (U := A \ S))) := by
  intro _ e
  ext i j
  rcases i with x | z <;> rcases j with y | w <;>
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      realMatrix_restrictedSubKernel_apply, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]

end FiniteMatrix

end BlockDecompositionAndMatrix

end Papers.arxiv_2208_03446
