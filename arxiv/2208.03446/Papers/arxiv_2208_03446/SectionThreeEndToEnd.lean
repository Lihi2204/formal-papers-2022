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

public import Papers.arxiv_2208_03446.StateTruncation
public import Papers.arxiv_2208_03446.TruncationBounds

/-!
# End-to-End Section 3 State-Space Truncation Bounds and Finite-Matrix Potential

This module combines the state-space truncation construction (`StateTruncation`) with the reward
expectation and total variation bounds (`TruncationBounds`) from Section 3 of Zeyu Zheng, Alex
Infanger, and Peter W. Glynn, *"A Short Proof of a Convex Representation for Stationary
Distributions of Markov Chains with an Application to State Space Truncation"*
(`arXiv:2208.03446v1`), and provides finite-matrix Neumann potential characterization lemmas.

## Main declarations

* `Papers.«arxiv-2208.03446».neumannMass_lt_top_of_apply_univ_le` and
  `Papers.«arxiv-2208.03446».truncationSubKernel_le_stepOne_apply`: geometric finite-potential
  criterion and one-step exit bound for `truncationSubKernel`.
* `Papers.«arxiv-2208.03446».condProbOnSubset_lintegral_bounds`,
  `Papers.«arxiv-2208.03446».truncation_lintegral_extrema_eq`,
  `Papers.«arxiv-2208.03446».condProbOnSubset_integral_bounds`,
  `Papers.«arxiv-2208.03446».condProbOnSubset_integral_bounds_of_integrable`,
  `Papers.«arxiv-2208.03446».truncation_integral_extrema_eq`,
* `Papers.«arxiv-2208.03446».condProbOnSubset_tvHalfDist_le`,
  `Papers.«arxiv-2208.03446».condProbOnSubset_tvDist_le`,
  `Papers.«arxiv-2208.03446».sSup_tvHalfDist_truncation_eq`, and
  `Papers.«arxiv-2208.03446».sSup_tvDist_truncation_eq`: end-to-end specialization of `(3.1)`,
  `(3.2)`, and `(13)` to the conditional stationary distribution `π` and truncation subkernel `G`.
* `Papers.«arxiv-2208.03446».neumannPotential_singleton_of_left_inv` and
  `Papers.«arxiv-2208.03446».realMatrix_restrictedSubKernel_of_eq`: finite-matrix Neumann potential
  uniqueness from a left inverse of `I - G` and entrywise evaluation of restricted subkernel
  matrices.

## Source correspondence

* `elsarticle-template.tex` (arXiv:2208.03446v1, lines 256–316):
  Section 3 reward expectation bounds (`\eqref{eq:3.1}`), total variation bounds
  (`\eqref{eq:3.2}`, `\eqref{eq:13}`), and finite-matrix Neumann potential representation.

## Formalization notes

* `elsarticle-template.tex` (arXiv:2208.03446v1, lines 272–315): Section 3 applies Theorem 1
  without restating the standing finite-potential hypothesis `∀ x, neumannMass G x < ⊤`
  (recorded in `Papers/arxiv-2208.03446/README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2208_03446

open MeasureTheory Filter ProbabilityTheory ProbabilityTheory.Kernel TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory Matrix

section SectionThreeEndToEnd

variable {S : Type*} [MeasurableSpace S]

/-- A substochastic kernel whose row sums are uniformly bounded strictly below `1` has everywhere
finite Neumann mass. -/
theorem neumannMass_lt_top_of_apply_univ_le {G : Kernel S S} {c : ℝ≥0∞} (hc : c < 1)
    (hG : ∀ x, G x Set.univ ≤ c) (x : S) : neumannMass G x < ⊤ := by
  have hpow : ∀ n : ℕ, (G ^ n) x Set.univ ≤ c ^ n := by
    intro n
    induction n generalizing x with
    | zero => simp [one_def, id_apply]
    | succ n ih =>
      rw [pow_succ_apply_eq_lintegral _ n x .univ]
      calc
        ∫⁻ y, G y Set.univ ∂(G ^ n) x ≤ ∫⁻ _ : S, c ∂(G ^ n) x := lintegral_mono hG
        _ = c * (G ^ n) x Set.univ := MeasureTheory.lintegral_const _
        _ ≤ c * c ^ n := mul_le_mul_right (ih x) c
        _ = c ^ (n + 1) := (pow_succ' c n).symm
  rw [neumannMass_eq_tsum]
  calc
    ∑' n : ℕ, (G ^ n) x Set.univ ≤ ∑' n : ℕ, c ^ n := tsum_le_tsum hpow
    _ = (1 - c)⁻¹ := ENNReal.tsum_geometric c
    _ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hc)

/-- A return to `S` strictly before exiting `A` requires the step-1 state to lie in `A`. -/
theorem truncationSubKernel_le_stepOne_apply {Sstar : Type*} [MeasurableSpace Sstar]
    (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar] {S A : Set Sstar}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (x : S) :
    truncationSubKernel Pstar hS hA x Set.univ ≤ Pstar (x : Sstar) A := by
  rw [truncationSubKernel_apply Pstar hS hA x .univ]
  have hsub :
      {ω : ℕ → Sstar |
          returnVisitTime S 1 ω < firstExitTime A ω ∧
            ω ((returnVisitTime S 1 ω).untopA) ∈ Subtype.val '' (Set.univ : Set S)} ⊆
        (fun ω : ℕ → Sstar ↦ ω 1) ⁻¹' A := by
    rintro ω ⟨hlt, -⟩
    have h1 : ((1 : ℕ) : WithTop ℕ) < firstExitTime A ω := by
      have hle : ((1 : ℕ) : WithTop ℕ) ≤ returnVisitTime S 1 ω := by
        rw [returnVisitTime_one]; exact le_hittingAfter ω
      exact lt_of_le_of_lt hle hlt
    rw [firstExitTime_def] at h1
    exact not_not.mp
      (notMem_of_lt_hittingAfter (u := fun n (z : ℕ → Sstar) ↦ z n) h1 (Nat.zero_le 1))
  calc
    markovChainLaw (Measure.dirac (x : Sstar)) Pstar _ ≤
        markovChainLaw (Measure.dirac (x : Sstar)) Pstar
          ((fun ω : ℕ → Sstar ↦ ω 1) ⁻¹' A) := measure_mono hsub
    _ = ((markovChainLaw (Measure.dirac (x : Sstar)) Pstar).map
          (fun ω : ℕ → Sstar ↦ ω 1)) A := (Measure.map_apply (measurable_pi_apply 1) hA).symm
    _ = Pstar (x : Sstar) A := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind Pstar.measurable]

variable {Sstar : Type*} [MeasurableSpace Sstar]

/-- End-to-end Section 3 reward expectation bounds `(3.1)` in `ℝ≥0∞` for `π = π*[|S]` and a
measurable reward `r : Sstar → ℝ≥0∞`, under finite Neumann mass of `G`. -/
theorem condProbOnSubset_lintegral_bounds {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hπS : 0 < (πstar : Measure Sstar) S)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤)
    {r : Sstar → ℝ≥0∞} (hr : Measurable r) :
    (⨅ x : S, ∫⁻ y : S, r (y : Sstar) ∂normalizedNeumannKernel
        (truncationSubKernel Pstar hS hA) x) ≤
      ∫⁻ y : S, r (y : Sstar) ∂(condProbOnSubset πstar hS hπS : Measure S) ∧
    ∫⁻ y : S, r (y : Sstar) ∂(condProbOnSubset πstar hS hπS : Measure S) ≤
      ⨆ x : S, ∫⁻ y : S, r (y : Sstar) ∂normalizedNeumannKernel
        (truncationSubKernel Pstar hS hA) x := by
  have hG := isSubMarkov_truncationSubKernel Pstar hS hA
  have hπ := condProbOnSubset_mem_dominatedInvariantMeasures hinv hS hA hπS
  have hr' : Measurable (fun y : S ↦ r (y : Sstar)) := hr.comp measurable_subtype_coe
  exact ⟨iInf_lintegral_normalizedNeumannKernel_le_of_mem hG hfin hπ hr',
    lintegral_le_iSup_normalizedNeumannKernel_of_mem hG hfin hπ hr'⟩

/-- Sharpness of `(3.1)` in `ℝ≥0∞` over all stationary distributions in
`dominatedInvariantMeasures (truncationSubKernel Pstar hS hA)`. -/
theorem truncation_lintegral_extrema_eq (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤)
    {r : Sstar → ℝ≥0∞} (hr : Measurable r) :
    (⨅ π : dominatedInvariantMeasures (truncationSubKernel Pstar hS hA),
        ∫⁻ y : S, r (y : Sstar) ∂(π.1 : Measure S) =
      ⨅ x : S, ∫⁻ y : S, r (y : Sstar) ∂normalizedNeumannKernel
        (truncationSubKernel Pstar hS hA) x) ∧
    (⨆ π : dominatedInvariantMeasures (truncationSubKernel Pstar hS hA),
        ∫⁻ y : S, r (y : Sstar) ∂(π.1 : Measure S) =
      ⨆ x : S, ∫⁻ y : S, r (y : Sstar) ∂normalizedNeumannKernel
        (truncationSubKernel Pstar hS hA) x) := by
  have hG := isSubMarkov_truncationSubKernel Pstar hS hA
  have hr' : Measurable (fun y : S ↦ r (y : Sstar)) := hr.comp measurable_subtype_coe
  exact ⟨iInf_lintegral_dominatedInvariantMeasures_eq hG hfin hr',
    iSup_lintegral_dominatedInvariantMeasures_eq hG hfin hr'⟩

/-- End-to-end Section 3 reward expectation bounds `(3.1)` in `ℝ` for `π = π*[|S]` and a
nonnegative bounded measurable reward `r : Sstar → ℝ`. -/
theorem condProbOnSubset_integral_bounds {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hπS : 0 < (πstar : Measure Sstar) S)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤)
    {r : Sstar → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    sInf (Set.range fun x : S ↦
        ∫ y : S, r (y : Sstar) ∂normalizedNeumannKernel (truncationSubKernel Pstar hS hA) x) ≤
      ∫ y : S, r (y : Sstar) ∂(condProbOnSubset πstar hS hπS : Measure S) ∧
    ∫ y : S, r (y : Sstar) ∂(condProbOnSubset πstar hS hπS : Measure S) ≤
      sSup (Set.range fun x : S ↦
        ∫ y : S, r (y : Sstar) ∂normalizedNeumannKernel (truncationSubKernel Pstar hS hA) x) := by
  have hG := isSubMarkov_truncationSubKernel Pstar hS hA
  have hπ := condProbOnSubset_mem_dominatedInvariantMeasures hinv hS hA hπS
  have hr' : Measurable (fun y : S ↦ r (y : Sstar)) := hr_meas.comp measurable_subtype_coe
  obtain ⟨C, hC⟩ := hr_bdd
  exact ⟨sInf_integral_normalizedNeumannKernel_le_of_mem hG hfin hπ hr'
      (fun y ↦ hr_nonneg y.1) ⟨C, fun y ↦ hC y.1⟩,
    integral_le_sSup_normalizedNeumannKernel_of_mem hG hfin hπ hr'
      (fun y ↦ hr_nonneg y.1) ⟨C, fun y ↦ hC y.1⟩⟩

/-- End-to-end Section 3 reward expectation bounds `(3.1)` in `ℝ` for `π = π*[|S]` and a
nonnegative measurable reward `r : Sstar → ℝ` integrable against every row
`normalizedNeumannKernel G x` and against `π`, with bounded-above row expectations. -/
theorem condProbOnSubset_integral_bounds_of_integrable {Pstar : Kernel Sstar Sstar}
    [IsMarkovKernel Pstar] {πstar : ProbabilityMeasure Sstar}
    (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hπS : 0 < (πstar : Measure Sstar) S)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤)
    {r : Sstar → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (h_int_row : ∀ x : S, Integrable (fun y : S ↦ r (y : Sstar))
      (normalizedNeumannKernel (truncationSubKernel Pstar hS hA) x))
    (h_int_π : Integrable (fun y : S ↦ r (y : Sstar))
      (condProbOnSubset πstar hS hπS : Measure S))
    (h_bdd : BddAbove (Set.range fun x : S ↦
      ∫ y : S, r (y : Sstar) ∂normalizedNeumannKernel (truncationSubKernel Pstar hS hA) x)) :
    sInf (Set.range fun x : S ↦
        ∫ y : S, r (y : Sstar) ∂normalizedNeumannKernel (truncationSubKernel Pstar hS hA) x) ≤
      ∫ y : S, r (y : Sstar) ∂(condProbOnSubset πstar hS hπS : Measure S) ∧
    ∫ y : S, r (y : Sstar) ∂(condProbOnSubset πstar hS hπS : Measure S) ≤
      sSup (Set.range fun x : S ↦
        ∫ y : S, r (y : Sstar) ∂normalizedNeumannKernel (truncationSubKernel Pstar hS hA) x) := by
  have hG := isSubMarkov_truncationSubKernel Pstar hS hA
  have hπ := condProbOnSubset_mem_dominatedInvariantMeasures hinv hS hA hπS
  have hr' : Measurable (fun y : S ↦ r (y : Sstar)) := hr_meas.comp measurable_subtype_coe
  exact ⟨sInf_integral_normalizedNeumannKernel_le_of_mem_of_integrable hG hfin hπ hr'
      (fun y ↦ hr_nonneg y.1) h_int_row h_int_π,
    integral_le_sSup_normalizedNeumannKernel_of_mem_of_integrable hG hfin hπ hr'
      (fun y ↦ hr_nonneg y.1) h_int_row h_bdd⟩

/-- Sharpness of `(3.1)` in `ℝ` over
`dominatedInvariantMeasures (truncationSubKernel Pstar hS hA)`. -/
theorem truncation_integral_extrema_eq (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤)
    {r : Sstar → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    sInf ((fun π : ProbabilityMeasure S ↦ ∫ y : S, r (y : Sstar) ∂(π : Measure S)) ''
        dominatedInvariantMeasures (truncationSubKernel Pstar hS hA)) =
      sInf (Set.range fun x : S ↦
        ∫ y : S, r (y : Sstar) ∂normalizedNeumannKernel (truncationSubKernel Pstar hS hA) x) ∧
    sSup ((fun π : ProbabilityMeasure S ↦ ∫ y : S, r (y : Sstar) ∂(π : Measure S)) ''
        dominatedInvariantMeasures (truncationSubKernel Pstar hS hA)) =
      sSup (Set.range fun x : S ↦
        ∫ y : S, r (y : Sstar) ∂normalizedNeumannKernel (truncationSubKernel Pstar hS hA) x) := by
  have hG := isSubMarkov_truncationSubKernel Pstar hS hA
  have hr' : Measurable (fun y : S ↦ r (y : Sstar)) := hr_meas.comp measurable_subtype_coe
  obtain ⟨C, hC⟩ := hr_bdd
  exact ⟨sInf_integral_dominatedInvariantMeasures_eq hG hfin hr'
      (fun y ↦ hr_nonneg y.1) ⟨C, fun y ↦ hC y.1⟩,
    sSup_integral_dominatedInvariantMeasures_eq hG hfin hr'
      (fun y ↦ hr_nonneg y.1) ⟨C, fun y ↦ hC y.1⟩⟩

/-- End-to-end Section 3 total variation approximation error bound `(13)` between any normalized
Neumann mixture `π̃ = ∫ ν_x ∂η'` and the conditional stationary distribution `π = π*[|S]`. -/
theorem condProbOnSubset_tvHalfDist_le {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hπS : 0 < (πstar : Measure Sstar) S)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤)
    (η' : ProbabilityMeasure S) :
    tvHalfDist
        (neumannMixtureProb (truncationSubKernel Pstar hS hA) hfin η' : Measure S)
        (condProbOnSubset πstar hS hπS : Measure S) ≤
      sSup (Set.range fun p : S × S ↦
        tvHalfDist (normalizedNeumannKernel (truncationSubKernel Pstar hS hA) p.1)
          (normalizedNeumannKernel (truncationSubKernel Pstar hS hA) p.2)) :=
  tvHalfDist_neumannMixtureProb_le_of_mem (isSubMarkov_truncationSubKernel Pstar hS hA) hfin
    (condProbOnSubset_mem_dominatedInvariantMeasures hinv hS hA hπS) η'

/-- End-to-end Section 3 total variation approximation error bound `(13)` in Mathlib's `tvDist`. -/
theorem condProbOnSubset_tvDist_le {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hπS : 0 < (πstar : Measure Sstar) S)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤)
    (η' : ProbabilityMeasure S) :
    tvDist
        (neumannMixtureProb (truncationSubKernel Pstar hS hA) hfin η' : Measure S)
        (condProbOnSubset πstar hS hπS : Measure S) ≤
      sSup (Set.range fun p : S × S ↦
        tvDist (normalizedNeumannKernel (truncationSubKernel Pstar hS hA) p.1)
          (normalizedNeumannKernel (truncationSubKernel Pstar hS hA) p.2)) :=
  tvDist_neumannMixtureProb_le_of_mem (isSubMarkov_truncationSubKernel Pstar hS hA) hfin
    (condProbOnSubset_mem_dominatedInvariantMeasures hinv hS hA hπS) η'

/-- Optimality `(3.2)` of the total variation mixture bound for `truncationSubKernel`. -/
theorem sSup_tvHalfDist_truncation_eq (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤) :
    sSup (Set.range fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
        tvHalfDist (neumannMixture (truncationSubKernel Pstar hS hA) (p.1 : Measure S))
          (neumannMixture (truncationSubKernel Pstar hS hA) (p.2 : Measure S))) =
      sSup (Set.range fun p : S × S ↦
        tvHalfDist (normalizedNeumannKernel (truncationSubKernel Pstar hS hA) p.1)
          (normalizedNeumannKernel (truncationSubKernel Pstar hS hA) p.2)) :=
  sSup_tvHalfDist_neumannMixture_eq hfin

/-- Optimality `(3.2)` of the total variation mixture bound in Mathlib's `tvDist`. -/
theorem sSup_tvDist_truncation_eq (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S A : Set Sstar} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hfin : ∀ x : S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤) :
    sSup (Set.range fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
        tvDist (neumannMixture (truncationSubKernel Pstar hS hA) (p.1 : Measure S))
          (neumannMixture (truncationSubKernel Pstar hS hA) (p.2 : Measure S))) =
      sSup (Set.range fun p : S × S ↦
        tvDist (normalizedNeumannKernel (truncationSubKernel Pstar hS hA) p.1)
          (normalizedNeumannKernel (truncationSubKernel Pstar hS hA) p.2)) :=
  sSup_tvDist_neumannMixture_eq hfin

end SectionThreeEndToEnd

section FiniteMatrixPotential

/-- Uniqueness criterion for the Neumann potential matrix `(I - G)⁻¹` on finite spaces: any left
inverse `B` of `1 - realMatrix G` determines the singleton masses `(neumannPotential G i {j})`. -/
theorem neumannPotential_singleton_of_left_inv {α : Type*} [MeasurableSpace α] [Fintype α]
    [DecidableEq α] [MeasurableSingletonClass α] {G : Kernel α α} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) (B : Matrix α α ℝ)
    (hB : B * (1 - realMatrix G) = 1) (i j : α) :
    neumannPotential G i {j} = ENNReal.ofReal (B i j) := by
  have hGfin : IsFiniteKernel G := hG.isFiniteKernel
  let M : Matrix α α ℝ := realMatrix G
  let N : Matrix α α ℝ := Matrix.of fun a b : α ↦ (neumannPotential G a {b}).toReal
  have h_term : ∀ n a b, ENNReal.ofReal ((M ^ n) a b) = (G ^ n) a {b} := fun n a b ↦ by
    have := IsFiniteKernel.pow G n
    rw [← realMatrix_pow, realMatrix_apply, ENNReal.ofReal_coe_nnreal, coe_toMatrix_apply]
  have h_nn : ∀ n a b, 0 ≤ (M ^ n) a b := fun n a b ↦ by
    rw [← realMatrix_pow]; exact NNReal.coe_nonneg _
  have h_partial : ∀ K a b,
      ENNReal.ofReal ((∑ n ∈ Finset.range K, M ^ n) a b) =
        ∑ n ∈ Finset.range K, (G ^ n) a {b} := fun K a b ↦ by
    simp only [Matrix.sum_apply]
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ h_nn n a b)]
    exact Finset.sum_congr rfl fun n _ ↦ h_term n a b
  have h_N_lim : ∀ a b,
      Tendsto (fun K : ℕ ↦ (∑ n ∈ Finset.range K, M ^ n) a b) atTop (𝓝 (N a b)) := by
    intro a b
    have h_tsum : HasSum (fun n : ℕ ↦ (G ^ n) a {b}) (neumannPotential G a {b}) := by
      rw [neumannPotential_apply' G a (measurableSet_singleton b)]
      exact CompleteLattice.summable.hasSum
    have h_ne_top : neumannPotential G a {b} ≠ ⊤ :=
      ((measure_mono (Set.subset_univ _)).trans_lt (hfin a)).ne
    have h_tend := (ENNReal.tendsto_toReal h_ne_top).comp h_tsum.tendsto_sum_nat
    refine h_tend.congr fun K ↦ ?_
    change (∑ n ∈ Finset.range K, (G ^ n) a {b}).toReal = (∑ n ∈ Finset.range K, M ^ n) a b
    rw [← h_partial K a b, ENNReal.toReal_ofReal]
    simp only [Matrix.sum_apply]
    exact Finset.sum_nonneg fun n _ ↦ h_nn n a b
  have h_geom : ∀ K : ℕ, (1 - M) * ∑ n ∈ Finset.range K, M ^ n = 1 - M ^ K := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have h_pow_zero : ∀ a b, Tendsto (fun K : ℕ ↦ (M ^ K) a b) atTop (𝓝 0) := fun a b ↦ by
    have h0 : Tendsto (fun K : ℕ ↦ ((G ^ K) a Set.univ).toReal) atTop (𝓝 0) := by
      have h_t := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_pow_apply_univ_zero (hfin a))
      simpa [Function.comp_def] using h_t
    have h1 : Tendsto (fun K : ℕ ↦ ((G ^ K) a {b}).toReal) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ ENNReal.toReal_nonneg) fun K ↦ ?_
      have := IsFiniteKernel.pow G K
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    refine h1.congr fun K ↦ ?_
    rw [← h_term K a b, ENNReal.toReal_ofReal (h_nn K a b)]
  have h_mul : (1 - M) * N = 1 := by
    ext a b
    have h1 : Tendsto (fun K : ℕ ↦ ((1 - M) * ∑ n ∈ Finset.range K, M ^ n) a b) atTop
        (𝓝 (((1 - M) * N) a b)) := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul (h_N_lim k b)
    have h2 : Tendsto (fun K : ℕ ↦ ((1 - M) * ∑ n ∈ Finset.range K, M ^ n) a b) atTop
        (𝓝 ((1 : Matrix α α ℝ) a b)) := by
      simp_rw [h_geom]
      simpa [Matrix.sub_apply] using tendsto_const_nhds.sub (h_pow_zero a b)
    exact tendsto_nhds_unique h1 h2
  have hN_eq : N = B := calc
    N = 1 * N := (Matrix.one_mul N).symm
    _ = (B * (1 - M)) * N := by rw [hB]
    _ = B * ((1 - M) * N) := Matrix.mul_assoc B (1 - M) N
    _ = B := by rw [h_mul, Matrix.mul_one]
  have h_ne_top : neumannPotential G i {j} ≠ ⊤ :=
    ((measure_mono (Set.subset_univ _)).trans_lt (hfin i)).ne
  have hBij : (neumannPotential G i {j}).toReal = B i j := by
    have h := congrArg (fun X : Matrix α α ℝ ↦ X i j) hN_eq
    simpa [N] using h
  rw [← ENNReal.ofReal_toReal h_ne_top, hBij]

/-- Entrywise evaluation of `realMatrix (restrictedSubKernel Pstar hV)` when the ambient kernel
singleton mass `Pstar a {b}` equals `r`. -/
theorem realMatrix_restrictedSubKernel_of_eq {Sstar : Type*} [MeasurableSpace Sstar]
    (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar] {U V : Set Sstar}
    (hV : MeasurableSet V) (a : U) (b : V) (r : ℝ≥0)
    (hr : Pstar (a : Sstar) {(b : Sstar)} = (r : ℝ≥0∞)) :
    realMatrix (restrictedSubKernel Pstar hV (U := U)) a b = (r : ℝ) := by
  have hfin := (isSubMarkov_restrictedSubKernel Pstar hV (U := U)).isFiniteKernel
  have h_enn : ((restrictedSubKernel Pstar hV (U := U)).toMatrix a b : ℝ≥0∞) = (r : ℝ≥0∞) := by
    rw [coe_toMatrix_apply, restrictedSubKernel_apply]
    simpa using hr
  have h_nn : (restrictedSubKernel Pstar hV (U := U)).toMatrix a b = r :=
    ENNReal.coe_injective h_enn
  rw [realMatrix_apply, h_nn]

end FiniteMatrixPotential

end Papers.arxiv_2208_03446
