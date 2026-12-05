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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.Sub

/-!
# Courtois–Semal Convex Representation for Stationary Distributions of Markov Kernels

This module formalizes Sections 1 and 2 of Zeyu Zheng, Alex Infanger, and Peter W. Glynn,
*"A Short Proof of a Convex Representation for Stationary Distributions of Markov Chains with an
Application to State Space Truncation"* (`arXiv:2208.03446v1`), on an arbitrary measurable state
space `S` without countability, finiteness, or irreducibility assumptions.

## Main declarations

* `Papers.«arxiv-2208.03446».IsSubMarkov`: substochastic kernels `G x Set.univ ≤ 1`, with API
  (`isSubMarkov_def`, `isSubMarkov_iff`, `IsSubMarkov.apply_univ_le_one`,
  `IsSubMarkov.isFiniteKernel`, `IsSubMarkov.pow`, `IsSubMarkov.of_le`,
  `isSubMarkov_of_isMarkovKernel`, `kernel_le_iff_forall_measurableSet`).
* `Papers.«arxiv-2208.03446».neumannPotential` and `Papers.«arxiv-2208.03446».neumannMass`:
  the Neumann potential kernel `x ↦ Measure.sum (fun n ↦ (G ^ n) x)` and its total mass
  `g(x) = ∑' n, (G ^ n) x Set.univ` with positivity and measurability lemmas.
* `Papers.«arxiv-2208.03446».normalizedNeumannKernel` and
  `Papers.«arxiv-2208.03446».normalizedNeumannKernel_apply'`: the normalized Neumann Markov
  kernel `ν_x = (neumannMass G x)⁻¹ • neumannPotential G x`.
* `Papers.«arxiv-2208.03446».invariant_iff_forall_measurableSet`,
  `Papers.«arxiv-2208.03446».dominatedInvariantMeasures`,
  `Papers.«arxiv-2208.03446».neumannMixture`, and `Papers.«arxiv-2208.03446».neumannMixtureProb`:
  equation `(1.1)`, the convex set `Π_G` of stationary distributions of Markov kernels dominating
  `G`, and mixtures `∫ ν_x ∂η`.
* `Papers.«arxiv-2208.03446».exists_probMeasure_eq_neumannMixture_of_invariant` and
  `Papers.«arxiv-2208.03446».invariant_of_eq_neumannMixture`: the constructive forward and converse
  inclusions (equations `(2.1)`–`(2.8)`).
* `Papers.«arxiv-2208.03446».courtois_semal_convex_rep`,
  `Papers.«arxiv-2208.03446».courtois_semal_convex_rep_of_lt_top`,
  `Papers.«arxiv-2208.03446».dominatedInvariantMeasures_eq_range_neumannMixtureProb`,
  `Papers.«arxiv-2208.03446».dominatedInvariantMeasures_eq_range_neumannMixtureProb_of_pos_lt_top`,
  and `Papers.«arxiv-2208.03446».dominatedInvariantMeasures_eq_setOf_neumannMixture`:
  the Courtois–Semal convex representation theorem on general measurable state spaces.
* `Papers.«arxiv-2208.03446».dominatedInvariantMeasures_convex_comb` and
  `Papers.«arxiv-2208.03446».convex_coe_dominatedInvariantMeasures`: convexity of `Π_G` via
  Radon–Nikodym kernel mixing.

## Source correspondence

* `elsarticle-template.tex` (lines 101–241):
  Section 1 (`\eqref{eq:1.1}`, convexity of `\Pi_G`,
  `\label{thm::cts-state-space-Courtois-and-Semal}`),
  and Section 2 (`\eqref{eq:2.1}`–`\eqref{eq:2.8}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03446

open MeasureTheory Filter ProbabilityTheory ProbabilityTheory.Kernel
open scoped NNReal ENNReal Topology ProbabilityTheory

section SubMarkov

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A kernel is substochastic (sub-Markov) if every row has total mass at most `1`. -/
def IsSubMarkov (G : Kernel α β) : Prop :=
  ∀ x : α, G x Set.univ ≤ 1

/-- Unfolding characterization of `IsSubMarkov`. -/
theorem isSubMarkov_def (G : Kernel α β) :
    IsSubMarkov G ↔ ∀ x : α, G x Set.univ ≤ 1 :=
  Iff.rfl

/-- Characterization of `IsSubMarkov` for simplification and `grind`. -/
@[simp, grind =]
theorem isSubMarkov_iff (G : Kernel α β) :
    IsSubMarkov G ↔ ∀ x : α, G x Set.univ ≤ 1 :=
  Iff.rfl

/-- Every row of a substochastic kernel assigns mass at most `1` to `Set.univ`. -/
theorem IsSubMarkov.apply_univ_le_one {G : Kernel α β} (hG : IsSubMarkov G) (x : α) :
    G x Set.univ ≤ 1 :=
  hG x

/-- Every substochastic kernel is uniformly finite (with bound `1`). -/
theorem IsSubMarkov.isFiniteKernel {G : Kernel α β} (hG : IsSubMarkov G) :
    IsFiniteKernel G :=
  ⟨⟨1, ENNReal.one_lt_top, hG⟩⟩

/-- A kernel dominated by a substochastic kernel is substochastic. -/
theorem IsSubMarkov.of_le {G H : Kernel α β} (hH : IsSubMarkov H) (hGH : G ≤ H) :
    IsSubMarkov G :=
  fun x ↦ (hGH x Set.univ).trans (hH x)

/-- Every Markov kernel is substochastic. -/
theorem isSubMarkov_of_isMarkovKernel {κ : Kernel α β} [IsMarkovKernel κ] :
    IsSubMarkov κ :=
  fun x ↦ by simp

/-- Characterization of kernel domination `G ≤ P` on measurable sets. -/
theorem kernel_le_iff_forall_measurableSet {G P : Kernel α β} :
    G ≤ P ↔ ∀ x : α, ∀ B : Set β, MeasurableSet B → G x B ≤ P x B :=
  forall_congr' fun _ ↦ Measure.le_iff

/-- Every natural power of a substochastic kernel is substochastic. -/
theorem IsSubMarkov.pow {S : Type*} [MeasurableSpace S] {G : Kernel S S}
    (hG : IsSubMarkov G) (n : ℕ) : IsSubMarkov (G ^ n) := by
  induction n with
  | zero =>
    intro x
    simp [one_def, id_apply]
  | succ n ih =>
    intro x
    rw [pow_succ_apply_eq_lintegral _ n x .univ]
    calc
      ∫⁻ y, G y Set.univ ∂(G ^ n) x ≤ ∫⁻ _, 1 ∂(G ^ n) x := lintegral_mono hG
      _ = (G ^ n) x Set.univ := lintegral_one
      _ ≤ 1 := ih x

end SubMarkov

section NeumannPotential

variable {S : Type*} [MeasurableSpace S]

/-- The Neumann potential kernel `∑' n, G ^ n` sending `x` to `Measure.sum (fun n ↦ (G ^ n) x)`. -/
noncomputable def neumannPotential (G : Kernel S S) : Kernel S S where
  toFun x := Measure.sum (fun n : ℕ ↦ (G ^ n) x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [Measure.sum_apply _ hs]
    exact Measurable.tsum fun n ↦ (G ^ n).measurable_coe hs

/-- Rowwise evaluation of the Neumann potential kernel. -/
@[simp, grind =]
theorem neumannPotential_apply (G : Kernel S S) (x : S) :
    neumannPotential G x = Measure.sum (fun n : ℕ ↦ (G ^ n) x) :=
  rfl

/-- Measurable-set evaluation of the Neumann potential kernel as a series. -/
theorem neumannPotential_apply' (G : Kernel S S) (x : S) {B : Set S} (hB : MeasurableSet B) :
    neumannPotential G x B = ∑' n : ℕ, (G ^ n) x B := by
  rw [neumannPotential_apply, Measure.sum_apply _ hB]

/-- Lebesgue integral against the Neumann potential kernel. -/
theorem lintegral_neumannPotential (G : Kernel S S) (x : S) (f : S → ℝ≥0∞) :
    ∫⁻ y, f y ∂neumannPotential G x = ∑' n : ℕ, ∫⁻ y, f y ∂(G ^ n) x := by
  rw [neumannPotential_apply, lintegral_sum_measure]

/-- If `G` is s-finite, then its Neumann potential kernel is s-finite. -/
instance isSFiniteKernel_neumannPotential (G : Kernel S S) [IsSFiniteKernel G] :
    IsSFiniteKernel (neumannPotential G) := by
  have hsum : neumannPotential G = Kernel.sum (fun n : ℕ ↦ G ^ n) := by
    ext x s hs
    rw [neumannPotential_apply' _ _ hs, Kernel.sum_apply' _ _ hs]
  rw [hsum]
  infer_instance

/-- Total mass `g(x) = ∑' n, (G ^ n) x Set.univ` of the Neumann potential at `x`. -/
noncomputable def neumannMass (G : Kernel S S) (x : S) : ℝ≥0∞ :=
  neumannPotential G x Set.univ

/-- Defining formula for `neumannMass`. -/
theorem neumannMass_def (G : Kernel S S) (x : S) :
    neumannMass G x = neumannPotential G x Set.univ :=
  rfl

/-- Series expansion of `neumannMass`. -/
theorem neumannMass_eq_tsum (G : Kernel S S) (x : S) :
    neumannMass G x = ∑' n : ℕ, (G ^ n) x Set.univ := by
  rw [neumannMass_def, neumannPotential_apply' G x .univ]

/-- The Neumann mass is always at least `1` (from the `n = 0` identity term). -/
theorem one_le_neumannMass (G : Kernel S S) (x : S) : 1 ≤ neumannMass G x := by
  rw [neumannMass_eq_tsum]
  calc
    (1 : ℝ≥0∞) = (G ^ 0) x Set.univ := by simp [one_def, id_apply]
    _ ≤ ∑' n : ℕ, (G ^ n) x Set.univ := le_tsum (fun n : ℕ ↦ (G ^ n) x Set.univ) 0

/-- The Neumann mass is always strictly positive. -/
theorem neumannMass_pos (G : Kernel S S) (x : S) : 0 < neumannMass G x :=
  zero_lt_one.trans_le (one_le_neumannMass G x)

/-- The Neumann mass is always nonzero. -/
theorem neumannMass_ne_zero (G : Kernel S S) (x : S) : neumannMass G x ≠ 0 :=
  (neumannMass_pos G x).ne'

/-- The Neumann mass `x ↦ neumannMass G x` is measurable. -/
@[fun_prop]
theorem measurable_neumannMass (G : Kernel S S) : Measurable (neumannMass G) :=
  (neumannPotential G).measurable_coe .univ

end NeumannPotential

section NormalizedNeumann

variable {S : Type*} [MeasurableSpace S]

/-- Normalized Neumann kernel `ν_x = (neumannMass G x)⁻¹ • neumannPotential G x`. -/
noncomputable def normalizedNeumannKernel (G : Kernel S S) : Kernel S S where
  toFun x := (neumannMass G x)⁻¹ • neumannPotential G x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    simp_rw [smul_apply, smul_eq_mul]
    exact (measurable_neumannMass G).inv.mul ((neumannPotential G).measurable_coe ‹_›)

/-- Rowwise evaluation of the normalized Neumann kernel. -/
@[simp, grind =]
theorem normalizedNeumannKernel_apply (G : Kernel S S) (x : S) :
    normalizedNeumannKernel G x = (neumannMass G x)⁻¹ • neumannPotential G x :=
  rfl

/-- Measurable-set evaluation of the normalized Neumann kernel as a normalized series. -/
theorem normalizedNeumannKernel_apply' (G : Kernel S S) (x : S) {B : Set S}
    (hB : MeasurableSet B) :
    normalizedNeumannKernel G x B = (∑' n : ℕ, (G ^ n) x B) / neumannMass G x := by
  rw [normalizedNeumannKernel_apply, smul_apply, smul_eq_mul,
    neumannPotential_apply' G x hB, div_eq_mul_inv, mul_comm]

/-- Lebesgue integral against the normalized Neumann kernel. -/
theorem lintegral_normalizedNeumannKernel (G : Kernel S S) (x : S) (f : S → ℝ≥0∞) :
    ∫⁻ y, f y ∂normalizedNeumannKernel G x =
      (neumannMass G x)⁻¹ * ∑' n : ℕ, ∫⁻ y, f y ∂(G ^ n) x := by
  rw [normalizedNeumannKernel_apply, lintegral_smul_measure, smul_eq_mul,
    lintegral_neumannPotential]

/-- When the Neumann mass is everywhere finite, `normalizedNeumannKernel G` is a Markov
kernel. -/
theorem isMarkovKernel_normalizedNeumannKernel {G : Kernel S S}
    (hfin : ∀ x, neumannMass G x < ⊤) :
    IsMarkovKernel (normalizedNeumannKernel G) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [normalizedNeumannKernel_apply, smul_apply, smul_eq_mul, ← neumannMass_def,
    ENNReal.inv_mul_cancel (neumannMass_ne_zero G x) (hfin x).ne]

end NormalizedNeumann

section DominatedInvariantAndMixture

variable {S : Type*} [MeasurableSpace S]

/-- Equation `(1.1)`: a measure `μ` is invariant for `P` if and only if
`μ B = ∫⁻ x, P x B ∂μ` for every measurable set `B`. -/
theorem invariant_iff_forall_measurableSet (P : Kernel S S) (μ : Measure S) :
    P.Invariant μ ↔ ∀ B : Set S, MeasurableSet B → μ B = ∫⁻ x, P x B ∂μ := by
  rw [Kernel.Invariant, Measure.ext_iff]
  refine forall₂_congr fun B hB ↦ ?_
  rw [Measure.bind_apply hB P.aemeasurable, eq_comm]

/-- Set `Π_G` of probability measures that are stationary for some Markov kernel `P ≥ G`. -/
def dominatedInvariantMeasures (G : Kernel S S) : Set (ProbabilityMeasure S) :=
  {π | ∃ P : Kernel S S, IsMarkovKernel P ∧ G ≤ P ∧ P.Invariant (π : Measure S)}

/-- Membership characterization for `dominatedInvariantMeasures`. -/
theorem mem_dominatedInvariantMeasures_iff (G : Kernel S S) (π : ProbabilityMeasure S) :
    π ∈ dominatedInvariantMeasures G ↔
      ∃ P : Kernel S S, IsMarkovKernel P ∧ G ≤ P ∧ P.Invariant (π : Measure S) :=
  Iff.rfl

/-- Mixture `∫ ν_x ∂η` of the normalized Neumann kernel rows against a measure `η`. -/
noncomputable def neumannMixture (G : Kernel S S) (η : Measure S) : Measure S :=
  (normalizedNeumannKernel G) ∘ₘ η

/-- Defining formula for `neumannMixture`. -/
theorem neumannMixture_def (G : Kernel S S) (η : Measure S) :
    neumannMixture G η = (normalizedNeumannKernel G) ∘ₘ η :=
  rfl

/-- Set evaluation of `neumannMixture`. -/
@[simp, grind =]
theorem neumannMixture_apply (G : Kernel S S) (η : Measure S) {B : Set S} (hB : MeasurableSet B) :
    neumannMixture G η B = ∫⁻ x, normalizedNeumannKernel G x B ∂η := by
  rw [neumannMixture_def, Measure.bind_apply hB (Kernel.aemeasurable _)]

/-- Lebesgue integral of a measurable function against `neumannMixture`. -/
theorem lintegral_neumannMixture (G : Kernel S S) (η : Measure S) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, f y ∂neumannMixture G η = ∫⁻ x, ∫⁻ y, f y ∂normalizedNeumannKernel G x ∂η := by
  rw [neumannMixture_def, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]

/-- A mixture of the normalized Neumann kernel against a probability measure is a probability
measure whenever the Neumann mass is everywhere finite. -/
theorem isProbabilityMeasure_neumannMixture {G : Kernel S S} (hfin : ∀ x, neumannMass G x < ⊤)
    {η : Measure S} [IsProbabilityMeasure η] :
    IsProbabilityMeasure (neumannMixture G η) := by
  have hM : IsMarkovKernel (normalizedNeumannKernel G) :=
    isMarkovKernel_normalizedNeumannKernel hfin
  rw [neumannMixture_def]
  infer_instance

/-- Bundled probability-measure version of `neumannMixture`. -/
noncomputable def neumannMixtureProb (G : Kernel S S) (hfin : ∀ x, neumannMass G x < ⊤)
    (η : ProbabilityMeasure S) : ProbabilityMeasure S :=
  ⟨neumannMixture G (η : Measure S), isProbabilityMeasure_neumannMixture hfin⟩

/-- Underlying measure of `neumannMixtureProb`. -/
@[simp, grind =]
theorem coe_neumannMixtureProb (G : Kernel S S) (hfin : ∀ x, neumannMass G x < ⊤)
    (η : ProbabilityMeasure S) :
    (neumannMixtureProb G hfin η : Measure S) = neumannMixture G (η : Measure S) :=
  rfl

end DominatedInvariantAndMixture

section CourtoisSemalProof

variable {S : Type*} [MeasurableSpace S]

/-- If the Neumann mass at `x` is finite, then the `n`-step row mass `(G ^ n) x Set.univ` tends
to `0` as `n → ∞`. -/
theorem tendsto_pow_apply_univ_zero {G : Kernel S S} {x : S} (hx : neumannMass G x < ⊤) :
    Tendsto (fun n : ℕ ↦ (G ^ n) x Set.univ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
  rw [← neumannMass_eq_tsum]
  exact hx.ne

/-- For a substochastic kernel with everywhere finite Neumann mass and any finite measure `π`,
the `n`-step total mass `((G ^ n) ∘ₘ π) Set.univ` tends to `0` as `n → ∞`. -/
theorem tendsto_pow_comp_univ_zero {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) (π : Measure S) [IsFiniteMeasure π] :
    Tendsto (fun n : ℕ ↦ ((G ^ n) ∘ₘ π) Set.univ) atTop (𝓝 0) := by
  have h_eq : ∀ n : ℕ, ((G ^ n) ∘ₘ π) Set.univ = ∫⁻ x, (G ^ n) x Set.univ ∂π := fun n ↦
    Measure.bind_apply .univ (G ^ n).aemeasurable
  simp_rw [h_eq]
  have h_zero : (0 : ℝ≥0∞) = ∫⁻ _ : S, 0 ∂π := by simp
  rw [h_zero]
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ (G ^ n).measurable_coe .univ) ?_ ?_ ?_
  · exact fun n ↦ ae_of_all π fun x ↦ hG.pow n x
  · simp [measure_ne_top]
  · exact ae_of_all π fun x ↦ tendsto_pow_apply_univ_zero (hfin x)

/-- Forward direction of the Courtois–Semal representation: every probability measure `π ∈ Π_G`
is a normalized-Neumann mixture against a probability measure `η`. -/
theorem exists_probMeasure_eq_neumannMixture_of_invariant {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) :
    ∃ η : ProbabilityMeasure S, (π : Measure S) = neumannMixture G (η : Measure S) := by
  obtain ⟨P, hP, hGP, hinv⟩ := hπ
  have hG_fin : IsFiniteKernel G := hG.isFiniteKernel
  let H : Kernel S S :=
    ⟨fun x ↦ P x - G x,
      P.measurable.measure_sub G.measurable (fun x ↦ inferInstance) hGP⟩
  have hGH : G + H = P := by
    ext x s _
    change G x s + (P x - G x) s = P x s
    rw [← add_apply, add_comm, Measure.sub_add_cancel_of_le (hGP x)]
  let π₁ : Measure S := G ∘ₘ (π : Measure S)
  let π₂ : Measure S := H ∘ₘ (π : Measure S)
  let κ : Measure S := G ∘ₘ π₂
  have hπ₁_fin : IsFiniteMeasure π₁ := by
    dsimp only [π₁]
    infer_instance
  have h23 : π₁ + π₂ = (π : Measure S) := by
    dsimp only [π₁, π₂]
    rw [← Measure.add_comp, hGH]
    exact hinv.def
  have h24 : π₁ = G ∘ₘ π₁ + κ := by
    calc
      π₁ = G ∘ₘ (π : Measure S) := rfl
      _ = G ∘ₘ (π₁ + π₂) := by rw [h23]
      _ = G ∘ₘ π₁ + κ := Measure.comp_add
  have h_iter : ∀ n : ℕ,
      π₁ = (∑ j ∈ Finset.range (n + 1), (G ^ j) ∘ₘ κ) + (G ^ (n + 1)) ∘ₘ π₁ := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_def, Measure.id_comp,
        zero_add, pow_one]
      rw [add_comm]
      exact h24
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      nth_rw 1 [ih]
      congr 1
      nth_rw 1 [h24]
      rw [Measure.comp_add, Measure.comp_assoc]
      have hpow : (G ^ (n + 1)) ∘ₖ G = G ^ (n + 1 + 1) := (pow_succ G (n + 1)).symm
      rw [hpow, add_comm]
  have h_π₁_sum : π₁ = Measure.sum (fun j : ℕ ↦ (G ^ j) ∘ₘ κ) := by
    ext B hB
    rw [Measure.sum_apply _ hB]
    have h_tendsto_sum :
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), ((G ^ j) ∘ₘ κ) B)
          atTop (𝓝 (∑' j : ℕ, ((G ^ j) ∘ₘ κ) B)) :=
      (ENNReal.tendsto_nat_tsum (fun j ↦ ((G ^ j) ∘ₘ κ) B)).comp (tendsto_add_atTop_nat 1)
    have h_tendsto_rem :
        Tendsto (fun n : ℕ ↦ ((G ^ (n + 1)) ∘ₘ π₁) B) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_pow_comp_univ_zero hG hfin π₁).comp (tendsto_add_atTop_nat 1))
        (fun _ ↦ bot_le) (fun n ↦ measure_mono (Set.subset_univ B))
    have h_finset_apply : ∀ (s : Finset ℕ) (f : ℕ → Measure S),
        (∑ j ∈ s, f j) B = ∑ j ∈ s, f j B := by
      intro s f
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]
    have h_sum_eq :
        (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), ((G ^ j) ∘ₘ κ) B) +
          ((G ^ (n + 1)) ∘ₘ π₁) B) = fun _ ↦ π₁ B := by
      funext n
      have hn := congrArg (fun m : Measure S ↦ m B) (h_iter n)
      simpa [add_apply, h_finset_apply] using hn.symm
    have h_lim := h_tendsto_sum.add h_tendsto_rem
    rw [h_sum_eq, add_zero] at h_lim
    exact tendsto_nhds_unique tendsto_const_nhds h_lim
  have h_κ_eq : ∀ j : ℕ, (G ^ j) ∘ₘ κ = (G ^ (j + 1)) ∘ₘ π₂ := fun j ↦ by
    dsimp only [κ]
    rw [Measure.comp_assoc]
    have hpow : (G ^ j) ∘ₖ G = G ^ (j + 1) := (pow_succ G j).symm
    rw [hpow]
  have h_π_sum : (π : Measure S) = Measure.sum (fun j : ℕ ↦ (G ^ j) ∘ₘ π₂) := by
    ext B hB
    rw [← h23, add_apply, h_π₁_sum, Measure.sum_apply _ hB, Measure.sum_apply _ hB]
    simp_rw [h_κ_eq]
    have hG0 : (G ^ 0 : Kernel S S) = Kernel.id := pow_zero G
    have h0 : π₂ B = ((G ^ 0 : Kernel S S) ∘ₘ π₂) B := by
      rw [hG0, Measure.id_comp]
    rw [h0, add_comm]
    exact (tsum_eq_zero_add' (f := fun j : ℕ ↦ ((G ^ j) ∘ₘ π₂) B)
      CompleteLattice.summable).symm
  let ηMeasure : Measure S := π₂.withDensity (neumannMass G)
  have h_mix_eq : neumannMixture G ηMeasure = (π : Measure S) := by
    ext B hB
    rw [neumannMixture_apply _ _ hB, h_π_sum, Measure.sum_apply _ hB]
    dsimp only [ηMeasure]
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_neumannMass G)
      ((normalizedNeumannKernel G).measurable_coe hB)]
    simp_rw [Pi.mul_apply]
    have h_integrand :
        (fun x ↦ neumannMass G x * normalizedNeumannKernel G x B) =
          fun x ↦ ∑' j : ℕ, (G ^ j) x B := by
      funext x
      rw [normalizedNeumannKernel_apply, smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (neumannMass_ne_zero G x) (hfin x).ne, one_mul,
        neumannPotential_apply' G x hB]
    rw [h_integrand, lintegral_tsum (fun j ↦ ((G ^ j).measurable_coe hB).aemeasurable)]
    congr with j
    exact (Measure.bind_apply hB (G ^ j).aemeasurable).symm
  have hη_univ : ηMeasure Set.univ = 1 := by
    have hM : IsMarkovKernel (normalizedNeumannKernel G) :=
      isMarkovKernel_normalizedNeumannKernel hfin
    calc
      ηMeasure Set.univ = ∫⁻ _ : S, 1 ∂ηMeasure := lintegral_one.symm
      _ = ∫⁻ x, normalizedNeumannKernel G x Set.univ ∂ηMeasure := by simp_rw [measure_univ]
      _ = neumannMixture G ηMeasure Set.univ := (neumannMixture_apply G ηMeasure .univ).symm
      _ = (π : Measure S) Set.univ := by rw [h_mix_eq]
      _ = 1 := measure_univ
  refine ⟨⟨ηMeasure, ⟨hη_univ⟩⟩, h_mix_eq.symm⟩

/-- Telescoping identity `(2.8)` for a substochastic kernel with finite Neumann mass at `x`. -/
theorem tsum_lintegral_one_sub_apply_univ {G : Kernel S S} (hG : IsSubMarkov G) {x : S}
    (hx : neumannMass G x < ⊤) :
    ∑' j : ℕ, ∫⁻ y, 1 - G y Set.univ ∂(G ^ j) x = 1 := by
  have h_step : ∀ j : ℕ,
      ∫⁻ y, 1 - G y Set.univ ∂(G ^ j) x = (G ^ j) x Set.univ - (G ^ (j + 1)) x Set.univ := by
    intro j
    have h_add :
        (∫⁻ y, 1 - G y Set.univ ∂(G ^ j) x) + (G ^ (j + 1)) x Set.univ = (G ^ j) x Set.univ := by
      rw [pow_succ_apply_eq_lintegral _ j x .univ,
        ← lintegral_add_right _ (G.measurable_coe .univ)]
      have h_eq : (fun y ↦ (1 - G y Set.univ) + G y Set.univ) = fun _ ↦ 1 := by
        funext y
        exact tsub_add_cancel_of_le (hG y)
      rw [h_eq, lintegral_one]
    have h_ne_top : (G ^ (j + 1)) x Set.univ ≠ ⊤ :=
      ((hG.pow (j + 1) x).trans_lt ENNReal.one_lt_top).ne
    exact ENNReal.eq_sub_of_add_eq h_ne_top h_add
  have h_anti : ∀ j : ℕ, (G ^ (j + 1)) x Set.univ ≤ (G ^ j) x Set.univ := fun j ↦ by
    rw [pow_succ_apply_eq_lintegral _ j x .univ]
    calc
      ∫⁻ y, G y Set.univ ∂(G ^ j) x ≤ ∫⁻ _, 1 ∂(G ^ j) x := lintegral_mono hG
      _ = (G ^ j) x Set.univ := lintegral_one
  have h_partial : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ((G ^ j) x Set.univ - (G ^ (j + 1)) x Set.univ) =
        1 - (G ^ N) x Set.univ := by
    intro N
    induction N with
    | zero => simp [one_def, id_apply]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      exact tsub_add_tsub_cancel (hG.pow N x) (h_anti N)
  have h_tendsto_sub :
      Tendsto (fun N : ℕ ↦ 1 - (G ^ N) x Set.univ) atTop (𝓝 1) := by
    have h_sub :=
      (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp
        (tendsto_pow_apply_univ_zero hx)
    simpa [tsub_zero, Function.comp_def] using h_sub
  have h_tendsto_sum :
      Tendsto (fun N : ℕ ↦ 1 - (G ^ N) x Set.univ) atTop
        (𝓝 (∑' j : ℕ, ((G ^ j) x Set.univ - (G ^ (j + 1)) x Set.univ))) := by
    simp_rw [← h_partial]
    exact ENNReal.tendsto_nat_tsum _
  simp_rw [h_step]
  exact tendsto_nhds_unique h_tendsto_sum h_tendsto_sub

/-- Converse direction of the Courtois–Semal representation: for any probability measure `η`,
the mixture `neumannMixture G η` is invariant for an explicitly constructed Markov kernel
`P ≥ G`. -/
theorem invariant_of_eq_neumannMixture {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) (η : Measure S) [IsProbabilityMeasure η] :
    ∃ P : Kernel S S, IsMarkovKernel P ∧ G ≤ P ∧ P.Invariant (neumannMixture G η) := by
  let c : ℝ≥0∞ := ∫⁻ x, (neumannMass G x)⁻¹ ∂η
  have hc_le_one : c ≤ 1 := by
    calc
      c ≤ ∫⁻ _ : S, 1 ∂η :=
        lintegral_mono fun x ↦ ENNReal.inv_le_one.2 (one_le_neumannMass G x)
      _ = 1 := by simp
  have hc_ne_top : c ≠ ⊤ := (hc_le_one.trans_lt ENNReal.one_lt_top).ne
  have hc_ne_zero : c ≠ 0 := by
    intro hc0
    have h_ae : (fun x ↦ (neumannMass G x)⁻¹) =ᵐ[η] 0 :=
      (lintegral_eq_zero_iff (measurable_neumannMass G).inv).1 hc0
    have h_univ_zero : η Set.univ = 0 := by
      have h_sub : Set.univ ⊆ {x | (neumannMass G x)⁻¹ ≠ 0} := fun x _ ↦
        ENNReal.inv_ne_zero.2 (hfin x).ne
      exact measure_mono_null h_sub (ae_iff.1 h_ae)
    rw [measure_univ] at h_univ_zero
    exact one_ne_zero h_univ_zero
  let φ : Measure S := c⁻¹ • (η.withDensity fun x ↦ (neumannMass G x)⁻¹)
  have hφ_univ : φ Set.univ = 1 := by
    dsimp only [φ]
    rw [smul_apply, smul_eq_mul, withDensity_apply _ .univ, Measure.restrict_univ,
      ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top]
  have hφ_prob : IsProbabilityMeasure φ := ⟨hφ_univ⟩
  let μ : Measure S := neumannMixture G η
  have h_mu_eq : μ = c • Measure.sum (fun j : ℕ ↦ (G ^ j) ∘ₘ φ) := by
    ext B hB
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hB]
    have h_tsum_bind :
        ∑' j : ℕ, ((G ^ j) ∘ₘ φ) B = ∫⁻ x, neumannPotential G x B ∂φ := by
      simp_rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
      rw [← lintegral_tsum fun j ↦ ((G ^ j).measurable_coe hB).aemeasurable]
      congr with x
      exact (neumannPotential_apply' G x hB).symm
    rw [h_tsum_bind]
    dsimp only [φ]
    have h_inv_meas : Measurable (fun x : S ↦ (neumannMass G x)⁻¹) :=
      (measurable_neumannMass G).inv
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ h_inv_meas ((neumannPotential G).measurable_coe hB)]
    simp_rw [Pi.mul_apply]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, one_mul]
    dsimp only [μ]
    rw [neumannMixture_apply _ _ hB]
    congr with x
  let H : Kernel S S :=
    { toFun x := (1 - G x Set.univ) • φ
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
        simp_rw [smul_apply, smul_eq_mul]
        exact (measurable_const.sub (G.measurable_coe .univ)).mul measurable_const }
  let P : Kernel S S := G + H
  have hP_markov : IsMarkovKernel P := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    change G x Set.univ + (1 - G x Set.univ) * φ Set.univ = 1
    rw [hφ_univ, mul_one, add_tsub_cancel_of_le (hG x)]
  have hGP : G ≤ P := fun x s ↦ le_self_add
  have h_mu_decomp : ∀ {B : Set S}, MeasurableSet B → μ B = c * φ B + (G ∘ₘ μ) B := by
    intro B hB
    have h_G_mu : (G ∘ₘ μ) B = c * ∑' j : ℕ, ((G ^ (j + 1)) ∘ₘ φ) B := by
      rw [h_mu_eq, Measure.comp_smul, Measure.bind_sum _ _ G.aemeasurable,
        smul_apply, smul_eq_mul, Measure.sum_apply _ hB]
      congr with j
      rw [Measure.comp_assoc]
      have hpow : G ∘ₖ (G ^ j) = G ^ (j + 1) := (pow_succ' G j).symm
      rw [hpow]
    rw [h_G_mu, h_mu_eq, smul_apply, smul_eq_mul, Measure.sum_apply _ hB]
    have hG0 : (G ^ 0 : Kernel S S) = Kernel.id := pow_zero G
    have h0 : φ B = ((G ^ 0 : Kernel S S) ∘ₘ φ) B := by
      rw [hG0, Measure.id_comp]
    rw [h0, ← mul_add]
    congr 1
    exact tsum_eq_zero_add' CompleteLattice.summable
  have h_H_mu : ∀ {B : Set S}, MeasurableSet B → (H ∘ₘ μ) B = c * φ B := by
    intro B hB
    rw [Measure.bind_apply hB H.aemeasurable]
    have h_H_apply : (fun y ↦ H y B) = fun y ↦ (1 - G y Set.univ) * φ B := by
      funext y
      rfl
    have h_one_sub_meas : Measurable (fun y : S ↦ 1 - G y Set.univ) :=
      measurable_const.sub (G.measurable_coe .univ)
    rw [h_H_apply, lintegral_mul_const _ h_one_sub_meas]
    have h_int_one_sub : ∫⁻ y, 1 - G y Set.univ ∂μ = c := by
      rw [h_mu_eq, lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure]
      have h_bind_eq :
          ∀ j : ℕ, ∫⁻ y, 1 - G y Set.univ ∂((G ^ j) ∘ₘ φ) =
            ∫⁻ x, ∫⁻ y, 1 - G y Set.univ ∂(G ^ j) x ∂φ := fun j ↦
        Measure.lintegral_bind (G ^ j).aemeasurable h_one_sub_meas.aemeasurable
      rw [tsum_congr h_bind_eq,
        ← lintegral_tsum fun j ↦ (h_one_sub_meas.lintegral_kernel).aemeasurable]
      have h_one : (fun x : S ↦ ∑' j : ℕ, ∫⁻ y, 1 - G y Set.univ ∂(G ^ j) x) = fun _ ↦ 1 := by
        funext x
        exact tsum_lintegral_one_sub_apply_univ hG (hfin x)
      rw [h_one, lintegral_one, hφ_univ, mul_one]
    rw [h_int_one_sub, mul_comm]
  refine ⟨P, hP_markov, hGP, ?_⟩
  change P ∘ₘ μ = μ
  ext B hB
  dsimp only [P]
  rw [Measure.add_comp, add_apply, h_H_mu hB, add_comm, ← h_mu_decomp hB]

/-- **Courtois–Semal convex representation theorem**: for a substochastic kernel `G` with
`0 < neumannMass G x < ⊤` everywhere, a probability measure `π` lies in `Π_G` if and only if
it is a mixture of the normalized Neumann rows `ν_x` against some probability measure `η`. -/
theorem courtois_semal_convex_rep {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, 0 < neumannMass G x ∧ neumannMass G x < ⊤) (π : ProbabilityMeasure S) :
    π ∈ dominatedInvariantMeasures G ↔
      ∃ η : ProbabilityMeasure S, (π : Measure S) = neumannMixture G (η : Measure S) := by
  have hlt : ∀ x, neumannMass G x < ⊤ := fun x ↦ (hfin x).2
  refine ⟨exists_probMeasure_eq_neumannMixture_of_invariant hG hlt, ?_⟩
  rintro ⟨η, hη⟩
  rw [mem_dominatedInvariantMeasures_iff]
  obtain ⟨P, hP, hGP, hinv⟩ := invariant_of_eq_neumannMixture hG hlt (η : Measure S)
  exact ⟨P, hP, hGP, hη ▸ hinv⟩

/-- Convenience variant of `courtois_semal_convex_rep` requiring only `neumannMass G x < ⊤`
(since `1 ≤ neumannMass G x` holds unconditionally). -/
theorem courtois_semal_convex_rep_of_lt_top {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) (π : ProbabilityMeasure S) :
    π ∈ dominatedInvariantMeasures G ↔
      ∃ η : ProbabilityMeasure S, (π : Measure S) = neumannMixture G (η : Measure S) :=
  courtois_semal_convex_rep hG (fun x ↦ ⟨neumannMass_pos G x, hfin x⟩) π

/-- Set-equality form of the Courtois–Semal representation: `Π_G` is the range of
`neumannMixtureProb G hfin` on `ProbabilityMeasure S`. -/
theorem dominatedInvariantMeasures_eq_range_neumannMixtureProb {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, neumannMass G x < ⊤) :
    dominatedInvariantMeasures G = Set.range (neumannMixtureProb G hfin) := by
  ext π
  rw [courtois_semal_convex_rep_of_lt_top hG hfin π, Set.mem_range]
  constructor
  · rintro ⟨η, hη⟩
    exact ⟨η, ProbabilityMeasure.toMeasure_injective hη.symm⟩
  · rintro ⟨η, rfl⟩
    exact ⟨η, rfl⟩

/-- Set-equality form of the Courtois–Semal representation matching the two-sided finiteness
assumption `0 < neumannMass G x < ⊤`. -/
theorem dominatedInvariantMeasures_eq_range_neumannMixtureProb_of_pos_lt_top {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, 0 < neumannMass G x ∧ neumannMass G x < ⊤) :
    dominatedInvariantMeasures G = Set.range (neumannMixtureProb G fun x ↦ (hfin x).2) :=
  dominatedInvariantMeasures_eq_range_neumannMixtureProb hG fun x ↦ (hfin x).2

/-- Literal set-comprehension form of the Courtois–Semal representation theorem. -/
theorem dominatedInvariantMeasures_eq_setOf_neumannMixture {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, 0 < neumannMass G x ∧ neumannMass G x < ⊤) :
    dominatedInvariantMeasures G =
      {π : ProbabilityMeasure S |
        ∃ η : ProbabilityMeasure S, (π : Measure S) = neumannMixture G (η : Measure S)} := by
  ext π
  exact courtois_semal_convex_rep hG hfin π

/-- Convexity of `Π_G`: any convex combination of two measures in `dominatedInvariantMeasures G`
again belongs to `dominatedInvariantMeasures G` (proved on general measurable spaces via
Radon–Nikodym kernel mixing, without requiring finite Neumann mass). -/
theorem dominatedInvariantMeasures_convex_comb {G : Kernel S S} {π₁ π₂ : ProbabilityMeasure S}
    (hπ₁ : π₁ ∈ dominatedInvariantMeasures G) (hπ₂ : π₂ ∈ dominatedInvariantMeasures G)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ⟨ENNReal.ofReal t • (π₁ : Measure S) + ENNReal.ofReal (1 - t) • (π₂ : Measure S),
      ⟨by simp [← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2)]⟩⟩ ∈
      dominatedInvariantMeasures G := by
  obtain ⟨P₁, hP₁, hGP₁, hinv₁⟩ := hπ₁
  obtain ⟨P₂, hP₂, hGP₂, hinv₂⟩ := hπ₂
  let μ₁ : Measure S := ENNReal.ofReal t • (π₁ : Measure S)
  let μ₂ : Measure S := ENNReal.ofReal (1 - t) • (π₂ : Measure S)
  let μ : Measure S := μ₁ + μ₂
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, μ₁, μ₂, ← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2)]
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let w₁ : S → ℝ≥0∞ := fun x ↦ min (μ₁.rnDeriv μ x) 1
  let w₂ : S → ℝ≥0∞ := fun x ↦ 1 - w₁ x
  have hw₁_meas : Measurable w₁ := (Measure.measurable_rnDeriv μ₁ μ).min measurable_const
  have hw₂_meas : Measurable w₂ := measurable_const.sub hw₁_meas
  have hw₁_le : ∀ x, w₁ x ≤ 1 := fun x ↦ min_le_right _ _
  have hw_add : ∀ x, w₁ x + w₂ x = 1 := fun x ↦ add_tsub_cancel_of_le (hw₁_le x)
  have h_rn_le : μ₁.rnDeriv μ ≤ᵐ[μ] 1 :=
    Measure.rnDeriv_le_one_of_le (Measure.le_add_right le_rfl)
  have hw₁_ae : w₁ =ᵐ[μ] μ₁.rnDeriv μ :=
    h_rn_le.mono fun x hx ↦ min_eq_left hx
  have h_wd₁ : μ.withDensity w₁ = μ₁ := by
    rw [withDensity_congr_ae hw₁_ae,
      Measure.withDensity_rnDeriv_eq μ₁ μ
        (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))]
  have h_wd₂ : μ.withDensity w₂ = μ₂ := by
    have h_sum_wd : μ.withDensity w₁ + μ.withDensity w₂ = μ := by
      rw [← withDensity_add_left hw₁_meas]
      have h_one : w₁ + w₂ = 1 := funext hw_add
      rw [h_one, withDensity_one]
    have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
    ext A _
    have hA_eq : μ₁ A + μ.withDensity w₂ A = μ₁ A + μ₂ A := by
      have h1 := congrArg (fun m : Measure S ↦ m A) h_sum_wd
      rw [add_apply, h_wd₁] at h1
      exact h1
    exact WithTop.add_left_cancel (measure_ne_top μ₁ A) hA_eq
  let P : Kernel S S :=
    { toFun x := w₁ x • P₁ x + w₂ x • P₂ x
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
        simp_rw [add_apply, smul_apply, smul_eq_mul]
        exact (hw₁_meas.mul (P₁.measurable_coe hB)).add (hw₂_meas.mul (P₂.measurable_coe hB)) }
  have hP_markov : IsMarkovKernel P := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    change w₁ x * P₁ x Set.univ + w₂ x * P₂ x Set.univ = 1
    simp [hw_add x]
  have hGP : G ≤ P := by
    intro x B
    change G x B ≤ w₁ x * P₁ x B + w₂ x * P₂ x B
    calc
      G x B = (w₁ x + w₂ x) * G x B := by rw [hw_add x, one_mul]
      _ = w₁ x * G x B + w₂ x * G x B := add_mul _ _ _
      _ ≤ w₁ x * P₁ x B + w₂ x * P₂ x B :=
        add_le_add (mul_le_mul_right (hGP₁ x B) _) (mul_le_mul_right (hGP₂ x B) _)
  have hP_inv : P.Invariant μ := by
    change P ∘ₘ μ = μ
    ext B hB
    rw [Measure.bind_apply hB P.aemeasurable]
    have h_split :
        (fun x ↦ P x B) = fun x ↦ w₁ x * P₁ x B + w₂ x * P₂ x B := rfl
    have hw₁P₁ : Measurable (fun x : S ↦ w₁ x * P₁ x B) :=
      hw₁_meas.mul (P₁.measurable_coe hB)
    have h_int₁ : ∫⁻ x, w₁ x * P₁ x B ∂μ = (P₁ ∘ₘ μ₁) B := by
      rw [Measure.bind_apply hB P₁.aemeasurable, ← h_wd₁,
        lintegral_withDensity_eq_lintegral_mul _ hw₁_meas (P₁.measurable_coe hB)]
      simp_rw [Pi.mul_apply]
    have h_int₂ : ∫⁻ x, w₂ x * P₂ x B ∂μ = (P₂ ∘ₘ μ₂) B := by
      rw [Measure.bind_apply hB P₂.aemeasurable, ← h_wd₂,
        lintegral_withDensity_eq_lintegral_mul _ hw₂_meas (P₂.measurable_coe hB)]
      simp_rw [Pi.mul_apply]
    rw [h_split, lintegral_add_left hw₁P₁, h_int₁, h_int₂]
    change (P₁ ∘ₘ μ₁) B + (P₂ ∘ₘ μ₂) B = μ₁ B + μ₂ B
    dsimp only [μ₁, μ₂]
    rw [Measure.comp_smul, Measure.comp_smul, hinv₁.def, hinv₂.def]
  exact ⟨P, hP_markov, hGP, hP_inv⟩

/-- Convexity of `Π_G` expressed via `Convex ℝ≥0` on underlying measures. -/
theorem convex_coe_dominatedInvariantMeasures (G : Kernel S S) :
    Convex ℝ≥0
      ((fun π : ProbabilityMeasure S ↦ (π : Measure S)) '' dominatedInvariantMeasures G) := by
  rw [convex_iff_forall_pos]
  rintro _ ⟨π₁, hπ₁, rfl⟩ _ ⟨π₂, hπ₂, rfl⟩ a b _ _ hab
  have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have h_sub : (1 : ℝ) - (a : ℝ) = (b : ℝ) := by rw [← hab', add_sub_cancel_left]
  have ha_mem : (a : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨a.coe_nonneg, by rw [← hab']; exact le_add_of_nonneg_right b.coe_nonneg⟩
  refine ⟨_, dominatedInvariantMeasures_convex_comb hπ₁ hπ₂ ha_mem, ?_⟩
  change ENNReal.ofReal (a : ℝ) • (π₁ : Measure S) +
      ENNReal.ofReal (1 - (a : ℝ)) • (π₂ : Measure S) =
    a • (π₁ : Measure S) + b • (π₂ : Measure S)
  rw [h_sub, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  rfl

end CourtoisSemalProof

end Papers.arxiv_2208_03446
