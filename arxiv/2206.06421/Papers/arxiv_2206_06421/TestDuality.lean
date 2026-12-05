module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-ge Xie, Peng Wang, "Repro Samples
   Method for Finite- and Large-Sample Inferences", arXiv:2206.06421 (v1),
   https://arxiv.org/abs/2206.06421. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Papers.arxiv_2206_06421.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Test-Statistic Nuclear Mappings, UMA Optimality, and Pivots (`arXiv:2206.06421v1`, Section 3.1)

Formalizes Section 3.1 and Appendix I-B (Lemma 1 and Corollary 2) of `arXiv:2206.06421v1`:
`testStatNuclearMap`, `classicalTestConfidenceSet`, `feasibleParamSet`, Lemma 1, Example 3,
UMA / UMA unbiased confidence sets and Lehmann–Romano `IsUMPTest` duality (Corollary 2), pivot /
approximate-pivot `chiSquaredMeasure` LRT sets (Example 4(a)), and extreme order statistics on
`Uniform(-1, 1)^n` with exact probability and cutoff uniqueness (Example 4(b)).
-/

@[expose] public section

namespace Papers.arxiv_2206_06421

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 3.1, Eq. (8) & Lemma 1: Test-statistic nuclear mappings and test duality -/

section TestStatDuality
variable {Ω Param U Z T_space : Type*}

/-- Nuclear mapping defined from a test statistic `T_tilde` via `(u, θ) ↦ T_tilde (G_z θ u) θ`. -/
def testStatNuclearMap (G_z : Param → U → Z) (T_tilde : Z → Param → T_space)
    (u : U) (θ : Param) : T_space := T_tilde (G_z θ u) θ

/-- Pointwise evaluation of `testStatNuclearMap`. -/
@[simp, grind =]
lemma testStatNuclearMap_apply (G_z : Param → U → Z) (T_tilde : Z → Param → T_space)
    (u : U) (θ : Param) : testStatNuclearMap G_z T_tilde u θ = T_tilde (G_z θ u) θ := rfl

/-- Classical test-inversion confidence set `{θ ∈ Θ | T_tilde z_obs θ ∈ B θ}` via
`ProbabilityTheory.dualConfidenceRegion`. -/
def classicalTestConfidenceSet (Θ : Set Param) (T_tilde : Z → Param → T_space)
    (B : Param → Set T_space) (z_obs : Z) : Set Param :=
  dualConfidenceRegion Θ (fun θ ↦ {z : Z | T_tilde z θ ∈ B θ}) z_obs

/-- Definitional unfolding of `classicalTestConfidenceSet`. -/
lemma classicalTestConfidenceSet_def (Θ : Set Param) (T_tilde : Z → Param → T_space)
    (B : Param → Set T_space) (z_obs : Z) :
    classicalTestConfidenceSet Θ T_tilde B z_obs =
      dualConfidenceRegion Θ (fun θ ↦ {z : Z | T_tilde z θ ∈ B θ}) z_obs := rfl

/-- Membership characterization for `classicalTestConfidenceSet`. -/
@[simp, grind =]
lemma mem_classicalTestConfidenceSet_iff {Θ : Set Param} {T_tilde : Z → Param → T_space}
    {B : Param → Set T_space} {z_obs : Z} {θ : Param} :
    θ ∈ classicalTestConfidenceSet Θ T_tilde B z_obs ↔ θ ∈ Θ ∧ T_tilde z_obs θ ∈ B θ := by
  simp [classicalTestConfidenceSet]

/-- Feasibility set `{θ ∈ Θ | ∃ u ∈ U_set, z_obs = G_z θ u}` compatible with `z_obs`. -/
def feasibleParamSet (Θ : Set Param) (U_set : Set U) (G_z : Param → U → Z) (z_obs : Z) :
    Set Param := {θ ∈ Θ | ∃ u ∈ U_set, z_obs = G_z θ u}

/-- Membership characterization for `feasibleParamSet`. -/
@[simp, grind =]
lemma mem_feasibleParamSet_iff {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z}
    {z_obs : Z} {θ : Param} :
    θ ∈ feasibleParamSet Θ U_set G_z z_obs ↔ θ ∈ Θ ∧ ∃ u ∈ U_set, z_obs = G_z θ u := Iff.rfl

/-- Intersection decomposition of `reproConfidenceSet` under `testStatNuclearMap`. -/
theorem reproConfidenceSet_testStatNuclearMap_eq_inter (Θ : Set Param) (U_set : Set U)
    (G_z : Param → U → Z) (T_tilde : Z → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    reproConfidenceSet Θ U_set G_z (testStatNuclearMap G_z T_tilde) B z_obs =
      feasibleParamSet Θ U_set G_z z_obs ∩ classicalTestConfidenceSet Θ T_tilde B z_obs := by
  ext θ; simp only [mem_reproConfidenceSet_iff, testStatNuclearMap_apply, mem_inter_iff,
    mem_feasibleParamSet_iff, mem_classicalTestConfidenceSet_iff]
  exact ⟨fun ⟨hθ, u, hu, hz, hT⟩ ↦ ⟨⟨hθ, u, hu, hz⟩, hθ, hz ▸ hT⟩,
    fun ⟨⟨hθ, u, hu, hz⟩, _, hT⟩ ↦ ⟨hθ, u, hu, hz, hz ▸ hT⟩⟩

/-- Inclusion of the `testStatNuclearMap` repro set inside `classicalTestConfidenceSet`. -/
theorem reproConfidenceSet_testStatNuclearMap_subset (Θ : Set Param) (U_set : Set U)
    (G_z : Param → U → Z) (T_tilde : Z → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    reproConfidenceSet Θ U_set G_z (testStatNuclearMap G_z T_tilde) B z_obs ⊆
      classicalTestConfidenceSet Θ T_tilde B z_obs := by
  rw [reproConfidenceSet_testStatNuclearMap_eq_inter]; exact inter_subset_right

/-- Test-statistic repro confidence sets are always subsets of `classicalTestConfidenceSet`. -/
theorem lemma1_subset (Θ : Set Param) (U_set : Set U) (G_z : Param → U → Z)
    (T_tilde : Z → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    reproConfidenceSet Θ U_set G_z (testStatNuclearMap G_z T_tilde) B z_obs ⊆
      classicalTestConfidenceSet Θ T_tilde B z_obs :=
  reproConfidenceSet_testStatNuclearMap_subset Θ U_set G_z T_tilde B z_obs

/-- Criterion for `reproConfidenceSet` under `testStatNuclearMap` to equal the classical set. -/
theorem lemma1_eq_iff (Θ : Set Param) (U_set : Set U) (G_z : Param → U → Z)
    (T_tilde : Z → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    reproConfidenceSet Θ U_set G_z (testStatNuclearMap G_z T_tilde) B z_obs =
        classicalTestConfidenceSet Θ T_tilde B z_obs ↔
      classicalTestConfidenceSet Θ T_tilde B z_obs ⊆ feasibleParamSet Θ U_set G_z z_obs := by
  rw [reproConfidenceSet_testStatNuclearMap_eq_inter, inter_eq_right]

/-- Equality between the test-statistic repro set and `classicalTestConfidenceSet` under feasibility
containment. -/
theorem lemma1_eq_of_subset {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z}
    {T_tilde : Z → Param → T_space} {B : Param → Set T_space} {z_obs : Z}
    (hsub : classicalTestConfidenceSet Θ T_tilde B z_obs ⊆ feasibleParamSet Θ U_set G_z z_obs) :
    reproConfidenceSet Θ U_set G_z (testStatNuclearMap G_z T_tilde) B z_obs =
      classicalTestConfidenceSet Θ T_tilde B z_obs :=
  (lemma1_eq_iff Θ U_set G_z T_tilde B z_obs).mpr hsub

end TestStatDuality

/-! ### Section 3.1, Example 3: `Uniform(-1, 1)` location model and strict-inclusion realization -/

section UniformLocationExample

/-- Additive location data-generating map `(θ, u) ↦ (i ↦ θ + u i)` on `ℝ^n`. -/
def uniformLocationGen (n : ℕ) (θ : ℝ) (u : Fin n → ℝ) : Fin n → ℝ := fun i ↦ θ + u i

/-- Coordinatewise evaluation of `uniformLocationGen`. -/
@[simp, grind =]
lemma uniformLocationGen_apply (n : ℕ) (θ : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    uniformLocationGen n θ u i = θ + u i := rfl

/-- Feasibility set `⋂ i, (y_obs i - 1, y_obs i + 1)` of `uniformLocationGen n` on `(-1, 1)^n`. -/
theorem feasibleParamSet_uniformLocationGen_eq {n : ℕ} (y_obs : Fin n → ℝ) :
    feasibleParamSet univ {u : Fin n → ℝ | ∀ i, u i ∈ Ioo (-1 : ℝ) 1}
        (uniformLocationGen n) y_obs = ⋂ i : Fin n, Ioo (y_obs i - 1) (y_obs i + 1) := by
  ext θ
  simp only [mem_feasibleParamSet_iff, mem_univ, true_and, mem_ofPred_eq, mem_iInter, mem_Ioo]
  refine ⟨fun ⟨u, hu, hy⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ y_obs i - θ,
    fun i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩, by ext i; simp [uniformLocationGen]⟩⟩
  have hyi : y_obs i = θ + u i := congrFun hy i
  exact ⟨by linarith [(hu i).2], by linarith [(hu i).1]⟩

/-- Classical confidence interval inverted from `(∑ i, y i) / n - θ` and Irwin–Hall quantile `q`. -/
theorem classicalTestConfidenceSet_uniformLocation_eq {n : ℕ} (q : ℝ) (y_obs : Fin n → ℝ) :
    classicalTestConfidenceSet univ (fun (y : Fin n → ℝ) (θ : ℝ) ↦ (∑ i, y i) / (n : ℝ) - θ)
        (fun _ ↦ Ioo (-2 * q / (n : ℝ) + 1) (2 * q / (n : ℝ) - 1)) y_obs =
      Ioo ((∑ i, y_obs i) / (n : ℝ) - 2 * q / (n : ℝ) + 1)
        ((∑ i, y_obs i) / (n : ℝ) + 2 * q / (n : ℝ) - 1) := by
  have hneg : -2 * q / (n : ℝ) = -(2 * q / (n : ℝ)) := by ring
  ext θ; simp only [mem_classicalTestConfidenceSet_iff, mem_univ, true_and, mem_Ioo, hneg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Repro confidence set for the `Uniform(-1, 1)` location model with sample-mean nuclear map. -/
theorem reproConfidenceSet_uniformLocationGen_eq {n : ℕ} (q : ℝ) (y_obs : Fin n → ℝ) :
    reproConfidenceSet univ {u : Fin n → ℝ | ∀ i, u i ∈ Ioo (-1 : ℝ) 1} (uniformLocationGen n)
        (testStatNuclearMap (uniformLocationGen n)
          (fun (y : Fin n → ℝ) (θ : ℝ) ↦ (∑ i, y i) / (n : ℝ) - θ))
        (fun _ ↦ Ioo (-2 * q / (n : ℝ) + 1) (2 * q / (n : ℝ) - 1)) y_obs =
      (⋂ i : Fin n, Ioo (y_obs i - 1) (y_obs i + 1)) ∩
        classicalTestConfidenceSet univ (fun (y : Fin n → ℝ) (θ : ℝ) ↦ (∑ i, y i) / (n : ℝ) - θ)
          (fun _ ↦ Ioo (-2 * q / (n : ℝ) + 1) (2 * q / (n : ℝ) - 1)) y_obs := by
  rw [reproConfidenceSet_testStatNuclearMap_eq_inter, feasibleParamSet_uniformLocationGen_eq]

/-- Sample realization `(-0.430, 0.049, 0.371)` for `n = 3` in the location model. -/
noncomputable def example3Obs : Fin 3 → ℝ := ![-430 / 1000, 49 / 1000, 371 / 1000]

/-- Irwin–Hall `97.5%` quantile value `2.4687` for `n = 3`. -/
noncomputable def example3Quantile : ℝ := 24687 / 10000

/-- Exact classical interval `(-9737 / 15000, 9637 / 15000)`, exact repro interval
`(-629 / 1000, 570 / 1000)`, and strict inclusion `Γ ⊂ Γ̃` for `example3Obs` and `example3Quantile`
(where `∑ i, example3Obs i = -1 / 100` shifts `(-6458 / 10000, 6458 / 10000)` by `-1 / 300`). -/
theorem example3_strict_subset_witness :
    let T_tilde : (Fin 3 → ℝ) → ℝ → ℝ := fun y θ ↦ (∑ i, y i) / ((3 : ℕ) : ℝ) - θ
    let B : ℝ → Set ℝ := fun _ ↦
      Ioo (-2 * example3Quantile / ((3 : ℕ) : ℝ) + 1) (2 * example3Quantile / ((3 : ℕ) : ℝ) - 1)
    let U_set : Set (Fin 3 → ℝ) := {u | ∀ i, u i ∈ Ioo (-1 : ℝ) 1}
    classicalTestConfidenceSet univ T_tilde B example3Obs =
        Ioo (-9737 / 15000 : ℝ) (9637 / 15000) ∧
      reproConfidenceSet univ U_set (uniformLocationGen 3)
          (testStatNuclearMap (uniformLocationGen 3) T_tilde) B example3Obs =
        Ioo (-629 / 1000 : ℝ) (570 / 1000) ∧
      reproConfidenceSet univ U_set (uniformLocationGen 3)
          (testStatNuclearMap (uniformLocationGen 3) T_tilde) B example3Obs ⊂
        classicalTestConfidenceSet univ T_tilde B example3Obs := by
  intro T_tilde B U_set
  have hsum : (∑ i : Fin 3, example3Obs i) = -1 / 100 := by
    simp [Fin.sum_univ_three, example3Obs]; norm_num
  have hclass : classicalTestConfidenceSet univ T_tilde B example3Obs =
      Ioo (-9737 / 15000 : ℝ) (9637 / 15000) := by
    rw [classicalTestConfidenceSet_uniformLocation_eq, hsum]; norm_num [example3Quantile]
  have hfeas : (⋂ i : Fin 3, Ioo (example3Obs i - 1) (example3Obs i + 1)) =
      Ioo (-629 / 1000 : ℝ) (570 / 1000) := by
    ext θ; simp only [mem_iInter, mem_Ioo]
    refine ⟨fun h ↦ ?_, fun ⟨hl, hr⟩ ⟨i, hi⟩ ↦ ?_⟩
    · have h0 := h 0; have h2 := h 2; norm_num [example3Obs] at h0 h2
      exact ⟨by linarith, by linarith⟩
    · rcases i with _ | _ | _ | i <;> try omega
      all_goals norm_num [example3Obs]; exact ⟨by linarith, by linarith⟩
  have hrepro : reproConfidenceSet univ U_set (uniformLocationGen 3)
      (testStatNuclearMap (uniformLocationGen 3) T_tilde) B example3Obs =
      Ioo (-629 / 1000 : ℝ) (570 / 1000) := by
    rw [reproConfidenceSet_uniformLocationGen_eq, hfeas, hclass]; ext θ
    simp only [mem_inter_iff, mem_Ioo]
    exact ⟨fun h ↦ h.1, fun ⟨hl, hr⟩ ↦ ⟨⟨hl, hr⟩, by linarith, by linarith⟩⟩
  refine ⟨hclass, hrepro, ?_⟩
  rw [hrepro, hclass, ssubset_iff_subset_ne]
  refine ⟨fun _ ⟨hl, hr⟩ ↦ ⟨by linarith, by linarith⟩, fun heq ↦ ?_⟩
  have hmem : (6 / 10 : ℝ) ∈ Ioo (-9737 / 15000 : ℝ) (9637 / 15000) := by norm_num
  rw [← heq] at hmem; norm_num at hmem

end UniformLocationExample

/-! ### Section 3.1, Corollary 2: UMA and UMA unbiased confidence sets -/

section UMAConfidenceSets
variable {Ω Param U Z T_space : Type*}

/-- Level-`α` confidence set on `Θ` under `(P, G_z, U_rv)`. -/
def IsLevelAlphaConfidenceSet [MeasurableSpace Ω] (P : Measure Ω) (Θ : Set Param)
    (G_z : Param → U → Z) (U_rv : Ω → U) (α : ℝ) (C : Z → Set Param) : Prop :=
  (∀ z, C z ⊆ Θ) ∧ ∀ θ₀ ∈ Θ, α ≤ P.real {ω | θ₀ ∈ C (G_z θ₀ (U_rv ω))}

/-- Equivalence characterization of `IsLevelAlphaConfidenceSet`. -/
@[simp, grind =]
lemma isLevelAlphaConfidenceSet_iff [MeasurableSpace Ω] {P : Measure Ω} {Θ : Set Param}
    {G_z : Param → U → Z} {U_rv : Ω → U} {α : ℝ} {C : Z → Set Param} :
    IsLevelAlphaConfidenceSet P Θ G_z U_rv α C ↔
      (∀ z, C z ⊆ Θ) ∧ ∀ θ₀ ∈ Θ, α ≤ P.real {ω | θ₀ ∈ C (G_z θ₀ (U_rv ω))} := Iff.rfl

/-- Bridge between `IsLevelAlphaConfidenceSet` and `ProbabilityTheory.IsConfidenceRegion` under
`θ ↦ P.map (G_z θ ∘ U_rv)`. -/
theorem isLevelAlphaConfidenceSet_iff_isConfidenceRegion [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) {Θ : Set Param} {G_z : Param → U → Z} {U_rv : Ω → U} {α : ℝ}
    {C : Z → Set Param} (hG : ∀ θ ∈ Θ, AEMeasurable (G_z θ ∘ U_rv) P)
    (hC : ∀ θ ∈ Θ, MeasurableSet {z : Z | θ ∈ C z}) :
    IsLevelAlphaConfidenceSet P Θ G_z U_rv α C ↔
      IsConfidenceRegion (fun θ ↦ P.map (G_z θ ∘ U_rv)) Θ C (1 - α) := by
  rw [isLevelAlphaConfidenceSet_iff, isConfidenceRegion_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun θ hθ ↦ ?_
  rw [sub_sub_cancel, map_measureReal_apply_of_aemeasurable (hG θ hθ) (hC θ hθ)]; rfl

/-- Uniformly most accurate (UMA) level-`α` confidence set on `Θ` under `(P, G_z, U_rv)`. -/
def IsUMAConfidenceSet [MeasurableSpace Ω] (P : Measure Ω) (Θ : Set Param)
    (G_z : Param → U → Z) (U_rv : Ω → U) (α : ℝ) (C : Z → Set Param) : Prop :=
  IsLevelAlphaConfidenceSet P Θ G_z U_rv α C ∧
    ∀ C', IsLevelAlphaConfidenceSet P Θ G_z U_rv α C' → ∀ θ₀ ∈ Θ, ∀ θ' ∈ Θ, θ' ≠ θ₀ →
      P.real {ω | θ' ∈ C (G_z θ₀ (U_rv ω))} ≤ P.real {ω | θ' ∈ C' (G_z θ₀ (U_rv ω))}

/-- Level-`α` confidence set on `Θ` with false-coverage probability at most `α` for `θ' ≠ θ₀`. -/
def IsUnbiasedConfidenceSet [MeasurableSpace Ω] (P : Measure Ω) (Θ : Set Param)
    (G_z : Param → U → Z) (U_rv : Ω → U) (α : ℝ) (C : Z → Set Param) : Prop :=
  IsLevelAlphaConfidenceSet P Θ G_z U_rv α C ∧
    ∀ θ₀ ∈ Θ, ∀ θ' ∈ Θ, θ' ≠ θ₀ → P.real {ω | θ' ∈ C (G_z θ₀ (U_rv ω))} ≤ α

/-- Uniformly most accurate unbiased level-`α` confidence set on `Θ` under `(P, G_z, U_rv)`. -/
def IsUMAUnbiasedConfidenceSet [MeasurableSpace Ω] (P : Measure Ω) (Θ : Set Param)
    (G_z : Param → U → Z) (U_rv : Ω → U) (α : ℝ) (C : Z → Set Param) : Prop :=
  IsUnbiasedConfidenceSet P Θ G_z U_rv α C ∧
    ∀ C', IsUnbiasedConfidenceSet P Θ G_z U_rv α C' → ∀ θ₀ ∈ Θ, ∀ θ' ∈ Θ, θ' ≠ θ₀ →
      P.real {ω | θ' ∈ C (G_z θ₀ (U_rv ω))} ≤ P.real {ω | θ' ∈ C' (G_z θ₀ (U_rv ω))}

/-- Sampling-measure formulation of a uniformly most accurate `(1 - γ)`-confidence region on `Θ`. -/
def IsUMAConfidenceRegion [MeasurableSpace Z] (P_Z : Param → Measure Z) (Θ : Set Param)
    (C : Z → Set Param) (γ : ℝ) : Prop :=
  IsConfidenceRegion P_Z Θ C γ ∧ ∀ C', IsConfidenceRegion P_Z Θ C' γ →
    ∀ θ₀ ∈ Θ, ∀ θ' ∈ Θ, θ' ≠ θ₀ → (P_Z θ₀).real {z | θ' ∈ C z} ≤ (P_Z θ₀).real {z | θ' ∈ C' z}

/-- Lehmann–Romano duality: point-null `ProbabilityTheory.IsUMPTest` optimality at size `1 - α`
implies `IsUMAConfidenceRegion` for `classicalTestConfidenceSet Θ T_tilde B`. -/
theorem isUMAConfidenceRegion_classicalTestConfidenceSet_of_isUMPTest [MeasurableSpace Z]
    {P_Z : Param → Measure Z} [∀ θ, IsProbabilityMeasure (P_Z θ)]
    {Θ : Set Param} {T_tilde : Z → Param → T_space} {B : Param → Set T_space} {α : ℝ}
    (hA : ∀ θ ∈ Θ, MeasurableSet {z : Z | T_tilde z θ ∈ B θ})
    (hUMP : ∀ θ' ∈ Θ, IsUMPTest P_Z {θ'} (Θ \ {θ'}) (1 - α)
      (({z : Z | T_tilde z θ' ∈ B θ'})ᶜ.indicator 1)) :
    IsUMAConfidenceRegion P_Z Θ (classicalTestConfidenceSet Θ T_tilde B) (1 - α) := by
  have hCR : IsConfidenceRegion P_Z Θ (classicalTestConfidenceSet Θ T_tilde B) (1 - α) := by
    rw [funext (classicalTestConfidenceSet_def Θ T_tilde B),
      isConfidenceRegion_dualConfidenceRegion_iff hA]
    exact fun θ hθ ↦ (isUMPTest_iff.mp (hUMP θ hθ)).2.1 θ (mem_singleton θ)
  refine ⟨hCR, fun C' hC' θ₀ hθ₀ θ' hθ' hne ↦ ?_⟩
  let S : Set Z := {z : Z | θ' ∈ C' z}
  let M : Set Z := toMeasurable (P_Z θ₀) S
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable (P_Z θ₀) S
  have hsizeM : ∀ θ ∈ ({θ'} : Set Param), testPower (Mᶜ.indicator 1) (P_Z θ) ≤ 1 - α := by
    intro θ hθ_eq
    rw [mem_singleton_iff.mp hθ_eq, testPower_indicator_one hM_meas.compl,
      probReal_compl_eq_one_sub hM_meas]
    have := (hC'.measureReal_mem_ge hθ').trans (measureReal_mono (subset_toMeasurable (P_Z θ₀) S))
    linarith
  have hpow := (isUMPTest_iff.mp (hUMP θ' hθ')).2.2 (Mᶜ.indicator 1)
    (isRandomizedTest_indicator_one hM_meas.compl) hsizeM θ₀ ⟨hθ₀, hne.symm⟩
  rw [testPower_indicator_one hM_meas.compl, probReal_compl_eq_one_sub hM_meas,
    testPower_indicator_one (hA θ' hθ').compl, probReal_compl_eq_one_sub (hA θ' hθ')] at hpow
  have hM_eq : (P_Z θ₀).real M = (P_Z θ₀).real S := by simp [Measure.real, M, measure_toMeasurable]
  have hA_eq : {z : Z | θ' ∈ classicalTestConfidenceSet Θ T_tilde B z} =
      {z : Z | T_tilde z θ' ∈ B θ'} := by ext z; simp [hθ']
  rw [hA_eq]; linarith

/-- Lehmann–Romano false-coverage bound on `(Ω, P)` from `ProbabilityTheory.IsUMPTest` under
`θ ↦ P.map (G_z θ ∘ U_rv)` against any measurable level-`α` confidence set. -/
theorem falseCoverage_classicalTestConfidenceSet_le_of_isUMPTest [MeasurableSpace Ω]
    [MeasurableSpace Z] (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Set Param}
    {G_z : Param → U → Z} {T_tilde : Z → Param → T_space} {B : Param → Set T_space}
    {U_rv : Ω → U} {α : ℝ} (hG : ∀ θ, Measurable (G_z θ ∘ U_rv))
    (hA : ∀ θ ∈ Θ, MeasurableSet {z : Z | T_tilde z θ ∈ B θ})
    (hUMP : ∀ θ' ∈ Θ, IsUMPTest (fun θ ↦ P.map (G_z θ ∘ U_rv)) {θ'} (Θ \ {θ'}) (1 - α)
      (({z : Z | T_tilde z θ' ∈ B θ'})ᶜ.indicator 1))
    {C' : Z → Set Param} (hC'_meas : ∀ θ ∈ Θ, MeasurableSet {z : Z | θ ∈ C' z})
    (hC' : IsLevelAlphaConfidenceSet P Θ G_z U_rv α C')
    {θ₀ θ' : Param} (hθ₀ : θ₀ ∈ Θ) (hθ' : θ' ∈ Θ) (hne : θ' ≠ θ₀) :
    P.real {ω | θ' ∈ classicalTestConfidenceSet Θ T_tilde B (G_z θ₀ (U_rv ω))} ≤
      P.real {ω | θ' ∈ C' (G_z θ₀ (U_rv ω))} := by
  let P_Z : Param → Measure Z := fun θ ↦ P.map (G_z θ ∘ U_rv)
  have _ : ∀ θ, IsProbabilityMeasure (P_Z θ) := fun θ ↦
    (Measure.isProbabilityMeasure_map_iff (hG θ).aemeasurable).mpr inferInstance
  have hUMA := isUMAConfidenceRegion_classicalTestConfidenceSet_of_isUMPTest (P_Z := P_Z) hA hUMP
  have hC'_reg := (isLevelAlphaConfidenceSet_iff_isConfidenceRegion P
    (fun θ _ ↦ (hG θ).aemeasurable) hC'_meas).mp hC'
  have hA_meas : MeasurableSet {z : Z | θ' ∈ classicalTestConfidenceSet Θ T_tilde B z} := by
    convert hA θ' hθ' using 1; ext z; simp [hθ']
  have hle := hUMA.2 C' hC'_reg θ₀ hθ₀ θ' hθ' hne
  rwa [map_measureReal_apply (hG θ₀) hA_meas, map_measureReal_apply (hG θ₀) (hC'_meas θ' hθ')]
    at hle

private lemma isLevelAlpha_repro_of_classical [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z}
    {T_tilde : Z → Param → T_space} {B : Param → Set T_space} {U_rv : Ω → U} {α : ℝ}
    (hU : ∀ᵐ ω ∂P, U_rv ω ∈ U_set)
    (hcl : IsLevelAlphaConfidenceSet P Θ G_z U_rv α (classicalTestConfidenceSet Θ T_tilde B)) :
    IsLevelAlphaConfidenceSet P Θ G_z U_rv α
      (reproConfidenceSet Θ U_set G_z (testStatNuclearMap G_z T_tilde) B) := by
  refine ⟨reproConfidenceSet_subset Θ U_set G_z _ B, fun θ₀ hθ₀ ↦ ?_⟩
  have hcov := hcl.2 θ₀ hθ₀
  have heq : {ω | θ₀ ∈ classicalTestConfidenceSet Θ T_tilde B (G_z θ₀ (U_rv ω))} =
      {ω | testStatNuclearMap G_z T_tilde (U_rv ω) θ₀ ∈ B θ₀} := by ext ω; simp [hθ₀]
  rw [heq] at hcov
  exact measureReal_mem_reproConfidenceSet_ge_ae P hθ₀ (hU.mono fun _ hu ↦ ⟨hu, rfl⟩) hcov

/-- Level-`α` UMA optimality transfer from `classicalTestConfidenceSet` to `reproConfidenceSet`. -/
theorem corollary2a_isUMAConfidenceSet_reproConfidenceSet [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z}
    {T_tilde : Z → Param → T_space} {B : Param → Set T_space} {U_rv : Ω → U} {α : ℝ}
    (hU : ∀ᵐ ω ∂P, U_rv ω ∈ U_set)
    (hUMA : IsUMAConfidenceSet P Θ G_z U_rv α (classicalTestConfidenceSet Θ T_tilde B)) :
    IsUMAConfidenceSet P Θ G_z U_rv α
      (reproConfidenceSet Θ U_set G_z (testStatNuclearMap G_z T_tilde) B) := by
  refine ⟨isLevelAlpha_repro_of_classical P hU hUMA.1, fun C' hC' θ₀ hθ₀ θ' hθ' hne ↦ ?_⟩
  have hmono : P.real {ω | θ' ∈ reproConfidenceSet Θ U_set G_z
        (testStatNuclearMap G_z T_tilde) B (G_z θ₀ (U_rv ω))} ≤
      P.real {ω | θ' ∈ classicalTestConfidenceSet Θ T_tilde B (G_z θ₀ (U_rv ω))} :=
    measureReal_mono fun _ hω ↦
      reproConfidenceSet_testStatNuclearMap_subset Θ U_set G_z T_tilde B _ hω
  exact hmono.trans (hUMA.2 C' hC' θ₀ hθ₀ θ' hθ' hne)

/-- Level-`α` UMA unbiased optimality transfer to `reproConfidenceSet`. -/
theorem corollary2b_isUMAUnbiasedConfidenceSet_reproConfidenceSet [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Θ : Set Param} {U_set : Set U}
    {G_z : Param → U → Z} {T_tilde : Z → Param → T_space} {B : Param → Set T_space}
    {U_rv : Ω → U} {α : ℝ} (hU : ∀ᵐ ω ∂P, U_rv ω ∈ U_set)
    (hUMAU : IsUMAUnbiasedConfidenceSet P Θ G_z U_rv α
      (classicalTestConfidenceSet Θ T_tilde B)) :
    IsUMAUnbiasedConfidenceSet P Θ G_z U_rv α
      (reproConfidenceSet Θ U_set G_z (testStatNuclearMap G_z T_tilde) B) := by
  have hmono : ∀ θ₀ θ' : Param, P.real {ω | θ' ∈ reproConfidenceSet Θ U_set G_z
        (testStatNuclearMap G_z T_tilde) B (G_z θ₀ (U_rv ω))} ≤
      P.real {ω | θ' ∈ classicalTestConfidenceSet Θ T_tilde B (G_z θ₀ (U_rv ω))} :=
    fun _ _ ↦ measureReal_mono fun _ hω ↦
      reproConfidenceSet_testStatNuclearMap_subset Θ U_set G_z T_tilde B _ hω
  refine ⟨⟨isLevelAlpha_repro_of_classical P hU hUMAU.1.1,
    fun θ₀ hθ₀ θ' hθ' hne ↦ (hmono θ₀ θ').trans (hUMAU.1.2 θ₀ hθ₀ θ' hθ' hne)⟩,
    fun C' hC' θ₀ hθ₀ θ' hθ' hne ↦ (hmono θ₀ θ').trans (hUMAU.2 C' hC' θ₀ hθ₀ θ' hθ' hne)⟩

end UMAConfidenceSets

/-! ### Section 3.1, Pivots & Example 4(a): Exact/approximate pivots and LRT `χ²` inference -/

section PivotsAndLRT
variable {Ω Param U Z T_space : Type*}

/-- Exact coverage of a repro confidence set built from a pivot `T_tilde` with law `μ_piv`. -/
theorem pivotReproConfidenceSet_coverage [MeasurableSpace Ω] [MeasurableSpace T_space]
    (P : Measure Ω) [IsFiniteMeasure P] {Θ : Set Param} {U_set : Set U}
    {G_z : Param → U → Z} {T_tilde : Z → Param → T_space} {μ_piv : Measure T_space}
    {B_α : Set T_space} (hB_meas : MeasurableSet B_α)
    {U_rv : Ω → U} {Z_rv : Ω → Z} {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hmodel : ∀ᵐ ω ∂P, U_rv ω ∈ U_set ∧ Z_rv ω = G_z θ₀ (U_rv ω))
    (hpiv : HasLaw (fun ω ↦ T_tilde (G_z θ₀ (U_rv ω)) θ₀) μ_piv P) {α : ℝ}
    (hB_piv : α ≤ μ_piv.real B_α) :
    α ≤ P.real {ω | θ₀ ∈ reproConfidenceSet Θ U_set G_z
      (testStatNuclearMap G_z T_tilde) (fun _ ↦ B_α) (Z_rv ω)} := by
  have hprob : P.real {ω | testStatNuclearMap G_z T_tilde (U_rv ω) θ₀ ∈ B_α} = μ_piv.real B_α := by
    change P.real ((fun ω ↦ T_tilde (G_z θ₀ (U_rv ω)) θ₀) ⁻¹' B_α) = μ_piv.real B_α
    rw [← map_measureReal_apply_of_aemeasurable hpiv.aemeasurable hB_meas, hpiv.map_eq]
  exact measureReal_mem_reproConfidenceSet_ge_ae P hθ₀ hmodel (hprob ▸ hB_piv)

/-- Approximate `1 + o(δ')` coverage of a repro confidence set from an approximate pivot. -/
theorem approxPivotReproConfidenceSet_coverage {ι : Type*} {Ω_i U_i Z_i : ι → Type*}
    [∀ i, MeasurableSpace (Ω_i i)] [MeasurableSpace T_space]
    (P : ∀ i, Measure (Ω_i i)) [∀ i, IsFiniteMeasure (P i)] {l : Filter ι} {δ' : ι → ℝ}
    {Θ : Set Param} {U_set : ∀ i, Set (U_i i)} {G_z : ∀ i, Param → U_i i → Z_i i}
    {T_tilde : ∀ i, Z_i i → Param → T_space} {μ_piv : Measure T_space} {B_α : Set T_space}
    {U_rv : ∀ i, Ω_i i → U_i i} {Z_rv : ∀ i, Ω_i i → Z_i i} {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hmodel : ∀ᶠ i in l, ∀ᵐ ω ∂P i, U_rv i ω ∈ U_set i ∧ Z_rv i ω = G_z i θ₀ (U_rv i ω))
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hB_piv : α ≤ μ_piv.real B_α)
    (hpiv : ∃ r : ι → ℝ, r =o[l] δ' ∧ ∀ᶠ i in l,
      (P i).real {ω | T_tilde i (G_z i θ₀ (U_rv i ω)) θ₀ ∈ B_α} = μ_piv.real B_α * (1 + r i)) :
    ∃ r : ι → ℝ, r =o[l] δ' ∧ ∀ᶠ i in l, α * (1 + r i) ≤ (P i).real {ω |
      θ₀ ∈ reproConfidenceSet Θ (U_set i) (G_z i)
        (testStatNuclearMap (G_z i) (T_tilde i)) (fun _ ↦ B_α) (Z_rv i ω)} := by
  obtain ⟨r, hr, hpiv_eq⟩ := hpiv
  refine theorem1_approx_coverage P hθ₀ hmodel ⟨r, hr, hpiv_eq.mono fun i hi ↦ ?_⟩
  change α * (1 + r i) ≤ (P i).real {ω | T_tilde i (G_z i θ₀ (U_rv i ω)) θ₀ ∈ B_α}
  have hP_nonneg : 0 ≤ (P i).real {ω | T_tilde i (G_z i θ₀ (U_rv i ω)) θ₀ ∈ B_α} :=
    measureReal_nonneg
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ_piv) (s := B_α)) with h0 | hpos
  · rw [le_antisymm (hB_piv.trans_eq h0.symm) hα_nonneg, zero_mul]; exact hP_nonneg
  · exact (mul_le_mul_of_nonneg_right hB_piv
      (nonneg_of_mul_nonneg_right (hi ▸ hP_nonneg) hpos)).trans_eq hi.symm

/-- Log-likelihood-ratio statistic `-2 * log (L θ z / sSup ((fun θ' ↦ L θ' z) '' Θ))`. -/
noncomputable def lrtStatistic (Θ : Set Param) (L : Param → Z → ℝ) (z : Z) (θ : Param) : ℝ :=
  -2 * Real.log (L θ z / sSup ((fun θ' ↦ L θ' z) '' Θ))

/-- Classical Wilks `χ²_p` confidence set `{θ ∈ Θ | lrtStatistic Θ L z_obs θ ≤ q_{χ²_p}(α)}`. -/
noncomputable def classicalLRTChiSqConfidenceSet (Θ : Set Param) (L : Param → Z → ℝ)
    (p α : ℝ) (z_obs : Z) : Set Param :=
  classicalTestConfidenceSet Θ (lrtStatistic Θ L)
    (fun _ ↦ Iic ((TauCeti.Probability.chiSquaredMeasure p).quantile α)) z_obs

/-- Repro confidence set induced by `lrtStatistic` and the `α`-quantile of `chiSquaredMeasure p`. -/
noncomputable def reproLRTChiSqConfidenceSet (Θ : Set Param) (U_set : Set U)
    (G_z : Param → U → Z) (L : Param → Z → ℝ) (p α : ℝ) (z_obs : Z) : Set Param :=
  reproConfidenceSet Θ U_set G_z (testStatNuclearMap G_z (lrtStatistic Θ L))
    (fun _ ↦ Iic ((TauCeti.Probability.chiSquaredMeasure p).quantile α)) z_obs

/-- Inclusion `reproLRTChiSqConfidenceSet ⊆ classicalLRTChiSqConfidenceSet`. -/
theorem reproLRTChiSqConfidenceSet_subset_classical (Θ : Set Param) (U_set : Set U)
    (G_z : Param → U → Z) (L : Param → Z → ℝ) (p α : ℝ) (z_obs : Z) :
    reproLRTChiSqConfidenceSet Θ U_set G_z L p α z_obs ⊆
      classicalLRTChiSqConfidenceSet Θ L p α z_obs :=
  reproConfidenceSet_testStatNuclearMap_subset Θ U_set G_z (lrtStatistic Θ L) _ z_obs

/-- Cumulative mass `(chiSquaredMeasure p).real (Iic ((chiSquaredMeasure p).quantile α)) = α`
for `0 < p` and `α ∈ (0, 1)`. -/
theorem chiSquaredMeasure_real_Iic_quantile_eq {p α : ℝ} (hp : 0 < p) (hα : α ∈ Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.chiSquaredMeasure p).real
        (Iic ((TauCeti.Probability.chiSquaredMeasure p).quantile α)) = α := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hp.le
  let _ := TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hp
  rw [← cdf_eq_real]; exact Measure.cdf_quantile_of_noAtoms _ hα.1 hα.2

/-- Asymptotic `α * (1 + o(δ'))` coverage of `reproLRTChiSqConfidenceSet` (`0 ≤ p`). -/
theorem reproLRTChiSqConfidenceSet_approx_coverage {ι : Type*} {Ω_i U_i Z_i : ι → Type*}
    [∀ i, MeasurableSpace (Ω_i i)] (P : ∀ i, Measure (Ω_i i)) [∀ i, IsFiniteMeasure (P i)]
    {l : Filter ι} {δ' : ι → ℝ} {Θ : Set Param} {U_set : ∀ i, Set (U_i i)}
    {G_z : ∀ i, Param → U_i i → Z_i i} {L : ∀ i, Param → Z_i i → ℝ}
    {U_rv : ∀ i, Ω_i i → U_i i} {Z_rv : ∀ i, Ω_i i → Z_i i} {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    {p α : ℝ} (hp : 0 ≤ p) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hmodel : ∀ᶠ i in l, ∀ᵐ ω ∂P i, U_rv i ω ∈ U_set i ∧ Z_rv i ω = G_z i θ₀ (U_rv i ω))
    (hwilks : ∃ r : ι → ℝ, r =o[l] δ' ∧ ∀ᶠ i in l,
      (P i).real {ω | lrtStatistic Θ (L i) (G_z i θ₀ (U_rv i ω)) θ₀ ≤
          (TauCeti.Probability.chiSquaredMeasure p).quantile α} =
        (TauCeti.Probability.chiSquaredMeasure p).real
          (Iic ((TauCeti.Probability.chiSquaredMeasure p).quantile α)) * (1 + r i)) :
    ∃ r : ι → ℝ, r =o[l] δ' ∧ ∀ᶠ i in l, α * (1 + r i) ≤ (P i).real
      {ω | θ₀ ∈ reproLRTChiSqConfidenceSet Θ (U_set i) (G_z i) (L i) p α (Z_rv i ω)} := by
  let μ := TauCeti.Probability.chiSquaredMeasure p
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hp
  have hq : α ≤ μ.real (Iic (μ.quantile α)) := by rw [← cdf_eq_real]; exact μ.le_cdf_quantile hα.2
  exact approxPivotReproConfidenceSet_coverage P hθ₀ hmodel hα.1.le hq hwilks

end PivotsAndLRT

/-! ### Section 3.1, Example 4(b): Extreme order statistics on `Uniform(-1, 1)^n` -/

section ExtremeOrderStatistics

/-- Vector nuclear mapping `(u_{(1)}, u_{(n)})` returning the extreme order statistics of `u`. -/
noncomputable def extremeOrderStatMap {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (_θ : ℝ) : ℝ × ℝ :=
  (TauCeti.orderStatistic ⟨0, hn⟩ u, TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ u)

private lemma orderStatistic_zero_le_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    TauCeti.orderStatistic ⟨0, hn⟩ x ≤ x i := by
  rw [TauCeti.orderStatistic_le_iff, Finset.card_pos]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

private lemma apply_le_orderStatistic_sub_one {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    x i ≤ TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlast : (⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hlast, TauCeti.orderStatistic_last]; exact Finset.le_sup' x (Finset.mem_univ i)

private lemma lt_orderStatistic_zero_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) :
    a < TauCeti.orderStatistic ⟨0, hn⟩ x ↔ ∀ i, a < x i :=
  ⟨fun ha i ↦ ha.trans_le (orderStatistic_zero_le_apply hn x i),
    fun hall ↦ by rw [TauCeti.orderStatistic_def]; exact hall _⟩

private lemma le_orderStatistic_zero_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (a : ℝ) :
    a ≤ TauCeti.orderStatistic ⟨0, hn⟩ x ↔ ∀ i, a ≤ x i :=
  ⟨fun ha i ↦ ha.trans (orderStatistic_zero_le_apply hn x i),
    fun hall ↦ by rw [TauCeti.orderStatistic_def]; exact hall _⟩

private lemma orderStatistic_sub_one_lt_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (b : ℝ) :
    TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x < b ↔ ∀ i, x i < b :=
  ⟨fun hb i ↦ (apply_le_orderStatistic_sub_one hn x i).trans_lt hb,
    fun hall ↦ by rw [TauCeti.orderStatistic_def]; exact hall _⟩

private lemma orderStatistic_sub_one_le_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (b : ℝ) :
    TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x ≤ b ↔ ∀ i, x i ≤ b :=
  ⟨fun hb i ↦ (apply_le_orderStatistic_sub_one hn x i).trans hb,
    fun hall ↦ by rw [TauCeti.orderStatistic_def]; exact hall _⟩

/-- Open-interval reduction `(max(y_{(1)} + c, y_{(n)} - 1), min(y_{(n)} - c, y_{(1)} + 1))` of the
repro confidence set on `Uniform(-1, 1)^n` with `extremeOrderStatMap` and `(-1, -c) × (c, 1)`. -/
theorem reproConfidenceSet_extremeOrderStatMap_eq {n : ℕ} (hn : 0 < n) (c : ℝ)
    (y_obs : Fin n → ℝ) :
    reproConfidenceSet univ {u : Fin n → ℝ | ∀ i, u i ∈ Ioo (-1 : ℝ) 1}
        (uniformLocationGen n) (extremeOrderStatMap hn)
        (fun _ ↦ Ioo (-1 : ℝ) (-c) ×ˢ Ioo c 1) y_obs =
      Ioo (max (TauCeti.orderStatistic ⟨0, hn⟩ y_obs + c)
            (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ y_obs - 1))
        (min (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ y_obs - c)
          (TauCeti.orderStatistic ⟨0, hn⟩ y_obs + 1)) := by
  have hshift : ∀ (θ : ℝ) (k : Fin n),
      TauCeti.orderStatistic k (fun i ↦ y_obs i - θ) = TauCeti.orderStatistic k y_obs - θ :=
    fun θ k ↦ TauCeti.orderStatistic_comp_of_monotone (fun x : ℝ ↦ x - θ)
      (fun _ _ hab ↦ sub_le_sub_right hab θ) k y_obs
  ext θ; simp only [mem_reproConfidenceSet_iff, mem_univ, true_and, mem_ofPred_eq,
    extremeOrderStatMap, mem_prod, mem_Ioo, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨u, -, hy, ⟨h0l, h0r⟩, ⟨hnl, hnr⟩⟩
    have hu_eq : u = fun i ↦ y_obs i - θ := by
      ext i; have hi := congrFun hy i; dsimp [uniformLocationGen] at hi; linarith
    rw [hu_eq, hshift θ ⟨0, hn⟩] at h0l h0r
    rw [hu_eq, hshift θ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩] at hnl hnr
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hc1, hn1⟩, ⟨hcn, h10⟩⟩
    refine ⟨fun i ↦ y_obs i - θ, fun i ↦ ?_, by ext i; simp [uniformLocationGen], ?_⟩
    · have hmin : -1 < TauCeti.orderStatistic ⟨0, hn⟩ (fun j ↦ y_obs j - θ) := by
        rw [hshift θ ⟨0, hn⟩]; linarith
      have hmax : TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          (fun j ↦ y_obs j - θ) < 1 := by
        rw [hshift θ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]; linarith
      exact ⟨(lt_orderStatistic_zero_iff hn _ (-1)).mp hmin i,
        (orderStatistic_sub_one_lt_iff hn _ 1).mp hmax i⟩
    · rw [hshift θ ⟨0, hn⟩, hshift θ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma pi_uniformMeasure_neg_one_one_real_box {n : ℕ} {s : Set ℝ} {len : ℝ} (hlen : 0 ≤ len)
    (hvol : volume (s ∩ Ioc (-1 : ℝ) 1) = ENNReal.ofReal len) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1).real
        (univ.pi fun _ : Fin n ↦ s) = (len / 2) ^ n := by
  have hμs : TauCeti.Probability.uniformMeasure (-1) 1 s = ENNReal.ofReal (len / 2) := by
    rw [TauCeti.Probability.uniformMeasure_apply, hvol]; norm_num [sub_neg_eq_add]
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.div_eq_inv_mul, ENNReal.ofReal_ofNat]
  rw [Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hμs,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (div_nonneg hlen two_pos.le)]

/-- Exact probability under `Uniform(-1, 1)^n` that `(U_{(1)}, U_{(n)}) ∈ (-1, -c) × (c, 1)` for
`0 < n` and `c ∈ (0, 1)`: `1 - ((c + 1) ^ n - 2 ^ (n - 1) * c ^ n) / 2 ^ (n - 1)`. -/
theorem measureReal_extremeOrderStat_mem_box_eq {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1).real
        {u | TauCeti.orderStatistic ⟨0, hn⟩ u ∈ Ioo (-1) (-c) ∧
          TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ u ∈ Ioo c 1} =
      1 - ((c + 1) ^ n - 2 ^ (n - 1) * c ^ n) / 2 ^ (n - 1) := by
  let μ := TauCeti.Probability.uniformMeasure (-1) 1
  let P_pi := Measure.pi fun _ : Fin n ↦ μ
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  let U_box : Set (Fin n → ℝ) := univ.pi fun _ : Fin n ↦ Ioo (-1 : ℝ) 1
  let E : Set (Fin n → ℝ) := {u | TauCeti.orderStatistic ⟨0, hn⟩ u ∈ Ioo (-1) (-c) ∧
    TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ u ∈ Ioo c 1}
  let A : Set (Fin n → ℝ) := univ.pi fun _ : Fin n ↦ Ico (-c) 1
  let B : Set (Fin n → ℝ) := univ.pi fun _ : Fin n ↦ Ioc (-1 : ℝ) c
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hE_eq : E = U_box \ (A ∪ B) := by
    ext u
    have hk0_lt : TauCeti.orderStatistic ⟨0, hn⟩ u < -c ↔ ¬ ∀ i, -c ≤ u i := by
      rw [← not_le, le_orderStatistic_zero_iff hn]
    have hkn_gt : c < TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ u ↔
        ¬ ∀ i, u i ≤ c := by rw [← not_le, orderStatistic_sub_one_le_iff hn]
    simp only [E, U_box, A, B, Set.mem_sdiff, mem_union, mem_ofPred_eq, mem_Ioo, mem_univ_pi,
      mem_Ico, mem_Ioc, lt_orderStatistic_zero_iff hn, orderStatistic_sub_one_lt_iff hn,
      hk0_lt, hkn_gt]
    exact ⟨fun ⟨⟨h1, hnA⟩, ⟨hnB, h2⟩⟩ ↦ ⟨fun i ↦ ⟨h1 i, h2 i⟩,
        fun hAB ↦ hAB.elim (fun hA ↦ hnA fun i ↦ (hA i).1) (fun hB ↦ hnB fun i ↦ (hB i).2)⟩,
      fun ⟨hu, hnAB⟩ ↦ ⟨⟨fun i ↦ (hu i).1, fun hge ↦ hnAB (Or.inl fun i ↦ ⟨hge i, (hu i).2⟩)⟩,
        ⟨fun hle ↦ hnAB (Or.inr fun i ↦ ⟨(hu i).1, hle i⟩), fun i ↦ (hu i).2⟩⟩⟩
  have hAB_sub : A ∪ B ⊆ U_box := by
    rintro u (huA | huB) i -
    · exact ⟨by linarith [(huA i trivial).1, hc.2], (huA i trivial).2⟩
    · exact ⟨(huB i trivial).1, (huB i trivial).2.trans_lt hc.2⟩
  have hU_prob : P_pi.real U_box = 1 := by
    rw [pi_uniformMeasure_neg_one_one_real_box (len := 2) (by norm_num)
      (by rw [inter_eq_left.mpr Ioo_subset_Ioc_self, Real.volume_Ioo]; norm_num)]; norm_num
  have hA_prob : P_pi.real A = ((c + 1) / 2) ^ n := by
    have hsub : Ico (-c) 1 ⊆ Ioc (-1 : ℝ) 1 := fun _ hx ↦ ⟨by linarith [hx.1, hc.2], hx.2.le⟩
    exact pi_uniformMeasure_neg_one_one_real_box (by linarith [hc.1])
      (by rw [inter_eq_left.mpr hsub, Real.volume_Ico]; ring_nf)
  have hB_prob : P_pi.real B = ((c + 1) / 2) ^ n :=
    pi_uniformMeasure_neg_one_one_real_box (by linarith [hc.1])
      (by rw [inter_eq_left.mpr (Ioc_subset_Ioc_right hc.2.le), Real.volume_Ioc]; ring_nf)
  have hAB_inter_prob : P_pi.real (A ∩ B) = c ^ n := by
    have hAB_eq : A ∩ B = univ.pi fun _ : Fin n ↦ Icc (-c) c := by
      ext u; simp only [A, B, mem_inter_iff, mem_univ_pi, mem_Ico, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨(h1 i).1, (h2 i).2⟩, fun h ↦
        ⟨fun i ↦ ⟨(h i).1, (h i).2.trans_lt hc.2⟩,
          fun i ↦ ⟨by linarith [(h i).1, hc.2], (h i).2⟩⟩⟩
    have hsub : Icc (-c) c ⊆ Ioc (-1 : ℝ) 1 := fun _ hx ↦
      ⟨by linarith [hx.1, hc.2], hx.2.trans hc.2.le⟩
    rw [hAB_eq, pi_uniformMeasure_neg_one_one_real_box (len := 2 * c) (by linarith [hc.1])
      (by rw [inter_eq_left.mpr hsub, Real.volume_Icc]; ring_nf)]; congr 1; ring
  have hAB_union : P_pi.real (A ∪ B) = P_pi.real A + P_pi.real B - P_pi.real (A ∩ B) := by
    have hu1 : P_pi.real (A ∪ B) = P_pi.real A + P_pi.real (B \ A) := by
      rw [← union_sdiff_self, measureReal_union disjoint_sdiff_self_right (hB_meas.diff hA_meas)]
    have h2 : B = (A ∩ B) ∪ (B \ A) := by
      ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    have hu2 : P_pi.real B = P_pi.real (A ∩ B) + P_pi.real (B \ A) := by
      nth_rw 1 [h2]; exact measureReal_union
        (disjoint_of_subset_left inter_subset_left disjoint_sdiff_self_right) (hB_meas.diff hA_meas)
    linarith
  have hadd : P_pi.real U_box = P_pi.real E + P_pi.real (A ∪ B) := by
    have hu : U_box = E ∪ (A ∪ B) := by rw [hE_eq, sdiff_union_of_subset hAB_sub]
    have hdisj : Disjoint E (A ∪ B) := by rw [hE_eq]; exact disjoint_sdiff_self_left
    rw [hu, measureReal_union hdisj (hA_meas.union hB_meas)]
  have hdiff : P_pi.real E = P_pi.real U_box - P_pi.real (A ∪ B) := by linarith
  change P_pi.real E = _; rw [hdiff, hU_prob, hAB_union, hA_prob, hB_prob, hAB_inter_prob]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]; rw [div_pow, pow_add, pow_one]
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  field_simp [h2m]; ring

/-- Equivalence between `P((U_{(1)}, U_{(n)}) ∈ (-1, -c) × (c, 1)) = α` and
`(c + 1) ^ n - 2 ^ (n - 1) * c ^ n = 2 ^ (n - 1) * (1 - α)` for `0 < n` and `c ∈ (0, 1)`. -/
theorem measureReal_extremeOrderStat_mem_box_eq_iff {n : ℕ} (hn : 0 < n) {c α : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1).real
        {u | TauCeti.orderStatistic ⟨0, hn⟩ u ∈ Ioo (-1) (-c) ∧
          TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ u ∈ Ioo c 1} = α ↔
      (c + 1) ^ n - 2 ^ (n - 1) * c ^ n = 2 ^ (n - 1) * (1 - α) := by
  rw [measureReal_extremeOrderStat_mem_box_eq hn hc]
  have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  exact ⟨fun h ↦ by field_simp [h2] at h; linarith, fun h ↦ by field_simp [h2]; linarith⟩

/-- Characteristic polynomial `(c + 1) ^ n - 2 ^ (n - 1) * c ^ n` for extreme order statistics. -/
def extremeOrderStatPoly (n : ℕ) (c : ℝ) : ℝ := (c + 1) ^ n - 2 ^ (n - 1) * c ^ n

private lemma extremeOrderStatPoly_zero {n : ℕ} (hn : 2 ≤ n) : extremeOrderStatPoly n 0 = 1 := by
  simp [extremeOrderStatPoly, zero_pow (by omega : n ≠ 0)]

private lemma extremeOrderStatPoly_one {n : ℕ} (hn : 2 ≤ n) :
    extremeOrderStatPoly n 1 = (2 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [extremeOrderStatPoly, Nat.add_sub_cancel, one_pow, mul_one]; norm_num [pow_succ]; ring

/-- Strict monotonicity of `extremeOrderStatPoly n` on `[0, 1]` for every `2 ≤ n`. -/
theorem strictMonoOn_extremeOrderStatPoly {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (extremeOrderStatPoly n) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  suffices ∀ k : ℕ, 2 ^ (k + 1) * (b ^ (k + 2) - a ^ (k + 2)) <
      (b + 1) ^ (k + 2) - (a + 1) ^ (k + 2) by
    have hm := this m; have hsub : m + 2 - 1 = m + 1 := by omega
    rw [extremeOrderStatPoly, extremeOrderStatPoly, hsub]; linarith
  intro k; induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one]
    have h0 : ((b + 1) ^ 2 - (a + 1) ^ 2) - 2 * (b ^ 2 - a ^ 2) = (b - a) * (2 - a - b) := by ring
    nlinarith [ha.1, hb.2, hab]
  | succ k ih =>
    have hdiff_nonneg : 0 ≤ 2 ^ (k + 1) * (b ^ (k + 2) - a ^ (k + 2)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ ha.1 hab.le (k + 2)))
    have hpair1 : 2 * b * (2 ^ (k + 1) * (b ^ (k + 2) - a ^ (k + 2))) <
        (b + 1) * ((b + 1) ^ (k + 2) - (a + 1) ^ (k + 2)) :=
      (mul_le_mul_of_nonneg_right (by linarith [hb.2]) hdiff_nonneg).trans_lt
        (mul_lt_mul_of_pos_left ih (by linarith [ha.1, hab]))
    have h2a_lt : (2 * a) ^ (k + 2) < (a + 1) ^ (k + 2) :=
      pow_lt_pow_left₀ (by linarith [hb.2, hab]) (by linarith [ha.1]) (by omega)
    have hpair2 : (b - a) * (2 ^ (k + 2) * a ^ (k + 2)) < (b - a) * (a + 1) ^ (k + 2) := by
      rw [← mul_pow]; exact mul_lt_mul_of_pos_left h2a_lt (sub_pos.mpr hab)
    have hid1 : (b + 1) ^ (k + 3) - (a + 1) ^ (k + 3) =
        (b + 1) * ((b + 1) ^ (k + 2) - (a + 1) ^ (k + 2)) + (b - a) * (a + 1) ^ (k + 2) := by ring
    have hid2 : 2 ^ (k + 2) * (b ^ (k + 3) - a ^ (k + 3)) =
        2 * b * (2 ^ (k + 1) * (b ^ (k + 2) - a ^ (k + 2))) +
          (b - a) * (2 ^ (k + 2) * a ^ (k + 2)) := by ring
    linarith

/-- Existence and uniqueness of `c ∈ (0, 1)` solving
`(c + 1) ^ n - 2 ^ (n - 1) * c ^ n = 2 ^ (n - 1) * (1 - α)` when `2 ≤ n` and
`α ∈ (0, 1 - 1 / 2 ^ (n - 1))`. -/
theorem existsUnique_extremeOrderStat_cutoff {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) (1 - 1 / (2 : ℝ) ^ (n - 1))) :
    ∃! c : ℝ, c ∈ Ioo (0 : ℝ) 1 ∧ (c + 1) ^ n - 2 ^ (n - 1) * c ^ n = 2 ^ (n - 1) * (1 - α) := by
  have hmono := strictMonoOn_extremeOrderStatPoly hn
  have hcont : ContinuousOn (extremeOrderStatPoly n) (Icc (0 : ℝ) 1) := by
    unfold extremeOrderStatPoly; fun_prop
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have htarget : (2 : ℝ) ^ (n - 1) * (1 - α) ∈
      Ioo (extremeOrderStatPoly n 0) (extremeOrderStatPoly n 1) := by
    rw [extremeOrderStatPoly_zero hn, extremeOrderStatPoly_one hn, mem_Ioo]
    have hgt1 := mul_lt_mul_of_pos_left (by linarith [hα.2] : 1 / (2 : ℝ) ^ (n - 1) < 1 - α) h2pos
    rw [mul_one_div_cancel h2pos.ne'] at hgt1; exact ⟨hgt1, by nlinarith [hα.1]⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) hcont htarget
  exact ⟨c, ⟨hc, hfc⟩, fun c' ⟨hc', hfc'⟩ ↦
    hmono.injOn (Ioo_subset_Icc_self hc') (Ioo_subset_Icc_self hc) (hfc'.trans hfc.symm)⟩

/-- Exact characterization of levels `α` admitting `c ∈ (0, 1)` with
`(c + 1) ^ n - 2 ^ (n - 1) * c ^ n = 2 ^ (n - 1) * (1 - α)` for `2 ≤ n`. -/
theorem exists_extremeOrderStat_cutoff_iff {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    (∃ c ∈ Ioo (0 : ℝ) 1, (c + 1) ^ n - 2 ^ (n - 1) * c ^ n = 2 ^ (n - 1) * (1 - α)) ↔
      α ∈ Ioo (0 : ℝ) (1 - 1 / (2 : ℝ) ^ (n - 1)) := by
  refine ⟨fun ⟨c, hc, heq⟩ ↦ ?_, fun hα ↦ ?_⟩
  · have hmono := strictMonoOn_extremeOrderStatPoly hn
    have hgt : 1 < (2 : ℝ) ^ (n - 1) * (1 - α) := by
      have := hmono (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hc) hc.1
      rwa [extremeOrderStatPoly_zero hn, extremeOrderStatPoly, heq] at this
    have hlt : (2 : ℝ) ^ (n - 1) * (1 - α) < (2 : ℝ) ^ (n - 1) := by
      have := hmono (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr zero_le_one) hc.2
      rwa [extremeOrderStatPoly_one hn, extremeOrderStatPoly, heq] at this
    have hdiv : 1 / (2 : ℝ) ^ (n - 1) < 1 - α := (div_lt_iff₀' (by positivity)).mpr hgt
    exact ⟨by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (n - 1) by positivity], by linarith⟩
  · obtain ⟨c, ⟨hc, heq⟩, -⟩ := existsUnique_extremeOrderStat_cutoff hn hα; exact ⟨c, hc, heq⟩

/-- Boundary witness at `α = 0.95`: no `c ∈ (0, 1)` exists for `n = 5`, while a unique one exists
for `n = 20`. -/
theorem extremeOrderStat_cutoff_n5_and_n20_95 :
    ¬ (∃ c ∈ Ioo (0 : ℝ) 1, (c + 1) ^ 5 - (2 : ℝ) ^ 4 * c ^ 5 = (2 : ℝ) ^ 4 * (1 - 95 / 100)) ∧
      ∃! c : ℝ, c ∈ Ioo (0 : ℝ) 1 ∧
        (c + 1) ^ 20 - (2 : ℝ) ^ 19 * c ^ 20 = (2 : ℝ) ^ 19 * (1 - 95 / 100) := by
  refine ⟨fun h ↦ ?_, existsUnique_extremeOrderStat_cutoff (n := 20) (by omega) (by norm_num)⟩
  have hmem := (exists_extremeOrderStat_cutoff_iff (n := 5) (by omega) (95 / 100)).mp h
  norm_num at hmem

/-- Exact coverage `≥ α` of the extreme order-statistic repro interval on `Uniform(-1, 1)^n`. -/
theorem measureReal_mem_extremeOrderStat_reproInterval_ge {n : ℕ} (hn : 0 < n) {c α : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (heq : (c + 1) ^ n - 2 ^ (n - 1) * c ^ n = 2 ^ (n - 1) * (1 - α))
    (θ₀ : ℝ) :
    α ≤ (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1).real {u | θ₀ ∈ Ioo
      (max (TauCeti.orderStatistic ⟨0, hn⟩ (uniformLocationGen n θ₀ u) + c)
        (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (uniformLocationGen n θ₀ u) - 1))
      (min (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          (uniformLocationGen n θ₀ u) - c)
        (TauCeti.orderStatistic ⟨0, hn⟩ (uniformLocationGen n θ₀ u) + 1))} := by
  let μ := TauCeti.Probability.uniformMeasure (-1) 1
  let P_pi := Measure.pi fun _ : Fin n ↦ μ
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hU_one : ∀ᵐ x ∂μ, x ∈ Ioo (-1 : ℝ) 1 := by
    rw [ae_iff, TauCeti.Probability.uniformMeasure_apply]
    have h1 : {x : ℝ | x ∉ Ioo (-1 : ℝ) 1} ∩ Ioc (-1 : ℝ) 1 = {1} := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ioc, mem_singleton_iff]
      exact ⟨fun ⟨hn1, h1, h2⟩ ↦ le_antisymm h2 (not_lt.mp fun hlt ↦ hn1 ⟨h1, hlt⟩),
        fun hx ↦ ⟨by simp [hx], by norm_num [hx]⟩⟩
    rw [h1, measure_singleton, mul_zero]
  have hU_ae : ∀ᵐ u ∂P_pi, u ∈ {v : Fin n → ℝ | ∀ i, v i ∈ Ioo (-1 : ℝ) 1} :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.tendsto_ae.eventually
        hU_one
  have hB : α ≤ P_pi.real {u | extremeOrderStatMap hn u θ₀ ∈ Ioo (-1 : ℝ) (-c) ×ˢ Ioo c 1} :=
    ((measureReal_extremeOrderStat_mem_box_eq_iff hn hc).mpr heq).symm.le
  simp_rw [← reproConfidenceSet_extremeOrderStatMap_eq hn c]
  exact measureReal_mem_reproConfidenceSet_ge_ae P_pi (mem_univ θ₀)
    (hU_ae.mono fun _ hu ↦ ⟨hu, rfl⟩) hB

end ExtremeOrderStatistics

end Papers.arxiv_2206_06421
