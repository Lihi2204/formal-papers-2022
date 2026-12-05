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

public import PaperLib.Statistics.InferentialModel.Calibration
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# General Repro Samples Inference Framework (`arXiv:2206.06421v1`, Section 2)

This module formalizes Section 2 and Appendix I-A of Min-ge Xie and Peng Wang,
*"Repro Samples Method for Finite- and Large-Sample Inferences"* (`arXiv:2206.06421v1`), under
standard Lean axioms:

- **Section 2.1, Eqs. (1)–(5)**: `basicReproConfidenceSet`, `reproConfidenceSet`, monotonicity, and
  `reproConfidenceSet_id_eq_basicReproConfidenceSet`.
- **Section 2.1, Theorem 1**: exact coverage `measureReal_mem_reproConfidenceSet_ge`,
  `theorem1_exact_coverage`, calibration `isConfidenceRegion_reproConfidenceSet`
  (`ProbabilityTheory.IsConfidenceRegion`), and `1 + o(δ')` coverage `theorem1_approx_coverage`.
- **Section 2.1, Corollary 1**: `reproMinLevel`, `reproPValue`, and size-`γ` control
  `corollary1_reproPValue_size_le`.
- **Section 2.3, Eqs. (6b)–(7) & Theorem 2**: `genReproConfidenceSet`, additive-group reduction
  `genReproConfidenceSet_sub_eq_reproConfidenceSet`, `theorem2_exact_coverage`, and
  `theorem2_approx_coverage`.
- **Section 2.1 Example 1 & Section 2.3 Example 2(A)**: `reproConfidenceSet_binomialGen_eq`,
  `IsShortestBinomialInterval`, finite-sample `Uniform(0, 1)^r` coverage, and nonparametric
  quantile reduction `genReproConfidenceSet_quantileEq_eq_Ico_orderStatistic` with exact coverage.
-/

@[expose] public section

namespace Papers.arxiv_2206_06421

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

section CoreReproFramework

variable {Ω Param U Z T_space E : Type*}

/-! ### Algorithmic data-generating models and repro confidence sets -/

/-- Basic repro confidence set `{θ ∈ Θ | ∃ u ∈ B_α, z_obs = G_z θ u}` for a Borel set `B_α`. -/
def basicReproConfidenceSet (Θ : Set Param) (B_α : Set U) (G_z : Param → U → Z)
    (z_obs : Z) : Set Param := {θ ∈ Θ | ∃ u ∈ B_α, z_obs = G_z θ u}

/-- Definitional unfolding of `basicReproConfidenceSet`. -/
lemma basicReproConfidenceSet_def (Θ : Set Param) (B_α : Set U) (G_z : Param → U → Z)
    (z_obs : Z) :
    basicReproConfidenceSet Θ B_α G_z z_obs = {θ ∈ Θ | ∃ u ∈ B_α, z_obs = G_z θ u} := rfl

/-- Membership characterization for `basicReproConfidenceSet`. -/
@[simp, grind =]
lemma mem_basicReproConfidenceSet_iff {Θ : Set Param} {B_α : Set U} {G_z : Param → U → Z}
    {z_obs : Z} {θ : Param} :
    θ ∈ basicReproConfidenceSet Θ B_α G_z z_obs ↔ θ ∈ Θ ∧ ∃ u ∈ B_α, z_obs = G_z θ u := Iff.rfl

/-- Every realization of `basicReproConfidenceSet` lies in `Θ`. -/
lemma basicReproConfidenceSet_subset (Θ : Set Param) (B_α : Set U) (G_z : Param → U → Z)
    (z_obs : Z) : basicReproConfidenceSet Θ B_α G_z z_obs ⊆ Θ := fun _ hθ ↦ hθ.1

/-- Monotonicity of `basicReproConfidenceSet` in `Θ` and `B_α`. -/
lemma basicReproConfidenceSet_mono {Θ₁ Θ₂ : Set Param} {B₁ B₂ : Set U}
    (hΘ : Θ₁ ⊆ Θ₂) (hB : B₁ ⊆ B₂) (G_z : Param → U → Z) (z_obs : Z) :
    basicReproConfidenceSet Θ₁ B₁ G_z z_obs ⊆ basicReproConfidenceSet Θ₂ B₂ G_z z_obs :=
  fun _ ⟨hθ, u, hu, hz⟩ ↦ ⟨hΘ hθ, u, hB hu, hz⟩

/-- General repro confidence set `{θ ∈ Θ | ∃ u ∈ U_set, z_obs = G_z θ u ∧ T u θ ∈ B θ}`. -/
def reproConfidenceSet (Θ : Set Param) (U_set : Set U) (G_z : Param → U → Z)
    (T : U → Param → T_space) (B : Param → Set T_space) (z_obs : Z) : Set Param :=
  {θ ∈ Θ | ∃ u ∈ U_set, z_obs = G_z θ u ∧ T u θ ∈ B θ}

/-- Definitional unfolding of `reproConfidenceSet`. -/
lemma reproConfidenceSet_def (Θ : Set Param) (U_set : Set U) (G_z : Param → U → Z)
    (T : U → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    reproConfidenceSet Θ U_set G_z T B z_obs =
      {θ ∈ Θ | ∃ u ∈ U_set, z_obs = G_z θ u ∧ T u θ ∈ B θ} := rfl

/-- Membership characterization for `reproConfidenceSet`. -/
@[simp, grind =]
lemma mem_reproConfidenceSet_iff {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z}
    {T : U → Param → T_space} {B : Param → Set T_space} {z_obs : Z} {θ : Param} :
    θ ∈ reproConfidenceSet Θ U_set G_z T B z_obs ↔
      θ ∈ Θ ∧ ∃ u ∈ U_set, z_obs = G_z θ u ∧ T u θ ∈ B θ := Iff.rfl

/-- Every realization of `reproConfidenceSet` is contained in `Θ`. -/
lemma reproConfidenceSet_subset (Θ : Set Param) (U_set : Set U) (G_z : Param → U → Z)
    (T : U → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    reproConfidenceSet Θ U_set G_z T B z_obs ⊆ Θ := fun _ hθ ↦ hθ.1

/-- Monotonicity of `reproConfidenceSet` with respect to `Θ`, `U_set`, and `B`. -/
lemma reproConfidenceSet_mono {Θ₁ Θ₂ : Set Param} {U₁ U₂ : Set U} {G_z : Param → U → Z}
    {T : U → Param → T_space} {B₁ B₂ : Param → Set T_space}
    (hΘ : Θ₁ ⊆ Θ₂) (hU : U₁ ⊆ U₂) (hB : ∀ θ ∈ Θ₁, B₁ θ ⊆ B₂ θ) (z_obs : Z) :
    reproConfidenceSet Θ₁ U₁ G_z T B₁ z_obs ⊆ reproConfidenceSet Θ₂ U₂ G_z T B₂ z_obs :=
  fun θ ⟨hθ, u, hu, hz, hT⟩ ↦ ⟨hΘ hθ, u, hU hu, hz, hB θ hθ hT⟩

/-- Witness rule placing `θ` inside `reproConfidenceSet` from a matching auxiliary draw `u`. -/
lemma mem_reproConfidenceSet_of_eq {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z}
    {T : U → Param → T_space} {B : Param → Set T_space} {z_obs : Z} {θ : Param} {u : U}
    (hθ : θ ∈ Θ) (hu : u ∈ U_set) (hz : z_obs = G_z θ u) (hT : T u θ ∈ B θ) :
    θ ∈ reproConfidenceSet Θ U_set G_z T B z_obs := ⟨hθ, u, hu, hz, hT⟩

/-- Specialization of `reproConfidenceSet` to `basicReproConfidenceSet` when `T = fun u _ ↦ u` and
`U_set = Set.univ`. -/
@[simp]
lemma reproConfidenceSet_id_eq_basicReproConfidenceSet (Θ : Set Param) (B_α : Set U)
    (G_z : Param → U → Z) (z_obs : Z) :
    reproConfidenceSet Θ univ G_z (fun u _ ↦ u) (fun _ ↦ B_α) z_obs =
      basicReproConfidenceSet Θ B_α G_z z_obs := by ext θ; simp [and_comm]

/-- Specialization of `reproConfidenceSet` to `basicReproConfidenceSet` when `B_α ⊆ U_set`. -/
lemma reproConfidenceSet_id_eq_basicReproConfidenceSet_of_subset (Θ : Set Param)
    {U_set B_α : Set U} (hBU : B_α ⊆ U_set) (G_z : Param → U → Z) (z_obs : Z) :
    reproConfidenceSet Θ U_set G_z (fun u _ ↦ u) (fun _ ↦ B_α) z_obs =
      basicReproConfidenceSet Θ B_α G_z z_obs := by
  ext θ; simp only [mem_reproConfidenceSet_iff, mem_basicReproConfidenceSet_iff]
  exact ⟨fun ⟨hθ, u, _, hz, huB⟩ ↦ ⟨hθ, u, huB, hz⟩,
    fun ⟨hθ, u, huB, hz⟩ ↦ ⟨hθ, u, hBU huB, hz, huB⟩⟩

/-! ### Exact and approximate coverage of repro confidence sets -/

/-- Almost-everywhere finite-sample coverage lower bound for `reproConfidenceSet` at `α`. -/
theorem measureReal_mem_reproConfidenceSet_ge_ae [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z}
    {T : U → Param → T_space} {B : Param → Set T_space} {U_rv : Ω → U} {Z_rv : Ω → Z}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hmodel : ∀ᵐ ω ∂P, U_rv ω ∈ U_set ∧ Z_rv ω = G_z θ₀ (U_rv ω)) {α : ℝ}
    (hB : α ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B θ₀}) :
    α ≤ P.real {ω | θ₀ ∈ reproConfidenceSet Θ U_set G_z T B (Z_rv ω)} := by
  let M : Set Ω := {ω | U_rv ω ∈ U_set ∧ Z_rv ω = G_z θ₀ (U_rv ω)}
  have hM : P.real Mᶜ = 0 := (measureReal_eq_zero_iff).mpr (ae_iff.mp hmodel)
  refine hB.trans ?_
  rw [← measureReal_sdiff_null hM]
  refine measureReal_mono fun ω hω ↦ ?_
  have hmemM : ω ∈ M := by_contra fun hnM ↦ hω.2 hnM
  exact ⟨hθ₀, U_rv ω, hmemM.1, hmemM.2, hω.1⟩

/-- Pointwise finite-sample coverage lower bound for `reproConfidenceSet` at threshold `α`. -/
theorem measureReal_mem_reproConfidenceSet_ge [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z}
    {T : U → Param → T_space} {B : Param → Set T_space} {U_rv : Ω → U} {Z_rv : Ω → Z}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ) (hU : ∀ ω, U_rv ω ∈ U_set) (hZ : ∀ ω, Z_rv ω = G_z θ₀ (U_rv ω))
    {α : ℝ} (hB : α ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B θ₀}) :
    α ≤ P.real {ω | θ₀ ∈ reproConfidenceSet Θ U_set G_z T B (Z_rv ω)} :=
  measureReal_mem_reproConfidenceSet_ge_ae P hθ₀ (Eventually.of_forall fun ω ↦ ⟨hU ω, hZ ω⟩) hB

/-- Finite-sample coverage lower bound for `basicReproConfidenceSet`. -/
theorem measureReal_mem_basicReproConfidenceSet_ge [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Θ : Set Param} {B_α : Set U} {G_z : Param → U → Z}
    {U_rv : Ω → U} {Z_rv : Ω → Z} {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hZ : ∀ ω, Z_rv ω = G_z θ₀ (U_rv ω)) {α : ℝ} (hB : α ≤ P.real {ω | U_rv ω ∈ B_α}) :
    α ≤ P.real {ω | θ₀ ∈ basicReproConfidenceSet Θ B_α G_z (Z_rv ω)} := by
  simp_rw [← reproConfidenceSet_id_eq_basicReproConfidenceSet]
  exact measureReal_mem_reproConfidenceSet_ge P hθ₀ (fun _ ↦ mem_univ _) hZ hB

/-- Exact finite-sample coverage of a level-indexed family of repro confidence sets across all
nominal confidence levels `α ∈ (0, 1)`. -/
theorem theorem1_exact_coverage [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z} {T : U → Param → T_space}
    {B : ℝ → Param → Set T_space} {U_rv : Ω → U} {Z_rv : Ω → Z} {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hU : ∀ ω, U_rv ω ∈ U_set) (hZ : ∀ ω, Z_rv ω = G_z θ₀ (U_rv ω))
    (hB : ∀ α ∈ Ioo (0 : ℝ) 1, α ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B α θ₀}) :
    ∀ α ∈ Ioo (0 : ℝ) 1,
      α ≤ P.real {ω | θ₀ ∈ reproConfidenceSet Θ U_set G_z T (B α) (Z_rv ω)} :=
  fun α hα ↦ measureReal_mem_reproConfidenceSet_ge P hθ₀ hU hZ (hB α hα)

/-- Calibration bridge showing that `reproConfidenceSet` is a `ProbabilityTheory.IsConfidenceRegion`
at miscoverage level `1 - α` (coverage at least `α`) under `θ ↦ P.map (fun ω ↦ G_z θ (U_rv ω))`. -/
theorem isConfidenceRegion_reproConfidenceSet [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Set Param} {U_set : Set U}
    {G_z : Param → U → Z} {T : U → Param → T_space} {B : Param → Set T_space}
    {U_rv : Ω → U} (hU : ∀ᵐ ω ∂P, U_rv ω ∈ U_set) {α : ℝ}
    (hG_meas : ∀ θ ∈ Θ, AEMeasurable (fun ω ↦ G_z θ (U_rv ω)) P)
    (hm_cov : ∀ θ ∈ Θ, MeasurableSet {z : Z | θ ∈ reproConfidenceSet Θ U_set G_z T B z})
    (hB : ∀ θ ∈ Θ, α ≤ P.real {ω | T (U_rv ω) θ ∈ B θ}) :
    IsConfidenceRegion (fun θ ↦ P.map fun ω ↦ G_z θ (U_rv ω)) Θ
      (reproConfidenceSet Θ U_set G_z T B) (1 - α) := by
  rw [isConfidenceRegion_iff]
  refine ⟨reproConfidenceSet_subset Θ U_set G_z T B, fun θ hθ ↦ ?_⟩
  rw [sub_sub_cancel, map_measureReal_apply_of_aemeasurable (hG_meas θ hθ) (hm_cov θ hθ)]
  exact measureReal_mem_reproConfidenceSet_ge_ae P hθ (hU.mono fun _ hu ↦ ⟨hu, rfl⟩) (hB θ hθ)

/-- Approximate `1 + o(δ')` coverage of repro confidence sets along an arbitrary filter `l`. -/
theorem theorem1_approx_coverage {ι : Type*} {Ω_i U_i Z_i T_i : ι → Type*}
    [∀ i, MeasurableSpace (Ω_i i)] (P : ∀ i, Measure (Ω_i i)) [∀ i, IsFiniteMeasure (P i)]
    {l : Filter ι} {δ' : ι → ℝ} {Θ : Set Param} {U_set : ∀ i, Set (U_i i)}
    {G_z : ∀ i, Param → U_i i → Z_i i} {T : ∀ i, U_i i → Param → T_i i}
    {B : ∀ i, Param → Set (T_i i)} {U_rv : ∀ i, Ω_i i → U_i i} {Z_rv : ∀ i, Ω_i i → Z_i i}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hmodel : ∀ᶠ i in l, ∀ᵐ ω ∂P i, U_rv i ω ∈ U_set i ∧ Z_rv i ω = G_z i θ₀ (U_rv i ω))
    {α : ℝ}
    (hB : ∃ r : ι → ℝ, r =o[l] δ' ∧
      ∀ᶠ i in l, α * (1 + r i) ≤ (P i).real {ω | T i (U_rv i ω) θ₀ ∈ B i θ₀}) :
    ∃ r : ι → ℝ, r =o[l] δ' ∧
      ∀ᶠ i in l, α * (1 + r i) ≤
        (P i).real {ω | θ₀ ∈ reproConfidenceSet Θ (U_set i) (G_z i) (T i) (B i) (Z_rv i ω)} := by
  obtain ⟨r, hr, hBr⟩ := hB
  exact ⟨r, hr, (hBr.and hmodel).mono fun i ⟨hiB, him⟩ ↦
    measureReal_mem_reproConfidenceSet_ge_ae (P i) hθ₀ him hiB⟩

/-! ### Repro p-values and size-`γ` hypothesis testing -/

private lemma csInf_insert_one_eq {S : Set ℝ} (hne : S.Nonempty) (hS : S ⊆ Icc (0 : ℝ) 1) :
    sInf (insert (1 : ℝ) S) = sInf S := by
  have hbdd_ins : BddBelow (insert (1 : ℝ) S) :=
    ⟨0, fun x hx ↦ hx.elim (fun h ↦ by linarith) fun hxS ↦ (hS hxS).1⟩
  have hbdd : BddBelow S := ⟨0, fun _ hxS ↦ (hS hxS).1⟩
  refine le_antisymm (csInf_le_csInf hbdd_ins hne (subset_insert 1 S))
    (le_csInf (insert_nonempty 1 S) fun x hx ↦ ?_)
  rcases mem_insert_iff.mp hx with rfl | hxS
  · obtain ⟨a, ha⟩ := hne
    exact (csInf_le hbdd ha).trans (hS ha).2
  · exact csInf_le hbdd hxS

/-- Guarded minimal confidence level in `[0, 1]` at which a confidence-set family `Γ` covers `θ`
given `z_obs`, taking value `1` when no level `α' ∈ (0, 1)` covers `θ`. -/
noncomputable def reproMinLevel (Γ : ℝ → Z → Set Param) (z_obs : Z) (θ : Param) : ℝ :=
  sInf (insert (1 : ℝ) {α' ∈ Ioo (0 : ℝ) 1 | θ ∈ Γ α' z_obs})

/-- Definitional unfolding of `reproMinLevel`. -/
lemma reproMinLevel_def (Γ : ℝ → Z → Set Param) (z_obs : Z) (θ : Param) :
    reproMinLevel Γ z_obs θ = sInf (insert (1 : ℝ) {α' ∈ Ioo (0 : ℝ) 1 | θ ∈ Γ α' z_obs}) := rfl

private lemma bddBelow_insert_reproLevels (Γ : ℝ → Z → Set Param) (z_obs : Z) (θ : Param) :
    BddBelow (insert (1 : ℝ) {α' ∈ Ioo (0 : ℝ) 1 | θ ∈ Γ α' z_obs}) :=
  ⟨0, fun _ hx ↦ hx.elim (fun h ↦ by linarith) fun h ↦ h.1.1.le⟩

/-- `reproMinLevel` always lies in `[0, 1]`. -/
lemma reproMinLevel_mem_Icc (Γ : ℝ → Z → Set Param) (z_obs : Z) (θ : Param) :
    reproMinLevel Γ z_obs θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csInf (insert_nonempty _ _) fun _ hx ↦ hx.elim (fun h ↦ by linarith) fun h ↦ h.1.1.le,
    csInf_le (bddBelow_insert_reproLevels Γ z_obs θ) (mem_insert 1 _)⟩

/-- When `{α' ∈ Ioo 0 1 | θ ∈ Γ α' z_obs}` is nonempty, `reproMinLevel` equals its raw `sInf`. -/
lemma reproMinLevel_eq_sInf {Γ : ℝ → Z → Set Param} {z_obs : Z} {θ : Param}
    (hne : {α' ∈ Ioo (0 : ℝ) 1 | θ ∈ Γ α' z_obs}.Nonempty) :
    reproMinLevel Γ z_obs θ = sInf {α' ∈ Ioo (0 : ℝ) 1 | θ ∈ Γ α' z_obs} :=
  csInf_insert_one_eq hne fun _ h ↦ Ioo_subset_Icc_self h.1

/-- When no level `α' ∈ (0, 1)` covers `θ`, `reproMinLevel` evaluates to `1`. -/
lemma reproMinLevel_eq_one_of_forall_notMem {Γ : ℝ → Z → Set Param} {z_obs : Z} {θ : Param}
    (h : ∀ α' ∈ Ioo (0 : ℝ) 1, θ ∉ Γ α' z_obs) :
    reproMinLevel Γ z_obs θ = 1 := by
  have hempty : {α' ∈ Ioo (0 : ℝ) 1 | θ ∈ Γ α' z_obs} = ∅ :=
    eq_empty_of_forall_notMem fun α' hα' ↦ h α' hα'.1 hα'.2
  rw [reproMinLevel_def, hempty, insert_empty_eq, csInf_singleton]

/-- If `θ ∈ Γ α' z_obs` for `α' ∈ (0, 1)`, then `reproMinLevel Γ z_obs θ ≤ α'`. -/
lemma reproMinLevel_le_of_mem {Γ : ℝ → Z → Set Param} {z_obs : Z} {θ : Param} {α' : ℝ}
    (hα' : α' ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Γ α' z_obs) :
    reproMinLevel Γ z_obs θ ≤ α' :=
  csInf_le (bddBelow_insert_reproLevels Γ z_obs θ) (mem_insert_of_mem 1 ⟨hα', hθ⟩)

/-- If `0 < α'` and `α' < reproMinLevel Γ z_obs θ`, then `θ ∉ Γ α' z_obs`. -/
lemma notMem_of_lt_reproMinLevel {Γ : ℝ → Z → Set Param} {z_obs : Z} {θ : Param} {α' : ℝ}
    (hα'_pos : 0 < α') (hlt : α' < reproMinLevel Γ z_obs θ) :
    θ ∉ Γ α' z_obs :=
  fun hθ ↦ not_lt_of_ge
    (reproMinLevel_le_of_mem ⟨hα'_pos, hlt.trans_le (reproMinLevel_mem_Icc Γ z_obs θ).2⟩ hθ) hlt

/-- Composite-null repro p-value `1 - inf_{θ ∈ Θ₀} reproMinLevel Γ z_obs θ` in `[0, 1]`. -/
noncomputable def reproPValue (Θ₀ : Set Param) (Γ : ℝ → Z → Set Param) (z_obs : Z) : ℝ :=
  1 - sInf (insert (1 : ℝ) (reproMinLevel Γ z_obs '' Θ₀))

/-- Definitional unfolding of `reproPValue`. -/
lemma reproPValue_def (Θ₀ : Set Param) (Γ : ℝ → Z → Set Param) (z_obs : Z) :
    reproPValue Θ₀ Γ z_obs = 1 - sInf (insert (1 : ℝ) (reproMinLevel Γ z_obs '' Θ₀)) := rfl

private lemma bddBelow_insert_reproMinLevel_image (Θ₀ : Set Param) (Γ : ℝ → Z → Set Param)
    (z_obs : Z) : BddBelow (insert (1 : ℝ) (reproMinLevel Γ z_obs '' Θ₀)) :=
  ⟨0, fun _ hx ↦ hx.elim (fun h ↦ by linarith)
    fun ⟨θ, _, hθ⟩ ↦ hθ ▸ (reproMinLevel_mem_Icc Γ z_obs θ).1⟩

/-- When `Θ₀` is nonempty, `reproPValue` equals `1 - sInf (reproMinLevel Γ z_obs '' Θ₀)`. -/
lemma reproPValue_eq_one_sub_sInf {Θ₀ : Set Param} (hΘ₀ : Θ₀.Nonempty)
    (Γ : ℝ → Z → Set Param) (z_obs : Z) :
    reproPValue Θ₀ Γ z_obs = 1 - sInf (reproMinLevel Γ z_obs '' Θ₀) := by
  rw [reproPValue_def, csInf_insert_one_eq (hΘ₀.image _)
    (fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ reproMinLevel_mem_Icc Γ z_obs θ)]

/-- `reproPValue` always lies in `[0, 1]`. -/
lemma reproPValue_mem_Icc (Θ₀ : Set Param) (Γ : ℝ → Z → Set Param) (z_obs : Z) :
    reproPValue Θ₀ Γ z_obs ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ sInf (insert (1 : ℝ) (reproMinLevel Γ z_obs '' Θ₀)) :=
    le_csInf (insert_nonempty _ _) fun _ hx ↦ hx.elim (fun h ↦ by linarith)
      fun ⟨θ, _, hθ⟩ ↦ hθ ▸ (reproMinLevel_mem_Icc Γ z_obs θ).1
  have h1 : sInf (insert (1 : ℝ) (reproMinLevel Γ z_obs '' Θ₀)) ≤ 1 :=
    csInf_le (bddBelow_insert_reproMinLevel_image Θ₀ Γ z_obs) (mem_insert 1 _)
  rw [reproPValue_def]
  exact ⟨by linarith, by linarith⟩

/-- For every null parameter `θ₀ ∈ Θ₀`, `1 - reproMinLevel Γ z_obs θ₀ ≤ reproPValue Θ₀ Γ z_obs`. -/
lemma one_sub_reproMinLevel_le_reproPValue {Θ₀ : Set Param} (Γ : ℝ → Z → Set Param) (z_obs : Z)
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ₀) :
    1 - reproMinLevel Γ z_obs θ₀ ≤ reproPValue Θ₀ Γ z_obs := by
  rw [reproPValue_def]
  have hle : sInf (insert (1 : ℝ) (reproMinLevel Γ z_obs '' Θ₀)) ≤ reproMinLevel Γ z_obs θ₀ :=
    csInf_le (bddBelow_insert_reproMinLevel_image Θ₀ Γ z_obs)
      (mem_insert_of_mem 1 (mem_image_of_mem _ hθ₀))
  linarith

/-- Almost-everywhere type-I error control for the composite-null repro p-value test at any
significance level `γ ∈ (0, 1)`. -/
theorem corollary1_reproPValue_size_le_ae [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Θ₀ Θ : Set Param} (hΘ₀ : Θ₀ ⊆ Θ) {U_set : Set U}
    {G_z : Param → U → Z} {T : U → Param → T_space} {B : ℝ → Param → Set T_space}
    {U_rv : Ω → U} {Z_rv : Ω → Z} {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ₀)
    (hmodel : ∀ᵐ ω ∂P, U_rv ω ∈ U_set ∧ Z_rv ω = G_z θ₀ (U_rv ω))
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hm : ∀ α' ∈ Ioo (0 : ℝ) 1, NullMeasurableSet {ω | T (U_rv ω) θ₀ ∈ B α' θ₀} P)
    (hB : ∀ α' ∈ Ioo (0 : ℝ) 1, α' ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B α' θ₀}) :
    P.real {ω |
      reproPValue Θ₀ (fun α' ↦ reproConfidenceSet Θ U_set G_z T (B α')) (Z_rv ω) ≤ γ} ≤ γ := by
  let Γ := fun α' ↦ reproConfidenceSet Θ U_set G_z T (B α')
  let M : Set Ω := {ω | U_rv ω ∈ U_set ∧ Z_rv ω = G_z θ₀ (U_rv ω)}
  have hM : P.real Mᶜ = 0 := (measureReal_eq_zero_iff).mpr (ae_iff.mp hmodel)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 2) ((1 - γ) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith [hγ.2])
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le : δ ≤ (1 - γ) / 2 := min_le_right _ _
  let α' : ℝ := 1 - γ - δ
  have hα' : α' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have hsub : {ω | reproPValue Θ₀ Γ (Z_rv ω) ≤ γ} \ Mᶜ ⊆
      {ω | T (U_rv ω) θ₀ ∈ B α' θ₀}ᶜ := by
    intro ω ⟨hp, hnM⟩ hTB
    have hmemM : ω ∈ M := by_contra fun hc ↦ hnM hc
    have hle : 1 - reproMinLevel Γ (Z_rv ω) θ₀ ≤ γ :=
      (one_sub_reproMinLevel_le_reproPValue Γ (Z_rv ω) hθ₀).trans hp
    exact notMem_of_lt_reproMinLevel hα'.1 (by linarith)
      (mem_reproConfidenceSet_of_eq (hΘ₀ hθ₀) hmemM.1 hmemM.2 hTB)
  rw [← measureReal_sdiff_null (s₁ := {ω | reproPValue Θ₀ Γ (Z_rv ω) ≤ γ}) hM]
  have hprob : P.real {ω | T (U_rv ω) θ₀ ∈ B α' θ₀}ᶜ ≤ γ + δ := by
    rw [probReal_compl_eq_one_sub₀ (hm α' hα')]; linarith [hB α' hα']
  exact lt_of_le_of_lt ((measureReal_mono hsub).trans hprob) (by linarith)

/-- Pointwise type-I error control for the composite-null repro p-value test at any significance
level `γ ∈ (0, 1)`. -/
theorem corollary1_reproPValue_size_le [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ₀ Θ : Set Param} (hΘ₀ : Θ₀ ⊆ Θ) {U_set : Set U} {G_z : Param → U → Z}
    {T : U → Param → T_space} {B : ℝ → Param → Set T_space}
    {U_rv : Ω → U} {Z_rv : Ω → Z} {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ₀)
    (hU : ∀ ω, U_rv ω ∈ U_set) (hZ : ∀ ω, Z_rv ω = G_z θ₀ (U_rv ω))
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hm : ∀ α' ∈ Ioo (0 : ℝ) 1, NullMeasurableSet {ω | T (U_rv ω) θ₀ ∈ B α' θ₀} P)
    (hB : ∀ α' ∈ Ioo (0 : ℝ) 1, α' ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B α' θ₀}) :
    P.real {ω |
      reproPValue Θ₀ (fun α' ↦ reproConfidenceSet Θ U_set G_z T (B α')) (Z_rv ω) ≤ γ} ≤ γ :=
  corollary1_reproPValue_size_le_ae P hΘ₀ hθ₀ (Eventually.of_forall fun ω ↦ ⟨hU ω, hZ ω⟩)
    hγ hm hB

/-! ### Generalized data-generating equations and coverage -/

/-- Generalized repro confidence set `{θ ∈ Θ | ∃ u ∈ U_set, g z_obs θ u = 0 ∧ T u θ ∈ B θ}`. -/
def genReproConfidenceSet [Zero E] (Θ : Set Param) (U_set : Set U) (g : Z → Param → U → E)
    (T : U → Param → T_space) (B : Param → Set T_space) (z_obs : Z) : Set Param :=
  {θ ∈ Θ | ∃ u ∈ U_set, g z_obs θ u = 0 ∧ T u θ ∈ B θ}

/-- Definitional unfolding of `genReproConfidenceSet`. -/
lemma genReproConfidenceSet_def [Zero E] (Θ : Set Param) (U_set : Set U) (g : Z → Param → U → E)
    (T : U → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    genReproConfidenceSet Θ U_set g T B z_obs =
      {θ ∈ Θ | ∃ u ∈ U_set, g z_obs θ u = 0 ∧ T u θ ∈ B θ} := rfl

/-- Membership characterization for `genReproConfidenceSet`. -/
@[simp, grind =]
lemma mem_genReproConfidenceSet_iff [Zero E] {Θ : Set Param} {U_set : Set U}
    {g : Z → Param → U → E} {T : U → Param → T_space} {B : Param → Set T_space}
    {z_obs : Z} {θ : Param} :
    θ ∈ genReproConfidenceSet Θ U_set g T B z_obs ↔
      θ ∈ Θ ∧ ∃ u ∈ U_set, g z_obs θ u = 0 ∧ T u θ ∈ B θ := Iff.rfl

/-- Every realization of `genReproConfidenceSet` lies in `Θ`. -/
lemma genReproConfidenceSet_subset [Zero E] (Θ : Set Param) (U_set : Set U)
    (g : Z → Param → U → E) (T : U → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    genReproConfidenceSet Θ U_set g T B z_obs ⊆ Θ := fun _ hθ ↦ hθ.1

/-- Monotonicity of `genReproConfidenceSet` in `Θ`, `U_set`, and `B`. -/
lemma genReproConfidenceSet_mono [Zero E] {Θ₁ Θ₂ : Set Param} {U₁ U₂ : Set U}
    {g : Z → Param → U → E} {T : U → Param → T_space} {B₁ B₂ : Param → Set T_space}
    (hΘ : Θ₁ ⊆ Θ₂) (hU : U₁ ⊆ U₂) (hB : ∀ θ ∈ Θ₁, B₁ θ ⊆ B₂ θ) (z_obs : Z) :
    genReproConfidenceSet Θ₁ U₁ g T B₁ z_obs ⊆ genReproConfidenceSet Θ₂ U₂ g T B₂ z_obs :=
  fun θ ⟨hθ, u, hu, hg, hT⟩ ↦ ⟨hΘ hθ, u, hU hu, hg, hB θ hθ hT⟩

/-- Witness rule placing `θ` inside `genReproConfidenceSet`. -/
lemma mem_genReproConfidenceSet_of_eq_zero [Zero E] {Θ : Set Param} {U_set : Set U}
    {g : Z → Param → U → E} {T : U → Param → T_space} {B : Param → Set T_space}
    {z_obs : Z} {θ : Param} {u : U}
    (hθ : θ ∈ Θ) (hu : u ∈ U_set) (hg : g z_obs θ u = 0) (hT : T u θ ∈ B θ) :
    θ ∈ genReproConfidenceSet Θ U_set g T B z_obs := ⟨hθ, u, hu, hg, hT⟩

/-- On an additive group `Z`, `reproConfidenceSet` is `genReproConfidenceSet` for `z - G_z θ u`. -/
@[simp]
lemma genReproConfidenceSet_sub_eq_reproConfidenceSet [AddGroup Z] (Θ : Set Param) (U_set : Set U)
    (G_z : Param → U → Z) (T : U → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    genReproConfidenceSet Θ U_set (fun z θ u ↦ z - G_z θ u) T B z_obs =
      reproConfidenceSet Θ U_set G_z T B z_obs := by ext θ; simp [sub_eq_zero]

/-- Almost-everywhere finite-sample coverage lower bound for `genReproConfidenceSet`. -/
theorem measureReal_mem_genReproConfidenceSet_ge_ae [MeasurableSpace Ω] [Zero E] (P : Measure Ω)
    [IsFiniteMeasure P] {Θ : Set Param} {U_set : Set U} {g : Z → Param → U → E}
    {T : U → Param → T_space} {B : Param → Set T_space} {U_rv : Ω → U} {Z_rv : Ω → Z}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hmodel : ∀ᵐ ω ∂P, U_rv ω ∈ U_set ∧ g (Z_rv ω) θ₀ (U_rv ω) = 0) {α : ℝ}
    (hB : α ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B θ₀}) :
    α ≤ P.real {ω | θ₀ ∈ genReproConfidenceSet Θ U_set g T B (Z_rv ω)} := by
  let M : Set Ω := {ω | U_rv ω ∈ U_set ∧ g (Z_rv ω) θ₀ (U_rv ω) = 0}
  have hM : P.real Mᶜ = 0 := (measureReal_eq_zero_iff).mpr (ae_iff.mp hmodel)
  refine hB.trans ?_
  rw [← measureReal_sdiff_null hM]
  refine measureReal_mono fun ω hω ↦ ?_
  have hmemM : ω ∈ M := by_contra fun hnM ↦ hω.2 hnM
  exact ⟨hθ₀, U_rv ω, hmemM.1, hmemM.2, hω.1⟩

/-- Pointwise finite-sample coverage lower bound for `genReproConfidenceSet`. -/
theorem measureReal_mem_genReproConfidenceSet_ge [MeasurableSpace Ω] [Zero E] (P : Measure Ω)
    [IsFiniteMeasure P] {Θ : Set Param} {U_set : Set U} {g : Z → Param → U → E}
    {T : U → Param → T_space} {B : Param → Set T_space} {U_rv : Ω → U} {Z_rv : Ω → Z}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ) (hU : ∀ ω, U_rv ω ∈ U_set)
    (hg : ∀ ω, g (Z_rv ω) θ₀ (U_rv ω) = 0) {α : ℝ}
    (hB : α ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B θ₀}) :
    α ≤ P.real {ω | θ₀ ∈ genReproConfidenceSet Θ U_set g T B (Z_rv ω)} :=
  measureReal_mem_genReproConfidenceSet_ge_ae P hθ₀ (Eventually.of_forall fun ω ↦ ⟨hU ω, hg ω⟩) hB

/-- Exact finite-sample coverage of generalized repro confidence sets across all `α ∈ (0, 1)`. -/
theorem theorem2_exact_coverage [MeasurableSpace Ω] [Zero E] (P : Measure Ω)
    [IsProbabilityMeasure P] {Θ : Set Param} {U_set : Set U} {g : Z → Param → U → E}
    {T : U → Param → T_space} {B : ℝ → Param → Set T_space} {U_rv : Ω → U} {Z_rv : Ω → Z}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ) (hU : ∀ ω, U_rv ω ∈ U_set) (hg : ∀ ω, g (Z_rv ω) θ₀ (U_rv ω) = 0)
    (hB : ∀ α ∈ Ioo (0 : ℝ) 1, α ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B α θ₀}) :
    ∀ α ∈ Ioo (0 : ℝ) 1,
      α ≤ P.real {ω | θ₀ ∈ genReproConfidenceSet Θ U_set g T (B α) (Z_rv ω)} :=
  fun α hα ↦ measureReal_mem_genReproConfidenceSet_ge P hθ₀ hU hg (hB α hα)

/-- Approximate `1 + o(δ')` coverage of generalized repro confidence sets along a filter `l`. -/
theorem theorem2_approx_coverage {ι : Type*} {Ω_i U_i Z_i T_i E_i : ι → Type*}
    [∀ i, MeasurableSpace (Ω_i i)] [∀ i, Zero (E_i i)]
    (P : ∀ i, Measure (Ω_i i)) [∀ i, IsFiniteMeasure (P i)]
    {l : Filter ι} {δ' : ι → ℝ} {Θ : Set Param} {U_set : ∀ i, Set (U_i i)}
    {g : ∀ i, Z_i i → Param → U_i i → E_i i} {T : ∀ i, U_i i → Param → T_i i}
    {B : ∀ i, Param → Set (T_i i)} {U_rv : ∀ i, Ω_i i → U_i i} {Z_rv : ∀ i, Ω_i i → Z_i i}
    {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hmodel : ∀ᶠ i in l, ∀ᵐ ω ∂P i, U_rv i ω ∈ U_set i ∧ g i (Z_rv i ω) θ₀ (U_rv i ω) = 0)
    {α : ℝ}
    (hB : ∃ r : ι → ℝ, r =o[l] δ' ∧
      ∀ᶠ i in l, α * (1 + r i) ≤ (P i).real {ω | T i (U_rv i ω) θ₀ ∈ B i θ₀}) :
    ∃ r : ι → ℝ, r =o[l] δ' ∧
      ∀ᶠ i in l, α * (1 + r i) ≤
        (P i).real {ω | θ₀ ∈ genReproConfidenceSet Θ (U_set i) (g i) (T i) (B i) (Z_rv i ω)} := by
  obtain ⟨r, hr, hBr⟩ := hB
  exact ⟨r, hr, (hBr.and hmodel).mono fun i ⟨hiB, him⟩ ↦
    measureReal_mem_genReproConfidenceSet_ge_ae (P i) hθ₀ him hiB⟩

end CoreReproFramework

/-! ### Shared Bernoulli-indicator helpers and concrete finite-sample examples -/

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k := by
  have heq : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) =
      (Finset.univ : Finset (Fin k)).map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma hasLaw_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {θ : ℝ}
    (p : I) (hp : P.real {ω | X ω ≤ θ} = p) :
    HasLaw (fun ω ↦ if X ω ≤ θ then (1 : ℕ) else 0) Ber(1, 0, p) P := by
  have hE : MeasurableSet {ω | X ω ≤ θ} := hX measurableSet_Iic
  have hg : Measurable (fun ω ↦ if X ω ≤ θ then (1 : ℕ) else 0) :=
    Measurable.ite hE measurable_const measurable_const
  refine ⟨hg.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply hg (measurableSet_singleton k)]
  match k with
  | 0 =>
    have hpre : (fun ω ↦ if X ω ≤ θ then (1 : ℕ) else 0) ⁻¹' {0} = {ω | X ω ≤ θ}ᶜ := by
      ext ω; by_cases h : X ω ≤ θ <;> simp [h]
    rw [hpre, probReal_compl_eq_one_sub hE, hp,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by decide) rfl]
  | 1 =>
    have hpre : (fun ω ↦ if X ω ≤ θ then (1 : ℕ) else 0) ⁻¹' {1} = {ω | X ω ≤ θ} := by
      ext ω; by_cases h : X ω ≤ θ <;> simp [h]
    rw [hpre, hp,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by decide)]
  | k + 2 =>
    have hpre : (fun ω ↦ if X ω ≤ θ then (1 : ℕ) else 0) ⁻¹' {k + 2} = ∅ := by
      ext ω; by_cases h : X ω ≤ θ <;> simp [h]
    rw [hpre, measureReal_empty, bernoulliMeasure_real_apply_of_notMem_of_notMem p
      (measurableSet_singleton (k + 2)) (by simp) (by simp)]

private lemma hasLaw_sum_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) {θ : ℝ}
    (p : I) (hp : ∀ i, P.real {ω | X i ω ≤ θ} = p) :
    HasLaw (fun ω ↦ ∑ i : Fin n, if X i ω ≤ θ then (1 : ℕ) else 0) Bin(n, p) P := by
  let g : ℝ → ℕ := fun x ↦ if x ≤ θ then 1 else 0
  have hg : Measurable g := Measurable.ite measurableSet_Iic measurable_const measurable_const
  simpa only [Fintype.card_fin, Function.comp_def, g] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (hindep.comp (fun _ ↦ g) (fun _ ↦ hg)) (fun i ↦ hasLaw_indicator_le (hX i) p (hp i))

private lemma binomial_real_Icc (n aL aU : ℕ) (p : I) :
    (Bin(n, p)).real (Icc aL aU) =
      ∑ k ∈ Finset.Icc aL aU, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rw [← Finset.coe_Icc, ← sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun k _ ↦ binomial_real_singleton n k p

/-- Open hypercube `(0, 1)^r` of auxiliary uniform error vectors for an `r`-trial binomial model. -/
def binomialAuxSet (r : ℕ) : Set (Fin r → ℝ) := {u | ∀ i, u i ∈ Ioo (0 : ℝ) 1}

/-- Definitional unfolding of `binomialAuxSet`. -/
lemma binomialAuxSet_def (r : ℕ) : binomialAuxSet r = {u | ∀ i, u i ∈ Ioo (0 : ℝ) 1} := rfl

/-- Membership characterization for `binomialAuxSet`. -/
@[simp, grind =]
lemma mem_binomialAuxSet_iff {r : ℕ} {u : Fin r → ℝ} :
    u ∈ binomialAuxSet r ↔ ∀ i, u i ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- Binomial repro data-generating and nuclear count mapping `∑_{i=1}^r 1(u_i ≤ θ)`. -/
noncomputable def binomialGen (r : ℕ) (θ : ℝ) (u : Fin r → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ u i ≤ θ).card

/-- Definitional unfolding of `binomialGen`. -/
lemma binomialGen_def (r : ℕ) (θ : ℝ) (u : Fin r → ℝ) :
    binomialGen r θ u = (Finset.univ.filter fun i : Fin r ↦ u i ≤ θ).card := rfl

/-- Binomial probability mass summed over a discrete interval `[i, j]`. -/
def binomialIntervalMass (r : ℕ) (θ : ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc i j, (r.choose k : ℝ) * θ ^ k * (1 - θ) ^ (r - k)

/-- Definitional unfolding of `binomialIntervalMass`. -/
lemma binomialIntervalMass_def (r : ℕ) (θ : ℝ) (i j : ℕ) :
    binomialIntervalMass r θ i j =
      ∑ k ∈ Finset.Icc i j, (r.choose k : ℝ) * θ ^ k * (1 - θ) ^ (r - k) := rfl

/-- Shortest discrete interval `[aL, aU] ⊆ [0, r]` with binomial mass at least `α`. -/
def IsShortestBinomialInterval (r : ℕ) (θ α : ℝ) (aL aU : ℕ) : Prop :=
  aL ≤ aU ∧ aU ≤ r ∧ α ≤ binomialIntervalMass r θ aL aU ∧
    ∀ i j, i ≤ j → j ≤ r → α ≤ binomialIntervalMass r θ i j → aU - aL ≤ j - i

/-- Existence of a shortest discrete interval `[aL, aU] ⊆ [0, r]` with binomial mass at least `α`
whenever `α ≤ 1`. -/
theorem exists_isShortestBinomialInterval (r : ℕ) (θ : ℝ) {α : ℝ} (hα : α ≤ 1) :
    ∃ aL aU : ℕ, IsShortestBinomialInterval r θ α aL aU := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Iic r ×ˢ Finset.Iic r).filter fun p ↦ p.1 ≤ p.2 ∧ α ≤ binomialIntervalMass r θ p.1 p.2
  have hfull : binomialIntervalMass r θ 0 r = 1 := by
    have hIcc : Finset.Icc 0 r = Finset.range (r + 1) := by ext k; simp
    rw [binomialIntervalMass_def, hIcc]
    have hpow := add_pow θ (1 - θ) r
    rw [add_sub_cancel, one_pow] at hpow
    simpa only [nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hpow.symm
  have hmem : (0, r) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    exact ⟨⟨Nat.zero_le r, le_rfl⟩, Nat.zero_le r, hfull ▸ hα⟩
  obtain ⟨⟨aL, aU⟩, haS, hmin⟩ := S.exists_min_image (fun p ↦ p.2 - p.1) ⟨(0, r), hmem⟩
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at haS
  refine ⟨aL, aU, haS.2.1, haS.1.2, haS.2.2, fun i j hij hjr hmass ↦ hmin (i, j) ?_⟩
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
  exact ⟨⟨hij.trans hjr, hjr⟩, hij, hmass⟩

/-- Every `y_obs ≤ r` is realized as `binomialGen r θ u` for `u ∈ (0, 1)^r` when `θ ∈ (0, 1)`. -/
theorem exists_binomialAuxSet_binomialGen_eq {r y_obs : ℕ} (hy : y_obs ≤ r) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : ∃ u ∈ binomialAuxSet r, binomialGen r θ u = y_obs := by
  refine ⟨fun i ↦ if (i : ℕ) < y_obs then θ / 2 else (1 + θ) / 2, fun i ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · have hfilter : (Finset.univ.filter fun i : Fin r ↦
        (if (i : ℕ) < y_obs then θ / 2 else (1 + θ) / 2) ≤ θ) =
        (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < y_obs) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hi
      · exact iff_of_true (by linarith [hθ.1]) hi
      · exact iff_of_false (by linarith [hθ.2]) hi
    rw [binomialGen_def, hfilter, card_filter_lt_eq hy]

/-- Simplification of the binomial repro confidence set to `{θ ∈ (0, 1) | aL θ ≤ y_obs ≤ aU θ}`. -/
theorem reproConfidenceSet_binomialGen_eq {r y_obs : ℕ} (hy : y_obs ≤ r) (aL aU : ℝ → ℕ) :
    reproConfidenceSet (Ioo (0 : ℝ) 1) (binomialAuxSet r) (binomialGen r)
      (fun u θ ↦ binomialGen r θ u) (fun θ ↦ Icc (aL θ) (aU θ)) y_obs =
      {θ ∈ Ioo (0 : ℝ) 1 | aL θ ≤ y_obs ∧ y_obs ≤ aU θ} := by
  ext θ; simp only [mem_reproConfidenceSet_iff, mem_Icc, mem_sep_iff]
  refine ⟨fun ⟨hθ, _, _, heq, haL, haU⟩ ↦ ⟨hθ, heq ▸ haL, heq ▸ haU⟩, fun ⟨hθ, haL, haU⟩ ↦ ?_⟩
  obtain ⟨u, hu, heq⟩ := exists_binomialAuxSet_binomialGen_eq hy hθ
  exact ⟨hθ, u, hu, heq.symm, heq.symm ▸ haL, heq.symm ▸ haU⟩

/-- Under `Measure.pi (fun _ ↦ uniformMeasure 0 1)`, `binomialGen r p` has law `Bin(r, p)`. -/
theorem hasLaw_binomialGen_pi_uniform (r : ℕ) (p : I) :
    HasLaw (binomialGen r (p : ℝ)) Bin(r, p)
      (Measure.pi fun _ : Fin r ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  have hindep : iIndepFun (fun (i : Fin r) (u : Fin r → ℝ) ↦ u i) (Measure.pi fun _ ↦ μ) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcdf : ∀ i : Fin r, (Measure.pi fun _ : Fin r ↦ μ).real {u | u i ≤ (p : ℝ)} = (p : ℝ) := by
    intro i
    have hlaw_i : HasLaw (fun u : Fin r → ℝ ↦ u i) μ (Measure.pi fun _ ↦ μ) :=
      (measurePreserving_eval (fun _ : Fin r ↦ μ) i).hasLaw
    have hpre : {u : Fin r → ℝ | u i ≤ (p : ℝ)} = (fun u : Fin r → ℝ ↦ u i) ⁻¹' Iic (p : ℝ) := rfl
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic, hlaw_i.map_eq,
      ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    rcases p.2 with ⟨hp0, hp1⟩; split_ifs with h0 h1 <;> linarith
  have hsum : (fun u : Fin r → ℝ ↦ ∑ i : Fin r, if u i ≤ (p : ℝ) then (1 : ℕ) else 0) =
      binomialGen r (p : ℝ) := by ext u; rw [binomialGen_def, Finset.card_filter]
  rw [← hsum]; exact hasLaw_sum_indicator_le hindep (fun i ↦ measurable_pi_apply i) p hcdf

/-- Finite-sample coverage of the binomial repro confidence set under `Uniform(0, 1)^r` draws. -/
theorem measureReal_mem_binomial_reproConfidenceSet_ge (r : ℕ) {θ₀ α : ℝ}
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (aL aU : ℝ → ℕ)
    (hmass : α ≤ binomialIntervalMass r θ₀ (aL θ₀) (aU θ₀)) :
    α ≤ (Measure.pi fun _ : Fin r ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {u | θ₀ ∈ reproConfidenceSet (Ioo (0 : ℝ) 1) (binomialAuxSet r) (binomialGen r)
        (fun v θ ↦ binomialGen r θ v) (fun θ ↦ Icc (aL θ) (aU θ)) (binomialGen r θ₀ u)} := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let P_pi := Measure.pi fun _ : Fin r ↦ μ
  have hU_one : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := by
    have hμ : μ = volume.restrict (Ioo (0 : ℝ) 1) := by
      dsimp only [μ]; rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
      exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm
    rw [hμ]; exact ae_restrict_mem measurableSet_Ioo
  have hU_ae : ∀ᵐ u ∂P_pi, u ∈ binomialAuxSet r :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin r ↦ μ) i).quasiMeasurePreserving.tendsto_ae.eventually
        hU_one
  let p : I := ⟨θ₀, hθ₀.1.le, hθ₀.2.le⟩
  have hlaw := hasLaw_binomialGen_pi_uniform r p
  have hB_prob : P_pi.real {u | binomialGen r θ₀ u ∈ Icc (aL θ₀) (aU θ₀)} =
      binomialIntervalMass r θ₀ (aL θ₀) (aU θ₀) := by
    have hpre : {u | binomialGen r θ₀ u ∈ Icc (aL θ₀) (aU θ₀)} =
        binomialGen r (p : ℝ) ⁻¹' Icc (aL θ₀) (aU θ₀) := rfl
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc,
      hlaw.map_eq, binomial_real_Icc, binomialIntervalMass_def]
  exact measureReal_mem_reproConfidenceSet_ge_ae P_pi hθ₀
    (hU_ae.mono fun _ hu ↦ ⟨hu, rfl⟩) (hB_prob ▸ hmass)

/-! ### Nonparametric quantile inference and order-statistic interval reduction -/

/-- Binary `{0, 1}^n` auxiliary domain for `n` independent Bernoulli indicators. -/
def bernoulliAuxSet (n : ℕ) : Set (Fin n → ℕ) := {u | ∀ i, u i ≤ 1}

/-- Definitional unfolding of `bernoulliAuxSet`. -/
lemma bernoulliAuxSet_def (n : ℕ) : bernoulliAuxSet n = {u | ∀ i, u i ≤ 1} := rfl

/-- Membership characterization for `bernoulliAuxSet`. -/
@[simp, grind =]
lemma mem_bernoulliAuxSet_iff {n : ℕ} {u : Fin n → ℕ} :
    u ∈ bernoulliAuxSet n ↔ ∀ i, u i ≤ 1 := Iff.rfl

/-- Generalized quantile residual `∑_{i=1}^n 1(y_i ≤ θ) - ∑_{i=1}^n u_i`. -/
noncomputable def quantileEq {n : ℕ} (y : Fin n → ℝ) (θ : ℝ) (u : Fin n → ℕ) : ℤ :=
  ((Finset.univ.filter fun i : Fin n ↦ y i ≤ θ).card : ℤ) - ∑ i : Fin n, (u i : ℤ)

/-- Definitional unfolding of `quantileEq`. -/
lemma quantileEq_def {n : ℕ} (y : Fin n → ℝ) (θ : ℝ) (u : Fin n → ℕ) :
    quantileEq y θ u =
      ((Finset.univ.filter fun i : Fin n ↦ y i ≤ θ).card : ℤ) - ∑ i : Fin n, (u i : ℤ) := rfl

/-- Every integer count `k ≤ n` is realized as `∑ i, u i` for some `u ∈ bernoulliAuxSet n`. -/
theorem exists_bernoulliAuxSet_sum_eq {n k : ℕ} (hk : k ≤ n) :
    ∃ u ∈ bernoulliAuxSet n, (∑ i : Fin n, u i) = k := by
  refine ⟨fun i ↦ if (i : ℕ) < k then 1 else 0, fun i ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> omega
  · rw [← Finset.card_filter, card_filter_lt_eq hk]

/-- Simplification of the quantile generalized repro confidence set to empirical-count bounds. -/
theorem genReproConfidenceSet_quantileEq_eq {n : ℕ} (aL aU : ℕ) (y_obs : Fin n → ℝ) :
    genReproConfidenceSet univ (bernoulliAuxSet n) quantileEq
      (fun u _ ↦ ∑ i : Fin n, u i) (fun _ ↦ Icc aL aU) y_obs =
      {θ : ℝ | aL ≤ (Finset.univ.filter fun i : Fin n ↦ y_obs i ≤ θ).card ∧
        (Finset.univ.filter fun i : Fin n ↦ y_obs i ≤ θ).card ≤ aU} := by
  ext θ; simp only [mem_genReproConfidenceSet_iff, mem_univ, true_and, quantileEq_def, sub_eq_zero,
    mem_Icc, mem_ofPred_eq]
  refine ⟨fun ⟨u, _, heq, haL, haU⟩ ↦ ?_, fun ⟨haL, haU⟩ ↦ ?_⟩
  · have hnat : (Finset.univ.filter fun i : Fin n ↦ y_obs i ≤ θ).card = ∑ i : Fin n, u i := by
      exact_mod_cast heq
    exact ⟨hnat ▸ haL, hnat ▸ haU⟩
  · have hle_n : (Finset.univ.filter fun i : Fin n ↦ y_obs i ≤ θ).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    obtain ⟨u, hu, hsum⟩ := exists_bernoulliAuxSet_sum_eq hle_n
    exact ⟨u, hu, by exact_mod_cast hsum.symm, hsum.symm ▸ haL, hsum.symm ▸ haU⟩

/-- Order-statistic interval identity `[y_{(aL - 1)}, y_{(aU)})` when `1 ≤ aL ≤ aU < n`. -/
theorem genReproConfidenceSet_quantileEq_eq_Ico_orderStatistic {n aL aU : ℕ}
    (haL : 1 ≤ aL) (haLU : aL ≤ aU) (haU : aU < n) (y_obs : Fin n → ℝ) :
    genReproConfidenceSet univ (bernoulliAuxSet n) quantileEq
      (fun u _ ↦ ∑ i : Fin n, u i) (fun _ ↦ Icc aL aU) y_obs =
      Ico (TauCeti.orderStatistic ⟨aL - 1, by omega⟩ y_obs)
        (TauCeti.orderStatistic ⟨aU, haU⟩ y_obs) := by
  rw [genReproConfidenceSet_quantileEq_eq]; ext θ
  simp only [mem_ofPred_eq, mem_Ico, TauCeti.orderStatistic_le_iff, ← not_le (b := θ)]; omega

/-- Exact finite-sample distribution-free coverage of the quantile generalized repro set. -/
theorem measureReal_mem_quantile_genReproConfidenceSet_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n aL aU : ℕ} {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hY : ∀ i, Measurable (Y i))
    {θ₀ ζ α : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) (hcdf : ∀ i, P.real {ω | Y i ω ≤ θ₀} = ζ)
    (hmass : α ≤ binomialIntervalMass n ζ aL aU) :
    α ≤ P.real {ω | θ₀ ∈ genReproConfidenceSet univ (bernoulliAuxSet n) quantileEq
      (fun u _ ↦ ∑ i : Fin n, u i) (fun _ ↦ Icc aL aU) (fun i ↦ Y i ω)} := by
  let U_rv : Ω → Fin n → ℕ := fun ω i ↦ if Y i ω ≤ θ₀ then 1 else 0
  have hU : ∀ ω, U_rv ω ∈ bernoulliAuxSet n := fun _ _ ↦ by dsimp [U_rv]; split_ifs <;> omega
  have hg : ∀ ω, quantileEq (fun i ↦ Y i ω) θ₀ (U_rv ω) = 0 := fun ω ↦ by
    rw [quantileEq_def, Finset.card_filter]; push_cast
    simp only [U_rv, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sub_self]
  let p : I := ⟨ζ, hζ⟩
  have hlaw : HasLaw (fun ω ↦ ∑ i : Fin n, U_rv ω i) Bin(n, p) P :=
    hasLaw_sum_indicator_le hindep hY p hcdf
  have hB_prob : P.real {ω | (∑ i : Fin n, U_rv ω i) ∈ Icc aL aU} =
      binomialIntervalMass n ζ aL aU := by
    have hpre : {ω | (∑ i : Fin n, U_rv ω i) ∈ Icc aL aU} =
        (fun ω ↦ ∑ i : Fin n, U_rv ω i) ⁻¹' Icc aL aU := rfl
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc,
      hlaw.map_eq, binomial_real_Icc, binomialIntervalMass_def]
  exact measureReal_mem_genReproConfidenceSet_ge P (mem_univ θ₀) hU hg (hB_prob ▸ hmass)

/-- Exact finite-sample coverage of the order-statistic quantile interval `[Y_{(aL - 1)}, Y_{(aU)})`
when `1 ≤ aL ≤ aU < n` and `[aL, aU]` has `Binomial(n, ζ)` mass at least `α`. -/
theorem measureReal_mem_quantile_orderStatistic_Ico_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n aL aU : ℕ}
    (haL : 1 ≤ aL) (haLU : aL ≤ aU) (haU : aU < n) {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hY : ∀ i, Measurable (Y i))
    {θ₀ ζ α : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) (hcdf : ∀ i, P.real {ω | Y i ω ≤ θ₀} = ζ)
    (hmass : α ≤ binomialIntervalMass n ζ aL aU) :
    α ≤ P.real {ω | θ₀ ∈ Ico (TauCeti.orderStatistic ⟨aL - 1, by omega⟩ fun i ↦ Y i ω)
      (TauCeti.orderStatistic ⟨aU, haU⟩ fun i ↦ Y i ω)} := by
  simpa only [genReproConfidenceSet_quantileEq_eq_Ico_orderStatistic haL haLU haU] using
    measureReal_mem_quantile_genReproConfidenceSet_ge P hindep hY hζ hcdf hmass

end Papers.arxiv_2206_06421
