module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2210_09080.Defs

import Mathlib.Probability.StrongLaw
import Papers.arxiv_2210_09080.MarkovProjections

/-!
# Log-Ratio Geometric and Stratified Average Treatment Effects and Identifiability

This module formalizes the identifiability framework and geometric / stratified log-ratio average
treatment effects (ATEs) of Chapter 7 (`log_ratios/*`) of `arXiv:2210.09080v1` under standard Lean
axioms: full-data vs. observed-data models, commutative-diagram identifiability, support invariance
(`NoSpontaneousGeneration`, `NoCensoring`), geometric and stratified ATEs, conditional marginal
invariance under independent initial counts, consistency, and finite-sample oracle discrepancy.

## Main declarations

* `Papers.«arxiv-2210.09080».obsMarginal`, `Papers.«arxiv-2210.09080».IsIdentifiableOver`,
  `Papers.«arxiv-2210.09080».NoSpontaneousGeneration`, `Papers.«arxiv-2210.09080».NoCensoring`,
  `Papers.«arxiv-2210.09080».strainSupport_eq_realSupport_iff`: full-to-observed projection,
  identifiability, and support invariance.
* `Papers.«arxiv-2210.09080».fullGeomATE`, `Papers.«arxiv-2210.09080».obsGeomATE`,
  `Papers.«arxiv-2210.09080».sampleGeomATE`, `Papers.«arxiv-2210.09080».oracleSampleGeomATE`,
  `Papers.«arxiv-2210.09080».stratifiedFullATE`, `Papers.«arxiv-2210.09080».stratifiedObsATE`,
  `Papers.«arxiv-2210.09080».stratifiedSampleATE`: geometric and stratified ATEs.
* `Papers.«arxiv-2210.09080».cond_strainSupport_eq_div_posProb`,
  `Papers.«arxiv-2210.09080».integral_comp_eval_cond_strainSupport_mem_eq`,
  `Papers.«arxiv-2210.09080».fullGeomATE_eq_obsGeomATE`,
  `Papers.«arxiv-2210.09080».stratifiedFullATE_eq_stratifiedObsATE`,
  `Papers.«arxiv-2210.09080».tendstoInMeasure_sampleGeomATE`,
  `Papers.«arxiv-2210.09080».exists_oracleSampleGeomATE_ne_sampleGeomATE`: marginal invariance,
  identifiability, consistency, and finite-sample oracle non-coincidence.

## Source correspondence

* `log_ratios/observed_estimands.tex:4–93`, `log_ratios/identifiability.tex:7–260`,
  `log_ratios/estimand_definitions.tex:11–93`, `log_ratios/confounding.tex:8–61`,
  `log_ratios/estimator_definitions.tex:1–55`, `log_ratios/representatives.tex:11`.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2210_09080
open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology
noncomputable section

/-! ### 1. Full vs. Observed Data Models, Identifiability Diagram, and Support Invariance -/
section ModelsAndSupport

/-- Observed marginal `PF.map Prod.snd` on terminal abundances (`observed_estimands.tex:4`). -/
def obsMarginal {ι : Type*} (PF : Measure ((ι → ℕ) × (ι → ℝ))) : Measure (ι → ℝ) := PF.map Prod.snd
theorem obsMarginal_def {ι : Type*} (PF : Measure ((ι → ℕ) × (ι → ℝ))) :
    obsMarginal PF = PF.map Prod.snd := (rfl)
/-- Commutative-diagram identifiability of `psiF` via `psiO` over `MF` (`fig:identifiability`). -/
def IsIdentifiableOver {ι : Type*} (MF : Set (Measure ((ι → ℕ) × (ι → ℝ))))
    (psiF : Measure ((ι → ℕ) × (ι → ℝ)) → ℝ) (psiO : Measure (ι → ℝ) → ℝ) : Prop :=
  ∀ PF ∈ MF, psiF PF = psiO (obsMarginal PF)
@[simp, grind =] theorem isIdentifiableOver_iff {ι : Type*}
    {MF : Set (Measure ((ι → ℕ) × (ι → ℝ)))}
    {psiF : Measure ((ι → ℕ) × (ι → ℝ)) → ℝ} {psiO : Measure (ι → ℝ) → ℝ} :
    IsIdentifiableOver MF psiF psiO ↔ ∀ PF ∈ MF, psiF PF = psiO (obsMarginal PF) := Iff.rfl
/-- Binary presence indicator `𝕀{y s > 0} ∈ {0, 1}` (`log_ratios/identifiability.tex:7`). -/
def realPresence {ι : Type*} (y : ι → ℝ) (s : ι) : ℕ := if 0 < y s then 1 else 0
theorem realPresence_def {ι : Type*} (y : ι → ℝ) (s : ι) :
    realPresence y s = if 0 < y s then 1 else 0 := (rfl)
/-- Binary terminal strain-presence vector `s ↦ realPresence y s` (`identifiability.tex:7`). -/
def realPresenceVec {ι : Type*} (y : ι → ℝ) : ι → ℕ := realPresence y
theorem realPresenceVec_def {ι : Type*} (y : ι → ℝ) : realPresenceVec y = realPresence y := (rfl)
private lemma measurable_realPresenceVec {ι : Type*} : Measurable (realPresenceVec (ι := ι)) :=
  measurable_pi_iff.mpr fun s ↦
    measurable_const.ite (measurableSet_Ioi.preimage (measurable_pi_apply s)) measurable_const

variable {ι : Type*} [Fintype ι]
@[simp] theorem realPresence_eq_one_iff {y : ι → ℝ} {s : ι} :
    realPresence y s = 1 ↔ s ∈ realSupport y := by simp [realPresence]
@[simp] theorem realPresence_eq_zero_iff {y : ι → ℝ} {s : ι} :
    realPresence y s = 0 ↔ s ∉ realSupport y := by simp [realPresence]
@[simp] theorem strainSupport_realPresenceVec (y : ι → ℝ) :
    strainSupport (realPresenceVec y) = realSupport y := by
  ext s; by_cases h : 0 < y s <;> simp [realPresenceVec, realPresence, h]

/-- Two count vectors share the same support iff their binary presence vectors coincide. -/
theorem strainSupport_eq_iff_strainPresenceVec_eq {k₁ k₂ : ι → ℕ} :
    strainSupport k₁ = strainSupport k₂ ↔ strainPresenceVec k₁ = strainPresenceVec k₂ := by
  refine ⟨fun h ↦ funext fun s ↦ ?_, fun h ↦ ?_⟩
  · by_cases hs : s ∈ strainSupport k₁ <;> [have hs₂ := h ▸ hs; have hs₂ : s ∉ _ := h ▸ hs]
    · rw [strainPresenceVec_def, strainPresenceVec_def, strainPresence_eq_one_iff.mpr hs,
        strainPresence_eq_one_iff.mpr hs₂]
    · rw [strainPresenceVec_def, strainPresenceVec_def, strainPresence_eq_zero_iff.mpr hs,
        strainPresence_eq_zero_iff.mpr hs₂]
  · rw [← strainSupport_strainPresenceVec k₁, ← strainSupport_strainPresenceVec k₂, h]

/-- Initial and terminal supports agree iff their binary presence vectors agree. -/
theorem strainSupport_eq_realSupport_iff_presenceVec_eq {k : ι → ℕ} {y : ι → ℝ} :
    strainSupport k = realSupport y ↔ strainPresenceVec k = realPresenceVec y := by
  have h : strainPresenceVec (realPresenceVec y) = realPresenceVec y := by
    ext s; by_cases hy : 0 < y s <;>
      simp [strainPresenceVec_def, realPresenceVec_def, strainPresence_def, realPresence_def, hy]
  rw [← strainSupport_realPresenceVec, strainSupport_eq_iff_strainPresenceVec_eq, h]

/-- No spontaneous generation (`log_ratios/identifiability.tex:25`, `eq:no_spont_gener`). -/
def NoSpontaneousGeneration (k : ι → ℕ) (y : ι → ℝ) : Prop := realSupport y ⊆ strainSupport k
@[simp, grind =] theorem noSpontaneousGeneration_iff {k : ι → ℕ} {y : ι → ℝ} :
    NoSpontaneousGeneration k y ↔ realSupport y ⊆ strainSupport k := Iff.rfl
/-- No censoring (`log_ratios/identifiability.tex:39`, `eq:no_censoring`). -/
def NoCensoring (k : ι → ℕ) (y : ι → ℝ) : Prop := strainSupport k ⊆ realSupport y
@[simp, grind =] theorem noCensoring_iff {k : ι → ℕ} {y : ι → ℝ} :
    NoCensoring k y ↔ strainSupport k ⊆ realSupport y := Iff.rfl

/-- Support invariance holds iff both no spontaneous generation and no censoring hold
(`log_ratios/identifiability.tex:14–40`, `eq:Identifiability_of_support`). -/
theorem strainSupport_eq_realSupport_iff {k : ι → ℕ} {y : ι → ℝ} :
    strainSupport k = realSupport y ↔ NoSpontaneousGeneration k y ∧ NoCensoring k y :=
  ⟨fun h ↦ ⟨h.symm.subset, h.subset⟩, fun ⟨h₁, h₂⟩ ↦ Finset.Subset.antisymm h₂ h₁⟩

end ModelsAndSupport

/-! ### 2. Geometric and Stratified Average Treatment Effects -/

section CovariateProjections
variable {ι : Type*}

/-- Disjointness of gluttonous treatment and control support families
(`estimand_definitions.tex:11`). -/
theorem disjoint_gluttonousTreatmentSet_gluttonousControlSet (s₁ s₂ : ι) :
    Disjoint (gluttonousTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) :=
  Set.disjoint_left.mpr fun _ hT hC ↦
    (mem_gluttonousControlSet.mp hC).2 (mem_gluttonousTreatmentSet.mp hT).1
/-- Disjointness of picky treatment and gluttonous control support families. -/
theorem disjoint_pickyTreatmentSet_gluttonousControlSet [DecidableEq ι] (s₁ s₂ : ι) :
    Disjoint (pickyTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) :=
  (disjoint_gluttonousTreatmentSet_gluttonousControlSet s₁ s₂).mono_left
    (pickyTreatmentSet_subset_gluttonous s₁ s₂)
/-- Disjointness of gluttonous treatment and picky control support families when `s₁ ≠ s₂`. -/
theorem disjoint_gluttonousTreatmentSet_pickyControlSet {s₁ s₂ : ι} (h : s₁ ≠ s₂) :
    Disjoint (gluttonousTreatmentSet s₁ s₂) (pickyControlSet s₂) :=
  (disjoint_gluttonousTreatmentSet_gluttonousControlSet s₁ s₂).mono_right
    (pickyControlSet_subset_gluttonous h)
/-- Disjointness of picky treatment and picky control support families when `s₁ ≠ s₂`. -/
theorem disjoint_pickyTreatmentSet_pickyControlSet [DecidableEq ι] {s₁ s₂ : ι} (h : s₁ ≠ s₂) :
    Disjoint (pickyTreatmentSet s₁ s₂) (pickyControlSet s₂) :=
  (disjoint_gluttonousTreatmentSet_gluttonousControlSet s₁ s₂).mono
    (pickyTreatmentSet_subset_gluttonous s₁ s₂) (pickyControlSet_subset_gluttonous h)

/-- Binary initial presence vector `S^{\{s₁, s₂\}^c}(0)` of third strains `s ≠ s₁, s₂`
(`log_ratios/confounding.tex:20–23`). -/
def otherStrainsPresence (s₁ s₂ : ι) (k : ι → ℕ) : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2 :=
  fun s ↦ if 0 < k s.1 then 1 else 0
theorem otherStrainsPresence_def (s₁ s₂ : ι) (k : ι → ℕ) :
    otherStrainsPresence s₁ s₂ k = fun s ↦ if 0 < k s.1 then 1 else 0 := (rfl)
/-- Binary terminal presence vector `S^{\{s₁, s₂\}^c}(t)` of third strains `s ≠ s₁, s₂`
(`log_ratios/observed_estimands.tex:79–93`). -/
def obsOtherStrainsPresence (s₁ s₂ : ι) (y : ι → ℝ) : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2 :=
  fun s ↦ if 0 < y s.1 then 1 else 0
theorem obsOtherStrainsPresence_def (s₁ s₂ : ι) (y : ι → ℝ) :
    obsOtherStrainsPresence s₁ s₂ y = fun s ↦ if 0 < y s.1 then 1 else 0 := (rfl)
end CovariateProjections

section GeometricAndStratifiedATEs
private lemma fin2_eq_zero_of_ne_one {v : Fin 2} (h : v ≠ 1) : v = 0 := by
  fin_cases v <;> [rfl; exact (h rfl).elim]
variable {ι : Type*} [Fintype ι]

/-- Full-data geometric ATE (`log_ratios/identifiability.tex:118`, `eq:lrestimand_geom`). -/
def fullGeomATE (s₂ : ι) (OT OC : Set (Finset ι)) (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  (∫ ω, Real.log (ω.2 s₂ / (ω.1 s₂ : ℝ)) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) -
    ∫ ω, Real.log (ω.2 s₂ / (ω.1 s₂ : ℝ)) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])
theorem fullGeomATE_def (s₂ : ι) (OT OC : Set (Finset ι)) (PF : Measure ((ι → ℕ) × (ι → ℝ))) :
    fullGeomATE s₂ OT OC PF =
      (∫ ω, Real.log (ω.2 s₂ / (ω.1 s₂ : ℝ)) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) -
        ∫ ω, Real.log (ω.2 s₂ / (ω.1 s₂ : ℝ)) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]) := (rfl)

/-- Observed-data geometric ATE (`observed_estimands.tex:15–51`, `eq:geom_simplify_part_ii`). -/
def obsGeomATE (s₂ : ι) (OT OC : Set (Finset ι)) (PO : Measure (ι → ℝ)) : ℝ :=
  (∫ y, Real.log (y s₂) ∂(PO[|{y | realSupport y ∈ OT}])) -
    ∫ y, Real.log (y s₂) ∂(PO[|{y | realSupport y ∈ OC}])
theorem obsGeomATE_def (s₂ : ι) (OT OC : Set (Finset ι)) (PO : Measure (ι → ℝ)) :
    obsGeomATE s₂ OT OC PO =
      (∫ y, Real.log (y s₂) ∂(PO[|{y | realSupport y ∈ OT}])) -
        ∫ y, Real.log (y s₂) ∂(PO[|{y | realSupport y ∈ OC}]) := (rfl)

/-- Observed-data plugin estimator for the geometric ATE (`eq:lrestimator_geom`). -/
def sampleGeomATE {δ : Type*} (s₂ : ι) (OT OC : Set (Finset ι)) (S : Finset δ)
    (y : δ → ι → ℝ) : ℝ :=
  have := Classical.propDecidable
  condSampleMean (fun d ↦ Real.log (y d s₂)) (S.filter fun d ↦ realSupport (y d) ∈ OT) -
    condSampleMean (fun d ↦ Real.log (y d s₂)) (S.filter fun d ↦ realSupport (y d) ∈ OC)
theorem sampleGeomATE_def {δ : Type*} (s₂ : ι) (OT OC : Set (Finset ι))
    [DecidablePred (· ∈ OT)] [DecidablePred (· ∈ OC)] (S : Finset δ) (y : δ → ι → ℝ) :
    sampleGeomATE s₂ OT OC S y =
      condSampleMean (fun d ↦ Real.log (y d s₂)) (S.filter fun d ↦ realSupport (y d) ∈ OT) -
        condSampleMean (fun d ↦ Real.log (y d s₂))
          (S.filter fun d ↦ realSupport (y d) ∈ OC) := by
  dsimp only [sampleGeomATE]
  refine congrArg₂ (· - ·) (congrArg _ ?_) (congrArg _ ?_) <;>
    exact Finset.filter_congr_decidable _ _ _

/-- Full-data oracle plugin estimator `\hat{Ψ}^F` (`log_ratios/identifiability.tex:160–169`). -/
def oracleSampleGeomATE {δ : Type*} (s₂ : ι) (OT OC : Set (Finset ι)) (S : Finset δ)
    (w : δ → (ι → ℕ) × (ι → ℝ)) : ℝ :=
  have := Classical.propDecidable
  condSampleMean (fun d ↦ Real.log ((w d).2 s₂ / ((w d).1 s₂ : ℝ)))
      (S.filter fun d ↦ strainSupport (w d).1 ∈ OT) -
    condSampleMean (fun d ↦ Real.log ((w d).2 s₂ / ((w d).1 s₂ : ℝ)))
      (S.filter fun d ↦ strainSupport (w d).1 ∈ OC)
theorem oracleSampleGeomATE_def {δ : Type*} (s₂ : ι) (OT OC : Set (Finset ι))
    [DecidablePred (· ∈ OT)] [DecidablePred (· ∈ OC)] (S : Finset δ)
    (w : δ → (ι → ℕ) × (ι → ℝ)) :
    oracleSampleGeomATE s₂ OT OC S w =
      condSampleMean (fun d ↦ Real.log ((w d).2 s₂ / ((w d).1 s₂ : ℝ)))
          (S.filter fun d ↦ strainSupport (w d).1 ∈ OT) -
        condSampleMean (fun d ↦ Real.log ((w d).2 s₂ / ((w d).1 s₂ : ℝ)))
          (S.filter fun d ↦ strainSupport (w d).1 ∈ OC) := by
  dsimp only [oracleSampleGeomATE]
  refine congrArg₂ (· - ·) (congrArg _ ?_) (congrArg _ ?_) <;>
    exact Finset.filter_congr_decidable _ _ _

/-- Full-data picky/picky geometric ATE (`eq:lr_estimand_picky_defns_geom_picky_picky`). -/
def fullGeomATEPickyPicky [DecidableEq ι] (s₁ s₂ : ι) (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  fullGeomATE s₂ (pickyTreatmentSet s₁ s₂) (pickyControlSet s₂) PF
/-- Full-data picky/gluttonous geometric ATE
(`eq:lr_estimand_picky_defns_geom_picky_gluttonous`). -/
def fullGeomATEPickyGluttonous [DecidableEq ι] (s₁ s₂ : ι)
    (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  fullGeomATE s₂ (pickyTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) PF
/-- Full-data gluttonous/picky geometric ATE
(`eq:lr_estimand_picky_defns_geom_gluttonous_picky`). -/
def fullGeomATEGluttonousPicky (s₁ s₂ : ι) (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  fullGeomATE s₂ (gluttonousTreatmentSet s₁ s₂) (pickyControlSet s₂) PF
/-- Full-data gluttonous/gluttonous geometric ATE. -/
def fullGeomATEGluttonousGluttonous (s₁ s₂ : ι) (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  fullGeomATE s₂ (gluttonousTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) PF
/-- Observed picky/picky geometric ATE (`eq:lr_estimand_observed_picky_defns_geom_picky_picky`). -/
def obsGeomATEPickyPicky [DecidableEq ι] (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) : ℝ :=
  obsGeomATE s₂ (pickyTreatmentSet s₁ s₂) (pickyControlSet s₂) PO
/-- Observed picky/gluttonous geometric ATE. -/
def obsGeomATEPickyGluttonous [DecidableEq ι] (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) : ℝ :=
  obsGeomATE s₂ (pickyTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) PO
/-- Observed gluttonous/picky geometric ATE. -/
def obsGeomATEGluttonousPicky (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) : ℝ :=
  obsGeomATE s₂ (gluttonousTreatmentSet s₁ s₂) (pickyControlSet s₂) PO
/-- Observed gluttonous/gluttonous geometric ATE. -/
def obsGeomATEGluttonousGluttonous (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) : ℝ :=
  obsGeomATE s₂ (gluttonousTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) PO
/-- Sample picky/picky geometric ATE (`eq:lr_estimator_picky_defns_geom_picky_picky`). -/
def sampleGeomATEPickyPicky [DecidableEq ι] {δ : Type*} (s₁ s₂ : ι) (S : Finset δ)
    (y : δ → ι → ℝ) : ℝ := sampleGeomATE s₂ (pickyTreatmentSet s₁ s₂) (pickyControlSet s₂) S y
/-- Sample picky/gluttonous geometric ATE. -/
def sampleGeomATEPickyGluttonous [DecidableEq ι] {δ : Type*} (s₁ s₂ : ι) (S : Finset δ)
    (y : δ → ι → ℝ) : ℝ :=
  sampleGeomATE s₂ (pickyTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) S y
/-- Sample gluttonous/picky geometric ATE. -/
def sampleGeomATEGluttonousPicky {δ : Type*} (s₁ s₂ : ι) (S : Finset δ) (y : δ → ι → ℝ) : ℝ :=
  sampleGeomATE s₂ (gluttonousTreatmentSet s₁ s₂) (pickyControlSet s₂) S y
/-- Sample gluttonous/gluttonous geometric ATE. -/
def sampleGeomATEGluttonousGluttonous {δ : Type*} (s₁ s₂ : ι) (S : Finset δ)
    (y : δ → ι → ℝ) : ℝ :=
  sampleGeomATE s₂ (gluttonousTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) S y

private def stratumSubSupport [DecidableEq ι] (s₁ s₂ : ι)
    (b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2) : Finset ι :=
  (Finset.univ.filter fun s ↦ b s = 1).map ⟨Subtype.val, Subtype.val_injective⟩
private lemma mem_stratumSubSupport [DecidableEq ι] {s₁ s₂ : ι}
    {b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2} (u : {s : ι // s ≠ s₁ ∧ s ≠ s₂}) :
    u.1 ∈ stratumSubSupport s₁ s₂ b ↔ b u = 1 := by simp [stratumSubSupport]

/-- Support finset for treatment (`s₁, s₂` present) in third-strain covariate stratum `b`
(`log_ratios/estimand_definitions.tex:84–93`, `log_ratios/identifiability.tex:62`). -/
def stratumTreatmentSupport [DecidableEq ι] (s₁ s₂ : ι)
    (b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2) : Finset ι :=
  insert s₁ (insert s₂ (stratumSubSupport s₁ s₂ b))
/-- Support finset for control (`s₁` absent, `s₂` present) in third-strain covariate stratum `b`
(`log_ratios/estimand_definitions.tex:84–93`, `log_ratios/identifiability.tex:62`). -/
def stratumControlSupport [DecidableEq ι] (s₁ s₂ : ι)
    (b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2) : Finset ι :=
  insert s₂ (stratumSubSupport s₁ s₂ b)

@[simp] theorem mem_stratumTreatmentSupport_self_right [DecidableEq ι] (s₁ s₂ : ι)
    (b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2) : s₂ ∈ stratumTreatmentSupport s₁ s₂ b := by
  simp [stratumTreatmentSupport]
@[simp] theorem mem_stratumControlSupport_self_right [DecidableEq ι] (s₁ s₂ : ι)
    (b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2) : s₂ ∈ stratumControlSupport s₁ s₂ b := by
  simp [stratumControlSupport]

private lemma otherStrainsPresence_eq_iff [DecidableEq ι] {s₁ s₂ : ι} {k : ι → ℕ}
    {b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2} :
    otherStrainsPresence s₁ s₂ k = b ↔ ∀ u : {s : ι // s ≠ s₁ ∧ s ≠ s₂},
      u.1 ∈ strainSupport k ↔ u.1 ∈ stratumSubSupport s₁ s₂ b := by
  rw [funext_iff]; refine forall_congr' fun u ↦ ?_
  rw [mem_strainSupport, mem_stratumSubSupport, otherStrainsPresence_def]; dsimp only
  by_cases hk : 0 < k u.1 <;> [simp [hk, eq_comm]; simp only [hk, ↓reduceIte, false_iff]]
  exact ⟨fun h0 h1 ↦ absurd (h0.trans h1) (by decide), fun h ↦ (fin2_eq_zero_of_ne_one h).symm⟩

theorem strainSupport_eq_stratumTreatmentSupport_iff [DecidableEq ι] {s₁ s₂ : ι} {k : ι → ℕ}
    {b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2} :
    strainSupport k = stratumTreatmentSupport s₁ s₂ b ↔
      strainPresence k s₁ = 1 ∧ strainPresence k s₂ = 1 ∧ otherStrainsPresence s₁ s₂ k = b := by
  rw [Finset.ext_iff, strainPresence_eq_one_iff, strainPresence_eq_one_iff,
    otherStrainsPresence_eq_iff]
  refine ⟨fun h ↦ ⟨(h s₁).mpr (by simp [stratumTreatmentSupport]),
      (h s₂).mpr (by simp [stratumTreatmentSupport]),
      fun u ↦ by simpa [stratumTreatmentSupport, u.2.1, u.2.2] using h u.1⟩,
    fun ⟨h₁, h₂, hu⟩ s ↦ ?_⟩
  by_cases hs₁ : s = s₁; · subst hs₁; simp [stratumTreatmentSupport, h₁]
  by_cases hs₂ : s = s₂; · subst hs₂; simp [stratumTreatmentSupport, h₂]
  simpa [stratumTreatmentSupport, hs₁, hs₂] using hu ⟨s, hs₁, hs₂⟩

theorem strainSupport_eq_stratumControlSupport_iff [DecidableEq ι] {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    {k : ι → ℕ} {b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2} :
    strainSupport k = stratumControlSupport s₁ s₂ b ↔
      strainPresence k s₁ = 0 ∧ strainPresence k s₂ = 1 ∧ otherStrainsPresence s₁ s₂ k = b := by
  have hs₁_not : s₁ ∉ stratumControlSupport s₁ s₂ b := by
    simp [stratumControlSupport, stratumSubSupport, hne]
  rw [Finset.ext_iff, strainPresence_eq_zero_iff, strainPresence_eq_one_iff,
    otherStrainsPresence_eq_iff]
  refine ⟨fun h ↦ ⟨mt (h s₁).mp hs₁_not, (h s₂).mpr (by simp [stratumControlSupport]),
      fun u ↦ by simpa [stratumControlSupport, u.2.2] using h u.1⟩, fun ⟨h₁, h₂, hu⟩ s ↦ ?_⟩
  by_cases hs₁ : s = s₁; · subst hs₁; simp [h₁, hs₁_not]
  by_cases hs₂ : s = s₂; · subst hs₂; simp [stratumControlSupport, h₂]
  simpa [stratumControlSupport, hs₂] using hu ⟨s, hs₁, hs₂⟩

/-- Picky trimming identity: the `b = 0` stratum equals `pickyTreatmentSet` and `pickyControlSet`
(`log_ratios/confounding.tex:22, 61`). -/
theorem stratumSupport_zero_eq_picky [DecidableEq ι] (s₁ s₂ : ι) :
    ({stratumTreatmentSupport s₁ s₂ 0} : Set (Finset ι)) = pickyTreatmentSet s₁ s₂ ∧
      ({stratumControlSupport s₁ s₂ 0} : Set (Finset ι)) = pickyControlSet s₂ := by
  have hsub : stratumSubSupport s₁ s₂ 0 = ∅ := by simp [stratumSubSupport]
  exact ⟨Set.ext fun Ω ↦ by simp [stratumTreatmentSupport, hsub],
    Set.ext fun Ω ↦ by simp [stratumControlSupport, hsub]⟩

/-- Stratified full-data ATE over third-strain presence strata `b`, conditioning on `s₂` presence
so `N^{(s₂)}(0) > 0` (`identifiability.tex:62`, `eq:stratified_full_data`). -/
def stratifiedFullATE [DecidableEq ι] (s₁ s₂ : ι) (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  ∑ b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2,
    fullGeomATE s₂ {stratumTreatmentSupport s₁ s₂ b} {stratumControlSupport s₁ s₂ b} PF *
      PF.real {ω | otherStrainsPresence s₁ s₂ ω.1 = b}
theorem stratifiedFullATE_def [DecidableEq ι] (s₁ s₂ : ι)
    (PF : Measure ((ι → ℕ) × (ι → ℝ))) :
    stratifiedFullATE s₁ s₂ PF = ∑ b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2,
      fullGeomATE s₂ {stratumTreatmentSupport s₁ s₂ b} {stratumControlSupport s₁ s₂ b} PF *
        PF.real {ω | otherStrainsPresence s₁ s₂ ω.1 = b} := (rfl)

/-- Stratified observed-data ATE over observed third-strain presence strata `b`
(`observed_estimands.tex:74`, `eq:stratified_observed_estimand`). -/
def stratifiedObsATE [DecidableEq ι] (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) : ℝ :=
  ∑ b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2,
    obsGeomATE s₂ {stratumTreatmentSupport s₁ s₂ b} {stratumControlSupport s₁ s₂ b} PO *
      PO.real {y | obsOtherStrainsPresence s₁ s₂ y = b}
theorem stratifiedObsATE_def [DecidableEq ι] (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) :
    stratifiedObsATE s₁ s₂ PO = ∑ b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2,
      obsGeomATE s₂ {stratumTreatmentSupport s₁ s₂ b} {stratumControlSupport s₁ s₂ b} PO *
        PO.real {y | obsOtherStrainsPresence s₁ s₂ y = b} := (rfl)

/-- Stratified plugin estimator (`estimator_definitions.tex:48`, `eq:stratified_estimator`). -/
def stratifiedSampleATE [DecidableEq ι] {δ : Type*} (s₁ s₂ : ι) (S : Finset δ)
    (y : δ → ι → ℝ) : ℝ :=
  ∑ b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2,
    sampleGeomATE s₂ {stratumTreatmentSupport s₁ s₂ b} {stratumControlSupport s₁ s₂ b} S y *
      (((S.filter fun d ↦ obsOtherStrainsPresence s₁ s₂ (y d) = b).card : ℝ) / (S.card : ℝ))
theorem stratifiedSampleATE_def [DecidableEq ι] {δ : Type*} (s₁ s₂ : ι) (S : Finset δ)
    (y : δ → ι → ℝ) :
    stratifiedSampleATE s₁ s₂ S y = ∑ b : {s : ι // s ≠ s₁ ∧ s ≠ s₂} → Fin 2,
      sampleGeomATE s₂ {stratumTreatmentSupport s₁ s₂ b} {stratumControlSupport s₁ s₂ b} S y *
        (((S.filter fun d ↦ obsOtherStrainsPresence s₁ s₂ (y d) = b).card : ℝ) /
          (S.card : ℝ)) := (rfl)

/-- When third strains are a.s. absent, `stratifiedFullATE` reduces to `fullGeomATEPickyPicky`
(`confounding.tex:8, 22, 61`). -/
theorem stratifiedFullATE_eq_pickyPicky_of_ae_zero [DecidableEq ι] (s₁ s₂ : ι)
    {PF : Measure ((ι → ℕ) × (ι → ℝ))} [IsProbabilityMeasure PF]
    (hzero : ∀ᵐ ω ∂PF, otherStrainsPresence s₁ s₂ ω.1 = 0) :
    stratifiedFullATE s₁ s₂ PF = fullGeomATEPickyPicky s₁ s₂ PF := by
  rw [stratifiedFullATE_def, Finset.sum_eq_single 0]
  · have hcongr : ({ω | otherStrainsPresence s₁ s₂ ω.1 = 0} : Set ((ι → ℕ) × (ι → ℝ))) =ᵐ[PF]
        Set.univ := by filter_upwards [hzero] with ω hω; simp [hω]
    rcases stratumSupport_zero_eq_picky s₁ s₂ with ⟨hT, hC⟩
    rw [measureReal_congr hcongr, probReal_univ, mul_one, hT, hC, fullGeomATEPickyPicky]
  · intro b _ hb
    have hcongr : ({ω | otherStrainsPresence s₁ s₂ ω.1 = b} : Set ((ι → ℕ) × (ι → ℝ))) =ᵐ[PF]
        ∅ := by filter_upwards [hzero] with ω hω; simp [hω, hb.symm]
    rw [measureReal_congr hcongr, measureReal_empty, mul_zero]
  · simp

end GeometricAndStratifiedATEs

/-! ### 3. Conditional Marginal Invariance and Geometric ATE Identifiability / Consistency -/

section IdentifiabilityProofs

private lemma cond_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {s₁ s₂ : Set α}
    (h : s₁ =ᵐ[μ] s₂) : μ[|s₁] = μ[|s₂] := by
  change (μ s₁)⁻¹ • μ.restrict s₁ = (μ s₂)⁻¹ • μ.restrict s₂
  rw [measure_congr h, Measure.restrict_congr_set h]

private lemma map_cond_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {t : Set β} (ht : MeasurableSet t) :
    (μ[|f ⁻¹' t]).map f = (μ.map f)[|t] := by
  ext s hs
  rw [Measure.map_apply hf hs, ProbabilityTheory.cond_apply (ht.preimage hf),
    ProbabilityTheory.cond_apply ht, Measure.map_apply hf ht, Measure.map_apply hf (ht.inter hs),
    Set.preimage_inter]

private lemma integral_cond_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {t : Set β} (ht : MeasurableSet t)
    {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂(μ[|f ⁻¹' t]) = ∫ y, g y ∂((μ.map f)[|t]) := by
  rw [← map_cond_preimage hf ht, integral_map hf.aemeasurable hg.aestronglyMeasurable]

/-- Strict positivity of the expectation of an a.e.-positive integrable function under a
probability measure. -/
theorem integral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hpos : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hf]
  have hsupp : Function.support f =ᵐ[μ] Set.univ := by
    filter_upwards [hpos] with x hx; simp [Function.mem_support, hx.ne']
  rw [measure_congr hsupp, measure_univ]; exact zero_lt_one

variable {ι : Type*} [Fintype ι]

/-- Measurability of the initial-support event `{ω | strainSupport ω.1 ∈ O}` on the full data
space `(ι → ℕ) × (ι → ℝ)`. -/
theorem measurableSet_fst_strainSupport_mem (O : Set (Finset ι)) :
    MeasurableSet {ω : (ι → ℕ) × (ι → ℝ) | strainSupport ω.1 ∈ O} :=
  (.of_discrete : MeasurableSet {k : ι → ℕ | strainSupport k ∈ O}).preimage measurable_fst

/-- Measurability of the terminal-support event `{y | realSupport y ∈ O}` on `ι → ℝ`. -/
theorem measurableSet_realSupport_mem (O : Set (Finset ι)) :
    MeasurableSet {y : ι → ℝ | realSupport y ∈ O} := by
  have heq : {y : ι → ℝ | realSupport y ∈ O} =
      realPresenceVec ⁻¹' {k : ι → ℕ | strainSupport k ∈ O} := by ext y; simp
  exact heq ▸ (.of_discrete : MeasurableSet _).preimage measurable_realPresenceVec

/-- Mutual independence of the initial strain-count coordinates under `hPoMuMeasure lam f`
(`log_ratios/identifiability.tex:104`). -/
theorem hPoMuMeasure_iIndepFun (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    iIndepFun (fun s (k : ι → ℕ) ↦ k s) (hPoMuMeasure lam f) := by
  rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Mutual independence of the initial strain-count coordinates under `hNBDMMeasure zeta lam f`
(`log_ratios/identifiability.tex:104`). -/
theorem hNBDMMeasure_iIndepFun [Nonempty ι] {zeta lam : ℝ} {f : ι → ℝ}
    (hzeta : 0 < zeta) (hlam : 0 ≤ lam) (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) :
    iIndepFun (fun s (k : ι → ℕ) ↦ k s) (hNBDMMeasure zeta lam f) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprob : ∀ s, IsProbabilityMeasure
      (krinsmanNBMeasure (zeta * (Fintype.card ι : ℝ) * f s) (f s * lam)) := fun s ↦ by
    have hr : 0 < zeta * (Fintype.card ι : ℝ) * f s := mul_pos (mul_pos hzeta hS) (hf_pos s)
    have hl : 0 ≤ f s * lam := mul_nonneg (hf_pos s).le hlam
    rw [krinsmanNBMeasure_def]
    exact isProbabilityMeasure_negativeBinomialMeasure hr.le (div_pos hr (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))
  rw [hNBDMMeasure_eq_hNBDMIndepMeasure hzeta hlam hf_pos hf_sum, hNBDMIndepMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Under mutually independent initial marginals, conditioned on `strainSupport k = Ω` with
`s ∈ Ω`, the conditional probability of `k s = n` (`n ≥ 1`) equals
`P₀.real {k | k s = n} / P₀.real {k | 1 ≤ k s}` (`identifiability.tex:234–260`, `eq:45`). -/
theorem cond_strainSupport_eq_div_posProb {P₀ : Measure (ι → ℕ)}
    (hindep : iIndepFun (fun i (k : ι → ℕ) ↦ k i) P₀) {Ω : Finset ι} {s : ι} (hs : s ∈ Ω)
    (hΩ : P₀ {k | strainSupport k = Ω} ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (P₀[|{k | strainSupport k = Ω}]).real {k | k s = n} =
      P₀.real {k | k s = n} / P₀.real {k | 1 ≤ k s} := by
  classical
  have hprob : IsProbabilityMeasure P₀ := hindep.isProbabilityMeasure
  let μ : ι → Measure ℕ := fun i ↦ P₀.map (fun k ↦ k i)
  have hpi : P₀ = Measure.pi μ := by
    simpa only [show (fun (k : ι → ℕ) (i : ι) ↦ k i) = id from rfl, Measure.map_id] using
      hindep.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i).aemeasurable)
  let A : ι → Set ℕ := fun i ↦ if i ∈ Ω then {m : ℕ | 1 ≤ m} else {0}
  let B : ι → Set ℕ := fun i ↦ if i = s then {n} else A i
  have hsetA : {k : ι → ℕ | strainSupport k = Ω} = Set.univ.pi A := by
    ext k; simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_strainSupport, Set.mem_univ_pi, A]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · specialize h i; split_ifs with hi
      · exact Nat.succ_le_of_lt (h.mpr hi)
      · exact Set.mem_singleton_iff.mpr (Nat.eq_zero_of_not_pos (mt h.mp hi))
    · specialize h i; split_ifs at h with hi
      · simp only [hi, iff_true]; exact h
      · simp only [hi, iff_false, not_lt]; exact Nat.le_zero.mpr (Set.mem_singleton_iff.mp h)
  have hsetB : ({k : ι → ℕ | strainSupport k = Ω} ∩ {k : ι → ℕ | k s = n}) = Set.univ.pi B := by
    rw [hsetA]; ext k; simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_ofPred_eq, B]
    refine ⟨fun ⟨hA, hks⟩ i ↦ ?_, fun hB ↦ ⟨fun i ↦ ?_, by simpa using hB s⟩⟩
    · split_ifs with his <;> [exact his ▸ hks; exact hA i]
    · specialize hB i; split_ifs at hB with his
      · subst his; simp [A, hs, Set.mem_singleton_iff.mp hB, hn]
      · exact hB
  have hμ_apply (i : ι) (E : Set ℕ) : (μ i).real E = P₀.real {k | k i ∈ E} := by
    rw [map_measureReal_apply (measurable_pi_apply i) (.of_discrete)]; rfl
  have hPA : P₀.real {k | strainSupport k = Ω} =
      P₀.real {k | 1 ≤ k s} * ∏ i ∈ Finset.univ.erase s, (μ i).real (A i) := by
    rw [hsetA, show P₀.real (Set.univ.pi A) = ∏ i : ι, (μ i).real (A i) by
      rw [hpi, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    simp [A, hs, hμ_apply]
  have hPB : P₀.real ({k | strainSupport k = Ω} ∩ {k : ι → ℕ | k s = n}) =
      P₀.real {k | k s = n} * ∏ i ∈ Finset.univ.erase s, (μ i).real (A i) := by
    rw [hsetB, show P₀.real (Set.univ.pi B) = ∏ i : ι, (μ i).real (B i) by
      rw [hpi, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    exact congrArg₂ _ (by simp [B, hμ_apply])
      (Finset.prod_congr rfl fun i hi ↦ by simp [B, Finset.ne_of_mem_erase hi])
  have hPA_ne : P₀.real {k | strainSupport k = Ω} ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hΩ (measure_ne_top P₀ _)).ne'
  have hrest_ne : (∏ i ∈ Finset.univ.erase s, (μ i).real (A i)) ≠ 0 :=
    fun h0 ↦ hPA_ne (by rw [hPA, h0, mul_zero])
  rw [measureReal_def, ProbabilityTheory.cond_apply (.of_discrete), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div, hPB, hPA,
    mul_div_mul_right _ _ hrest_ne]

/-- Conditional count distribution invariance across initial supports (`lem:probability`,
`eq:24`). -/
theorem cond_strainSupport_eq_measureReal_singleton {P₀ : Measure (ι → ℕ)}
    (hindep : iIndepFun (fun i (k : ι → ℕ) ↦ k i) P₀) {Ω : Finset ι} {s : ι} (hs : s ∈ Ω)
    (hΩ : P₀ {k | strainSupport k = Ω} ≠ 0) (hs₀ : P₀ {k | strainSupport k = {s}} ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (P₀[|{k | strainSupport k = Ω}]).real {k | k s = n} =
      (P₀[|{k | strainSupport k = {s}}]).real {k | k s = n} := by
  rw [cond_strainSupport_eq_div_posProb hindep hs hΩ hn,
    cond_strainSupport_eq_div_posProb hindep (Finset.mem_singleton_self s) hs₀ hn]

private lemma map_eval_cond_strainSupport_eq_pos {P₀ : Measure (ι → ℕ)}
    (hindep : iIndepFun (fun i (k : ι → ℕ) ↦ k i) P₀) {Ω : Finset ι} {s : ι} (hs : s ∈ Ω)
    (hΩ : P₀ {k | strainSupport k = Ω} ≠ 0) :
    (P₀[|{k | strainSupport k = Ω}]).map (fun k ↦ k s) =
      (P₀[|{k | 1 ≤ k s}]).map (fun k ↦ k s) := by
  have hprob : IsProbabilityMeasure P₀ := hindep.isProbabilityMeasure
  have hpos_ne : P₀ {k | 1 ≤ k s} ≠ 0 := fun h0 ↦
    hΩ (measure_mono_null (fun k hk ↦ Nat.succ_le_of_lt (mem_strainSupport.mp (hk ▸ hs))) h0)
  have hprob₁ : IsProbabilityMeasure (P₀[|{k | strainSupport k = Ω}]) :=
    cond_isProbabilityMeasure hΩ
  have hprob₂ : IsProbabilityMeasure (P₀[|{k | 1 ≤ k s}]) := cond_isProbabilityMeasure hpos_ne
  have hm₁ : IsProbabilityMeasure ((P₀[|{k | strainSupport k = Ω}]).map (fun k ↦ k s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply s).aemeasurable).mpr hprob₁
  have hm₂ : IsProbabilityMeasure ((P₀[|{k | 1 ≤ k s}]).map (fun k ↦ k s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply s).aemeasurable).mpr hprob₂
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def,
    map_measureReal_apply (measurable_pi_apply s) (.of_discrete),
    map_measureReal_apply (measurable_pi_apply s) (.of_discrete)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty₁ : {k : ι → ℕ | strainSupport k = Ω} ∩ ((fun k : ι → ℕ ↦ k s) ⁻¹' {0}) = ∅ := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hk; exact (mem_strainSupport.mp (hk ▸ hs)).ne'
    have hempty₂ : {k : ι → ℕ | 1 ≤ k s} ∩ ((fun k : ι → ℕ ↦ k s) ⁻¹' {0}) = ∅ := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]; omega
    simp [measureReal_def, ProbabilityTheory.cond_apply (.of_discrete), hempty₁, hempty₂]
  · have hinter : {k : ι → ℕ | 1 ≤ k s} ∩ {k : ι → ℕ | k s = n} = {k : ι → ℕ | k s = n} := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; omega
    rw [show ((fun k : ι → ℕ ↦ k s) ⁻¹' {n}) = {k : ι → ℕ | k s = n} from rfl,
      cond_strainSupport_eq_div_posProb hindep hs hΩ (Nat.succ_le_of_lt hn),
      measureReal_def (P₀[|{k | 1 ≤ k s}]), ProbabilityTheory.cond_apply (.of_discrete), hinter,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]

private lemma map_eval_cond_strainSupport_mem_eq_pos {P₀ : Measure (ι → ℕ)}
    (hindep : iIndepFun (fun i (k : ι → ℕ) ↦ k i) P₀) {O : Set (Finset ι)} {s₂ : ι}
    (hO : ∀ Ω ∈ O, s₂ ∈ Ω) (hPO : P₀ {k | strainSupport k ∈ O} ≠ 0) :
    (P₀[|{k | strainSupport k ∈ O}]).map (fun k ↦ k s₂) =
      (P₀[|{k | 1 ≤ k s₂}]).map (fun k ↦ k s₂) := by
  classical
  have hprob : IsProbabilityMeasure P₀ := hindep.isProbabilityMeasure
  refine Measure.ext_of_singleton fun n ↦ ?_
  have hpart : ∀ E : Set (ι → ℕ),
      P₀ ({k | strainSupport k ∈ O} ∩ E) =
        ∑ Ω ∈ Finset.univ.filter (· ∈ O), P₀ ({k | strainSupport k = Ω} ∩ E) := fun E ↦ by
    have hunion : {k : ι → ℕ | strainSupport k ∈ O} ∩ E =
        ⋃ Ω ∈ Finset.univ.filter (· ∈ O), ({k : ι → ℕ | strainSupport k = Ω} ∩ E) := by
      ext k; simp
    rw [hunion, measure_biUnion_finset]
    · intro Ω₁ _ Ω₂ _ hne; exact Set.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne (hk₁.1.symm.trans hk₂.1)
    · intro _ _; exact .of_discrete
  rw [Measure.map_apply (measurable_pi_apply s₂) (.of_discrete),
    Measure.map_apply (measurable_pi_apply s₂) (.of_discrete),
    ProbabilityTheory.cond_apply (.of_discrete)]
  have hsum_term (Ω : Finset ι) (hΩ_mem : Ω ∈ Finset.univ.filter (· ∈ O)) :
      P₀ ({k | strainSupport k = Ω} ∩ ((fun k : ι → ℕ ↦ k s₂) ⁻¹' {n})) =
        P₀ {k | strainSupport k = Ω} * ((P₀[|{k | 1 ≤ k s₂}]).map (fun k ↦ k s₂) {n}) := by
    by_cases hΩ0 : P₀ {k | strainSupport k = Ω} = 0
    · rw [measure_mono_null Set.inter_subset_left hΩ0, hΩ0, zero_mul]
    · have hmap_eq := congrArg (fun m : Measure ℕ ↦ m {n})
        (map_eval_cond_strainSupport_eq_pos hindep (hO Ω (Finset.mem_filter.mp hΩ_mem).2) hΩ0)
      rw [Measure.map_apply (measurable_pi_apply s₂) (.of_discrete)] at hmap_eq
      rw [← hmap_eq, mul_comm, ProbabilityTheory.cond_mul_eq_inter (.of_discrete)]
  have hO_sum : P₀ {k | strainSupport k ∈ O} =
      ∑ Ω ∈ Finset.univ.filter (· ∈ O), P₀ {k | strainSupport k = Ω} := by
    simpa using hpart Set.univ
  rw [hpart _, Finset.sum_congr rfl hsum_term, ← Finset.sum_mul, ← hO_sum, ← mul_assoc,
    ENNReal.inv_mul_cancel hPO (measure_ne_top P₀ _), one_mul,
    Measure.map_apply (measurable_pi_apply s₂) (.of_discrete)]

/-- Conditional expectation invariance on single supports (`lem:expectation`, `eq:uber_lemma`). -/
theorem integral_comp_eval_cond_strainSupport_eq {P₀ : Measure (ι → ℕ)}
    (hindep : iIndepFun (fun i (k : ι → ℕ) ↦ k i) P₀) {Ω : Finset ι} {s : ι} (hs : s ∈ Ω)
    (hΩ : P₀ {k | strainSupport k = Ω} ≠ 0) (hs₀ : P₀ {k | strainSupport k = {s}} ≠ 0)
    (φ : ℕ → ℝ) :
    ∫ k, φ (k s) ∂(P₀[|{k | strainSupport k = Ω}]) =
      ∫ k, φ (k s) ∂(P₀[|{k | strainSupport k = {s}}]) := by
  rw [← integral_map (measurable_pi_apply s).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable,
    ← integral_map (measurable_pi_apply s).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable,
    map_eval_cond_strainSupport_eq_pos hindep hs hΩ,
    map_eval_cond_strainSupport_eq_pos hindep (Finset.mem_singleton_self s) hs₀]

/-- Conditional expectation invariance on support families relative to `{s₂}`
(`lem:total_expectation`, `eq:secondly_uber_lemma`). -/
theorem integral_comp_eval_cond_strainSupport_mem_eq_singleton {P₀ : Measure (ι → ℕ)}
    (hindep : iIndepFun (fun i (k : ι → ℕ) ↦ k i) P₀) {O : Set (Finset ι)} {s₂ : ι}
    (hO : ∀ Ω ∈ O, s₂ ∈ Ω) (hPO : P₀ {k | strainSupport k ∈ O} ≠ 0)
    (hs₂ : P₀ {k | strainSupport k = {s₂}} ≠ 0) (φ : ℕ → ℝ) :
    ∫ k, φ (k s₂) ∂(P₀[|{k | strainSupport k ∈ O}]) =
      ∫ k, φ (k s₂) ∂(P₀[|{k | strainSupport k = {s₂}}]) := by
  rw [← integral_map (measurable_pi_apply s₂).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable,
    ← integral_map (measurable_pi_apply s₂).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable,
    map_eval_cond_strainSupport_mem_eq_pos hindep hO hPO,
    map_eval_cond_strainSupport_eq_pos hindep (Finset.mem_singleton_self s₂) hs₂]

/-- Conditional expectation invariance across any two support families `OT, OC` whose members all
contain `s₂` (`eq:secondly_uber_lemma_v2`). -/
theorem integral_comp_eval_cond_strainSupport_mem_eq {P₀ : Measure (ι → ℕ)}
    (hindep : iIndepFun (fun i (k : ι → ℕ) ↦ k i) P₀) {OT OC : Set (Finset ι)} {s₂ : ι}
    (hOT : ∀ Ω ∈ OT, s₂ ∈ Ω) (hOC : ∀ Ω ∈ OC, s₂ ∈ Ω)
    (hPT : P₀ {k | strainSupport k ∈ OT} ≠ 0) (hPC : P₀ {k | strainSupport k ∈ OC} ≠ 0)
    (φ : ℕ → ℝ) :
    ∫ k, φ (k s₂) ∂(P₀[|{k | strainSupport k ∈ OT}]) =
      ∫ k, φ (k s₂) ∂(P₀[|{k | strainSupport k ∈ OC}]) := by
  rw [← integral_map (measurable_pi_apply s₂).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable,
    ← integral_map (measurable_pi_apply s₂).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable,
    map_eval_cond_strainSupport_mem_eq_pos hindep hOT hPT,
    map_eval_cond_strainSupport_mem_eq_pos hindep hOC hPC]

/-- Conditional expectation invariance of `φ (ω.1 s₂)` on the full joint law `PF` across two
initial-support families `OT, OC` whose members all contain `s₂`. -/
theorem fst_cond_eq {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hindep : iIndepFun (fun s (k : ι → ℕ) ↦ k s) (PF.map Prod.fst))
    {OT OC : Set (Finset ι)} {s₂ : ι} (hOT : ∀ Ω ∈ OT, s₂ ∈ Ω) (hOC : ∀ Ω ∈ OC, s₂ ∈ Ω)
    (hPT : PF {ω | strainSupport ω.1 ∈ OT} ≠ 0) (hPC : PF {ω | strainSupport ω.1 ∈ OC} ≠ 0)
    (φ : ℕ → ℝ) :
    ∫ ω, φ (ω.1 s₂) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]) =
      ∫ ω, φ (ω.1 s₂) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]) := by
  have hP0T : (PF.map Prod.fst) {k | strainSupport k ∈ OT} ≠ 0 := by
    rwa [Measure.map_apply measurable_fst (.of_discrete)]
  have hP0C : (PF.map Prod.fst) {k | strainSupport k ∈ OC} ≠ 0 := by
    rwa [Measure.map_apply measurable_fst (.of_discrete)]
  exact (integral_cond_map measurable_fst (t := {k | strainSupport k ∈ OT}) (.of_discrete)
      (g := fun k : ι → ℕ ↦ φ (k s₂)) (.of_discrete)).trans
    ((integral_comp_eval_cond_strainSupport_mem_eq hindep hOT hOC hP0T hP0C φ).trans
      (integral_cond_map measurable_fst (t := {k | strainSupport k ∈ OC}) (.of_discrete)
        (g := fun k : ι → ℕ ↦ φ (k s₂)) (.of_discrete)).symm)

/-- Bridge transferring conditional non-nullity, integrability, and conditional expectations from
the full joint law `PF` to `obsMarginal PF` under almost-sure support invariance. -/
theorem obs_cond_bridge {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hsupp : ∀ᵐ ω ∂PF, realSupport ω.2 = strainSupport ω.1) {O : Set (Finset ι)}
    (hPO : PF {ω | strainSupport ω.1 ∈ O} ≠ 0) {g : (ι → ℝ) → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g ω.2) (PF[|{ω | strainSupport ω.1 ∈ O}])) :
    (obsMarginal PF) {y | realSupport y ∈ O} ≠ 0 ∧
      Integrable g ((obsMarginal PF)[|{y | realSupport y ∈ O}]) ∧
      ∫ y, g y ∂((obsMarginal PF)[|{y | realSupport y ∈ O}]) =
        ∫ ω, g ω.2 ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) := by
  have hae : ({ω : (ι → ℕ) × (ι → ℝ) | strainSupport ω.1 ∈ O} : Set _) =ᵐ[PF]
      {ω | realSupport ω.2 ∈ O} := by filter_upwards [hsupp] with ω hω; simp [hω]
  have hPO_obs : (obsMarginal PF) {y | realSupport y ∈ O} ≠ 0 := by
    rw [obsMarginal_def, Measure.map_apply measurable_snd (measurableSet_realSupport_mem O)]
    exact (measure_congr hae) ▸ hPO
  have hint' := hint; rw [cond_congr_ae hae] at hint'
  refine ⟨hPO_obs, ?_, ?_⟩
  · rw [obsMarginal_def, ← map_cond_preimage measurable_snd (measurableSet_realSupport_mem O)]
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable).mpr hint'
  · rw [cond_congr_ae hae, obsMarginal_def]
    exact (integral_cond_map measurable_snd (measurableSet_realSupport_mem O) hg).symm

/-- Identifiability of `fullGeomATE` from `obsMarginal PF` under mutually independent initial
marginals and a.s. support invariance (`lem:geom_simplify`, `eq:geom_simplify_part_ii`). -/
theorem fullGeomATE_eq_obsGeomATE {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hindep : iIndepFun (fun s (k : ι → ℕ) ↦ k s) (PF.map Prod.fst))
    (hsupp : ∀ᵐ ω ∂PF, realSupport ω.2 = strainSupport ω.1)
    {OT OC : Set (Finset ι)} {s₂ : ι}
    (hOT : ∀ Ω ∈ OT, s₂ ∈ Ω) (hOC : ∀ Ω ∈ OC, s₂ ∈ Ω)
    (hPT : PF {ω | strainSupport ω.1 ∈ OT} ≠ 0) (hPC : PF {ω | strainSupport ω.1 ∈ OC} ≠ 0)
    (hintT_y : Integrable (fun ω ↦ Real.log (ω.2 s₂)) (PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hintC_y : Integrable (fun ω ↦ Real.log (ω.2 s₂)) (PF[|{ω | strainSupport ω.1 ∈ OC}]))
    (hintT_k : Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hintC_k : Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OC}])) :
    fullGeomATE s₂ OT OC PF = obsGeomATE s₂ OT OC (obsMarginal PF) := by
  have hsplit : ∀ {O : Set (Finset ι)}, (∀ Ω ∈ O, s₂ ∈ Ω) → PF {ω | strainSupport ω.1 ∈ O} ≠ 0 →
      Integrable (fun ω ↦ Real.log (ω.2 s₂)) (PF[|{ω | strainSupport ω.1 ∈ O}]) →
      Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ O}]) →
      ∫ ω, Real.log (ω.2 s₂ / (ω.1 s₂ : ℝ)) ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) =
        (∫ y, Real.log (y s₂) ∂((obsMarginal PF)[|{y | realSupport y ∈ O}])) -
          ∫ ω, Real.log (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) := by
    intro O hO hPO hy hk
    have hae_log : (fun ω : (ι → ℕ) × (ι → ℝ) ↦ Real.log (ω.2 s₂ / (ω.1 s₂ : ℝ))) =ᵐ[
        PF[|{ω | strainSupport ω.1 ∈ O}]]
        fun ω ↦ Real.log (ω.2 s₂) - Real.log (ω.1 s₂ : ℝ) := by
      filter_upwards [ae_cond_mem (μ := PF) (measurableSet_fst_strainSupport_mem O),
        cond_absolutelyContinuous hsupp] with ω hω hsup
      exact Real.log_div (mem_realSupport.mp (hsup.symm ▸ hO _ hω)).ne'
        (Nat.cast_pos.mpr (mem_strainSupport.mp (hO _ hω))).ne'
    rw [integral_congr_ae hae_log, integral_sub hy hk,
      ← (obs_cond_bridge hsupp hPO (g := fun y : ι → ℝ ↦ Real.log (y s₂))
        (Real.measurable_log.comp (measurable_pi_apply s₂)) hy).2.2]
  rw [fullGeomATE_def, obsGeomATE_def, hsplit hOT hPT hintT_y hintT_k,
    hsplit hOC hPC hintC_y hintC_k,
    fst_cond_eq hindep hOT hOC hPT hPC (fun n ↦ Real.log (n : ℝ))]
  ring

/-- Identifiability of `stratifiedFullATE` via `stratifiedObsATE` under mutually independent
initial marginals and a.s. support invariance (`estimand_definitions.tex:68`,
`observed_estimands.tex:74`). -/
theorem stratifiedFullATE_eq_stratifiedObsATE [DecidableEq ι] (s₁ s₂ : ι)
    {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hindep : iIndepFun (fun s (k : ι → ℕ) ↦ k s) (PF.map Prod.fst))
    (hsupp : ∀ᵐ ω ∂PF, realSupport ω.2 = strainSupport ω.1)
    (hposT : ∀ b, PF {ω | otherStrainsPresence s₁ s₂ ω.1 = b} ≠ 0 →
      PF {ω | strainSupport ω.1 = stratumTreatmentSupport s₁ s₂ b} ≠ 0)
    (hposC : ∀ b, PF {ω | otherStrainsPresence s₁ s₂ ω.1 = b} ≠ 0 →
      PF {ω | strainSupport ω.1 = stratumControlSupport s₁ s₂ b} ≠ 0)
    (hintT_y : ∀ b, PF {ω | otherStrainsPresence s₁ s₂ ω.1 = b} ≠ 0 →
      Integrable (fun ω ↦ Real.log (ω.2 s₂))
        (PF[|{ω | strainSupport ω.1 = stratumTreatmentSupport s₁ s₂ b}]))
    (hintC_y : ∀ b, PF {ω | otherStrainsPresence s₁ s₂ ω.1 = b} ≠ 0 →
      Integrable (fun ω ↦ Real.log (ω.2 s₂))
        (PF[|{ω | strainSupport ω.1 = stratumControlSupport s₁ s₂ b}]))
    (hintT_k : ∀ b, PF {ω | otherStrainsPresence s₁ s₂ ω.1 = b} ≠ 0 →
      Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ))
        (PF[|{ω | strainSupport ω.1 = stratumTreatmentSupport s₁ s₂ b}]))
    (hintC_k : ∀ b, PF {ω | otherStrainsPresence s₁ s₂ ω.1 = b} ≠ 0 →
      Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ))
        (PF[|{ω | strainSupport ω.1 = stratumControlSupport s₁ s₂ b}])) :
    stratifiedFullATE s₁ s₂ PF = stratifiedObsATE s₁ s₂ (obsMarginal PF) := by
  rw [stratifiedFullATE_def, stratifiedObsATE_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hmeas : MeasurableSet {y : ι → ℝ | obsOtherStrainsPresence s₁ s₂ y = b} := by
    have heq : {y : ι → ℝ | obsOtherStrainsPresence s₁ s₂ y = b} =
        realPresenceVec ⁻¹' {k : ι → ℕ | otherStrainsPresence s₁ s₂ k = b} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, funext_iff, obsOtherStrainsPresence,
        otherStrainsPresence, realPresenceVec, realPresence]
      exact forall_congr' fun s ↦ by by_cases h : 0 < y s.1 <;> simp [h]
    exact heq ▸ (.of_discrete : MeasurableSet _).preimage measurable_realPresenceVec
  have hw : PF.real {ω | otherStrainsPresence s₁ s₂ ω.1 = b} =
      (obsMarginal PF).real {y | obsOtherStrainsPresence s₁ s₂ y = b} := by
    rw [obsMarginal_def, map_measureReal_apply measurable_snd hmeas]
    refine measureReal_congr ?_
    filter_upwards [hsupp] with ω hω
    have hpres : otherStrainsPresence s₁ s₂ ω.1 = obsOtherStrainsPresence s₁ s₂ ω.2 := by
      ext s
      have hs : (0 < ω.1 s.1) ↔ (0 < ω.2 s.1) := by
        rw [← mem_strainSupport, ← mem_realSupport, hω]
      simp [otherStrainsPresence_def, obsOtherStrainsPresence_def, hs]
    simp [hpres]
  by_cases hb0 : PF {ω | otherStrainsPresence s₁ s₂ ω.1 = b} = 0
  · rw [← hw, show PF.real {ω | otherStrainsPresence s₁ s₂ ω.1 = b} = 0 by
      simp [measureReal_def, hb0], mul_zero, mul_zero]
  · rw [← hw]
    exact congrArg (· * _) (fullGeomATE_eq_obsGeomATE hindep hsupp
      (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ mem_stratumTreatmentSupport_self_right s₁ s₂ b)
      (fun _ h ↦ Set.mem_singleton_iff.mp h ▸ mem_stratumControlSupport_self_right s₁ s₂ b)
      (hposT b hb0) (hposC b hb0) (hintT_y b hb0) (hintC_y b hb0) (hintT_k b hb0) (hintC_k b hb0))

/-- Strong law of large numbers for `condSampleMean` over `(Finset.range D).filter (Z d x ∈ E)`. -/
theorem tendsto_condSampleMean_filter_range_ae {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {ν : Measure α} [IsProbabilityMeasure ν]
    {Z : ℕ → Ω → α} (hLaw : ∀ d, HasLaw (Z d) ν μ) (hIndep : iIndepFun Z μ)
    {E : Set α} [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (hνE : ν E ≠ 0)
    {g : α → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g (ν[|E])) :
    ∀ᵐ x ∂μ, Tendsto
      (fun D ↦ condSampleMean (fun d ↦ g (Z d x)) ((Finset.range D).filter fun d ↦ Z d x ∈ E))
      atTop (𝓝 (∫ z, g z ∂(ν[|E]))) := by
  let U : ℕ → Ω → ℝ := fun d x ↦ E.indicator g (Z d x)
  let V : ℕ → Ω → ℝ := fun d x ↦ E.indicator (fun _ ↦ (1 : ℝ)) (Z d x)
  have hmU : Measurable (E.indicator g) := hg_meas.indicator hE
  have hmV : Measurable (E.indicator (fun _ : α ↦ (1 : ℝ))) := measurable_const.indicator hE
  have hg_rest : IntegrableOn g E ν := (integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr (measure_ne_top ν E)) (ENNReal.inv_ne_top.mpr hνE)).mp hg_int
  have hsllnU := strong_law_ae_real U
    ((hLaw 0).integrable_fun_comp ((integrable_indicator_iff hE).mpr hg_rest))
    (fun i j hij ↦ (hIndep.indepFun hij).comp hmU hmU)
    (fun i ↦ ((hLaw i).identDistrib (hLaw 0)).comp hmU)
  have hsllnV := strong_law_ae_real V
    ((hLaw 0).integrable_fun_comp ((integrable_indicator_iff hE).mpr integrableOn_const))
    (fun i j hij ↦ (hIndep.indepFun hij).comp hmV hmV)
    (fun i ↦ ((hLaw i).identDistrib (hLaw 0)).comp hmV)
  have hEV : μ[V 0] = ν.real E := by
    rw [show V 0 = E.indicator (fun _ : α ↦ (1 : ℝ)) ∘ Z 0 from rfl,
      (hLaw 0).integral_comp hmV.aestronglyMeasurable, integral_indicator hE]
    simp [measureReal_def]
  have hEU : μ[U 0] = ∫ z in E, g z ∂ν := by
    rw [show U 0 = E.indicator g ∘ Z 0 from rfl,
      (hLaw 0).integral_comp hmU.aestronglyMeasurable, integral_indicator hE]
  have hlim_eq : (∫ z in E, g z ∂ν) / ν.real E = ∫ z, g z ∂(ν[|E]) := by
    change (∫ z in E, g z ∂ν) / ν.real E = ∫ z, g z ∂((ν E)⁻¹ • ν.restrict E)
    rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, inv_mul_eq_div]
  filter_upwards [hsllnU, hsllnV] with x hxU hxV
  rw [hEU] at hxU; rw [hEV] at hxV
  have hdiv := hxU.div hxV (ENNReal.toReal_pos hνE (measure_ne_top ν E)).ne'
  rw [hlim_eq] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with D hD; simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hD), condSampleMean_def, Finset.sum_filter,
    Finset.card_filter, Nat.cast_sum]
  exact congrArg₂ (· / ·)
    (Finset.sum_congr rfl fun d _ ↦ by dsimp only [U]; by_cases hd : Z d x ∈ E <;> simp [hd])
    (Finset.sum_congr rfl fun d _ ↦ by dsimp only [V]; by_cases hd : Z d x ∈ E <;> simp [hd])

/-- Measurability of `condSampleMean` filtered over `Z d x ∈ E` on any finite index set `S`. -/
theorem measurable_condSampleMean_filter {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (S : Finset ℕ) {Z : ℕ → Ω → α} (hZ : ∀ d, Measurable (Z d)) {E : Set α}
    [DecidablePred (· ∈ E)] (hE : MeasurableSet E) {g : α → ℝ} (hg : Measurable g) :
    Measurable (fun x : Ω ↦ condSampleMean (fun d ↦ g (Z d x)) (S.filter fun d ↦ Z d x ∈ E)) := by
  have heq : (fun x : Ω ↦ condSampleMean (fun d ↦ g (Z d x)) (S.filter fun d ↦ Z d x ∈ E)) =
      fun x : Ω ↦ (∑ d ∈ S, E.indicator g (Z d x)) /
        ∑ d ∈ S, E.indicator (fun _ : α ↦ (1 : ℝ)) (Z d x) := by
    ext x; rw [condSampleMean_def, Finset.sum_filter, Finset.card_filter, Nat.cast_sum]
    exact congrArg₂ (· / ·)
      (Finset.sum_congr rfl fun d _ ↦ by by_cases hd : Z d x ∈ E <;> simp [hd])
      (Finset.sum_congr rfl fun d _ ↦ by by_cases hd : Z d x ∈ E <;> simp [hd])
  rw [heq]; exact (Finset.measurable_sum S fun d _ ↦ (hg.indicator hE).comp (hZ d)).div
    (Finset.measurable_sum S fun d _ ↦ (measurable_const.indicator hE).comp (hZ d))

/-- Strong-law a.s. consistency of both `sampleGeomATE` and `oracleSampleGeomATE` for
`fullGeomATE` across i.i.d. droplets (`identifiability.tex:154–169`, `lem:geom_simplify`). -/
theorem tendsto_ae_sampleGeomATE_and_oracle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hindep : iIndepFun (fun s (k : ι → ℕ) ↦ k s) (PF.map Prod.fst))
    (hsupp : ∀ᵐ ω ∂PF, realSupport ω.2 = strainSupport ω.1) {OT OC : Set (Finset ι)} {s₂ : ι}
    (hOT : ∀ Ω' ∈ OT, s₂ ∈ Ω') (hOC : ∀ Ω' ∈ OC, s₂ ∈ Ω')
    (hPT : PF {ω | strainSupport ω.1 ∈ OT} ≠ 0) (hPC : PF {ω | strainSupport ω.1 ∈ OC} ≠ 0)
    (hintT_y : Integrable (fun ω ↦ Real.log (ω.2 s₂)) (PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hintC_y : Integrable (fun ω ↦ Real.log (ω.2 s₂)) (PF[|{ω | strainSupport ω.1 ∈ OC}]))
    (hintT_k : Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hintC_k : Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OC}]))
    {w : ℕ → Ω → (ι → ℕ) × (ι → ℝ)} (hw_law : ∀ d, HasLaw (w d) PF μ) (hw_indep : iIndepFun w μ) :
    (∀ᵐ x ∂μ, Tendsto (fun D ↦ sampleGeomATE s₂ OT OC (Finset.range D) (fun d ↦ (w d x).2))
      atTop (𝓝 (fullGeomATE s₂ OT OC PF))) ∧
    (∀ᵐ x ∂μ, Tendsto (fun D ↦ oracleSampleGeomATE s₂ OT OC (Finset.range D) (fun d ↦ w d x))
      atTop (𝓝 (fullGeomATE s₂ OT OC PF))) := by
  classical
  have hprob_PF : IsProbabilityMeasure PF :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      hindep.isProbabilityMeasure
  have hprob_PO : IsProbabilityMeasure (obsMarginal PF) := by
    rw [obsMarginal_def]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob_PF
  have hy_law : ∀ d, HasLaw (fun x ↦ (w d x).2) (obsMarginal PF) μ :=
    fun d ↦ (hasLaw_map measurable_snd.aemeasurable).fun_comp (hw_law d)
  have hy_indep : iIndepFun (fun d x ↦ (w d x).2) μ :=
    hw_indep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hm_log_y : Measurable (fun y : ι → ℝ ↦ Real.log (y s₂)) :=
    Real.measurable_log.comp (measurable_pi_apply s₂)
  obtain ⟨hPOT, hintOT, _⟩ := obs_cond_bridge hsupp hPT hm_log_y hintT_y
  obtain ⟨hPOC, hintOC, _⟩ := obs_cond_bridge hsupp hPC hm_log_y hintC_y
  have hint_div : ∀ {O : Set (Finset ι)}, (∀ Ω' ∈ O, s₂ ∈ Ω') →
      Integrable (fun ω ↦ Real.log (ω.2 s₂)) (PF[|{ω | strainSupport ω.1 ∈ O}]) →
      Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ O}]) →
      Integrable (fun ω : (ι → ℕ) × (ι → ℝ) ↦ Real.log (ω.2 s₂ / (ω.1 s₂ : ℝ)))
        (PF[|{ω | strainSupport ω.1 ∈ O}]) := fun hO hy hk ↦
    (hy.sub hk).congr <| by
      filter_upwards [ae_cond_mem (μ := PF) (measurableSet_fst_strainSupport_mem _),
        cond_absolutelyContinuous hsupp] with ω hω hsup
      exact (Real.log_div (mem_realSupport.mp (hsup.symm ▸ hO _ hω)).ne'
        (Nat.cast_pos.mpr (mem_strainSupport.mp (hO _ hω))).ne').symm
  have hm_ratio : Measurable (fun ω : (ι → ℕ) × (ι → ℝ) ↦ Real.log (ω.2 s₂ / (ω.1 s₂ : ℝ))) :=
    Real.measurable_log.comp (((measurable_pi_apply s₂).comp measurable_snd).div
      ((measurable_of_countable fun k : ι → ℕ ↦ (k s₂ : ℝ)).comp measurable_fst))
  have hsT := tendsto_condSampleMean_filter_range_ae hy_law hy_indep
    (measurableSet_realSupport_mem OT) hPOT hm_log_y hintOT
  have hsC := tendsto_condSampleMean_filter_range_ae hy_law hy_indep
    (measurableSet_realSupport_mem OC) hPOC hm_log_y hintOC
  have hoT := tendsto_condSampleMean_filter_range_ae hw_law hw_indep
    (measurableSet_fst_strainSupport_mem OT) hPT hm_ratio (hint_div hOT hintT_y hintT_k)
  have hoC := tendsto_condSampleMean_filter_range_ae hw_law hw_indep
    (measurableSet_fst_strainSupport_mem OC) hPC hm_ratio (hint_div hOC hintC_y hintC_k)
  have hid := fullGeomATE_eq_obsGeomATE hindep hsupp hOT hOC hPT hPC hintT_y hintC_y hintT_k hintC_k
  refine ⟨?_, ?_⟩
  · filter_upwards [hsT, hsC] with x hxT hxC
    simp_rw [sampleGeomATE_def]; rw [hid, obsGeomATE_def]; exact hxT.sub hxC
  · filter_upwards [hoT, hoC] with x hxT hxC
    simp_rw [oracleSampleGeomATE_def]; rw [fullGeomATE_def]; exact hxT.sub hxC

/-- Convergence in probability (`TendstoInMeasure`) of `sampleGeomATE`, `oracleSampleGeomATE`, and
`oracleSampleGeomATE - sampleGeomATE → 0` (`identifiability.tex:154–169`, `lem:geom_simplify`). -/
theorem tendstoInMeasure_sampleGeomATE {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hindep : iIndepFun (fun s (k : ι → ℕ) ↦ k s) (PF.map Prod.fst))
    (hsupp : ∀ᵐ ω ∂PF, realSupport ω.2 = strainSupport ω.1) {OT OC : Set (Finset ι)} {s₂ : ι}
    (hOT : ∀ Ω' ∈ OT, s₂ ∈ Ω') (hOC : ∀ Ω' ∈ OC, s₂ ∈ Ω')
    (hPT : PF {ω | strainSupport ω.1 ∈ OT} ≠ 0) (hPC : PF {ω | strainSupport ω.1 ∈ OC} ≠ 0)
    (hintT_y : Integrable (fun ω ↦ Real.log (ω.2 s₂)) (PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hintC_y : Integrable (fun ω ↦ Real.log (ω.2 s₂)) (PF[|{ω | strainSupport ω.1 ∈ OC}]))
    (hintT_k : Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hintC_k : Integrable (fun ω ↦ Real.log (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OC}]))
    {w : ℕ → Ω → (ι → ℕ) × (ι → ℝ)} (hw_meas : ∀ d, Measurable (w d))
    (hw_law : ∀ d, HasLaw (w d) PF μ) (hw_indep : iIndepFun w μ) :
    TendstoInMeasure μ (fun D x ↦ sampleGeomATE s₂ OT OC (Finset.range D) (fun d ↦ (w d x).2))
      atTop (fun _ ↦ fullGeomATE s₂ OT OC PF) ∧
    TendstoInMeasure μ (fun D x ↦ oracleSampleGeomATE s₂ OT OC (Finset.range D) (fun d ↦ w d x))
      atTop (fun _ ↦ fullGeomATE s₂ OT OC PF) ∧
    TendstoInMeasure μ (fun D x ↦ oracleSampleGeomATE s₂ OT OC (Finset.range D) (fun d ↦ w d x) -
        sampleGeomATE s₂ OT OC (Finset.range D) (fun d ↦ (w d x).2))
      atTop (fun _ ↦ (0 : ℝ)) := by
  classical
  have hprob_PF : IsProbabilityMeasure PF :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      hindep.isProbabilityMeasure
  have hprob_μ : IsProbabilityMeasure μ := (hw_law 0).isProbabilityMeasure
  obtain ⟨hae_s, hae_o⟩ := tendsto_ae_sampleGeomATE_and_oracle hindep hsupp hOT hOC hPT hPC
    hintT_y hintC_y hintT_k hintC_k hw_law hw_indep
  have hm_log_y : Measurable (fun y : ι → ℝ ↦ Real.log (y s₂)) :=
    Real.measurable_log.comp (measurable_pi_apply s₂)
  have hm_s (D : ℕ) : Measurable
      (fun x ↦ sampleGeomATE s₂ OT OC (Finset.range D) (fun d ↦ (w d x).2)) := by
    simp_rw [sampleGeomATE_def]
    exact (measurable_condSampleMean_filter (Finset.range D)
        (fun d ↦ measurable_snd.comp (hw_meas d)) (measurableSet_realSupport_mem OT) hm_log_y).sub
      (measurable_condSampleMean_filter (Finset.range D)
        (fun d ↦ measurable_snd.comp (hw_meas d)) (measurableSet_realSupport_mem OC) hm_log_y)
  have hm_ratio : Measurable (fun ω : (ι → ℕ) × (ι → ℝ) ↦ Real.log (ω.2 s₂ / (ω.1 s₂ : ℝ))) :=
    Real.measurable_log.comp (((measurable_pi_apply s₂).comp measurable_snd).div
      ((measurable_of_countable fun k : ι → ℕ ↦ (k s₂ : ℝ)).comp measurable_fst))
  have hm_o (D : ℕ) : Measurable
      (fun x ↦ oracleSampleGeomATE s₂ OT OC (Finset.range D) (fun d ↦ w d x)) := by
    simp_rw [oracleSampleGeomATE_def]
    exact (measurable_condSampleMean_filter (Finset.range D) hw_meas
        (measurableSet_fst_strainSupport_mem OT) hm_ratio).sub
      (measurable_condSampleMean_filter (Finset.range D) hw_meas
        (measurableSet_fst_strainSupport_mem OC) hm_ratio)
  refine ⟨tendstoInMeasure_of_tendsto_ae (fun D ↦ (hm_s D).aestronglyMeasurable) hae_s,
    tendstoInMeasure_of_tendsto_ae (fun D ↦ (hm_o D).aestronglyMeasurable) hae_o,
    tendstoInMeasure_of_tendsto_ae (fun D ↦ ((hm_o D).sub (hm_s D)).aestronglyMeasurable) ?_⟩
  filter_upwards [hae_o, hae_s] with x hxo hxs; simpa using hxo.sub hxs

/-- Finite-sample multiple-representatives witness where `realSupport = strainSupport` on every
droplet and per-cell growth is `2`, yet `oracleSampleGeomATE ≠ sampleGeomATE`
(`identifiability.tex:162`, `representatives.tex:11`). -/
theorem exists_oracleSampleGeomATE_ne_sampleGeomATE :
    ∃ w : Fin 2 → (Fin 2 → ℕ) × (Fin 2 → ℝ),
      (∀ d, realSupport (w d).2 = strainSupport (w d).1) ∧
      oracleSampleGeomATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1) Finset.univ w =
        0 ∧
      sampleGeomATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1) Finset.univ
        (fun d ↦ (w d).2) = -Real.log 2 ∧
      oracleSampleGeomATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1) Finset.univ w ≠
        sampleGeomATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1) Finset.univ
          (fun d ↦ (w d).2) := by
  classical
  let w : Fin 2 → (Fin 2 → ℕ) × (Fin 2 → ℝ) := ![(![1, 1], ![2, 2]), (![0, 2], ![0, 4])]
  have hsupp : ∀ d, realSupport (w d).2 = strainSupport (w d).1 := fun d ↦ by
    fin_cases d <;> ext s <;> fin_cases s <;> simp [w]
  have hT1 : (Finset.univ.filter fun d : Fin 2 ↦
      strainSupport (w d).1 ∈ pickyTreatmentSet (0 : Fin 2) 1) = {0} := by
    ext d; fin_cases d <;> simp [w, Finset.ext_iff, Fin.forall_fin_two]
  have hC1 : (Finset.univ.filter fun d : Fin 2 ↦
      strainSupport (w d).1 ∈ pickyControlSet (1 : Fin 2)) = {1} := by
    ext d; fin_cases d <;> simp [w, Finset.ext_iff, Fin.forall_fin_two]
  have hT2 : (Finset.univ.filter fun d : Fin 2 ↦
      realSupport (w d).2 ∈ pickyTreatmentSet (0 : Fin 2) 1) = {0} := by simp_rw [hsupp, hT1]
  have hC2 : (Finset.univ.filter fun d : Fin 2 ↦
      realSupport (w d).2 ∈ pickyControlSet (1 : Fin 2)) = {1} := by simp_rw [hsupp, hC1]
  have ho : oracleSampleGeomATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1)
      Finset.univ w = 0 := by
    rw [oracleSampleGeomATE_def, hT1, hC1, condSampleMean_def, condSampleMean_def]
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one, w,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hs : sampleGeomATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1) Finset.univ
      (fun d ↦ (w d).2) = -Real.log 2 := by
    rw [sampleGeomATE_def, hT2, hC2, condSampleMean_def, condSampleMean_def]
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one, w,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  exact ⟨w, hsupp, ho, hs, ho ▸ hs ▸ (neg_ne_zero.mpr (Real.log_pos (by norm_num)).ne').symm⟩

end IdentifiabilityProofs

end

end Papers.arxiv_2210_09080
