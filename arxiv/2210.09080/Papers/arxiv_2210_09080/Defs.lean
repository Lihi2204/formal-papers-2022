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

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.DirichletMultinomial.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Zero.Truncation

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Core Definitions and Shared Carriers for High-Throughput Microbial Interaction Statistics

This module defines the shared mathematical carriers, working-model probability laws on finite
strain count vectors `ι → ℕ`, gluttonous and picky support-group functionals, finite-sample
conditional moments, and directed signed weighted network operations used across
`arXiv:2210.09080v1`.

All probability models are built directly on canonical `Mathlib` and `TauCeti` measures
(`ProbabilityTheory.poissonMeasure`, `TauCeti.Probability.negativeBinomialMeasure`,
`TauCeti.Probability.multinomialMeasure`, `TauCeti.Probability.dirichletMultinomialMeasure`, and
`TauCeti.Probability.multivariateHypergeometricMeasure`), and directed signed weighted networks are
represented on `Matrix ι ι ℝ`.

## Main declarations

* `Papers.«arxiv-2210.09080».totalCount`, `Papers.«arxiv-2210.09080».totalAbundance`,
  `Papers.«arxiv-2210.09080».risingFactorial`: entry sums and rising factorial `(x)^{\overline{n}}`.
* `Papers.«arxiv-2210.09080».strainPresence`, `Papers.«arxiv-2210.09080».strainAbsence`,
  `Papers.«arxiv-2210.09080».strainPresenceVec`, `Papers.«arxiv-2210.09080».strainRichness`,
  `Papers.«arxiv-2210.09080».strainSupport`, `Papers.«arxiv-2210.09080».realSupport`: binary strain
  presence/absence indicators, strain richness, and positive support sets.
* `Papers.«arxiv-2210.09080».hierarchicalCountMeasure`,
  `Papers.«arxiv-2210.09080».krinsmanNBMeasure`,
  `Papers.«arxiv-2210.09080».truncatedPoissonMeasure`, `Papers.«arxiv-2210.09080».hPoMuMeasure`,
  `Papers.«arxiv-2210.09080».hPoMuIndepMeasure`, `Papers.«arxiv-2210.09080».ghNBDMMeasure`,
  `Papers.«arxiv-2210.09080».hNBDMMeasure`, `Papers.«arxiv-2210.09080».hNBDMIndepMeasure`,
  `Papers.«arxiv-2210.09080».hPoDMMeasure`, `Papers.«arxiv-2210.09080».hNBMuMeasure`,
  `Papers.«arxiv-2210.09080».hTPMHMeasure`: hierarchical and product initial-droplet working models.
* `Papers.«arxiv-2210.09080».gluttonousTreatmentSet`,
  `Papers.«arxiv-2210.09080».gluttonousControlSet`, `Papers.«arxiv-2210.09080».pickyTreatmentSet`,
  `Papers.«arxiv-2210.09080».pickyControlSet`, `Papers.«arxiv-2210.09080».supportGroupProb`,
  `Papers.«arxiv-2210.09080».gluttonousTreatmentProb`,
  `Papers.«arxiv-2210.09080».gluttonousControlProb`, `Papers.«arxiv-2210.09080».pickyTreatmentProb`,
  `Papers.«arxiv-2210.09080».pickyControlProb`: target initial-droplet support-group events and
  nonparametric probability functionals.
* `Papers.«arxiv-2210.09080».condSampleMean`, `Papers.«arxiv-2210.09080».sampleMean`,
  `Papers.«arxiv-2210.09080».condSampleVar`, `Papers.«arxiv-2210.09080».sampleVar`,
  `Papers.«arxiv-2210.09080».condSampleCov`, `Papers.«arxiv-2210.09080».sampleCov`: empirical
  unconditional and conditional sample moments across droplets.
* `Papers.«arxiv-2210.09080».realSign`, `Papers.«arxiv-2210.09080».edgeSupport`,
  `Papers.«arxiv-2210.09080».outDegreeMatrix`, `Papers.«arxiv-2210.09080».unsignedSkeleton`,
  `Papers.«arxiv-2210.09080».signedSkeleton`, `Papers.«arxiv-2210.09080».magnitudeSkeleton`,
  `Papers.«arxiv-2210.09080».posPartMatrix`, `Papers.«arxiv-2210.09080».negPartMatrix`,
  `Papers.«arxiv-2210.09080».eraseEdges`: directed signed weighted network matrices, skeletons,
  Jordan parts, and edge-erasure operators.

## Source correspondence

* `report.tex:123–130` (Notational Conventions): `totalCount`, `totalAbundance`
* `introduction/notation.tex:19` (`\label{eq:support_definition_intro}`) &
  `data_throughput/definition.tex:13–46`
  (`\label{eq:strain_presence}`–`\label{eq:support_definition}`):
  `strainPresence`, `strainAbsence`, `strainPresenceVec`, `strainRichness`, `strainSupport`,
  `realSupport`
* `introduction/definition.tex:31–96`, `introduction/hpomu.tex:6–30`, `introduction/ghnbdm.tex:9`,
  `introduction/hnbdm.tex:10`, `introduction/projections.tex:27`,
  `initial_droplet/{hierarchical,hpomu,without_repl,comp_het,dens_het,ghnbdm}.tex`:
  `risingFactorial`, `hierarchicalCountMeasure`, `krinsmanNBMeasure`, `truncatedPoissonMeasure`,
  `hPoMuMeasure`, `hPoMuIndepMeasure`, `ghNBDMMeasure`, `hNBDMMeasure`, `hNBDMIndepMeasure`,
  `hPoDMMeasure`, `hNBMuMeasure`, `hTPMHMeasure`, `gluttonousTreatmentProb`,
  `gluttonousControlProb`, `pickyTreatmentProb`, `pickyControlProb`
* `hetero_estimator_performance/chapter.tex:35–63`: `condSampleMean`, `sampleMean`,
  `condSampleVar`, `sampleVar`, `condSampleCov`, `sampleCov`
* `network_comparison/definitions.tex:7–137` & `network_comparison/technical_details.tex:401–410`:
  `realSign`, `edgeSupport`, `outDegreeMatrix`, `unsignedSkeleton`, `signedSkeleton`,
  `magnitudeSkeleton`, `posPartMatrix`, `negPartMatrix`, `eraseEdges`

Note: the boundary-safe polynomial product `risingFactorial x n = ∏ i ∈ range n, (x + i)` avoids
`0 / 0` Gamma-pole evaluation at `x = 0`.
-/

public section

namespace Papers.arxiv_2210_09080

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

noncomputable section

/-! ### Vector Sums, Rising Factorials, and Strain Support Sets -/

section RisingFactorial

/-- Rising factorial `(x)^{\overline{n}} = ∏ i ∈ Finset.range n, (x + i)`
(`introduction/projections.tex:27`, `eq:rising_factorial_defn`), defined everywhere on `ℝ` without
Gamma-function poles at non-positive integers. -/
def risingFactorial (x : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (x + (i : ℝ))

theorem risingFactorial_def (x : ℝ) (n : ℕ) :
    risingFactorial x n = ∏ i ∈ Finset.range n, (x + (i : ℝ)) :=
  (rfl)

@[simp, grind =]
theorem risingFactorial_zero (x : ℝ) : risingFactorial x 0 = 1 := by
  simp [risingFactorial]

@[simp]
theorem risingFactorial_succ (x : ℝ) (n : ℕ) :
    risingFactorial x (n + 1) = risingFactorial x n * (x + (n : ℝ)) := by
  simp [risingFactorial, Finset.prod_range_succ]

theorem risingFactorial_one (x : ℝ) : risingFactorial x 1 = x := by
  simp [risingFactorial]

theorem risingFactorial_zero_left_succ (n : ℕ) : risingFactorial 0 (n + 1) = 0 := by
  rw [risingFactorial_def, Finset.prod_range_succ']
  simp

/-- For positive `x > 0`, `risingFactorial x n` agrees with the Gamma ratio
`Real.Gamma (x + n) / Real.Gamma x` (`introduction/projections.tex:27`). -/
theorem risingFactorial_eq_gamma_div {x : ℝ} (hx : 0 < x) (n : ℕ) :
    risingFactorial x n = Real.Gamma (x + (n : ℝ)) / Real.Gamma x := by
  induction n with
  | zero =>
    have hgx : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    simp [div_self hgx]
  | succ n ih =>
    have hxn : 0 < x + (n : ℝ) := by positivity
    have hgx : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    rw [risingFactorial_succ, ih, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxn.ne']
    field_simp [hgx]

end RisingFactorial

section StrainIndicators

variable {ι : Type*}

/-- Binary indicator `𝕀{k s ≥ 1} ∈ {0, 1}` of initial presence of strain `s`
(`data_throughput/definition.tex:13`, `eq:strain_presence`). -/
def strainPresence (k : ι → ℕ) (s : ι) : ℕ :=
  if 1 ≤ k s then 1 else 0

theorem strainPresence_def (k : ι → ℕ) (s : ι) :
    strainPresence k s = if 1 ≤ k s then 1 else 0 :=
  (rfl)

/-- Binary indicator `𝕀{k s = 0} = 1 - strainPresence k s` of initial absence of strain `s`
(`data_throughput/definition.tex:20`, `eq:strain_absence`). -/
def strainAbsence (k : ι → ℕ) (s : ι) : ℕ :=
  if k s = 0 then 1 else 0

theorem strainAbsence_def (k : ι → ℕ) (s : ι) :
    strainAbsence k s = if k s = 0 then 1 else 0 :=
  (rfl)

/-- Binary strain-presence vector `s ↦ strainPresence k s`
(`data_throughput/definition.tex:27`, `eq:vector_strain_presence`). -/
def strainPresenceVec (k : ι → ℕ) : ι → ℕ :=
  strainPresence k

theorem strainPresenceVec_def (k : ι → ℕ) : strainPresenceVec k = strainPresence k :=
  (rfl)

theorem strainPresence_add_strainAbsence (k : ι → ℕ) (s : ι) :
    strainPresence k s + strainAbsence k s = 1 := by
  rcases Nat.eq_zero_or_pos (k s) with h | h
  · simp [strainPresence, strainAbsence, h]
  · simp [strainPresence, strainAbsence, h.ne', Nat.succ_le_of_lt h]

@[simp]
theorem strainAbsence_eq_one_sub_strainPresence (k : ι → ℕ) (s : ι) :
    strainAbsence k s = 1 - strainPresence k s := by
  rcases Nat.eq_zero_or_pos (k s) with h | h
  · simp [strainPresence, strainAbsence, h]
  · simp [strainPresence, strainAbsence, h.ne', Nat.succ_le_of_lt h]

@[simp]
theorem strainPresence_mul_self (k : ι → ℕ) (s : ι) :
    strainPresence k s * strainPresence k s = strainPresence k s := by
  rcases Nat.eq_zero_or_pos (k s) with h | h
  · simp [strainPresence, h]
  · simp [strainPresence, Nat.succ_le_of_lt h]

end StrainIndicators

section StrainVectors

variable {ι : Type*} [Fintype ι]

/-- Sum of entries `∑ s, k s` of a non-negative integer strain-count vector `k : ι → ℕ`
(`report.tex:129`). -/
def totalCount (k : ι → ℕ) : ℕ :=
  ∑ s, k s

theorem totalCount_def (k : ι → ℕ) : totalCount k = ∑ s, k s :=
  (rfl)

@[simp, grind =]
theorem totalCount_zero : totalCount (0 : ι → ℕ) = 0 := by
  simp [totalCount]

@[simp]
theorem totalCount_add (k₁ k₂ : ι → ℕ) :
    totalCount (k₁ + k₂) = totalCount k₁ + totalCount k₂ := by
  simp [totalCount, Finset.sum_add_distrib]

/-- Sum of entries `∑ s, x s` of a real strain-abundance vector `x : ι → ℝ` (`report.tex:129`). -/
def totalAbundance (x : ι → ℝ) : ℝ :=
  ∑ s, x s

theorem totalAbundance_def (x : ι → ℝ) : totalAbundance x = ∑ s, x s :=
  (rfl)

@[simp, grind =]
theorem totalAbundance_zero : totalAbundance (0 : ι → ℝ) = 0 := by
  simp [totalAbundance]

@[simp]
theorem totalAbundance_natCast (k : ι → ℕ) :
    totalAbundance (fun s ↦ (k s : ℝ)) = (totalCount k : ℝ) := by
  simp [totalAbundance, totalCount]

/-- Total number of distinct strains present `∑ s, strainPresence k s`
(`data_throughput/definition.tex:34`, `eq:strain_count`). -/
def strainRichness (k : ι → ℕ) : ℕ :=
  ∑ s, strainPresence k s

theorem strainRichness_def (k : ι → ℕ) : strainRichness k = ∑ s, strainPresence k s :=
  (rfl)

/-- Positive support `{s : ι | 0 < k s}` of a strain-count vector `k : ι → ℕ`
(`introduction/notation.tex:19` `eq:support_definition_intro`, `data_throughput/definition.tex:41`
`eq:support_definition`). -/
def strainSupport (k : ι → ℕ) : Finset ι :=
  Finset.univ.filter fun s ↦ 0 < k s

theorem strainSupport_def (k : ι → ℕ) :
    strainSupport k = Finset.univ.filter fun s ↦ 0 < k s :=
  (rfl)

@[simp, grind =]
theorem mem_strainSupport {k : ι → ℕ} {s : ι} : s ∈ strainSupport k ↔ 0 < k s := by
  simp [strainSupport]

@[simp]
theorem strainPresence_eq_one_iff {k : ι → ℕ} {s : ι} :
    strainPresence k s = 1 ↔ s ∈ strainSupport k := by
  simp [strainPresence, Nat.succ_le_iff]

@[simp]
theorem strainPresence_eq_zero_iff {k : ι → ℕ} {s : ι} :
    strainPresence k s = 0 ↔ s ∉ strainSupport k := by
  simp [strainPresence]

/-- The support of the binary presence vector equals the support of the count vector
(`data_throughput/definition.tex:44`). -/
@[simp]
theorem strainSupport_strainPresenceVec (k : ι → ℕ) :
    strainSupport (strainPresenceVec k) = strainSupport k := by
  ext s
  rcases Nat.eq_zero_or_pos (k s) with h | h
  · simp [strainPresenceVec, strainPresence, h]
  · simp [strainPresenceVec, strainPresence, h, Nat.succ_le_of_lt h]

/-- Strain richness equals the cardinality of the strain support
(`data_throughput/definition.tex:46`). -/
theorem strainRichness_eq_card_strainSupport (k : ι → ℕ) :
    strainRichness k = (strainSupport k).card := by
  rw [strainRichness_def, strainSupport_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases Nat.eq_zero_or_pos (k s) with h | h
  · simp [strainPresence, h]
  · simp [strainPresence, h, Nat.succ_le_of_lt h]

/-- Positive support `{s : ι | 0 < x s}` of a real-valued abundance vector `x : ι → ℝ`. -/
def realSupport (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun s ↦ 0 < x s

theorem realSupport_def (x : ι → ℝ) :
    realSupport x = Finset.univ.filter fun s ↦ 0 < x s :=
  (rfl)

@[simp, grind =]
theorem mem_realSupport {x : ι → ℝ} {s : ι} : s ∈ realSupport x ↔ 0 < x s := by
  simp [realSupport]

@[simp]
theorem realSupport_natCast (k : ι → ℕ) :
    realSupport (fun s ↦ (k s : ℝ)) = strainSupport k := by
  ext s
  simp

end StrainVectors

/-! ### Candidate Initial-Droplet Working Models on `Measure (ι → ℕ)` -/

section UnivariateModels

/-- Hierarchical count-categorical measure `μ.bind κ` on `ι → ℕ` combining a total-count law
`μ : Measure ℕ` with conditional composition laws `κ : ℕ → Measure (ι → ℕ)`
(`initial_droplet/hierarchical.tex:4–30`). -/
def hierarchicalCountMeasure {ι : Type*} [MeasurableSpace (ι → ℕ)]
    (μ : Measure ℕ) (κ : ℕ → Measure (ι → ℕ)) : Measure (ι → ℕ) :=
  μ.bind κ

theorem hierarchicalCountMeasure_def {ι : Type*} [MeasurableSpace (ι → ℕ)]
    (μ : Measure ℕ) (κ : ℕ → Measure (ι → ℕ)) :
    hierarchicalCountMeasure μ κ = μ.bind κ :=
  (rfl)

/-- Mean-shape negative-binomial law `NB(r, λ)` in the parameterization of `arXiv:2210.09080v1`
(`initial_droplet/dens_het.tex:16`, `eq:NB_pmf`), assigning mass
`Γ(r + n) / (n! Γ(r)) * (r / (r + λ)) ^ r * (λ / (r + λ)) ^ n` via
`TauCeti.Probability.negativeBinomialMeasure r (r / (r + λ))`. -/
def krinsmanNBMeasure (r lam : ℝ) : Measure ℕ :=
  negativeBinomialMeasure r (r / (r + lam))

theorem krinsmanNBMeasure_def (r lam : ℝ) :
    krinsmanNBMeasure r lam = negativeBinomialMeasure r (r / (r + lam)) :=
  (rfl)

/-- Upper-truncated Poisson law on `{0, ..., K}` (`initial_droplet/without_repl.tex:44`,
`eq:truncated_poisson_pmf`), defined as `(poissonMeasure lam)[|Set.Iic K]`. -/
def truncatedPoissonMeasure (K : ℕ) (lam : ℝ≥0) : Measure ℕ :=
  (poissonMeasure lam)[|Set.Iic K]

theorem truncatedPoissonMeasure_def (K : ℕ) (lam : ℝ≥0) :
    truncatedPoissonMeasure K lam = (poissonMeasure lam)[|Set.Iic K] :=
  (rfl)

end UnivariateModels

section WorkingModels

variable {ι : Type*} [Fintype ι]

/-- Hierarchical Poisson–Multinomial (`hPoMu`) working model `Pois(λ)`-mixed `Mult(n, f)`
(`introduction/hpomu.tex:12`, `eq:hpomu_defn_1_main`). -/
def hPoMuMeasure (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) : Measure (ι → ℕ) :=
  hierarchicalCountMeasure (poissonMeasure lam) fun n ↦ multinomialMeasure n f

theorem hPoMuMeasure_def (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    hPoMuMeasure lam f =
      hierarchicalCountMeasure (poissonMeasure lam) fun n ↦ multinomialMeasure n f :=
  (rfl)

/-- Independent-Poisson (`hPoMu`) product representation `∏ s, Pois(λ * f_s)`
(`introduction/hpomu.tex:22`, `eq:hpomu_defn_2_main`). -/
def hPoMuIndepMeasure (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) : Measure (ι → ℕ) :=
  Measure.pi fun s ↦ poissonMeasure (lam * f.weights s)

theorem hPoMuIndepMeasure_def (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    hPoMuIndepMeasure lam f = Measure.pi fun s ↦ poissonMeasure (lam * f.weights s) :=
  (rfl)

/-- Generalized hierarchical Negative-Binomial–Dirichlet-Multinomial (`ghNBDM`) working model
with density concentration `zetaD`, compositional concentration `zetaC`, rate `lam`, and relative
frequencies `f : ι → ℝ` (`introduction/ghnbdm.tex:9`, `eq:ghnbdm_definition_intro`). -/
def ghNBDMMeasure [Nonempty ι] (zetaD zetaC lam : ℝ) (f : ι → ℝ) : Measure (ι → ℕ) :=
  hierarchicalCountMeasure (krinsmanNBMeasure (zetaD * (Fintype.card ι : ℝ)) lam)
    fun n ↦ dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s)

theorem ghNBDMMeasure_def [Nonempty ι] (zetaD zetaC lam : ℝ) (f : ι → ℝ) :
    ghNBDMMeasure zetaD zetaC lam f =
      hierarchicalCountMeasure (krinsmanNBMeasure (zetaD * (Fintype.card ι : ℝ)) lam)
        fun n ↦ dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s) :=
  (rfl)

/-- Hierarchical Negative-Binomial–Dirichlet-Multinomial (`hNBDM`) working model (`zetaD = zetaC`)
(`introduction/hnbdm.tex:10`, `eq:hnbdm_definition_intro`). -/
def hNBDMMeasure [Nonempty ι] (zeta lam : ℝ) (f : ι → ℝ) : Measure (ι → ℕ) :=
  ghNBDMMeasure zeta zeta lam f

theorem hNBDMMeasure_def [Nonempty ι] (zeta lam : ℝ) (f : ι → ℝ) :
    hNBDMMeasure zeta lam f = ghNBDMMeasure zeta zeta lam f :=
  (rfl)

/-- Independent Negative-Binomial product representation `∏ s, NB(ζ S f_s, f_s λ)` of `hNBDM`
(`initial_droplet/dens_het.tex:57`, `eq:hNBDM_pmf`). -/
def hNBDMIndepMeasure (zeta lam : ℝ) (f : ι → ℝ) : Measure (ι → ℕ) :=
  Measure.pi fun s ↦ krinsmanNBMeasure (zeta * (Fintype.card ι : ℝ) * f s) (f s * lam)

theorem hNBDMIndepMeasure_def (zeta lam : ℝ) (f : ι → ℝ) :
    hNBDMIndepMeasure zeta lam f =
      Measure.pi fun s ↦ krinsmanNBMeasure (zeta * (Fintype.card ι : ℝ) * f s) (f s * lam) :=
  (rfl)

/-- Hierarchical Poisson–Dirichlet-Multinomial (`hPoDM`) working model
(`initial_droplet/comp_het.tex:63`, `eq:hpodm_definition`). -/
def hPoDMMeasure [Nonempty ι] (zetaC : ℝ) (lam : ℝ≥0) (f : ι → ℝ) : Measure (ι → ℕ) :=
  hierarchicalCountMeasure (poissonMeasure lam)
    fun n ↦ dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s)

theorem hPoDMMeasure_def [Nonempty ι] (zetaC : ℝ) (lam : ℝ≥0) (f : ι → ℝ) :
    hPoDMMeasure zetaC lam f =
      hierarchicalCountMeasure (poissonMeasure lam)
        fun n ↦ dirichletMultinomialMeasure n (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s) :=
  (rfl)

/-- Hierarchical Negative-Binomial–Multinomial (`hNBMu`) working model
(`initial_droplet/ghnbdm.tex:44`). -/
def hNBMuMeasure (zetaD lam : ℝ) (f : StdSimplex ℝ≥0 ι) : Measure (ι → ℕ) :=
  hierarchicalCountMeasure (krinsmanNBMeasure (zetaD * (Fintype.card ι : ℝ)) lam)
    fun n ↦ multinomialMeasure n f

theorem hNBMuMeasure_def (zetaD lam : ℝ) (f : StdSimplex ℝ≥0 ι) :
    hNBMuMeasure zetaD lam f =
      hierarchicalCountMeasure (krinsmanNBMeasure (zetaD * (Fintype.card ι : ℝ)) lam)
        fun n ↦ multinomialMeasure n f :=
  (rfl)

/-- Hierarchical Truncated-Poisson–Multivariate-Hypergeometric (`hTPMH`) working model for finite
pool counts `K : ι → ℕ` and rate `lam` (`initial_droplet/without_repl.tex:63`,
`eq:catpaw_mahjong`). -/
def hTPMHMeasure (K : ι → ℕ) (lam : ℝ≥0) : Measure (ι → ℕ) :=
  hierarchicalCountMeasure (truncatedPoissonMeasure (totalCount K) lam)
    fun n ↦ multivariateHypergeometricMeasure K n

theorem hTPMHMeasure_def (K : ι → ℕ) (lam : ℝ≥0) :
    hTPMHMeasure K lam =
      hierarchicalCountMeasure (truncatedPoissonMeasure (totalCount K) lam)
        fun n ↦ multivariateHypergeometricMeasure K n :=
  (rfl)

end WorkingModels

/-! ### Gluttonous and Picky Support-Group Events and Target Estimands -/

section SupportSets

variable {ι : Type*}

/-- Gluttonous treatment support family `{Ω ⊆ ι | s₁ ∈ Ω ∧ s₂ ∈ Ω}` for the effect of `s₁` on `s₂`
(`log_ratios/identifiability.tex:91`, `eq:gluttonous_numerator_powerset_subset`). -/
def gluttonousTreatmentSet (s₁ s₂ : ι) : Set (Finset ι) :=
  {Ω | s₁ ∈ Ω ∧ s₂ ∈ Ω}

/-- Gluttonous control support family `{Ω ⊆ ι | s₂ ∈ Ω ∧ s₁ ∉ Ω}` for the effect of `s₁` on `s₂`
(`log_ratios/identifiability.tex:96`, `eq:gluttonous_denominator_powerset_subset`). -/
def gluttonousControlSet (s₁ s₂ : ι) : Set (Finset ι) :=
  {Ω | s₂ ∈ Ω ∧ s₁ ∉ Ω}

/-- Picky treatment support family `{{s₁, s₂}}` (`introduction/definition.tex:74`). -/
def pickyTreatmentSet [DecidableEq ι] (s₁ s₂ : ι) : Set (Finset ι) :=
  {{s₁, s₂}}

/-- Picky control support family `{{s₂}}` (`introduction/definition.tex:96`). -/
def pickyControlSet (s₂ : ι) : Set (Finset ι) :=
  {{s₂}}

@[simp, grind =]
theorem mem_gluttonousTreatmentSet {s₁ s₂ : ι} {Ω : Finset ι} :
    Ω ∈ gluttonousTreatmentSet s₁ s₂ ↔ s₁ ∈ Ω ∧ s₂ ∈ Ω :=
  (Iff.rfl)

@[simp, grind =]
theorem mem_gluttonousControlSet {s₁ s₂ : ι} {Ω : Finset ι} :
    Ω ∈ gluttonousControlSet s₁ s₂ ↔ s₂ ∈ Ω ∧ s₁ ∉ Ω :=
  (Iff.rfl)

@[simp, grind =]
theorem mem_pickyTreatmentSet [DecidableEq ι] {s₁ s₂ : ι} {Ω : Finset ι} :
    Ω ∈ pickyTreatmentSet s₁ s₂ ↔ Ω = {s₁, s₂} :=
  Set.mem_singleton_iff

@[simp, grind =]
theorem mem_pickyControlSet {s₂ : ι} {Ω : Finset ι} :
    Ω ∈ pickyControlSet s₂ ↔ Ω = {s₂} :=
  Set.mem_singleton_iff

theorem pickyTreatmentSet_subset_gluttonous [DecidableEq ι] (s₁ s₂ : ι) :
    pickyTreatmentSet s₁ s₂ ⊆ gluttonousTreatmentSet s₁ s₂ := by
  intro Ω hΩ
  rcases mem_pickyTreatmentSet.mp hΩ with rfl
  simp

theorem pickyControlSet_subset_gluttonous {s₁ s₂ : ι} (h : s₁ ≠ s₂) :
    pickyControlSet s₂ ⊆ gluttonousControlSet s₁ s₂ := by
  intro Ω hΩ
  rcases mem_pickyControlSet.mp hΩ with rfl
  simp [h]

end SupportSets

section SupportProbs

variable {ι : Type*} [Fintype ι]

/-- Probability `P.real {k | strainSupport k ∈ O}` that an initial count vector's strain support
lies in `O ⊆ Finset ι`. -/
def supportGroupProb (P : Measure (ι → ℕ)) (O : Set (Finset ι)) : ℝ :=
  P.real {k | strainSupport k ∈ O}

theorem supportGroupProb_def (P : Measure (ι → ℕ)) (O : Set (Finset ι)) :
    supportGroupProb P O = P.real {k | strainSupport k ∈ O} :=
  (rfl)

/-- Gluttonous treatment probability `Ψ_{T,g}^{(s₁, s₂)}(P)`
(`introduction/definition.tex:31`, `eq: formal_gluttonous_treatment_probability_definition`). -/
def gluttonousTreatmentProb (s₁ s₂ : ι) (P : Measure (ι → ℕ)) : ℝ :=
  supportGroupProb P (gluttonousTreatmentSet s₁ s₂)

theorem gluttonousTreatmentProb_def (s₁ s₂ : ι) (P : Measure (ι → ℕ)) :
    gluttonousTreatmentProb s₁ s₂ P = supportGroupProb P (gluttonousTreatmentSet s₁ s₂) :=
  (rfl)

/-- Gluttonous control probability `Ψ_{C,g}^{(s₁, s₂)}(P)`
(`introduction/definition.tex:50`, `eq: formal_gluttonous_control_probability_definition_intro`). -/
def gluttonousControlProb (s₁ s₂ : ι) (P : Measure (ι → ℕ)) : ℝ :=
  supportGroupProb P (gluttonousControlSet s₁ s₂)

theorem gluttonousControlProb_def (s₁ s₂ : ι) (P : Measure (ι → ℕ)) :
    gluttonousControlProb s₁ s₂ P = supportGroupProb P (gluttonousControlSet s₁ s₂) :=
  (rfl)

/-- Picky treatment probability `Ψ_{T,p}^{(s₁, s₂)}(P)`
(`introduction/definition.tex:74`, `eq: formal_picky_treatment_probability_definition`). -/
def pickyTreatmentProb [DecidableEq ι] (s₁ s₂ : ι) (P : Measure (ι → ℕ)) : ℝ :=
  supportGroupProb P (pickyTreatmentSet s₁ s₂)

theorem pickyTreatmentProb_def [DecidableEq ι] (s₁ s₂ : ι) (P : Measure (ι → ℕ)) :
    pickyTreatmentProb s₁ s₂ P = supportGroupProb P (pickyTreatmentSet s₁ s₂) :=
  (rfl)

/-- Picky control probability `Ψ_{C,p}^{(s₁, s₂)}(P)`
(`introduction/definition.tex:96`, `eq: formal_picky_control_probability_definition`). -/
def pickyControlProb (s₂ : ι) (P : Measure (ι → ℕ)) : ℝ :=
  supportGroupProb P (pickyControlSet s₂)

theorem pickyControlProb_def (s₂ : ι) (P : Measure (ι → ℕ)) :
    pickyControlProb s₂ P = supportGroupProb P (pickyControlSet s₂) :=
  (rfl)

end SupportProbs

/-! ### Empirical Unconditional and Conditional Sample Moments -/

section CondEmpiricalMoments

variable {δ : Type*}

/-- Empirical conditional sample mean `(∑ d ∈ A, X d) / A.card` over a droplet subset `A : Finset δ`
(`hetero_estimator_performance/chapter.tex:35`, `eq:conditional_empirical_mean`). -/
def condSampleMean (X : δ → ℝ) (A : Finset δ) : ℝ :=
  (∑ d ∈ A, X d) / (A.card : ℝ)

theorem condSampleMean_def (X : δ → ℝ) (A : Finset δ) :
    condSampleMean X A = (∑ d ∈ A, X d) / (A.card : ℝ) :=
  (rfl)

/-- Empirical conditional sample covariance (`1 / |A|`-normalized) over `A : Finset δ`
(`hetero_estimator_performance/chapter.tex:55`, `eq:conditional_empirical_covariance`). -/
def condSampleCov (X Y : δ → ℝ) (A : Finset δ) : ℝ :=
  (∑ d ∈ A, (X d - condSampleMean X A) * (Y d - condSampleMean Y A)) / (A.card : ℝ)

theorem condSampleCov_def (X Y : δ → ℝ) (A : Finset δ) :
    condSampleCov X Y A =
      (∑ d ∈ A, (X d - condSampleMean X A) * (Y d - condSampleMean Y A)) / (A.card : ℝ) :=
  (rfl)

/-- Empirical conditional sample variance (`1 / |A|`-normalized) over `A : Finset δ`
(`hetero_estimator_performance/chapter.tex:45`, `eq:conditional_empirical_variance`). -/
def condSampleVar (X : δ → ℝ) (A : Finset δ) : ℝ :=
  condSampleCov X X A

theorem condSampleVar_def (X : δ → ℝ) (A : Finset δ) :
    condSampleVar X A = (∑ d ∈ A, (X d - condSampleMean X A) ^ 2) / (A.card : ℝ) := by
  simp [condSampleVar, condSampleCov, sq]

end CondEmpiricalMoments

section EmpiricalMoments

variable {δ : Type*} [Fintype δ]

/-- Empirical unconditional sample mean `(∑ d, X d) / Fintype.card δ`
(`hetero_estimator_performance/chapter.tex:41`, `eq:empirical_mean`). -/
def sampleMean (X : δ → ℝ) : ℝ :=
  condSampleMean X Finset.univ

theorem sampleMean_def (X : δ → ℝ) :
    sampleMean X = (∑ d, X d) / (Fintype.card δ : ℝ) := by
  simp [sampleMean, condSampleMean]

/-- Empirical unconditional sample covariance (`1 / D`-normalized)
(`hetero_estimator_performance/chapter.tex:61`, `eq:empirical_covariance`). -/
def sampleCov (X Y : δ → ℝ) : ℝ :=
  condSampleCov X Y Finset.univ

theorem sampleCov_def (X Y : δ → ℝ) : sampleCov X Y = condSampleCov X Y Finset.univ :=
  (rfl)

/-- Empirical unconditional sample variance (`1 / D`-normalized)
(`hetero_estimator_performance/chapter.tex:51`, `eq:empirical_variance`). -/
def sampleVar (X : δ → ℝ) : ℝ :=
  condSampleVar X Finset.univ

theorem sampleVar_def (X : δ → ℝ) :
    sampleVar X = (∑ d, (X d - sampleMean X) ^ 2) / (Fintype.card δ : ℝ) := by
  simp [sampleVar, condSampleVar_def, sampleMean]

end EmpiricalMoments

/-! ### Directed Signed Weighted Networks on `Matrix ι ι ℝ` -/

section SignedNetworks

/-- Real sign function `realSign x ∈ {-1, 0, 1}` (`shortcuts.tex:130`). -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 :=
  (rfl)

@[simp, grind =]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign, hx]

theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnp : ¬ 0 < x := not_lt.mpr hx.le
  simp [realSign, hnp, hx]

@[simp]
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_pos (neg_pos.mpr hx)]
    ring
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg (neg_lt_zero.mpr hx)]

@[simp]
theorem realSign_eq_zero_iff {x : ℝ} : realSign x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_of_neg hx, hx.ne]
  · simp
  · simp [realSign_of_pos hx, hx.ne']

@[simp]
theorem abs_realSign (x : ℝ) : |realSign x| = if x = 0 then 0 else 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_of_neg hx, hx.ne]
  · simp
  · simp [realSign_of_pos hx, hx.ne']

theorem realSign_mul_abs (x : ℝ) : realSign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_of_neg hx, abs_of_neg hx]
  · simp
  · simp [realSign_of_pos hx, abs_of_pos hx]

variable {ι : Type*}

/-- Active directed edge set `{e : ι × ι | A e.1 e.2 ≠ 0}` of a signed weighted network matrix
`A : Matrix ι ι ℝ` (`network_comparison/definitions.tex:25`, `eq:edge_set_defn`). -/
def edgeSupport [Fintype ι] (A : Matrix ι ι ℝ) : Finset (ι × ι) :=
  Finset.univ.filter fun e ↦ A e.1 e.2 ≠ 0

theorem edgeSupport_def [Fintype ι] (A : Matrix ι ι ℝ) :
    edgeSupport A = Finset.univ.filter fun e ↦ A e.1 e.2 ≠ 0 :=
  (rfl)

@[simp, grind =]
theorem mem_edgeSupport [Fintype ι] {A : Matrix ι ι ℝ} {e : ι × ι} :
    e ∈ edgeSupport A ↔ A e.1 e.2 ≠ 0 := by
  simp [edgeSupport]

/-- Out-degree diagonal matrix `D_{ii} = ∑ j, A_{ij}` of a weighted network `A : Matrix ι ι ℝ`
(`network_comparison/definitions.tex:44`, `eq:degree_matrix_defn`). -/
def outDegreeMatrix [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ ∑ j, A i j

theorem outDegreeMatrix_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    outDegreeMatrix A = Matrix.diagonal fun i ↦ ∑ j, A i j :=
  (rfl)

@[simp]
theorem outDegreeMatrix_apply_same [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    outDegreeMatrix A i i = ∑ j, A i j := by
  simp [outDegreeMatrix]

@[simp]
theorem outDegreeMatrix_apply_of_ne [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) {i j : ι}
    (h : i ≠ j) : outDegreeMatrix A i j = 0 := by
  simp [outDegreeMatrix, h]

/-- Unsigned skeleton `𝒮(A)` with `(i, j)`-entry `1` if `A i j ≠ 0` and `0` otherwise
(`network_comparison/definitions.tex:66`, `eq:unsigned_skel_adj`). -/
def unsignedSkeleton (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if A i j = 0 then 0 else 1

theorem unsignedSkeleton_def (A : Matrix ι ι ℝ) :
    unsignedSkeleton A = Matrix.of fun i j ↦ if A i j = 0 then 0 else 1 :=
  (rfl)

@[simp, grind =]
theorem unsignedSkeleton_apply (A : Matrix ι ι ℝ) (i j : ι) :
    unsignedSkeleton A i j = if A i j = 0 then 0 else 1 :=
  (rfl)

/-- Signed skeleton `𝒮^±(A)` with `(i, j)`-entry `realSign (A i j) ∈ {-1, 0, 1}`
(`network_comparison/definitions.tex:79`, `eq:signed_skel_adj`). -/
def signedSkeleton (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ realSign (A i j)

theorem signedSkeleton_def (A : Matrix ι ι ℝ) :
    signedSkeleton A = Matrix.of fun i j ↦ realSign (A i j) :=
  (rfl)

@[simp, grind =]
theorem signedSkeleton_apply (A : Matrix ι ι ℝ) (i j : ι) :
    signedSkeleton A i j = realSign (A i j) :=
  (rfl)

/-- Magnitude skeleton `ℳ(A)` with `(i, j)`-entry `|A i j|`
(`network_comparison/definitions.tex:91`, `eq:mag_skel_adj`). -/
def magnitudeSkeleton (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ |A i j|

theorem magnitudeSkeleton_def (A : Matrix ι ι ℝ) :
    magnitudeSkeleton A = Matrix.of fun i j ↦ |A i j| :=
  (rfl)

@[simp, grind =]
theorem magnitudeSkeleton_apply (A : Matrix ι ι ℝ) (i j : ι) :
    magnitudeSkeleton A i j = |A i j| :=
  (rfl)

/-- Positive Jordan part `A⁺` with `(i, j)`-entry `max (A i j) 0`
(`network_comparison/definitions.tex:104`). -/
def posPartMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ max (A i j) 0

theorem posPartMatrix_def (A : Matrix ι ι ℝ) :
    posPartMatrix A = Matrix.of fun i j ↦ max (A i j) 0 :=
  (rfl)

@[simp, grind =]
theorem posPartMatrix_apply (A : Matrix ι ι ℝ) (i j : ι) :
    posPartMatrix A i j = max (A i j) 0 :=
  (rfl)

/-- Negative Jordan part `A⁻` with `(i, j)`-entry `max (-A i j) 0 ≥ 0` so `A = A⁺ - A⁻`
(`network_comparison/definitions.tex:104`). -/
def negPartMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ max (-A i j) 0

theorem negPartMatrix_def (A : Matrix ι ι ℝ) :
    negPartMatrix A = Matrix.of fun i j ↦ max (-A i j) 0 :=
  (rfl)

@[simp, grind =]
theorem negPartMatrix_apply (A : Matrix ι ι ℝ) (i j : ι) :
    negPartMatrix A i j = max (-A i j) 0 :=
  (rfl)

/-- Erased-edges network `𝒪_E(A)` setting entries `(i, j) ∈ E` to `0` and preserving all other
entries (`network_comparison/technical_details.tex:403`, `eq:erased_edges_single_graph_defn`). -/
def eraseEdges (E : Set (ι × ι)) [DecidablePred (· ∈ E)] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ E then 0 else A i j

theorem eraseEdges_def (E : Set (ι × ι)) [DecidablePred (· ∈ E)] (A : Matrix ι ι ℝ) :
    eraseEdges E A = Matrix.of fun i j ↦ if (i, j) ∈ E then 0 else A i j :=
  (rfl)

@[simp, grind =]
theorem eraseEdges_apply (E : Set (ι × ι)) [DecidablePred (· ∈ E)] (A : Matrix ι ι ℝ) (i j : ι) :
    eraseEdges E A i j = if (i, j) ∈ E then 0 else A i j :=
  (rfl)

end SignedNetworks

end

end Papers.arxiv_2210_09080
