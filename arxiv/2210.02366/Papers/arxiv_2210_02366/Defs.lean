module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayanne A. Luke, Anthony J. Kearsley, Paul
   N. Patrone, "Optimal classification and generalized prevalence estimates for diagnostic
   settings with more than two classes", arXiv:2210.02366 (v1),
   https://arxiv.org/abs/2210.02366v1, DOI: https://doi.org/10.1016/j.mbs.2023.108982. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Multiclass Diagnostic Classification and Prevalence Estimation

Foundational definitions and `@[simp]`/`_def` API lemmas for generalized prevalence vectors,
conditional probability density families, domain-level probability matrices, empirical prevalence
estimators, admissible measurement-space partitions, classification loss, tie-breaking boundaries,
optimal classification domains, and local accuracy.

## Main declarations

- `IsPrevalence`: predicate asserting that `q : Fin n → ℝ` lies in the probability simplex.
- `IsClassDensityFamily`: predicate asserting that `P : Fin n → Ω → ℝ` is a family of measurable
  nonnegative probability densities with respect to a reference measure `μ`.
- `mixtureDensity`: unconditional test-sample measurement density `Q(r) = ∑ j, q j * P j r`.
- `domainMixtureProb` and `domainClassMatrix`: domain integrals `Q_j` and `P_{j,k}`.
- `reducedClassMatrix`, `reducedRHS`, and `estimatePrevalence`: reduced `(n - 1) × (n - 1)` linear
  system and closed-form prevalence estimator.
- `empiricalDomainProb`: empirical domain fraction `\hat{Q}_j`.
- `IsMeasurablePartition` and `IsAdmissiblePartition`: measurable and class-measure partitions.
- `classificationLoss`: prevalence-weighted false classification loss `\mathscr{L}`.
- `tieBoundarySet`, `strictOptimalDomain`, `tiePartitionSet`, and `optimalDomain`: optimal
  classification regions with deterministic tie-breaking.
- `localAccuracy` and `IsMultipoint`: pointwise posterior class probability and multipoints.

## Source correspondence

- `Multiclass_paper_arXiv.tex`, Section 2.3 (lines 150–166),
  Section 3 (lines 168–308), and Section 5.2 (lines 580–597).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_02366

open MeasureTheory

section SimplexAndDensities

/-- A generalized prevalence vector `q : Fin n → ℝ` has nonnegative entries summing to `1`. -/
def IsPrevalence {n : ℕ} (q : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1

lemma isPrevalence_def {n : ℕ} (q : Fin n → ℝ) :
    IsPrevalence q ↔ (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 :=
  Iff.rfl

lemma IsPrevalence.nonneg {n : ℕ} {q : Fin n → ℝ} (hq : IsPrevalence q) (j : Fin n) :
    0 ≤ q j :=
  hq.1 j

lemma IsPrevalence.sum_eq_one {n : ℕ} {q : Fin n → ℝ} (hq : IsPrevalence q) :
    ∑ j, q j = 1 :=
  hq.2

lemma IsPrevalence.le_one {n : ℕ} {q : Fin n → ℝ} (hq : IsPrevalence q) (j : Fin n) :
    q j ≤ 1 := by
  calc
    q j ≤ ∑ i, q i := Finset.single_le_sum (fun i _ ↦ hq.nonneg i) (Finset.mem_univ j)
    _ = 1 := hq.sum_eq_one

lemma IsPrevalence.eq_one_sub_sum_erase {n : ℕ} {q : Fin n → ℝ} (hq : IsPrevalence q) (k : Fin n) :
    q k = 1 - ∑ j ∈ Finset.univ.erase k, q j := by
  have hsum := Finset.add_sum_erase Finset.univ q (Finset.mem_univ k)
  linarith [hq.sum_eq_one]

/-- A family `P : Fin n → Ω → ℝ` of conditional class probability densities on `(Ω, μ)`. -/
def IsClassDensityFamily {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) : Prop :=
  (∀ j, Measurable (P j)) ∧
    (∀ j r, 0 ≤ P j r) ∧
    (∀ j, Integrable (P j) μ) ∧
    (∀ j, ∫ r, P j r ∂μ = 1)

lemma isClassDensityFamily_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) :
    IsClassDensityFamily μ P ↔
      (∀ j, Measurable (P j)) ∧
      (∀ j r, 0 ≤ P j r) ∧
      (∀ j, Integrable (P j) μ) ∧
      (∀ j, ∫ r, P j r ∂μ = 1) :=
  Iff.rfl

lemma IsClassDensityFamily.measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P) (j : Fin n) :
    Measurable (P j) :=
  hP.1 j

lemma IsClassDensityFamily.nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P) (j : Fin n) (r : Ω) :
    0 ≤ P j r :=
  hP.2.1 j r

lemma IsClassDensityFamily.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P) (j : Fin n) :
    Integrable (P j) μ :=
  hP.2.2.1 j

lemma IsClassDensityFamily.integral_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P) (j : Fin n) :
    ∫ r, P j r ∂μ = 1 :=
  hP.2.2.2 j

/-- Unconditional measurement probability density `Q(r) = ∑ j, q j * P j r` by total probability. -/
def mixtureDensity {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (r : Ω) : ℝ :=
  ∑ j, q j * P j r

lemma mixtureDensity_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) :
    mixtureDensity q P = fun r ↦ ∑ j, q j * P j r :=
  rfl

@[simp]
lemma mixtureDensity_apply {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (r : Ω) :
    mixtureDensity q P r = ∑ j, q j * P j r :=
  rfl

/-- Class-`ℓ` probability `μ_ℓ(X) = ∫ r in X, P ℓ r ∂μ` of a set `X ⊆ Ω`. -/
noncomputable def classMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) (ℓ : Fin n) (X : Set Ω) : ℝ :=
  ∫ r in X, P ℓ r ∂μ

lemma classMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) (ℓ : Fin n) :
    classMeasure μ P ℓ = fun X ↦ ∫ r in X, P ℓ r ∂μ :=
  rfl

@[simp]
lemma classMeasure_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) (ℓ : Fin n) (X : Set Ω) :
    classMeasure μ P ℓ X = ∫ r in X, P ℓ r ∂μ :=
  rfl

end SimplexAndDensities

section PrevalenceLinearSystem

/-- Probability `Q_j = ∫ r in D j, Q(r) ∂μ` of a test measurement falling in domain `D j`. -/
noncomputable def domainMixtureProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) (j : Fin n) : ℝ :=
  ∫ r in D j, mixtureDensity q P r ∂μ

lemma domainMixtureProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) :
    domainMixtureProb μ q P D = fun j ↦ ∫ r in D j, mixtureDensity q P r ∂μ :=
  rfl

@[simp]
lemma domainMixtureProb_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) (j : Fin n) :
    domainMixtureProb μ q P D j = ∫ r in D j, mixtureDensity q P r ∂μ :=
  rfl

/-- Domain-class probability matrix `P_{j,k} = ∫ r in D j, P k r ∂μ`. -/
noncomputable def domainClassMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∫ r in D j, P k r ∂μ

lemma domainClassMatrix_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) :
    domainClassMatrix μ P D = Matrix.of fun j k ↦ ∫ r in D j, P k r ∂μ :=
  rfl

@[simp]
lemma domainClassMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) (j k : Fin n) :
    domainClassMatrix μ P D j k = ∫ r in D j, P k r ∂μ :=
  rfl

/-- Reduced `m × m` matrix `\bm{P} - \bm{P_n}` with entries `P_{i,k} - P_{i,last}` for
`n = m + 1`. -/
def reducedClassMatrix {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦ Pmat i.castSucc k.castSucc - Pmat i.castSucc (Fin.last m)

lemma reducedClassMatrix_def {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    reducedClassMatrix Pmat =
      Matrix.of fun i k ↦ Pmat i.castSucc k.castSucc - Pmat i.castSucc (Fin.last m) :=
  rfl

@[simp]
lemma reducedClassMatrix_apply {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i k : Fin m) :
    reducedClassMatrix Pmat i k = Pmat i.castSucc k.castSucc - Pmat i.castSucc (Fin.last m) :=
  rfl

/-- Reduced right-hand side vector `\overline{\bm{Q}} - \overline{\bm{P_n}}` of length `m`. -/
def reducedRHS {m : ℕ} (Qvec : Fin (m + 1) → ℝ)
    (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  fun i ↦ Qvec i.castSucc - Pmat i.castSucc (Fin.last m)

lemma reducedRHS_def {m : ℕ} (Qvec : Fin (m + 1) → ℝ)
    (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    reducedRHS Qvec Pmat = fun i ↦ Qvec i.castSucc - Pmat i.castSucc (Fin.last m) :=
  rfl

@[simp]
lemma reducedRHS_apply {m : ℕ} (Qvec : Fin (m + 1) → ℝ)
    (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i : Fin m) :
    reducedRHS Qvec Pmat i = Qvec i.castSucc - Pmat i.castSucc (Fin.last m) :=
  rfl

/-- Closed-form prevalence estimator solving `(\bm{P} - \bm{P_n}) \hat{\bm{q}} = \hat{\bm{Q}} -
\overline{\bm{P_n}}` for the first `m` entries and `1 - ∑_{k < m} \hat{q}_k` for the last. -/
noncomputable def estimatePrevalence {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Qhat : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases
    (1 - ∑ k : Fin m, Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹) (reducedRHS Qhat Pmat) k)
    (fun i ↦ Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹) (reducedRHS Qhat Pmat) i)

lemma estimatePrevalence_def {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Qhat : Fin (m + 1) → ℝ) :
    estimatePrevalence Pmat Qhat =
      Fin.lastCases
        (1 - ∑ k : Fin m, Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹) (reducedRHS Qhat Pmat) k)
        (fun i ↦ Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹) (reducedRHS Qhat Pmat) i) :=
  rfl

@[simp]
lemma estimatePrevalence_castSucc {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Qhat : Fin (m + 1) → ℝ) (i : Fin m) :
    estimatePrevalence Pmat Qhat i.castSucc =
      Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹) (reducedRHS Qhat Pmat) i :=
  Fin.lastCases_castSucc i

@[simp]
lemma estimatePrevalence_last {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Qhat : Fin (m + 1) → ℝ) :
    estimatePrevalence Pmat Qhat (Fin.last m) =
      1 - ∑ k : Fin m, Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹) (reducedRHS Qhat Pmat) k :=
  Fin.lastCases_last

lemma sum_estimatePrevalence_eq_one {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Qhat : Fin (m + 1) → ℝ) :
    ∑ j : Fin (m + 1), estimatePrevalence Pmat Qhat j = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [estimatePrevalence_castSucc, estimatePrevalence_last]
  ring

/-- Empirical domain frequency `\hat{Q}_j = S⁻¹ ∑_{s=1}^S \mathbb{I}(r_s ∈ D_j)`. -/
noncomputable def empiricalDomainProb {Ω : Type*} {S n : ℕ} (samples : Fin S → Ω)
    (D : Fin n → Set Ω) (j : Fin n) : ℝ :=
  (S : ℝ)⁻¹ * ∑ s : Fin S, (D j).indicator (fun _ ↦ (1 : ℝ)) (samples s)

lemma empiricalDomainProb_def {Ω : Type*} {S n : ℕ} (samples : Fin S → Ω)
    (D : Fin n → Set Ω) :
    empiricalDomainProb samples D =
      fun j ↦ (S : ℝ)⁻¹ * ∑ s : Fin S, (D j).indicator (fun _ ↦ (1 : ℝ)) (samples s) :=
  rfl

@[simp]
lemma empiricalDomainProb_apply {Ω : Type*} {S n : ℕ} (samples : Fin S → Ω)
    (D : Fin n → Set Ω) (j : Fin n) :
    empiricalDomainProb samples D j =
      (S : ℝ)⁻¹ * ∑ s : Fin S, (D j).indicator (fun _ ↦ (1 : ℝ)) (samples s) :=
  rfl

end PrevalenceLinearSystem

section ClassificationAndLocalAccuracy

/-- A strict measurable partition `D : Fin n → Set Ω` of `Ω`. -/
def IsMeasurablePartition {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (D : Fin n → Set Ω) : Prop :=
  (∀ j, MeasurableSet (D j)) ∧ (∀ ⦃i j⦄, i ≠ j → Disjoint (D i) (D j)) ∧ (⋃ j, D j) = Set.univ

lemma isMeasurablePartition_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (D : Fin n → Set Ω) :
    IsMeasurablePartition D ↔
      (∀ j, MeasurableSet (D j)) ∧
      (∀ ⦃i j⦄, i ≠ j → Disjoint (D i) (D j)) ∧
      (⋃ j, D j) = Set.univ :=
  Iff.rfl

lemma IsMeasurablePartition.measurableSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {D : Fin n → Set Ω} (hD : IsMeasurablePartition D) (j : Fin n) :
    MeasurableSet (D j) :=
  hD.1 j

lemma IsMeasurablePartition.disjoint {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {D : Fin n → Set Ω} (hD : IsMeasurablePartition D) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (D i) (D j) :=
  hD.2.1 hij

lemma IsMeasurablePartition.iUnion_eq_univ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {D : Fin n → Set Ω} (hD : IsMeasurablePartition D) :
    (⋃ j, D j) = Set.univ :=
  hD.2.2

/-- An admissible classification partition satisfying full coverage and null overlaps under every
class measure `μ_ℓ`. -/
def IsAdmissiblePartition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) : Prop :=
  (∀ j, MeasurableSet (D j)) ∧
    (∀ j, classMeasure μ P j (⋃ k, D k) = 1) ∧
    (∀ j k, j ≠ k → ∀ ℓ, classMeasure μ P ℓ (D j ∩ D k) = 0)

lemma isAdmissiblePartition_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) :
    IsAdmissiblePartition μ P D ↔
      (∀ j, MeasurableSet (D j)) ∧
      (∀ j, classMeasure μ P j (⋃ k, D k) = 1) ∧
      (∀ j k, j ≠ k → ∀ ℓ, classMeasure μ P ℓ (D j ∩ D k) = 0) :=
  Iff.rfl

lemma IsAdmissiblePartition.measurableSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {P : Fin n → Ω → ℝ} {D : Fin n → Set Ω} (hD : IsAdmissiblePartition μ P D) (j : Fin n) :
    MeasurableSet (D j) :=
  hD.1 j

lemma IsAdmissiblePartition.classMeasure_iUnion_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {P : Fin n → Ω → ℝ} {D : Fin n → Set Ω}
    (hD : IsAdmissiblePartition μ P D) (j : Fin n) :
    classMeasure μ P j (⋃ k, D k) = 1 :=
  hD.2.1 j

lemma IsAdmissiblePartition.classMeasure_inter_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {P : Fin n → Ω → ℝ} {D : Fin n → Set Ω}
    (hD : IsAdmissiblePartition μ P D) {j k : Fin n} (hjk : j ≠ k) (ℓ : Fin n) :
    classMeasure μ P ℓ (D j ∩ D k) = 0 :=
  hD.2.2 j k hjk ℓ

/-- Prevalence-weighted false classification rate `\mathscr{L}(D_1, \dots, D_n)`. -/
noncomputable def classificationLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) : ℝ :=
  ∑ j, q j * ∫ r in (D j)ᶜ, P j r ∂μ

lemma classificationLoss_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (D : Fin n → Set Ω) :
    classificationLoss μ q P D = ∑ j, q j * ∫ r in (D j)ᶜ, P j r ∂μ :=
  rfl

/-- Tie boundary set `\mathscr{E}_j` where class `j` achieves maximal weighted density tied with at
least one other class `k ≠ j`. -/
def tieBoundarySet {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (j : Fin n) : Set Ω :=
  ⋃ (k : Fin n) (_ : k ≠ j),
    {r : Ω | q k * P k r = q j * P j r ∧ ∀ i, q i * P i r ≤ q j * P j r}

lemma tieBoundarySet_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (j : Fin n) :
    tieBoundarySet q P j =
      ⋃ (k : Fin n) (_ : k ≠ j),
        {r : Ω | q k * P k r = q j * P j r ∧ ∀ i, q i * P i r ≤ q j * P j r} :=
  rfl

@[simp]
lemma mem_tieBoundarySet_iff {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (j : Fin n)
    (r : Ω) :
    r ∈ tieBoundarySet q P j ↔
      ∃ k ≠ j, q k * P k r = q j * P j r ∧ ∀ i, q i * P i r ≤ q j * P j r := by
  simp only [tieBoundarySet, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- Strict Bayes-optimal classification domain where class `j` uniquely maximizes `q_i P_i(r)`. -/
def strictOptimalDomain {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (j : Fin n) :
    Set Ω :=
  {r : Ω | ∀ k, k ≠ j → q k * P k r < q j * P j r}

lemma strictOptimalDomain_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (j : Fin n) :
    strictOptimalDomain q P j = {r : Ω | ∀ k, k ≠ j → q k * P k r < q j * P j r} :=
  rfl

@[simp]
lemma mem_strictOptimalDomain_iff {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (j : Fin n) (r : Ω) :
    r ∈ strictOptimalDomain q P j ↔ ∀ k, k ≠ j → q k * P k r < q j * P j r :=
  Iff.rfl

/-- Deterministic tie-breaking sets `Z_{\mathscr{E}_k} = \mathscr{E}_k \setminus
\bigcup_{j < k} \mathscr{E}_j`. -/
def tiePartitionSet {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (k : Fin n) :
    Set Ω :=
  tieBoundarySet q P k \ ⋃ (j : Fin n) (_ : j < k), tieBoundarySet q P j

lemma tiePartitionSet_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (k : Fin n) :
    tiePartitionSet q P k =
      tieBoundarySet q P k \ ⋃ (j : Fin n) (_ : j < k), tieBoundarySet q P j :=
  rfl

@[simp]
lemma mem_tiePartitionSet_iff {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (k : Fin n) (r : Ω) :
    r ∈ tiePartitionSet q P k ↔
      r ∈ tieBoundarySet q P k ∧ ∀ j < k, r ∉ tieBoundarySet q P j := by
  simp [tiePartitionSet]

/-- Optimal classification domain `D_j^\star = \{r : \forall k \neq j, q_k P_k(r) < q_j P_j(r)\}
\cup Z_{\mathscr{E}_j}`. -/
def optimalDomain {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (j : Fin n) : Set Ω :=
  strictOptimalDomain q P j ∪ tiePartitionSet q P j

lemma optimalDomain_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (j : Fin n) :
    optimalDomain q P j = strictOptimalDomain q P j ∪ tiePartitionSet q P j :=
  rfl

@[simp]
lemma mem_optimalDomain_iff {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (j : Fin n) (r : Ω) :
    r ∈ optimalDomain q P j ↔ r ∈ strictOptimalDomain q P j ∨ r ∈ tiePartitionSet q P j :=
  Iff.rfl

/-- Local accuracy `Z(r, D_1, \dots, D_n) = q_k P_k(r) / Q(r)` when `r ∈ D_k` (and `0` if `r`
belongs to no `D_k`). -/
noncomputable def localAccuracy {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (D : Fin n → Set Ω) (r : Ω) : ℝ := by
  classical
  exact if h : ∃ k, r ∈ D k then
    (q (Classical.choose h) * P (Classical.choose h) r) / mixtureDensity q P r
  else 0

lemma localAccuracy_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (D : Fin n → Set Ω) (r : Ω) :
    localAccuracy q P D r = by
      classical
      exact if h : ∃ k, r ∈ D k then
        (q (Classical.choose h) * P (Classical.choose h) r) / mixtureDensity q P r
      else 0 :=
  rfl

lemma localAccuracy_eq_of_mem {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    {D : Fin n → Set Ω} (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (D i) (D j)) {k : Fin n} {r : Ω}
    (hr : r ∈ D k) :
    localAccuracy q P D r = (q k * P k r) / mixtureDensity q P r := by
  classical
  have hex : ∃ i, r ∈ D i := ⟨k, hr⟩
  rw [localAccuracy_def]
  split_ifs
  have hchoose : Classical.choose hex = k := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hr
  rw [hchoose]

/-- A measurement `r` is a multipoint if all weighted densities `q_i P_i(r)` are equal. -/
def IsMultipoint {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (r : Ω) : Prop :=
  ∀ i j, q i * P i r = q j * P j r

lemma isMultipoint_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (r : Ω) :
    IsMultipoint q P r ↔ ∀ i j, q i * P i r = q j * P j r :=
  Iff.rfl

@[simp]
lemma isMultipoint_iff {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (r : Ω) :
    IsMultipoint q P r ↔ ∀ i j, q i * P i r = q j * P j r :=
  Iff.rfl

end ClassificationAndLocalAccuracy

end Papers.arxiv_2210_02366
