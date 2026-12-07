module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Definitions for Quantum Measurement Optimality under Least-Squares Loss

This module formalizes the core definitions from *Only Classical Parameterised States have Optimal
Measurements under Least Squares Loss* (Wilfred Salmon, Sergii Strelchuk, David R. M.
Arvidsson-Shukur, `arXiv:2205.14142`), Sections 2–5 and Appendix A.

## Main definitions

* `leastSquaresLoss`: squared Euclidean loss `‖θ₁ - θ₂‖ ^ 2`.
* `classicalRisk`, `EstimatorDominates`, `IsAdmissibleEstimator`: classical risk, estimator
  dominance, and admissibility (Section 2, Eq. (1)–(2)).
* `quantumRisk`, `MeasurementAtLeastAsGood`, `MeasurementDominates`, `IsAdmissibleMeasurement`,
  `IsOptimalMeasurement`: risk of a quantum measurement-estimator pair, preorder `M ⪯ F`,
  dominance `M ≺ F`, admissibility, and optimality of POVMs (Sections 2–3).
* `basisPOVM`, `IsClassicalState`: projective measurement in a fixed orthonormal basis and
  classical parameterised quantum states (Section 3).
* `IsAdditivelyOptimal`, `IsMultiplicativelyOptimal`, `IsLocallyOptimal`,
  `IsAdditivelyLocallyOptimal`: approximate measurement optimality criteria (Section 4).
* `maxRelativeEntropy`: quantum max-relative entropy `D_max(ρ ‖ σ)` (Section 4, Eq. (18)).
* `KrausMeasurement`, `IsRefineable`: quantum instrument with post-measurement states and
  refineable measurements (Section 5, Eq. (20)).
* `IsBregmanGenerator`: continuously differentiable strictly convex generator for the Bregman
  divergence `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv` (Section 5, Eq. (19)).
* `classicalBayesRisk`, `IsBayesEstimator`, `IsUniqueBayesEstimator`, `IsBayesMeasurement`,
  `opLambda`, `opLambdaSq`, `avgState`, `avgWeightedState`, `anticommutator`: Bayesian risk and
  single-parameter Bayesian operators (Appendix A, Eq. (21)–(23)).
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Cslib.Quantum
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

/-! ### Loss functions and classical estimation (Section 2) -/

/-- The least-squares (squared Euclidean) loss function `L(θ₁, θ₂) = ‖θ₁ - θ₂‖²`. -/
@[expose] noncomputable def leastSquaresLoss {E : Type*} [NormedAddCommGroup E]
    (θ₁ θ₂ : E) : ℝ :=
  ‖θ₁ - θ₂‖ ^ 2

theorem leastSquaresLoss_nonneg {E : Type*} [NormedAddCommGroup E] (θ₁ θ₂ : E) :
    0 ≤ leastSquaresLoss θ₁ θ₂ :=
  sq_nonneg _

@[simp] theorem leastSquaresLoss_self {E : Type*} [NormedAddCommGroup E] (θ : E) :
    leastSquaresLoss θ θ = 0 := by
  simp [leastSquaresLoss]

theorem leastSquaresLoss_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (θ₁ θ₂ : E) :
    leastSquaresLoss θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  simp [leastSquaresLoss, sub_eq_zero]

theorem leastSquaresLoss_real (θ₁ θ₂ : ℝ) : leastSquaresLoss θ₁ θ₂ = (θ₁ - θ₂) ^ 2 := by
  simp [leastSquaresLoss]

theorem leastSquaresLoss_eq_norm_sq {E : Type*} [NormedAddCommGroup E] (θ₁ θ₂ : E) :
    leastSquaresLoss θ₁ θ₂ = ‖θ₁ - θ₂‖ ^ 2 :=
  rfl

/-- Expected risk `R(θ̂, θ) = ∑ a, p(θ, a) * L(θ̂(a), θ)` of an estimator `θ̂` under a family of
finite outcome probability distributions `p`. -/
@[expose] noncomputable def classicalRisk {E A : Type*} [Fintype A]
    (p : E → A → ℝ) (L : E → E → ℝ) (est : A → E) (θ : E) : ℝ :=
  ∑ a, p θ a * L (est a) θ

theorem classicalRisk_eq_sum {E A : Type*} [Fintype A]
    (p : E → A → ℝ) (L : E → E → ℝ) (est : A → E) (θ : E) :
    classicalRisk p L est θ = ∑ a, p θ a * L (est a) θ :=
  rfl

/-- Estimator `est₁` is at least as good as `est₂` on `Θ` if its risk is everywhere no larger. -/
@[expose] def EstimatorAtLeastAsGood {E A : Type*} [Fintype A]
    (p : E → A → ℝ) (Θ : Set E) (L : E → E → ℝ) (est₁ est₂ : A → E) : Prop :=
  ∀ θ ∈ Θ, classicalRisk p L est₁ θ ≤ classicalRisk p L est₂ θ

/-- Estimator `est₁` dominates `est₂` on `Θ` (Eq. (2)): always at least as good and strictly better
at some `θ ∈ Θ`. -/
@[expose] def EstimatorDominates {E A : Type*} [Fintype A]
    (p : E → A → ℝ) (Θ : Set E) (L : E → E → ℝ) (est₁ est₂ : A → E) : Prop :=
  EstimatorAtLeastAsGood p Θ L est₁ est₂ ∧
    ∃ θ ∈ Θ, classicalRisk p L est₁ θ < classicalRisk p L est₂ θ

/-- An estimator `est` taking values in `Θ` is admissible if no `Θ`-valued estimator dominates
it. -/
@[expose] def IsAdmissibleEstimator {E A : Type*} [Fintype A]
    (p : E → A → ℝ) (Θ : Set E) (L : E → E → ℝ) (est : A → E) : Prop :=
  (∀ a, est a ∈ Θ) ∧ ∀ est' : A → E, (∀ a, est' a ∈ Θ) → ¬ EstimatorDominates p Θ L est' est

/-! ### Quantum parameter estimation and measurement comparison (Sections 2–3) -/

/-- Risk `R(θ̂_M, θ) = ∑ a, Tr[ρ(θ) M_a] * L(θ̂_M(a), θ)` of a quantum measurement-estimator pair
`(M, est)` at parameter `θ`. -/
@[expose] noncomputable def quantumRisk {E A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (L : E → E → ℝ) (M : POVM A ι) (est : A → E) (θ : E) : ℝ :=
  ∑ a, M.densityProb (ρ θ) a * L (est a) θ

theorem quantumRisk_eq_classicalRisk {E A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (L : E → E → ℝ) (M : POVM A ι) (est : A → E) (θ : E) :
    quantumRisk ρ L M est θ = classicalRisk (fun θ' a => M.densityProb (ρ θ') a) L est θ :=
  rfl

theorem quantumRisk_eq_sum {E A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (L : E → E → ℝ) (M : POVM A ι) (est : A → E) (θ : E) :
    quantumRisk ρ L M est θ = ∑ a, M.densityProb (ρ θ) a * L (est a) θ :=
  rfl

/-- Measurement `M` is at least as good as `F` (`M ⪯ F`, Eq. (4)): for every `Θ`-valued estimator
`estF` on `F`, there exists a `Θ`-valued estimator `estM` on `M` with everywhere no larger risk. -/
@[expose] def MeasurementAtLeastAsGood {E A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ)
    (M : POVM A ι) (F : POVM B ι) : Prop :=
  ∀ estF : B → E, (∀ b, estF b ∈ Θ) →
    ∃ estM : A → E, (∀ a, estM a ∈ Θ) ∧
      ∀ θ ∈ Θ, quantumRisk ρ L M estM θ ≤ quantumRisk ρ L F estF θ

/-- Measurement `M` dominates `F` (`M ≺ F`): `M ⪯ F` and `¬ (F ⪯ M)`. -/
@[expose] def MeasurementDominates {E A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ)
    (M : POVM A ι) (F : POVM B ι) : Prop :=
  MeasurementAtLeastAsGood ρ Θ L M F ∧ ¬ MeasurementAtLeastAsGood ρ Θ L F M

/-- Reindex the outcomes of a POVM along an equivalence `e : A ≃ B`. -/
@[expose] noncomputable def reindexOutcomes {A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (e : A ≃ B) : POVM B ι where
  effect b := M.effect (e.symm b)
  posSemidef b := M.posSemidef (e.symm b)
  sum_effect := by
    rw [Equiv.sum_comp e.symm (fun a => M.effect a)]
    exact M.sum_effect

@[simp] theorem reindexOutcomes_effect {A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (e : A ≃ B) (b : B) :
    (reindexOutcomes M e).effect b = M.effect (e.symm b) :=
  rfl

theorem reindexOutcomes_densityProb {A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (e : A ≃ B) (ρ : Matrix ι ι ℂ) (b : B) :
    (reindexOutcomes M e).densityProb ρ b = M.densityProb ρ (e.symm b) :=
  rfl

theorem quantumRisk_reindexOutcomes {E A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (L : E → E → ℝ) (M : POVM A ι) (e : A ≃ B)
    (est : B → E) (θ : E) :
    quantumRisk ρ L (reindexOutcomes M e) est θ = quantumRisk ρ L M (est ∘ e) θ := by
  simp only [quantumRisk, reindexOutcomes_densityProb, Function.comp_apply]
  exact Fintype.sum_equiv e.symm _ _ fun b => by simp

theorem MeasurementAtLeastAsGood.refl {E A ι : Type*}
    [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ) (M : POVM A ι) :
    MeasurementAtLeastAsGood ρ Θ L M M :=
  fun est h => ⟨est, h, fun _ _ => le_rfl⟩

theorem MeasurementAtLeastAsGood.trans {E A B C ι : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ}
    {M : POVM A ι} {N : POVM B ι} {F : POVM C ι}
    (hMN : MeasurementAtLeastAsGood ρ Θ L M N)
    (hNF : MeasurementAtLeastAsGood ρ Θ L N F) :
    MeasurementAtLeastAsGood ρ Θ L M F := by
  intro estF hF
  obtain ⟨estN, hN, hleN⟩ := hNF estF hF
  obtain ⟨estM, hM, hleM⟩ := hMN estN hN
  exact ⟨estM, hM, fun θ hθ => (hleM θ hθ).trans (hleN θ hθ)⟩

theorem measurementAtLeastAsGood_reindex_right_iff {E A B C ι : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ)
    (M : POVM A ι) (F : POVM B ι) (e : B ≃ C) :
    MeasurementAtLeastAsGood ρ Θ L M (reindexOutcomes F e) ↔
      MeasurementAtLeastAsGood ρ Θ L M F := by
  constructor
  · intro h estF hF
    obtain ⟨estM, hM, hle⟩ := h (estF ∘ e.symm) (fun c => hF (e.symm c))
    refine ⟨estM, hM, fun θ hθ => ?_⟩
    have hq := hle θ hθ
    rw [quantumRisk_reindexOutcomes] at hq
    simpa [Function.comp_def] using hq
  · intro h estC hC
    obtain ⟨estM, hM, hle⟩ := h (estC ∘ e) (fun b => hC (e b))
    refine ⟨estM, hM, fun θ hθ => ?_⟩
    rw [quantumRisk_reindexOutcomes]
    exact hle θ hθ

theorem measurementAtLeastAsGood_reindex_left_iff {E A B C ι : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ)
    (M : POVM A ι) (e : A ≃ C) (F : POVM B ι) :
    MeasurementAtLeastAsGood ρ Θ L (reindexOutcomes M e) F ↔
      MeasurementAtLeastAsGood ρ Θ L M F := by
  constructor
  · intro h estF hF
    obtain ⟨estC, hC, hle⟩ := h estF hF
    refine ⟨estC ∘ e, fun a => hC (e a), fun θ hθ => ?_⟩
    have hq := hle θ hθ
    rwa [quantumRisk_reindexOutcomes] at hq
  · intro h estF hF
    obtain ⟨estM, hM, hle⟩ := h estF hF
    refine ⟨estM ∘ e.symm, fun c => hM (e.symm c), fun θ hθ => ?_⟩
    rw [quantumRisk_reindexOutcomes]
    simpa [Function.comp_def] using hle θ hθ

/-- A POVM `M` is **optimal** if `M ⪯ F` for every finite-outcome POVM `F` (Section 3).
Quantifying over `Fin n` is equivalent to quantifying over all finite outcome types in any
universe, as verified by `IsOptimalMeasurement.atLeastAsGood`. -/
@[expose] def IsOptimalMeasurement {E A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ) (M : POVM A ι) : Prop :=
  ∀ (n : ℕ) (F : POVM (Fin n) ι), MeasurementAtLeastAsGood ρ Θ L M F

/-- An optimal measurement is at least as good as every finite-outcome POVM `F` in any universe. -/
theorem IsOptimalMeasurement.atLeastAsGood {E A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ} {M : POVM A ι}
    (hM : IsOptimalMeasurement ρ Θ L M) (F : POVM B ι) :
    MeasurementAtLeastAsGood ρ Θ L M F := by
  let e := Fintype.equivFin B
  exact (measurementAtLeastAsGood_reindex_right_iff ρ Θ L M F e).mp
    (hM (Fintype.card B) (reindexOutcomes F e))

/-- A POVM `F` is **admissible** if no finite-outcome POVM dominates it (Section 3). -/
@[expose] def IsAdmissibleMeasurement {E A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ) (F : POVM A ι) : Prop :=
  ∀ (n : ℕ) (M : POVM (Fin n) ι), ¬ MeasurementDominates ρ Θ L M F

/-- An admissible measurement is not dominated by any finite-outcome POVM in any universe. -/
theorem IsAdmissibleMeasurement.not_dominates {E A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ} {F : POVM A ι}
    (hF : IsAdmissibleMeasurement ρ Θ L F) (M : POVM B ι) :
    ¬ MeasurementDominates ρ Θ L M F := by
  intro hdom
  let e := Fintype.equivFin B
  have h1 := (measurementAtLeastAsGood_reindex_left_iff ρ Θ L M e F).mpr hdom.1
  have h2 : ¬ MeasurementAtLeastAsGood ρ Θ L F (reindexOutcomes M e) :=
    mt (measurementAtLeastAsGood_reindex_right_iff ρ Θ L F M e).mp hdom.2
  exact hF (Fintype.card B) (reindexOutcomes M e) ⟨h1, h2⟩

theorem not_isAdmissibleMeasurement_of_dominates {E A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ}
    {M : POVM B ι} {F : POVM A ι} (hdom : MeasurementDominates ρ Θ L M F) :
    ¬ IsAdmissibleMeasurement ρ Θ L F :=
  fun hF => hF.not_dominates M hdom

/-! ### Projective basis POVMs and classical parameterised states (Section 3) -/

/-- The unitary change-of-basis matrix whose columns are the vectors of an orthonormal basis `b`. -/
noncomputable def unitaryOfOrthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) : Matrix ι ι ℂ :=
  (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis

theorem unitaryOfOrthonormalBasis_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    unitaryOfOrthonormalBasis b ∈ unitaryGroup ι ℂ :=
  (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b

theorem unitaryOfOrthonormalBasis_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (j i : ι) :
    unitaryOfOrthonormalBasis b j i = (b i).ofLp j := by
  simp [unitaryOfOrthonormalBasis, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]

/-- The projective measurement `M = {|i⟩⟨i|}` associated with an orthonormal basis `b`. -/
@[expose] noncomputable def basisPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) : POVM ι ι where
  effect i := pureState (b i)
  posSemidef i := posSemidef_pureState (b i)
  sum_effect := by
    let U := unitaryOfOrthonormalBasis b
    have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff.mp (unitaryOfOrthonormalBasis_mem b))
    rw [← hUU]
    ext j k
    simp only [Matrix.sum_apply, pureState_apply, Matrix.mul_apply, conjTranspose_apply,
      ← unitaryOfOrthonormalBasis_apply b, U]

@[simp] theorem basisPOVM_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i : ι) :
    (basisPOVM b).effect i = pureState (b i) :=
  rfl

theorem trace_pureState_mul_pureState {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) :
    (pureState u * pureState v).trace = inner ℂ u v * star (inner ℂ u v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  have h1 : ∀ i : ι, ∑ j : ι, u.ofLp i * star (u.ofLp j) * (v.ofLp j * star (v.ofLp i)) =
      (u.ofLp i * star (v.ofLp i)) * ∑ j : ι, star (u.ofLp j) * v.ofLp j := fun i => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h1, ← Finset.sum_mul]
  have hin : inner ℂ u v = ∑ j : ι, star (u.ofLp j) * v.ofLp j := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hst : star (inner ℂ u v) = ∑ i : ι, u.ofLp i * star (v.ofLp i) := by
    rw [hin, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [← hin, ← hst, mul_comm]

theorem basisPOVM_densityProb_sum_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (p : ι → ℝ) (i : ι) :
    (basisPOVM b).densityProb (∑ j, (p j : ℂ) • pureState (b j)) i = p i := by
  simp only [POVM.densityProb, basisPOVM_effect, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_pureState_mul_pureState,
    Complex.re_sum]
  rw [Finset.sum_eq_single i]
  · have hii : inner ℂ (b i) (b i) = 1 := by
      have h := orthonormal_iff_ite.mp b.orthonormal i i
      simp only [↓reduceIte] at h
      exact h
    rw [hii, star_one, mul_one, mul_one, Complex.ofReal_re]
  · intro j _ hji
    rw [b.orthonormal.2 hji.symm, zero_mul, mul_zero, Complex.zero_re]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A parameterised quantum state `ρ` on `Θ` is **classical** if there exists a `θ`-independent
orthonormal basis `{|i⟩}` and probability weights `{p_i(θ)}` such that
`ρ(θ) = ∑ i, p_i(θ) |i⟩⟨i|` for all `θ ∈ Θ` (Section 3). -/
@[expose] def IsClassicalState {E ι : Type*} [Fintype ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) : Prop :=
  ∃ (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (p : E → ι → ℝ),
    ∀ θ ∈ Θ, (∀ i, 0 ≤ p θ i) ∧ (∑ i, p θ i = 1) ∧
      ρ θ = ∑ i, (p θ i : ℂ) • pureState (b i)

theorem isClassicalState_iff_unitary_diagonal {E ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) :
    IsClassicalState ρ Θ ↔
      ∃ (U : Matrix ι ι ℂ), U ∈ unitaryGroup ι ℂ ∧ ∃ (p : E → ι → ℝ),
        ∀ θ ∈ Θ, (∀ i, 0 ≤ p θ i) ∧ (∑ i, p θ i = 1) ∧
          Uᴴ * ρ θ * U = diagonal (fun i => (p θ i : ℂ)) := by
  constructor
  · rintro ⟨b, p, hp⟩
    let U := unitaryOfOrthonormalBasis b
    have hU : U ∈ unitaryGroup ι ℂ := unitaryOfOrthonormalBasis_mem b
    refine ⟨U, hU, p, fun θ hθ => ?_⟩
    obtain ⟨hnn, hsum, hρ⟩ := hp θ hθ
    refine ⟨hnn, hsum, ?_⟩
    have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff'.mp hU)
    have hcol (i : ι) : pureState (b i) = U * single i i (1 : ℂ) * Uᴴ := by
      ext j k
      simp only [pureState_apply, Matrix.mul_apply, single_apply, conjTranspose_apply,
        ← unitaryOfOrthonormalBasis_apply b, U]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hyi; simp [Ne.symm hyi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro x _ hxi
        have hz : ∑ y : ι, unitaryOfOrthonormalBasis b j y *
            (if i = y ∧ i = x then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [Ne.symm hxi]
        rw [hz, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdiag : ρ θ = U * diagonal (fun i => (p θ i : ℂ)) * Uᴴ := by
      rw [hρ]
      have hpush : ∑ i : ι, (p θ i : ℂ) • pureState (b i) =
          ∑ i : ι, U * ((p θ i : ℂ) • single i i (1 : ℂ)) * Uᴴ :=
        Finset.sum_congr rfl fun i _ => by rw [hcol i, Matrix.mul_smul, Matrix.smul_mul]
      rw [hpush, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      ext j k
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, single_apply,
        diagonal_apply]
      by_cases hjk : j = k
      · subst hjk
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · refine (Finset.sum_eq_zero fun i _ => ?_).trans (by simp [hjk])
        by_cases hij : i = j
        · subst hij; simp [hjk]
        · simp [hij]
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.mul_assoc, hUU, Matrix.mul_one]
  · rintro ⟨U, hU, p, hp⟩
    have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
    have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
    let v : ι → EuclideanSpace ℂ ι := fun i => WithLp.toLp 2 (fun j => U j i)
    have horth : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro i j
      have hent := congrFun (congrFun hUU' i) j
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hent
      simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, eq_comm] using hent
    let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
      OrthonormalBasis.mkOfOrthogonalEqBot horth (by
        have hlin : LinearIndependent ℂ v := horth.linearIndependent
        have hcard : Fintype.card ι = Module.finrank ℂ (EuclideanSpace ℂ ι) :=
          finrank_euclideanSpace.symm
        have htop : Submodule.span ℂ (Set.range v) = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            ((finrank_span_eq_card hlin).trans hcard)
        rw [htop, Submodule.top_orthogonal_eq_bot])
    refine ⟨b, p, fun θ hθ => ?_⟩
    obtain ⟨hnn, hsum, hdiag⟩ := hp θ hθ
    refine ⟨hnn, hsum, ?_⟩
    have hρeq : ρ θ = U * diagonal (fun i => (p θ i : ℂ)) * Uᴴ := by
      calc ρ θ = (U * Uᴴ) * ρ θ * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * ρ θ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => (p θ i : ℂ)) * Uᴴ := by rw [hdiag]
    rw [hρeq]
    ext j k
    simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, pureState_apply]
    have hsimp : ∀ x : ι,
        (∑ y : ι, U j y * if y = x then (p θ y : ℂ) else 0) * star (U k x) =
          (p θ x : ℂ) * (U j x * star (U k x)) := fun x => by
      rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hyx; simp [hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hsimp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : b i = v i := by simp [b]
    rw [hbi]

/-! ### Approximately optimal measurements and max-relative entropy (Section 4) -/

/-- A measurement `M` is `ε`-additively optimal on `Θ` (Section 4(i), Eq. (13)). -/
@[expose] def IsAdditivelyOptimal {E A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ) (ε : ℝ) (M : POVM A ι) : Prop :=
  ∀ (n : ℕ) (F : POVM (Fin n) ι) (estF : Fin n → E), (∀ b, estF b ∈ Θ) →
    ∃ estM : A → E, (∀ a, estM a ∈ Θ) ∧
      ∀ θ ∈ Θ, quantumRisk ρ L M estM θ ≤ quantumRisk ρ L F estF θ + ε

/-- A measurement `M` is `η`-multiplicatively optimal on `Θ` (Section 4(ii), Eq. (14)). -/
@[expose] def IsMultiplicativelyOptimal {E A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ) (η : ℝ) (M : POVM A ι) : Prop :=
  ∀ (n : ℕ) (F : POVM (Fin n) ι) (estF : Fin n → E), (∀ b, estF b ∈ Θ) →
    ∃ estM : A → E, (∀ a, estM a ∈ Θ) ∧
      ∀ θ ∈ Θ, quantumRisk ρ L M estM θ ≤ (1 + η) * quantumRisk ρ L F estF θ

/-- A measurement `M` is `δ`-locally optimal on `Θ` with respect to Lebesgue measure `volume`
(Section 4(iii), Eq. (15)). -/
@[expose] def IsLocallyOptimal {E A ι : Type*} [MeasureSpace E]
    [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ) (δ : ENNReal) (M : POVM A ι) : Prop :=
  ∀ (n : ℕ) (F : POVM (Fin n) ι) (estF : Fin n → E), (∀ b, estF b ∈ Θ) →
    ∃ (estM : A → E) (S : Set E), (∀ a, estM a ∈ Θ) ∧ S ⊆ Θ ∧ volume S ≤ δ ∧
      ∀ θ ∈ Θ \ S, quantumRisk ρ L M estM θ ≤ quantumRisk ρ L F estF θ

/-- A measurement `M` is both `ε`-additively and `δ`-locally optimal (Section 4, Eq. (16)). -/
@[expose] def IsAdditivelyLocallyOptimal {E A ι : Type*} [MeasureSpace E]
    [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ) (ε : ℝ) (δ : ENNReal)
    (M : POVM A ι) : Prop :=
  ∀ (n : ℕ) (F : POVM (Fin n) ι) (estF : Fin n → E), (∀ b, estF b ∈ Θ) →
    ∃ (estM : A → E) (S : Set E), (∀ a, estM a ∈ Θ) ∧ S ⊆ Θ ∧ volume S ≤ δ ∧
      ∀ θ ∈ Θ \ S, quantumRisk ρ L M estM θ ≤ quantumRisk ρ L F estF θ + ε

/-- The loss diameter `d = sup_{θ, φ ∈ Θ} L(θ, φ)` of a parameter set `Θ` under loss `L`. -/
@[expose] noncomputable def lossDiameter {E : Type*} (Θ : Set E) (L : E → E → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ θ ∈ Θ, ∃ φ ∈ Θ, r = L θ φ}

/-- Quantum max-relative entropy `D_max(ρ ‖ σ) = inf { γ ∈ ℝ | ρ ≤ exp(γ) σ }` valued in
`EReal` (Section 4, Eq. (18)). Takes value `⊤` when `¬ SupportLE ρ σ`. -/
@[expose] noncomputable def maxRelativeEntropy {ι : Type*}
    (ρ σ : Matrix ι ι ℂ) : EReal :=
  sInf ((fun γ : ℝ => (γ : EReal)) '' {γ : ℝ | ρ ≤ Real.exp γ • σ})

theorem maxRelativeEntropy_eq_top_of_empty {ι : Type*} {ρ σ : Matrix ι ι ℂ}
    (hemp : {γ : ℝ | ρ ≤ Real.exp γ • σ} = ∅) :
    maxRelativeEntropy ρ σ = ⊤ := by
  simp [maxRelativeEntropy, hemp]

/-! ### Quantum instruments, refineability, and Bregman divergences (Section 5) -/

/-- A quantum measurement specified by Kraus / measurement operators `{K_i}` satisfying
`∑ i, K_i† K_i = 1`, with induced POVM effects `E_i = K_i† K_i` and post-measurement states
`ρ_i = K_i ρ K_i† / Tr(K_i ρ K_i†)` (Section 5, Eq. (20)). -/
@[ext] structure KrausMeasurement (A ι : Type*) [Fintype A] [Fintype ι] [DecidableEq ι] where
  /-- Measurement operator `K_a` for outcome `a`. -/
  op : A → Matrix ι ι ℂ
  /-- Completeness relation `∑ a, K_a† K_a = 1`. -/
  sum_conjTranspose_mul_self : ∑ a, (op a)ᴴ * op a = 1

namespace KrausMeasurement

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

/-- The POVM `{K_a† K_a}` associated to a Kraus measurement `{K_a}`. -/
@[expose] noncomputable def toPOVM (K : KrausMeasurement A ι) : POVM A ι where
  effect a := (K.op a)ᴴ * K.op a
  posSemidef a := posSemidef_conjTranspose_mul_self (K.op a)
  sum_effect := K.sum_conjTranspose_mul_self

@[simp] theorem toPOVM_effect (K : KrausMeasurement A ι) (a : A) :
    K.toPOVM.effect a = (K.op a)ᴴ * K.op a :=
  rfl

/-- The normalized post-measurement state `K_a ρ K_a† / Tr(K_a ρ K_a†)` for outcome `a`
(Eq. (20)). Well-defined whenever outcome `a` has strictly positive probability. -/
@[expose] noncomputable def postState (K : KrausMeasurement A ι) (ρ : Matrix ι ι ℂ) (a : A) :
    Matrix ι ι ℂ :=
  ((K.toPOVM.densityProb ρ a)⁻¹ : ℝ) • (K.op a * ρ * (K.op a)ᴴ)

theorem postState_eq (K : KrausMeasurement A ι) (ρ : Matrix ι ι ℂ) (a : A) :
    K.postState ρ a = ((K.toPOVM.densityProb ρ a)⁻¹ : ℝ) • (K.op a * ρ * (K.op a)ᴴ) :=
  rfl

theorem trace_op_mul_conjTranspose_re (K : KrausMeasurement A ι) (ρ : Matrix ι ι ℂ) (a : A) :
    (K.op a * ρ * (K.op a)ᴴ).trace.re = K.toPOVM.densityProb ρ a := by
  simp only [POVM.densityProb, toPOVM_effect]
  rw [Matrix.trace_mul_comm (K.op a * ρ), Matrix.mul_assoc]

theorem isDensityMatrix_postState (K : KrausMeasurement A ι) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) {a : A} (hpos : 0 < K.toPOVM.densityProb ρ a) :
    IsDensityMatrix (K.postState ρ a) where
  posSemidef := by
    rw [postState]
    exact (hρ.posSemidef.mul_mul_conjTranspose_same (K.op a)).smul (inv_nonneg.mpr hpos.le)
  trace_eq_one := by
    rw [postState, Matrix.trace_smul, Complex.real_smul]
    have hpsd := hρ.posSemidef.mul_mul_conjTranspose_same (K.op a)
    have htr_nn : (0 : ℂ) ≤ (K.op a * ρ * (K.op a)ᴴ).trace := hpsd.trace_nonneg
    have him : (K.op a * ρ * (K.op a)ᴴ).trace.im = 0 := (Complex.nonneg_iff.mp htr_nn).2.symm
    have htr_eq : (K.op a * ρ * (K.op a)ᴴ).trace = (K.toPOVM.densityProb ρ a : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re, trace_op_mul_conjTranspose_re]
      · rw [Complex.ofReal_im, him]
    rw [htr_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

end KrausMeasurement

/-- A Kraus measurement `K` is **refineable** for `ρ` on `Θ` if some outcome `i₀` has strictly
positive probability at two parameters `θ₁, θ₂ ∈ Θ` with distinct post-measurement states
(Section 5 and Appendix D, Eq. (20) & Eq. (68)). -/
@[expose] def IsRefineable {E A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (K : KrausMeasurement A ι) : Prop :=
  ∃ (i₀ : A) (θ₁ θ₂ : E), θ₁ ∈ Θ ∧ θ₂ ∈ Θ ∧
    0 < K.toPOVM.densityProb (ρ θ₁) i₀ ∧ 0 < K.toPOVM.densityProb (ρ θ₂) i₀ ∧
    K.postState (ρ θ₁) i₀ ≠ K.postState (ρ θ₂) i₀

/-- A continuously differentiable, strictly convex Bregman generator `g` with gradient `gradg` on a
convex domain `Θ` (Section 5, Eq. (19)). Pairs directly with
`Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv g gradg`. -/
structure IsBregmanGenerator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Θ : Set E) (g : E → ℝ) (gradg : E → E) : Prop where
  /-- The parameter domain `Θ` is convex. -/
  convex : Convex ℝ Θ
  /-- The generator `g` is strictly convex on `Θ`. -/
  strictConvexOn : StrictConvexOn ℝ Θ g
  /-- `gradg x` is the gradient of `g` at every `x ∈ Θ`. -/
  hasGradientAt : ∀ x ∈ Θ, HasGradientAt g (gradg x) x
  /-- The gradient map `gradg` is continuous on `Θ`. -/
  continuousOn_grad : ContinuousOn gradg Θ

/-! ### Bayesian estimation and single-parameter operators (Appendix A) -/

/-- Bayes risk `R_π(θ̂) = ∫ θ, R(θ̂, θ) dμ(θ)` of a classical estimator under a prior measure `μ`
(Appendix A, Eq. (21)). -/
@[expose] noncomputable def classicalBayesRisk {E A : Type*} [MeasurableSpace E] [Fintype A]
    (p : E → A → ℝ) (L : E → E → ℝ) (μ : Measure E) (est : A → E) : ℝ :=
  ∫ θ, classicalRisk p L est θ ∂μ

theorem classicalBayesRisk_eq_integral {E A : Type*} [MeasurableSpace E] [Fintype A]
    (p : E → A → ℝ) (L : E → E → ℝ) (μ : Measure E) (est : A → E) :
    classicalBayesRisk p L μ est = ∫ θ, classicalRisk p L est θ ∂μ :=
  rfl

/-- An estimator `estB` is Bayes for prior `μ` on `Θ` if it takes values in `Θ` and minimizes the
Bayes risk among all `Θ`-valued estimators. -/
@[expose] def IsBayesEstimator {E A : Type*} [MeasurableSpace E] [Fintype A]
    (p : E → A → ℝ) (Θ : Set E) (L : E → E → ℝ) (μ : Measure E) (estB : A → E) : Prop :=
  (∀ a, estB a ∈ Θ) ∧ ∀ est : A → E, (∀ a, est a ∈ Θ) →
    classicalBayesRisk p L μ estB ≤ classicalBayesRisk p L μ est

/-- An estimator `estB` is the unique Bayes estimator for prior `μ` on `Θ`. -/
@[expose] def IsUniqueBayesEstimator {E A : Type*} [MeasurableSpace E] [Fintype A]
    (p : E → A → ℝ) (Θ : Set E) (L : E → E → ℝ) (μ : Measure E) (estB : A → E) : Prop :=
  IsBayesEstimator p Θ L μ estB ∧
    ∀ est : A → E, (∀ a, est a ∈ Θ) →
      classicalBayesRisk p L μ est ≤ classicalBayesRisk p L μ estB → est = estB

/-- Bayes risk `R_π(M, θ̂_M) = ∫ θ, R(θ̂_M, θ) dμ(θ)` of a quantum measurement-estimator pair
under a prior measure `μ`. -/
@[expose] noncomputable def quantumBayesRisk {E A ι : Type*}
    [MeasurableSpace E] [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (L : E → E → ℝ) (μ : Measure E)
    (M : POVM A ι) (est : A → E) : ℝ :=
  ∫ θ, quantumRisk ρ L M est θ ∂μ

theorem quantumBayesRisk_eq_integral {E A ι : Type*}
    [MeasurableSpace E] [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (L : E → E → ℝ) (μ : Measure E)
    (M : POVM A ι) (est : A → E) :
    quantumBayesRisk ρ L μ M est = ∫ θ, quantumRisk ρ L M est θ ∂μ :=
  rfl

/-- A quantum measurement-estimator pair `(M, est)` is Bayes for prior `μ` on `Θ` if it minimizes
`quantumBayesRisk` over all finite-outcome measurement-estimator pairs. -/
@[expose] def IsBayesPair {E A ι : Type*}
    [MeasurableSpace E] [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ) (μ : Measure E)
    (M : POVM A ι) (est : A → E) : Prop :=
  (∀ a, est a ∈ Θ) ∧
    ∀ (n : ℕ) (F : POVM (Fin n) ι) (estF : Fin n → E), (∀ b, estF b ∈ Θ) →
      quantumBayesRisk ρ L μ M est ≤ quantumBayesRisk ρ L μ F estF

/-- A measurement `M` is Bayes for prior `μ` on `Θ` if there exists an estimator `est` such that
`(M, est)` is a Bayes pair (Appendix A). -/
@[expose] def IsBayesMeasurement {E A ι : Type*}
    [MeasurableSpace E] [Fintype A] [Fintype ι] [DecidableEq ι]
    (ρ : E → Matrix ι ι ℂ) (Θ : Set E) (L : E → E → ℝ) (μ : Measure E)
    (M : POVM A ι) : Prop :=
  ∃ est : A → E, IsBayesPair ρ Θ L μ M est

theorem IsBayesPair.le_any {E A B ι : Type*}
    [MeasurableSpace E] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ} {μ : Measure E}
    {M : POVM A ι} {est : A → E} (hM : IsBayesPair ρ Θ L μ M est)
    (F : POVM B ι) (estF : B → E) (hF : ∀ b, estF b ∈ Θ) :
    quantumBayesRisk ρ L μ M est ≤ quantumBayesRisk ρ L μ F estF := by
  let e := Fintype.equivFin B
  have h := hM.2 (Fintype.card B) (reindexOutcomes F e) (estF ∘ e.symm)
    (fun k => hF (e.symm k))
  have heq : quantumBayesRisk ρ L μ (reindexOutcomes F e) (estF ∘ e.symm) =
      quantumBayesRisk ρ L μ F estF := by
    simp only [quantumBayesRisk]
    congr 1
    ext θ
    rw [quantumRisk_reindexOutcomes]
    simp [Function.comp_def]
  rwa [heq] at h

/-- First-moment operator `Λ = ∑ i, θ̂(i) F_i` of a single-parameter measurement-estimator pair
(Appendix A, Eq. (22)). -/
@[expose] noncomputable def opLambda {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (F : POVM A ι) (est : A → ℝ) : Matrix ι ι ℂ :=
  ∑ i, (est i : ℂ) • F.effect i

theorem opLambda_eq_sum {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (F : POVM A ι) (est : A → ℝ) :
    opLambda F est = ∑ i, (est i : ℂ) • F.effect i :=
  rfl

/-- Second-moment operator `Λ₂ = ∑ i, θ̂(i)² F_i` of a single-parameter measurement-estimator pair
(Appendix A, Eq. (22)). -/
@[expose] noncomputable def opLambdaSq {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (F : POVM A ι) (est : A → ℝ) : Matrix ι ι ℂ :=
  ∑ i, ((est i ^ 2 : ℝ) : ℂ) • F.effect i

theorem opLambdaSq_eq_sum {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (F : POVM A ι) (est : A → ℝ) :
    opLambdaSq F est = ∑ i, ((est i ^ 2 : ℝ) : ℂ) • F.effect i :=
  rfl

theorem isHermitian_opLambda {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (F : POVM A ι) (est : A → ℝ) : (opLambda F est).IsHermitian := by
  unfold opLambda
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (F.posSemidef i).isHermitian.eq]

/-- Prior-averaged state `ρ̄ = ∫ θ, ρ(θ) dμ(θ)` defined entrywise (Appendix A, Eq. (23)). -/
@[expose] noncomputable def avgState {ι : Type*}
    (ρ : ℝ → Matrix ι ι ℂ) (μ : Measure ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ θ, ρ θ i j ∂μ

theorem avgState_apply {ι : Type*} (ρ : ℝ → Matrix ι ι ℂ) (μ : Measure ℝ) (i j : ι) :
    avgState ρ μ i j = ∫ θ, ρ θ i j ∂μ :=
  rfl

/-- Prior-weighted first-moment state `ρ̄' = ∫ θ, θ ρ(θ) dμ(θ)` defined entrywise
(Appendix A, Eq. (23)). -/
@[expose] noncomputable def avgWeightedState {ι : Type*}
    (ρ : ℝ → Matrix ι ι ℂ) (μ : Measure ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ θ, (θ : ℂ) * ρ θ i j ∂μ

theorem avgWeightedState_apply {ι : Type*} (ρ : ℝ → Matrix ι ι ℂ) (μ : Measure ℝ) (i j : ι) :
    avgWeightedState ρ μ i j = ∫ θ, (θ : ℂ) * ρ θ i j ∂μ :=
  rfl

/-- Matrix anticommutator `{A, B} = A B + B A`. -/
@[expose] def anticommutator {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B + B * A

theorem anticommutator_eq_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    anticommutator A B = A * B + B * A :=
  rfl

end Papers.arxiv_2205_14142
