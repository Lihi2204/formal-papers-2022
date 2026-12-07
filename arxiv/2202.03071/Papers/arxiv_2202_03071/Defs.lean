module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Vu, Toan Tran, Man-Chung Yue, Viet Anh
   Nguyen, "Distributionally Robust Fair Principal Components via Geodesic Descents",
   arXiv:2202.03071 (v1), https://arxiv.org/abs/2202.03071. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Core Definitions for Distributionally Robust Fair PCA

This module formalizes the foundational definitions and structural identities from Sections 2,
3.1–3.2, and Appendix B of Hieu Vu, Toan Tran, Man-Chung Yue, and Viet Anh Nguyen,
"Distributionally Robust Fair Principal Components via Geodesic Descents" (`arXiv:2202.03071v1`):

* Quadratic reconstruction error `reconstructionError` $\ell(V, X) = \|X - V V^\top X\|_2^2$ and
  its trace-second-moment representation on the real Stiefel manifold.
* Subgroup marginal weights `subgroupProb`, subgroup conditional distributions `condDist`, and
  mixture joint distributions `jointMeasure` on $\mathbb{R}^d \times \mathcal{A}$.
* Conditional expected reconstruction error `condExpectedLoss`, fair projection predicate
  `IsFairProjection` (`def:fair-PCA`), binary unfairness `unfairness`, generalized pairwise
  unfairness `genUnfairness` (`def:gen-unfair`), and fairness-aware PCA objective `fairPCAObj`.
* Bures–Wasserstein divergence `wassersteinDiv` (`def:Wasserstein`), moment-based Wasserstein
  ambiguity set `ambiguitySet`, distributionally robust inner objectives `droInnerVal` and
  `genDroInnerVal`, and the nominal PCA recovery identity (`droInnerVal_zero_zero`).

## Main declarations

* `Papers.arxiv_2202_03071.reconstructionError`
* `Papers.arxiv_2202_03071.subgroupProb`, `Papers.arxiv_2202_03071.condDist`,
  `Papers.arxiv_2202_03071.jointMeasure`
* `Papers.arxiv_2202_03071.condExpectedLoss`, `Papers.arxiv_2202_03071.IsFairProjection`,
  `Papers.arxiv_2202_03071.unfairness`, `Papers.arxiv_2202_03071.genUnfairness`,
  `Papers.arxiv_2202_03071.fairPCAObj`
* `Papers.arxiv_2202_03071.wassersteinDiv`, `Papers.arxiv_2202_03071.ambiguitySet`,
  `Papers.arxiv_2202_03071.droInnerVal`, `Papers.arxiv_2202_03071.genDroInnerVal`
* `Papers.arxiv_2202_03071.droInnerVal_zero_zero`

## Source correspondence

* `iclr2022_conference.tex` lines 108–113:
  `reconstructionError`, `integral_reconstructionError_eq_inner_secondMoment`.
* `iclr2022_conference.tex` Definition 2.1 (`def:fair-PCA`, lines 126–131): `IsFairProjection`.
* `iclr2022_conference.tex` lines 145–151, equation (3) (`eq:fair-aware`): `unfairness`,
  `fairPCAObj`.
* `iclr2022_conference.tex` Definition 3.1 (`def:Wasserstein`, lines 167–172): `wassersteinDiv`.
* `iclr2022_conference.tex` equations (4) (`eq:fair-dro`) and (5) (`eq:B-def`) (lines 159–161,
  188–196): `ambiguitySet`, `droInnerVal`.
* `iclr2022_conference.tex` Remark 3.4 (lines 267–269): `droInnerVal_zero_zero`.
* `iclr2022_conference.tex` Definition 7.1 (`def:gen-unfair`) and equation (12) (`eq:fair-dro-gen`)
  (lines 661–672): `genUnfairness`, `genDroInnerVal`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Frobenius MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2202_03071

/-! ### 1. Quadratic reconstruction error and Stiefel orthogonal projections -/

section ReconstructionError

/-- Quadratic reconstruction error $\ell(V, x) = \|x - V V^\top x\|_2^2$ for a projection matrix
`V : Matrix (Fin d) (Fin k) ℝ` and vector `x : EuclideanSpace ℝ (Fin d)`. -/
@[expose] def reconstructionError {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - (V * Vᵀ).toEuclideanLin x‖ ^ 2

/-- Definitional expansion of `reconstructionError`. -/
theorem reconstructionError_def {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reconstructionError V x = ‖x - (V * Vᵀ).toEuclideanLin x‖ ^ 2 := rfl

/-- Evaluation lemma for `reconstructionError`. -/
@[simp, grind =]
theorem reconstructionError_apply {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reconstructionError V x = ‖x - (V * Vᵀ).toEuclideanLin x‖ ^ 2 := rfl

/-- Nonnegativity of `reconstructionError`. -/
theorem reconstructionError_nonneg {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ reconstructionError V x :=
  sq_nonneg _

/-- Complementary projection matrix `P = I_d - V Vᵀ` associated with `V`. -/
@[expose] def complProj {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) - V * Vᵀ

/-- Definitional expansion of `complProj`. -/
theorem complProj_def {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ) :
    complProj V = (1 : Matrix (Fin d) (Fin d) ℝ) - V * Vᵀ := rfl

/-- Evaluation lemma for `complProj`. -/
@[simp, grind =]
theorem complProj_apply {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ) :
    complProj V = (1 : Matrix (Fin d) (Fin d) ℝ) - V * Vᵀ := rfl

/-- `complProj V` is symmetric for every `V`. -/
theorem complProj_transpose {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ) :
    (complProj V)ᵀ = complProj V := by
  rw [complProj_apply, transpose_sub, transpose_one, transpose_mul, transpose_transpose]

/-- `complProj V` is idempotent whenever `V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem complProj_mul_self {d k : ℕ} {V : Matrix (Fin d) (Fin k) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    complProj V * complProj V = complProj V := by
  have hVtV : Vᵀ * V = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hV)
  simp only [complProj_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc V Vᵀ (V * Vᵀ), ← Matrix.mul_assoc Vᵀ V Vᵀ, hVtV,
    sub_self, sub_zero]

private lemma inner_toEuclideanLin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, Aᵀ.toEuclideanLin y⟫ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- On the Stiefel manifold `Vᵀ * V = I_k`, `reconstructionError V x` equals the quadratic form
`⟪x, (I_d - V Vᵀ) x⟫`. -/
theorem reconstructionError_eq_inner {d k : ℕ} {V : Matrix (Fin d) (Fin k) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    reconstructionError V x = ⟪x, (complProj V).toEuclideanLin x⟫ := by
  let P := complProj V
  have hPt : Pᵀ = P := complProj_transpose V
  have hPP : P * P = P := complProj_mul_self hV
  have hx : x - (V * Vᵀ).toEuclideanLin x = P.toEuclideanLin x := by
    simp [P, complProj_apply, Matrix.toLpLin_one]
  rw [reconstructionError_apply, hx, ← real_inner_self_eq_norm_sq,
    inner_toEuclideanLin P x (P.toEuclideanLin x), ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul, hPt, hPP]

/-- Expected quadratic reconstruction error under a finite-second-moment measure `μ` equals the
Frobenius inner product `⟪I_d - V Vᵀ, secondMomentMatrix μ id⟫`. -/
theorem integral_reconstructionError_eq_inner_secondMoment {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : MemLp id 2 μ) :
    ∫ x, reconstructionError V x ∂μ =
      ⟪complProj V, ProbabilityTheory.secondMomentMatrix μ id⟫ := by
  let P := complProj V
  have hPt : Pᵀ = P := complProj_transpose V
  have hPP : P * P = P := complProj_mul_self hV
  have hint : ∀ x, reconstructionError V x = ‖P.toEuclideanLin (id x)‖ ^ 2 := fun x ↦ by
    simp [P, complProj_apply, Matrix.toLpLin_one]
  simp_rw [hint]
  rw [ProbabilityTheory.integral_norm_mulVec_sq hμ P, hPt, hPP,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    hPt]

end ReconstructionError

/-! ### 2. Subgroup conditional distributions, fairness criteria, and mixture measures -/

section Fairness

/-- Subgroup marginal weight `Q(ℝ^d × {a})` of sensitive attribute value `a : α`. -/
@[expose] def subgroupProb {d : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (a : α) : ℝ :=
  Q.real (Set.univ ×ˢ ({a} : Set α))

/-- Definitional expansion of `subgroupProb`. -/
theorem subgroupProb_def {d : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (a : α) :
    subgroupProb Q a = Q.real (Set.univ ×ˢ ({a} : Set α)) := rfl

/-- Evaluation lemma for `subgroupProb`. -/
@[simp, grind =]
theorem subgroupProb_apply {d : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (a : α) :
    subgroupProb Q a = Q.real (Set.univ ×ˢ ({a} : Set α)) := rfl

/-- Nonnegativity of `subgroupProb`. -/
theorem subgroupProb_nonneg {d : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (a : α) : 0 ≤ subgroupProb Q a :=
  ENNReal.toReal_nonneg

/-- Conditional distribution of `X` given `A = a` for a joint distribution `Q` on
`EuclideanSpace ℝ (Fin d) × α`. -/
@[expose] def condDist {d : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (a : α) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Q (Set.univ ×ˢ ({a} : Set α)))⁻¹ • ((Q.restrict (Set.univ ×ˢ ({a} : Set α))).map Prod.fst)

/-- Definitional expansion of `condDist`. -/
theorem condDist_def {d : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (a : α) :
    condDist Q a =
      (Q (Set.univ ×ˢ ({a} : Set α)))⁻¹ • ((Q.restrict (Set.univ ×ˢ ({a} : Set α))).map Prod.fst) :=
  rfl

/-- Evaluation lemma for `condDist` on measurable sets. -/
theorem condDist_apply {d : ℕ} {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (a : α)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    condDist Q a S = (Q (Set.univ ×ˢ ({a} : Set α)))⁻¹ * Q (S ×ˢ ({a} : Set α)) := by
  have hmeas : MeasurableSet ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ ({a} : Set α)) :=
    MeasurableSet.univ.prod (measurableSet_singleton a)
  rw [condDist_def, smul_apply, smul_eq_mul, Measure.map_apply measurable_fst hS,
    Measure.restrict_apply (measurable_fst hS)]
  congr 2
  ext ⟨x, b⟩
  simp [and_comm]

/-- Whenever `0 < subgroupProb Q a`, `condDist Q a` is a probability measure. -/
theorem isProbabilityMeasure_condDist {d : ℕ} {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (a : α)
    (ha : 0 < subgroupProb Q a) : IsProbabilityMeasure (condDist Q a) := by
  refine ⟨?_⟩
  rw [condDist_apply Q a MeasurableSet.univ]
  have hne0 : Q (Set.univ ×ˢ ({a} : Set α)) ≠ 0 := by
    intro h0
    rw [subgroupProb_apply, Measure.real, h0, ENNReal.toReal_zero] at ha
    exact lt_irrefl 0 ha
  have hnetop : Q (Set.univ ×ˢ ({a} : Set α)) ≠ ∞ := by
    intro htop
    rw [subgroupProb_apply, Measure.real, htop, ENNReal.toReal_top] at ha
    exact lt_irrefl 0 ha
  exact ENNReal.inv_mul_cancel hne0 hnetop

/-- Mixture joint measure on `EuclideanSpace ℝ (Fin d) × α` formed from subgroup weights `p`
and conditional distributions `Qsub`. -/
@[expose] def jointMeasure {d : ℕ} {α : Type*} [MeasurableSpace α]
    (p : α → ℝ) (Qsub : α → Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × α) :=
  Measure.sum fun a : α ↦ (ENNReal.ofReal (p a)) • ((Qsub a).map (fun x ↦ (x, a)))

/-- Definitional expansion of `jointMeasure`. -/
theorem jointMeasure_def {d : ℕ} {α : Type*} [MeasurableSpace α]
    (p : α → ℝ) (Qsub : α → Measure (EuclideanSpace ℝ (Fin d))) :
    jointMeasure p Qsub =
      Measure.sum fun a : α ↦ (ENNReal.ofReal (p a)) • ((Qsub a).map (fun x ↦ (x, a))) :=
  rfl

/-- Evaluation of `jointMeasure p Qsub` on product rectangles `S ×ˢ {a}`. -/
theorem jointMeasure_prod_singleton {d : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : α → ℝ) (Qsub : α → Measure (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (a : α) :
    jointMeasure p Qsub (S ×ˢ ({a} : Set α)) = ENNReal.ofReal (p a) * Qsub a S := by
  classical
  rcases nonempty_fintype α with ⟨_⟩
  have hprod : MeasurableSet (S ×ˢ ({a} : Set α)) := hS.prod (measurableSet_singleton a)
  rw [jointMeasure_def, Measure.sum_apply _ hprod, tsum_fintype]
  have hterm : ∀ b : α,
      ((ENNReal.ofReal (p b)) • ((Qsub b).map (fun x ↦ (x, b)))) (S ×ˢ ({a} : Set α)) =
        if b = a then ENNReal.ofReal (p a) * Qsub a S else 0 := by
    intro b
    have hmap : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, b)) := by fun_prop
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmap hprod]
    by_cases hba : b = a
    · subst hba
      have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, b)) ⁻¹' (S ×ˢ ({b} : Set α)) = S := by
        ext x
        simp
      rw [hpre, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · have hemp : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, b)) ⁻¹' (S ×ˢ ({a} : Set α)) = ∅ := by
        ext x
        simp [hba]
      rw [hemp, measure_empty, mul_zero, ite_eq_right_iff.mpr fun h ↦ (hba h).elim]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ a)).elim]

/-- `jointMeasure p Qsub` is a probability measure whenever `p` is a probability simplex vector
and each `Qsub a` is a probability measure. -/
theorem isProbabilityMeasure_jointMeasure {d : ℕ} {α : Type*} [Fintype α] [MeasurableSpace α]
    {p : α → ℝ} {Qsub : α → Measure (EuclideanSpace ℝ (Fin d))}
    (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : α, p a = 1)
    (hQ : ∀ a, IsProbabilityMeasure (Qsub a)) :
    IsProbabilityMeasure (jointMeasure p Qsub) := by
  refine ⟨?_⟩
  rw [jointMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hterm : ∀ a : α,
      ((ENNReal.ofReal (p a)) • ((Qsub a).map (fun x ↦ (x, a)))) Set.univ =
        ENNReal.ofReal (p a) := by
    intro a
    have hmap : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, a)) := by fun_prop
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmap MeasurableSet.univ,
      Set.preimage_univ, (hQ a).measure_univ, mul_one]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp_nonneg a), hp_sum,
    ENNReal.ofReal_one]

/-- Conditional expected reconstruction error `E_Q[ℓ(V, X) | A = a]`. -/
@[expose] def condExpectedLoss {d k : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (V : Matrix (Fin d) (Fin k) ℝ) (a : α) : ℝ :=
  ∫ x, reconstructionError V x ∂(condDist Q a)

/-- Definitional expansion of `condExpectedLoss`. -/
theorem condExpectedLoss_def {d k : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (V : Matrix (Fin d) (Fin k) ℝ) (a : α) :
    condExpectedLoss Q V a = ∫ x, reconstructionError V x ∂(condDist Q a) := rfl

/-- Evaluation lemma for `condExpectedLoss`. -/
@[simp, grind =]
theorem condExpectedLoss_apply {d k : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (V : Matrix (Fin d) (Fin k) ℝ) (a : α) :
    condExpectedLoss Q V a = ∫ x, reconstructionError V x ∂(condDist Q a) := rfl

/-- **Fair projection** (`def:fair-PCA`): `V ∈ stiefelMatrixSet (Fin d) (Fin k)` has equal
conditional expected reconstruction error across all subgroups `a, a' : α`. -/
@[expose] def IsFairProjection {d k : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (V : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
    ∀ a a' : α, condExpectedLoss Q V a = condExpectedLoss Q V a'

/-- Characterization of `IsFairProjection`. -/
@[simp, grind =]
theorem isFairProjection_iff {d k : ℕ} {α : Type*} [MeasurableSpace α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) (V : Matrix (Fin d) (Fin k) ℝ) :
    IsFairProjection Q V ↔
      V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
        ∀ a a' : α, condExpectedLoss Q V a = condExpectedLoss Q V a' := Iff.rfl

/-- Binary unfairness measure $\mathbb{U}(V, \mathbb{Q}) = |\mathbb{E}_{\mathbb{Q}}[\ell(V, X) \mid
A = 0] - \mathbb{E}_{\mathbb{Q}}[\ell(V, X) \mid A = 1]|$. -/
@[expose] def unfairness {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)) : ℝ :=
  |condExpectedLoss Q V 0 - condExpectedLoss Q V 1|

/-- Definitional expansion of `unfairness`. -/
theorem unfairness_def {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)) :
    unfairness V Q = |condExpectedLoss Q V 0 - condExpectedLoss Q V 1| := rfl

/-- Evaluation lemma for `unfairness`. -/
@[simp, grind =]
theorem unfairness_apply {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)) :
    unfairness V Q = |condExpectedLoss Q V 0 - condExpectedLoss Q V 1| := rfl

/-- Generalized pairwise unfairness measure (`def:gen-unfair`):
maximum pairwise absolute difference of conditional expected error across subgroups. -/
@[expose] def genUnfairness {d k : ℕ} {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (V : Matrix (Fin d) (Fin k) ℝ) (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : α × α ↦ |condExpectedLoss Q V p.1 - condExpectedLoss Q V p.2|)

/-- Definitional expansion of `genUnfairness`. -/
theorem genUnfairness_def {d k : ℕ} {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (V : Matrix (Fin d) (Fin k) ℝ) (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) :
    genUnfairness V Q = Finset.univ.sup' Finset.univ_nonempty
      (fun p : α × α ↦ |condExpectedLoss Q V p.1 - condExpectedLoss Q V p.2|) := rfl

/-- For binary attributes `α = Fin 2`, `genUnfairness V Q` coincides with `unfairness V Q`. -/
theorem genUnfairness_finTwo_eq_unfairness {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)) :
    genUnfairness V Q = unfairness V Q := by
  rw [genUnfairness_def, unfairness_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun ⟨a, b⟩ _ ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [abs_sub_comm]
  · exact Finset.le_sup'
      (fun p : Fin 2 × Fin 2 ↦ |condExpectedLoss Q V p.1 - condExpectedLoss Q V p.2|)
      (Finset.mem_univ (0, 1))

/-- Fairness-aware PCA objective
$\mathbb{E}_{\mathbb{Q}}[\ell(V, X)] + \lambda \mathbb{U}(V, \mathbb{Q})$. -/
@[expose] def fairPCAObj {d k : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)) (lam : ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  (∫ z, reconstructionError V z.1 ∂Q) + lam * unfairness V Q

/-- Definitional expansion of `fairPCAObj`. -/
theorem fairPCAObj_def {d k : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)) (lam : ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) :
    fairPCAObj Q lam V = (∫ z, reconstructionError V z.1 ∂Q) + lam * unfairness V Q := rfl

/-- Evaluation lemma for `fairPCAObj`. -/
@[simp, grind =]
theorem fairPCAObj_apply {d k : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)) (lam : ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) :
    fairPCAObj Q lam V = (∫ z, reconstructionError V z.1 ∂Q) + lam * unfairness V Q := rfl

end Fairness

/-! ### 3. Bures–Wasserstein divergence, ambiguity set, and DRO problems -/

section WassersteinDRO

/-- Bures–Wasserstein divergence (`def:Wasserstein`) between two distributions `Q₁, Q₂` on
$\mathbb{R}^d$, equal to $\|\mu_1 - \mu_2\|_2^2 + \mathrm{tr}(\Sigma_1 + \Sigma_2 -
2(\Sigma_1^{1/2} \Sigma_2 \Sigma_1^{1/2})^{1/2})$. -/
@[expose] def wassersteinDiv {d : ℕ} (Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  TauCeti.gaussianWassersteinSq
    (∫ x, x ∂Q₁) (∫ x, x ∂Q₂) (TauCeti.covMatrix Q₁) (TauCeti.covMatrix Q₂)

/-- Definitional expansion of `wassersteinDiv`. -/
theorem wassersteinDiv_def {d : ℕ} (Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))) :
    wassersteinDiv Q₁ Q₂ = TauCeti.gaussianWassersteinSq
      (∫ x, x ∂Q₁) (∫ x, x ∂Q₂) (TauCeti.covMatrix Q₁) (TauCeti.covMatrix Q₂) := rfl

/-- Nonnegativity of `wassersteinDiv` for finite-second-moment measures. -/
theorem wassersteinDiv_nonneg {d : ℕ} {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    (hQ₁ : MemLp id 2 Q₁) (hQ₂ : MemLp id 2 Q₂) :
    0 ≤ wassersteinDiv Q₁ Q₂ :=
  MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef
    (TauCeti.posSemidef_covMatrix Q₁ hQ₁) (TauCeti.posSemidef_covMatrix Q₂ hQ₂) _ _

/-- Symmetry of `wassersteinDiv` for finite-second-moment measures. -/
theorem wassersteinDiv_comm {d : ℕ} {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    (hQ₁ : MemLp id 2 Q₁) (hQ₂ : MemLp id 2 Q₂) :
    wassersteinDiv Q₁ Q₂ = wassersteinDiv Q₂ Q₁ :=
  MeasureTheory.gaussianWassersteinSq_comm
    (TauCeti.posSemidef_covMatrix Q₁ hQ₁) (TauCeti.posSemidef_covMatrix Q₂ hQ₂) _ _

/-- Reflexivity `wassersteinDiv Q Q = 0` for finite-second-moment measures. -/
theorem wassersteinDiv_self {d : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure Q] (hQ : MemLp id 2 Q) :
    wassersteinDiv Q Q = 0 :=
  MeasureTheory.gaussianWassersteinSq_self (TauCeti.posSemidef_covMatrix Q hQ) _

/-- Moment-based Wasserstein ambiguity set $\mathbb{B}(\widehat{\mathbb{P}})$ (`eq:B-def`):
joint probability measures $\mathbb{Q}$ decomposing as $\mathbb{Q}(\mathbb{X} \times \{a\}) =
\widehat{p}_a \mathbb{Q}_a(\mathbb{X})$ with finite second moments and
$\mathds{W}(\mathbb{Q}_a, \widehat{\mathbb{P}}_a) \le \varepsilon_a$
for every $a \in \mathcal{A}$. -/
@[expose] def ambiguitySet {d : ℕ} {α : Type*} [MeasurableSpace α]
    (Phat : Measure (EuclideanSpace ℝ (Fin d) × α)) (eps : α → ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d) × α)) :=
  {Q | IsProbabilityMeasure Q ∧
    ∃ Qsub : α → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ a, IsProbabilityMeasure (Qsub a) ∧ MemLp id 2 (Qsub a)) ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
        ∀ a, Q (S ×ˢ ({a} : Set α)) = ENNReal.ofReal (subgroupProb Phat a) * Qsub a S) ∧
      (∀ a, wassersteinDiv (Qsub a) (condDist Phat a) ≤ eps a)}

/-- Definitional expansion of `ambiguitySet`. -/
theorem ambiguitySet_def {d : ℕ} {α : Type*} [MeasurableSpace α]
    (Phat : Measure (EuclideanSpace ℝ (Fin d) × α)) (eps : α → ℝ) :
    ambiguitySet Phat eps =
      {Q | IsProbabilityMeasure Q ∧
        ∃ Qsub : α → Measure (EuclideanSpace ℝ (Fin d)),
          (∀ a, IsProbabilityMeasure (Qsub a) ∧ MemLp id 2 (Qsub a)) ∧
          (∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
            ∀ a, Q (S ×ˢ ({a} : Set α)) = ENNReal.ofReal (subgroupProb Phat a) * Qsub a S) ∧
          (∀ a, wassersteinDiv (Qsub a) (condDist Phat a) ≤ eps a)} := rfl

/-- Membership criterion for `ambiguitySet`. -/
@[simp, grind =]
theorem mem_ambiguitySet_iff {d : ℕ} {α : Type*} [MeasurableSpace α]
    (Phat : Measure (EuclideanSpace ℝ (Fin d) × α)) (eps : α → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) :
    Q ∈ ambiguitySet Phat eps ↔
      IsProbabilityMeasure Q ∧
        ∃ Qsub : α → Measure (EuclideanSpace ℝ (Fin d)),
          (∀ a, IsProbabilityMeasure (Qsub a) ∧ MemLp id 2 (Qsub a)) ∧
          (∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
            ∀ a, Q (S ×ˢ ({a} : Set α)) = ENNReal.ofReal (subgroupProb Phat a) * Qsub a S) ∧
          (∀ a, wassersteinDiv (Qsub a) (condDist Phat a) ≤ eps a) := Iff.rfl

/-- Inner worst-case objective of the distributionally robust fair PCA problem (`eq:fair-dro`). -/
@[expose] def droInnerVal {d k : ℕ} (Phat : Measure (EuclideanSpace ℝ (Fin d) × Fin 2))
    (eps : Fin 2 → ℝ) (lam : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  sSup ((fun Q ↦ fairPCAObj Q lam V) '' ambiguitySet Phat eps)

/-- Definitional expansion of `droInnerVal`. -/
theorem droInnerVal_def {d k : ℕ} (Phat : Measure (EuclideanSpace ℝ (Fin d) × Fin 2))
    (eps : Fin 2 → ℝ) (lam : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) :
    droInnerVal Phat eps lam V = sSup ((fun Q ↦ fairPCAObj Q lam V) '' ambiguitySet Phat eps) :=
  rfl

/-- Inner worst-case objective for non-binary generalized fair PCA (`eq:fair-dro-gen`). -/
@[expose] def genDroInnerVal {d k : ℕ} {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (Phat : Measure (EuclideanSpace ℝ (Fin d) × α))
    (eps : α → ℝ) (lam : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  sSup ((fun Q ↦ (∫ z, reconstructionError V z.1 ∂Q) + lam * genUnfairness V Q) ''
    ambiguitySet Phat eps)

/-- Definitional expansion of `genDroInnerVal`. -/
theorem genDroInnerVal_def {d k : ℕ} {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (Phat : Measure (EuclideanSpace ℝ (Fin d) × α))
    (eps : α → ℝ) (lam : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) :
    genDroInnerVal Phat eps lam V =
      sSup ((fun Q ↦ (∫ z, reconstructionError V z.1 ∂Q) + lam * genUnfairness V Q) ''
        ambiguitySet Phat eps) := rfl

end WassersteinDRO

/-! ### 4. Conditional expectation, mixture integration, and nominal PCA recovery -/

section ConditionalExpectationAndRecovery

/-- `MemLp id 2` transfers from `Q` to `condDist Q a` whenever `0 < subgroupProb Q a`. -/
theorem memLp_two_condDist {d : ℕ} {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {Q : Measure (EuclideanSpace ℝ (Fin d) × α)}
    (hQ : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × α → EuclideanSpace ℝ (Fin d)) 2 Q)
    (a : α) (ha : 0 < subgroupProb Q a) :
    MemLp id 2 (condDist Q a) := by
  have hmeas : MeasurableSet ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ ({a} : Set α)) :=
    MeasurableSet.univ.prod (measurableSet_singleton a)
  have hrest : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × α → EuclideanSpace ℝ (Fin d)) 2
      (Q.restrict (Set.univ ×ˢ ({a} : Set α))) :=
    hQ.restrict (Set.univ ×ˢ ({a} : Set α))
  have hmap : MemLp id 2 ((Q.restrict (Set.univ ×ˢ ({a} : Set α))).map Prod.fst) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hrest
  have hnetop : (Q (Set.univ ×ˢ ({a} : Set α)))⁻¹ ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    intro h0
    rw [subgroupProb_apply, Measure.real, h0, ENNReal.toReal_zero] at ha
    exact lt_irrefl 0 ha
  exact hmap.smul_measure hnetop

/-- `condDist` recovers `Qsub a` on `jointMeasure p Qsub` when `0 < p a`. -/
theorem condDist_jointMeasure {d : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} {Qsub : α → Measure (EuclideanSpace ℝ (Fin d))}
    {a : α} (hpa : 0 < p a) (hQa : IsProbabilityMeasure (Qsub a)) :
    condDist (jointMeasure p Qsub) a = Qsub a := by
  ext S hS
  rw [condDist_apply (jointMeasure p Qsub) a hS,
    jointMeasure_prod_singleton p Qsub MeasurableSet.univ a,
    jointMeasure_prod_singleton p Qsub hS a, hQa.measure_univ, mul_one]
  have hne0 : ENNReal.ofReal (p a) ≠ 0 := (ENNReal.ofReal_pos.mpr hpa).ne'
  have hnetop : ENNReal.ofReal (p a) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]

/-- `subgroupProb` recovers `p a` on `jointMeasure p Qsub` when `0 ≤ p a`. -/
theorem subgroupProb_jointMeasure {d : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} {Qsub : α → Measure (EuclideanSpace ℝ (Fin d))}
    {a : α} (hpa : 0 ≤ p a) (hQa : IsProbabilityMeasure (Qsub a)) :
    subgroupProb (jointMeasure p Qsub) a = p a := by
  rw [subgroupProb_apply, Measure.real,
    jointMeasure_prod_singleton p Qsub MeasurableSet.univ a, hQa.measure_univ, mul_one,
    ENNReal.toReal_ofReal hpa]

/-- Disintegration identity: any finite measure `Q` on `EuclideanSpace ℝ (Fin d) × α`
(`Finite α`) equals `jointMeasure (subgroupProb Q) (condDist Q)`. -/
theorem eq_jointMeasure_subgroupProb_condDist {d : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) [IsFiniteMeasure Q] :
    Q = jointMeasure (subgroupProb Q) (condDist Q) := by
  classical
  rcases nonempty_fintype α with ⟨_⟩
  ext E hE
  rw [jointMeasure_def, Measure.sum_apply _ hE, tsum_fintype]
  have hslice : ∀ a : α, MeasurableSet ((Prod.mk · a) ⁻¹' E) := fun a ↦
    hE.preimage (by fun_prop)
  have hterm : ∀ a : α,
      ((ENNReal.ofReal (subgroupProb Q a)) • ((condDist Q a).map (fun x ↦ (x, a)))) E =
        Q (E ∩ (Set.univ ×ˢ ({a} : Set α))) := by
    intro a
    have hmap : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, a)) := by fun_prop
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmap hE,
      condDist_apply Q a (hslice a)]
    have hset : ((Prod.mk · a) ⁻¹' E) ×ˢ ({a} : Set α) = E ∩ (Set.univ ×ˢ ({a} : Set α)) := by
      ext ⟨x, b⟩
      simp only [Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_univ, true_and]
      constructor
      · rintro ⟨hx, rfl⟩
        exact ⟨hx, rfl⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨hx, rfl⟩
    rw [hset]
    by_cases h0 : Q (Set.univ ×ˢ ({a} : Set α)) = 0
    · have hle : Q (E ∩ (Set.univ ×ˢ ({a} : Set α))) ≤ Q (Set.univ ×ˢ ({a} : Set α)) :=
        measure_mono Set.inter_subset_right
      rw [h0, nonpos_iff_eq_zero] at hle
      simp [subgroupProb_apply, Measure.real, h0, hle]
    · have hnetop : Q (Set.univ ×ˢ ({a} : Set α)) ≠ ∞ := measure_ne_top Q _
      rw [subgroupProb_apply, Measure.real, ENNReal.ofReal_toReal hnetop, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 hnetop, one_mul]
  simp_rw [hterm]
  have hunion : E = ⋃ a : α, (E ∩ (Set.univ ×ˢ ({a} : Set α))) := by
    ext ⟨x, b⟩
    simp
  have hdisj : Pairwise (fun a b : α ↦
      Disjoint (E ∩ (Set.univ ×ˢ ({a} : Set α))) (E ∩ (Set.univ ×ˢ ({b} : Set α)))) := by
    intro a b hab
    rw [Set.disjoint_iff]
    rintro ⟨x, c⟩ ⟨⟨_, _, hc1⟩, ⟨_, _, hc2⟩⟩
    exact hab (hc1.symm.trans hc2)
  have hmeas_inter : ∀ a : α, MeasurableSet (E ∩ (Set.univ ×ˢ ({a} : Set α))) := fun a ↦
    hE.inter (MeasurableSet.univ.prod (measurableSet_singleton a))
  conv_lhs => rw [hunion, measure_iUnion hdisj hmeas_inter, tsum_fintype]

private lemma measurableEmbedding_prodMk_left {d : ℕ} {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, a)) := by
  refine ⟨Prod.mk_left_injective a, by fun_prop, fun s hs ↦ ?_⟩
  convert hs.prod (measurableSet_singleton a) using 1
  ext ⟨x, b⟩
  simp [eq_comm]

/-- Law of total expectation for `f : EuclideanSpace ℝ (Fin d) → ℝ` under `jointMeasure p Qsub`. -/
theorem integral_fst_jointMeasure {d : ℕ} {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} {Qsub : α → Measure (EuclideanSpace ℝ (Fin d))}
    (hp : ∀ a, 0 ≤ p a) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ a, Integrable f (Qsub a)) :
    ∫ z, f z.1 ∂(jointMeasure p Qsub) = ∑ a : α, p a * ∫ x, f x ∂(Qsub a) := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × α ↦ f z.1) (jointMeasure p Qsub) := by
    rw [jointMeasure_def, integrable_sum_measure_iff]
    refine ⟨fun a ↦ ?_, Summable.of_finite⟩
    have hf_map : Integrable (fun z : EuclideanSpace ℝ (Fin d) × α ↦ f z.1)
        ((Qsub a).map (fun x ↦ (x, a))) :=
      (measurableEmbedding_prodMk_left a).integrable_map_iff.mpr (hf a)
    exact hf_map.smul_measure ENNReal.ofReal_ne_top
  rw [jointMeasure_def, integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hp a), smul_eq_mul,
    (measurableEmbedding_prodMk_left a).integral_map]

/-- Law of total expectation for `f : EuclideanSpace ℝ (Fin d) → ℝ` under any finite measure. -/
theorem integral_fst_eq_sum_subgroupProb_condDist {d : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × α)) [IsFiniteMeasure Q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable (fun z ↦ f z.1) Q) :
    ∫ z, f z.1 ∂Q = ∑ a : α, subgroupProb Q a * ∫ x, f x ∂(condDist Q a) := by
  have hdis := eq_jointMeasure_subgroupProb_condDist Q
  have hf_sub : ∀ a : α, Integrable f (condDist Q a) := by
    intro a
    by_cases h0 : Q (Set.univ ×ˢ ({a} : Set α)) = 0
    · rw [condDist_def, Measure.restrict_eq_zero.mpr h0, Measure.map_zero, smul_zero]
      exact integrable_zero_measure
    · have hp_pos : 0 < subgroupProb Q a := by
        rw [subgroupProb_apply, Measure.real]
        exact ENNReal.toReal_pos h0 (measure_ne_top Q _)
      have hle : (ENNReal.ofReal (subgroupProb Q a)) •
          ((condDist Q a).map (fun x ↦ (x, a))) ≤ Q := by
        conv_rhs => rw [hdis, jointMeasure_def]
        exact Measure.le_sum
          (fun b : α ↦ (ENNReal.ofReal (subgroupProb Q b)) •
            ((condDist Q b).map (fun x ↦ (x, b)))) a
      have hf_smul : Integrable (fun z : EuclideanSpace ℝ (Fin d) × α ↦ f z.1)
          ((ENNReal.ofReal (subgroupProb Q a)) • ((condDist Q a).map (fun x ↦ (x, a)))) :=
        hf.mono_measure hle
      have hf_map := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top).mp hf_smul
      exact (measurableEmbedding_prodMk_left a).integrable_map_iff.mp hf_map
  conv_lhs => rw [hdis]
  exact integral_fst_jointMeasure (subgroupProb_nonneg Q) hf_sub

/-- Every `x ↦ reconstructionError V x` is integrable under any `MemLp id 2 μ` measure. -/
theorem integrable_reconstructionError {d k : ℕ} (V : Matrix (Fin d) (Fin k) ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : MemLp id 2 μ) :
    Integrable (reconstructionError V) μ := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ _ - (V * Vᵀ).toEuclideanLin.toContinuousLinearMap
  have hT : MemLp T 2 μ := T.comp_memLp' hμ
  have heq : reconstructionError V = fun x ↦ ‖T x‖ ^ 2 := by
    ext x
    simp [T, reconstructionError_apply]
  rw [heq]
  exact (memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).mp hT

private lemma sqrt_mul_transpose_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  have hT : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [hT]
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg

private lemma integral_proj_norm_sq_gaussian {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) :
    ∫ x, ‖(complProj V).toEuclideanLin x‖ ^ 2 ∂(multivariateGaussian (∫ x, x ∂Q)
        (TauCeti.covMatrix Q)) =
      ∫ x, reconstructionError V x ∂Q := by
  let P := complProj V
  have hPt : Pᵀ = P := complProj_transpose V
  have hPP : P * P = P := complProj_mul_self hV
  have hS : (TauCeti.covMatrix Q).PosSemidef := TauCeti.posSemidef_covMatrix Q hQ
  change (∫ x, ‖P.toEuclideanLin (id x)‖ ^ 2 ∂(multivariateGaussian (∫ x, x ∂Q)
      (TauCeti.covMatrix Q))) =
    ∫ x, reconstructionError V x ∂Q
  rw [ProbabilityTheory.integral_norm_mulVec_sq IsGaussian.memLp_two_id P,
    ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer IsGaussian.memLp_two_id,
    integral_reconstructionError_eq_inner_secondMoment hV hQ,
    ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hQ,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hPt, hPP]
  simp only [Measure.map_id, id_def, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hS]

/-- Gelbrich projection inequality: for any two finite-second-moment probability measures `Q₁, Q₂`,
`|√(E_{Q₁}[ℓ(V, X)]) - √(E_{Q₂}[ℓ(V, X)])| ≤ √(wassersteinDiv Q₁ Q₂)`. -/
theorem abs_sqrt_integral_reconstructionError_sub_le {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : MemLp id 2 Q₁) (hQ₂ : MemLp id 2 Q₂) :
    |Real.sqrt (∫ x, reconstructionError V x ∂Q₁) -
        Real.sqrt (∫ x, reconstructionError V x ∂Q₂)| ≤
      Real.sqrt (wassersteinDiv Q₁ Q₂) := by
  let P := complProj V
  have hPt : Pᵀ = P := complProj_transpose V
  have hPP : P * P = P := complProj_mul_self hV
  let m₁ := ∫ x, x ∂Q₁
  let m₂ := ∫ x, x ∂Q₂
  let S₁ := TauCeti.covMatrix Q₁
  let S₂ := TauCeti.covMatrix Q₂
  have hS₁ : S₁.PosSemidef := TauCeti.posSemidef_covMatrix Q₁ hQ₁
  have hS₂ : S₂.PosSemidef := TauCeti.posSemidef_covMatrix Q₂ hQ₂
  let L := CFC.sqrt S₁
  let M := CFC.sqrt S₂
  have hL : L * Lᵀ = S₁ := sqrt_mul_transpose_self hS₁
  have hM : M * Mᵀ = S₂ := sqrt_mul_transpose_self hS₂
  obtain ⟨O, hO, hOmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  let π := MeasureTheory.gaussianOrthogonalCoupling m₁ m₂ L M O
  have hπ : TauCeti.IsCoupling π (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) := by
    simpa only [hL, hM] using
      MeasureTheory.isCoupling_gaussianOrthogonalCoupling m₁ m₂ L M hO
  have hcost : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = wassersteinDiv Q₁ Q₂ := by
    rw [MeasureTheory.integral_norm_sub_sq_gaussianOrthogonalCoupling m₁ m₂ L M hO,
      (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L M hO).mpr hOmax,
      ← add_sub_assoc, ← add_assoc,
      ← Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm, hL, hM, wassersteinDiv_def]
  have hint_comp : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsGaussian μ],
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖P.toEuclideanLin x‖ ^ 2) μ := fun μ _ ↦ by
    have hT : MemLp P.toEuclideanLin.toContinuousLinearMap 2 μ :=
      P.toEuclideanLin.toContinuousLinearMap.comp_memLp' IsGaussian.memLp_two_id
    exact (memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).mp hT
  have hE₁ : ∫ z, ‖P.toEuclideanLin z.1‖ ^ 2 ∂π = ∫ x, reconstructionError V x ∂Q₁ := by
    rw [hπ.integral_comp_fst (hint_comp _).aestronglyMeasurable]
    exact integral_proj_norm_sq_gaussian hV hQ₁
  have hE₂ : ∫ z, ‖P.toEuclideanLin z.2‖ ^ 2 ∂π = ∫ x, reconstructionError V x ∂Q₂ := by
    rw [hπ.integral_comp_snd (hint_comp _).aestronglyMeasurable]
    exact integral_proj_norm_sq_gaussian hV hQ₂
  have hP_nonexp : ∀ v : EuclideanSpace ℝ (Fin d), ‖P.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro v
    have horth : ⟪P.toEuclideanLin v, v - P.toEuclideanLin v⟫ = 0 := by
      have h1 : ⟪P.toEuclideanLin v, v⟫ = ⟪v, (Pᵀ).toEuclideanLin v⟫ :=
        inner_toEuclideanLin P v v
      have h2 : ⟪P.toEuclideanLin v, P.toEuclideanLin v⟫ = ⟪v, (Pᵀ * P).toEuclideanLin v⟫ := by
        rw [Matrix.toLpLin_mul, LinearMap.comp_apply]
        exact inner_toEuclideanLin P v (P.toEuclideanLin v)
      rw [inner_sub_right, h1, h2, hPt, hPP, sub_self]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [add_sub_cancel] at hpyth
    linarith [sq_nonneg ‖v - P.toEuclideanLin v‖]
  have hdiff_sq : (Real.sqrt (∫ x, reconstructionError V x ∂Q₁) -
      Real.sqrt (∫ x, reconstructionError V x ∂Q₂)) ^ 2 ≤ wassersteinDiv Q₁ Q₂ := by
    rw [← hE₁, ← hE₂, ← hcost]
    set f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ‖P.toEuclideanLin z.1‖
    set f₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ‖P.toEuclideanLin z.2‖
    have hf₁ : MemLp f₁ 2 π := by
      have h1 : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _) 2 π :=
        IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_fst
      exact (P.toEuclideanLin.toContinuousLinearMap.comp_memLp' h1).norm
    have hf₂ : MemLp f₂ 2 π := by
      have h2 : MemLp (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _) 2 π :=
        IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_snd
      exact (P.toEuclideanLin.toContinuousLinearMap.comp_memLp' h2).norm
    have hint_f₁ : Integrable (fun z ↦ f₁ z ^ 2) π := by
      simpa only [f₁, Real.norm_of_nonneg (norm_nonneg _)] using
        (memLp_two_iff_integrable_sq_norm hf₁.aestronglyMeasurable).mp hf₁
    have hint_f₂ : Integrable (fun z ↦ f₂ z ^ 2) π := by
      simpa only [f₂, Real.norm_of_nonneg (norm_nonneg _)] using
        (memLp_two_iff_integrable_sq_norm hf₂.aestronglyMeasurable).mp hf₂
    have hint_prod : Integrable (fun z ↦ f₁ z * f₂ z) π := hf₁.integrable_mul hf₂
    have hint_diff : Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) π := by
      have hsub := (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_fst).sub
        (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_snd)
      exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
    have hcs : ∫ z, f₁ z * f₂ z ∂π ≤
        Real.sqrt (∫ z, f₁ z ^ 2 ∂π) * Real.sqrt (∫ z, f₂ z ^ 2 ∂π) := by
      have hf₁_nn : 0 ≤ᵐ[π] f₁ := Filter.Eventually.of_forall fun z ↦ norm_nonneg _
      have hf₂_nn : 0 ≤ᵐ[π] f₂ := Filter.Eventually.of_forall fun z ↦ norm_nonneg _
      have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      have hf₁_r : MemLp f₁ (ENNReal.ofReal 2) π := htwo ▸ hf₁
      have hf₂_r : MemLp f₂ (ENNReal.ofReal 2) π := htwo ▸ hf₂
      have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        Real.HolderConjugate.two_two hf₁_nn hf₂_nn hf₁_r hf₂_r
      simpa only [← Real.sqrt_eq_rpow, Real.rpow_two] using hhold
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        f₁ z ^ 2 + f₂ z ^ 2 - 2 * (f₁ z * f₂ z) ≤ ‖z.1 - z.2‖ ^ 2 := by
      intro z
      have h1 : (f₁ z - f₂ z) ^ 2 ≤ ‖P.toEuclideanLin (z.1 - z.2)‖ ^ 2 := by
        have habs : |f₁ z - f₂ z| ≤ ‖P.toEuclideanLin (z.1 - z.2)‖ := by
          rw [map_sub]
          exact abs_norm_sub_norm_le _ _
        have hsq : |f₁ z - f₂ z| ^ 2 ≤ ‖P.toEuclideanLin (z.1 - z.2)‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa only [sq_abs] using hsq
      have h2 := hP_nonexp (z.1 - z.2)
      linarith
    have hint_lhs : Integrable (fun z ↦ f₁ z ^ 2 + f₂ z ^ 2 - 2 * (f₁ z * f₂ z)) π :=
      (hint_f₁.add hint_f₂).sub (hint_prod.const_mul 2)
    have hint_le := integral_mono hint_lhs hint_diff hpt
    have hint_sub : ∫ z, f₁ z ^ 2 + f₂ z ^ 2 - 2 * (f₁ z * f₂ z) ∂π =
        (∫ z, f₁ z ^ 2 + f₂ z ^ 2 ∂π) - ∫ z, 2 * (f₁ z * f₂ z) ∂π :=
      integral_sub (hint_f₁.add hint_f₂) (hint_prod.const_mul 2)
    have hint_add : ∫ z, f₁ z ^ 2 + f₂ z ^ 2 ∂π =
        (∫ z, f₁ z ^ 2 ∂π) + ∫ z, f₂ z ^ 2 ∂π :=
      integral_add hint_f₁ hint_f₂
    have hint_cmul : ∫ z, (2 : ℝ) * (f₁ z * f₂ z) ∂π = 2 * ∫ z, f₁ z * f₂ z ∂π :=
      integral_const_mul _ _
    rw [hint_sub, hint_add, hint_cmul] at hint_le
    have hI₁ : 0 ≤ ∫ z, f₁ z ^ 2 ∂π := integral_nonneg fun z ↦ sq_nonneg _
    have hI₂ : 0 ≤ ∫ z, f₂ z ^ 2 ∂π := integral_nonneg fun z ↦ sq_nonneg _
    calc (Real.sqrt (∫ z, f₁ z ^ 2 ∂π) - Real.sqrt (∫ z, f₂ z ^ 2 ∂π)) ^ 2
        = (∫ z, f₁ z ^ 2 ∂π) + (∫ z, f₂ z ^ 2 ∂π) -
            2 * (Real.sqrt (∫ z, f₁ z ^ 2 ∂π) * Real.sqrt (∫ z, f₂ z ^ 2 ∂π)) := by
          rw [sub_sq, Real.sq_sqrt hI₁, Real.sq_sqrt hI₂]; ring
      _ ≤ (∫ z, f₁ z ^ 2 ∂π) + (∫ z, f₂ z ^ 2 ∂π) - 2 * ∫ z, f₁ z * f₂ z ∂π := by linarith
      _ ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := hint_le
  exact Real.abs_le_sqrt hdiff_sq

/-- Every `z ↦ reconstructionError V z.1` is integrable under any product measure whose first
marginal has finite second moment. -/
theorem integrable_fst_reconstructionError {d k : ℕ} {α : Type*} [MeasurableSpace α]
    (V : Matrix (Fin d) (Fin k) ℝ) {Phat : Measure (EuclideanSpace ℝ (Fin d) × α)}
    (hPhat : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × α → EuclideanSpace ℝ (Fin d)) 2 Phat) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × α ↦ reconstructionError V z.1) Phat := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ _ - (V * Vᵀ).toEuclideanLin.toContinuousLinearMap
  have hT : MemLp (fun z : EuclideanSpace ℝ (Fin d) × α ↦ T z.1) 2 Phat :=
    T.comp_memLp' hPhat
  have heq : (fun z : EuclideanSpace ℝ (Fin d) × α ↦ reconstructionError V z.1) =
      fun z ↦ ‖T z.1‖ ^ 2 := by
    ext z
    simp [T, reconstructionError_apply]
  rw [heq]
  exact (memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).mp hT

/-- Every `Q ∈ ambiguitySet Phat eps` decomposes as `jointMeasure (subgroupProb Phat) Qsub` for
subgroup probability measures `Qsub` with `wassersteinDiv (Qsub a) (condDist Phat a) ≤ eps a`. -/
theorem exists_jointMeasure_of_mem_ambiguitySet {d : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Phat : Measure (EuclideanSpace ℝ (Fin d) × α)}
    {eps : α → ℝ} (hp : ∀ a : α, 0 < subgroupProb Phat a)
    {Q : Measure (EuclideanSpace ℝ (Fin d) × α)} (hQ : Q ∈ ambiguitySet Phat eps) :
    ∃ Qsub : α → Measure (EuclideanSpace ℝ (Fin d)),
      Q = jointMeasure (subgroupProb Phat) Qsub ∧
      (∀ a, IsProbabilityMeasure (Qsub a) ∧ MemLp id 2 (Qsub a)) ∧
      (∀ a, wassersteinDiv (Qsub a) (condDist Phat a) ≤ eps a) := by
  rcases hQ with ⟨hQprob, Qsub, hQsub, hQprod, hQwass⟩
  refine ⟨Qsub, ?_, hQsub, hQwass⟩
  have hsub : subgroupProb Q = subgroupProb Phat := by
    ext a
    rw [subgroupProb_apply, Measure.real, hQprod Set.univ MeasurableSet.univ a,
      (hQsub a).1.measure_univ, mul_one, ENNReal.toReal_ofReal (subgroupProb_nonneg Phat a)]
  have hcond : condDist Q = Qsub := by
    ext a S hS
    rw [condDist_apply Q a hS, hQprod Set.univ MeasurableSet.univ a,
      (hQsub a).1.measure_univ, mul_one, hQprod S hS a]
    have hne0 : ENNReal.ofReal (subgroupProb Phat a) ≠ 0 := (ENNReal.ofReal_pos.mpr (hp a)).ne'
    rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
  rw [eq_jointMeasure_subgroupProb_condDist Q, hsub, hcond]

/-- Conditional expected reconstruction error under `jointMeasure p Qsub` at subgroup `a`. -/
theorem condExpectedLoss_jointMeasure {d k : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} {Qsub : α → Measure (EuclideanSpace ℝ (Fin d))}
    {a : α} (hpa : 0 < p a) (hQa : IsProbabilityMeasure (Qsub a))
    (V : Matrix (Fin d) (Fin k) ℝ) :
    condExpectedLoss (jointMeasure p Qsub) V a = ∫ x, reconstructionError V x ∂(Qsub a) := by
  rw [condExpectedLoss_apply, condDist_jointMeasure hpa hQa]

/-- Expansion of `fairPCAObj (jointMeasure p Qsub) lam V` into subgroup expectations. -/
theorem fairPCAObj_jointMeasure {d k : ℕ} {p : Fin 2 → ℝ}
    {Qsub : Fin 2 → Measure (EuclideanSpace ℝ (Fin d))} (hp : ∀ a : Fin 2, 0 < p a)
    (hQ : ∀ a : Fin 2, IsProbabilityMeasure (Qsub a) ∧ MemLp id 2 (Qsub a))
    (lam : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) :
    fairPCAObj (jointMeasure p Qsub) lam V =
      (p 0 * (∫ x, reconstructionError V x ∂(Qsub 0)) +
       p 1 * (∫ x, reconstructionError V x ∂(Qsub 1))) +
        lam * |(∫ x, reconstructionError V x ∂(Qsub 0)) -
               (∫ x, reconstructionError V x ∂(Qsub 1))| := by
  have _ : ∀ a, IsProbabilityMeasure (Qsub a) := fun a ↦ (hQ a).1
  have hint : ∀ a, Integrable (reconstructionError V) (Qsub a) := fun a ↦
    integrable_reconstructionError V (hQ a).2
  rw [fairPCAObj_apply, integral_fst_jointMeasure (fun a ↦ (hp a).le) hint,
    Fin.sum_univ_two, unfairness_apply,
    condExpectedLoss_jointMeasure (hp 0) (hQ 0).1 V,
    condExpectedLoss_jointMeasure (hp 1) (hQ 1).1 V]

/-- **Recovery of nominal PCA** (Remark at `iclr2022_conference.tex:267-269`): when `λ = 0` and
`ε_a = 0` for all `a`, `droInnerVal Phat (fun _ ↦ 0) 0 V` equals the nominal expected
reconstruction error `∫ z, reconstructionError V z.1 ∂Phat`. -/
theorem droInnerVal_zero_zero {d k : ℕ}
    {Phat : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)} [IsProbabilityMeasure Phat]
    (hPhat : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × Fin 2 → EuclideanSpace ℝ (Fin d)) 2 Phat)
    (hp : ∀ a : Fin 2, 0 < subgroupProb Phat a)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    droInnerVal Phat (fun _ ↦ 0) 0 V = ∫ z, reconstructionError V z.1 ∂Phat := by
  rw [droInnerVal_def]
  have hPhat_mem : Phat ∈ ambiguitySet Phat (fun _ ↦ 0) := by
    refine ⟨inferInstance, condDist Phat, ?_, ?_, ?_⟩
    · intro a
      exact ⟨isProbabilityMeasure_condDist Phat a (hp a), memLp_two_condDist hPhat a (hp a)⟩
    · intro S hS a
      conv_lhs => rw [eq_jointMeasure_subgroupProb_condDist Phat]
      exact jointMeasure_prod_singleton (subgroupProb Phat) (condDist Phat) hS a
    · intro a
      have _ := isProbabilityMeasure_condDist Phat a (hp a)
      rw [wassersteinDiv_self (memLp_two_condDist hPhat a (hp a))]
  have hle_Phat : ∀ Q ∈ ambiguitySet Phat (fun _ ↦ 0),
      fairPCAObj Q 0 V ≤ ∫ z, reconstructionError V z.1 ∂Phat := by
    intro Q hQ
    rcases exists_jointMeasure_of_mem_ambiguitySet hp hQ with ⟨Qsub, rfl, hQsub, hQwass⟩
    rw [fairPCAObj_jointMeasure hp hQsub, zero_mul, add_zero,
      integral_fst_eq_sum_subgroupProb_condDist Phat (integrable_fst_reconstructionError V hPhat),
      Fin.sum_univ_two]
    have hsub_eq : ∀ a : Fin 2,
        ∫ x, reconstructionError V x ∂(Qsub a) =
          ∫ x, reconstructionError V x ∂(condDist Phat a) := by
      intro a
      have _ := (hQsub a).1
      have _ := isProbabilityMeasure_condDist Phat a (hp a)
      have hgap := abs_sqrt_integral_reconstructionError_sub_le hV (hQsub a).2
        (memLp_two_condDist hPhat a (hp a))
      have hw0 : Real.sqrt (wassersteinDiv (Qsub a) (condDist Phat a)) = 0 := by
        have hle := hQwass a
        have hge := wassersteinDiv_nonneg (hQsub a).2 (memLp_two_condDist hPhat a (hp a))
        rw [le_antisymm hle hge, Real.sqrt_zero]
      rw [hw0, abs_nonpos_iff, sub_eq_zero] at hgap
      have hnn1 : 0 ≤ ∫ x, reconstructionError V x ∂(Qsub a) :=
        integral_nonneg fun x ↦ reconstructionError_nonneg V x
      have hnn2 : 0 ≤ ∫ x, reconstructionError V x ∂(condDist Phat a) :=
        integral_nonneg fun x ↦ reconstructionError_nonneg V x
      rw [← Real.sq_sqrt hnn1, ← Real.sq_sqrt hnn2, hgap]
    rw [hsub_eq 0, hsub_eq 1]
  have hpca : fairPCAObj Phat 0 V = ∫ z, reconstructionError V z.1 ∂Phat := by
    simp [fairPCAObj_apply]
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, ⟨Phat, hPhat_mem, rfl⟩⟩ fun y ⟨Q, hQ, hy⟩ ↦ by subst hy; exact hle_Phat Q hQ
  · exact le_csSup ⟨_, fun y ⟨Q, hQ, hy⟩ ↦ by subst hy; exact hle_Phat Q hQ⟩
      ⟨Phat, hPhat_mem, hpca⟩

end ConditionalExpectationAndRecovery

end Papers.arxiv_2202_03071
