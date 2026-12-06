module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassius Manuel, "An Upper Bound of the
   Information Flow From Children to Parent Node on Trees", arXiv:2204.10618 (v1),
   https://arxiv.org/abs/2204.10618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10618.Defs
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Equilibrium Spectrum, Weighted Norms, and Memory-Vector Contraction Bounds

Formalizes the spectral preliminaries for irreducible aperiodic Markov channels, vector norm
comparisons between uniform, Euclidean, and `L²(π)` norms, the `L²(π)` centralizing equality and
inequality, normalized-likelihood and memory-vector norm bounds, the channel endomorphism identity,
and both reversible spectral contraction and general singular-value contraction bounds.

## Main declarations

* `existsUnique_pos_stationary_of_isIrreducible`, `primitive_spectrum_properties`,
  `im_eq_zero_of_mem_spectrum_reversible`, `reversibleRightEigenvec`, `reversibleLeftEigenvec`,
  `reversible_spectral_decomposition`:
  unique positive stationary distribution, simple Perron root `1` with strict spectral radius gap,
  and real `L²(π)`-orthonormal left/right eigendecomposition for reversible channels.
* `infNorm`, `l2Norm`, `weightedL2Norm_add_le`, `infNorm_le_l2Norm`,
  `l2Norm_le_weightedL2Norm_div_sqrt_inf'`, `infNorm_le_weightedL2Norm_div_sqrt_inf'`:
  uniform and Euclidean norms, `L²(π)` triangle inequality, and sharp norm comparisons.
* `weightedL2Norm_sub_l2Inner_one_sq`, `weightedL2Norm_sub_l2Inner_one_le`,
  `weightedL2Norm_sub_smul_one_le`: centralizing `L²(π)` Pythagorean identity and norm contraction.
* `one_le_weightedL2Norm_sq_of_isNormalizedLikelihood`,
  `weightedL2Norm_sq_le_inv_inf'_of_isNormalizedLikelihood`, `weightedL2Norm_sub_one_sq`,
  `weightedL2Norm_sub_one_le_sqrt_inv_inf'_sub_one`,
  `weightedL2Norm_memoryVec_le_sqrt_inv_inf'_sub_one`: `L²(π)` bounds on normalized likelihoods and
  memory vectors.
* `mulVec_sub_one_eq`, `mulVec_normLikelihood_sub_one_eq_mulVec_memoryVec`,
  `weightedL2Norm_mulVec_sub_one_le_secondEigenvalueAbs`,
  `mulVec_sub_one_eq_sub_stationaryProj_mulVec`,
  `weightedL2Norm_mulVec_sub_one_le_singularValue`: channel endomorphism on memory vectors,
  reversible contraction by `P.secondEigenvalueAbs`, and general contraction via `singularValue 0`.

## Source correspondence

* `aap-template.tex` (`arXiv:2204.10618v1`), Section 4:
  * Subsection 4.1:
    `existsUnique_pos_stationary_of_isIrreducible`, `primitive_spectrum_properties`,
    `im_eq_zero_of_mem_spectrum_reversible`, `reversibleRightEigenvec`, `reversibleLeftEigenvec`,
    `reversible_spectral_decomposition`, `sup'_abs_meanZeroEigenvalues_eq_secondEigenvalueAbs`.
  * Subsection 4.2: `infNorm`, `l2Norm`, `weightedL2Norm_add_le`,
    `infNorm_le_l2Norm`, `l2Norm_le_weightedL2Norm_div_sqrt_inf'`,
    `weightedL2Norm_sub_l2Inner_one_sq`, `weightedL2Norm_sub_l2Inner_one_le`,
    `weightedL2Norm_sub_smul_one_le`.
  * Subsection 4.3:
    `one_le_weightedL2Norm_sq_of_isNormalizedLikelihood`,
    `weightedL2Norm_sq_le_inv_inf'_of_isNormalizedLikelihood`,
    `weightedL2Norm_sub_one_sq_bounds_of_isNormalizedLikelihood`,
    `weightedL2Norm_sub_one_le_sqrt_inv_inf'_sub_one`,
    `weightedL2Norm_memoryVec_sq_bounds`, `weightedL2Norm_memoryVec_le_sqrt_inv_inf'_sub_one`.
  * Subsections 4.4–4.6: `mulVec_sub_one_eq`,
    `mulVec_normLikelihood_sub_one_eq_mulVec_memoryVec`,
    `weightedL2Norm_sq_eq_one_add_sum_dotProduct_sq`,
    `weightedL2Norm_mulVec_sub_one_le_secondEigenvalueAbs`,
    `mulVec_sub_one_eq_sub_stationaryProj_mulVec`,
    `weightedL2Norm_mulVec_sub_one_le_singularValue`.

## Formalization notes

None in this section; `[Nonempty S]` guards finite `Finset.inf'`/`Finset.sup'` extrema, and
`[Nontrivial S]` guards the nonempty maximum `max_j |θ_j| = P.secondEigenvalueAbs` over the
`Fintype.card S - 1` mean-zero eigenvalues (while `P.secondEigenvalueAbs < 1` holds on every
finite nonempty state space).
-/

public section

namespace Papers.arxiv_2204_10618

open scoped BigOperators Matrix RealInnerProductSpace
open Finset ProbabilityTheory

/-! ### 1. Equilibrium Distribution and Spectral Decomposition (Subsection 4.1) -/

section EquilibriumAndSpectrum
variable {S : Type*} [Fintype S]

private lemma mulVec_one_eq_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    P *ᵥ (1 : S → ℝ) = 1 := by
  ext i; simp [Matrix.mulVec, dotProduct, ((isStochasticMatrix_iff P).mp hP).2 i]

/-- Every irreducible row-stochastic matrix on a nonempty finite state space admits a unique
stationary probability distribution `π`, and every entry of `π` is strictly positive. -/
theorem existsUnique_pos_stationary_of_isIrreducible [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    (∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure P π) ∧
      ∀ π : S → ℝ, IsProbDist π → IsStationaryMeasure P π → ∀ i : S, 0 < π i := by
  classical
  exact ⟨(Matrix.isUnichain_iff_existsUnique_stationary hP).mp (hIrr.isUnichain hP),
    fun _ hπ hstat ↦ hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat⟩

/-- For an irreducible and aperiodic row-stochastic matrix `P` on a nonempty finite state space,
`1` is a simple root of `P.charpoly`, every complex eigenvalue `μ ≠ 1` satisfies `‖μ‖ < 1`, and
the second-largest eigenvalue modulus satisfies `P.secondEigenvalueAbs < 1`. -/
theorem primitive_spectrum_properties [DecidableEq S] [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) :
    P.charpoly.rootMultiplicity 1 = 1 ∧
      (∀ μ ∈ spectrum ℂ (P.map Complex.ofReal), μ ≠ 1 → ‖μ‖ < 1) ∧
      P.secondEigenvalueAbs < 1 := by
  have hPrim := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩
  have h1 : P *ᵥ (1 : S → ℝ) = (1 : ℝ) • (1 : S → ℝ) := by simpa using mulVec_one_eq_one hP
  refine ⟨hIrr.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) h1, ?_,
    Matrix.secondEigenvalueAbs_lt_one_of_isPrimitive hP hPrim⟩
  intro _ hμ hne
  exact hPrim.norm_lt_of_mem_spectrum (fun _ ↦ zero_lt_one) h1 hμ (by simpa using hne)

lemma finrank_meanZeroSubmodule_eq_card_sub_one {π : S → ℝ} (hπ : IsProbDist π) :
    Module.finrank ℝ (Matrix.meanZeroSubmodule π) = Fintype.card S - 1 := by
  have h := Matrix.finrank_meanZeroSubmodule hπ; omega

section ReversibleEigenbasis
variable [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}

/-- Every complex eigenvalue of a Markov matrix `P` reversible with respect to `π > 0` is real. -/
theorem im_eq_zero_of_mem_spectrum_reversible (hrev : IsReversibleMeasure P π)
    (hπ : ∀ i, 0 < π i) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (P.map Complex.ofReal)) : μ.im = 0 :=
  Matrix.im_eq_zero_of_mem_spectrum_of_isReversibleMeasure hrev hπ hμ

/-- Orthonormal `L²(π)` mean-zero right eigenvectors of a reversible row-stochastic matrix `P`,
obtained by rescaling `Matrix.meanZeroEigenvectorBasis` entrywise by `(√(π i))⁻¹`. -/
noncomputable def reversibleRightEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) (i : S) : ℝ :=
  (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) i / √(π i)
lemma reversibleRightEigenvec_def (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ i, 0 < π i) (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
    reversibleRightEigenvec hP hrev hπ j =
      fun i ↦ (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) i / √(π i) := by
  rfl
@[simp, grind =] lemma reversibleRightEigenvec_apply (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) (i : S) :
    reversibleRightEigenvec hP hrev hπ j i =
      (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) i / √(π i) := by rfl

/-- Mean-zero left eigenvectors `h_j = π ∘ v_j` of a reversible row-stochastic matrix `P`. -/
noncomputable def reversibleLeftEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) (i : S) : ℝ :=
  π i * reversibleRightEigenvec hP hrev hπ j i
lemma reversibleLeftEigenvec_def (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ i, 0 < π i) (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
    reversibleLeftEigenvec hP hrev hπ j =
      fun i ↦ π i * reversibleRightEigenvec hP hrev hπ j i := by rfl
@[simp, grind =] lemma reversibleLeftEigenvec_apply (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) (i : S) :
    reversibleLeftEigenvec hP hrev hπ j i = π i * reversibleRightEigenvec hP hrev hπ j i := by rfl

private lemma sqrt_mul_reversibleRightEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) (i : S) :
    √(π i) * reversibleRightEigenvec hP hrev hπ j i =
      (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) i := by
  rw [reversibleRightEigenvec_apply, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ i)).ne']

lemma reversibleLeftEigenvec_eq_sqrt_mul (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) (i : S) :
    reversibleLeftEigenvec hP hrev hπ j i =
      √(π i) * (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) i := by
  have hs : √(π i) ≠ 0 := (Real.sqrt_pos.mpr (hπ i)).ne'
  rw [reversibleLeftEigenvec_apply, reversibleRightEigenvec_apply, mul_div_assoc', div_eq_iff hs]
  calc π i * (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) i
      = (√(π i) * √(π i)) *
          (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) i := by
        rw [Real.mul_self_sqrt (hπ i).le]
    _ = √(π i) * (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) i *
          √(π i) := by ring

/-- Each `reversibleRightEigenvec hP hrev hπ j` is a right eigenvector of `P` with eigenvalue
`Matrix.meanZeroEigenvalues hP hrev hπ j`. -/
theorem mulVec_reversibleRightEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
    P *ᵥ reversibleRightEigenvec hP hrev hπ j =
      Matrix.meanZeroEigenvalues hP hrev hπ j • reversibleRightEigenvec hP hrev hπ j := by
  rw [Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ,
    show (fun x ↦ √(π x) * reversibleRightEigenvec hP hrev hπ j x) =
      ⇑(Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) from
      funext (sqrt_mul_reversibleRightEigenvec hP hrev hπ j)]
  exact Matrix.mulVec_meanZeroEigenvectorBasis hP hrev hπ j

/-- Each `reversibleLeftEigenvec hP hrev hπ j` is a left eigenvector of `P` with eigenvalue
`Matrix.meanZeroEigenvalues hP hrev hπ j`. -/
theorem vecMul_reversibleLeftEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
    reversibleLeftEigenvec hP hrev hπ j ᵥ* P =
      Matrix.meanZeroEigenvalues hP hrev hπ j • reversibleLeftEigenvec hP hrev hπ j := by
  ext y
  have hrev_eq := (isReversibleMeasure_iff P π).mp hrev
  have hright := congrFun (mulVec_reversibleRightEigenvec hP hrev hπ j) y
  simp only [Matrix.vecMul, dotProduct, reversibleLeftEigenvec_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ x : S, π x * reversibleRightEigenvec hP hrev hπ j x * P x y
      = ∑ x : S, π y * (P y x * reversibleRightEigenvec hP hrev hπ j x) :=
        sum_congr rfl fun x _ ↦ by
          rw [show π x * reversibleRightEigenvec hP hrev hπ j x * P x y =
            reversibleRightEigenvec hP hrev hπ j x * (π x * P x y) by ring, hrev_eq x y]; ring
    _ = π y * (P *ᵥ reversibleRightEigenvec hP hrev hπ j) y := by rw [← mul_sum]; rfl
    _ = Matrix.meanZeroEigenvalues hP hrev hπ j *
          (π y * reversibleRightEigenvec hP hrev hπ j y) := by
        rw [hright, Pi.smul_apply, smul_eq_mul]; ring

/-- Right eigenvectors in `reversibleRightEigenvec` have `π`-mean zero (`⟨v_j, 1⟩_π = 0`). -/
theorem l2Inner_reversibleRightEigenvec_one (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
    l2Inner π (reversibleRightEigenvec hP hrev hπ j) 1 = 0 := by
  refine (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff (fun i ↦ (hπ i).le) _).mp ?_
  have htoLp : (WithLp.toLp 2 (fun x ↦ √(π x) * reversibleRightEigenvec hP hrev hπ j x) :
      EuclideanSpace ℝ S) =
      (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) := by
    ext x; exact sqrt_mul_reversibleRightEigenvec hP hrev hπ j x
  rw [htoLp]; exact (Matrix.meanZeroEigenvectorBasis hP hrev hπ j).2

/-- Right eigenvectors in `reversibleRightEigenvec` are `L²(π)`-orthonormal. -/
theorem l2Inner_reversibleRightEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ i, 0 < π i)
    (j l : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
    l2Inner π (reversibleRightEigenvec hP hrev hπ j) (reversibleRightEigenvec hP hrev hπ l) =
      if j = l then 1 else 0 := by
  let b := Matrix.meanZeroEigenvectorBasis hP hrev hπ
  rw [Matrix.l2Inner_eq_inner_mul_sqrt (fun i ↦ (hπ i).le)]
  have hj : (WithLp.toLp 2 (fun x ↦ √(π x) * reversibleRightEigenvec hP hrev hπ j x) :
      EuclideanSpace ℝ S) = (b j : EuclideanSpace ℝ S) := by
    ext x; exact sqrt_mul_reversibleRightEigenvec hP hrev hπ j x
  have hl : (WithLp.toLp 2 (fun x ↦ √(π x) * reversibleRightEigenvec hP hrev hπ l x) :
      EuclideanSpace ℝ S) = (b l : EuclideanSpace ℝ S) := by
    ext x; exact sqrt_mul_reversibleRightEigenvec hP hrev hπ l x
  rw [hj, hl, ← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal j l]

/-- When `P` is irreducible and aperiodic, every mean-zero eigenvalue satisfies `|θ_j| < 1`. -/
theorem abs_meanZeroEigenvalues_lt_one (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ i, 0 < π i) (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
    |Matrix.meanZeroEigenvalues hP hrev hπ j| < 1 :=
  (Matrix.abs_meanZeroEigenvalues_le_secondEigenvalueAbs hP hrev hπ_prob hπ j).trans_lt
    (Matrix.secondEigenvalueAbs_lt_one_of_isPrimitive hP
      ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩))

private lemma inner_eq_sqrtVec_add_sum_meanZeroBasis (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ i, 0 < π i)
    (u w : EuclideanSpace ℝ S) :
    ⟪u, w⟫ = ⟪Matrix.sqrtVec π, u⟫ * ⟪Matrix.sqrtVec π, w⟫ +
      ∑ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)),
        ⟪u, (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S)⟫ *
          ⟪(Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S), w⟫ := by
  let s₀ := Matrix.sqrtVec π
  let b := Matrix.meanZeroEigenvectorBasis hP hrev hπ
  have hs₀ : ⟪s₀, s₀⟫ = 1 := by rw [Matrix.inner_sqrtVec_self hπ_prob.nonneg, hπ_prob.sum_eq_one]
  have hu : u - ⟪s₀, u⟫ • s₀ ∈ Matrix.meanZeroSubmodule π := by
    rw [Matrix.mem_meanZeroSubmodule_iff, inner_sub_right, real_inner_smul_right, hs₀, mul_one,
      sub_self]
  have hw : w - ⟪s₀, w⟫ • s₀ ∈ Matrix.meanZeroSubmodule π := by
    rw [Matrix.mem_meanZeroSubmodule_iff, inner_sub_right, real_inner_smul_right, hs₀, mul_one,
      sub_self]
  have hparseval := b.sum_inner_mul_inner ⟨u - ⟪s₀, u⟫ • s₀, hu⟩ ⟨w - ⟪s₀, w⟫ • s₀, hw⟩
  have hub (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
      ⟪(⟨u - ⟪s₀, u⟫ • s₀, hu⟩ : Matrix.meanZeroSubmodule π), b j⟫ =
        ⟪u, (b j : EuclideanSpace ℝ S)⟫ := by
    change ⟪u - ⟪s₀, u⟫ • s₀, (b j : EuclideanSpace ℝ S)⟫ = _
    rw [inner_sub_left, real_inner_smul_left,
      Matrix.mem_meanZeroSubmodule_iff.mp (b j).2, mul_zero, sub_zero]
  have hbw (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
      ⟪b j, (⟨w - ⟪s₀, w⟫ • s₀, hw⟩ : Matrix.meanZeroSubmodule π)⟫ =
        ⟪(b j : EuclideanSpace ℝ S), w⟫ := by
    have hbj : ⟪(b j : EuclideanSpace ℝ S), s₀⟫ = 0 := by
      rw [real_inner_comm]; exact Matrix.mem_meanZeroSubmodule_iff.mp (b j).2
    change ⟪(b j : EuclideanSpace ℝ S), w - ⟪s₀, w⟫ • s₀⟫ = _
    rw [inner_sub_right, real_inner_smul_right, hbj, mul_zero, sub_zero]
  have huw : ⟪(⟨u - ⟪s₀, u⟫ • s₀, hu⟩ : Matrix.meanZeroSubmodule π),
      ⟨w - ⟪s₀, w⟫ • s₀, hw⟩⟫ = ⟪u, w⟫ - ⟪s₀, u⟫ * ⟪s₀, w⟫ := by
    change ⟪u - ⟪s₀, u⟫ • s₀, w - ⟪s₀, w⟫ • s₀⟫ = _
    rw [inner_sub_left, real_inner_smul_left, Matrix.mem_meanZeroSubmodule_iff.mp hw, mul_zero,
      sub_zero, inner_sub_right, real_inner_smul_right, real_inner_comm u s₀]; ring
  simp_rw [hub, hbw, huw] at hparseval; linarith

private lemma inner_toLp_single_right (v : EuclideanSpace ℝ S) (i : S) (c : ℝ) :
    ⟪v, (WithLp.toLp 2 (Pi.single i c) : EuclideanSpace ℝ S)⟫ = c * v i := by
  rw [PiLp.inner_apply, sum_eq_single i]
  · simp
  · intro x _ hxi; simp [Pi.single_eq_of_ne hxi]
  · simp

/-- Entrywise decomposition of the identity matrix along `(1, π)` and the reversible left/right
eigenbases: `I_{i, l} = π_l + ∑_j v_{j, i} h_{j, l}`. -/
theorem one_apply_eq_add_sum_reversibleEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ i, 0 < π i) (i l : S) :
    (1 : Matrix S S ℝ) i l = π l +
      ∑ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)),
        reversibleRightEigenvec hP hrev hπ j i * reversibleLeftEigenvec hP hrev hπ j l := by
  set u : EuclideanSpace ℝ S := WithLp.toLp 2 (Pi.single i (√(π i))⁻¹)
  set w : EuclideanSpace ℝ S := WithLp.toLp 2 (Pi.single l (√(π l)))
  have hparseval := inner_eq_sqrtVec_add_sum_meanZeroBasis hP hrev hπ_prob hπ u w
  have hsqrt_ne : √(π i) ≠ 0 := (Real.sqrt_pos.mpr (hπ i)).ne'
  have huw : ⟪u, w⟫ = (1 : Matrix S S ℝ) i l := by
    rw [inner_toLp_single_right u l (√(π l)), Matrix.one_apply]
    by_cases hil : i = l
    · subst hil; simp [u, mul_inv_cancel₀ hsqrt_ne]
    · simp [u, hil]
  have hsu : ⟪Matrix.sqrtVec π, u⟫ = 1 := by
    rw [inner_toLp_single_right _ i (√(π i))⁻¹, Matrix.sqrtVec_apply, inv_mul_cancel₀ hsqrt_ne]
  have hsw : ⟪Matrix.sqrtVec π, w⟫ = π l := by
    rw [inner_toLp_single_right _ l (√(π l)), Matrix.sqrtVec_apply, Real.mul_self_sqrt (hπ l).le]
  have hub (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
      ⟪u, (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S)⟫ =
        reversibleRightEigenvec hP hrev hπ j i := by
    rw [real_inner_comm, inner_toLp_single_right _ i (√(π i))⁻¹, reversibleRightEigenvec_apply,
      div_eq_mul_inv, mul_comm]
  have hbw (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
      ⟪(Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S), w⟫ =
        reversibleLeftEigenvec hP hrev hπ j l := by
    rw [inner_toLp_single_right _ l (√(π l)), reversibleLeftEigenvec_eq_sqrt_mul]
  rw [huw, hsu, hsw, one_mul] at hparseval; simp_rw [hub, hbw] at hparseval; exact hparseval

/-- Entrywise spectral decomposition of a reversible row-stochastic matrix `P`:
`P_{i, l} = π_l + ∑_j θ_j v_{j, i} h_{j, l}`. -/
theorem apply_eq_stationary_add_sum_reversibleEigenvec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ i, 0 < π i) (i l : S) :
    P i l = π l +
      ∑ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)),
        Matrix.meanZeroEigenvalues hP hrev hπ j *
          reversibleRightEigenvec hP hrev hπ j i *
          reversibleLeftEigenvec hP hrev hπ j l := by
  have hP1 : P i l = ∑ x : S, P i x * (1 : Matrix S S ℝ) x l := by
    rw [← Matrix.mul_apply, Matrix.mul_one]
  rw [hP1]; simp_rw [one_apply_eq_add_sum_reversibleEigenvec hP hrev hπ_prob hπ _ l, mul_add,
    sum_add_distrib, ← sum_mul, ((isStochasticMatrix_iff P).mp hP).2 i, one_mul]
  congr 1; simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
  have hright := congrFun (mulVec_reversibleRightEigenvec hP hrev hπ j) i
  calc ∑ x : S, P i x *
        (reversibleRightEigenvec hP hrev hπ j x * reversibleLeftEigenvec hP hrev hπ j l)
      = (P *ᵥ reversibleRightEigenvec hP hrev hπ j) i *
          reversibleLeftEigenvec hP hrev hπ j l := by
        simp only [Matrix.mulVec, dotProduct, sum_mul, mul_assoc]
    _ = Matrix.meanZeroEigenvalues hP hrev hπ j *
          reversibleRightEigenvec hP hrev hπ j i *
          reversibleLeftEigenvec hP hrev hπ j l := by
        rw [hright, Pi.smul_apply, smul_eq_mul]

/-- Matrix form of the reversible spectral decomposition:
`P = stationaryProj π + ∑_j θ_j • vecMulVec v_j h_j`. -/
theorem eq_stationaryProj_add_sum_vecMulVec (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ i, 0 < π i) :
    P = stationaryProj π +
      ∑ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)),
        Matrix.meanZeroEigenvalues hP hrev hπ j •
          Matrix.vecMulVec (reversibleRightEigenvec hP hrev hπ j)
            (reversibleLeftEigenvec hP hrev hπ j) := by
  ext i l; rw [apply_eq_stationary_add_sum_reversibleEigenvec hP hrev hπ_prob hπ i l]
  simp [stationaryProj_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Complete reversible spectral decomposition for an irreducible, aperiodic, reversible Markov
matrix `P`: all complex eigenvalues are real, `dim(meanZeroSubmodule π) = |S| - 1`, and there exist
`L²(π)`-orthonormal mean-zero right eigenvectors `v_j`, dual left eigenvectors `h_j = π ∘ v_j`,
and real eigenvalues `θ_j` with `|θ_j| < 1` decomposing both `1` and `P`. -/
theorem reversible_spectral_decomposition (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ i, 0 < π i) :
    (∀ μ ∈ spectrum ℂ (P.map Complex.ofReal), μ.im = 0) ∧
      Module.finrank ℝ (Matrix.meanZeroSubmodule π) = Fintype.card S - 1 ∧
      ∃ (θ : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)) → ℝ)
        (v h : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)) → S → ℝ),
        (∀ j i, h j i = π i * v j i) ∧
        (∀ j, P *ᵥ v j = θ j • v j ∧ h j ᵥ* P = θ j • h j) ∧
        (∀ j, l2Inner π (v j) 1 = 0) ∧
        (∀ j l, l2Inner π (v j) (v l) = if j = l then 1 else 0) ∧
        (∀ j, |θ j| < 1) ∧
        ∀ i l, (1 : Matrix S S ℝ) i l = π l + ∑ j, v j i * h j l ∧
          P i l = π l + ∑ j, θ j * v j i * h j l :=
  ⟨fun _ hμ ↦ im_eq_zero_of_mem_spectrum_reversible hrev hπ hμ,
    finrank_meanZeroSubmodule_eq_card_sub_one hπ_prob,
    Matrix.meanZeroEigenvalues hP hrev hπ, reversibleRightEigenvec hP hrev hπ,
    reversibleLeftEigenvec hP hrev hπ, fun _ _ ↦ rfl,
    fun j ↦ ⟨mulVec_reversibleRightEigenvec hP hrev hπ j,
      vecMul_reversibleLeftEigenvec hP hrev hπ j⟩,
    l2Inner_reversibleRightEigenvec_one hP hrev hπ, l2Inner_reversibleRightEigenvec hP hrev hπ,
    abs_meanZeroEigenvalues_lt_one hP hIrr hAp hrev hπ_prob hπ,
    fun i l ↦ ⟨one_apply_eq_add_sum_reversibleEigenvec hP hrev hπ_prob hπ i l,
      apply_eq_stationary_add_sum_reversibleEigenvec hP hrev hπ_prob hπ i l⟩⟩

/-- On a nontrivial state space, the maximum modulus among the mean-zero eigenvalues equals
`P.secondEigenvalueAbs`. -/
theorem sup'_abs_meanZeroEigenvalues_eq_secondEigenvalueAbs [Nontrivial S]
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ i, 0 < π i) :
    univ.sup' (Matrix.meanZeroFin_nonempty hπ_prob)
      (fun j ↦ |Matrix.meanZeroEigenvalues hP hrev hπ j|) = P.secondEigenvalueAbs :=
  (Matrix.secondEigenvalueAbs_eq_sup'_abs_meanZeroEigenvalues hP hrev hπ_prob hπ).symm

end ReversibleEigenbasis
end EquilibriumAndSpectrum

/-! ### 2. Vector Norms, Triangle Inequality, and Norm Comparisons (Subsection 4.2) -/

section NormsAndComparisons
variable {S : Type*} [Fintype S]

/-- Uniform (`ℓ^∞`) norm `‖x‖_∞ = max_i |x_i|` on a nonempty finite state space `S`. -/
noncomputable def infNorm [Nonempty S] (x : S → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i ↦ |x i|)
lemma infNorm_def [Nonempty S] (x : S → ℝ) :
    infNorm x = univ.sup' univ_nonempty (fun i ↦ |x i|) := by rfl
lemma abs_le_infNorm [Nonempty S] (x : S → ℝ) (i : S) : |x i| ≤ infNorm x := by
  rw [infNorm_def]; exact le_sup' (fun j ↦ |x j|) (mem_univ i)
lemma infNorm_nonneg [Nonempty S] (x : S → ℝ) : 0 ≤ infNorm x :=
  (abs_nonneg (x (Classical.arbitrary S))).trans (abs_le_infNorm x _)
@[simp, grind =] lemma infNorm_le_iff [Nonempty S] {x : S → ℝ} {c : ℝ} :
    infNorm x ≤ c ↔ ∀ i : S, |x i| ≤ c := by
  rw [infNorm_def, sup'_le_iff]; exact ⟨fun h i ↦ h i (mem_univ i), fun h i _ ↦ h i⟩
@[simp] lemma infNorm_zero [Nonempty S] : infNorm (0 : S → ℝ) = 0 :=
  le_antisymm (infNorm_le_iff.mpr fun _ ↦ by simp) (infNorm_nonneg 0)
@[simp] lemma infNorm_abs [Nonempty S] (x : S → ℝ) : infNorm (fun i ↦ |x i|) = infNorm x := by
  simp [infNorm_def]
lemma infNorm_add_le [Nonempty S] (x y : S → ℝ) : infNorm (x + y) ≤ infNorm x + infNorm y :=
  infNorm_le_iff.mpr fun i ↦
    (abs_add_le (x i) (y i)).trans (add_le_add (abs_le_infNorm x i) (abs_le_infNorm y i))

/-- The uniform norm `infNorm x` coincides with Mathlib's sup norm `‖x‖` on `S → ℝ`. -/
theorem infNorm_eq_norm [Nonempty S] (x : S → ℝ) : infNorm x = ‖x‖ :=
  le_antisymm
    (infNorm_le_iff.mpr fun i ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (infNorm_nonneg x)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using abs_le_infNorm x i)

/-- Unweighted Euclidean (`ℓ²`) norm `‖x‖ = √(∑_i x_i²)` on `S → ℝ`. -/
noncomputable def l2Norm (x : S → ℝ) : ℝ := √(∑ i : S, (x i) ^ 2)
lemma l2Norm_def (x : S → ℝ) : l2Norm x = √(∑ i : S, (x i) ^ 2) := by rfl
lemma l2Norm_nonneg (x : S → ℝ) : 0 ≤ l2Norm x := by rw [l2Norm_def]; exact Real.sqrt_nonneg _
lemma l2Norm_sq (x : S → ℝ) : (l2Norm x) ^ 2 = ∑ i : S, (x i) ^ 2 := by
  rw [l2Norm_def]; exact Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg (x i))
private lemma l2Norm_eq_norm_toLp (x : S → ℝ) :
    l2Norm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ S)‖ := by
  rw [PiLp.norm_eq_of_L2, l2Norm_def]
  exact congrArg Real.sqrt (sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs])
@[simp] lemma l2Norm_zero : l2Norm (0 : S → ℝ) = 0 := by simp [l2Norm_def]

private lemma weightedL2Norm_eq_sqrt_l2Inner (π x : S → ℝ) :
    weightedL2Norm π x = √(l2Inner π x x) := by
  rw [weightedL2Norm_def, l2Inner_def]
  exact congrArg Real.sqrt (sum_congr rfl fun _ _ ↦ by rw [sq])
private lemma weightedL2Norm_sq_eq_l2Inner {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i) (x : S → ℝ) :
    (weightedL2Norm π x) ^ 2 = l2Inner π x x := by
  rw [weightedL2Norm_sq hπ, l2Inner_def]; exact sum_congr rfl fun _ _ ↦ by rw [sq]
private lemma weightedL2Norm_eq_norm_toLp_mul_sqrt {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i) (x : S → ℝ) :
    weightedL2Norm π x = ‖(WithLp.toLp 2 (fun i ↦ √(π i) * x i) : EuclideanSpace ℝ S)‖ := by
  rw [weightedL2Norm_eq_sqrt_l2Inner, Matrix.l2Inner_eq_inner_mul_sqrt hπ,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
@[simp] lemma weightedL2Norm_abs (π x : S → ℝ) :
    weightedL2Norm π (fun i ↦ |x i|) = weightedL2Norm π x := by simp [weightedL2Norm_def, sq_abs]

/-- Triangle inequality for the `L²(π)` norm when `π` is nonnegative. -/
theorem weightedL2Norm_add_le {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i) (x y : S → ℝ) :
    weightedL2Norm π (x + y) ≤ weightedL2Norm π x + weightedL2Norm π y := by
  rw [weightedL2Norm_eq_norm_toLp_mul_sqrt hπ, weightedL2Norm_eq_norm_toLp_mul_sqrt hπ,
    weightedL2Norm_eq_norm_toLp_mul_sqrt hπ]
  have hadd : (WithLp.toLp 2 (fun i ↦ √(π i) * (x + y) i) : EuclideanSpace ℝ S) =
      WithLp.toLp 2 (fun i ↦ √(π i) * x i) + WithLp.toLp 2 (fun i ↦ √(π i) * y i) := by
    ext i; simp [mul_add]
  rw [hadd]; exact norm_add_le _ _

/-- Finite-sum triangle inequality for `weightedL2Norm π`. -/
theorem weightedL2Norm_sum_le {ι : Type*} {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (s : Finset ι) (f : ι → S → ℝ) :
    weightedL2Norm π (∑ c ∈ s, f c) ≤ ∑ c ∈ s, weightedL2Norm π (f c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedL2Norm_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (weightedL2Norm_add_le hπ _ _).trans (add_le_add le_rfl ih)

lemma abs_le_l2Norm (x : S → ℝ) (i : S) : |x i| ≤ l2Norm x := by
  rw [← Real.sqrt_sq_eq_abs, l2Norm_def]
  exact Real.sqrt_le_sqrt (single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i))

/-- Uniform norm is bounded above by the Euclidean norm: `‖x‖_∞ ≤ ‖x‖`. -/
theorem infNorm_le_l2Norm [Nonempty S] (x : S → ℝ) : infNorm x ≤ l2Norm x :=
  infNorm_le_iff.mpr (abs_le_l2Norm x)

private lemma sqrt_inf'_mul_l2Norm_le_weightedL2Norm [Nonempty S] {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (x : S → ℝ) : √(univ.inf' univ_nonempty π) * l2Norm x ≤ weightedL2Norm π x := by
  have hmin : 0 ≤ univ.inf' univ_nonempty π := le_inf' univ_nonempty π fun i _ ↦ hπ i
  rw [l2Norm_def, weightedL2Norm_def, ← Real.sqrt_mul hmin, mul_sum]
  exact Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (inf'_le π (mem_univ i)) (sq_nonneg (x i)))

private lemma weightedL2Norm_le_sqrt_sup'_mul_l2Norm [Nonempty S] {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (x : S → ℝ) : weightedL2Norm π x ≤ √(univ.sup' univ_nonempty π) * l2Norm x := by
  have hmax : 0 ≤ univ.sup' univ_nonempty π :=
    (hπ (Classical.arbitrary S)).trans (le_sup' π (mem_univ _))
  rw [l2Norm_def, weightedL2Norm_def, ← Real.sqrt_mul hmax, mul_sum]
  exact Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (le_sup' π (mem_univ i)) (sq_nonneg (x i)))

/-- Euclidean norm is bounded by `‖x‖_π / √(min_i π_i)` when `π` is strictly positive. -/
theorem l2Norm_le_weightedL2Norm_div_sqrt_inf' [Nonempty S] {π : S → ℝ} (hπ : ∀ i, 0 < π i)
    (x : S → ℝ) : l2Norm x ≤ weightedL2Norm π x / √(univ.inf' univ_nonempty π) := by
  have hmin_pos : 0 < univ.inf' univ_nonempty π := (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hπ i
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hmin_pos), mul_comm]
  exact sqrt_inf'_mul_l2Norm_le_weightedL2Norm (fun i ↦ (hπ i).le) x

/-- Uniform norm is bounded by `‖x‖_π / √(min_i π_i)` when `π` is strictly positive. -/
theorem infNorm_le_weightedL2Norm_div_sqrt_inf' [Nonempty S] {π : S → ℝ} (hπ : ∀ i, 0 < π i)
    (x : S → ℝ) : infNorm x ≤ weightedL2Norm π x / √(univ.inf' univ_nonempty π) :=
  (infNorm_le_l2Norm x).trans (l2Norm_le_weightedL2Norm_div_sqrt_inf' hπ x)

/-- Sup norm `‖x‖` on `S → ℝ` is bounded by `‖x‖_π / √(min_i π_i)` for positive `π`. -/
theorem norm_le_weightedL2Norm_div_sqrt_inf' [Nonempty S] {π : S → ℝ} (hπ : ∀ i, 0 < π i)
    (x : S → ℝ) : ‖x‖ ≤ weightedL2Norm π x / √(univ.inf' univ_nonempty π) :=
  infNorm_eq_norm x ▸ infNorm_le_weightedL2Norm_div_sqrt_inf' hπ x

end NormsAndComparisons

/-! ### 3. Centralizing Equality and Inequality (Subsection 4.2, Proposition 4.2) -/

section CentralizingInequality
variable {S : Type*} [Fintype S]

private lemma l2Inner_one_right (π x : S → ℝ) : l2Inner π x 1 = x ⬝ᵥ π := by
  simp only [l2Inner_def, Pi.one_apply, mul_one, dotProduct]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Centralizing `L²(π)` Pythagorean identity: subtracting `(⟨x, 1⟩_π) • 1` reduces the squared
`L²(π)` norm by `⟨x, 1⟩_π²`. -/
theorem weightedL2Norm_sub_l2Inner_one_sq {π : S → ℝ} (hπ : IsProbDist π) (x : S → ℝ) :
    (weightedL2Norm π (x - (l2Inner π x 1) • (1 : S → ℝ))) ^ 2 =
      (weightedL2Norm π x) ^ 2 - (l2Inner π x 1) ^ 2 := by
  set c : ℝ := l2Inner π x 1
  have hc : ∑ i : S, π i * x i = c := by simp [c, l2Inner_def]
  rw [weightedL2Norm_sq hπ.nonneg, weightedL2Norm_sq hπ.nonneg]
  have hexp : ∑ i : S, π i * ((x - c • (1 : S → ℝ)) i) ^ 2 =
      (∑ i : S, π i * (x i) ^ 2) - 2 * c * (∑ i : S, π i * x i) + c ^ 2 * ∑ i : S, π i := by
    calc ∑ i : S, π i * ((x - c • (1 : S → ℝ)) i) ^ 2
        = ∑ i : S, (π i * (x i) ^ 2 - 2 * c * (π i * x i) + c ^ 2 * π i) :=
          sum_congr rfl fun i _ ↦ by
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring
      _ = (∑ i : S, π i * (x i) ^ 2) - 2 * c * (∑ i : S, π i * x i) + c ^ 2 * ∑ i : S, π i := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hexp, hc, hπ.sum_eq_one]; ring

/-- Centralizing inequality: subtracting `(⟨x, 1⟩_π) • 1` cannot increase `weightedL2Norm π`. -/
theorem weightedL2Norm_sub_l2Inner_one_le {π : S → ℝ} (hπ : IsProbDist π) (x : S → ℝ) :
    weightedL2Norm π (x - (l2Inner π x 1) • (1 : S → ℝ)) ≤ weightedL2Norm π x := by
  have hsq : (weightedL2Norm π (x - (l2Inner π x 1) • (1 : S → ℝ))) ^ 2 ≤
      (weightedL2Norm π x) ^ 2 := by
    rw [weightedL2Norm_sub_l2Inner_one_sq hπ]; linarith [sq_nonneg (l2Inner π x 1)]
  calc weightedL2Norm π (x - (l2Inner π x 1) • (1 : S → ℝ))
      = √((weightedL2Norm π (x - (l2Inner π x 1) • (1 : S → ℝ))) ^ 2) :=
        (Real.sqrt_sq (weightedL2Norm_nonneg _ _)).symm
    _ ≤ √((weightedL2Norm π x) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = weightedL2Norm π x := Real.sqrt_sq (weightedL2Norm_nonneg _ _)

/-- Mean-shift specialization of the centralizing inequality when `⟨z, 1⟩_π = c`. -/
theorem weightedL2Norm_sub_smul_one_le {π z : S → ℝ} {c : ℝ} (hπ : IsProbDist π)
    (hc : l2Inner π z 1 = c) :
    weightedL2Norm π (z - c • (1 : S → ℝ)) ≤ weightedL2Norm π z := by
  subst hc; exact weightedL2Norm_sub_l2Inner_one_le hπ z

end CentralizingInequality

/-! ### 4. Normalized Likelihood and Memory-Vector Bounds (Subsection 4.3) -/

section MemoryVectorBounds
variable {S : Type*} [Fintype S]

lemma l2Inner_normLikelihood_eq_dotProduct_posteriorDist (π ρ α : S → ℝ) :
    l2Inner π (normLikelihood π ρ) (normLikelihood π α) =
      posteriorDist π ρ ⬝ᵥ normLikelihood π α := by
  simp only [l2Inner_def, dotProduct, posteriorDist_eq_normLikelihood_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Every vector `v` with `v ⬝ᵥ π = 1` under a probability distribution `π` satisfies
`(weightedL2Norm π (v - 1)) ^ 2 = (weightedL2Norm π v) ^ 2 - 1`. -/
theorem weightedL2Norm_sub_one_sq {π v : S → ℝ} (hπ : IsProbDist π) (hv : v ⬝ᵥ π = 1) :
    (weightedL2Norm π (v - 1)) ^ 2 = (weightedL2Norm π v) ^ 2 - 1 := by
  have h1 : l2Inner π v 1 = 1 := by rw [l2Inner_one_right, hv]
  simpa [h1] using weightedL2Norm_sub_l2Inner_one_sq hπ v

/-- Cauchy-Schwarz lower bound `1 ≤ ‖v‖_π²` for any normalized likelihood vector `v`. -/
theorem one_le_weightedL2Norm_sq_of_isNormalizedLikelihood {π v : S → ℝ}
    (hπ : IsProbDist π) (hv : IsNormalizedLikelihood π v) : 1 ≤ (weightedL2Norm π v) ^ 2 := by
  have hsq := weightedL2Norm_sub_one_sq hπ ((isNormalizedLikelihood_iff π v).mp hv).2
  linarith [sq_nonneg (weightedL2Norm π (v - 1))]

lemma apply_le_inv_of_isNormalizedLikelihood {π v : S → ℝ} (hπ_pos : ∀ i, 0 < π i)
    (hv : IsNormalizedLikelihood π v) (k : S) : v k ≤ (π k)⁻¹ := by
  obtain ⟨hv_nonneg, hv_dot⟩ := (isNormalizedLikelihood_iff π v).mp hv
  rw [← one_div, le_div_iff₀ (hπ_pos k)]
  exact (single_le_sum (fun i _ ↦ mul_nonneg (hv_nonneg i) (hπ_pos i).le) (mem_univ k)).trans_eq
    hv_dot

lemma infNorm_le_inv_inf'_of_isNormalizedLikelihood [Nonempty S] {π v : S → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hv : IsNormalizedLikelihood π v) :
    infNorm v ≤ (univ.inf' univ_nonempty π)⁻¹ := by
  obtain ⟨hv_nonneg, _⟩ := (isNormalizedLikelihood_iff π v).mp hv
  have hmin_pos : 0 < univ.inf' univ_nonempty π :=
    (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hπ_pos i
  refine infNorm_le_iff.mpr fun k ↦ ?_; rw [abs_of_nonneg (hv_nonneg k)]
  exact (apply_le_inv_of_isNormalizedLikelihood hπ_pos hv k).trans
    (inv_anti₀ hmin_pos (inf'_le π (mem_univ k)))

lemma weightedL2Norm_sq_le_infNorm_of_isNormalizedLikelihood [Nonempty S] {π v : S → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hv : IsNormalizedLikelihood π v) :
    (weightedL2Norm π v) ^ 2 ≤ infNorm v := by
  obtain ⟨hv_nonneg, hv_dot⟩ := (isNormalizedLikelihood_iff π v).mp hv
  rw [weightedL2Norm_sq hπ]
  calc ∑ i : S, π i * (v i) ^ 2
      = ∑ i : S, (v i * π i) * v i := sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : S, (v i * π i) * infNorm v := sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left ((le_abs_self (v i)).trans (abs_le_infNorm v i))
          (mul_nonneg (hv_nonneg i) (hπ i))
    _ = (v ⬝ᵥ π) * infNorm v := by rw [← sum_mul]; rfl
    _ = infNorm v := by rw [hv_dot, one_mul]

/-- Squared `L²(π)` norm upper bound `‖v‖_π² ≤ (min_i π_i)⁻¹` for any normalized likelihood
vector `v` with respect to a strictly positive distribution `π`. -/
theorem weightedL2Norm_sq_le_inv_inf'_of_isNormalizedLikelihood [Nonempty S] {π v : S → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hv : IsNormalizedLikelihood π v) :
    (weightedL2Norm π v) ^ 2 ≤ (univ.inf' univ_nonempty π)⁻¹ :=
  (weightedL2Norm_sq_le_infNorm_of_isNormalizedLikelihood (fun i ↦ (hπ_pos i).le) hv).trans
    (infNorm_le_inv_inf'_of_isNormalizedLikelihood hπ_pos hv)

/-- Combined lower and upper bounds `1 ≤ ‖v‖_π² ≤ (min_i π_i)⁻¹` on normalized likelihoods. -/
theorem weightedL2Norm_sq_bounds_of_isNormalizedLikelihood [Nonempty S] {π v : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) (hv : IsNormalizedLikelihood π v) :
    1 ≤ (weightedL2Norm π v) ^ 2 ∧ (weightedL2Norm π v) ^ 2 ≤ (univ.inf' univ_nonempty π)⁻¹ :=
  ⟨one_le_weightedL2Norm_sq_of_isNormalizedLikelihood hπ hv,
    weightedL2Norm_sq_le_inv_inf'_of_isNormalizedLikelihood hπ_pos hv⟩

/-- Complete chain of squared `L²(π)` relations for centered normalized likelihood vectors `v - 1`:
`0 ≤ ‖v - 1‖_π² = ‖v‖_π² - 1 ≤ (min_i π_i)⁻¹ - 1`. -/
theorem weightedL2Norm_sub_one_sq_bounds_of_isNormalizedLikelihood [Nonempty S] {π v : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) (hv : IsNormalizedLikelihood π v) :
    0 ≤ (weightedL2Norm π (v - 1)) ^ 2 ∧
      (weightedL2Norm π (v - 1)) ^ 2 = (weightedL2Norm π v) ^ 2 - 1 ∧
      (weightedL2Norm π (v - 1)) ^ 2 ≤ (univ.inf' univ_nonempty π)⁻¹ - 1 := by
  have heq := weightedL2Norm_sub_one_sq hπ ((isNormalizedLikelihood_iff π v).mp hv).2
  have hup := weightedL2Norm_sq_le_inv_inf'_of_isNormalizedLikelihood hπ_pos hv
  exact ⟨sq_nonneg _, heq, by linarith⟩

/-- Uniform `L²(π)` upper bound `‖v - 1‖_π ≤ √((min_i π_i)⁻¹ - 1)` for normalized likelihoods. -/
theorem weightedL2Norm_sub_one_le_sqrt_inv_inf'_sub_one [Nonempty S] {π v : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) (hv : IsNormalizedLikelihood π v) :
    weightedL2Norm π (v - 1) ≤ √((univ.inf' univ_nonempty π)⁻¹ - 1) := by
  have hbd := (weightedL2Norm_sub_one_sq_bounds_of_isNormalizedLikelihood hπ hπ_pos hv).2.2
  calc weightedL2Norm π (v - 1)
      = √((weightedL2Norm π (v - 1)) ^ 2) := (Real.sqrt_sq (weightedL2Norm_nonneg _ _)).symm
    _ ≤ √((univ.inf' univ_nonempty π)⁻¹ - 1) := Real.sqrt_le_sqrt hbd

/-- Squared `L²(π)` identity `‖memoryVec π ρ‖_π² = ‖normLikelihood π ρ‖_π² - 1` when `0 < ρ ⬝ᵥ π`.
-/
theorem weightedL2Norm_memoryVec_sq {π ρ : S → ℝ} (hπ : IsProbDist π) (hρ_pos : 0 < ρ ⬝ᵥ π) :
    (weightedL2Norm π (memoryVec π ρ)) ^ 2 =
      (weightedL2Norm π (normLikelihood π ρ)) ^ 2 - 1 := by
  rw [memoryVec_def]; refine weightedL2Norm_sub_one_sq hπ ?_
  rw [normLikelihood_def, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hρ_pos.ne']

/-- Complete chain of squared `L²(π)` bounds on `memoryVec π ρ` when `0 ≤ ρ` and `0 < ρ ⬝ᵥ π`. -/
theorem weightedL2Norm_memoryVec_sq_bounds [Nonempty S] {π ρ : S → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ i, 0 < π i) (hρ_nonneg : ∀ i, 0 ≤ ρ i) (hρ_pos : 0 < ρ ⬝ᵥ π) :
    0 ≤ (weightedL2Norm π (memoryVec π ρ)) ^ 2 ∧
      (weightedL2Norm π (memoryVec π ρ)) ^ 2 =
        (weightedL2Norm π (normLikelihood π ρ)) ^ 2 - 1 ∧
      (weightedL2Norm π (memoryVec π ρ)) ^ 2 ≤ (univ.inf' univ_nonempty π)⁻¹ - 1 := by
  rw [memoryVec_def]
  exact weightedL2Norm_sub_one_sq_bounds_of_isNormalizedLikelihood hπ hπ_pos
    (isNormalizedLikelihood_normLikelihood hρ_nonneg hρ_pos)

/-- Uniform `L²(π)` upper bound `‖memoryVec π ρ‖_π ≤ √((min_i π_i)⁻¹ - 1)` when `0 ≤ ρ` and
`0 < ρ ⬝ᵥ π`. -/
theorem weightedL2Norm_memoryVec_le_sqrt_inv_inf'_sub_one [Nonempty S] {π ρ : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    (hρ_nonneg : ∀ i, 0 ≤ ρ i) (hρ_pos : 0 < ρ ⬝ᵥ π) :
    weightedL2Norm π (memoryVec π ρ) ≤ √((univ.inf' univ_nonempty π)⁻¹ - 1) := by
  rw [memoryVec_def]
  exact weightedL2Norm_sub_one_le_sqrt_inv_inf'_sub_one hπ hπ_pos
    (isNormalizedLikelihood_normLikelihood hρ_nonneg hρ_pos)

end MemoryVectorBounds

/-! ### 5. Memory-Vector Endomorphism and Contraction Bounds (Subsections 4.4–4.6) -/

section EndomorphismAndContraction
variable {S : Type*} [Fintype S]

/-- Every row-stochastic matrix `P` commutes with centering by `1`: `P *ᵥ v - 1 = P *ᵥ (v - 1)`. -/
theorem mulVec_sub_one_eq {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (v : S → ℝ) :
    P *ᵥ v - 1 = P *ᵥ (v - 1) := by rw [Matrix.mulVec_sub, mulVec_one_eq_one hP]

/-- Applying a row-stochastic channel `P` to a normalized likelihood and centering equals applying
`P` directly to the memory vector: `P *ᵥ normLikelihood π α - 1 = P *ᵥ memoryVec π α`. -/
theorem mulVec_normLikelihood_sub_one_eq_mulVec_memoryVec {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (π α : S → ℝ) :
    P *ᵥ normLikelihood π α - 1 = P *ᵥ memoryVec π α := by rw [memoryVec_def, mulVec_sub_one_eq hP]

/-- When `π` is stationary for `P`, `memoryVec π (P *ᵥ α) = P *ᵥ memoryVec π α`. -/
theorem memoryVec_mulVec {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (α : S → ℝ) :
    memoryVec π (P *ᵥ α) = P *ᵥ memoryVec π α := by
  rw [memoryVec_def, ← normLikelihood_mulVec hstat,
    mulVec_normLikelihood_sub_one_eq_mulVec_memoryVec hP]

/-- Reversible spectral Parseval identity for vectors `v` with `v ⬝ᵥ π = 1`:
`‖v‖_π² = 1 + ∑_j (v ⬝ᵥ h_j)²`. -/
theorem weightedL2Norm_sq_eq_one_add_sum_dotProduct_sq [DecidableEq S] {P : Matrix S S ℝ}
    {π v : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ i, 0 < π i) (hv : v ⬝ᵥ π = 1) :
    (weightedL2Norm π v) ^ 2 = 1 +
      ∑ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)),
        (v ⬝ᵥ reversibleLeftEigenvec hP hrev hπ j) ^ 2 := by
  set u : EuclideanSpace ℝ S := WithLp.toLp 2 (fun i ↦ √(π i) * v i)
  have hparseval := inner_eq_sqrtVec_add_sum_meanZeroBasis hP hrev hπ_prob hπ u u
  have huu : ⟪u, u⟫ = (weightedL2Norm π v) ^ 2 := by
    rw [← Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg,
      weightedL2Norm_sq_eq_l2Inner hπ_prob.nonneg]
  have hsu : ⟪Matrix.sqrtVec π, u⟫ = 1 := by
    rw [PiLp.inner_apply]; simp only [u, Matrix.sqrtVec_apply, RCLike.inner_apply, conj_trivial]
    calc ∑ x : S, √(π x) * v x * √(π x)
        = ∑ x : S, v x * (√(π x) * √(π x)) := sum_congr rfl fun _ _ ↦ by ring
      _ = v ⬝ᵥ π := sum_congr rfl fun x _ ↦ by rw [Real.mul_self_sqrt (hπ x).le]
      _ = 1 := hv
  have hub (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
      ⟪u, (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S)⟫ =
        v ⬝ᵥ reversibleLeftEigenvec hP hrev hπ j := by
    rw [PiLp.inner_apply]
    simp only [u, RCLike.inner_apply, conj_trivial, dotProduct, reversibleLeftEigenvec_eq_sqrt_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hbu (j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π))) :
      ⟪(Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S), u⟫ =
        v ⬝ᵥ reversibleLeftEigenvec hP hrev hπ j := by rw [real_inner_comm, hub]
  rw [huu, hsu, mul_one] at hparseval; simp_rw [hub, hbu, ← sq] at hparseval; exact hparseval

/-- Action of a reversible stochastic matrix `P` on `v` (`v ⬝ᵥ π = 1`) in the reversible eigenbasis:
`P *ᵥ v = 1 + ∑_j (θ_j * (v ⬝ᵥ h_j)) • v_j`. -/
theorem mulVec_eq_one_add_sum_reversibleEigenvec [DecidableEq S] {P : Matrix S S ℝ} {π v : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ i, 0 < π i) (hv : v ⬝ᵥ π = 1) :
    P *ᵥ v = 1 +
      ∑ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)),
        (Matrix.meanZeroEigenvalues hP hrev hπ j *
          (v ⬝ᵥ reversibleLeftEigenvec hP hrev hπ j)) •
          reversibleRightEigenvec hP hrev hπ j := by
  ext i
  have hconst : ∑ l : S, π l * v l = 1 := by simpa [dotProduct, mul_comm] using hv
  rw [Pi.add_apply, Pi.one_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
  simp_rw [apply_eq_stationary_add_sum_reversibleEigenvec hP hrev hπ_prob hπ i _, add_mul,
    sum_add_distrib, Pi.smul_apply, smul_eq_mul]
  rw [hconst]; congr 1; simp_rw [sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [dotProduct, sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Exact spectral formula for the pushed-forward memory norm under a reversible channel `P`:
`‖P *ᵥ v - 1‖_π² = ∑_j θ_j² (v ⬝ᵥ h_j)²`. -/
theorem weightedL2Norm_mulVec_sub_one_sq_eq_sum_eigenvalues [DecidableEq S] {P : Matrix S S ℝ}
    {π v : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ i, 0 < π i) (hv : v ⬝ᵥ π = 1) :
    (weightedL2Norm π (P *ᵥ v - 1)) ^ 2 =
      ∑ j : Fin (Module.finrank ℝ (Matrix.meanZeroSubmodule π)),
        (Matrix.meanZeroEigenvalues hP hrev hπ j) ^ 2 *
          (v ⬝ᵥ reversibleLeftEigenvec hP hrev hπ j) ^ 2 := by
  have hPv : (P *ᵥ v) ⬝ᵥ π = 1 := by
    rw [mulVec_dotProduct_stationary (hrev.isStationaryMeasure hP), hv]
  rw [weightedL2Norm_sub_one_sq hπ_prob hPv,
    weightedL2Norm_sq_eq_one_add_sum_dotProduct_sq hP hrev hπ_prob hπ hPv, add_sub_cancel_left]
  refine sum_congr rfl fun j _ ↦ ?_
  have hdot : (P *ᵥ v) ⬝ᵥ reversibleLeftEigenvec hP hrev hπ j =
      Matrix.meanZeroEigenvalues hP hrev hπ j * (v ⬝ᵥ reversibleLeftEigenvec hP hrev hπ j) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_reversibleLeftEigenvec hP hrev hπ j,
      smul_dotProduct, smul_eq_mul, dotProduct_comm]
  rw [hdot, mul_pow]

/-- Squared `L²(π)` contraction for reversible Markov channels:
`‖P *ᵥ v - 1‖_π² ≤ P.secondEigenvalueAbs² · ‖v - 1‖_π²` whenever `v ⬝ᵥ π = 1`. -/
theorem weightedL2Norm_mulVec_sub_one_sq_le_secondEigenvalueAbs [DecidableEq S]
    {P : Matrix S S ℝ} {π v : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) (hv : v ⬝ᵥ π = 1) :
    (weightedL2Norm π (P *ᵥ v - 1)) ^ 2 ≤
      P.secondEigenvalueAbs ^ 2 * (weightedL2Norm π (v - 1)) ^ 2 := by
  have hstep := Matrix.l2Inner_pow_mulVec_le hP hrev hπ hπ_pos 1 (l2Inner_sub_one_one hπ hv)
  rw [pow_one, mul_one, ← mulVec_sub_one_eq hP v,
    ← weightedL2Norm_sq_eq_l2Inner hπ.nonneg, ← weightedL2Norm_sq_eq_l2Inner hπ.nonneg] at hstep
  exact hstep

/-- Reversible `L²(π)` contraction bound on centered normalized vectors (`v ⬝ᵥ π = 1`):
`‖P *ᵥ v - 1‖_π ≤ P.secondEigenvalueAbs · ‖v - 1‖_π`. -/
theorem weightedL2Norm_mulVec_sub_one_le_secondEigenvalueAbs [DecidableEq S]
    {P : Matrix S S ℝ} {π v : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) (hv : v ⬝ᵥ π = 1) :
    weightedL2Norm π (P *ᵥ v - 1) ≤ P.secondEigenvalueAbs * weightedL2Norm π (v - 1) := by
  have hsq := weightedL2Norm_mulVec_sub_one_sq_le_secondEigenvalueAbs hP hrev hπ hπ_pos hv
  have hrhs : 0 ≤ P.secondEigenvalueAbs * weightedL2Norm π (v - 1) :=
    mul_nonneg (Matrix.secondEigenvalueAbs_nonneg P) (weightedL2Norm_nonneg _ _)
  calc weightedL2Norm π (P *ᵥ v - 1)
      = √((weightedL2Norm π (P *ᵥ v - 1)) ^ 2) :=
        (Real.sqrt_sq (weightedL2Norm_nonneg _ _)).symm
    _ ≤ √((P.secondEigenvalueAbs * weightedL2Norm π (v - 1)) ^ 2) :=
        Real.sqrt_le_sqrt (by simpa [mul_pow] using hsq)
    _ = P.secondEigenvalueAbs * weightedL2Norm π (v - 1) := Real.sqrt_sq hrhs

/-- Stationary-projection centering identity: for any row-stochastic `P`, probability distribution
`π`, and vector `v` with `v ⬝ᵥ π = 1`, `P *ᵥ v - 1 = (P - stationaryProj π) *ᵥ (v - 1)`. -/
theorem mulVec_sub_one_eq_sub_stationaryProj_mulVec {P : Matrix S S ℝ} {π v : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hv : v ⬝ᵥ π = 1) :
    P *ᵥ v - 1 = (P - stationaryProj π) *ᵥ (v - 1) := by
  ext i
  have hproj_v : (stationaryProj π *ᵥ v) i = 1 := by
    rw [stationaryProj_mulVec, show (∑ j : S, π j * v j) = v ⬝ᵥ π from
      sum_congr rfl fun _ _ ↦ mul_comm _ _, hv]
  have hproj_one : (stationaryProj π *ᵥ (1 : S → ℝ)) i = 1 := by
    simp [stationaryProj_mulVec, hπ.sum_eq_one]
  have hproj_sub : (stationaryProj π *ᵥ (v - 1)) i = 0 := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hproj_v, hproj_one, sub_self]
  rw [mulVec_sub_one_eq hP v, Matrix.sub_mulVec, Pi.sub_apply, hproj_sub, sub_zero]

/-- General singular-value `L²(π)` contraction bound: for any row-stochastic matrix `P`, positive
probability distribution `π`, and vector `v` with `v ⬝ᵥ π = 1`,
`‖P *ᵥ v - 1‖_π ≤ (σ₁(P - Π) · √(max_i π_i) / √(min_i π_i)) · ‖v - 1‖_π`. -/
theorem weightedL2Norm_mulVec_sub_one_le_singularValue [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} {π v : S → ℝ} (hP : IsStochasticMatrix P) (hπ : IsProbDist π)
    (hπ_pos : ∀ i, 0 < π i) (hv : v ⬝ᵥ π = 1) :
    weightedL2Norm π (P *ᵥ v - 1) ≤
      ((P - stationaryProj π).singularValue 0 *
        (√(univ.sup' univ_nonempty π) / √(univ.inf' univ_nonempty π))) *
        weightedL2Norm π (v - 1) := by
  set M : Matrix S S ℝ := P - stationaryProj π
  set u : EuclideanSpace ℝ S := WithLp.toLp 2 (v - 1)
  have hMu : l2Norm (M *ᵥ (v - 1)) ≤ M.singularValue 0 * l2Norm (v - 1) := by
    have hlin : (WithLp.toLp 2 (M *ᵥ (v - 1)) : EuclideanSpace ℝ S) = M.toEuclideanLin u := by
      ext i; simp [Matrix.toLpLin_apply, u]
    rw [l2Norm_eq_norm_toLp (M *ᵥ (v - 1)), l2Norm_eq_norm_toLp (v - 1), hlin,
      Matrix.singularValue_zero_eq_spectralNorm]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm M u
  have hmax_nonneg : 0 ≤ √(univ.sup' univ_nonempty π) := Real.sqrt_nonneg _
  have hsig_nonneg : 0 ≤ M.singularValue 0 := Matrix.singularValue_nonneg M 0
  rw [mulVec_sub_one_eq_sub_stationaryProj_mulVec hP hπ hv]
  calc weightedL2Norm π (M *ᵥ (v - 1))
      ≤ √(univ.sup' univ_nonempty π) * l2Norm (M *ᵥ (v - 1)) :=
        weightedL2Norm_le_sqrt_sup'_mul_l2Norm hπ.nonneg (M *ᵥ (v - 1))
    _ ≤ √(univ.sup' univ_nonempty π) * (M.singularValue 0 * l2Norm (v - 1)) :=
        mul_le_mul_of_nonneg_left hMu hmax_nonneg
    _ ≤ √(univ.sup' univ_nonempty π) *
          (M.singularValue 0 * (weightedL2Norm π (v - 1) / √(univ.inf' univ_nonempty π))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (l2Norm_le_weightedL2Norm_div_sqrt_inf' hπ_pos (v - 1)) hsig_nonneg) hmax_nonneg
    _ = (M.singularValue 0 *
          (√(univ.sup' univ_nonempty π) / √(univ.inf' univ_nonempty π))) *
          weightedL2Norm π (v - 1) := by ring

/-- Pushed-forward `memoryVec` singular-value contraction bound when `π` is stationary for `P` and
`0 < α ⬝ᵥ π`. -/
theorem weightedL2Norm_memoryVec_mulVec_le_singularValue [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) (hα : 0 < α ⬝ᵥ π) :
    weightedL2Norm π (memoryVec π (P *ᵥ α)) ≤
      ((P - stationaryProj π).singularValue 0 *
        (√(univ.sup' univ_nonempty π) / √(univ.inf' univ_nonempty π))) *
        weightedL2Norm π (memoryVec π α) := by
  have hv : normLikelihood π α ⬝ᵥ π = 1 := by
    rw [normLikelihood_def, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hα.ne']
  rw [memoryVec_mulVec hP hstat α, ← mulVec_normLikelihood_sub_one_eq_mulVec_memoryVec hP π α,
    memoryVec_def]
  exact weightedL2Norm_mulVec_sub_one_le_singularValue hP hπ hπ_pos hv

end EndomorphismAndContraction

end Papers.arxiv_2204_10618
