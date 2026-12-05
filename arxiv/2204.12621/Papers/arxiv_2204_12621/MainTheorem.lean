module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12621.Concentration
public import Papers.arxiv_2204_12621.Subsampling

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Proof of the Main Theorem: Sharp Upper Bound for $L^2$ Sampling Numbers

Formalization of Section 5 (, `main.tex` L1116--1247) and the main result
of Section 1 (, `main.tex` L257--269) of Dolbeault, Krieg, and Ullrich
(`arXiv:2204.12621v1`), proven under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_12621.main_theorem_local`: local error bound (`main.tex` L1226--1247)
  giving $n \le 43200\, m$ nodes $x_i \in D$ and reconstruction functions $\varphi_i \in V_m$
  with squared $L^2(\mu)$ error at most $433 \max\{d_m(F)^2, m^{-1}\sum_{k \ge m} d_k(F)^2\}
  \|f - P_m f\|_H^2$.
* `Papers.arxiv_2204_12621.main_theorem`: sharp global upper bound (`main.tex` L257--269)
  $g_{c m}(F) \le \sqrt{m^{-1} \sum_{k \ge m} d_k(F)^2}$ with universal constant
  $c = 43200 \cdot 866$.
* `Papers.arxiv_2204_12621.main_theorem_sq`: squared `.toReal ^ 2` corollary of `main_theorem`.

## Source correspondence

From `main.tex` (`arXiv:2204.12621v1`):
* Section 5 (L1116--1220): weighted least squares estimator $A_n(f) = \sum_{k<m} (G^+ N f)_k
  b_k$, reproduction on $V_m$, Moore--Penrose norm bound $\|G^+\|_{2\to 2}^2 \le (50 m)^{-1}$,
  tail information bound $\|N(f - P_m f)\|_2^2 \le 21600\, m\, \gamma_m^2 \|Q_m f\|_H^2$, and
  $L^2(\mu)$ Pythagorean decomposition yielding `\eqref{eq:error-A}` with factor $433$.
* Theorem  (L1226--1247): `main_theorem_local`.
* Theorem  (L257--269, proved L1209--1220): `main_theorem`,
  `main_theorem_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace MatrixOrder

/-! ### 1. Weighted Least Squares Matrix `G_op` and Pseudoinverse `G_pinv` -/

section WeightedLeastSquares

variable {H D : Type*} {mD : MeasurableSpace D} {μ : Measure D}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ)

private noncomputable def wlsG (m n : ℕ) (x : Fin n → D) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun i : Fin n ↦
        ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ : ℂ) *
          ∑ k : Fin m, rkhsLeftSingVec H μ hmem hcomp k.1 (x i) * u k
      map_add' := fun u v ↦ by
        ext i; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }

private lemma wlsG_apply (m n : ℕ) (x : Fin n → D) (u : EuclideanSpace ℂ (Fin m)) (i : Fin n) :
    wlsG hmem htrace m n x u i =
      ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ : ℂ) *
        ∑ k : Fin m,
          rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1 (x i) *
            u k :=
  rfl

private lemma mul_norm_sq_le_norm_sq_wlsG {m n : ℕ}
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) {x : Fin n → D}
    (hxρ : ∀ i, 0 < rhoM H μ hmem htrace m (x i))
    (hlow : (50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
      submatrixLt m (rkhsEffRank H μ hmem) hmM.le
        (∑ i : Fin n, InnerProductSpace.rankOne ℂ
          (rkhsSampleVec H μ hmem htrace m (x i))
          (rkhsSampleVec H μ hmem htrace m (x i))))
    (u : EuclideanSpace ℂ (Fin m)) :
    50 * (m : ℝ) * ‖u‖ ^ 2 ≤ ‖wlsG hmem htrace m n x u‖ ^ 2 := by
  let M := rkhsEffRank H μ hmem
  let y : Fin n → LpIdx M := fun i ↦ rkhsSampleVec H μ hmem htrace m (x i)
  let u' : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun k ↦ star (u k)
  have hu'_norm : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show u' k = star (u k) from rfl, norm_star]
  have hmat :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (submatrixLt m M hmM.le
          (∑ i : Fin n, InnerProductSpace.rankOne ℂ (y i) (y i))) =
        ∑ i : Fin n, InnerProductSpace.rankOne ℂ
          (headProj m M hmM.le (y i)) (headProj m M hmM.le (y i)) := by
    rw [submatrixLt_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [submatrixLt_rankOne, toEuclideanCLM_vecMulVec]
  have hnorm_G : ‖wlsG hmem htrace m n x u‖ ^ 2 =
      RCLike.re ⟪u', Matrix.toEuclideanCLM (𝕜 := ℂ)
        (submatrixLt m M hmM.le (∑ i : Fin n, InnerProductSpace.rankOne ℂ (y i) (y i)))
        u'⟫_ℂ := by
    rw [hmat, re_inner_sum_rankOne_eq, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ⟪headProj m M hmM.le (y i), u'⟫_ℂ = star (wlsG hmem htrace m n x u i) := by
      rw [PiLp.inner_apply, wlsG_apply, star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hyk : headProj m M hmM.le (y i) k =
          ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ : ℂ) *
            rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace)
              k.1 (x i) := by
        rw [headProj_apply]; exact rkhsSampleVec_apply_of_lt (hxρ i) k.2
      rw [hyk, RCLike.inner_apply, show u' k = star (u k) from rfl, RCLike.star_def,
        map_mul, map_mul, map_inv₀, Complex.conj_ofReal]
      ring
    rw [hinner, norm_star]
  rw [hnorm_G, ← hu'_norm]
  have hpos := (ContinuousLinearMap.le_def.mp
    (toEuclideanCLM_le_iff.mpr hlow)).re_inner_nonneg_right u'
  rw [sub_apply, inner_sub_right, map_sub] at hpos
  have hleft : RCLike.re ⟪u', Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ)) u'⟫_ℂ = 50 * (m : ℝ) * ‖u'‖ ^ 2 := by
    rw [show (50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) =
        ((50 * (m : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) from by
      ext i j; simp [Complex.real_smul]]
    simp only [map_smul, map_one, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.re_to_complex, ← RCLike.ofReal_pow]
    change (((50 * (m : ℝ) : ℝ) : ℂ) * ((‖u'‖ ^ 2 : ℝ) : ℂ)).re = 50 * (m : ℝ) * ‖u'‖ ^ 2
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  linarith

private noncomputable def wlsGram (m n : ℕ) (x : Fin n → D) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (wlsG hmem htrace m n x).adjoint.comp (wlsG hmem htrace m n x)

private lemma wlsGram_bijective {m n : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) {x : Fin n → D}
    (hxρ : ∀ i, 0 < rhoM H μ hmem htrace m (x i))
    (hlow : (50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
      submatrixLt m (rkhsEffRank H μ hmem) hmM.le
        (∑ i : Fin n, InnerProductSpace.rankOne ℂ
          (rkhsSampleVec H μ hmem htrace m (x i))
          (rkhsSampleVec H μ hmem htrace m (x i)))) :
    Function.Bijective (wlsGram hmem htrace m n x).toLinearMap := by
  have hinj : Function.Injective (wlsGram hmem htrace m n x).toLinearMap := fun u v huv ↦ by
    have hsub : wlsGram hmem htrace m n x (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
    have hnorm_G : ‖wlsG hmem htrace m n x (u - v)‖ ^ 2 = 0 := by
      rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right]
      change RCLike.re ⟪u - v, wlsGram hmem htrace m n x (u - v)⟫_ℂ = 0
      rw [hsub, inner_zero_right, map_zero]
    have hle := mul_norm_sq_le_norm_sq_wlsG hmem htrace hmM hxρ hlow (u - v)
    have hm_pos : (0 : ℝ) < 50 * (m : ℝ) := by
      have : (0 : ℝ) < m := by exact_mod_cast hm1
      positivity
    have hsq : ‖u - v‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm_uv : ‖u - v‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_uv)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private noncomputable def wlsGramInv (m n : ℕ) (x : Fin n → D)
    (hb : Function.Bijective (wlsGram hmem htrace m n x).toLinearMap) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap (LinearEquiv.ofBijective _ hb).symm.toLinearMap

private noncomputable def wlsPinv (m n : ℕ) (x : Fin n → D)
    (hb : Function.Bijective (wlsGram hmem htrace m n x).toLinearMap) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (wlsGramInv hmem htrace m n x hb).comp (wlsG hmem htrace m n x).adjoint

private lemma wlsPinv_comp_wlsG (m n : ℕ) (x : Fin n → D)
    (hb : Function.Bijective (wlsGram hmem htrace m n x).toLinearMap) :
    (wlsPinv hmem htrace m n x hb).comp (wlsG hmem htrace m n x) = ContinuousLinearMap.id ℂ _ := by
  ext1 u
  exact (LinearEquiv.ofBijective (wlsGram hmem htrace m n x).toLinearMap hb).symm_apply_apply u

private lemma inner_wlsG_wlsPinv_sub (m n : ℕ) (x : Fin n → D)
    (hb : Function.Bijective (wlsGram hmem htrace m n x).toLinearMap)
    (u : EuclideanSpace ℂ (Fin m)) (z : EuclideanSpace ℂ (Fin n)) :
    ⟪wlsG hmem htrace m n x u,
      z - wlsG hmem htrace m n x (wlsPinv hmem htrace m n x hb z)⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, map_sub]
  have hcomp :
      (wlsG hmem htrace m n x).adjoint
          (wlsG hmem htrace m n x (wlsPinv hmem htrace m n x hb z)) =
        (wlsG hmem htrace m n x).adjoint z :=
    (LinearEquiv.ofBijective (wlsGram hmem htrace m n x).toLinearMap hb).apply_symm_apply _
  rw [hcomp, sub_self, inner_zero_right]

private lemma norm_sq_wlsPinv_le {m n : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) {x : Fin n → D}
    (hxρ : ∀ i, 0 < rhoM H μ hmem htrace m (x i))
    (hlow : (50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
      submatrixLt m (rkhsEffRank H μ hmem) hmM.le
        (∑ i : Fin n, InnerProductSpace.rankOne ℂ
          (rkhsSampleVec H μ hmem htrace m (x i))
          (rkhsSampleVec H μ hmem htrace m (x i))))
    (hb : Function.Bijective (wlsGram hmem htrace m n x).toLinearMap)
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖wlsPinv hmem htrace m n x hb z‖ ^ 2 ≤ (50 * (m : ℝ))⁻¹ * ‖z‖ ^ 2 := by
  let u := wlsPinv hmem htrace m n x hb z
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (wlsG hmem htrace m n x u) (z - wlsG hmem htrace m n x u)
    (inner_wlsG_wlsPinv_sub hmem htrace m n x hb u z)
  rw [add_sub_cancel, ← sq, ← sq, ← sq] at hpyth
  have hle_G : ‖wlsG hmem htrace m n x u‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖z - wlsG hmem htrace m n x u‖]
  have h50 := (mul_norm_sq_le_norm_sq_wlsG hmem htrace hmM hxρ hlow u).trans hle_G
  have hm_pos : (0 : ℝ) < 50 * (m : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  calc ‖u‖ ^ 2 = (50 * (m : ℝ))⁻¹ * (50 * (m : ℝ) * ‖u‖ ^ 2) := by field_simp
    _ ≤ (50 * (m : ℝ))⁻¹ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h50 (inv_nonneg.mpr hm_pos.le)

end WeightedLeastSquares

/-! ### 2. Estimator `A_n`, Reproduction, Least-Squares Optimality, and Tail Error -/

section EstimatorAndError

variable {H D : Type*} {mD : MeasurableSpace D} {μ : Measure D}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ)

private noncomputable def wlsInfo (m n : ℕ) (x : Fin n → D) (f : H) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ : ℂ) * f (x i)

private lemma wlsInfo_apply (m n : ℕ) (x : Fin n → D) (f : H) (i : Fin n) :
    wlsInfo hmem htrace m n x f i =
      ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ : ℂ) * f (x i) :=
  rfl

private noncomputable def wlsWeights (m n : ℕ) (x : Fin n → D)
    (Gpinv : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) (i : Fin n) : H :=
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  ∑ k : Fin m,
    (Gpinv (EuclideanSpace.single i ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ : ℂ))) k •
      rkhsLeftSingVec H μ hmem hcomp k.1

private lemma wlsWeights_mem_span {m n : ℕ} (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem)
    (x : Fin n → D) (Gpinv : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (i : Fin n) :
    wlsWeights hmem htrace m n x Gpinv i ∈
      Submodule.span ℂ (Set.range fun k : Fin m ↦
        if (k.1 : ℕ∞) < rkhsEffRank H μ hmem then
          rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1
        else 0) := by
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  have hkM : (k.1 : ℕ∞) < rkhsEffRank H μ hmem := (Nat.cast_lt.mpr k.2).trans hmM
  have heq : rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1 =
      (if (k.1 : ℕ∞) < rkhsEffRank H μ hmem then
        rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1 else 0) :=
    (ite_eq_left hkM).symm
  rw [heq]; exact Submodule.subset_span ⟨k, rfl⟩

private lemma sum_eval_smul_wlsWeights_eq (m n : ℕ) (x : Fin n → D)
    (Gpinv : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) (f : H) :
    ∑ i : Fin n, f (x i) • wlsWeights hmem htrace m n x Gpinv i =
      ∑ k : Fin m, (Gpinv (wlsInfo hmem htrace m n x f)) k •
        rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1 := by
  have hinfo : wlsInfo hmem htrace m n x f = ∑ i : Fin n, f (x i) •
      EuclideanSpace.single i ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ : ℂ) := by
    ext j; rw [wlsInfo_apply]
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, mul_comm]
  have hpinv : Gpinv (wlsInfo hmem htrace m n x f) = ∑ i : Fin n, f (x i) •
      Gpinv (EuclideanSpace.single i ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ : ℂ)) := by
    rw [hinfo, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  simp_rw [wlsWeights, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hpinv, ← Finset.sum_smul]
  congr 1; simp [Finset.sum_apply]

private lemma rkhsProj_eq_sum_leftSingVec {m : ℕ} (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem)
    (f : H) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    rkhsProj H μ hmem hcomp m f =
      ∑ k : Fin m, ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
        rkhsToLpCLM H μ hmem f⟫_ℂ • rkhsLeftSingVec H μ hmem hcomp k.1 := by
  dsimp only
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  rw [rkhsProj_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkM : (k.1 : ℕ∞) < rkhsEffRank H μ hmem := (Nat.cast_lt.mpr k.2).trans hmM
  rw [ite_eq_left hkM, rkhsRightSingVec_eq_smul_leftSingVec hcomp hkM, inner_smul_left,
    Complex.conj_ofReal, smul_smul, inner_rkhsToLpCLM_leftSingVec_eq_singVal_mul_inner_right hcomp
    hkM f, rkhsRightSingVec_eq_smul_leftSingVec hcomp hkM, inner_smul_left, Complex.conj_ofReal]
  congr 1; ring

private lemma wlsApprox_rkhsProj_eq {m n : ℕ} (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem)
    (x : Fin n → D) (Gpinv : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (hleft : Gpinv.comp (wlsG hmem htrace m n x) = ContinuousLinearMap.id ℂ _) (f : H) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    ∑ i : Fin n, (rkhsProj H μ hmem hcomp m f) (x i) • wlsWeights hmem htrace m n x Gpinv i =
      rkhsProj H μ hmem hcomp m f := by
  dsimp only
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let u_f : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun k : Fin m ↦
    ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1), rkhsToLpCLM H μ hmem f⟫_ℂ
  have hinfo_proj : wlsInfo hmem htrace m n x (rkhsProj H μ hmem hcomp m f) =
      wlsG hmem htrace m n x u_f := by
    ext i; rw [wlsInfo_apply, wlsG_apply, rkhsProj_apply_eval, ← Fin.sum_univ_eq_sum_range]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_left ((Nat.cast_lt.mpr k.2).trans hmM), mul_comm]
  rw [sum_eval_smul_wlsWeights_eq, hinfo_proj, ← ContinuousLinearMap.comp_apply, hleft,
    ContinuousLinearMap.id_apply, rkhsProj_eq_sum_leftSingVec hmem htrace hmM f]

private lemma wls_minimizes_weighted_sq_error (m n : ℕ) (x : Fin n → D)
    (hxρ : ∀ i, 0 < rhoM H μ hmem htrace m (x i))
    (hb : Function.Bijective (wlsGram hmem htrace m n x).toLinearMap)
    (f : H) (u : Fin m → ℂ) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    let Af := ∑ i : Fin n, f (x i) • wlsWeights hmem htrace m n x (wlsPinv hmem htrace m n x hb) i
    let g := ∑ k : Fin m, u k • rkhsLeftSingVec H μ hmem hcomp k.1
    ∑ i : Fin n, ‖Af (x i) - f (x i)‖ ^ 2 / rhoM H μ hmem htrace m (x i) ≤
      ∑ i : Fin n, ‖g (x i) - f (x i)‖ ^ 2 / rhoM H μ hmem htrace m (x i) := by
  intro hcomp Af g
  let Gpinv := wlsPinv hmem htrace m n x hb
  let uA := Gpinv (wlsInfo hmem htrace m n x f)
  let ug : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 u
  let z := wlsInfo hmem htrace m n x f
  have hAf_info : wlsInfo hmem htrace m n x Af = wlsG hmem htrace m n x uA := by
    ext i; rw [wlsInfo_apply, wlsG_apply, show Af = ∑ k : Fin m, uA k •
      rkhsLeftSingVec H μ hmem hcomp k.1 from sum_eval_smul_wlsWeights_eq hmem htrace m n x Gpinv f,
      ← RKHS.eval_apply, map_sum]; simp [RKHS.eval_apply, mul_comm]
  have hg_info : wlsInfo hmem htrace m n x g = wlsG hmem htrace m n x ug := by
    ext i; rw [wlsInfo_apply, wlsG_apply, ← RKHS.eval_apply, map_sum]
    simp [ug, RKHS.eval_apply, mul_comm]
  have hnorm_eq (w : H) :
      ∑ i : Fin n, ‖w (x i) - f (x i)‖ ^ 2 / rhoM H μ hmem htrace m (x i) =
        ‖wlsInfo hmem htrace m n x w - z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, wlsInfo_apply, wlsInfo_apply, ← mul_sub, norm_mul, mul_pow,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (hxρ i).le, div_eq_inv_mul]
  rw [hnorm_eq Af, hnorm_eq g, hAf_info, hg_info]
  have hperp := inner_wlsG_wlsPinv_sub hmem htrace m n x hb (uA - ug) z
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (wlsG hmem htrace m n x (uA - ug)) (z - wlsG hmem htrace m n x uA) hperp
  have hsum_eq : wlsG hmem htrace m n x (uA - ug) + (z - wlsG hmem htrace m n x uA) =
      -(wlsG hmem htrace m n x ug - z) := by rw [map_sub]; abel
  rw [hsum_eq, norm_neg, norm_sub_rev z (wlsG hmem htrace m n x uA), ← sq, ← sq, ← sq] at hpyth
  nlinarith [sq_nonneg ‖wlsG hmem htrace m n x (uA - ug)‖]

private lemma norm_sq_rkhsToLpCLM_sum_smul_leftSingVec {m : ℕ}
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) (w : EuclideanSpace ℂ (Fin m)) :
    ‖rkhsToLpCLM H μ hmem (∑ k : Fin m, w k •
        rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1)‖ ^ 2 =
      ‖w‖ ^ 2 := by
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let horth := orthonormal_rkhsToLpCLM_leftSingVec hcomp
  let v : Fin m → Lp ℂ 2 μ := fun k ↦
    w k • rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1)
  have hpair : Pairwise fun i j : Fin m ↦ ⟪v i, v j⟫_ℂ = 0 := fun i j hij ↦ by
    have hij' : (⟨i.1, (Nat.cast_lt.mpr i.2).trans hmM⟩ :
        {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) ≠
        ⟨j.1, (Nat.cast_lt.mpr j.2).trans hmM⟩ := fun h ↦ hij (Fin.ext (congrArg Subtype.val h))
    simp only [v, inner_smul_left, inner_smul_right, horth.inner_eq_zero hij', mul_zero]
  rw [map_sum]; simp_rw [map_smul]
  rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      (s := Finset.univ) (fun i _ j _ hij ↦ hpair hij),
    PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [norm_smul, horth.norm_eq_one ⟨k.1, (Nat.cast_lt.mpr k.2).trans hmM⟩, mul_one]

private lemma inner_rkhsToLpCLM_sub_rkhsProj_sum_smul_leftSingVec {m : ℕ}
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) (f : H) (w : EuclideanSpace ℂ (Fin m)) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    ⟪rkhsToLpCLM H μ hmem (f - rkhsProj H μ hmem hcomp m f),
      rkhsToLpCLM H μ hmem (∑ k : Fin m, w k • rkhsLeftSingVec H μ hmem hcomp k.1)⟫_ℂ = 0 := by
  dsimp only
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  rw [map_sum, inner_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, inner_smul_right, ← inner_conj_symm, map_sub, rkhsToLpCLM_rkhsProj,
    inner_sub_right, inner_rkhsToLpCLM_leftSingVec_rkhsProjL2 m _
    ((Nat.cast_lt.mpr k.2).trans hmM), ite_eq_left k.2, sub_self, map_zero, mul_zero]

private noncomputable def wlsTailVec (m : ℕ) (f : H) : LpIdx (rkhsEffRank H μ hmem) :=
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  ⟨fun k ↦ if m ≤ k.1 then star ⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ else 0,
    memℓp_gen (by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((orthonormal_rkhsRightSingVec hcomp).inner_products_summable f)
      split_ifs <;> simp [norm_inner_symm])⟩

private lemma norm_sq_wlsTailVec_le (m : ℕ) (f : H) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    ‖wlsTailVec hmem htrace m f‖ ^ 2 ≤ ‖f - rkhsProj H μ hmem hcomp m f‖ ^ 2 := by
  dsimp only
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let II := {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}
  let T := {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem}
  let emb : T → II := fun k ↦ ⟨k.1, k.2.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have hsum : HasSum (fun k : II ↦ ‖wlsTailVec hmem htrace m f k‖ ^ 2)
      (‖wlsTailVec hmem htrace m f‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) (wlsTailVec hmem htrace m f)
  have htail : HasSum (fun k : T ↦ ‖⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ‖ ^ 2)
      (‖wlsTailVec hmem htrace m f‖ ^ 2) := by
    refine ((Function.Injective.hasSum_iff (f := fun k : II ↦ ‖wlsTailVec hmem htrace m f k‖ ^ 2)
      hemb fun k hk ↦ ?_).mpr hsum).congr_fun fun k ↦ ?_
    · have hnot : ¬m ≤ k.1 := fun h ↦ hk ⟨⟨k.1, h, k.2⟩, rfl⟩
      change ‖if m ≤ k.1 then star ⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ else 0‖ ^ 2 = 0
      rw [ite_eq_right hnot, norm_zero, zero_pow two_ne_zero]
    · change _ = ‖if m ≤ k.1 then star ⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ else 0‖ ^ 2
      rw [ite_eq_left k.2.1, norm_star]
  rw [← htail.tsum_eq]
  exact tsum_norm_sq_inner_rightSingVec_tail_le m f

private lemma norm_sq_wlsInfo_sub_rkhsProj_le {m n : ℕ}
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) {x : Fin n → D}
    (hxD₀ : ∀ i, x i ∈ rkhsNullExcised H μ hmem)
    (hxρ : ∀ i, 0 < rhoM H μ hmem htrace m (x i))
    (hup : (∑ i : Fin n, InnerProductSpace.rankOne ℂ
        (rkhsSampleVec H μ hmem htrace m (x i))
        (rkhsSampleVec H μ hmem htrace m (x i))) ≤
      (21600 * (m : ℝ)) • ContinuousLinearMap.id ℂ (LpIdx (rkhsEffRank H μ hmem)))
    (f : H) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    ‖wlsInfo hmem htrace m n x (f - rkhsProj H μ hmem hcomp m f)‖ ^ 2 ≤
      21600 * (m : ℝ) * gammaM H μ hmem m ^ 2 * ‖f - rkhsProj H μ hmem hcomp m f‖ ^ 2 := by
  dsimp only
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
  let II := {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}
  let T := {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem}
  let emb : T → II := fun k ↦ ⟨k.1, k.2.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  let η := wlsTailVec hmem htrace m f
  let y : Fin n → LpIdx (rkhsEffRank H μ hmem) := fun i ↦ rkhsSampleVec H μ hmem htrace m (x i)
  have hγ_pos : 0 < gammaM H μ hmem m := gammaM_pos hmM
  have hγ_ne : (gammaM H μ hmem m : ℂ) ≠ 0 := by exact_mod_cast hγ_pos.ne'
  have hinner (i : Fin n) : ⟪η, y i⟫_ℂ =
      ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ * (gammaM H μ hmem m)⁻¹ : ℂ) *
        (f - rkhsProj H μ hmem hcomp m f) (x i) := by
    have hsum_proj := (hasSum_sub_rkhsProj_of_mem_rkhsNullExcised (hcomp := hcomp) m f
      (hxD₀ i)).mul_left ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ *
        (gammaM H μ hmem m)⁻¹ : ℂ)
    have hsum_II : HasSum (fun k : II ↦ ⟪η k, y i k⟫_ℂ)
        (((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ * (gammaM H μ hmem m)⁻¹ : ℂ) *
          (f - rkhsProj H μ hmem hcomp m f) (x i)) := by
      refine (Function.Injective.hasSum_iff (f := fun k : II ↦ ⟪η k, y i k⟫_ℂ)
        hemb fun k hk ↦ ?_).mp ?_
      · have hnot : ¬m ≤ k.1 := fun h ↦ hk ⟨⟨k.1, h, k.2⟩, rfl⟩
        have h0 : η k = 0 := by change (if m ≤ k.1 then _ else 0) = 0; rw [ite_eq_right hnot]
        rw [h0, inner_zero_left]
      · refine hsum_proj.congr_fun fun k ↦ ?_
        have hη : star (η (emb k)) = ⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ := by
          change star (if m ≤ k.1 then star ⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ else 0) =
            _
          rw [ite_eq_left k.2.1, star_star]
        have hyik := rkhsSampleVec_apply_of_le (hxρ i) (k := emb k) k.2.1
        dsimp only [emb] at hyik
        dsimp only [Function.comp_def, y]
        rw [RCLike.inner_apply, ← RCLike.star_def, hη, hyik,
          inner_rkhsToLpCLM_leftSingVec_eq_singVal_mul_inner_right hcomp k.2.2 f]
        push_cast; ring
    have hsum_lp : HasSum (fun k : II ↦ ⟪η k, y i k⟫_ℂ) ⟪η, y i⟫_ℂ := by
      rw [lp.inner_eq_tsum]; exact (lp.summable_inner η (y i)).hasSum
    exact hsum_lp.unique hsum_II
  have hcoord (i : Fin n) :
      ‖wlsInfo hmem htrace m n x (f - rkhsProj H μ hmem hcomp m f) i‖ ^ 2 =
        gammaM H μ hmem m ^ 2 * ‖⟪y i, η⟫_ℂ‖ ^ 2 := by
    have heq : wlsInfo hmem htrace m n x (f - rkhsProj H μ hmem hcomp m f) i =
        (gammaM H μ hmem m : ℂ) * ⟪η, y i⟫_ℂ := by
      rw [wlsInfo_apply, hinner i]
      have hmul : (gammaM H μ hmem m : ℂ) *
          ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ * (gammaM H μ hmem m)⁻¹ : ℂ) =
          ((Real.sqrt (rhoM H μ hmem htrace m (x i)))⁻¹ : ℂ) := by
        push_cast; field_simp [hγ_ne]
      rw [← mul_assoc, hmul]
    rw [heq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le,
      norm_inner_symm]
  have hpos := (ContinuousLinearMap.le_def.mp hup).re_inner_nonneg_right η
  rw [sub_apply, inner_sub_right, map_sub, smul_apply, ContinuousLinearMap.id_apply,
    re_inner_sum_rankOne_eq] at hpos
  rw [show RCLike.re ⟪η, (21600 * (m : ℝ)) • η⟫_ℂ = 21600 * (m : ℝ) * ‖η‖ ^ 2 by
    rw [← algebraMap_smul ℂ (21600 * (m : ℝ)) η, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.re_to_complex, ← RCLike.ofReal_pow]
    change (((21600 * (m : ℝ) : ℝ) : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)).re = 21600 * (m : ℝ) * ‖η‖ ^ 2
    rw [← Complex.ofReal_mul, Complex.ofReal_re]] at hpos
  have hsum_le : ∑ i : Fin n, ‖⟪y i, η⟫_ℂ‖ ^ 2 ≤ 21600 * (m : ℝ) * ‖η‖ ^ 2 := by linarith
  calc ‖wlsInfo hmem htrace m n x (f - rkhsProj H μ hmem hcomp m f)‖ ^ 2
      = ∑ i : Fin n, ‖wlsInfo hmem htrace m n x (f - rkhsProj H μ hmem hcomp m f) i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 _ _
    _ = gammaM H μ hmem m ^ 2 * ∑ i : Fin n, ‖⟪y i, η⟫_ℂ‖ ^ 2 := by
        simp_rw [hcoord, ← Finset.mul_sum]
    _ ≤ gammaM H μ hmem m ^ 2 * (21600 * (m : ℝ) * ‖η‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ ≤ gammaM H μ hmem m ^ 2 * (21600 * (m : ℝ) * ‖f - rkhsProj H μ hmem hcomp m f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_sq_wlsTailVec_le hmem htrace m f) (by positivity))
          (sq_nonneg _)
    _ = 21600 * (m : ℝ) * gammaM H μ hmem m ^ 2 * ‖f - rkhsProj H μ hmem hcomp m f‖ ^ 2 := by ring

private lemma main_theorem_local_of_lt_effRank {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : (m : ℕ∞) < rkhsEffRank H μ hmem) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    let Vm' : Submodule ℂ H := Submodule.span ℂ
      (Set.range fun k : Fin m ↦ rkhsLeftSingVec H μ hmem hcomp k.1)
    ∃ (n : ℕ) (x : Fin n → D) (φ : Fin n → H),
      n ≤ 43200 * m ∧ (∀ i, φ i ∈ Vm') ∧
      ∀ f : H,
        ‖rkhsToLpCLM H μ hmem f - ∑ i : Fin n, f (x i) • rkhsToLpCLM H μ hmem (φ i)‖ ^ 2 ≤
          433 * gammaM H μ hmem m ^ 2 * ‖f - rkhsProj H μ hmem hcomp m f‖ ^ 2 := by
  intro hcomp Vm'
  obtain ⟨x₀, hx₀D₀, hx₀ρ, h400, _, hclose⟩ := exists_good_initial_sample htrace hm1 hmM
  let M := rkhsEffRank H μ hmem
  let y₀ : Fin (Nat.floor (10000 * (m : ℝ) * Real.log ((m : ℝ) + 1))) → LpIdx M :=
    fun i ↦ rkhsSampleVec H μ hmem htrace m (x₀ i)
  have hElt : ∀ (u : LpIdx M) (k : {k : ℕ // (k : ℕ∞) < M}), k.1 < m →
      rkhsCovOp H μ hmem m u k = u k := fun u k hk ↦ rkhsCovOp_apply_of_lt u hk
  obtain ⟨J, hJ_card, hJ_low, hJ_up, _⟩ := prop_subsampling_idx_of_block hm1 hmM.le h400 y₀
    (fun i ↦ norm_sq_rkhsSampleVec_le hm1 hmM (x₀ i)) (rkhsCovOp H μ hmem m)
    (isSelfAdjoint_rkhsCovOp m) (opNorm_rkhsCovOp_le_one m) hElt hclose
  let n := J.card
  let eJ : Fin n ≃ J := (Finset.equivFin J).symm
  let x : Fin n → D := fun i ↦ x₀ (eJ i).1
  have hxD₀ : ∀ i : Fin n, x i ∈ rkhsNullExcised H μ hmem := fun i ↦ hx₀D₀ (eJ i).1
  have hxρ : ∀ i : Fin n, 0 < rhoM H μ hmem htrace m (x i) := fun i ↦ hx₀ρ (eJ i).1
  have hsum_eq :
      ∑ i : Fin n, InnerProductSpace.rankOne ℂ
          (rkhsSampleVec H μ hmem htrace m (x i))
          (rkhsSampleVec H μ hmem htrace m (x i)) =
        ∑ j ∈ J, InnerProductSpace.rankOne ℂ (y₀ j) (y₀ j) := by
    change ∑ i : Fin n, InnerProductSpace.rankOne ℂ (y₀ (eJ i).1) (y₀ (eJ i).1) = _
    rw [Equiv.sum_comp eJ (fun j : J ↦ InnerProductSpace.rankOne ℂ (y₀ j.1) (y₀ j.1))]
    exact Finset.sum_coe_sort J (fun j ↦ InnerProductSpace.rankOne ℂ (y₀ j) (y₀ j))
  have hlow : (50 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
      submatrixLt m M hmM.le (∑ i : Fin n, InnerProductSpace.rankOne ℂ
        (rkhsSampleVec H μ hmem htrace m (x i))
        (rkhsSampleVec H μ hmem htrace m (x i))) := by simpa only [hsum_eq] using hJ_low
  have hup : (∑ i : Fin n, InnerProductSpace.rankOne ℂ
        (rkhsSampleVec H μ hmem htrace m (x i))
        (rkhsSampleVec H μ hmem htrace m (x i))) ≤
      (21600 * (m : ℝ)) • ContinuousLinearMap.id ℂ (LpIdx M) := by simpa only [hsum_eq] using hJ_up
  have hb := wlsGram_bijective hmem htrace hm1 hmM hxρ hlow
  let Gpinv := wlsPinv hmem htrace m n x hb
  let φ := wlsWeights hmem htrace m n x Gpinv
  have hφ_mem : ∀ i, φ i ∈ Vm' := fun i ↦ by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨n, x, φ, hJ_card, hφ_mem, fun f ↦ ?_⟩
  let g := f - rkhsProj H μ hmem hcomp m f
  let w := Gpinv (wlsInfo hmem htrace m n x g)
  let hg_approx := ∑ k : Fin m, w k • rkhsLeftSingVec H μ hmem hcomp k.1
  have hsplit : rkhsToLpCLM H μ hmem f - ∑ i : Fin n, f (x i) • rkhsToLpCLM H μ hmem (φ i) =
      rkhsToLpCLM H μ hmem g - rkhsToLpCLM H μ hmem hg_approx := by
    have hreprod := wlsApprox_rkhsProj_eq hmem htrace hmM x Gpinv
      (wlsPinv_comp_wlsG hmem htrace m n x hb) f
    have hsum_g : ∑ i : Fin n, g (x i) • wlsWeights hmem htrace m n x Gpinv i = hg_approx :=
      sum_eval_smul_wlsWeights_eq hmem htrace m n x Gpinv g
    have hfg : ∑ i : Fin n, f (x i) • rkhsToLpCLM H μ hmem (φ i) =
        rkhsToLpCLM H μ hmem (rkhsProj H μ hmem hcomp m f) + rkhsToLpCLM H μ hmem hg_approx := by
      simp_rw [← map_smul]
      rw [← hreprod, ← hsum_g, ← map_sum, ← map_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul, show (rkhsProj H μ hmem hcomp m f) (x i) + g (x i) = f (x i) by
        simp [g, RKHS.coe_sub]]
    rw [hfg, show rkhsToLpCLM H μ hmem g = rkhsToLpCLM H μ hmem f -
      rkhsToLpCLM H μ hmem (rkhsProj H μ hmem hcomp m f) from map_sub _ _ _]
    abel
  have hperp : ⟪rkhsToLpCLM H μ hmem g, -rkhsToLpCLM H μ hmem hg_approx⟫_ℂ = 0 := by
    rw [inner_neg_right, inner_rkhsToLpCLM_sub_rkhsProj_sum_smul_leftSingVec hmem htrace hmM f w,
      neg_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (rkhsToLpCLM H μ hmem g) (-rkhsToLpCLM H μ hmem hg_approx) hperp
  rw [← sub_eq_add_neg, norm_neg, ← sq, ← sq, ← sq] at hpyth
  rw [hsplit, hpyth, norm_sq_rkhsToLpCLM_sum_smul_leftSingVec hmem htrace hmM w]
  have h1 : ‖rkhsToLpCLM H μ hmem g‖ ^ 2 ≤ gammaM H μ hmem m ^ 2 * ‖g‖ ^ 2 := by
    have hσ := norm_rkhsToLpCLM_sub_rkhsProj_le (hcomp := hcomp) m f
    have hγ := singVal_le_gammaM (H := H) (μ := μ) (hmem := hmem) (le_refl m)
    have hmul : rkhsSingVal H μ hmem m * ‖g‖ ≤ gammaM H μ hmem m * ‖g‖ :=
      mul_le_mul_of_nonneg_right hγ (norm_nonneg _)
    calc ‖rkhsToLpCLM H μ hmem g‖ ^ 2
        ≤ (gammaM H μ hmem m * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hσ.trans hmul) 2
      _ = gammaM H μ hmem m ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ 2
  have h2 : ‖w‖ ^ 2 ≤ 432 * gammaM H μ hmem m ^ 2 * ‖g‖ ^ 2 := by
    have hpinv := norm_sq_wlsPinv_le hmem htrace hm1 hmM hxρ hlow hb (wlsInfo hmem htrace m n x g)
    have hinfo := norm_sq_wlsInfo_sub_rkhsProj_le hmem htrace hmM hxD₀ hxρ hup f
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hconst : (50 * (m : ℝ))⁻¹ * (21600 * (m : ℝ)) = 432 := by
      field_simp [hm_pos.ne']; norm_num
    calc ‖w‖ ^ 2
        ≤ (50 * (m : ℝ))⁻¹ * ‖wlsInfo hmem htrace m n x g‖ ^ 2 := hpinv
      _ ≤ (50 * (m : ℝ))⁻¹ * (21600 * (m : ℝ) * gammaM H μ hmem m ^ 2 * ‖g‖ ^ 2) := by gcongr
      _ = ((50 * (m : ℝ))⁻¹ * (21600 * (m : ℝ))) * gammaM H μ hmem m ^ 2 * ‖g‖ ^ 2 := by ring
      _ = 432 * gammaM H μ hmem m ^ 2 * ‖g‖ ^ 2 := by rw [hconst]
  linarith

end EstimatorAndError

/-! ### 3. Finite-Rank Reduction and `main_theorem_local` -/

section LocalTheorem

variable {H D : Type*} {mD : MeasurableSpace D} {μ : Measure D}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ)

include htrace in
private lemma gammaM_sq_eq_max (m : ℕ) :
    gammaM H μ hmem m ^ 2 =
      max ((Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
          (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) m).toReal ^ 2)
        ((m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
          (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
            (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2) := by
  have hW (k : ℕ) : (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
      (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k).toReal = rkhsSingVal H μ hmem k :=
    toReal_kolmogorovWidthE_rkhsUnitBall k
  simp_rw [hW]
  let A := {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem}
  let B := {k : ℕ // m ≤ k}
  let emb : A → B := fun k ↦ ⟨k.1, k.2.1⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have hsumA : Summable fun k : A ↦ rkhsSingVal H μ hmem k.1 ^ 2 :=
    (summable_rkhsSingVal_sq htrace).comp_injective Subtype.val_injective
  have htail_eq : ∑' k : A, rkhsSingVal H μ hmem k.1 ^ 2 =
      ∑' k : B, rkhsSingVal H μ hmem k.1 ^ 2 := by
    refine ((Function.Injective.hasSum_iff (f := fun k : B ↦ rkhsSingVal H μ hmem k.1 ^ 2)
      hemb fun k hk ↦ ?_).mp hsumA.hasSum).tsum_eq.symm
    have hnot : ¬(k.1 : ℕ∞) < rkhsEffRank H μ hmem := fun h ↦ hk ⟨⟨k.1, k.2, h⟩, rfl⟩
    rw [rkhsSingVal_eq_zero_of_effRank_le (not_lt.mp hnot), zero_pow two_ne_zero]
  rw [gammaM_def, ← htail_eq]
  let a := rkhsSingVal H μ hmem m
  let S := ∑' k : A, rkhsSingVal H μ hmem k.1 ^ 2
  have ha : 0 ≤ a := rkhsSingVal_nonneg m
  have hb : 0 ≤ Real.sqrt ((m : ℝ)⁻¹ * S) := Real.sqrt_nonneg _
  have hS : 0 ≤ (m : ℝ)⁻¹ * S := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hmax : (max a (Real.sqrt ((m : ℝ)⁻¹ * S))) ^ 2 =
      max (a ^ 2) (Real.sqrt ((m : ℝ)⁻¹ * S) ^ 2) := by
    rcases le_total a (Real.sqrt ((m : ℝ)⁻¹ * S)) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 2)]
  rw [hmax, Real.sq_sqrt hS]

private lemma main_theorem_local_of_effRank_le {m : ℕ}
    (hle : rkhsEffRank H μ hmem ≤ (m : ℕ∞)) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    let Vm : Submodule ℂ H := Submodule.span ℂ
      (Set.range fun k : Fin m ↦ if (k.1 : ℕ∞) < rkhsEffRank H μ hmem then
        rkhsLeftSingVec H μ hmem hcomp k.1 else 0)
    ∃ (n : ℕ) (x : Fin n → D) (φ : Fin n → H),
      n ≤ 43200 * m ∧ (∀ i, φ i ∈ Vm) ∧
      ∀ f : H,
        ‖rkhsToLpCLM H μ hmem f - ∑ i : Fin n, f (x i) • rkhsToLpCLM H μ hmem (φ i)‖ ^ 2 ≤
          433 * max ((Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
            (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) m).toReal ^ 2)
            ((m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
              (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
                (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2) *
            ‖f - rkhsProj H μ hmem hcomp m f‖ ^ 2 := by
  intro hcomp Vm
  have hne_top : rkhsEffRank H μ hmem ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle
  obtain ⟨M_nat, hM⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hM' : rkhsEffRank H μ hmem = (M_nat : ℕ∞) := hM.symm
  have hMm : M_nat ≤ m := Nat.cast_le.mp (hM' ▸ hle)
  obtain ⟨x, φ₀, _, hrep⟩ := exists_exact_sampling_of_effRank_eq_coe hcomp hM'
  let φ : Fin M_nat → H := fun i ↦ ∑ k : Fin M_nat,
    ⟪rkhsRightSingVec H μ hmem hcomp k.1, φ₀ i⟫_ℂ • rkhsRightSingVec H μ hmem hcomp k.1
  have hφ_mem : ∀ i : Fin M_nat, φ i ∈ Vm := fun i ↦ by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    have hkM : (k.1 : ℕ∞) < rkhsEffRank H μ hmem := by rw [hM']; exact Nat.cast_lt.mpr k.2
    rw [rkhsRightSingVec_eq_smul_leftSingVec hcomp hkM]
    refine Submodule.smul_mem _ _ ?_
    let k' : Fin m := ⟨k.1, lt_of_lt_of_le k.2 hMm⟩
    have heq : rkhsLeftSingVec H μ hmem hcomp k.1 =
        (if (k'.1 : ℕ∞) < rkhsEffRank H μ hmem then
          rkhsLeftSingVec H μ hmem hcomp k'.1 else 0) := (ite_eq_left hkM).symm
    rw [heq]; exact Submodule.subset_span ⟨k', rfl⟩
  have hφ_lp : ∀ i : Fin M_nat, rkhsToLpCLM H μ hmem (φ i) = rkhsToLpCLM H μ hmem (φ₀ i) := by
    intro i
    let eI : Fin M_nat ≃ {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} :=
      ⟨fun k ↦ ⟨k.1, lt_of_lt_of_eq (Nat.cast_lt.mpr k.2) hM'.symm⟩,
       fun k ↦ ⟨k.1, Nat.cast_lt.mp (lt_of_lt_of_eq k.2 hM')⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsum_full := hasSum_rkhsToLpCLM_apply hcomp (φ₀ i)
    have hsum_fin := (eI.hasSum_iff).mpr hsum_full
    have hsum_fin' : HasSum (fun k : Fin M_nat ↦
        ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
            rkhsToLpCLM H μ hmem (φ₀ i)⟫_ℂ •
          rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1))
        (rkhsToLpCLM H μ hmem (φ₀ i)) :=
      hsum_fin.congr_fun fun _ ↦ rfl
    have hsum_eq : rkhsToLpCLM H μ hmem (φ₀ i) = ∑ k : Fin M_nat,
        ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
            rkhsToLpCLM H μ hmem (φ₀ i)⟫_ℂ •
          rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1) :=
      hsum_fin'.unique (hasSum_fintype _)
    rw [hsum_eq, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkM : (k.1 : ℕ∞) < rkhsEffRank H μ hmem := lt_of_lt_of_eq (Nat.cast_lt.mpr k.2) hM'.symm
    rw [map_smul, rkhsToLpCLM_rightSingVec hcomp hkM, smul_smul, mul_comm,
      inner_rkhsToLpCLM_leftSingVec_eq_singVal_mul_inner_right hcomp hkM (φ₀ i)]
  refine ⟨M_nat, x, φ, by omega, hφ_mem, fun f ↦ ?_⟩
  have hzero : rkhsToLpCLM H μ hmem f - ∑ i : Fin M_nat, f (x i) • rkhsToLpCLM H μ hmem (φ i) =
      0 := by
    simp_rw [hφ_lp]; exact sub_eq_zero.mpr (hrep f)
  rw [hzero, norm_zero, zero_pow two_ne_zero]
  exact mul_nonneg (mul_nonneg (by positivity) (le_max_of_le_left (sq_nonneg _))) (sq_nonneg _)

end LocalTheorem

section LocalTheoremPublic

/-- **Local upper bound for RKHS sampling recovery (`main.tex`, ,
L1226--1247).** For every separable RKHS `H` on `D` with finite kernel trace against `μ` and
every `m ≥ 1`, there exist `n ≤ 43200 * m` sampling nodes `x : Fin n → D` and functions
`φ : Fin n → H` in the span `Vm` of the top `m` left singular vectors achieving squared
$L^2(\mu)$ error at most
$433 \max\{d_m(F)^2, m^{-1} \sum_{k \ge m} d_k(F)^2\} \|f - P_m f\|_H^2$ for all `f : H`. -/
theorem main_theorem_local {H D : Type*} {mD : MeasurableSpace D} {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    [RKHS ℂ H D ℂ] {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ}
    (htrace : rkhsFiniteTrace H μ) {m : ℕ} (hm1 : 1 ≤ m) :
    let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace
    let Vm : Submodule ℂ H := Submodule.span ℂ
      (Set.range fun k : Fin m ↦ if (k.1 : ℕ∞) < rkhsEffRank H μ hmem then
        rkhsLeftSingVec H μ hmem hcomp k.1 else 0)
    ∃ (n : ℕ) (x : Fin n → D) (φ : Fin n → H),
      n ≤ 43200 * m ∧ (∀ i, φ i ∈ Vm) ∧
      ∀ f : H,
        ‖rkhsToLpCLM H μ hmem f - ∑ i : Fin n, f (x i) • rkhsToLpCLM H μ hmem (φ i)‖ ^ 2 ≤
          433 * max ((Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
            (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) m).toReal ^ 2)
            ((m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
              (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
                (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2) *
            ‖f - rkhsProj H μ hmem hcomp m f‖ ^ 2 := by
  by_cases hmM : (m : ℕ∞) < rkhsEffRank H μ hmem
  · obtain ⟨n, x, φ, hn, hmemV, hbd⟩ :=
      main_theorem_local_of_lt_effRank hmem htrace hm1 hmM
    have hsub : Submodule.span ℂ
        (Set.range fun k : Fin m ↦ rkhsLeftSingVec H μ hmem
          (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1) ≤
        Submodule.span ℂ (Set.range fun k : Fin m ↦
          if (k.1 : ℕ∞) < rkhsEffRank H μ hmem then
            rkhsLeftSingVec H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) k.1
          else 0) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      have hkM : (k.1 : ℕ∞) < rkhsEffRank H μ hmem := (Nat.cast_lt.mpr k.2).trans hmM
      exact Submodule.subset_span ⟨k, (ite_eq_left hkM)⟩
    refine ⟨n, x, φ, hn, fun i ↦ hsub (hmemV i), fun f ↦ ?_⟩
    simpa only [← gammaM_sq_eq_max hmem htrace m] using hbd f
  · exact main_theorem_local_of_effRank_le hmem htrace (not_lt.mp hmM)

end LocalTheoremPublic

/-! ### 4. Main Theorem (`main_theorem`) -/

section MainResult

private lemma tail_singVal_bound {H D : Type*} {mD : MeasurableSpace D} {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ)
    {m : ℕ} (hm1 : 1 ≤ m) :
    let m' := 866 * m
    433 * max ((Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
        (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) m').toReal ^ 2)
      ((m' : ℝ)⁻¹ * ∑' k : {k : ℕ // m' ≤ k},
        (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
          (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2) ≤
      (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
        (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
          (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2 := by
  intro m'
  have hW (k : ℕ) : (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
      (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k).toReal = rkhsSingVal H μ hmem k :=
    toReal_kolmogorovWidthE_rkhsUnitBall k
  simp_rw [hW]
  let q := 433 * m
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsumm : Summable fun k : ℕ ↦ rkhsSingVal H μ hmem k ^ 2 := summable_rkhsSingVal_sq htrace
  have hsumm_q : Summable fun k : {k : ℕ // q ≤ k} ↦ rkhsSingVal H μ hmem k.1 ^ 2 :=
    hsumm.comp_injective Subtype.val_injective
  have hσm'_le : rkhsSingVal H μ hmem m' ^ 2 ≤
      (q : ℝ)⁻¹ * ∑' k : {k : ℕ // q ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2 := by
    let S : Finset {k : ℕ // q ≤ k} :=
      (Finset.Ico q m').attach.map ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).1⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)⟩
    have hS_card : S.card = q := by rw [Finset.card_map, Finset.card_attach, Nat.card_Ico]; omega
    have hsum_Ico : (q : ℝ) * rkhsSingVal H μ hmem m' ^ 2 ≤
        ∑ k ∈ S, rkhsSingVal H μ hmem k.1 ^ 2 := by
      have hconst : ∑ _k ∈ S, rkhsSingVal H μ hmem m' ^ 2 = (q : ℝ) * rkhsSingVal H μ hmem m' ^ 2 :=
        by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      rw [← hconst]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_map] at hk; obtain ⟨j, _, rfl⟩ := hk
      exact pow_le_pow_left₀ (rkhsSingVal_nonneg m')
        (rkhsSingVal_antitone (Finset.mem_Ico.mp j.2).2.le) 2
    have hq_mul := hsum_Ico.trans (hsumm_q.sum_le_tsum S fun _ _ ↦ sq_nonneg _)
    calc rkhsSingVal H μ hmem m' ^ 2
        = (q : ℝ)⁻¹ * ((q : ℝ) * rkhsSingVal H μ hmem m' ^ 2) := by field_simp [hq_pos.ne']
      _ ≤ (q : ℝ)⁻¹ * ∑' k : {k : ℕ // q ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2 :=
          mul_le_mul_of_nonneg_left hq_mul (inv_nonneg.mpr hq_pos.le)
  have htail_m'_le_q : ∑' k : {k : ℕ // m' ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2 ≤
      ∑' k : {k : ℕ // q ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2 :=
    tsum_comp_le_tsum_of_inj hsumm_q (fun _ ↦ sq_nonneg _)
      (i := fun k : {k : ℕ // m' ≤ k} ↦ (⟨k.1, by omega⟩ : {k : ℕ // q ≤ k}))
      fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have htail_q_le_m : ∑' k : {k : ℕ // q ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2 ≤
      ∑' k : {k : ℕ // m ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2 :=
    tsum_comp_le_tsum_of_inj (hsumm.comp_injective Subtype.val_injective) (fun _ ↦ sq_nonneg _)
      (i := fun k : {k : ℕ // q ≤ k} ↦ (⟨k.1, by omega⟩ : {k : ℕ // m ≤ k}))
      fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have hmax_le : max (rkhsSingVal H μ hmem m' ^ 2)
      ((m' : ℝ)⁻¹ * ∑' k : {k : ℕ // m' ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2) ≤
      (q : ℝ)⁻¹ * ∑' k : {k : ℕ // q ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2 := by
    refine max_le hσm'_le ?_
    have hm'_le : (m' : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ :=
      inv_anti₀ hq_pos (by exact_mod_cast (show q ≤ m' by omega))
    exact mul_le_mul hm'_le htail_m'_le_q (tsum_nonneg fun _ ↦ sq_nonneg _)
      (inv_nonneg.mpr hq_pos.le)
  have h433 : (433 : ℝ) * (q : ℝ)⁻¹ = (m : ℝ)⁻¹ := by
    have hq_coe : (q : ℝ) = 433 * (m : ℝ) := by simp [q]
    rw [hq_coe]; field_simp [hm_pos.ne']
  calc 433 * max (rkhsSingVal H μ hmem m' ^ 2)
        ((m' : ℝ)⁻¹ * ∑' k : {k : ℕ // m' ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2)
      ≤ 433 * ((q : ℝ)⁻¹ * ∑' k : {k : ℕ // q ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2) := by gcongr
    _ = (m : ℝ)⁻¹ * ∑' k : {k : ℕ // q ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2 := by
          rw [← mul_assoc, h433]
    _ ≤ (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k}, rkhsSingVal H μ hmem k.1 ^ 2 := by gcongr

/-- **Main Theorem (`main.tex`, , L257--269).** There exists a universal
constant `c : ℕ` (`c = 43200 * 866`) such that for every separable complex RKHS `H` on a
nonempty domain `D` with finite kernel trace against `μ` and every `m ≥ 1`, the `(c * m)`-th
$L^2(\mu)$ sampling number of the unit ball `rkhsUnitBall H` satisfies
$g_{c m}(F) \le \sqrt{m^{-1} \sum_{k \ge m} d_k(F)^2}$. -/
theorem main_theorem :
    ∃ c : ℕ, 0 < c ∧
      ∀ {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
        {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [SeparableSpace H] [RKHS ℂ H D ℂ]
        {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ},
        rkhsFiniteTrace H μ →
        ∀ m : ℕ, 1 ≤ m →
          MeasureTheory.samplingNumberE ℂ μ (rkhsUnitBall H) (c * m) ≤
            ENNReal.ofReal (Real.sqrt ((m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
              (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
                (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2)) := by
  refine ⟨43200 * 866, by norm_num, ?_⟩
  intro D mD μ _ H _ _ _ _ _ hmem htrace m hm1
  let m' := 866 * m
  have hm'1 : 1 ≤ m' := by omega
  obtain ⟨n, x, φ, hn, _, hlocal⟩ := main_theorem_local (hmem := hmem) htrace hm'1
  have hncm : n ≤ 43200 * 866 * m := hn.trans_eq (by dsimp [m']; ring)
  let ψ : Fin n → Lp ℂ 2 μ := fun i ↦ rkhsToLpCLM H μ hmem (φ i)
  refine (MeasureTheory.samplingNumberE_antitone ℂ μ (rkhsUnitBall H) hncm).trans ?_
  refine (MeasureTheory.samplingNumberE_le_samplingErrorAtE ℂ μ (rkhsUnitBall H) x ψ).trans ?_
  rw [MeasureTheory.samplingErrorAtE_eq_iSup_edist (memLp_rkhsUnitBall hmem) x ψ]
  refine iSup_le fun f ↦ ?_
  obtain ⟨g, hg, hgf⟩ := (mem_rkhsUnitBall_iff).mp f.2
  have htoLp : (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1 = rkhsToLpCLM H μ hmem g :=
    Lp.ext ((memLp_rkhsUnitBall hmem f.1 f.2).coeFn_toLp.trans
      (hgf ▸ (hmem g).coeFn_toLp.symm))
  have happrox : MeasureTheory.samplingApprox x ψ f.1 =
      ∑ i : Fin n, g (x i) • rkhsToLpCLM H μ hmem (φ i) := by
    change ∑ i : Fin n, f.1 (x i) • ψ i = _
    simp only [ψ, ← hgf]
  rw [htoLp, happrox, Lp.edist_def]
  have hdist_eq :
      eLpNorm (⇑(rkhsToLpCLM H μ hmem g) - ⇑(∑ i : Fin n, g (x i) • rkhsToLpCLM H μ hmem (φ i)))
          2 μ =
        ENNReal.ofReal
          ‖rkhsToLpCLM H μ hmem g - ∑ i : Fin n, g (x i) • rkhsToLpCLM H μ hmem (φ i)‖ := by
    rw [← Lp.edist_def, edist_dist, dist_eq_norm]
  rw [hdist_eq]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  have hproj_le :
      ‖g - rkhsProj H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) m' g‖ ^ 2 ≤
        1 := by
    have h1 := (norm_sub_rkhsProj_le (hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace)
      m' g).trans hg
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (one_pow 2)
  calc ‖rkhsToLpCLM H μ hmem g - ∑ i : Fin n, g (x i) • rkhsToLpCLM H μ hmem (φ i)‖ ^ 2
      ≤ 433 * max ((Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
          (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) m').toReal ^ 2)
        ((m' : ℝ)⁻¹ * ∑' k : {k : ℕ // m' ≤ k},
          (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
            (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2) *
        ‖g - rkhsProj H μ hmem (isCompactOperator_of_rkhsFiniteTrace hmem htrace) m' g‖ ^ 2 :=
          hlocal g
    _ ≤ 433 * max ((Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
          (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) m').toReal ^ 2)
        ((m' : ℝ)⁻¹ * ∑' k : {k : ℕ // m' ≤ k},
          (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
            (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hproj_le
            (mul_nonneg (by positivity) (le_max_of_le_left (sq_nonneg _)))
    _ ≤ (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
        (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
          (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2 := by
          rw [mul_one]; exact tail_singVal_bound hmem htrace hm1

/-- Squared real-valued corollary of `main_theorem`:
$g_{c m}(F)^2 \le m^{-1} \sum_{k \ge m} d_k(F)^2$. -/
theorem main_theorem_sq :
    ∃ c : ℕ, 0 < c ∧
      ∀ {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [Nonempty D]
        {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [SeparableSpace H] [RKHS ℂ H D ℂ]
        {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ},
        rkhsFiniteTrace H μ →
        ∀ m : ℕ, 1 ≤ m →
          (MeasureTheory.samplingNumberE ℂ μ (rkhsUnitBall H) (c * m)).toReal ^ 2 ≤
            (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
              (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
                (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2 := by
  obtain ⟨c, hc, hmain⟩ := main_theorem
  refine ⟨c, hc, fun {D} {mD} {μ} _ {H} _ _ _ _ _ {hmem} htrace m hm1 ↦ ?_⟩
  let R := (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
    (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
      (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2
  have hR : 0 ≤ R := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (tsum_nonneg fun _ ↦ sq_nonneg _)
  have h1 : (MeasureTheory.samplingNumberE ℂ μ (rkhsUnitBall H) (c * m)).toReal ≤ Real.sqrt R := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmain (hmem := hmem) htrace m hm1)
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg R)] at hmono
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2).trans_eq (Real.sq_sqrt hR)

end MainResult

end Papers.arxiv_2204_12621
