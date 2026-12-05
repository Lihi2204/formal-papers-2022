module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "On the
   Kullback-Leibler divergence between pairwise isotropic Gaussian-Markov random fields",
   arXiv:2203.13164 (v1), https://arxiv.org/abs/2203.13164. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13164.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Maximum Pseudo-Likelihood Estimation for Pairwise Isotropic GMRFs

This module formalizes the differentiation, critical-point characterization, and global
optimality of the maximum pseudo-likelihood (MPL) estimator `β̂_MPL` for the inverse temperature
parameter `β` in both univariate and multivariate pairwise isotropic Gaussian-Markov random
fields (GMRFs), together with the sample-covariance patch reformulation and the precision-matrix
erratum analysis for the multivariate case.

## Main declarations

* `Papers.«arxiv-2203.13164».hasDerivAt_univariatePseudoLogLik`,
  `Papers.«arxiv-2203.13164».deriv_univariatePseudoLogLik_eq_zero_iff`,
  `Papers.«arxiv-2203.13164».univariatePseudoLogLik_le_univariateBetaMPL`: first-order
  differentiation, stationary-point equivalence (`\label{eq:BetaMPL}`), and global maximization
  of the univariate log pseudo-likelihood (`\label{eq:GMRF_PL}`).
* `Papers.«arxiv-2203.13164».univariateBetaMPL_eq_univariatePatchBetaMPL`: equivalence between
  the sample-sum ratio `\label{eq:BetaMPL}` and the patch sample-covariance entry-sum ratio
  `‖ρ‖₊ / ‖Σ⁻‖₊`.
* `Papers.«arxiv-2203.13164».hasDerivAt_multivariatePseudoLogLik`,
  `Papers.«arxiv-2203.13164».deriv_multivariatePseudoLogLik_eq_zero_iff`,
  `Papers.«arxiv-2203.13164».multivariatePseudoLogLik_le_multivariateBetaMPL`: differentiation,
  critical-point characterization, and global optimality of the precision-weighted multivariate
  MPL estimator `multivariateBetaMPL`.
* `Papers.«arxiv-2203.13164».multivariateBetaMPL_smul_one_eq_euclidean`,
  `Papers.«arxiv-2203.13164».multivariateBetaMPL_eq_zero_of_orthogonal`: recovery of the
  unweighted Euclidean formula (`\label{eq:MPL}`) when `Σ = c • I` and vanishing of `β̂_MPL`
  under `Σ⁻¹`-orthogonality.
* `Papers.«arxiv-2203.13164».erratum_multivariateBetaMPLEuclidean_counterexample`: explicit
  `2 × 2` positive-definite counterexample showing that the unweighted ratio in
  `\label{eq:MPL}` fails to maximize the multivariate log pseudo-likelihood when `Σ` is not
  isotropic.

## Source correspondence

* Section 2.2, Equations `\label{eq:GMRF_PL}` and `\label{eq:BetaMPL}` in
  `ecrc-template.tex` (`arXiv:2203.13164v1`):
  `hasDerivAt_univariatePseudoLogLik`, `deriv_univariatePseudoLogLik_eq_zero_iff`,
  `univariatePseudoLogLik_le_univariateBetaMPL`, `univariateBetaMPL_eq_univariatePatchBetaMPL`.
* Section 3.2, multivariate log pseudo-likelihood and MPL estimator:
  `hasDerivAt_multivariatePseudoLogLik`, `deriv_multivariatePseudoLogLik_eq_zero_iff`,
  `multivariatePseudoLogLik_le_multivariateBetaMPL`, `multivariateBetaMPL_smul_one_eq_euclidean`,
  `multivariateBetaMPL_eq_zero_of_orthogonal`,
  `erratum_multivariateBetaMPLEuclidean_counterexample`. See `README.md#formalization-notes` for
  discussion of the omitted precision matrix `Σ⁻¹` and sample-size normalization factor `n` in
  Section 3.2.
-/

public section

open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2203_13164

/-! ### Univariate Maximum Pseudo-Likelihood Estimation (Section 2.2) -/

section UnivariateMPL

private lemma univariatePseudoLogLik_eq_quadratic {V : Type*} {n : ℕ} (η : Finset V) (μ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (β : ℝ) (X : Fin n → V → ℝ) (i : V) :
    univariatePseudoLogLik η μ v β X i =
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (v : ℝ)) -
        (1 / (2 * (v : ℝ))) * ∑ m : Fin n, (X m i - μ) ^ 2) +
        (1 / (v : ℝ)) *
          ((∑ m : Fin n, (X m i - μ) * ∑ j ∈ η, (X m j - μ)) * β -
            ((∑ m : Fin n, (∑ j ∈ η, (X m j - μ)) ^ 2) / 2) * β ^ 2) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hsum :
      ∑ m : Fin n, (X m i - μ - β * ∑ j ∈ η, (X m j - μ)) ^ 2 =
        (∑ m : Fin n, (X m i - μ) ^ 2) -
          2 * β * ∑ m : Fin n, (X m i - μ) * ∑ j ∈ η, (X m j - μ) +
          β ^ 2 * ∑ m : Fin n, (∑ j ∈ η, (X m j - μ)) ^ 2 := by
    have hterm : ∀ m : Fin n,
        (X m i - μ - β * ∑ j ∈ η, (X m j - μ)) ^ 2 =
          (X m i - μ) ^ 2 - 2 * β * ((X m i - μ) * ∑ j ∈ η, (X m j - μ)) +
            β ^ 2 * (∑ j ∈ η, (X m j - μ)) ^ 2 := fun m ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [univariatePseudoLogLik_def, hsum]
  field_simp [hv']
  ring

private lemma hasDerivAt_quadratic_model (c a b β : ℝ) :
    HasDerivAt (fun t ↦ c + (a * t - (b / 2) * t ^ 2)) (a - β * b) β := by
  have h1 : HasDerivAt (fun t ↦ a * t) a β := by
    simpa using (hasDerivAt_id β).const_mul a
  have h2 : HasDerivAt (fun t ↦ (b / 2) * t ^ 2) (β * b) β := by
    convert ((hasDerivAt_pow 2 β).const_mul (b / 2)) using 1
    ring
  simpa using (h1.sub h2).const_add c

/-- Derivative with respect to `β` of the univariate GMRF log pseudo-likelihood function
(`\label{eq:GMRF_PL}`). -/
theorem hasDerivAt_univariatePseudoLogLik {V : Type*} {n : ℕ} (η : Finset V) (μ : ℝ)
    (v : ℝ≥0) (hv : v ≠ 0) (β : ℝ) (X : Fin n → V → ℝ) (i : V) :
    HasDerivAt (fun β ↦ univariatePseudoLogLik η μ v β X i)
      ((1 / (v : ℝ)) *
        (∑ m : Fin n, (X m i - μ) * ∑ j ∈ η, (X m j - μ) -
          β * ∑ m : Fin n, (∑ j ∈ η, (X m j - μ)) ^ 2)) β := by
  let c := -((n : ℝ) / 2) * Real.log (2 * Real.pi * (v : ℝ)) -
    (1 / (2 * (v : ℝ))) * ∑ m : Fin n, (X m i - μ) ^ 2
  let a := ∑ m : Fin n, (X m i - μ) * ∑ j ∈ η, (X m j - μ)
  let b := ∑ m : Fin n, (∑ j ∈ η, (X m j - μ)) ^ 2
  have hfun : (fun t ↦ univariatePseudoLogLik η μ v t X i) =
      fun t ↦ c + (1 / (v : ℝ)) * (a * t - (b / 2) * t ^ 2) :=
    funext fun t ↦ univariatePseudoLogLik_eq_quadratic η μ hv t X i
  rw [hfun]
  have hd := ((hasDerivAt_quadratic_model 0 a b β).const_mul (1 / (v : ℝ))).const_add c
  convert hd using 1
  simp

/-- First-order stationary-point equation (`\label{eq:BetaMPL}`): for positive variance `v ≠ 0`
and nonzero neighborhood sum of squares, the derivative of the univariate log pseudo-likelihood
vanishes if and only if `β = univariateBetaMPL η μ X i`. -/
theorem deriv_univariatePseudoLogLik_eq_zero_iff {V : Type*} {n : ℕ} (η : Finset V) (μ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (β : ℝ) (X : Fin n → V → ℝ) (i : V)
    (hden : ∑ m : Fin n, (∑ j ∈ η, (X m j - μ)) ^ 2 ≠ 0) :
    deriv (fun β ↦ univariatePseudoLogLik η μ v β X i) β = 0 ↔
      β = univariateBetaMPL η μ X i := by
  rw [(hasDerivAt_univariatePseudoLogLik η μ v hv β X i).deriv]
  have hv' : (1 / (v : ℝ)) ≠ 0 := one_div_ne_zero (NNReal.coe_ne_zero.mpr hv)
  rw [mul_eq_zero, or_iff_right hv', sub_eq_zero, univariateBetaMPL_def, eq_div_iff hden, eq_comm]

/-- Global optimality of `univariateBetaMPL`: for every `v ≠ 0` and every `β : ℝ`, the univariate
log pseudo-likelihood at `β` is bounded above by its value at `univariateBetaMPL η μ X i`. -/
theorem univariatePseudoLogLik_le_univariateBetaMPL {V : Type*} {n : ℕ} (η : Finset V) (μ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (β : ℝ) (X : Fin n → V → ℝ) (i : V) :
    univariatePseudoLogLik η μ v β X i ≤
      univariatePseudoLogLik η μ v (univariateBetaMPL η μ X i) X i := by
  set D := ∑ m : Fin n, (∑ j ∈ η, (X m j - μ)) ^ 2
  by_cases hD : D = 0
  · have hzero : ∀ m ∈ (Finset.univ : Finset (Fin n)), (∑ j ∈ η, (X m j - μ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg _).mp hD
    have hlin : ∀ m : Fin n, ∑ j ∈ η, (X m j - μ) = 0 :=
      fun m ↦ sq_eq_zero_iff.mp (hzero m (Finset.mem_univ m))
    simp [univariatePseudoLogLik_def, hlin]
  · have hDpos : 0 ≤ D := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
    have hvpos : 0 ≤ (1 / (2 * (v : ℝ))) := by positivity
    rw [univariatePseudoLogLik_eq_quadratic η μ hv β X i,
      univariatePseudoLogLik_eq_quadratic η μ hv (univariateBetaMPL η μ X i) X i,
      univariateBetaMPL_def, ← sub_nonneg]
    set N := ∑ m : Fin n, (X m i - μ) * ∑ j ∈ η, (X m j - μ)
    have hsq :
        (1 / (v : ℝ)) * (N * (N / D) - (D / 2) * (N / D) ^ 2) -
          (1 / (v : ℝ)) * (N * β - (D / 2) * β ^ 2) =
          (1 / (2 * (v : ℝ))) * D * (β - N / D) ^ 2 := by
      field_simp [hD]
      ring
    linarith [mul_nonneg (mul_nonneg hvpos hDpos) (sq_nonneg (β - N / D))]

/-- Patch sample-covariance reformulation of the univariate MPL estimator: for `n > 0` sample
patches around center site `c`, `univariateBetaMPL` equals the ratio `‖ρ‖₊ / ‖Σ⁻‖₊` computed
from `patchSampleCovariance μ P`. -/
theorem univariateBetaMPL_eq_univariatePatchBetaMPL {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 0 < n) (c : ι) (μ : ℝ) (P : Fin n → ι → ℝ)
    (hden : ∑ m : Fin n, (∑ j ∈ Finset.univ.erase c, (P m j - μ)) ^ 2 ≠ 0) :
    univariateBetaMPL (Finset.univ.erase c) μ P c =
      univariatePatchBetaMPL c (patchSampleCovariance μ P) := by
  have hn' : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hnum :
      vectorEntrySum (patchOffCenterRow c (patchSampleCovariance μ P)) =
        (1 / (n : ℝ)) *
          ∑ m : Fin n, (P m c - μ) * ∑ j ∈ Finset.univ.erase c, (P m j - μ) := by
    rw [vectorEntrySum_def]
    simp only [patchOffCenterRow_apply, patchSampleCovariance_apply]
    rw [Finset.sum_coe_sort (Finset.univ.erase c)
      (fun j ↦ (1 / (n : ℝ)) * ∑ m : Fin n, (P m c - μ) * (P m j - μ)), ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  have hden_eq :
      matrixEntrySum (patchDeletedSubmatrix c (patchSampleCovariance μ P)) =
        (1 / (n : ℝ)) *
          ∑ m : Fin n, (∑ j ∈ Finset.univ.erase c, (P m j - μ)) ^ 2 := by
    rw [matrixEntrySum_def]
    simp only [patchDeletedSubmatrix_apply, patchSampleCovariance_apply]
    have hinner : ∀ j : ↥(Finset.univ.erase c),
        (∑ k : ↥(Finset.univ.erase c),
          (1 / (n : ℝ)) * ∑ m : Fin n, (P m j.1 - μ) * (P m k.1 - μ)) =
          (1 / (n : ℝ)) * ∑ k ∈ Finset.univ.erase c,
            ∑ m : Fin n, (P m j.1 - μ) * (P m k - μ) := by
      intro j
      rw [Finset.sum_coe_sort (Finset.univ.erase c)
        (fun k ↦ (1 / (n : ℝ)) * ∑ m : Fin n, (P m j.1 - μ) * (P m k - μ)), ← Finset.mul_sum]
    simp_rw [hinner]
    rw [Finset.sum_coe_sort (Finset.univ.erase c)
      (fun j ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.univ.erase c,
        ∑ m : Fin n, (P m j - μ) * (P m k - μ)), ← Finset.mul_sum]
    congr 1
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ.erase c) (t := (Finset.univ : Finset (Fin n)))]
    rw [Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hden_patch : matrixEntrySum (patchDeletedSubmatrix c (patchSampleCovariance μ P)) ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero hn' hden
  rw [univariateBetaMPL_def, univariatePatchBetaMPL_def, div_eq_div_iff hden hden_patch,
    hnum, hden_eq]
  ring

end UnivariateMPL

/-! ### Multivariate Maximum Pseudo-Likelihood Estimation (Section 3.2) -/

section MultivariateMPL

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (A.toEuclideanLin y) = inner ℝ y (A.toEuclideanLin x) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin.eq_def,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hab : A b a = A a b := congrFun (congrFun hA a) b
  rw [hab]
  ring

private lemma quadForm_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u w : EuclideanSpace ℝ ι) (β : ℝ) :
    inner ℝ (u - β • w) (A.toEuclideanLin (u - β • w)) =
      inner ℝ u (A.toEuclideanLin u) - 2 * β * inner ℝ u (A.toEuclideanLin w) +
        β ^ 2 * inner ℝ w (A.toEuclideanLin w) := by
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    conj_trivial, inner_toEuclideanLin_symm hA w u]
  ring

private lemma multivariatePseudoLogLik_eq_quadratic {V : Type*} {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Finset V) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (β : ℝ) (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) :
    multivariatePseudoLogLik η μ S β X i =
      (-((n : ℝ) * (Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        ((n : ℝ) / 2) * Real.log S.det -
        (1 / 2) * ∑ m : Fin n, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m i - μ))) +
        ((∑ m : Fin n, ∑ j ∈ η, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m j - μ))) * β -
          ((∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η,
            inner ℝ (X m j - μ) (S⁻¹.toEuclideanLin (X m k - μ))) / 2) * β ^ 2) := by
  have hsum :
      ∑ m : Fin n,
        inner ℝ (X m i - μ - β • ∑ j ∈ η, (X m j - μ))
          (S⁻¹.toEuclideanLin (X m i - μ - β • ∑ j ∈ η, (X m j - μ))) =
        (∑ m : Fin n, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m i - μ))) -
          2 * β * ∑ m : Fin n, ∑ j ∈ η,
            inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m j - μ)) +
          β ^ 2 * ∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η,
            inner ℝ (X m j - μ) (S⁻¹.toEuclideanLin (X m k - μ)) := by
    have hterm : ∀ m : Fin n,
        inner ℝ (X m i - μ - β • ∑ j ∈ η, (X m j - μ))
          (S⁻¹.toEuclideanLin (X m i - μ - β • ∑ j ∈ η, (X m j - μ))) =
          inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m i - μ)) -
            2 * β * ∑ j ∈ η, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m j - μ)) +
            β ^ 2 * ∑ j ∈ η, ∑ k ∈ η,
              inner ℝ (X m j - μ) (S⁻¹.toEuclideanLin (X m k - μ)) := by
      intro m
      rw [quadForm_sub_smul hS.inv, map_sum, inner_sum, sum_inner]
      simp_rw [inner_sum]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [multivariatePseudoLogLik_def, hsum]
  ring

private lemma posDef_inner_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ ι) :
    0 ≤ inner ℝ v (A.toEuclideanLin v) := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
    have hpos := hA.re_dotProduct_pos hv'
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin.eq_def,
      Matrix.toLpLin_apply, dotProduct, mul_comm] using hpos.le

private lemma posDef_inner_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ ι) :
    inner ℝ v (A.toEuclideanLin v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  have hpos := hA.re_dotProduct_pos hv'
  have heq : inner ℝ v (A.toEuclideanLin v) = RCLike.re (star v.ofLp ⬝ᵥ A.mulVec v.ofLp) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin.eq_def,
      Matrix.toLpLin_apply, dotProduct, mul_comm]
  linarith

/-- Derivative with respect to `β` of the multivariate GMRF log pseudo-likelihood function for a
symmetric precision matrix `Σ⁻¹`. -/
theorem hasDerivAt_multivariatePseudoLogLik {V : Type*} {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Finset V) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (β : ℝ) (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) :
    HasDerivAt (fun β ↦ multivariatePseudoLogLik η μ S β X i)
      (∑ m : Fin n, ∑ j ∈ η, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m j - μ)) -
        β * ∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η,
          inner ℝ (X m j - μ) (S⁻¹.toEuclideanLin (X m k - μ))) β := by
  let c := -((n : ℝ) * (Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
    ((n : ℝ) / 2) * Real.log S.det -
    (1 / 2) * ∑ m : Fin n, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m i - μ))
  let a := ∑ m : Fin n, ∑ j ∈ η, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m j - μ))
  let b := ∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η,
    inner ℝ (X m j - μ) (S⁻¹.toEuclideanLin (X m k - μ))
  have hfun : (fun t ↦ multivariatePseudoLogLik η μ S t X i) =
      fun t ↦ c + (a * t - (b / 2) * t ^ 2) :=
    funext fun t ↦ multivariatePseudoLogLik_eq_quadratic η μ hS t X i
  rw [hfun]
  exact hasDerivAt_quadratic_model c a b β

/-- First-order stationary-point characterization for multivariate GMRFs: when `S` is symmetric
and the `S⁻¹`-weighted neighborhood quadratic form `D_S` is nonzero, the derivative of the log
pseudo-likelihood vanishes if and only if `β = multivariateBetaMPL η μ S X i`. -/
theorem deriv_multivariatePseudoLogLik_eq_zero_iff {V : Type*} {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Finset V) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (β : ℝ) (X : Fin n → V → EuclideanSpace ℝ ι) (i : V)
    (hden : ∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η,
      inner ℝ (X m j - μ) (S⁻¹.toEuclideanLin (X m k - μ)) ≠ 0) :
    deriv (fun β ↦ multivariatePseudoLogLik η μ S β X i) β = 0 ↔
      β = multivariateBetaMPL η μ S X i := by
  rw [(hasDerivAt_multivariatePseudoLogLik η μ hS β X i).deriv, sub_eq_zero,
    multivariateBetaMPL_def, eq_div_iff hden, eq_comm]

/-- Global optimality of the precision-weighted estimator `multivariateBetaMPL`: for any
positive-definite covariance matrix `S` and any `β : ℝ`, `multivariateBetaMPL η μ S X i`
maximizes `multivariatePseudoLogLik η μ S · X i`. -/
theorem multivariatePseudoLogLik_le_multivariateBetaMPL {V : Type*} {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (η : Finset V) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (β : ℝ) (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) :
    multivariatePseudoLogLik η μ S β X i ≤
      multivariatePseudoLogLik η μ S (multivariateBetaMPL η μ S X i) X i := by
  have hSymm : S.IsSymm := hS.isHermitian.eq
  have hSinv : S⁻¹.PosDef := hS.inv
  set D := ∑ m : Fin n, ∑ j ∈ η, ∑ k ∈ η,
    inner ℝ (X m j - μ) (S⁻¹.toEuclideanLin (X m k - μ))
  have hD_quad : D = ∑ m : Fin n,
      inner ℝ (∑ j ∈ η, (X m j - μ)) (S⁻¹.toEuclideanLin (∑ j ∈ η, (X m j - μ))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sum, sum_inner]
    simp_rw [inner_sum]
  by_cases hD : D = 0
  · rw [hD_quad] at hD
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      posDef_inner_nonneg hSinv (∑ j ∈ η, (X m j - μ))).mp hD
    have hlin : ∀ m : Fin n, ∑ j ∈ η, (X m j - μ) = 0 := fun m ↦
      (posDef_inner_eq_zero_iff hSinv _).mp (hzero m (Finset.mem_univ m))
    simp [multivariatePseudoLogLik_def, hlin]
  · have hDpos : 0 ≤ D := by
      rw [hD_quad]
      exact Finset.sum_nonneg fun m _ ↦ posDef_inner_nonneg hSinv _
    rw [multivariatePseudoLogLik_eq_quadratic η μ hSymm β X i,
      multivariatePseudoLogLik_eq_quadratic η μ hSymm (multivariateBetaMPL η μ S X i) X i,
      multivariateBetaMPL_def, ← sub_nonneg]
    set N := ∑ m : Fin n, ∑ j ∈ η, inner ℝ (X m i - μ) (S⁻¹.toEuclideanLin (X m j - μ))
    have hsq :
        (N * (N / D) - (D / 2) * (N / D) ^ 2) - (N * β - (D / 2) * β ^ 2) =
          (1 / 2) * D * (β - N / D) ^ 2 := by
      field_simp [hD]
      ring
    linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) hDpos)
      (sq_nonneg (β - N / D))]

/-- Scalar-covariance specialization: when `S = c • 1` with `c ≠ 0`, `multivariateBetaMPL`
reduces identically to the unweighted Euclidean ratio `multivariateBetaMPLEuclidean`
(`\label{eq:MPL}`). -/
theorem multivariateBetaMPL_smul_one_eq_euclidean {V : Type*} {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Finset V) (μ : EuclideanSpace ℝ ι) {c : ℝ} (hc : c ≠ 0)
    (X : Fin n → V → EuclideanSpace ℝ ι) (i : V) :
    multivariateBetaMPL η μ (c • (1 : Matrix ι ι ℝ)) X i =
      multivariateBetaMPLEuclidean η μ X i := by
  have hinv : (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hinner : ∀ x y : EuclideanSpace ℝ ι,
      inner ℝ x ((c • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin y) = c⁻¹ * inner ℝ x y := by
    intro x y
    rw [hinv, map_smul, Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right]
  rw [multivariateBetaMPL_def, multivariateBetaMPLEuclidean_def]
  simp_rw [hinner, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (inv_ne_zero hc)

/-- Vanishing under `Σ⁻¹`-orthogonality (Section 3.2, line 474): when `μ = 0` and the central
site vector `X m i` is `Σ⁻¹`-orthogonal to every neighbor `X m j` (`j ∈ η`), the multivariate
MPL estimator vanishes. -/
theorem multivariateBetaMPL_eq_zero_of_orthogonal {V : Type*} {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (η : Finset V) (S : Matrix ι ι ℝ)
    (X : Fin n → V → EuclideanSpace ℝ ι) (i : V)
    (horth : ∀ m : Fin n, ∀ j ∈ η, inner ℝ (X m i) (S⁻¹.toEuclideanLin (X m j)) = 0) :
    multivariateBetaMPL η 0 S X i = 0 := by
  rw [multivariateBetaMPL_def]
  have hnum : ∑ m : Fin n, ∑ j ∈ η, inner ℝ (X m i - 0) (S⁻¹.toEuclideanLin (X m j - 0)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    simpa only [sub_zero] using horth m j hj
  rw [hnum, zero_div]

/-- Erratum counterexample to Equation `\label{eq:MPL}` of Section 3.2: on `ℝ²` with positive
definite covariance `S = diag(1, 4)`, one sample `n = 1`, neighborhood `η = {1}`, `μ = 0`,
`X 0 0 = (1, 1)`, and `X 0 1 = (1, -2)`, the unweighted ratio `multivariateBetaMPLEuclidean`
evaluates to `-1 / 5`, whereas the true maximizer `multivariateBetaMPL` is `1 / 4`, the
derivative of the log pseudo-likelihood at `-1 / 5` is nonzero (`9 / 10`), and the log
pseudo-likelihood at `-1 / 5` is strictly smaller than at `1 / 4`. -/
theorem erratum_multivariateBetaMPLEuclidean_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let X : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ v ↦ if v = 0 then !₂[1, 1] else !₂[1, -2]
    S.PosDef ∧
      multivariateBetaMPLEuclidean {1} 0 X 0 = -1 / 5 ∧
      multivariateBetaMPL {1} 0 S X 0 = 1 / 4 ∧
      deriv (fun β ↦ multivariatePseudoLogLik {1} 0 S β X 0) (-1 / 5) ≠ 0 ∧
      multivariatePseudoLogLik {1} 0 S (-1 / 5) X 0 <
        multivariatePseudoLogLik {1} 0 S (1 / 4) X 0 := by
  intro S X
  have hSpos : S.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hSsymm : S.IsSymm := hSpos.isHermitian.eq
  have hSinv : S⁻¹ = Matrix.diagonal ![1, (1 / 4 : ℝ)] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Matrix.diagonal]
  have heuc : multivariateBetaMPLEuclidean {1} 0 X 0 = -1 / 5 := by
    simp [multivariateBetaMPLEuclidean_def, X, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hmpl : multivariateBetaMPL {1} 0 S X 0 = 1 / 4 := by
    simp [multivariateBetaMPL_def, X, hSinv, PiLp.inner_apply, Matrix.toEuclideanLin.eq_def,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hderiv : deriv (fun β ↦ multivariatePseudoLogLik {1} 0 S β X 0) (-1 / 5) ≠ 0 := by
    rw [(hasDerivAt_multivariatePseudoLogLik {1} 0 hSsymm (-1 / 5) X 0).deriv]
    simp [X, hSinv, PiLp.inner_apply, Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hlt : multivariatePseudoLogLik {1} 0 S (-1 / 5) X 0 <
      multivariatePseudoLogLik {1} 0 S (1 / 4) X 0 := by
    rw [multivariatePseudoLogLik_eq_quadratic {1} 0 hSsymm (-1 / 5) X 0,
      multivariatePseudoLogLik_eq_quadratic {1} 0 hSsymm (1 / 4) X 0]
    simp [X, hSinv, PiLp.inner_apply, Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨hSpos, heuc, hmpl, hderiv, hlt⟩

end MultivariateMPL

end Papers.arxiv_2203_13164
