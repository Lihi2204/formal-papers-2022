module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2208_10443.PotentialAlgorithm

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Bivariate Monomial Expansion and 2-D Vandermonde Collocation Stability

Formalization of Section 3 (`\label{sec:mono}`, lines 507–686) and a Section 4.2
(`\label{sec:neareval}`, lines 834–869) affine bounding-disk rescaling witness
from `test225.tex` (`arXiv:2208.10443v4`) in
`namespace Papers.arxiv_2208_10443`.

## Main declarations and source correspondence
- **Unscaled 2-D system**: `bidegreeEquiv`, `bivariateMonomialPoly`, `mvPolyBivariateCoeffs`,
  `bivariateVandermonde`, `bivariateNodalSample`.
- **Scaled/shifted system (`\label{for:vand2d}`, lines 513–546)**: `scaledBivariateMonomialPoly`,
  `scaledBivariateVandermonde`, `scaledBivariateNodalSample`.
- **Collinear non-uniqueness, invertibility & bounding box (lines 546–556, 672–680,
  Fig. `fig:cond:1`)**: `exists_distinct_nodes_nonunique_bivariate_interp`,
  `isUnit_scaledBivariateVandermonde_of_surjective`,
  `isUnit_scaledBivariateVandermonde_of_exists_interp`,
  `norm_scaledBivariateVandermonde_apply_le_one`, `l2_opNorm_scaledBivariateVandermonde_le`,
  `localBoxCoords`, `orthonormal_fin_two_of_inner`, `localBoxCoords_isometry`,
  `localBoxCoords_repr`, `norm_rotated_boundingBox_vandermonde_le_one`.
- **Lagrange & Lebesgue (lines 553–556, 653)**: `bivariateLagrangeBasis`,
  `bivariateLagrangeBasis_kronecker`, `bivariateLagrangeBasis_repro`, `bivariateLebesgueFun`,
  `bivariateLebesgueConst`.
- **Theorem 3.1 (`\label{thm:mono_err}`, `\label{for:mm0}`–`\label{for:priori1}`,
  lines 615–654)**: `isUnit_scaledBivariateVandermonde_iff`,
  `isUnit_add_of_two_mul_norm_mul_inv_le_one`, `existsUnique_perturbed_vandermonde_sol`,
  `theorem_mono_err_norm_bounds`, `theorem_mono_err_pointwise`, `theorem_mono_err_ennreal`,
  `theorem_mono_err`, `theorem_mono_err_of_le_inv`, `theorem_mono_err_witness`.
- **Section 4.2 affine bounding-disk rescaling
  witness**: `planarNewtonianPotential_eq_rescaled_boundary_flux_witness`.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10443
open Filter Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Polynomial Topology

/-! ### 1. Unscaled Bivariate Monomial Basis and 2-D Vandermonde System -/

section BivariateVandermonde

/-- Equivalence enumerating `bidegreesLE N` by `Fin (bivariateMonomialCount N)`. -/
noncomputable def bidegreeEquiv (N : ℕ) : Fin (bivariateMonomialCount N) ≃ bidegreesLE N :=
  ((bidegreesLE N).equivFin.trans
    (Equiv.cast (by rw [card_bidegreesLE_eq_bivariateMonomialCount]))).symm

/-- Definitional expansion of `bidegreeEquiv`. -/
theorem bidegreeEquiv_def (N : ℕ) : bidegreeEquiv N = ((bidegreesLE N).equivFin.trans
    (Equiv.cast (by rw [card_bidegreesLE_eq_bivariateMonomialCount]))).symm := rfl

/-- Bivariate polynomial $\sum_k a_k X_0^{m_k} X_1^{n_k} \in \mathbb{R}[X_0, X_1]$. -/
noncomputable def bivariateMonomialPoly {N : ℕ}
    (a : EuclideanSpace ℝ (Fin (bivariateMonomialCount N))) : MvPolynomial (Fin 2) ℝ :=
  ∑ k : Fin (bivariateMonomialCount N), MvPolynomial.C (a k) *
    (MvPolynomial.X 0 ^ (bidegreeEquiv N k).1.1 * MvPolynomial.X 1 ^ (bidegreeEquiv N k).1.2)

/-- Definitional expansion of `bivariateMonomialPoly`. -/
theorem bivariateMonomialPoly_def {N : ℕ}
    (a : EuclideanSpace ℝ (Fin (bivariateMonomialCount N))) :
    bivariateMonomialPoly a = ∑ k : Fin (bivariateMonomialCount N), MvPolynomial.C (a k) *
      (MvPolynomial.X 0 ^ (bidegreeEquiv N k).1.1 *
        MvPolynomial.X 1 ^ (bidegreeEquiv N k).1.2) := rfl

/-- Pointwise evaluation of `bivariateMonomialPoly a` at `x : Fin 2 → ℝ`. -/
@[simp, grind =]
theorem eval_bivariateMonomialPoly {N : ℕ}
    (a : EuclideanSpace ℝ (Fin (bivariateMonomialCount N))) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (bivariateMonomialPoly a) = ∑ k : Fin (bivariateMonomialCount N),
      a k * (x 0 ^ (bidegreeEquiv N k).1.1 * x 1 ^ (bidegreeEquiv N k).1.2) := by
  simp [bivariateMonomialPoly_def]

private lemma fin2_exponent_eq (s : Fin 2 →₀ ℕ) :
    s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by ext i; fin_cases i <;> simp

private lemma single_add_single_inj : Function.Injective
    (fun mn : ℕ × ℕ ↦ Finsupp.single (0 : Fin 2) mn.1 + Finsupp.single 1 mn.2) := by
  intro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  have h0 := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 0) h
  have h1 := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 1) h
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero, zero_add] at h0 h1
  exact Prod.ext h0 h1

/-- Monomial coefficient extraction for `bivariateMonomialPoly a`. -/
@[simp, grind =]
theorem coeff_bivariateMonomialPoly {N : ℕ}
    (a : EuclideanSpace ℝ (Fin (bivariateMonomialCount N))) (s : Fin 2 →₀ ℕ) :
    (bivariateMonomialPoly a).coeff s = if hs : (s 0, s 1) ∈ bidegreesLE N then
      a ((bidegreeEquiv N).symm ⟨(s 0, s 1), hs⟩) else 0 := by
  rw [bivariateMonomialPoly_def, MvPolynomial.coeff_sum]
  have hterm : ∀ k : Fin (bivariateMonomialCount N), (MvPolynomial.C (a k) *
      (MvPolynomial.X (0 : Fin 2) ^ (bidegreeEquiv N k).1.1 *
        MvPolynomial.X 1 ^ (bidegreeEquiv N k).1.2)).coeff s =
      if (Finsupp.single (0 : Fin 2) (bidegreeEquiv N k).1.1 +
          Finsupp.single 1 (bidegreeEquiv N k).1.2 = s) then a k else 0 := fun k ↦ by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  split_ifs with hs
  · rw [Finset.sum_eq_single ((bidegreeEquiv N).symm ⟨(s 0, s 1), hs⟩)]
    · have hback : (bidegreeEquiv N ((bidegreeEquiv N).symm ⟨(s 0, s 1), hs⟩)).1 = (s 0, s 1) :=
        congrArg Subtype.val ((bidegreeEquiv N).apply_symm_apply ⟨(s 0, s 1), hs⟩)
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd (by simpa [hback] using (fin2_exponent_eq s).symm)
        hne]
    · intro k _ hk; refine ite_eq_right_iff.mpr fun heq ↦ ?_
      have hpair : (bidegreeEquiv N k).1 = (s 0, s 1) :=
        single_add_single_inj (heq.trans (fin2_exponent_eq s))
      exact absurd ((bidegreeEquiv N).eq_symm_apply.mpr (Subtype.ext hpair)) hk
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    have hpair : (bidegreeEquiv N k).1 = (s 0, s 1) :=
      single_add_single_inj (heq.trans (fin2_exponent_eq s))
    exact absurd (hpair ▸ (bidegreeEquiv N k).2) hs

/-- The total degree of `bivariateMonomialPoly a` is at most `N`. -/
theorem totalDegree_bivariateMonomialPoly_le {N : ℕ}
    (a : EuclideanSpace ℝ (Fin (bivariateMonomialCount N))) :
    (bivariateMonomialPoly a).totalDegree ≤ N := by
  rw [bivariateMonomialPoly_def]; refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦ ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hk := (bidegreeEquiv N k).2; rw [mem_bidegreesLE_iff] at hk
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hk

/-- Euclidean bivariate monomial coefficient vector of `p` up to total degree `N`. -/
noncomputable def mvPolyBivariateCoeffs (N : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin (bivariateMonomialCount N)) :=
  WithLp.toLp 2 (fun k ↦ p.coeff
    (Finsupp.single 0 (bidegreeEquiv N k).1.1 + Finsupp.single 1 (bidegreeEquiv N k).1.2))

/-- Definitional expansion of `mvPolyBivariateCoeffs`. -/
theorem mvPolyBivariateCoeffs_def (N : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    mvPolyBivariateCoeffs N p = WithLp.toLp 2 (fun k ↦ p.coeff
      (Finsupp.single 0 (bidegreeEquiv N k).1.1 +
        Finsupp.single 1 (bidegreeEquiv N k).1.2)) := rfl

@[simp, grind =]
theorem mvPolyBivariateCoeffs_apply (N : ℕ) (p : MvPolynomial (Fin 2) ℝ)
    (k : Fin (bivariateMonomialCount N)) : mvPolyBivariateCoeffs N p k = p.coeff
      (Finsupp.single 0 (bidegreeEquiv N k).1.1 + Finsupp.single 1 (bidegreeEquiv N k).1.2) := rfl

/-- Right-inverse identity for `mvPolyBivariateCoeffs`. -/
theorem bivariateMonomialPoly_mvPolyBivariateCoeffs {N : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.totalDegree ≤ N) : bivariateMonomialPoly (mvPolyBivariateCoeffs N p) = p := by
  ext s; rw [coeff_bivariateMonomialPoly]
  split_ifs with hs
  · rw [mvPolyBivariateCoeffs_apply]
    have hback : (bidegreeEquiv N ((bidegreeEquiv N).symm ⟨(s 0, s 1), hs⟩)).1 = (s 0, s 1) :=
      congrArg Subtype.val ((bidegreeEquiv N).apply_symm_apply ⟨(s 0, s 1), hs⟩)
    rw [hback, ← fin2_exponent_eq s]
  · symm; refine MvPolynomial.notMem_support_iff.mp fun hsup ↦ hs ?_
    rw [mem_bidegreesLE_iff]; have hle := MvPolynomial.le_totalDegree hsup
    have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by simp [Finsupp.sum_fintype, Fin.sum_univ_two]
    omega

/-- The `M × bivariateMonomialCount N` 2-D Vandermonde matrix at planar nodes `x`. -/
noncomputable def bivariateVandermonde {M : ℕ} (N : ℕ)
    (x : Fin M → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin M) (Fin (bivariateMonomialCount N)) ℝ :=
  Matrix.of fun j k ↦ (x j 0) ^ (bidegreeEquiv N k).1.1 * (x j 1) ^ (bidegreeEquiv N k).1.2

/-- Definitional expansion of `bivariateVandermonde`. -/
theorem bivariateVandermonde_def {M : ℕ} (N : ℕ) (x : Fin M → EuclideanSpace ℝ (Fin 2)) :
    bivariateVandermonde N x = Matrix.of fun j k ↦
      (x j 0) ^ (bidegreeEquiv N k).1.1 * (x j 1) ^ (bidegreeEquiv N k).1.2 := rfl

@[simp, grind =]
theorem bivariateVandermonde_apply {M : ℕ} (N : ℕ) (x : Fin M → EuclideanSpace ℝ (Fin 2))
    (j : Fin M) (k : Fin (bivariateMonomialCount N)) : bivariateVandermonde N x j k =
      (x j 0) ^ (bidegreeEquiv N k).1.1 * (x j 1) ^ (bidegreeEquiv N k).1.2 := rfl

/-- **2-D Vandermonde matrix-vector evaluation identity.** -/
@[simp, grind =]
theorem bivariateVandermonde_toEuclideanLin_apply {M : ℕ} (N : ℕ)
    (x : Fin M → EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin (bivariateMonomialCount N))) (j : Fin M) :
    (bivariateVandermonde N x).toEuclideanLin a j =
      evalMvPolyE (bivariateMonomialPoly a) (x j) := by
  rw [evalMvPolyE_def, eval_bivariateMonomialPoly, toEuclideanLin, toLpLin_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [bivariateVandermonde_apply, mul_comm]

/-- The Euclidean nodal sample vector `(F(x_0), ..., F(x_{M-1}))` at nodes `x`. -/
noncomputable def bivariateNodalSample {M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun j ↦ F (x j))

/-- Definitional expansion of `bivariateNodalSample`. -/
theorem bivariateNodalSample_def {M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    bivariateNodalSample x F = WithLp.toLp 2 (fun j ↦ F (x j)) := rfl

@[simp, grind =]
theorem bivariateNodalSample_apply {M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin M) : bivariateNodalSample x F j = F (x j) := rfl

/-- Exact 2-D Vandermonde collocation identity for a degree-`≤ N` interpolant `P_N`. -/
theorem bivariateVandermonde_toEuclideanLin_mvPolyBivariateCoeffs {M N : ℕ}
    (x : Fin M → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    {P_N : MvPolynomial (Fin 2) ℝ} (hP_deg : P_N.totalDegree ≤ N)
    (hP_interp : ∀ j : Fin M, evalMvPolyE P_N (x j) = F (x j)) :
    (bivariateVandermonde N x).toEuclideanLin (mvPolyBivariateCoeffs N P_N) =
      bivariateNodalSample x F := by
  ext j; rw [bivariateVandermonde_toEuclideanLin_apply,
    bivariateMonomialPoly_mvPolyBivariateCoeffs hP_deg, hP_interp j, bivariateNodalSample_apply]

end BivariateVandermonde

/-! ### 2. Scaled/Shifted 2-D Monomial Basis and Vandermonde System -/

section ScaledBivariateVandermonde

/-- Scaled/shifted polynomial $\sum_k a_k ((X_0 - c)/s)^{m_k} ((X_1 - d)/t)^{n_k}$. -/
noncomputable def scaledBivariateMonomialPoly {𝕜 : Type*} [RCLike 𝕜] (c d s t : ℝ) {N : ℕ}
    (a : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))) : MvPolynomial (Fin 2) 𝕜 :=
  ∑ k : Fin (bivariateMonomialCount N), MvPolynomial.C (a k) *
    (((MvPolynomial.X 0 - MvPolynomial.C (c : 𝕜)) * MvPolynomial.C ((s⁻¹ : ℝ) : 𝕜)) ^
        (bidegreeEquiv N k).1.1 *
      ((MvPolynomial.X 1 - MvPolynomial.C (d : 𝕜)) * MvPolynomial.C ((t⁻¹ : ℝ) : 𝕜)) ^
        (bidegreeEquiv N k).1.2)

/-- Definitional expansion of `scaledBivariateMonomialPoly`. -/
theorem scaledBivariateMonomialPoly_def {𝕜 : Type*} [RCLike 𝕜] (c d s t : ℝ) {N : ℕ}
    (a : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))) :
    scaledBivariateMonomialPoly c d s t a =
      ∑ k : Fin (bivariateMonomialCount N), MvPolynomial.C (a k) *
        (((MvPolynomial.X 0 - MvPolynomial.C (c : 𝕜)) * MvPolynomial.C ((s⁻¹ : ℝ) : 𝕜)) ^
            (bidegreeEquiv N k).1.1 *
          ((MvPolynomial.X 1 - MvPolynomial.C (d : 𝕜)) * MvPolynomial.C ((t⁻¹ : ℝ) : 𝕜)) ^
            (bidegreeEquiv N k).1.2) := rfl

private lemma ofReal_sub_mul_inv_eq_div {𝕜 : Type*} [RCLike 𝕜] (u c s : ℝ) :
    ((u : 𝕜) - (c : 𝕜)) * ((s⁻¹ : ℝ) : 𝕜) = (((u - c) / s : ℝ) : 𝕜) := by
  rw [← RCLike.ofReal_sub, ← RCLike.ofReal_mul, div_eq_mul_inv]

/-- Pointwise evaluation of `scaledBivariateMonomialPoly c d s t a`. -/
theorem eval_scaledBivariateMonomialPoly {𝕜 : Type*} [RCLike 𝕜] (c d s t : ℝ) {N : ℕ}
    (a : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))) (x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (fun i : Fin 2 ↦ (x i : 𝕜)) (scaledBivariateMonomialPoly c d s t a) =
      ∑ k : Fin (bivariateMonomialCount N), a k * ((((x 0 - c) / s : ℝ) : 𝕜) ^
        (bidegreeEquiv N k).1.1 * (((x 1 - d) / t : ℝ) : 𝕜) ^ (bidegreeEquiv N k).1.2) := by
  rw [scaledBivariateMonomialPoly_def, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    ofReal_sub_mul_inv_eq_div]

/-- The total degree of `scaledBivariateMonomialPoly c d s t a` is at most `N`. -/
theorem totalDegree_scaledBivariateMonomialPoly_le {𝕜 : Type*} [RCLike 𝕜] (c d s t : ℝ) {N : ℕ}
    (a : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))) :
    (scaledBivariateMonomialPoly c d s t a).totalDegree ≤ N := by
  rw [scaledBivariateMonomialPoly_def]; refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦ ?_
  have hlin : ∀ (i : Fin 2) (u v : ℝ) (e : ℕ),
      (((MvPolynomial.X i - MvPolynomial.C (u : 𝕜)) * MvPolynomial.C ((v⁻¹ : ℝ) : 𝕜)) ^
        e).totalDegree ≤ e := fun i u v e ↦ by
    have h1 : ((MvPolynomial.X i - MvPolynomial.C (u : 𝕜)) *
        MvPolynomial.C ((v⁻¹ : ℝ) : 𝕜)).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, add_zero]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
        (MvPolynomial.totalDegree_X (R := 𝕜) i).le ((MvPolynomial.totalDegree_C _).trans_le
          zero_le_one))
    exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left e h1).trans_eq (mul_one e))
  have hk := (bidegreeEquiv N k).2; rw [mem_bidegreesLE_iff] at hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    ((add_le_add (hlin 0 c s _) (hlin 1 d t _)).trans hk)

/-- The scaled/shifted `M × bivariateMonomialCount N` Vandermonde matrix. -/
noncomputable def scaledBivariateVandermonde {𝕜 : Type*} [RCLike 𝕜] (c d s t : ℝ) {M : ℕ}
    (N : ℕ) (x : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin M) (Fin (bivariateMonomialCount N)) 𝕜 :=
  Matrix.of fun j k ↦ (((x j 0 - c) / s : ℝ) : 𝕜) ^ (bidegreeEquiv N k).1.1 *
    (((x j 1 - d) / t : ℝ) : 𝕜) ^ (bidegreeEquiv N k).1.2

/-- Definitional expansion of `scaledBivariateVandermonde`. -/
theorem scaledBivariateVandermonde_def {𝕜 : Type*} [RCLike 𝕜] (c d s t : ℝ) {M : ℕ} (N : ℕ)
    (x : Fin M → EuclideanSpace ℝ (Fin 2)) : scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x =
      Matrix.of fun j k ↦ (((x j 0 - c) / s : ℝ) : 𝕜) ^ (bidegreeEquiv N k).1.1 *
        (((x j 1 - d) / t : ℝ) : 𝕜) ^ (bidegreeEquiv N k).1.2 := rfl

@[simp, grind =]
theorem scaledBivariateVandermonde_apply {𝕜 : Type*} [RCLike 𝕜] (c d s t : ℝ) {M : ℕ} (N : ℕ)
    (x : Fin M → EuclideanSpace ℝ (Fin 2)) (j : Fin M) (k : Fin (bivariateMonomialCount N)) :
    scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x j k =
      (((x j 0 - c) / s : ℝ) : 𝕜) ^ (bidegreeEquiv N k).1.1 *
        (((x j 1 - d) / t : ℝ) : 𝕜) ^ (bidegreeEquiv N k).1.2 := rfl

/-- Applying `(scaledBivariateVandermonde c d s t N x).toEuclideanLin` to `a` evaluates
`scaledBivariateMonomialPoly c d s t a` at `x j`. -/
@[simp, grind =]
theorem scaledBivariateVandermonde_toEuclideanLin_apply {𝕜 : Type*} [RCLike 𝕜] (c d s t : ℝ)
    {M : ℕ} (N : ℕ) (x : Fin M → EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))) (j : Fin M) :
    (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x).toEuclideanLin a j =
      MvPolynomial.eval (fun i : Fin 2 ↦ (x j i : 𝕜))
        (scaledBivariateMonomialPoly c d s t a) := by
  rw [eval_scaledBivariateMonomialPoly, toEuclideanLin, toLpLin_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [scaledBivariateVandermonde_apply, mul_comm]

/-- The Euclidean nodal sample vector `(F(x_0), ..., F(x_{M-1}))` of `F` at nodes `x`. -/
noncomputable def scaledBivariateNodalSample {𝕜 : Type*} {M : ℕ}
    (x : Fin M → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → 𝕜) :
    EuclideanSpace 𝕜 (Fin M) := WithLp.toLp 2 (fun j ↦ F (x j))

/-- Definitional expansion of `scaledBivariateNodalSample`. -/
theorem scaledBivariateNodalSample_def {𝕜 : Type*} {M : ℕ}
    (x : Fin M → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → 𝕜) :
    scaledBivariateNodalSample x F = WithLp.toLp 2 (fun j ↦ F (x j)) := rfl

@[simp, grind =]
theorem scaledBivariateNodalSample_apply {𝕜 : Type*} {M : ℕ}
    (x : Fin M → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 2) → 𝕜) (j : Fin M) :
    scaledBivariateNodalSample x F j = F (x j) := rfl

end ScaledBivariateVandermonde

/-! ### 3. Non-Uniqueness on Distinct Collinear Nodes and Bounding-Box Entry Bounds -/

section NonUniquenessAndBoundingBox

/-- Non-uniqueness of 2-D interpolation on distinct collinear nodes (`test225.tex:546–549`). -/
theorem exists_distinct_nodes_nonunique_bivariate_interp :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[2, 0]]
    Function.Injective x ∧ (scaledBivariateVandermonde (𝕜 := ℝ) 0 0 1 1 1 x).det = 0 ∧
      ∃ p₁ p₂ : MvPolynomial (Fin 2) ℝ, p₁ ≠ p₂ ∧ p₁.totalDegree ≤ 1 ∧ p₂.totalDegree ≤ 1 ∧
        ∀ j : Fin 3, MvPolynomial.eval (x j) p₁ = MvPolynomial.eval (x j) p₂ := by
  intro x
  have hinj : Function.Injective x := fun i j hij ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 ⊢
  have hdet : (scaledBivariateVandermonde (𝕜 := ℝ) 0 0 1 1 1 x).det = 0 := by
    have hmem : (0, 1) ∈ bidegreesLE 1 := by rw [mem_bidegreesLE_iff]; norm_num
    refine Matrix.det_eq_zero_of_column_eq_zero ((bidegreeEquiv 1).symm ⟨(0, 1), hmem⟩) fun j ↦ ?_
    have hback : (bidegreeEquiv 1 ((bidegreeEquiv 1).symm ⟨(0, 1), hmem⟩)).1 = (0, 1) :=
      congrArg Subtype.val ((bidegreeEquiv 1).apply_symm_apply ⟨(0, 1), hmem⟩)
    have hx1 : x j 1 = 0 := by fin_cases j <;> simp [x]
    rw [scaledBivariateVandermonde_apply, hback]; simp [hx1]
  refine ⟨hinj, hdet, 0, MvPolynomial.X 1, (MvPolynomial.X_ne_zero (1 : Fin 2)).symm, by simp,
    (MvPolynomial.totalDegree_X (R := ℝ) 1).le, fun j ↦ ?_⟩
  have hx1 : x j 1 = 0 := by fin_cases j <;> simp [x]
  simp [hx1]

/-- Entrywise bound (`test225.tex:672–680`) over the minimum bounding box. -/
theorem norm_scaledBivariateVandermonde_apply_le_one {𝕜 : Type*} [RCLike 𝕜]
    {c d s t : ℝ} {M : ℕ} (N : ℕ) {x : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hs : s ≠ 0) (ht : t ≠ 0) {j : Fin M}
    (hx0 : |x j 0 - c| ≤ |s|) (hx1 : |x j 1 - d| ≤ |t|)
    (k : Fin (bivariateMonomialCount N)) :
    ‖scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x j k‖ ≤ 1 := by
  rw [scaledBivariateVandermonde_apply, norm_mul, norm_pow, norm_pow, RCLike.norm_ofReal,
    RCLike.norm_ofReal]
  have hp0 : |(x j 0 - c) / s| ^ (bidegreeEquiv N k).1.1 ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (by rw [abs_div]; exact (div_le_one (abs_pos.mpr hs)).mpr hx0)
  have hp1 : |(x j 1 - d) / t| ^ (bidegreeEquiv N k).1.2 ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (by rw [abs_div]; exact (div_le_one (abs_pos.mpr ht)).mpr hx1)
  simpa using mul_le_mul hp0 hp1 (pow_nonneg (abs_nonneg _) _) zero_le_one

/-- Spectral (`ℓ²` operator) norm bound (`test225.tex:672–680`) over the minimum bounding box. -/
theorem l2_opNorm_scaledBivariateVandermonde_le {𝕜 : Type*} [RCLike 𝕜]
    {c d s t : ℝ} {M : ℕ} (N : ℕ) {x : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hs : s ≠ 0) (ht : t ≠ 0)
    (hx0 : ∀ j : Fin M, |x j 0 - c| ≤ |s|) (hx1 : ∀ j : Fin M, |x j 1 - d| ≤ |t|) :
    ‖scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x‖ ≤
      Real.sqrt (M : ℝ) * Real.sqrt (bivariateMonomialCount N : ℝ) := by
  let V := scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x; rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hrow : ∀ j : Fin M,
      ‖V.toEuclideanLin v j‖ ^ 2 ≤ (bivariateMonomialCount N : ℝ) * ‖v‖ ^ 2 := fun j ↦ by
    have htri : ‖V.toEuclideanLin v j‖ ≤ ∑ k : Fin (bivariateMonomialCount N), ‖v k‖ := by
      rw [toEuclideanLin, toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).trans_le
        (mul_le_of_le_one_left (norm_nonneg _)
          (norm_scaledBivariateVandermonde_apply_le_one N hs ht (hx0 j) (hx1 j) k)))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin (bivariateMonomialCount N))) (fun _ ↦ (1 : ℝ)) fun k ↦ ‖v k‖
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← EuclideanSpace.norm_sq_eq] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hsum : ‖V.toEuclideanLin v‖ ^ 2 ≤ (M : ℝ) * ((bivariateMonomialCount N : ℝ) * ‖v‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun j _ ↦ hrow j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  refine hsum.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- Invertibility of `scaledBivariateVandermonde` from surjectivity of `toEuclideanLin`
(`test225.tex:553–556`). -/
theorem isUnit_scaledBivariateVandermonde_of_surjective {𝕜 : Type*} [RCLike 𝕜]
    {c d s t : ℝ} {N : ℕ} {x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)}
    (hsurj : Function.Surjective
      (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x).toEuclideanLin) :
    IsUnit (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x) := by
  let V := scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x
  have hex : ∀ k : Fin (bivariateMonomialCount N),
      ∃ col : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N)), V.toEuclideanLin col =
        WithLp.toLp 2 (fun j : Fin (bivariateMonomialCount N) ↦
          if j = k then (1 : 𝕜) else 0) :=
    fun k ↦ hsurj _
  choose col hcol using hex
  let B : Matrix (Fin (bivariateMonomialCount N)) (Fin (bivariateMonomialCount N)) 𝕜 :=
    Matrix.of fun l k ↦ col k l
  have hVB : V * B = 1 := by
    ext j k
    have hj := congrArg (fun v : EuclideanSpace 𝕜 _ ↦ v j) (hcol k)
    rw [toEuclideanLin, toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct] at hj
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [B] using hj
  exact (Matrix.isUnit_iff_isUnit_det V).mpr
    (IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hVB, Matrix.det_one]))

/-- Invertibility of `scaledBivariateVandermonde` when every nodal value vector `f` is
attained by a `scaledBivariateMonomialPoly` (`test225.tex:553–556`). -/
theorem isUnit_scaledBivariateVandermonde_of_exists_interp {𝕜 : Type*} [RCLike 𝕜]
    {c d s t : ℝ} {N : ℕ} {x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)}
    (hinterp : ∀ f : Fin (bivariateMonomialCount N) → 𝕜,
      ∃ a : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N)),
        ∀ j : Fin (bivariateMonomialCount N),
          MvPolynomial.eval (fun i : Fin 2 ↦ (x j i : 𝕜))
            (scaledBivariateMonomialPoly c d s t a) = f j) :
    IsUnit (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x) := by
  refine isUnit_scaledBivariateVandermonde_of_surjective fun f ↦ ?_
  obtain ⟨a, ha⟩ := hinterp fun j ↦ f j
  refine ⟨a, ?_⟩
  ext j
  rw [scaledBivariateVandermonde_toEuclideanLin_apply]
  exact ha j

/-- Local coordinate system centered at `m` along axes `e₀`, `e₁`
(`test225.tex:672–680`, Fig. `fig:cond:1`). -/
noncomputable def localBoxCoords (m e₀ e₁ p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[⟪p - m, e₀⟫_ℝ, ⟪p - m, e₁⟫_ℝ]

/-- Definitional expansion of `localBoxCoords`. -/
theorem localBoxCoords_def (m e₀ e₁ p : EuclideanSpace ℝ (Fin 2)) :
    localBoxCoords m e₀ e₁ p = !₂[⟪p - m, e₀⟫_ℝ, ⟪p - m, e₁⟫_ℝ] := rfl

@[simp, grind =]
theorem localBoxCoords_apply_zero (m e₀ e₁ p : EuclideanSpace ℝ (Fin 2)) :
    localBoxCoords m e₀ e₁ p 0 = ⟪p - m, e₀⟫_ℝ := rfl

@[simp, grind =]
theorem localBoxCoords_apply_one (m e₀ e₁ p : EuclideanSpace ℝ (Fin 2)) :
    localBoxCoords m e₀ e₁ p 1 = ⟪p - m, e₁⟫_ℝ := rfl

/-- Orthonormality of `![e₀, e₁]` in `EuclideanSpace ℝ (Fin 2)` from unit norms and
orthogonality. -/
theorem orthonormal_fin_two_of_inner {e₀ e₁ : EuclideanSpace ℝ (Fin 2)}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℝ = 0) :
    Orthonormal ℝ ![e₀, e₁] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · dsimp; rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  · exact horth
  · dsimp; rw [real_inner_comm, horth]
  · dsimp; rw [real_inner_self_eq_norm_sq, he₁, one_pow]

/-- When `(e₀, e₁)` is orthonormal, `localBoxCoords m e₀ e₁` is a Euclidean isometry. -/
theorem localBoxCoords_isometry (m : EuclideanSpace ℝ (Fin 2))
    {e₀ e₁ : EuclideanSpace ℝ (Fin 2)} (he : Orthonormal ℝ ![e₀, e₁]) :
    Isometry (localBoxCoords m e₀ e₁) := by
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (basisOfOrthonormalOfCardEqFinrank he
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact he)
  have hb0 : b 0 = e₀ := by
    dsimp [b]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    rfl
  have hb1 : b 1 = e₁ := by
    dsimp [b]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    rfl
  have hrepr : ∀ p : EuclideanSpace ℝ (Fin 2), localBoxCoords m e₀ e₁ p = b.repr (p - m) := by
    intro p; ext i
    fin_cases i
    · change localBoxCoords m e₀ e₁ p 0 = b.repr (p - m) 0
      rw [localBoxCoords_apply_zero, OrthonormalBasis.repr_apply_apply, hb0, real_inner_comm]
    · change localBoxCoords m e₀ e₁ p 1 = b.repr (p - m) 1
      rw [localBoxCoords_apply_one, OrthonormalBasis.repr_apply_apply, hb1, real_inner_comm]
  refine Isometry.of_dist_eq fun p q ↦ ?_
  rw [hrepr p, hrepr q, dist_eq_norm, ← map_sub, b.repr.norm_map, sub_sub_sub_cancel_right,
    ← dist_eq_norm]

/-- Reconstruction of a planar point `p` from its orthonormal `localBoxCoords m e₀ e₁ p`. -/
theorem localBoxCoords_repr (m : EuclideanSpace ℝ (Fin 2))
    {e₀ e₁ : EuclideanSpace ℝ (Fin 2)} (he : Orthonormal ℝ ![e₀, e₁])
    (p : EuclideanSpace ℝ (Fin 2)) :
    m + localBoxCoords m e₀ e₁ p 0 • e₀ + localBoxCoords m e₀ e₁ p 1 • e₁ = p := by
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (basisOfOrthonormalOfCardEqFinrank he
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact he)
  have hb0 : b 0 = e₀ := by
    dsimp [b]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    rfl
  have hb1 : b 1 = e₁ := by
    dsimp [b]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    rfl
  have hsum := b.sum_repr' (p - m)
  rw [Fin.sum_univ_two, hb0, hb1, real_inner_comm (p - m) e₀, real_inner_comm (p - m) e₁] at hsum
  rw [localBoxCoords_apply_zero, localBoxCoords_apply_one, add_assoc, hsum, add_sub_cancel]

/-- Entrywise (`≤ 1`) and spectral norm bounds for the rotated bounding-box Vandermonde matrix
in local coordinates `localBoxCoords m e₀ e₁` (`test225.tex:672–680`, Fig. `fig:cond:1`). -/
theorem norm_rotated_boundingBox_vandermonde_le_one {𝕜 : Type*} [RCLike 𝕜]
    {m e₀ e₁ : EuclideanSpace ℝ (Fin 2)} {s t : ℝ} {M : ℕ} (N : ℕ)
    {x : Fin M → EuclideanSpace ℝ (Fin 2)} (hs : s ≠ 0) (ht : t ≠ 0)
    (hx0 : ∀ j : Fin M, |⟪x j - m, e₀⟫_ℝ| ≤ |s|)
    (hx1 : ∀ j : Fin M, |⟪x j - m, e₁⟫_ℝ| ≤ |t|) :
    let y : Fin M → EuclideanSpace ℝ (Fin 2) := fun j ↦ localBoxCoords m e₀ e₁ (x j)
    (∀ (j : Fin M) (k : Fin (bivariateMonomialCount N)),
      ‖scaledBivariateVandermonde (𝕜 := 𝕜) 0 0 s t N y j k‖ ≤ 1) ∧
    ‖scaledBivariateVandermonde (𝕜 := 𝕜) 0 0 s t N y‖ ≤
      Real.sqrt (M : ℝ) * Real.sqrt (bivariateMonomialCount N : ℝ) := by
  intro y
  have hy0 : ∀ j : Fin M, |y j 0 - 0| ≤ |s| := fun j ↦ by
    simpa [y, localBoxCoords_apply_zero, sub_zero] using hx0 j
  have hy1 : ∀ j : Fin M, |y j 1 - 0| ≤ |t| := fun j ↦ by
    simpa [y, localBoxCoords_apply_one, sub_zero] using hx1 j
  exact ⟨fun j k ↦ norm_scaledBivariateVandermonde_apply_le_one N hs ht (hy0 j) (hy1 j) k,
    l2_opNorm_scaledBivariateVandermonde_le N hs ht hy0 hy1⟩

end NonUniquenessAndBoundingBox

/-! ### 4. Canonical Bivariate Lagrange Basis and Lebesgue Constant -/

section BivariateLagrange

private lemma continuous_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | insert a s ha ih =>
      have h1 : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := (hf a
        (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1

/-- Canonical 2-D Lagrange basis `ℓ_j(y)` from `V_R = scaledBivariateVandermonde c d s t N x`. -/
noncomputable def bivariateLagrangeBasis (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2))
    (j : Fin (bivariateMonomialCount N)) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin (bivariateMonomialCount N),
    (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x)⁻¹ k j *
      (((y 0 - c) / s) ^ (bidegreeEquiv N k).1.1 * ((y 1 - d) / t) ^ (bidegreeEquiv N k).1.2)

/-- Definitional expansion of `bivariateLagrangeBasis`. -/
theorem bivariateLagrangeBasis_def (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2))
    (j : Fin (bivariateMonomialCount N)) (y : EuclideanSpace ℝ (Fin 2)) :
    bivariateLagrangeBasis c d s t x j y = ∑ k : Fin (bivariateMonomialCount N),
      (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x)⁻¹ k j *
        (((y 0 - c) / s) ^ (bidegreeEquiv N k).1.1 *
          ((y 1 - d) / t) ^ (bidegreeEquiv N k).1.2) := rfl

/-- Continuity of `bivariateLagrangeBasis c d s t x j`. -/
theorem continuous_bivariateLagrangeBasis (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2))
    (j : Fin (bivariateMonomialCount N)) : Continuous (bivariateLagrangeBasis c d s t x j) := by
  unfold bivariateLagrangeBasis; refine continuous_sum_real _ fun k _ ↦ continuous_const.mul ?_
  have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 := PiLp.continuous_apply 2 _ 1
  exact (((h0.sub continuous_const).div_const s).pow _).mul
    (((h1.sub continuous_const).div_const t).pow _)

/-- Kronecker delta property of `bivariateLagrangeBasis` when `V_R` is invertible. -/
theorem bivariateLagrangeBasis_kronecker {c d s t : ℝ} {N : ℕ}
    {x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)}
    (hV : IsUnit (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x))
    (i j : Fin (bivariateMonomialCount N)) :
    bivariateLagrangeBasis c d s t x j (x i) = if i = j then 1 else 0 := by
  let V := scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x
  have hmul : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV)
  rw [bivariateLagrangeBasis_def]
  calc ∑ k, V⁻¹ k j * (((x i 0 - c) / s) ^ (bidegreeEquiv N k).1.1 *
          ((x i 1 - d) / t) ^ (bidegreeEquiv N k).1.2)
      = ∑ k, V i k * V⁻¹ k j := Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_comm]; simp [V, scaledBivariateVandermonde_apply]
    _ = (V * V⁻¹) i j := (Matrix.mul_apply (M := V) (N := V⁻¹) (i := i) (k := j)).symm
    _ = if i = j then 1 else 0 := by rw [hmul]; exact Matrix.one_apply

/-- Exact nodal reproduction identity for `scaledBivariateMonomialPoly` over `[RCLike 𝕜]`. -/
theorem bivariateLagrangeBasis_repro {𝕜 : Type*} [RCLike 𝕜] {c d s t : ℝ} {N : ℕ}
    {x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)}
    (hV : IsUnit (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x))
    (a : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))) (y : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (fun i : Fin 2 ↦ (y i : 𝕜)) (scaledBivariateMonomialPoly c d s t a) =
      ∑ j : Fin (bivariateMonomialCount N),
        (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x).toEuclideanLin a j *
          (bivariateLagrangeBasis c d s t x j y : 𝕜) := by
  let V_R := scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x
  have hinv_mul : V_R⁻¹ * V_R = 1 :=
    Matrix.nonsing_inv_mul V_R ((Matrix.isUnit_iff_isUnit_det V_R).mp hV)
  rw [eval_scaledBivariateMonomialPoly]
  have hrhs_term : ∀ j, (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x).toEuclideanLin a j *
      (bivariateLagrangeBasis c d s t x j y : 𝕜) = ∑ k, ∑ m, a k *
      (((V_R⁻¹ m j * V_R j k : ℝ) : 𝕜) * ((((y 0 - c) / s : ℝ) : 𝕜) ^ (bidegreeEquiv N m).1.1 *
        (((y 1 - d) / t : ℝ) : 𝕜) ^ (bidegreeEquiv N m).1.2)) := fun j ↦ by
    rw [toEuclideanLin, toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
      bivariateLagrangeBasis_def, RCLike.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun m _ ↦ ?_)
    have hVjk : scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x j k = (V_R j k : 𝕜) := by
      simp only [V_R, scaledBivariateVandermonde_apply, RCLike.ofReal_real_eq_id, id_eq,
        RCLike.ofReal_mul, RCLike.ofReal_pow]
    rw [hVjk, RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_pow,
      RCLike.ofReal_mul]; ring
  simp_rw [hrhs_term]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ m, (∑ j, a k * (((V_R⁻¹ m j * V_R j k : ℝ) : 𝕜) *
        ((((y 0 - c) / s : ℝ) : 𝕜) ^ (bidegreeEquiv N m).1.1 *
          (((y 1 - d) / t : ℝ) : 𝕜) ^ (bidegreeEquiv N m).1.2))) = a k *
      ((((V_R⁻¹ * V_R) m k : ℝ) : 𝕜) * ((((y 0 - c) / s : ℝ) : 𝕜) ^ (bidegreeEquiv N m).1.1 *
        (((y 1 - d) / t : ℝ) : 𝕜) ^ (bidegreeEquiv N m).1.2)) := fun m ↦ by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← RCLike.ofReal_sum, ← Matrix.mul_apply]
  simp_rw [hinner, hinv_mul]; refine ((Finset.sum_eq_single k ?_ ?_).trans (by simp)).symm
  · intro m _ hm; simp [Matrix.one_apply_ne hm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- The 2-D Lebesgue function `Λ(y) = ∑ j, |ℓ_j(y)|`. -/
noncomputable def bivariateLebesgueFun (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin (bivariateMonomialCount N), |bivariateLagrangeBasis c d s t x j y|

/-- Definitional expansion of `bivariateLebesgueFun`. -/
theorem bivariateLebesgueFun_def (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) : bivariateLebesgueFun c d s t x y =
      ∑ j : Fin (bivariateMonomialCount N), |bivariateLagrangeBasis c d s t x j y| := rfl

/-- Continuity of `bivariateLebesgueFun c d s t x`. -/
theorem continuous_bivariateLebesgueFun (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)) :
    Continuous (bivariateLebesgueFun c d s t x) := by
  unfold bivariateLebesgueFun
  exact continuous_sum_real _ fun j _ ↦ (continuous_bivariateLagrangeBasis c d s t x j).abs

/-- The exact 2-D Lebesgue constant `Λ_N = ⨆ y : Ω, bivariateLebesgueFun c d s t x y` on `Ω`. -/
noncomputable def bivariateLebesgueConst (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ := ⨆ y : Ω, bivariateLebesgueFun c d s t x y

/-- Definitional expansion of `bivariateLebesgueConst`. -/
theorem bivariateLebesgueConst_def (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    bivariateLebesgueConst c d s t x Ω = ⨆ y : Ω, bivariateLebesgueFun c d s t x y := rfl

/-- Boundedness above of `bivariateLebesgueFun` on any bounded set `Ω`. -/
theorem bddAbove_bivariateLebesgueFun (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2))
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Bornology.IsBounded Ω) :
    BddAbove (Set.range fun y : Ω ↦ bivariateLebesgueFun c d s t x y) := by
  obtain ⟨M, hM⟩ :=
    (hΩ.isCompact_closure.image (continuous_bivariateLebesgueFun c d s t x)).bddAbove
  exact ⟨M, by rintro _ ⟨y, rfl⟩; exact hM ⟨y, subset_closure y.2, rfl⟩⟩

/-- Pointwise bound `bivariateLebesgueFun c d s t x y ≤ bivariateLebesgueConst c d s t x Ω`. -/
theorem bivariateLebesgueFun_le_bivariateLebesgueConst {c d s t : ℝ} {N : ℕ}
    {x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Bornology.IsBounded Ω)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Ω) :
    bivariateLebesgueFun c d s t x y ≤ bivariateLebesgueConst c d s t x Ω :=
  le_ciSup (bddAbove_bivariateLebesgueFun c d s t x hΩ) ⟨y, hy⟩

/-- Nonnegativity of `bivariateLebesgueConst`. -/
theorem bivariateLebesgueConst_nonneg (c d s t : ℝ) {N : ℕ}
    (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ bivariateLebesgueConst c d s t x Ω := by
  rw [bivariateLebesgueConst_def]
  exact Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end BivariateLagrange

/-! ### 5. Theorem 3.1 (`\label{thm:mono_err}`, `\label{for:mm0}`–`\label{for:priori1}`) -/

section Theorem31

/-- Scalar extension of the scaled 2-D Vandermonde matrix from `ℝ` to `[RCLike 𝕜]`. -/
theorem map_algebraMap_scaledBivariateVandermonde {𝕜 : Type*} [RCLike 𝕜]
    (c d s t : ℝ) {M : ℕ} (N : ℕ) (x : Fin M → EuclideanSpace ℝ (Fin 2)) :
    scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x =
      (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x).map (algebraMap ℝ 𝕜) := by
  ext j k; simp [scaledBivariateVandermonde_apply, RCLike.algebraMap_eq_ofReal]

/-- Invertibility of `scaledBivariateVandermonde (𝕜 := 𝕜)` equals invertibility over `ℝ`. -/
theorem isUnit_scaledBivariateVandermonde_iff {𝕜 : Type*} [RCLike 𝕜]
    (c d s t : ℝ) {N : ℕ} (x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)) :
    IsUnit (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x) ↔
      IsUnit (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    map_algebraMap_scaledBivariateVandermonde, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp only [isUnit_iff_ne_zero, ne_eq, map_eq_zero]

/-- Invertibility of the perturbed matrix `V + δV` under `\label{for:mm1}` and `\label{for:mm8}`
(`2 * u * γ_N * ‖V⁻¹‖ ≤ 1`). -/
theorem isUnit_add_of_two_mul_norm_mul_inv_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {V δV : Matrix n n 𝕜} {u γ_N : ℝ} (hV : IsUnit V) (hδV : ‖δV‖ ≤ u * γ_N)
    (hinv : 2 * u * γ_N * ‖V⁻¹‖ ≤ 1) : IsUnit (V + δV) := by
  refine (Matrix.isUnit_iff_isUnit_det (V + δV)).mpr (Ne.isUnit fun hd ↦ ?_)
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let v : EuclideanSpace 𝕜 n := WithLp.toLp 2 w
  have hV_eq : V.toEuclideanLin v = -δV.toEuclideanLin v := by
    have hv : (V + δV).toEuclideanLin v = 0 := by ext j; exact congrFun hw j
    exact eq_neg_of_add_eq_zero_left (by simpa [Matrix.toEuclideanLin, map_add] using hv)
  have hv_eq : v = -V⁻¹.toEuclideanLin (δV.toEuclideanLin v) := by
    have hcomp : V⁻¹.toEuclideanLin (V.toEuclideanLin v) = v := by
      rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        Matrix.nonsing_inv_mul V ((Matrix.isUnit_iff_isUnit_det V).mp hV), toLpLin_one,
        LinearMap.id_apply]
    conv_lhs => rw [← hcomp, hV_eq, map_neg]
  have hmulVec_le : ∀ (A : Matrix n n 𝕜) (z : EuclideanSpace 𝕜 n),
      ‖A.toEuclideanLin z‖ ≤ ‖A‖ * ‖z‖ := fun A z ↦ by
    simpa [Matrix.toEuclideanLin, toLpLin_apply] using A.l2_opNorm_mulVec z
  have hnv : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    calc ‖v‖ = ‖V⁻¹.toEuclideanLin (δV.toEuclideanLin v)‖ := by
            conv_lhs => rw [hv_eq, norm_neg]
      _ ≤ ‖V⁻¹‖ * (‖δV‖ * ‖v‖) := (hmulVec_le V⁻¹ _).trans
            (mul_le_mul_of_nonneg_left (hmulVec_le δV v) (norm_nonneg _))
      _ ≤ ‖V⁻¹‖ * ((u * γ_N) * ‖v‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hδV (norm_nonneg v)) (norm_nonneg _)
      _ = (u * γ_N * ‖V⁻¹‖) * ‖v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
  exact hw0 (congrArg WithLp.ofLp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))))

/-- Unique solvability of the perturbed Vandermonde system `\label{for:mm0}` under
`\label{for:mm1}` and `\label{for:mm8}` (`2 * u * γ_N * ‖V⁻¹‖ ≤ 1`). -/
theorem existsUnique_perturbed_vandermonde_sol {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {V δV : Matrix n n 𝕜} {u γ_N : ℝ} (hV : IsUnit V) (hδV : ‖δV‖ ≤ u * γ_N)
    (hinv : 2 * u * γ_N * ‖V⁻¹‖ ≤ 1) (f : EuclideanSpace 𝕜 n) :
    ∃! aHat : EuclideanSpace 𝕜 n, (V + δV).toEuclideanLin aHat = f := by
  have hunit := isUnit_add_of_two_mul_norm_mul_inv_le_one hV hδV hinv
  have hdet : IsUnit (V + δV).det := (Matrix.isUnit_iff_isUnit_det (V + δV)).mp hunit
  refine ⟨(V + δV)⁻¹.toEuclideanLin f, ?_, fun aHat haHat ↦ ?_⟩
  · dsimp only
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.mul_nonsing_inv (V + δV) hdet, toLpLin_one, LinearMap.id_apply]
  · dsimp only at haHat
    rw [← haHat, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.nonsing_inv_mul (V + δV) hdet, toLpLin_one, LinearMap.id_apply]

/-- **Perturbed Vandermonde coefficient norm bounds (`\label{for:mm999}`,
`test225.tex:637–645`).** -/
theorem theorem_mono_err_norm_bounds {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {V δV : Matrix n n 𝕜} {a aHat f : EuclideanSpace 𝕜 n} {u γ_N : ℝ}
    (hV : IsUnit V) (ha : V.toEuclideanLin a = f) (haHat : (V + δV).toEuclideanLin aHat = f)
    (hδV : ‖δV‖ ≤ u * γ_N) (hinv : 2 * u * γ_N * ‖V⁻¹‖ ≤ 1) :
    (2 / 3 : ℝ) * ‖a‖ ≤ ‖aHat‖ ∧ ‖aHat‖ ≤ 2 * ‖a‖ ∧ ‖aHat - a‖ ≤ (1 / 2 : ℝ) * ‖aHat‖ := by
  have hinv_mul : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V ((Matrix.isUnit_iff_isUnit_det V).mp hV)
  have hV_diff : V.toEuclideanLin (a - aHat) = δV.toEuclideanLin aHat := by
    have hadd : V.toEuclideanLin aHat + δV.toEuclideanLin aHat = f := by
      simpa [Matrix.toEuclideanLin, map_add] using haHat
    rw [map_sub, ha]; exact (eq_sub_of_add_eq' hadd).symm
  have hdiff_eq : a - aHat = V⁻¹.toEuclideanLin (δV.toEuclideanLin aHat) := by
    have hcomp : V⁻¹.toEuclideanLin (V.toEuclideanLin (a - aHat)) = a - aHat := by
      rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hinv_mul, toLpLin_one,
        LinearMap.id_apply]
    rw [← hcomp, hV_diff]
  have hmulVec_le : ∀ (A : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n),
      ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := fun A v ↦ by
    simpa [Matrix.toEuclideanLin, toLpLin_apply] using A.l2_opNorm_mulVec v
  have hsub_le : ‖aHat - a‖ ≤ (1 / 2 : ℝ) * ‖aHat‖ := by
    rw [norm_sub_rev, hdiff_eq]
    have h1 := (hmulVec_le V⁻¹ (δV.toEuclideanLin aHat)).trans
      (mul_le_mul_of_nonneg_left (hmulVec_le δV aHat) (norm_nonneg V⁻¹))
    have h2 : ‖V⁻¹‖ * (‖δV‖ * ‖aHat‖) ≤ (‖V⁻¹‖ * (u * γ_N)) * ‖aHat‖ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδV (norm_nonneg aHat))
        (norm_nonneg V⁻¹)).trans_eq (by ring)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg aHat)))
  have hupper : ‖aHat‖ ≤ 2 * ‖a‖ := by
    have htri := norm_add_le (aHat - a) a; rw [sub_add_cancel] at htri; linarith
  have hlower : (2 / 3 : ℝ) * ‖a‖ ≤ ‖aHat‖ := by
    have htri := norm_sub_le aHat (aHat - a); rw [sub_sub_cancel] at htri; linarith
  exact ⟨hlower, hupper, hsub_le⟩

/-- **Pointwise bivariate polynomial perturbation bound (`test225.tex:646–654`).** -/
theorem theorem_mono_err_pointwise {𝕜 : Type*} [RCLike 𝕜]
    {c d s t : ℝ} {N : ℕ} {x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Bornology.IsBounded Ω)
    (hV : IsUnit (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x))
    {δV : Matrix (Fin (bivariateMonomialCount N)) (Fin (bivariateMonomialCount N)) 𝕜}
    {a aHat f : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))} {u γ_N : ℝ}
    (ha : (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x).toEuclideanLin a = f)
    (haHat : (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x + δV).toEuclideanLin aHat = f)
    (hδV : ‖δV‖ ≤ u * γ_N)
    (hinv : 2 * u * γ_N * ‖(scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x)⁻¹‖ ≤ 1)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Ω) :
    let P_N := scaledBivariateMonomialPoly c d s t a
    let P_hat := scaledBivariateMonomialPoly c d s t aHat
    ‖MvPolynomial.eval (fun i : Fin 2 ↦ (y i : 𝕜)) P_N -
        MvPolynomial.eval (fun i : Fin 2 ↦ (y i : 𝕜)) P_hat‖ ≤
      2 * u * γ_N * bivariateLebesgueConst c d s t x Ω * ‖a‖ := by
  intro P_N P_hat; let V := scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x
  have hnb := theorem_mono_err_norm_bounds
    ((isUnit_scaledBivariateVandermonde_iff (𝕜 := 𝕜) c d s t x).mpr hV) ha haHat hδV hinv
  have hV_diff : V.toEuclideanLin a - V.toEuclideanLin aHat = δV.toEuclideanLin aHat := by
    have hadd : V.toEuclideanLin aHat + δV.toEuclideanLin aHat = f := by
      simpa [Matrix.toEuclideanLin, map_add] using haHat
    rw [ha]; exact (eq_sub_of_add_eq' hadd).symm
  have hrepr_sub : MvPolynomial.eval (fun i : Fin 2 ↦ (y i : 𝕜)) P_N -
      MvPolynomial.eval (fun i : Fin 2 ↦ (y i : 𝕜)) P_hat =
      ∑ j, (δV.toEuclideanLin aHat j) * (bivariateLagrangeBasis c d s t x j y : 𝕜) := by
    rw [bivariateLagrangeBasis_repro hV a y, bivariateLagrangeBasis_repro hV aHat y,
      ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_mul]; exact congrArg (· * _) (congrArg (fun v : EuclideanSpace 𝕜 _ ↦ v j) hV_diff)
  have hδ_mul : ‖δV.toEuclideanLin aHat‖ ≤ ‖δV‖ * ‖aHat‖ := by
    simpa [Matrix.toEuclideanLin, toLpLin_apply] using δV.l2_opNorm_mulVec aHat
  have hsum_le : ‖MvPolynomial.eval (fun i : Fin 2 ↦ (y i : 𝕜)) P_N -
      MvPolynomial.eval (fun i : Fin 2 ↦ (y i : 𝕜)) P_hat‖ ≤
      (‖δV‖ * ‖aHat‖) * bivariateLebesgueFun c d s t x y := by
    rw [hrepr_sub]; refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖δV.toEuclideanLin aHat j * (bivariateLagrangeBasis c d s t x j y : 𝕜)‖
        = ∑ j, ‖δV.toEuclideanLin aHat j‖ * |bivariateLagrangeBasis c d s t x j y| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, RCLike.norm_ofReal]
      _ ≤ ∑ j, (‖δV‖ * ‖aHat‖) * |bivariateLagrangeBasis c d s t x j y| := Finset.sum_le_sum
          fun j _ ↦ mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ j).trans hδ_mul)
            (abs_nonneg _)
      _ = (‖δV‖ * ‖aHat‖) * bivariateLebesgueFun c d s t x y := by
          rw [← Finset.mul_sum, bivariateLebesgueFun_def]
  have huγ_nn : 0 ≤ u * γ_N := (norm_nonneg δV).trans hδV
  have hLeb_nn : 0 ≤ bivariateLebesgueFun c d s t x y := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc _ ≤ (‖δV‖ * ‖aHat‖) * bivariateLebesgueFun c d s t x y := hsum_le
    _ ≤ (u * γ_N * (2 * ‖a‖)) * bivariateLebesgueConst c d s t x Ω := mul_le_mul (mul_le_mul
        hδV hnb.2.1 (norm_nonneg aHat) huγ_nn) (bivariateLebesgueFun_le_bivariateLebesgueConst hΩ
        hy) hLeb_nn (by positivity)
    _ = 2 * u * γ_N * bivariateLebesgueConst c d s t x Ω * ‖a‖ := by ring

/-- **A priori perturbed bivariate monomial interpolation error bound (`\label{thm:mono_err}`,
`\label{for:priori1}` in `ℝ≥0∞`, `test225.tex:615–654`).** Needs no
boundedness hypothesis on `F`. -/
theorem theorem_mono_err_ennreal {𝕜 : Type*} [RCLike 𝕜]
    {c d s t : ℝ} {N : ℕ} {x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Bornology.IsBounded Ω)
    (hV : IsUnit (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x))
    (F : EuclideanSpace ℝ (Fin 2) → 𝕜)
    {δV : Matrix (Fin (bivariateMonomialCount N)) (Fin (bivariateMonomialCount N)) 𝕜}
    {a aHat : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))} {u γ_N : ℝ}
    (ha : (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x).toEuclideanLin a =
      scaledBivariateNodalSample x F)
    (haHat : (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x + δV).toEuclideanLin aHat =
      scaledBivariateNodalSample x F)
    (hδV : ‖δV‖ ≤ u * γ_N)
    (hinv : 2 * u * γ_N * ‖(scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x)⁻¹‖ ≤ 1) :
    (2 / 3 : ℝ) * ‖a‖ ≤ ‖aHat‖ ∧ ‖aHat‖ ≤ 2 * ‖a‖ ∧
      (⨆ y : Ω, ‖F y - MvPolynomial.eval (fun i : Fin 2 ↦
          ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜)) (scaledBivariateMonomialPoly c d s t aHat)‖ₑ) ≤
        (⨆ y : Ω, ‖F y - MvPolynomial.eval (fun i : Fin 2 ↦
            ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜)) (scaledBivariateMonomialPoly c d s t a)‖ₑ) +
          ENNReal.ofReal (2 * u * γ_N * bivariateLebesgueConst c d s t x Ω * ‖a‖) := by
  have hnb := theorem_mono_err_norm_bounds
    ((isUnit_scaledBivariateVandermonde_iff (𝕜 := 𝕜) c d s t x).mpr hV) ha haHat hδV hinv
  refine ⟨hnb.1, hnb.2.1, iSup_le fun y ↦ ?_⟩
  have hpt := ENNReal.ofReal_le_ofReal (theorem_mono_err_pointwise hΩ hV ha haHat hδV hinv y.2)
  rw [ofReal_norm] at hpt
  rw [show F y - MvPolynomial.eval (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜))
      (scaledBivariateMonomialPoly c d s t aHat) =
      (F y - MvPolynomial.eval (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜))
        (scaledBivariateMonomialPoly c d s t a)) +
        (MvPolynomial.eval (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜))
          (scaledBivariateMonomialPoly c d s t a) - MvPolynomial.eval (fun i : Fin 2 ↦
            ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜))
            (scaledBivariateMonomialPoly c d s t aHat)) by ring]
  exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun z : Ω ↦ ‖F z - MvPolynomial.eval
    (fun i : Fin 2 ↦ ((z : EuclideanSpace ℝ (Fin 2)) i : 𝕜))
    (scaledBivariateMonomialPoly c d s t a)‖ₑ) y) hpt)

/-- **A priori perturbed bivariate monomial interpolation error bound in `ℝ`
(`\label{thm:mono_err}`, `test225.tex:615–654`).** -/
theorem theorem_mono_err {𝕜 : Type*} [RCLike 𝕜]
    {c d s t : ℝ} {N : ℕ} {x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hV : IsUnit (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x))
    (F : EuclideanSpace ℝ (Fin 2) → 𝕜)
    {δV : Matrix (Fin (bivariateMonomialCount N)) (Fin (bivariateMonomialCount N)) 𝕜}
    {a aHat : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))} {u γ_N : ℝ}
    (ha : (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x).toEuclideanLin a =
      scaledBivariateNodalSample x F)
    (haHat : (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x + δV).toEuclideanLin aHat =
      scaledBivariateNodalSample x F)
    (hδV : ‖δV‖ ≤ u * γ_N)
    (hinv : 2 * u * γ_N * ‖(scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x)⁻¹‖ ≤ 1)
    (hF_bdd : BddAbove (Set.range fun y : Ω ↦
      ‖F y - MvPolynomial.eval (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜))
        (scaledBivariateMonomialPoly c d s t a)‖)) :
    let P_N := scaledBivariateMonomialPoly c d s t a
    let P_hat := scaledBivariateMonomialPoly c d s t aHat
    let Λ_N := bivariateLebesgueConst c d s t x Ω
    (2 / 3 : ℝ) * ‖a‖ ≤ ‖aHat‖ ∧ ‖aHat‖ ≤ 2 * ‖a‖ ∧
      (⨆ y : Ω, ‖F y - MvPolynomial.eval
          (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜)) P_hat‖) ≤
        (⨆ y : Ω, ‖F y - MvPolynomial.eval
            (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜)) P_N‖) +
          2 * u * γ_N * Λ_N * ‖a‖ := by
  intro P_N P_hat Λ_N; have : Nonempty Ω := hΩ_ne.to_subtype
  have hnb := theorem_mono_err_norm_bounds
    ((isUnit_scaledBivariateVandermonde_iff (𝕜 := 𝕜) c d s t x).mpr hV) ha haHat hδV hinv
  refine ⟨hnb.1, hnb.2.1, ciSup_le fun y ↦ ?_⟩
  rw [show F y - MvPolynomial.eval (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜)) P_hat =
      (F y - MvPolynomial.eval (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜)) P_N) +
        (MvPolynomial.eval (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜)) P_N -
          MvPolynomial.eval (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜)) P_hat) by
    ring]
  exact (norm_add_le _ _).trans (add_le_add (le_ciSup hF_bdd y)
    (theorem_mono_err_pointwise hΩ_bdd hV ha haHat hδV hinv y.2))

/-- **A priori perturbed bivariate monomial interpolation error bound**
under `\label{for:mm8}` (`‖V⁻¹‖ ≤ 1 / (2 * u * γ_N)`). -/
theorem theorem_mono_err_of_le_inv {𝕜 : Type*} [RCLike 𝕜]
    {c d s t : ℝ} {N : ℕ} {x : Fin (bivariateMonomialCount N) → EuclideanSpace ℝ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hV : IsUnit (scaledBivariateVandermonde (𝕜 := ℝ) c d s t N x))
    (F : EuclideanSpace ℝ (Fin 2) → 𝕜)
    {δV : Matrix (Fin (bivariateMonomialCount N)) (Fin (bivariateMonomialCount N)) 𝕜}
    {a aHat : EuclideanSpace 𝕜 (Fin (bivariateMonomialCount N))} {u γ_N : ℝ} (huγ : 0 < u * γ_N)
    (ha : (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x).toEuclideanLin a =
      scaledBivariateNodalSample x F)
    (haHat : (scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x + δV).toEuclideanLin aHat =
      scaledBivariateNodalSample x F)
    (hδV : ‖δV‖ ≤ u * γ_N)
    (hinv : ‖(scaledBivariateVandermonde (𝕜 := 𝕜) c d s t N x)⁻¹‖ ≤ 1 / (2 * u * γ_N))
    (hF_bdd : BddAbove (Set.range fun y : Ω ↦
      ‖F y - MvPolynomial.eval (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜))
        (scaledBivariateMonomialPoly c d s t a)‖)) :
    (2 / 3 : ℝ) * ‖a‖ ≤ ‖aHat‖ ∧ ‖aHat‖ ≤ 2 * ‖a‖ ∧
      (⨆ y : Ω, ‖F y - MvPolynomial.eval
          (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜))
          (scaledBivariateMonomialPoly c d s t aHat)‖) ≤
        (⨆ y : Ω, ‖F y - MvPolynomial.eval
            (fun i : Fin 2 ↦ ((y : EuclideanSpace ℝ (Fin 2)) i : 𝕜))
            (scaledBivariateMonomialPoly c d s t a)‖) +
          2 * u * γ_N * bivariateLebesgueConst c d s t x Ω * ‖a‖ :=
  theorem_mono_err hΩ_ne hΩ_bdd hV F ha haHat hδV ((le_div_iff₀' (by linarith)).mp hinv) hF_bdd

private lemma fin_bideg1_cases (k : Fin (bivariateMonomialCount 1)) :
    k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ := by
  rcases k with ⟨kv, hkv⟩; have hkv3 : kv < 3 := hkv
  rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2) with rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

private lemma sum_bideg1 (f : Fin (bivariateMonomialCount 1) → ℝ) :
    ∑ k : Fin (bivariateMonomialCount 1), f k =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  let e3 : Fin 3 ≃ Fin (bivariateMonomialCount 1) :=
    (Fin.castOrderIso (rfl : bivariateMonomialCount 1 = 3)).toEquiv
  rw [(Fintype.sum_equiv e3 (fun a ↦ f (e3 a)) f fun _ ↦ rfl).symm, Fin.sum_univ_three]; rfl

private noncomputable def witnessW :
    Matrix (Fin (bivariateMonomialCount 1)) (Fin (bivariateMonomialCount 1)) ℝ :=
  Matrix.of fun k j ↦
    if (bidegreeEquiv 1 k).1 = (0, 0) then (if j.1 = 0 then 1 else 0)
    else if (bidegreeEquiv 1 k).1 = (1, 0) then (if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0)
    else (if j.1 = 0 then -1 else if j.1 = 2 then 1 else 0)

private lemma witness_VW_eq_one :
    let x : Fin (bivariateMonomialCount 1) → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1]]
    scaledBivariateVandermonde (𝕜 := ℝ) 0 0 1 1 1 x * witnessW = 1 := by
  intro x; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  let g : ℕ × ℕ → ℝ := fun mn ↦ (((x i 0 - 0) / 1) ^ mn.1 * ((x i 1 - 0) / 1) ^ mn.2) *
    (if mn = (0, 0) then (if j.1 = 0 then 1 else 0)
    else if mn = (1, 0) then (if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0)
    else (if j.1 = 0 then -1 else if j.1 = 2 then 1 else 0))
  have hsum : ∑ k, scaledBivariateVandermonde (𝕜 := ℝ) 0 0 1 1 1 x i k * witnessW k j =
      ∑ mn ∈ bidegreesLE 1, g mn :=
    (Fintype.sum_equiv (bidegreeEquiv 1) _ (fun mn : bidegreesLE 1 ↦ g mn.1)
      fun k ↦ by simp [witnessW, g, scaledBivariateVandermonde_apply]).trans
      (Finset.sum_coe_sort (bidegreesLE 1) g)
  have hset : bidegreesLE 1 = {(0, 0), (1, 0), (0, 1)} := by
    ext ⟨m, n⟩; simp only [mem_bidegreesLE_iff, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]; omega
  rw [hsum, hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have h00 : g (0, 0) = if j.1 = 0 then 1 else 0 := by dsimp only [g]; norm_num
  have h10 : g (1, 0) = x i 0 * (if j.1 = 0 then -1 else if j.1 = 1 then 1 else 0) := by
    dsimp only [g]; norm_num
  have h01 : g (0, 1) = x i 1 * (if j.1 = 0 then -1 else if j.1 = 2 then 1 else 0) := by
    dsimp only [g]; norm_num
  rw [h00, h10, h01]
  have hx00 : x ⟨0, by decide⟩ 0 = 0 := rfl; have hx01 : x ⟨0, by decide⟩ 1 = 0 := rfl
  have hx10 : x ⟨1, by decide⟩ 0 = 1 := rfl; have hx11 : x ⟨1, by decide⟩ 1 = 0 := rfl
  have hx20 : x ⟨2, by decide⟩ 0 = 0 := rfl; have hx21 : x ⟨2, by decide⟩ 1 = 1 := rfl
  rcases fin_bideg1_cases i with rfl | rfl | rfl <;>
    rcases fin_bideg1_cases j with rfl | rfl | rfl <;>
    simp only [hx00, hx01, hx10, hx11, hx20, hx21, Fin.ext_iff] <;> norm_num

private lemma witness_W_norm_le : ‖witnessW‖ ≤ 3 := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let v0 : ℝ := v ⟨0, by decide⟩; let v1 : ℝ := v ⟨1, by decide⟩; let v2 : ℝ := v ⟨2, by decide⟩
  have hv : ‖v‖ ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_bideg1]; simp [v0, v1, v2]
  have hrow : ∀ k, (witnessW.toEuclideanLin v k) ^ 2 =
      if (bidegreeEquiv 1 k).1 = (0, 0) then v0 ^ 2
      else if (bidegreeEquiv 1 k).1 = (1, 0) then (v1 - v0) ^ 2 else (v2 - v0) ^ 2 := fun k ↦ by
    rw [toEuclideanLin, toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, sum_bideg1]
    dsimp only [witnessW, Matrix.of_apply, v0, v1, v2]
    by_cases h00 : (bidegreeEquiv 1 k).1 = (0, 0)
    · simp only [h00, ↓reduceIte]; norm_num
    · by_cases h10 : (bidegreeEquiv 1 k).1 = (1, 0)
      · simp only [h10, ↓reduceIte]; norm_num; ring
      · simp only [h00, h10, ↓reduceIte]; norm_num; ring
  have hW : ‖witnessW.toEuclideanLin v‖ ^ 2 = v0 ^ 2 + (v1 - v0) ^ 2 + (v2 - v0) ^ 2 := by
    let g : ℕ × ℕ → ℝ := fun mn ↦ if mn = (0, 0) then v0 ^ 2
      else if mn = (1, 0) then (v1 - v0) ^ 2 else (v2 - v0) ^ 2
    have hsq : ∑ k, ‖witnessW.toEuclideanLin v k‖ ^ 2 = ∑ mn ∈ bidegreesLE 1, g mn :=
      (Fintype.sum_equiv (bidegreeEquiv 1) _ (fun mn : bidegreesLE 1 ↦ g mn.1)
        fun k ↦ by rw [Real.norm_eq_abs, sq_abs, hrow k]).trans (Finset.sum_coe_sort _ g)
    have hset : bidegreesLE 1 = {(0, 0), (1, 0), (0, 1)} := by
      ext ⟨m, n⟩; simp only [mem_bidegreesLE_iff, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]; omega
    rw [EuclideanSpace.norm_sq_eq, hsq, hset, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; dsimp only [g]; norm_num; ring
  change ‖witnessW.toEuclideanLin v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2
  rw [hW, mul_pow, hv]; nlinarith [sq_nonneg (v0 + v1), sq_nonneg (v0 + v2)]

/-- **Joint non-vacuity witness for the perturbed bivariate interpolation error bound.** Unit
triangle, `N = 1`,
`c = d = 0`, `s = t = 1`, `u = 1 / 100`, `γ_N = 1`, `δV = (1 / 100) • 1`,
`F p = p₀ + 2 p₁ + (p₀² + p₁²) / 10`. -/
theorem theorem_mono_err_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}
    let x : Fin (bivariateMonomialCount 1) → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1]]
    let u : ℝ := 1 / 100; let γ_N : ℝ := 1
    let V := scaledBivariateVandermonde (𝕜 := ℝ) 0 0 1 1 1 x
    let δV : Matrix (Fin (bivariateMonomialCount 1)) (Fin (bivariateMonomialCount 1)) ℝ :=
      (1 / 100 : ℝ) •
        (1 : Matrix (Fin (bivariateMonomialCount 1)) (Fin (bivariateMonomialCount 1)) ℝ)
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0 + 2 * p 1 + (p 0 ^ 2 + p 1 ^ 2) / 10
    let f := scaledBivariateNodalSample x F
    let a := V⁻¹.toEuclideanLin f; let aHat := (V + δV)⁻¹.toEuclideanLin f
    let P_N := scaledBivariateMonomialPoly 0 0 1 1 a
    let P_hat := scaledBivariateMonomialPoly 0 0 1 1 aHat
    let Λ_N := bivariateLebesgueConst 0 0 1 1 x Ω
    Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ (∀ j : Fin (bivariateMonomialCount 1), x j ∈ Ω) ∧
      IsUnit V ∧ a ≠ 0 ∧ δV ≠ 0 ∧ 0 < u * γ_N ∧
      ‖δV‖ ≤ u * γ_N ∧ ‖V⁻¹‖ ≤ 1 / (2 * u * γ_N) ∧
      V.toEuclideanLin a = f ∧ (V + δV).toEuclideanLin aHat = f ∧
      BddAbove (Set.range fun y : Ω ↦
        ‖F y - MvPolynomial.eval (fun i : Fin 2 ↦ (y : EuclideanSpace ℝ (Fin 2)) i) P_N‖) ∧
      (2 / 3 : ℝ) * ‖a‖ ≤ ‖aHat‖ ∧ ‖aHat‖ ≤ 2 * ‖a‖ ∧
      (⨆ y : Ω, ‖F y - MvPolynomial.eval
          (fun i : Fin 2 ↦ (y : EuclideanSpace ℝ (Fin 2)) i) P_hat‖) ≤
        (⨆ y : Ω, ‖F y - MvPolynomial.eval
            (fun i : Fin 2 ↦ (y : EuclideanSpace ℝ (Fin 2)) i) P_N‖) +
          2 * u * γ_N * Λ_N * ‖a‖ := by
  intro Ω x u γ_N V δV F f a aHat P_N P_hat Λ_N
  have hΩ_ne : Ω.Nonempty := ⟨0, by norm_num [Ω]⟩
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      fun p ⟨hp0, hp1, hp01⟩ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg p) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  have hx_mem : ∀ j : Fin (bivariateMonomialCount 1), x j ∈ Ω := fun j ↦ by
    have hx00 : x ⟨0, by decide⟩ 0 = 0 := rfl; have hx01 : x ⟨0, by decide⟩ 1 = 0 := rfl
    have hx10 : x ⟨1, by decide⟩ 0 = 1 := rfl; have hx11 : x ⟨1, by decide⟩ 1 = 0 := rfl
    have hx20 : x ⟨2, by decide⟩ 0 = 0 := rfl; have hx21 : x ⟨2, by decide⟩ 1 = 1 := rfl
    change 0 ≤ x j 0 ∧ 0 ≤ x j 1 ∧ x j 0 + x j 1 ≤ 1
    rcases fin_bideg1_cases j with rfl | rfl | rfl
    · rw [hx00, hx01]; norm_num
    · rw [hx10, hx11]; norm_num
    · rw [hx20, hx21]; norm_num
  have hVW : V * witnessW = 1 := witness_VW_eq_one
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr
    (IsUnit.of_mul_eq_one witnessW.det (by rw [← Matrix.det_mul, hVW, Matrix.det_one]))
  have hV_inv : V⁻¹ = witnessW := Matrix.inv_eq_right_inv hVW
  have hinv_le : ‖V⁻¹‖ ≤ 1 / (2 * u * γ_N) :=
    hV_inv ▸ witness_W_norm_le.trans (by norm_num [u, γ_N])
  have hδV_norm : ‖δV‖ ≤ u * γ_N := by
    dsimp [δV]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by norm_num)).trans_eq
      (by norm_num [u, γ_N])
  have ha_eq : V.toEuclideanLin a = f := by
    dsimp [a]; rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV_unit), toLpLin_one,
      LinearMap.id_apply]
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have hf0 : f ⟨1, by decide⟩ = 0 := by simpa [h0] using (congrArg
      (fun v : EuclideanSpace ℝ (Fin (bivariateMonomialCount 1)) ↦ v ⟨1, by decide⟩) ha_eq).symm
    have hx1 : x ⟨1, by decide⟩ = !₂[1, 0] := rfl
    change F (x ⟨1, by decide⟩) = 0 at hf0; rw [hx1] at hf0
    simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one] at hf0; norm_num at hf0
  have hδV_ne : δV ≠ 0 := fun h0 ↦ by simpa [δV] using congrArg (fun M : Matrix
    (Fin (bivariateMonomialCount 1)) (Fin (bivariateMonomialCount 1)) ℝ ↦
      M ⟨0, by decide⟩ ⟨0, by decide⟩) h0
  have hVδ_unit : IsUnit (V + δV) :=
    isUnit_add_of_two_mul_norm_mul_inv_le_one hV_unit hδV_norm
      ((le_div_iff₀' (by norm_num [u, γ_N])).mp hinv_le)
  have haHat_eq : (V + δV).toEuclideanLin aHat = f := by
    dsimp [aHat]; rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.mul_nonsing_inv (V + δV) ((Matrix.isUnit_iff_isUnit_det _).mp hVδ_unit),
      toLpLin_one, LinearMap.id_apply]
  have hF_bdd : BddAbove (Set.range fun y : Ω ↦
      ‖F y - MvPolynomial.eval (fun i : Fin 2 ↦ (y : EuclideanSpace ℝ (Fin 2)) i) P_N‖) := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 := PiLp.continuous_apply 2 _ 1
    obtain ⟨M, hM⟩ := (hΩ_bdd.isCompact_closure.image ((((h0.add (continuous_const.mul h1)).add
      (((h0.pow 2).add (h1.pow 2)).div_const 10)).sub
        (contDiff_evalMvPolyE (n := 0) P_N).continuous).norm : Continuous fun p ↦
          ‖F p - MvPolynomial.eval (fun i : Fin 2 ↦ p i) P_N‖)).bddAbove
    exact ⟨M, by rintro _ ⟨y, rfl⟩; exact hM ⟨y, subset_closure y.2, rfl⟩⟩
  have hmain := theorem_mono_err_of_le_inv hΩ_ne hΩ_bdd hV_unit F (by norm_num [u, γ_N]) ha_eq
    haHat_eq hδV_norm hinv_le hF_bdd
  exact ⟨hΩ_ne, hΩ_bdd, hx_mem, hV_unit, ha_ne, hδV_ne, by norm_num [u, γ_N], hδV_norm, hinv_le,
    ha_eq, haHat_eq, hF_bdd, hmain.1, hmain.2.1, hmain.2.2⟩

end Theorem31

/-! ### 6. Joint Non-Vacuity Witness for Affine Rescaled Boundary Flux -/

section RescaledBoundaryFluxWitness

private lemma toComplex_comp_unitCircleCurve_eq :
    BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve =
      circleMap 0 1 ∘ AffineMap.lineMap (0 : ℝ) (2 * Real.pi) := by
  funext t
  have hlin : AffineMap.lineMap (0 : ℝ) (2 * Real.pi) t = 2 * Real.pi * t := by
    simp [AffineMap.lineMap_apply, mul_comm]
  apply Complex.ext <;> simp only [Function.comp_apply, BoundaryElement.toComplex_re,
    BoundaryElement.toComplex_im, BoundaryElement.unitCircleCurve_apply_zero,
    BoundaryElement.unitCircleCurve_apply_one, hlin, circleMap_zero_re, circleMap_zero_im, one_mul]

private lemma image_unitCircleCurve_uIcc_eq_sphere :
    (BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve) '' uIcc 0 1 =
      Metric.sphere (0 : ℂ) 1 := by
  rw [uIcc_of_le zero_le_one]; refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, _, rfl⟩; rw [toComplex_comp_unitCircleCurve_eq]
    exact circleMap_mem_sphere 0 zero_le_one _
  · intro z hz; have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    set θ := toIcoMod Real.two_pi_pos 0 (Complex.arg z)
    have hθ_mem : θ ∈ Ico 0 (2 * Real.pi) := by
      simpa [θ, zero_add] using toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) (Complex.arg z)
    refine ⟨θ / (2 * Real.pi), ⟨div_nonneg hθ_mem.1 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).mpr hθ_mem.2.le⟩, ?_⟩
    rw [toComplex_comp_unitCircleCurve_eq, Function.comp_apply]
    have hmul : AffineMap.lineMap (0 : ℝ) (2 * Real.pi) (θ / (2 * Real.pi)) = θ := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, smul_eq_mul]
      exact div_mul_cancel₀ θ Real.two_pi_pos.ne'
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ = Complex.arg z + k * (2 * Real.pi) :=
      ⟨-(toIcoDiv Real.two_pi_pos 0 (Complex.arg z)), by
        simp [θ, toIcoMod, zsmul_eq_mul, sub_eq_add_neg, neg_mul]⟩
    have hper : circleMap 0 1 θ = circleMap 0 1 (Complex.arg z) := by
      rw [hk]; simpa [mul_comm (k : ℝ)] using (periodic_circleMap 0 1).int_mul k (Complex.arg z)
    rw [hmul, hper, circleMap, zero_add, Complex.ofReal_one, one_mul]
    have hexp := Complex.norm_mul_exp_arg_mul_I z; rwa [hnorm, Complex.ofReal_one, one_mul] at hexp

/-- **Concrete joint non-vacuity witness for `planarNewtonianPotential_eq_rescaled_boundary_flux`.**
For `Δ = Metric.ball (1 : ℂ) 2` (`C = 1`, `R = 2`), `f ≡ 1`, `u'(z) = (1 / 4) ‖z‖²`, unit circle
`γ'`, and `x = 1`, all hypotheses and conclusions hold simultaneously. -/
theorem planarNewtonianPotential_eq_rescaled_boundary_flux_witness :
    let C : ℂ := 1; let R : ℝ := 2; let Δ : Set ℂ := Metric.ball (1 : ℂ) 2
    let γ' : ℝ → ℂ := BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve
    let a : ℝ := 0; let b : ℝ := 1; let U' : Set ℂ := Set.univ
    let f : ℂ → ℝ := fun _ ↦ 1; let u' : ℂ → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2; let x : ℂ := 1
    (0 < R) ∧ MeasurableSet Δ ∧ a < b ∧ AbsolutelyContinuousOnInterval γ' a b ∧
      γ' a = γ' b ∧ InjOn γ' (Ico a b) ∧ TauCeti.Contour.jordanSign γ' a b = 1 ∧
      IsOpen U' ∧ TauCeti.filledHull (γ' '' uIcc a b) ⊆ U' ∧ ContDiffOn ℝ 2 u' U' ∧
      boundingDiskMap C R '' Δ = TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b) ∧
      boundingDiskMap C R x ∉ γ' '' uIcc a b ∧ IntegrableOn f Δ ∧
      IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) Δ ∧
      (∀ y' ∈ TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b),
        Laplacian.laplacian u' y' = f (boundingDiskMapInv C R y')) ∧
      planarNewtonianPotential Δ f x = R ^ 2 *
        ((TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b)).indicator u'
            (boundingDiskMap C R x) +
          (∫ t in a..b, poissonGreenBoundaryFlux u' γ' (boundingDiskMap C R x) t) +
          ((1 / (2 * Real.pi)) * Real.log R) *
            ∫ t in a..b, fderiv ℝ u' (γ' t) (-Complex.I * deriv γ' t)) := by
  intro C R Δ γ' a b U' f u' x
  have hR : 0 < R := by norm_num [R]
  have hΔ : MeasurableSet Δ := measurableSet_ball
  have hab : a < b := zero_lt_one
  have hγ' : AbsolutelyContinuousOnInterval γ' a b := by
    dsimp only [γ', a, b]; rw [toComplex_comp_unitCircleCurve_eq]
    exact TauCeti.absolutelyContinuousOnInterval_comp_lineMap_iff.mpr
      (TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi))
  have hclosed : γ' a = γ' b :=
    congrArg BoundaryElement.toComplex BoundaryElement.isClosedCurve_unitCircleCurve.endpoints_eq
  have hinj : InjOn γ' (Ico a b) := BoundaryElement.toComplex_injective.comp_injOn
    BoundaryElement.isClosedCurve_unitCircleCurve.injOn_Ico
  have hjordan : TauCeti.Contour.jordanSign γ' a b = 1 := by
    dsimp only [γ', a, b]; rw [toComplex_comp_unitCircleCurve_eq,
      (TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0
        (2 * Real.pi)).jordanSign_comp_lineMap, TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero]
  have hU' : IsOpen U' := isOpen_univ
  have hregion : TauCeti.filledHull (γ' '' uIcc a b) ⊆ U' := subset_univ _
  have hu' : ContDiffOn ℝ 2 u' U' := (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
  have hfilled : TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b) =
      Metric.ball (0 : ℂ) 1 := by
    dsimp only [γ', a, b]; rw [image_unitCircleCurve_uIcc_eq_sphere,
      TauCeti.filledHull_sphere (0 : ℂ) zero_le_one, Metric.closedBall_sdiff_sphere]
  have himg_ball : boundingDiskMap C R '' Δ = Metric.ball (0 : ℂ) 1 := by
    ext w; simp only [mem_image, Metric.mem_ball, dist_eq_norm, sub_zero, C, R, Δ]; constructor
    · rintro ⟨z, hz, rfl⟩; rw [boundingDiskMap_def, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]; linarith
    · intro hw; refine ⟨boundingDiskMapInv 1 2 w, ?_,
        boundingDiskMap_boundingDiskMapInv (by norm_num) w⟩
      rw [boundingDiskMapInv_def, add_sub_cancel_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]; linarith
  have himg : boundingDiskMap C R '' Δ =
      TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b) := himg_ball.trans hfilled.symm
  have hx' : boundingDiskMap C R x ∉ γ' '' uIcc a b := by
    dsimp only [γ', a, b]; rw [show boundingDiskMap C R x = 0 by simp [C, R, x],
      image_unitCircleCurve_uIcc_eq_sphere]; simp
  have hf : IntegrableOn f Δ := by simpa [f, Δ] using (integrableOn_const (C := (1 : ℝ))
    (μ := volume) (s := Metric.ball (1 : ℂ) 2) (hs := measure_ball_lt_top.ne))
  have hGf : IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) Δ := by
    have hball : IntegrableOn TauCeti.planarNewtonianKernel (Metric.ball (0 : ℂ) 2) :=
      (TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) 2)).mono_set Metric.ball_subset_closedBall
    have hpre : (fun y : ℂ ↦ -(y + (-1 : ℂ))) ⁻¹' Metric.ball (0 : ℂ) 2 =
        Metric.ball (1 : ℂ) 2 := by
      ext y; simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero, norm_neg]
      rw [show y + (-1 : ℂ) = y - 1 from sub_eq_add_neg y 1]
    have hmp : MeasurePreserving (fun y : ℂ ↦ -(y + (-1 : ℂ))) volume volume :=
      (Measure.measurePreserving_neg volume).comp (measurePreserving_add_right volume (-1 : ℂ))
    have hemb : MeasurableEmbedding (fun y : ℂ ↦ -(y + (-1 : ℂ))) := ((Homeomorph.addRight
      (-1 : ℂ)).trans (Homeomorph.neg ℂ)).toMeasurableEquiv.measurableEmbedding
    have hcomp := (hmp.integrableOn_comp_preimage hemb).mpr hball
    rw [hpre] at hcomp; refine hcomp.neg.congr_fun (fun y _ ↦ ?_) hΔ
    dsimp only [Function.comp_apply, Pi.neg_apply, x, f]
    rw [planarPoissonGreenC_eq_neg_planarNewtonianKernel, mul_one]; congr 2; ring
  have hΔu : ∀ y' ∈ TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b),
      Laplacian.laplacian u' y' = f (boundingDiskMapInv C R y') := fun y' _ ↦ by
    have hsmul : Laplacian.laplacian u' y' =
        (1 / 4 : ℝ) • Laplacian.laplacian (fun w : ℂ ↦ ‖w‖ ^ 2) y' :=
      InnerProductSpace.laplacian_smul (1 / 4 : ℝ) (contDiff_norm_sq ℝ).contDiffAt
    rw [hsmul, TauCeti.laplacian_norm_sq, Complex.finrank_real_complex, smul_eq_mul]; norm_num [f]
  exact ⟨hR, hΔ, hab, hγ', hclosed, hinj, hjordan, hU', hregion, hu', himg, hx', hf, hGf, hΔu,
    planarNewtonianPotential_eq_rescaled_boundary_flux hR hΔ hab hγ' hclosed hinj hjordan hU'
      hregion hu' himg hx' hf hGf hΔu⟩

end RescaledBoundaryFluxWitness

end Papers.arxiv_2208_10443
