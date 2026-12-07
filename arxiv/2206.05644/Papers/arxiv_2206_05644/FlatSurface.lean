module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ildebrando Magnani, "Monte Carlo with Soft
   Constraints: the Surface Augmented Sampler", arXiv:2206.05644 (v4),
   https://arxiv.org/abs/2206.05644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05644.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Flat-Surface Scaling and Exact Detailed Balance

Formalization of Section 3 (including Section 3.1) of Ildebrando Magnani's *Surface Augmented
Sampler* (`arXiv:2206.05644v4`): linear constraint maps $q(x) = A^T x$, tangent and normal
subspaces on flat constraints, multivariate positive-definite Gaussian integration and the
normal-subspace normalizing constant $Z_\varepsilon = \sqrt{(2\pi)^m \varepsilon^{2m} / \det(A^T
A)}$,
general and concrete counterexamples showing non-integrability over the full ambient space
$\mathbb{R}^{d_a}$ when $m < d_a$, the one-step reverse Newton projection, and exact Off/On
detailed balance with $100\%$ acceptance probability on flat constraint surfaces.

## Main declarations

* `Papers.arxiv_2206_05644.linearConstraint`: the linear constraint map
  $q(x) = A^T x$ (Equation (3.2)), with `jacobianTranspose_linearConstraint`,
  `mem_constraintSurface_linearConstraint_iff`, `tangentSubspace_linearConstraint_eq`, and
  `normalSubspace_linearConstraint_eq_colSpan`.
* `Papers.arxiv_2206_05644.integral_gaussian_posDef`: multivariate Gaussian integral
  $\int_{\mathbb{R}^m} \exp(-u^T G u / (2\varepsilon^2))\,du =
  \sqrt{(2\pi)^m \varepsilon^{2m} / \det G}$ for positive definite $G$.
* `Papers.arxiv_2206_05644.flat_normalSubspace_normalizingConst`,
  `Papers.arxiv_2206_05644.flat_normalOrthonormal_normalizingConst`: repaired normal-subspace
  normalizing constant $Z_\varepsilon$ (Equation (3.4)), both in Gram coordinates and by
  integrating `softDensity` over the orthonormal normal subspace spanned by `D.U`.
* `Papers.arxiv_2206_05644.flat_ambient_gaussian_not_integrable_of_lt`,
  `Papers.arxiv_2206_05644.flat_ambient_gaussian_not_integrable`: ambient non-integrability
  whenever $m < d_a$ and concrete $(d_a, m) = (2, 1)$ counterexample for $A = (1, 0)^T$.
* `Papers.arxiv_2206_05644.flat_newton_projection_step`,
  `Papers.arxiv_2206_05644.flat_surface_detailedBalance`,
  `Papers.arxiv_2206_05644.flat_surface_detailedBalance_of_newtonProj`,
  `Papers.arxiv_2206_05644.flat_surface_accept_eq_one`,
  `Papers.arxiv_2206_05644.flat_surface_joint_witness`: one-step Newton projection, exact
  Off/On detailed balance (Equations (3.1) and (3.6)–(3.11)), $100\%$ acceptance probability, and
  a non-diagonal $2 \times 1$ witness.

## Source correspondence

* `arXiv:2206.05644v4`, Section 3 and Section 3.1 (Equations (3.1)–(3.11)).

## Formalization notes

* Equation (3.4) states $Z_\varepsilon = \sqrt{(2\pi)^m \varepsilon^{2m} / \det(A^T A)}$ as the
  normalizing constant of the degenerate ambient density $\exp(-x^T A A^T x / (2\varepsilon^2))\,dx$
  on $\mathbb{R}^{d_a}$; when $m < d_a$, that ambient density is constant along
  $\ker(A^T) \neq \{0\}$ and is not Lebesgue-integrable on $\mathbb{R}^{d_a}$.
  `flat_normalSubspace_normalizingConst` and `flat_normalOrthonormal_normalizingConst` state the
  repaired $m$-dimensional normal-subspace integral, while
  `flat_ambient_gaussian_not_integrable_of_lt` and `flat_ambient_gaussian_not_integrable` establish
  ambient non-integrability for all $m < d_a$ and in $(d_a, m) = (2, 1)$. See
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Function InnerProductSpace Matrix

namespace Papers.arxiv_2206_05644

/-! ### 1. Linear Constraint Functions and Their Jacobians -/

/-- Linear constraint function $q(x) = A^T x$ defining a flat constraint subspace
$S = \{x \in \mathbb{R}^{d_a} \mid A^T x = 0\}$ (Equation (3.2)). -/
noncomputable def linearConstraint {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d_a)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)

theorem linearConstraint_def {d_a m : ℕ} (A : Matrix (Fin d_a) (Fin m) ℝ) :
    linearConstraint A = fun x ↦ WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp) := by
  ext x; rw [linearConstraint]

@[simp]
theorem linearConstraint_apply {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    linearConstraint A x = WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp) := by
  rw [linearConstraint]

private noncomputable def linearConstraintLinearMap {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin d_a) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun := linearConstraint A
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]

private lemma fderiv_linearConstraint {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    fderiv ℝ (linearConstraint A) x =
      (linearConstraintLinearMap A).toContinuousLinearMap := by
  have hfun : linearConstraint A = ⇑(linearConstraintLinearMap A).toContinuousLinearMap := rfl
  rw [hfun, ContinuousLinearMap.fderiv]

/-- The transposed Jacobian $\nabla q(x)$ of the linear constraint $q(x) = A^T x$ equals $A$
at every point $x \in \mathbb{R}^{d_a}$. -/
@[simp]
theorem jacobianTranspose_linearConstraint {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    jacobianTranspose (linearConstraint A) x = A := by
  ext j i
  rw [jacobianTranspose_apply, fderiv_linearConstraint]
  change (Aᵀ *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = A j i
  simp [Matrix.mulVec, dotProduct]

/-- Membership on the flat constraint surface $S = \{x \mid q(x) = 0\}$ for $q(x) = A^T x$. -/
theorem mem_constraintSurface_linearConstraint_iff {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    x ∈ constraintSurface (linearConstraint A) ↔ Aᵀ *ᵥ x.ofLp = 0 := by
  rw [mem_constraintSurface_iff, linearConstraint_apply]
  exact ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩

/-- Membership in the Regime 2 set $\Omega_2 = S$ for $q(x) = A^T x$. -/
theorem mem_onConstraintSet_linearConstraint_iff {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    x ∈ onConstraintSet (linearConstraint A) ↔ Aᵀ *ᵥ x.ofLp = 0 := by
  rw [onConstraintSet_def, mem_constraintSurface_linearConstraint_iff]

/-- Membership in the Regime 1 set $\Omega_1 = S^c$ for $q(x) = A^T x$. -/
theorem mem_offConstraintSet_linearConstraint_iff {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    x ∈ offConstraintSet (linearConstraint A) ↔ Aᵀ *ᵥ x.ofLp ≠ 0 := by
  rw [offConstraintSet_def, Set.mem_compl_iff, mem_constraintSurface_linearConstraint_iff]

/-- Quadratic expansion $U(x) = \|A^T x\|^2 = x^T A A^T x$ of the soft potential
(Equation (3.3)). -/
theorem softPotential_linearConstraint_eq_quadratic {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    softPotential (linearConstraint A) x = dotProduct x.ofLp ((A * Aᵀ) *ᵥ x.ofLp) := by
  rw [softPotential_apply, linearConstraint_apply, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show (∑ i : Fin m, (Aᵀ *ᵥ x.ofLp) i ^ 2) = dotProduct (Aᵀ *ᵥ x.ofLp) (Aᵀ *ᵥ x.ofLp) from
    by simp [dotProduct, sq], ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

/-- For a linear constraint $q(x) = A^T x$, the tangent subspace $\mathcal{T}_x = \ker(A^T)$
coincides with the constraint surface $S = \{v \mid A^T v = 0\}$ (Section 3.1). -/
theorem tangentSubspace_linearConstraint_eq {d_a m : ℕ}
    (A : Matrix (Fin d_a) (Fin m) ℝ) :
    (tangentSubspace A : Set (EuclideanSpace ℝ (Fin d_a))) =
      constraintSurface (linearConstraint A) := by
  ext v
  rw [SetLike.mem_coe, mem_tangentSubspace_iff, mem_constraintSurface_linearConstraint_iff]

/-- For a full-column-rank matrix $A$ ($A^T A \succ 0$), the normal subspace
$\mathcal{N}_x = \mathcal{T}_x^\perp$ equals the column space $\mathrm{col}(A)$
(Section 3.1). -/
theorem normalSubspace_linearConstraint_eq_colSpan {d_a m : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} (hA : (Aᵀ * A).PosDef)
    (v : EuclideanSpace ℝ (Fin d_a)) :
    v ∈ normalSubspace A ↔ ∃ u : Fin m → ℝ, v.ofLp = A *ᵥ u := by
  have hcol : ∀ u : Fin m → ℝ, WithLp.toLp 2 (A *ᵥ u) ∈ normalSubspace A := by
    intro u; rw [normalSubspace_def, Submodule.mem_orthogonal]; intro w hw
    rw [mem_tangentSubspace_iff] at hw
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    change dotProduct (A *ᵥ u) w.ofLp = 0
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hw, dotProduct_zero]
  constructor
  · intro hv
    let u : Fin m → ℝ := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ v.ofLp)
    let p : EuclideanSpace ℝ (Fin d_a) := WithLp.toLp 2 (A *ᵥ u)
    have hmul_inv : (Aᵀ * A) * (Aᵀ * A)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mp hA.isUnit)
    have hker : v - p ∈ tangentSubspace A := by
      rw [mem_tangentSubspace_iff, WithLp.ofLp_sub, Matrix.mulVec_sub]
      have hAp : Aᵀ *ᵥ p.ofLp = Aᵀ *ᵥ v.ofLp := by
        dsimp [p, u]
        rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul_inv,
          Matrix.one_mulVec]
      rw [hAp, sub_self]
    have horth : v - p ∈ (tangentSubspace A)ᗮ := by
      have hp := hcol u; rw [normalSubspace_def] at hv hp
      exact (tangentSubspace A)ᗮ.sub_mem hv hp
    rw [Submodule.mem_orthogonal] at horth
    have hzero : v - p = 0 := inner_self_eq_zero.mp (horth (v - p) hker)
    exact ⟨u, by simpa [p] using congrArg WithLp.ofLp (sub_eq_zero.mp hzero)⟩
  · rintro ⟨u, hu⟩
    have hv : v = WithLp.toLp 2 (A *ᵥ u) := by ext i; exact congrFun hu i
    rw [hv]; exact hcol u

/-! ### 2. Positive-Definite Gaussian Integral and Normal-Subspace Normalizing Constant -/

private lemma eigenvalues_pos_of_posDef {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (i : Fin m) :
    0 < hG.isHermitian.eigenvalues i := by
  have hv_ne : (⇑(hG.isHermitian.eigenvectorBasis i) : Fin m → ℝ) ≠ 0 := by
    intro h0; have hnorm := hG.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hbasis0 : hG.isHermitian.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
    simp [hbasis0] at hnorm
  rw [hG.isHermitian.eigenvalues_eq i, RCLike.re_to_real]
  exact hG.dotProduct_mulVec_pos hv_ne

private lemma unitaryGroup_transpose_mul_self {m : ℕ}
    (U : Matrix.unitaryGroup (Fin m) ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma orthogonal_integral_comp {m : ℕ}
    (U : Matrix.unitaryGroup (Fin m) ℝ) (g : (Fin m → ℝ) → ℝ) :
    ∫ z : Fin m → ℝ, g ((U : Matrix (Fin m) (Fin m) ℝ) *ᵥ z) = ∫ u : Fin m → ℝ, g u := by
  let Umat : Matrix (Fin m) (Fin m) ℝ := U
  have hU_orth : Umatᵀ * Umat = 1 := unitaryGroup_transpose_mul_self U
  have hdet_sq : Umat.det ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← Matrix.det_transpose Umat]
    rw [← Matrix.det_mul, hU_orth, Matrix.det_one]
  have hdet_abs : |Umat.det| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hdet_sq, one_pow])
  have hlin_det : LinearMap.det (Matrix.toLin' Umat) ≠ 0 := by
    rw [LinearMap.det_toLin']; intro h0; simp [h0] at hdet_abs
  have hmp : MeasurePreserving (Matrix.toLin' Umat)
      (volume : Measure (Fin m → ℝ)) (volume : Measure (Fin m → ℝ)) := by
    refine ⟨(Matrix.toLin' Umat).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hlin_det, LinearMap.det_toLin',
      abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul]
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { Matrix.toLin' Umat with
      invFun := fun y ↦ Umatᵀ *ᵥ y
      left_inv := fun z ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hU_orth]
      right_inv := fun y ↦ by
        simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hU_orth] }
  let he := e.toContinuousLinearEquiv.toHomeomorph
  exact (show MeasurePreserving he volume volume from hmp).integral_comp he.measurableEmbedding g

private lemma integral_fintype_prod_mul : ∀ {m : ℕ} (f : Fin m → ℝ → ℝ),
    (∫ z : Fin m → ℝ, ∏ i : Fin m, f i (z i)) = ∏ i : Fin m, ∫ t : ℝ, f i t
  | 0, _ => by
    have huniv : (volume : Measure (Fin 0 → ℝ)) univ = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
    simp [huniv, Measure.real_def]
  | k + 1, f => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hcomp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).integral_comp
      e.measurableEmbedding (fun p : ℝ × (Fin k → ℝ) ↦ f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j))
    have hfun : ∀ z : Fin (k + 1) → ℝ,
        (∏ i : Fin (k + 1), f i (z i)) = f 0 (e z).1 * ∏ j : Fin k, f j.succ ((e z).2 j) :=
      fun z ↦ by simp [e, Fin.prod_univ_succ, Fin.tail]
    simp_rw [hfun]
    rw [hcomp, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f 0) (fun q : Fin k → ℝ ↦ ∏ j : Fin k, f j.succ (q j)),
      integral_fintype_prod_mul, Fin.prod_univ_succ]

private lemma spectral_quadForm_eigenvectorUnitary {m : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (z : Fin m → ℝ) :
    let U : Matrix (Fin m) (Fin m) ℝ := hG.isHermitian.eigenvectorUnitary
    dotProduct (U *ᵥ z) (G *ᵥ (U *ᵥ z)) =
      ∑ i : Fin m, hG.isHermitian.eigenvalues i * z i ^ 2 := by
  intro U
  have hU_orth : Uᵀ * U = 1 := unitaryGroup_transpose_mul_self hG.isHermitian.eigenvectorUnitary
  have hspec : G = U * Matrix.diagonal hG.isHermitian.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.isHermitian.spectral_theorem
  have hUz : Uᵀ *ᵥ (U *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hU_orth, Matrix.one_mulVec]
  calc dotProduct (U *ᵥ z) (G *ᵥ (U *ᵥ z))
      = dotProduct (U *ᵥ z) (U *ᵥ (Matrix.diagonal hG.isHermitian.eigenvalues *ᵥ z)) := by
        nth_rw 1 [hspec]; simp only [← Matrix.mulVec_mulVec, hUz]
    _ = dotProduct z (Matrix.diagonal hG.isHermitian.eigenvalues *ᵥ z) := by
        rw [← Matrix.dotProduct_transpose_mulVec, hUz, dotProduct_comm]
    _ = ∑ i : Fin m, hG.isHermitian.eigenvalues i * z i ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma prod_sqrt_eq_sqrt_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, Real.sqrt (a i) = Real.sqrt (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)),
      ← Real.sqrt_mul (ha x (Finset.mem_insert_self x s))]

/-- Multivariate Gaussian integral for any real symmetric positive-definite precision matrix $G$:
$$\int_{\mathbb{R}^m} \exp\!\left(-\frac{u^T G u}{2\varepsilon^2}\right) du
  = \sqrt{\frac{(2\pi)^m \varepsilon^{2m}}{\det G}}.$$ -/
theorem integral_gaussian_posDef {m : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∫ u : Fin m → ℝ, Real.exp (-dotProduct u (G *ᵥ u) / (2 * ε ^ 2)) =
      Real.sqrt ((2 * Real.pi) ^ m * ε ^ (2 * m) / Matrix.det G) := by
  let Uu := hG.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin m) (Fin m) ℝ := Uu
  let lam : Fin m → ℝ := hG.isHermitian.eigenvalues
  rw [(orthogonal_integral_comp Uu
    (fun u : Fin m → ℝ ↦ Real.exp (-dotProduct u (G *ᵥ u) / (2 * ε ^ 2)))).symm]
  have hintegrand :
      (fun z : Fin m → ℝ ↦ Real.exp (-dotProduct (U *ᵥ z) (G *ᵥ (U *ᵥ z)) / (2 * ε ^ 2))) =
        fun z : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-(lam i / (2 * ε ^ 2)) * z i ^ 2) := by
    ext z; rw [spectral_quadForm_eigenvectorUnitary hG z, ← Real.exp_sum]
    congr 1; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hintegrand, integral_fintype_prod_mul
    (fun (i : Fin m) (t : ℝ) ↦ Real.exp (-(lam i / (2 * ε ^ 2)) * t ^ 2))]
  have h1d : ∀ i : Fin m, (∫ t : ℝ, Real.exp (-(lam i / (2 * ε ^ 2)) * t ^ 2)) =
      Real.sqrt (2 * Real.pi * ε ^ 2 / lam i) := fun i ↦ by
    rw [integral_gaussian (lam i / (2 * ε ^ 2))]; congr 1; field_simp
  simp_rw [h1d]
  rw [prod_sqrt_eq_sqrt_prod _ _
    (fun i _ ↦ div_nonneg (by positivity) (eigenvalues_pos_of_posDef hG i).le)]
  congr 1; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  have hdet : Matrix.det G = ∏ i : Fin m, lam i := by
    simpa [lam] using hG.isHermitian.det_eq_prod_eigenvalues
  rw [← hdet, mul_pow, ← pow_mul]

/-- Normal-subspace normalizing constant $Z_\varepsilon$ (Equation (3.4) repaired): when
$A \in \mathbb{R}^{d_a \times m}$ has full column rank ($A^T A \succ 0$), integrating the normal
Gaussian density over the $m$-dimensional normal coordinate space $\mathbb{R}^m$ yields
$Z_\varepsilon = \sqrt{(2\pi)^m \varepsilon^{2m} / \det(A^T A)}$. -/
theorem flat_normalSubspace_normalizingConst {d_a m : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} (hA : (Aᵀ * A).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∫ u : Fin m → ℝ, Real.exp (-dotProduct u ((Aᵀ * A) *ᵥ u) / (2 * ε ^ 2)) =
      Real.sqrt ((2 * Real.pi) ^ m * ε ^ (2 * m) / Matrix.det (Aᵀ * A)) :=
  integral_gaussian_posDef hA hε

private lemma diagonal_posDef {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · simp only [star_trivial, Matrix.mulVec_diagonal]; rw [mul_left_comm]
    exact mul_nonneg (hd j).le (mul_self_nonneg (x j))
  · simp only [star_trivial, Matrix.mulVec_diagonal]; rw [mul_left_comm]
    exact mul_pos (hd i) (mul_self_pos.mpr hi)

private lemma transpose_mul_self_eq_svd {d_a m : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} {D : Matrix.CompactSVD d_a m m}
    (hD : D.IsCompactSVD A) :
    Aᵀ * A = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
      = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
        rw [Matrix.diagonal_mul_diagonal]; congr 3; funext i; exact (sq (D.s i)).symm

private lemma transpose_mul_self_posDef {d_a m : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} {D : Matrix.CompactSVD d_a m m}
    (hD : D.IsCompactSVD A) (hs : ∀ i, 0 < D.s i) :
    (Aᵀ * A).PosDef := by
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hunit : IsUnit D.V := ⟨⟨D.V, D.Vᵀ, mul_eq_one_comm.mp hV, hV⟩, rfl⟩
  rw [transpose_mul_self_eq_svd hD]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr
      (diagonal_posDef fun i ↦ sq_pos_of_pos (hs i))

private lemma transpose_mul_self_det_pos {d_a m : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} {D : Matrix.CompactSVD d_a m m}
    (hD : D.IsCompactSVD A) (hs : ∀ i, 0 < D.s i) :
    0 < Matrix.det (Aᵀ * A) :=
  (transpose_mul_self_posDef hD hs).det_pos

/-- Normal-subspace normalizing constant $Z_\varepsilon$ evaluated directly on the soft-constraint
density `softDensity (linearConstraint A) ε` over the $m$-dimensional normal subspace
parameterized by the orthonormal basis $D.U$ (Equation (3.4) repaired). -/
theorem flat_normalOrthonormal_normalizingConst {d_a m : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} {D : Matrix.CompactSVD d_a m m}
    (hD : D.IsCompactSVD A) (hs : ∀ i, 0 < D.s i) {ε : ℝ} (hε : 0 < ε) :
    ∫ u : Fin m → ℝ, softDensity (linearConstraint A) ε (WithLp.toLp 2 (D.U *ᵥ u)) =
      Real.sqrt ((2 * Real.pi) ^ m * ε ^ (2 * m) / Matrix.det (Aᵀ * A)) := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hconj : D.Uᵀ * (A * Aᵀ) * D.U = Matrix.diagonal (fun i ↦ D.s i ^ 2) := by
    rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * (Matrix.diagonal D.s * D.Uᵀ))) * D.U
        = (D.Uᵀ * D.U) * Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal D.s *
            (D.Uᵀ * D.U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal D.s * Matrix.diagonal D.s := by
          rw [hU, hV, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.diagonal (fun i ↦ D.s i ^ 2) := by
          rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact (sq (D.s i)).symm
  have hintegrand :
      (fun u : Fin m → ℝ ↦ softDensity (linearConstraint A) ε (WithLp.toLp 2 (D.U *ᵥ u))) =
      fun u : Fin m → ℝ ↦
        Real.exp (-dotProduct u (Matrix.diagonal (fun i ↦ D.s i ^ 2) *ᵥ u) / (2 * ε ^ 2)) := by
    ext u
    rw [softDensity_apply, softPotential_linearConstraint_eq_quadratic, WithLp.ofLp_toLp,
      dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hconj]
  have hdet_eq : Matrix.det (Aᵀ * A) = ∏ i : Fin m, D.s i ^ 2 := by
    rw [transpose_mul_self_eq_svd hD, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, mul_eq_one_comm.mp hV, Matrix.det_one, one_mul, Matrix.det_diagonal]
  rw [hintegrand, integral_gaussian_posDef (diagonal_posDef fun i ↦ sq_pos_of_pos (hs i)) hε,
    Matrix.det_diagonal, hdet_eq]

private lemma not_integrable_of_shift_invariant {d_a : ℕ}
    {f : (Fin d_a → ℝ) → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR_pos : 0 < R) (hR_sub : ∀ x ∈ Metric.ball 0 R, c₀ ≤ f x)
    {v₀ : Fin d_a → ℝ} (hv₀_norm : ‖v₀‖ = 1)
    (hf_shift : ∀ (c : ℝ) (x : Fin d_a → ℝ), f (x + c • v₀) = f x) :
    ¬ MeasureTheory.Integrable f ∧ ∫ x : Fin d_a → ℝ, f x = 0 := by
  let B : ℕ → Set (Fin d_a → ℝ) := fun k ↦ Metric.ball (((k : ℝ) * (2 * R)) • v₀) R
  have hB_meas : ∀ k, MeasurableSet (B k) := fun _ ↦ Metric.isOpen_ball.measurableSet
  have hB_disj : Pairwise (Disjoint on B) := by
    intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    simp only [B, Metric.mem_ball] at hx₁ hx₂
    have htri := lt_of_le_of_lt (dist_triangle_left _ _ x) (add_lt_add hx₁ hx₂)
    rw [dist_eq_norm, ← sub_smul, norm_smul, hv₀_norm, mul_one, Real.norm_eq_abs, ← sub_mul,
      abs_mul, abs_of_pos (mul_pos two_pos hR_pos)] at htri
    have hge : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hne))
    nlinarith
  have hB_vol : ∀ k, volume (B k) = volume (Metric.ball (0 : Fin d_a → ℝ) R) := fun k ↦ by
    have hpre : (fun x ↦ x + (-(((k : ℝ) * (2 * R)) • v₀))) ⁻¹' Metric.ball 0 R = B k := by
      ext x; simp [B, dist_eq_norm, sub_eq_add_neg]
    rw [← hpre, measure_preimage_add_right]
  have hball_pos : 0 < (volume : Measure (Fin d_a → ℝ)) (Metric.ball 0 R) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hR_pos)
  have hnot_int : ¬ MeasureTheory.Integrable f := by
    intro hint
    have htop : (∑' _ : ℕ, ENNReal.ofReal c₀ *
        (volume : Measure (Fin d_a → ℝ)) (Metric.ball 0 R)) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero
        (mul_ne_zero (ENNReal.ofReal_pos.mpr hc₀).ne' hball_pos.ne')
    have hlin_top : (∫⁻ x : Fin d_a → ℝ, ENNReal.ofReal (f x)) = ⊤ := by
      rw [eq_top_iff, ← htop]
      calc
        (∑' _ : ℕ, ENNReal.ofReal c₀ * (volume : Measure (Fin d_a → ℝ)) (Metric.ball 0 R))
            = ∑' k : ℕ, ∫⁻ _ in B k, ENNReal.ofReal c₀ :=
              tsum_congr fun k ↦ by rw [setLIntegral_const, hB_vol k]
        _ ≤ ∑' k : ℕ, ∫⁻ x in B k, ENNReal.ofReal (f x) := by
              refine tsum_le_tsum fun k ↦ setLIntegral_mono' (hB_meas k) fun x hx ↦
                ENNReal.ofReal_le_ofReal ?_
              have hle := hR_sub _ (by simpa [B, dist_eq_norm] using hx)
              rwa [← hf_shift ((k : ℝ) * (2 * R)) (x - ((k : ℝ) * (2 * R)) • v₀),
                sub_add_cancel] at hle
        _ = ∫⁻ x in ⋃ k : ℕ, B k, ENNReal.ofReal (f x) := (lintegral_iUnion hB_meas hB_disj _).symm
        _ ≤ ∫⁻ x : Fin d_a → ℝ, ENNReal.ofReal (f x) := setLIntegral_le_lintegral _ _
    have hfin : (∫⁻ x : Fin d_a → ℝ, ENNReal.ofReal (f x)) < ⊤ :=
      hint.hasFiniteIntegral.trans_eq' <| lintegral_congr fun x ↦ by
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg x)]
    exact lt_irrefl ⊤ (hlin_top ▸ hfin)
  exact ⟨hnot_int, MeasureTheory.integral_undef hnot_int⟩

/-- **General ambient non-integrability (Equation (3.4) discrepancy)**: for any $m < d_a$, any
$A \in \mathbb{R}^{d_a \times m}$, and any $\varepsilon > 0$, $\ker(A^T)$ has dimension at least
$1$, so the ambient soft-constraint density is invariant along a unit null vector and is not
Lebesgue-integrable on $\mathbb{R}^{d_a}$ (its Bochner integral equals $0$). -/
theorem flat_ambient_gaussian_not_integrable_of_lt {d_a m : ℕ} (hm : m < d_a)
    (A : Matrix (Fin d_a) (Fin m) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ¬ MeasureTheory.Integrable
        (fun x : Fin d_a → ℝ ↦ softDensity (linearConstraint A) ε (WithLp.toLp 2 x)) ∧
      ∫ x : Fin d_a → ℝ, softDensity (linearConstraint A) ε (WithLp.toLp 2 x) = 0 := by
  let f : (Fin d_a → ℝ) → ℝ := fun x ↦ softDensity (linearConstraint A) ε (WithLp.toLp 2 x)
  have hf_eq : ∀ x : Fin d_a → ℝ,
      f x = Real.exp (-(∑ i : Fin m, (∑ j : Fin d_a, A j i * x j) ^ 2) / (2 * ε ^ 2)) := by
    intro x
    simp only [f, softDensity_apply, softPotential_apply, linearConstraint_apply,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ by rw [hf_eq]; exact Real.exp_nonneg _
  let C : ℝ := (∑ i : Fin m, (∑ j : Fin d_a, |A j i|) ^ 2) + 1
  have hC_pos : 0 < C := by positivity
  let R : ℝ := ε / Real.sqrt C
  have hR_pos : 0 < R := div_pos hε (Real.sqrt_pos.mpr hC_pos)
  have hR_sub : ∀ x ∈ Metric.ball (0 : Fin d_a → ℝ) R, Real.exp (-1 / 2) ≤ f x := by
    intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx
    have hrow : ∀ i : Fin m, (∑ j : Fin d_a, A j i * x j) ^ 2 ≤
        (∑ j : Fin d_a, |A j i|) ^ 2 * R ^ 2 := fun i ↦ by
      have habs : |∑ j : Fin d_a, A j i * x j| ≤ (∑ j : Fin d_a, |A j i|) * R := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x j).trans hx.le) (abs_nonneg _)
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (mul_pow _ _ _)
    have hsum_le : ∑ i : Fin m, (∑ j : Fin d_a, A j i * x j) ^ 2 ≤ ε ^ 2 := calc
      ∑ i : Fin m, (∑ j : Fin d_a, A j i * x j) ^ 2
          ≤ ∑ i : Fin m, (∑ j : Fin d_a, |A j i|) ^ 2 * R ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hrow i
      _ ≤ C * R ^ 2 := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg R)
      _ = ε ^ 2 := by
            dsimp [R]; rw [div_pow, Real.sq_sqrt hC_pos.le, mul_div_cancel₀ _ hC_pos.ne']
    rw [hf_eq]; refine Real.exp_le_exp.mpr ?_
    have hdiv : -(ε ^ 2) / (2 * ε ^ 2) ≤
        -(∑ i : Fin m, (∑ j : Fin d_a, A j i * x j) ^ 2) / (2 * ε ^ 2) :=
      div_le_div_of_nonneg_right (neg_le_neg hsum_le) (by positivity)
    have hid : -(ε ^ 2) / (2 * ε ^ 2) = -1 / 2 := by field_simp
    linarith
  let L : EuclideanSpace ℝ (Fin d_a) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
      (Aᵀ.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin d_a → ℝ)).toLinearMap)
  have hrk := LinearMap.finrank_range_add_finrank_ker L; rw [finrank_euclideanSpace_fin] at hrk
  have hr_le : Module.finrank ℝ (LinearMap.range L) ≤ m :=
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  have hfinrank_pos : 0 < Module.finrank ℝ (tangentSubspace A) := by
    rw [tangentSubspace_def A]; change 0 < Module.finrank ℝ (LinearMap.ker L); omega
  obtain ⟨w, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfinrank_pos
  have hw_ker : Aᵀ *ᵥ (w : EuclideanSpace ℝ (Fin d_a)).ofLp = 0 :=
    (mem_tangentSubspace_iff A (w : EuclideanSpace ℝ (Fin d_a))).mp w.2
  have hw_ofLp_ne : (w : EuclideanSpace ℝ (Fin d_a)).ofLp ≠ 0 := fun h0 ↦
    hw_ne (Subtype.ext (by ext i; exact congrFun h0 i))
  let v₀ : Fin d_a → ℝ := (‖(w : EuclideanSpace ℝ (Fin d_a)).ofLp‖)⁻¹ •
    (w : EuclideanSpace ℝ (Fin d_a)).ofLp
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ofLp_ne)]
  have hv₀_ker : Aᵀ *ᵥ v₀ = 0 := by rw [Matrix.mulVec_smul, hw_ker, smul_zero]
  have hf_shift : ∀ (c : ℝ) (x : Fin d_a → ℝ), f (x + c • v₀) = f x := fun c x ↦ by
    simp only [f, softDensity_apply, softPotential_apply, linearConstraint_apply,
      Matrix.mulVec_add, Matrix.mulVec_smul, hv₀_ker, smul_zero, add_zero]
  exact not_integrable_of_shift_invariant hf_nonneg (Real.exp_pos _) hR_pos hR_sub hv₀_norm
    hf_shift

/-- **Counterexample for Equation (3.4)**: for $(d_a, m) = (2, 1)$,
$A = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$ satisfies $\det(A^T A) = 1 > 0$, yet the degenerate
ambient density $\exp(-x^T A A^T x / (2\varepsilon^2))$ is constant along
$\ker(A^T) = \{0\} \times \mathbb{R}$, hence is not Lebesgue-integrable on $\mathbb{R}^2$ and
its Bochner integral equals $0 \neq \sqrt{2\pi}$. -/
theorem flat_ambient_gaussian_not_integrable :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    ¬ MeasureTheory.Integrable
        (fun x : Fin 2 → ℝ ↦ softDensity (linearConstraint A) 1 (WithLp.toLp 2 x)) ∧
      ∫ x : Fin 2 → ℝ, softDensity (linearConstraint A) 1 (WithLp.toLp 2 x) = 0 := by
  intro A; exact flat_ambient_gaussian_not_integrable_of_lt (by norm_num) A zero_lt_one

/-! ### 3. Flat-Surface Detailed Balance and 100% Acceptance Probability -/

private lemma flat_off_normal_mulVec {d_a m d : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} {T : Matrix (Fin d_a) (Fin d) ℝ}
    (hT : IsOrthonormalTangentBasis A T) {x y : EuclideanSpace ℝ (Fin d_a)}
    (hx : x ∈ onConstraintSet (linearConstraint A))
    {r_t : Fin d → ℝ} {v_n v_t : Fin d_a → ℝ}
    (hvt : v_t = T *ᵥ r_t) (hy_eq : y.ofLp = x.ofLp + v_n + v_t) :
    Aᵀ *ᵥ x.ofLp = 0 ∧ Aᵀ *ᵥ v_t = 0 ∧ Aᵀ *ᵥ y.ofLp = Aᵀ *ᵥ v_n := by
  have hx_ker : Aᵀ *ᵥ x.ofLp = 0 := (mem_onConstraintSet_linearConstraint_iff A x).mp hx
  have hvt_ker : Aᵀ *ᵥ v_t = 0 := by
    rw [hvt, Matrix.mulVec_mulVec, ((isOrthonormalTangentBasis_iff A T).mp hT).2,
      Matrix.zero_mulVec]
  refine ⟨hx_ker, hvt_ker, ?_⟩
  rw [hy_eq, Matrix.mulVec_add, Matrix.mulVec_add, hx_ker, hvt_ker, zero_add, add_zero]

/-- **One-step Newton projection for a flat constraint** (Section 3.1): solving
$q(y + A a) = 0$ gives $a = -(A^T A)^{-1} A^T y$ in one step, yielding
$y_s = y + z_{\mathrm{rev}} \in S$ with $z_{\mathrm{rev}} = A a = -v_n$,
$y_s = x + v_t$, and reverse tangent step $v_{\mathrm{rev}} = x - y_s = -v_t$. -/
theorem flat_newton_projection_step {d_a m d : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} {D : Matrix.CompactSVD d_a m m}
    (hD : D.IsCompactSVD A) (hs : ∀ i, 0 < D.s i)
    {T : Matrix (Fin d_a) (Fin d) ℝ} (hT : IsOrthonormalTangentBasis A T)
    {x y : EuclideanSpace ℝ (Fin d_a)}
    (hx : x ∈ onConstraintSet (linearConstraint A))
    {r_n : Fin m → ℝ} {r_t : Fin d → ℝ} {v_n v_t : Fin d_a → ℝ}
    (hvn : v_n = normalPseudoinverseFromSVD D *ᵥ r_n) (hvt : v_t = T *ᵥ r_t)
    (hy_eq : y.ofLp = x.ofLp + v_n + v_t) :
    let a : Fin m → ℝ := -((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y.ofLp))
    let z_rev : Fin d_a → ℝ := A *ᵥ a
    let y_s : EuclideanSpace ℝ (Fin d_a) := y + WithLp.toLp 2 z_rev
    y_s ∈ onConstraintSet (linearConstraint A) ∧ z_rev = -v_n ∧
      y_s.ofLp = x.ofLp + v_t ∧ x.ofLp - y_s.ofLp = -v_t := by
  intro a z_rev y_s
  obtain ⟨hx_ker, hvt_ker, hy_normal⟩ := flat_off_normal_mulVec hT hx hvt hy_eq
  have hV_orth : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  let u : Fin m → ℝ :=
    D.V *ᵥ (Matrix.diagonal (fun i ↦ (D.s i)⁻¹ * (D.s i)⁻¹) *ᵥ (D.Vᵀ *ᵥ r_n))
  have hdiag_inv : Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i)⁻¹ * (D.s i)⁻¹) =
      Matrix.diagonal (fun i ↦ (D.s i)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; rw [← mul_assoc, mul_inv_cancel₀ (hs i).ne', one_mul]
  have hAu : A *ᵥ u = v_n := by
    dsimp [u]
    rw [hvn, hD.2.2.2, Matrix.CompactSVD.eval_def, normalPseudoinverseFromSVD_def]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Vᵀ D.V, hV_orth, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal D.s), hdiag_inv]
  have hinv_mul : (Aᵀ * A)⁻¹ * (Aᵀ * A) = 1 := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mp (transpose_mul_self_posDef hD hs).isUnit)
  have ha_eq : a = -u := by
    dsimp [a]; rw [hy_normal, ← hAu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hinv_mul, Matrix.one_mulVec]
  have hz_rev : z_rev = -v_n := by dsimp [z_rev]; rw [ha_eq, Matrix.mulVec_neg, hAu]
  have hys_ofLp : y_s.ofLp = x.ofLp + v_t := by dsimp [y_s]; rw [hy_eq, hz_rev]; abel
  have hys_on : y_s ∈ onConstraintSet (linearConstraint A) := by
    rw [mem_onConstraintSet_linearConstraint_iff, hys_ofLp, Matrix.mulVec_add, hx_ker, hvt_ker,
      add_zero]
  exact ⟨hys_on, hz_rev, hys_ofLp, by rw [hys_ofLp]; abel⟩

/-- **Flat-surface detailed balance (Equations (3.1) and (3.6)–(3.11))**:
for a linear constraint $q(x) = A^T x$ with full-column-rank SVD $A = U \Sigma V^T$
($\sigma_i > 0$), constant orthonormal tangent basis $T$, on-surface point $x \in \Omega_2$, Off
proposal $y = x + v_n + v_t \in \Omega_1$ with $v_t = T r_t$, and reverse On tangent step
$v_{\mathrm{rev}} = -v_t$, setting $\sigma_{\mathrm{prp}} = \varepsilon$,
$\sigma_{\mathrm{tan}} = \sigma_{\mathrm{on}}$, and
$k_2 / k_1 = \lambda_{12} (2\pi)^{m/2} \varepsilon^m / \lambda_{21}$ yields exact detailed balance
$$f_2(x)\lambda_{21}(x)h_{21}(x, y) = f_1(y)\lambda_{12}(y)h_{12}(y, x).$$ -/
theorem flat_surface_detailedBalance {d_a m d : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} {D : Matrix.CompactSVD d_a m m}
    (hD : D.IsCompactSVD A) (hs : ∀ i, 0 < D.s i)
    {T : Matrix (Fin d_a) (Fin d) ℝ} (hT : IsOrthonormalTangentBasis A T)
    {x y : EuclideanSpace ℝ (Fin d_a)}
    (hx : x ∈ onConstraintSet (linearConstraint A))
    (hy : y ∈ offConstraintSet (linearConstraint A))
    {r_t : Fin d → ℝ} {v_n v_t v_rev : Fin d_a → ℝ}
    (hvt : v_t = T *ᵥ r_t) (hy_eq : y.ofLp = x.ofLp + v_n + v_t) (hvrev : v_rev = -v_t)
    {L : LabelProbs} (hlam21 : 0 < L.lam21)
    {ε σ_on σ_prp σ_tan k₁ k₂ : ℝ} (hε : 0 < ε) (hk₁ : 0 < k₁)
    (hσ_prp : σ_prp = ε) (hσ_tan : σ_tan = σ_on)
    (hk : k₂ / k₁ = L.lam12 * (2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m / L.lam21) :
    let q := linearConstraint A
    regimeTwoDensity q k₂ x *
        labelWeight L (offConstraintSet q) (onConstraintSet q) 1 0 x *
        offProposalDensity d σ_prp σ_tan (jacobianTranspose q x) v_n v_t =
      regimeOneDensity q ε k₁ y *
        labelWeight L (offConstraintSet q) (onConstraintSet q) 0 1 y *
        onProposalDensity σ_on v_rev T T := by
  intro q
  obtain ⟨_, _, hy_normal⟩ := flat_off_normal_mulVec hT hx hvt hy_eq
  rw [isOrthonormalTangentBasis_iff] at hT
  have hpot_y : softPotential q y = dotProduct v_n ((A * Aᵀ) *ᵥ v_n) := by
    rw [softPotential_linearConstraint_eq_quadratic A y, ← Matrix.mulVec_mulVec,
      ← Matrix.dotProduct_transpose_mulVec, hy_normal, Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec]
  have htan_eq : offTangentDensity d σ_tan v_t = onProposalDensity σ_on v_rev T T := by
    rw [offTangentDensity_apply, onProposalDensity_apply, hσ_tan, hvrev, dotProduct_neg,
      neg_dotProduct, neg_neg, hT.1, Matrix.det_one, mul_one]
  have hdet_cancel :
      (Matrix.det (Aᵀ * A)) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Matrix.det (Aᵀ * A)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (transpose_mul_self_det_pos hD hs), neg_add_cancel,
      Real.rpow_zero]
  have hk_mul : k₂ * L.lam21 = k₁ * L.lam12 * ((2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m) := by
    have h1 := (div_eq_div_iff hk₁.ne' hlam21.ne').mp hk; linarith
  have hden_ne : (2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne' (pow_pos hε m).ne'
  rw [regimeTwoDensity_apply, labelWeight_apply, offProposalDensity_apply,
    offNormalDensityGram_apply, regimeOneDensity_apply, labelWeight_apply, softDensity_apply,
    jacobianTranspose_linearConstraint, LabelProbs.prob_one_zero, LabelProbs.prob_zero_one]
  simp only [one_ne_zero, ↓reduceIte]
  rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, hσ_prp, hpot_y, htan_eq]
  simp only [Pi.one_apply, mul_one]
  calc
    k₂ * (Matrix.det (Aᵀ * A)) ^ (-(1 / 2 : ℝ)) * L.lam21 *
        ((Real.sqrt (Matrix.det (Aᵀ * A)) / ((2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m)) *
          Real.exp (-dotProduct v_n ((A * Aᵀ) *ᵥ v_n) / (2 * ε ^ 2)) *
          onProposalDensity σ_on v_rev T T)
        = ((Matrix.det (Aᵀ * A)) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Matrix.det (Aᵀ * A))) *
            (k₂ * L.lam21 / ((2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m)) *
            Real.exp (-dotProduct v_n ((A * Aᵀ) *ᵥ v_n) / (2 * ε ^ 2)) *
            onProposalDensity σ_on v_rev T T := by ring
    _ = _ := by rw [hdet_cancel, hk_mul, mul_div_cancel_right₀ _ hden_ne]; ring

/-- **Flat-surface detailed balance with computed one-step Newton projection**: combines
`flat_newton_projection_step` with `flat_surface_detailedBalance` so the reverse tangent step
$v_{\mathrm{rev}} = x - (y + A (-(A^T A)^{-1} A^T y))$ is derived directly from
$v_n = N r_n$ rather than assumed as a hypothesis. -/
theorem flat_surface_detailedBalance_of_newtonProj {d_a m d : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} {D : Matrix.CompactSVD d_a m m}
    (hD : D.IsCompactSVD A) (hs : ∀ i, 0 < D.s i)
    {T : Matrix (Fin d_a) (Fin d) ℝ} (hT : IsOrthonormalTangentBasis A T)
    {x y : EuclideanSpace ℝ (Fin d_a)}
    (hx : x ∈ onConstraintSet (linearConstraint A))
    (hy : y ∈ offConstraintSet (linearConstraint A))
    {r_n : Fin m → ℝ} {r_t : Fin d → ℝ} {v_n v_t : Fin d_a → ℝ}
    (hvn : v_n = normalPseudoinverseFromSVD D *ᵥ r_n) (hvt : v_t = T *ᵥ r_t)
    (hy_eq : y.ofLp = x.ofLp + v_n + v_t)
    {L : LabelProbs} (hlam21 : 0 < L.lam21)
    {ε σ_on σ_prp σ_tan k₁ k₂ : ℝ} (hε : 0 < ε) (hk₁ : 0 < k₁)
    (hσ_prp : σ_prp = ε) (hσ_tan : σ_tan = σ_on)
    (hk : k₂ / k₁ = L.lam12 * (2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m / L.lam21) :
    let q := linearConstraint A
    let v_rev := x.ofLp - (y.ofLp + A *ᵥ (-((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y.ofLp))))
    regimeTwoDensity q k₂ x *
        labelWeight L (offConstraintSet q) (onConstraintSet q) 1 0 x *
        offProposalDensity d σ_prp σ_tan (jacobianTranspose q x) v_n v_t =
      regimeOneDensity q ε k₁ y *
        labelWeight L (offConstraintSet q) (onConstraintSet q) 0 1 y *
        onProposalDensity σ_on v_rev T T := by
  intro q v_rev
  have hvrev : v_rev = -v_t := by
    simpa [v_rev] using (flat_newton_projection_step hD hs hT hx hvn hvt hy_eq).2.2.2
  exact flat_surface_detailedBalance hD hs hT hx hy hvt hy_eq hvrev hlam21 hε hk₁
    hσ_prp hσ_tan hk

/-- **100% acceptance probability on flat constraint surfaces (Section 3)**:
under the flat-surface detailed balance scaling of `flat_surface_detailedBalance`, both the Off
move acceptance ratio $a_{21}(x, y)$ and the reverse On move acceptance ratio $a_{12}(y, x)$
equal $1$. -/
theorem flat_surface_accept_eq_one {d_a m d : ℕ}
    {A : Matrix (Fin d_a) (Fin m) ℝ} {D : Matrix.CompactSVD d_a m m}
    (hD : D.IsCompactSVD A) (hs : ∀ i, 0 < D.s i)
    {T : Matrix (Fin d_a) (Fin d) ℝ} (hT : IsOrthonormalTangentBasis A T)
    {x y : EuclideanSpace ℝ (Fin d_a)}
    (hx : x ∈ onConstraintSet (linearConstraint A))
    (hy : y ∈ offConstraintSet (linearConstraint A))
    {r_t : Fin d → ℝ} {v_n v_t v_rev : Fin d_a → ℝ}
    (hvt : v_t = T *ᵥ r_t) (hy_eq : y.ofLp = x.ofLp + v_n + v_t) (hvrev : v_rev = -v_t)
    {L : LabelProbs} (hlam12 : 0 < L.lam12) (hlam21 : 0 < L.lam21)
    {ε σ_on σ_prp σ_tan k₁ k₂ : ℝ} (hε : 0 < ε) (hσ_on : 0 < σ_on) (hk₁ : 0 < k₁)
    (hσ_prp : σ_prp = ε) (hσ_tan : σ_tan = σ_on)
    (hk : k₂ / k₁ = L.lam12 * (2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ m / L.lam21)
    (h : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin d_a) → ℝ)
    (hh21 : h 1 0 x y =
      offProposalDensity d σ_prp σ_tan (jacobianTranspose (linearConstraint A) x) v_n v_t)
    (hh12 : h 0 1 y x = onProposalDensity σ_on v_rev T T) :
    let q := linearConstraint A
    let f : Fin 2 → EuclideanSpace ℝ (Fin d_a) → ℝ :=
      fun i z ↦ if i = 0 then regimeOneDensity q ε k₁ z else regimeTwoDensity q k₂ z
    let w := labelWeight L (offConstraintSet q) (onConstraintSet q)
    mhAccept f w h 1 0 x y = 1 ∧ mhAccept f w h 0 1 y x = 1 := by
  intro q f w
  have hdb := flat_surface_detailedBalance hD hs hT hx hy hvt hy_eq hvrev hlam21
    hε hk₁ hσ_prp hσ_tan hk
  have hrhs_pos : 0 < regimeOneDensity q ε k₁ y *
      labelWeight L (offConstraintSet q) (onConstraintSet q) 0 1 y *
      onProposalDensity σ_on v_rev T T := by
    rw [regimeOneDensity_apply, softDensity_apply, labelWeight_apply, LabelProbs.prob_zero_one]
    simp only [↓reduceIte, onProposalDensity_apply, tangentGaussianDensity_apply,
      (isOrthonormalTangentBasis_iff A T).mp hT |>.1, Matrix.det_one]
    rw [Set.indicator_of_mem hy]; simp only [Pi.one_apply, mul_one]
    exact mul_pos (mul_pos (mul_pos hk₁ (Real.exp_pos _)) hlam12) (mul_pos
      (inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos hσ_on d)))
      (Real.exp_pos _))
  have hlhs_ne : regimeTwoDensity q k₂ x *
      labelWeight L (offConstraintSet q) (onConstraintSet q) 1 0 x *
      offProposalDensity d σ_prp σ_tan (jacobianTranspose q x) v_n v_t ≠ 0 := by
    rw [hdb]; exact hrhs_pos.ne'
  refine ⟨?_, ?_⟩ <;> rw [mhAccept_apply] <;>
    simp only [f, w, ↓reduceIte, one_ne_zero, hh12, hh21, q]
  · rw [← hdb, div_self hlhs_ne, min_self]
  · rw [hdb, div_self hrhs_pos.ne', min_self]

/-- **Concrete non-degenerate joint witness**: instantiates `flat_surface_detailedBalance`,
`flat_newton_projection_step`, and `flat_surface_accept_eq_one` on the non-diagonal $2 \times 1$
full-rank matrix $A = (3, 4)^T$ ($\det(A^T A) = 25 \neq 1$), $T = (-4/5, 3/5)^T$,
$x = (4, -3) \in S$, nonzero normal and tangent coordinates $r_n, r_t$, and asymmetric label
probabilities. -/
theorem flat_surface_joint_witness :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![3], ![4]]
    let T : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-(4 / 5 : ℝ)], ![3 / 5]]
    let D : Matrix.CompactSVD 2 1 1 := ⟨Matrix.of ![![3 / 5], ![4 / 5]], ![5], 1⟩
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, -3]
    let r_n : Fin 1 → ℝ := ![25]
    let r_t : Fin 1 → ℝ := ![10]
    let v_n : Fin 2 → ℝ := normalPseudoinverseFromSVD D *ᵥ r_n
    let v_t : Fin 2 → ℝ := T *ᵥ r_t
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (x.ofLp + v_n + v_t)
    let v_rev : Fin 2 → ℝ := -v_t
    let L : LabelProbs := ⟨1 / 5, 4 / 5, 1 / 5, 4 / 5,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let ε : ℝ := 1 / 2
    let σ_on : ℝ := 2
    let k₁ : ℝ := 1
    let k₂ : ℝ := L.lam12 * (2 * Real.pi) ^ ((1 : ℝ) / 2) * ε ^ 1 / L.lam21
    let q := linearConstraint A
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i z ↦ if i = 0 then regimeOneDensity q ε k₁ z else regimeTwoDensity q k₂ z
    let w := labelWeight L (offConstraintSet q) (onConstraintSet q)
    let h : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i j a b ↦
        if i = 1 ∧ j = 0 then
          offProposalDensity 1 ε σ_on (jacobianTranspose q a) (b.ofLp - a.ofLp - v_t) v_t
        else onProposalDensity σ_on
          (b.ofLp - (a.ofLp + A *ᵥ (-((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ a.ofLp))))) T T
    Matrix.det (Aᵀ * A) = 25 ∧
      x ∈ onConstraintSet q ∧ y ∈ offConstraintSet q ∧ r_n ≠ 0 ∧ r_t ≠ 0 ∧
      (regimeTwoDensity q k₂ x *
          labelWeight L (offConstraintSet q) (onConstraintSet q) 1 0 x *
          offProposalDensity 1 ε σ_on (jacobianTranspose q x) v_n v_t =
        regimeOneDensity q ε k₁ y *
          labelWeight L (offConstraintSet q) (onConstraintSet q) 0 1 y *
          onProposalDensity σ_on v_rev T T) ∧
      (mhAccept f w h 1 0 x y = 1 ∧ mhAccept f w h 0 1 y x = 1) := by
  intro A T D x r_n r_t v_n v_t y v_rev L ε σ_on k₁ k₂ q f w h
  have hD : D.IsCompactSVD A := by
    refine ⟨Matrix.isOrthonormalCols_iff.mpr ?_, Matrix.isOrthonormalCols_one, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simp [D, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · intro i; fin_cases i; norm_num [D]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, Matrix.CompactSVD.eval_apply]
  have hs : ∀ i, 0 < D.s i := fun i ↦ by fin_cases i; norm_num [D]
  have hT : IsOrthonormalTangentBasis A T := (isOrthonormalTangentBasis_iff A T).mpr ⟨by
    ext i j; fin_cases i; fin_cases j
    simp [T, Matrix.mul_apply, Fin.sum_univ_two]; norm_num, by
    ext i j; fin_cases i; fin_cases j
    simp [A, T, Matrix.mul_apply, Fin.sum_univ_two]; norm_num⟩
  have hx : x ∈ onConstraintSet q := (mem_onConstraintSet_linearConstraint_iff A x).mpr (by
    ext i; fin_cases i; simp [x, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
  have hv_n : v_n = ![3, 4] := by
    ext i; fin_cases i <;> simp [v_n, D, r_n, Matrix.mulVec, dotProduct] <;> norm_num
  have hv_t : v_t = ![-8, 6] := by
    ext i; fin_cases i <;> simp [v_t, T, r_t] <;> norm_num
  have hy_vec : y.ofLp = ![-1, 7] := by
    ext i; fin_cases i <;> simp [y, x, hv_n, hv_t] <;> norm_num
  have hy : y ∈ offConstraintSet q :=
    (mem_offConstraintSet_linearConstraint_iff A y).mpr fun h0 ↦ by
      have h0' := congrFun h0 0
      simp [hy_vec, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0'; norm_num at h0'
  have hdet : Matrix.det (Aᵀ * A) = 25 := by
    rw [Matrix.det_fin_one]; simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hrn_ne : r_n ≠ 0 := fun h0 ↦ by have h0' := congrFun h0 0; norm_num [r_n] at h0'
  have hrt_ne : r_t ≠ 0 := fun h0 ↦ by have h0' := congrFun h0 0; norm_num [r_t] at h0'
  have hy_eq : y.ofLp = x.ofLp + v_n + v_t := by simp [y]
  have hh21 :
      h 1 0 x y = offProposalDensity 1 ε σ_on (jacobianTranspose q x) v_n v_t := by
    have hdiff : y.ofLp - x.ofLp - v_t = v_n := by rw [hy_eq]; abel
    dsimp only [h]; rw [ite_eq_left_iff.mpr (fun hne ↦ absurd ⟨rfl, rfl⟩ hne), hdiff]
  have hh12 : h 0 1 y x = onProposalDensity σ_on v_rev T T := by
    have hrev := (flat_newton_projection_step hD hs hT hx rfl rfl hy_eq).2.2.2
    dsimp only [h]
    rw [ite_eq_right_iff.mpr fun h01 ↦ by simp at h01]
    change onProposalDensity σ_on
        (x.ofLp - (y + WithLp.toLp 2 (A *ᵥ (-((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y.ofLp))))).ofLp) T T =
      onProposalDensity σ_on v_rev T T
    rw [hrev, show (-v_t : Fin 2 → ℝ) = v_rev from rfl]
  have hk_eq :
      k₂ / k₁ = L.lam12 * (2 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) * ε ^ 1 / L.lam21 := by
    simp [k₂, k₁]
  refine ⟨hdet, hx, hy, hrn_ne, hrt_ne, ?_, ?_⟩
  · exact flat_surface_detailedBalance hD hs hT hx hy rfl hy_eq rfl (by norm_num [L])
      (by norm_num [ε]) (by norm_num [k₁]) rfl rfl hk_eq
  · exact flat_surface_accept_eq_one hD hs hT hx hy rfl hy_eq rfl (by norm_num [L])
      (by norm_num [L]) (by norm_num [ε]) (by norm_num [σ_on]) (by norm_num [k₁]) rfl rfl
      hk_eq h hh21 hh12

end Papers.arxiv_2206_05644
