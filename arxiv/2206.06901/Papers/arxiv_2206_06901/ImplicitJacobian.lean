module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey McGregor, Andy T. S. Wan,
   "Improving sampling efficacy on high dimensional distributions with thin high density regions
   using Conservative Hamiltonian Monte Carlo", arXiv:2206.06901v2,
   https://arxiv.org/abs/2206.06901, DOI: https://doi.org/10.1093/pnasnexus/pgag178. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Implicit Trapezoidal-Force Jacobians and Determinant Expansions

This module develops the partial Jacobian calculus, block-matrix implicit Jacobian determinant
identities, inverse-function-theorem smoothness bridge, triangular determinant factorizations, and
quantitative second-order matrix-determinant and determinant-ratio expansions underlying
Conservative Hamiltonian Monte Carlo (`arXiv:2206.06901v2`).

## Main declarations

* `partialJacobianLeft`, `partialJacobianRight`:
  the `d × d` partial Jacobian matrices $D_{\boldsymbol{Q}} \boldsymbol{G}$ and
  $D_{\boldsymbol{q}} \boldsymbol{G}$ of a two-point force discretization
  `G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` in the
  canonical Euclidean basis, together with `toEuclideanLin` bridges, entrywise partial-derivative
  formulas, swap-symmetry diagonal equality, coordinate-triangular vanishing lemmas, and affine
  linear-force evaluations.
* `det_mul_det_fderiv_of_implicitForceStep`, `det_fderiv_of_implicitForceStep`:
  division-free polynomial identity and ratio formula for the Fréchet-derivative determinant of an
  implicit trapezoidal-force step satisfying
  `(Ψ z).1 = z.1 + (τ / 2) • M⁻¹.toEuclideanLin ((Ψ z).2 + z.2)` and
  `(Ψ z).2 = z.2 - α • G (Ψ z).1 z.1`.
* `contDiff_of_implicitForceStep`:
  global `C^k` smoothness of an implicit trapezoidal-force step map `Ψ` from the `C^k` inverse
  function theorem whenever `1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G Q q)` has nonzero
  determinant everywhere.
* `det_fderiv_implicitVerletStep`, `det_fderiv_implicitVerletStep_of_coord_triangular`,
  `det_fderiv_implicitVerletStep_eq_one_of_diag_eq`:
  unit-mass implicit Verlet specialization (`M = 1`, `α = τ`), product-of-diagonals reduction for
  coordinate-triangular discretizations, and volume preservation (`det = 1`) when left and right
  diagonal partials agree.
* `exists_abs_det_one_add_smul_sub_le`, `isBigO_det_one_add_smul`,
  `exists_pos_abs_det_one_add_smul_div_sub_le`, `isBigO_det_one_add_smul_div`:
  quantitative uniform `O(|s|^3)` remainder bounds and `=O[𝓝 0]` asymptotic expansions for
  `(1 + s • A).det` and `(1 + s • A).det / (1 + s • B).det`.

## Source correspondence

* `CHMC-main.tex` (Section 1, lines 128–131) and `SI.pdf`, Section I (Lemma 6, pp. 7–8,
  Eqs. (26)–(33)): `partialJacobianLeft`, `partialJacobianRight`,
  `det_mul_det_fderiv_of_implicitForceStep`, `det_fderiv_of_implicitForceStep`,
  `contDiff_of_implicitForceStep`, `det_mul_det_fderiv_implicitVerletStep`,
  `det_fderiv_implicitVerletStep`, `contDiff_implicitVerletStep`,
  `det_fderiv_implicitVerletStep_of_coord_triangular`,
  `det_fderiv_implicitVerletStep_eq_one_of_diag_eq`, `exists_abs_det_one_add_smul_sub_le`,
  `isBigO_det_one_add_smul`, `exists_pos_abs_det_one_add_smul_div_sub_le`,
  `isBigO_det_one_add_smul_div`.

-/

public section

open Filter Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2206_06901

/-! ### 1. Partial Jacobian matrices on `EuclideanSpace ℝ (Fin d)` -/

section PartialJacobian

variable {d : ℕ}

/-- The partial Jacobian matrix $D_{\boldsymbol{Q}} \boldsymbol{G}(\boldsymbol{Q}, \boldsymbol{q})$
of `G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` with
respect to its first vector argument at `(Q, q)`, represented in the canonical orthonormal basis of
`EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def partialJacobianLeft
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q q : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (fderiv ℝ (fun Q' ↦ G Q' q) Q).toLinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- Definitional expansion of `partialJacobianLeft`. -/
theorem partialJacobianLeft_def
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q q : EuclideanSpace ℝ (Fin d)) :
    partialJacobianLeft G Q q =
      (fderiv ℝ (fun Q' ↦ G Q' q) Q).toLinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis :=
  rfl

/-- The partial Jacobian matrix $D_{\boldsymbol{q}} \boldsymbol{G}(\boldsymbol{Q}, \boldsymbol{q})$
of `G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` with
respect to its second vector argument at `(Q, q)`, represented in the canonical orthonormal basis of
`EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def partialJacobianRight
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q q : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (fderiv ℝ (fun q' ↦ G Q q') q).toLinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- Definitional expansion of `partialJacobianRight`. -/
theorem partialJacobianRight_def
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q q : EuclideanSpace ℝ (Fin d)) :
    partialJacobianRight G Q q =
      (fderiv ℝ (fun q' ↦ G Q q') q).toLinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis :=
  rfl

@[simp, grind =]
theorem toEuclideanLin_partialJacobianLeft
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q q : EuclideanSpace ℝ (Fin d)) :
    (partialJacobianLeft G Q q).toEuclideanLin = (fderiv ℝ (fun Q' ↦ G Q' q) Q).toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, partialJacobianLeft_def, Matrix.toLin_toMatrix]

@[simp, grind =]
theorem toEuclideanLin_partialJacobianRight
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q q : EuclideanSpace ℝ (Fin d)) :
    (partialJacobianRight G Q q).toEuclideanLin = (fderiv ℝ (fun q' ↦ G Q q') q).toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, partialJacobianRight_def, Matrix.toLin_toMatrix]

private lemma toLp_update_eq_add_smul_single (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    WithLp.toLp 2 (Function.update x.ofLp j t) = x + (t - x j) • EuclideanSpace.single j 1 := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

private lemma hasDerivAt_toLp_update (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (Function.update x.ofLp j t))
      (EuclideanSpace.single j (1 : ℝ)) (x j) := by
  have hsmul : HasDerivAt (fun t : ℝ ↦ (t - x j) • EuclideanSpace.single j (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) (x j) :=
    ((hasDerivAt_id (x j)).sub_const (x j)).smul_const (EuclideanSpace.single j (1 : ℝ))
  rw [one_smul] at hsmul
  simpa only [← toLp_update_eq_add_smul_single] using hsmul.const_add x

/-- Entrywise partial-derivative formula for `partialJacobianLeft` when `Q' ↦ G Q' q` is Fréchet
differentiable at `Q`. -/
theorem partialJacobianLeft_apply
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q q : EuclideanSpace ℝ (Fin d)} (hG : DifferentiableAt ℝ (fun Q' ↦ G Q' q) Q)
    (i j : Fin d) :
    partialJacobianLeft G Q q i j =
      deriv (fun t ↦ G (WithLp.toLp 2 (Function.update Q.ofLp j t)) q i) (Q j) := by
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcurve : HasDerivAt (fun t ↦ WithLp.toLp 2 (Function.update Q.ofLp j t))
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis j) (Q j) := by
    simpa [EuclideanSpace.basisFun_apply] using hasDerivAt_toLp_update Q j
  have hQ : WithLp.toLp 2 (Function.update Q.ofLp j (Q j)) = Q := by ext k; simp
  have hF : HasFDerivAt (fun Q' ↦ pi (G Q' q)) (pi.comp (fderiv ℝ (fun Q' ↦ G Q' q) Q))
      (WithLp.toLp 2 (Function.update Q.ofLp j (Q j))) := by
    rw [hQ]
    exact pi.hasFDerivAt.comp Q hG.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt (Q j) hcurve
  have hderiv : deriv (fun t ↦ G (WithLp.toLp 2 (Function.update Q.ofLp j t)) q i) (Q j) =
      (pi.comp (fderiv ℝ (fun Q' ↦ G Q' q) Q))
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis j) :=
    hcomp.deriv
  rw [hderiv, partialJacobianLeft_def, LinearMap.toMatrix_apply]
  rfl

/-- Entrywise partial-derivative formula for `partialJacobianRight` when `q' ↦ G Q q'` is Fréchet
differentiable at `q`. -/
theorem partialJacobianRight_apply
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q q : EuclideanSpace ℝ (Fin d)} (hG : DifferentiableAt ℝ (fun q' ↦ G Q q') q)
    (i j : Fin d) :
    partialJacobianRight G Q q i j =
      deriv (fun t ↦ G Q (WithLp.toLp 2 (Function.update q.ofLp j t)) i) (q j) := by
  have hEq : partialJacobianRight G Q q = partialJacobianLeft (fun q' Q' ↦ G Q' q') q Q := rfl
  rw [hEq, partialJacobianLeft_apply hG]

/-- Swap symmetry `G q' Q' = G Q' q'` forces the left and right partial Jacobians to coincide along
the diagonal `(q, q)`. -/
theorem partialJacobianLeft_eq_partialJacobianRight_of_comm
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSymm : ∀ Q q, G q Q = G Q q) (q : EuclideanSpace ℝ (Fin d)) :
    partialJacobianLeft G q q = partialJacobianRight G q q := by
  have hfun : (fun Q' ↦ G Q' q) = fun q' ↦ G q q' := funext fun x ↦ hSymm q x
  simp only [partialJacobianLeft_def, partialJacobianRight_def, hfun]

private lemma partialJacobianLeft_apply_eq_zero_of_lt_aux
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q q : EuclideanSpace ℝ (Fin d)} {i j : Fin d}
    (hIgn : ∀ Q₁ Q₂ : EuclideanSpace ℝ (Fin d), (∀ k ≤ i, Q₁ k = Q₂ k) → G Q₁ q i = G Q₂ q i)
    (hij : i < j) :
    partialJacobianLeft G Q q i j = 0 := by
  by_cases hG : DifferentiableAt ℝ (fun Q' ↦ G Q' q) Q
  · rw [partialJacobianLeft_apply hG]
    have hconst :
        (fun t ↦ G (WithLp.toLp 2 (Function.update Q.ofLp j t)) q i) = fun _ ↦ G Q q i := by
      funext t
      refine hIgn _ _ fun k hki ↦ ?_
      have hkj : k ≠ j := (lt_of_le_of_lt hki hij).ne
      simp [hkj]
    rw [hconst, deriv_const]
  · simp [partialJacobianLeft_def, fderiv_zero_of_not_differentiableAt hG]

/-- If coordinate `i` of `G Q q` depends only on coordinates `k ≤ i` of `Q`, then every
superdiagonal entry `partialJacobianLeft G Q q i j` with `i < j` vanishes. -/
theorem partialJacobianLeft_apply_eq_zero_of_lt
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q q : EuclideanSpace ℝ (Fin d)} {i j : Fin d}
    (hIgn : ∀ Q₁ Q₂ : EuclideanSpace ℝ (Fin d), (∀ k ≤ i, Q₁ k = Q₂ k) → G Q₁ q i = G Q₂ q i)
    (hij : i < j) :
    partialJacobianLeft G Q q i j = 0 :=
  partialJacobianLeft_apply_eq_zero_of_lt_aux hIgn hij

private lemma partialJacobianRight_apply_eq_zero_of_lt_aux
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q q : EuclideanSpace ℝ (Fin d)} {i j : Fin d}
    (hIgn : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin d), (∀ k ≥ i, q₁ k = q₂ k) → G Q q₁ i = G Q q₂ i)
    (hji : j < i) :
    partialJacobianRight G Q q i j = 0 := by
  by_cases hG : DifferentiableAt ℝ (fun q' ↦ G Q q') q
  · rw [partialJacobianRight_apply hG]
    have hconst :
        (fun t ↦ G Q (WithLp.toLp 2 (Function.update q.ofLp j t)) i) = fun _ ↦ G Q q i := by
      funext t
      refine hIgn _ _ fun k hki ↦ ?_
      have hkj : k ≠ j := (lt_of_lt_of_le hji hki).ne'
      simp [hkj]
    rw [hconst, deriv_const]
  · simp [partialJacobianRight_def, fderiv_zero_of_not_differentiableAt hG]

/-- If coordinate `i` of `G Q q` depends only on coordinates `k ≥ i` of `q`, then every
subdiagonal entry `partialJacobianRight G Q q i j` with `j < i` vanishes. -/
theorem partialJacobianRight_apply_eq_zero_of_lt
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q q : EuclideanSpace ℝ (Fin d)} {i j : Fin d}
    (hIgn : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin d), (∀ k ≥ i, q₁ k = q₂ k) → G Q q₁ i = G Q q₂ i)
    (hji : j < i) :
    partialJacobianRight G Q q i j = 0 :=
  partialJacobianRight_apply_eq_zero_of_lt_aux hIgn hji

/-- If for each `i`, coordinate `i` of `G Q q` depends only on coordinates `k ≤ i` of `Q`, then
`partialJacobianLeft G Q q` is lower-triangular. -/
theorem isLowerTriangular_partialJacobianLeft
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q q : EuclideanSpace ℝ (Fin d)}
    (hIgn : ∀ i : Fin d, ∀ Q₁ Q₂ : EuclideanSpace ℝ (Fin d),
      (∀ k ≤ i, Q₁ k = Q₂ k) → G Q₁ q i = G Q₂ q i) :
    (partialJacobianLeft G Q q).IsLowerTriangular :=
  fun i _ hij ↦ partialJacobianLeft_apply_eq_zero_of_lt (hIgn i) hij

/-- If for each `i`, coordinate `i` of `G Q q` depends only on coordinates `k ≥ i` of `q`, then
`partialJacobianRight G Q q` is upper-triangular. -/
theorem isUpperTriangular_partialJacobianRight
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q q : EuclideanSpace ℝ (Fin d)}
    (hIgn : ∀ i : Fin d, ∀ q₁ q₂ : EuclideanSpace ℝ (Fin d),
      (∀ k ≥ i, q₁ k = q₂ k) → G Q q₁ i = G Q q₂ i) :
    (partialJacobianRight G Q q).IsUpperTriangular :=
  fun i _ hji ↦ partialJacobianRight_apply_eq_zero_of_lt (hIgn i) hji

/-- Benchmark evaluation: for an affine two-point force
`G Q q = A.toEuclideanLin Q + B.toEuclideanLin q + c`, `partialJacobianLeft G Q q = A`. -/
@[simp]
theorem partialJacobianLeft_affine (A B : Matrix (Fin d) (Fin d) ℝ)
    (c Q q : EuclideanSpace ℝ (Fin d)) :
    partialJacobianLeft (fun Q' q' ↦ A.toEuclideanLin Q' + B.toEuclideanLin q' + c) Q q = A := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hf : HasFDerivAt (fun Q' ↦ L Q' + (B.toEuclideanLin q + c)) L Q := by
    simpa using L.hasFDerivAt.add_const (B.toEuclideanLin q + c)
  have hfun : (fun Q' ↦ A.toEuclideanLin Q' + B.toEuclideanLin q + c) =
      fun Q' ↦ L Q' + (B.toEuclideanLin q + c) := by
    funext Q'; simp [L, add_assoc]
  rw [partialJacobianLeft_def, hfun, hf.fderiv]
  change LinearMap.toMatrix _ _ A.toEuclideanLin = A
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- Benchmark evaluation: for an affine two-point force
`G Q q = A.toEuclideanLin Q + B.toEuclideanLin q + c`, `partialJacobianRight G Q q = B`. -/
@[simp]
theorem partialJacobianRight_affine (A B : Matrix (Fin d) (Fin d) ℝ)
    (c Q q : EuclideanSpace ℝ (Fin d)) :
    partialJacobianRight (fun Q' q' ↦ A.toEuclideanLin Q' + B.toEuclideanLin q' + c) Q q = B := by
  have hEq :
      partialJacobianRight (fun Q' q' ↦ A.toEuclideanLin Q' + B.toEuclideanLin q' + c) Q q =
        partialJacobianLeft (fun q' Q' ↦ B.toEuclideanLin q' + A.toEuclideanLin Q' + c) q Q := by
    have hfun : (fun q' ↦ A.toEuclideanLin Q + B.toEuclideanLin q' + c) =
        fun q' ↦ B.toEuclideanLin q' + A.toEuclideanLin Q + c := by
      funext q'; abel
    simp only [partialJacobianRight_def, partialJacobianLeft_def, hfun]
  rw [hEq, partialJacobianLeft_affine]

end PartialJacobian

/-! ### 2. Implicit trapezoidal-force Jacobian determinant and `C^k` smoothness bridge -/

section ImplicitForceStep

variable {d : ℕ}

private noncomputable def phaseBlockLin (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  ((A.toEuclideanLin.comp (LinearMap.fst ℝ _ _)) +
      (B.toEuclideanLin.comp (LinearMap.snd ℝ _ _))).prod
    ((C.toEuclideanLin.comp (LinearMap.fst ℝ _ _)) +
      (D.toEuclideanLin.comp (LinearMap.snd ℝ _ _)))

private lemma phaseBlockLin_apply (A B C D : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseBlockLin A B C D v =
      (A.toEuclideanLin v.1 + B.toEuclideanLin v.2, C.toEuclideanLin v.1 + D.toEuclideanLin v.2) :=
  rfl

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    LinearMap.comp_apply]

private lemma toMatrix_phaseBlockLin (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.toMatrix
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
        (phaseBlockLin A B C D) =
      Matrix.fromBlocks A B C D := by
  have hentry (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
      (((Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) M)
        (EuclideanSpace.single j 1)).ofLp i = M i j := by
    have h := congrArg (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X i j)
      (LinearMap.toMatrix_toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis M)
    simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply] using h
  ext (i | i) (j | j) <;>
    simp [phaseBlockLin, LinearMap.toMatrix_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      hentry]

private lemma det_phaseBlockLin (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.det (phaseBlockLin A B C D) = (Matrix.fromBlocks A B C D).det := by
  rw [← LinearMap.det_toMatrix
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis),
    toMatrix_phaseBlockLin]

private lemma fderiv_uncurry_apply_eq_partialJacobian
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q q : EuclideanSpace ℝ (Fin d)} (hG : DifferentiableAt ℝ (Function.uncurry G) (Q, q))
    (u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Function.uncurry G) (Q, q) (u, v) =
      (partialJacobianLeft G Q q).toEuclideanLin u +
        (partialJacobianRight G Q q).toEuclideanLin v := by
  have hLeft' : HasFDerivAt (Function.uncurry G ∘ fun Q' ↦ (Q', q))
      ((fderiv ℝ (Function.uncurry G) (Q, q)).comp (ContinuousLinearMap.inl ℝ _ _)) Q :=
    hG.hasFDerivAt.comp Q (hasFDerivAt_prodMk_left Q q)
  have hRight' : HasFDerivAt (Function.uncurry G ∘ fun q' ↦ (Q, q'))
      ((fderiv ℝ (Function.uncurry G) (Q, q)).comp (ContinuousLinearMap.inr ℝ _ _)) q :=
    hG.hasFDerivAt.comp q (hasFDerivAt_prodMk_right Q q)
  have hLeft : fderiv ℝ (fun Q' ↦ G Q' q) Q =
      (fderiv ℝ (Function.uncurry G) (Q, q)).comp (ContinuousLinearMap.inl ℝ _ _) := hLeft'.fderiv
  have hRight : fderiv ℝ (fun q' ↦ G Q q') q =
      (fderiv ℝ (Function.uncurry G) (Q, q)).comp (ContinuousLinearMap.inr ℝ _ _) := hRight'.fderiv
  rw [toEuclideanLin_partialJacobianLeft, toEuclideanLin_partialJacobianRight]
  have hsplit : (u, v) = (u, 0) + (0, v) := by simp
  rw [hsplit, ContinuousLinearMap.map_add, hLeft, hRight]
  rfl

private lemma det_mul_det_fderiv_aux
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (N : Matrix (Fin d) (Fin d) ℝ) {τ α : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ᶠ w in 𝓝 z,
      (Ψ w).1 = w.1 + (τ / 2) • N.toEuclideanLin ((Ψ w).2 + w.2) ∧
        (Ψ w).2 = w.2 - α • G (Ψ w).1 w.1)
    (hDiffΨ : DifferentiableAt ℝ Ψ z)
    (hDiffG : DifferentiableAt ℝ (Function.uncurry G) ((Ψ z).1, z.1)) :
    (1 + ((τ / 2) * α) • (N * partialJacobianLeft G (Ψ z).1 z.1)).det * (fderiv ℝ Ψ z).det =
      (1 + ((τ / 2) * α) • (N * partialJacobianRight G (Ψ z).1 z.1)).det := by
  let DQ := partialJacobianLeft G (Ψ z).1 z.1
  let Dq := partialJacobianRight G (Ψ z).1 z.1
  let Lop := phaseBlockLin 1 (-((τ / 2) • N)) (α • DQ) 1
  let Rop := phaseBlockLin 1 ((τ / 2) • N) (-(α • Dq)) 1
  let Nclm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    N.toEuclideanLin.toContinuousLinearMap
  have hPsi1 := hDiffΨ.hasFDerivAt.fst
  have hPsi2 := hDiffΨ.hasFDerivAt.snd
  have hlin : HasFDerivAt (Nclm ∘ fun w ↦ (Ψ w).2 + w.2)
      (Nclm.comp ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ Ψ z) +
        ContinuousLinearMap.snd ℝ _ _)) z :=
    Nclm.hasFDerivAt.comp z (hPsi2.add hasFDerivAt_snd)
  have hRhs1 : HasFDerivAt (fun w ↦ w.1 + (τ / 2) • N.toEuclideanLin ((Ψ w).2 + w.2))
      (ContinuousLinearMap.fst ℝ _ _ +
        (τ / 2) • (Nclm.comp ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ Ψ z) +
          ContinuousLinearMap.snd ℝ _ _))) z :=
    (hasFDerivAt_fst.add (hlin.const_smul (τ / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hGcomp : HasFDerivAt (Function.uncurry G ∘ fun w ↦ ((Ψ w).1, w.1))
      ((fderiv ℝ (Function.uncurry G) ((Ψ z).1, z.1)).comp
        (((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ Ψ z)).prod
          (ContinuousLinearMap.fst ℝ _ _))) z :=
    hDiffG.hasFDerivAt.comp z (hPsi1.prodMk hasFDerivAt_fst)
  have hRhs2 : HasFDerivAt (fun w ↦ w.2 - α • G (Ψ w).1 w.1)
      (ContinuousLinearMap.snd ℝ _ _ -
        α • ((fderiv ℝ (Function.uncurry G) ((Ψ z).1, z.1)).comp
          (((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ Ψ z)).prod
            (ContinuousLinearMap.fst ℝ _ _)))) z :=
    (hasFDerivAt_snd.sub (hGcomp.const_smul α)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hRel1 := (hPsi1.congr_of_eventuallyEq (hΨ.mono fun _ hw ↦ hw.1.symm)).unique hRhs1
  have hRel2 := (hPsi2.congr_of_eventuallyEq (hΨ.mono fun _ hw ↦ hw.2.symm)).unique hRhs2
  have hComp : Lop.comp (fderiv ℝ Ψ z).toLinearMap = Rop := by
    apply LinearMap.ext
    intro v
    have hv1 := ContinuousLinearMap.ext_iff.mp hRel1 v
    have hv2 := ContinuousLinearMap.ext_iff.mp hRel2 v
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply] at hv1 hv2
    rw [fderiv_uncurry_apply_eq_partialJacobian hDiffG] at hv2
    refine Prod.ext ?_ ?_
    · dsimp only [Lop, Rop, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, phaseBlockLin_apply]
      simp only [toEuclideanLin_one_apply, map_neg, map_smul, LinearMap.neg_apply,
        LinearMap.smul_apply]
      rw [hv1]
      simp only [Nclm, LinearMap.coe_toContinuousLinearMap', map_add, smul_add]
      abel
    · dsimp only [Lop, Rop, DQ, Dq, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        phaseBlockLin_apply]
      simp only [toEuclideanLin_one_apply, map_neg, map_smul, LinearMap.neg_apply,
        LinearMap.smul_apply]
      rw [hv2, smul_add]
      abel
  have hDet := congrArg LinearMap.det hComp
  rw [LinearMap.det_comp, det_phaseBlockLin, det_phaseBlockLin,
    Matrix.det_fromBlocks_one₂₂, Matrix.det_fromBlocks_one₂₂] at hDet
  have hL : (1 : Matrix (Fin d) (Fin d) ℝ) - -((τ / 2) • N) * (α • DQ) =
      1 + ((τ / 2) * α) • (N * DQ) := by
    rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_neg_eq_add]
  have hR : (1 : Matrix (Fin d) (Fin d) ℝ) - ((τ / 2) • N) * -(α • Dq) =
      1 + ((τ / 2) * α) • (N * Dq) := by
    rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_neg_eq_add]
  rwa [hL, hR] at hDet

/-- Local polynomial Jacobian-determinant identity for any map `Ψ` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` that eventually near `z` satisfies the
implicit trapezoidal-force equations
`(Ψ w).1 = w.1 + (τ / 2) • M⁻¹.toEuclideanLin ((Ψ w).2 + w.2)` and
`(Ψ w).2 = w.2 - α • G (Ψ w).1 w.1`. No invertibility assumption on `M` or on the left Jacobian
factor is required. -/
theorem det_mul_det_fderiv_of_eventually_implicitForceStep
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {M : Matrix (Fin d) (Fin d) ℝ} {τ α : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ᶠ w in 𝓝 z,
      (Ψ w).1 = w.1 + (τ / 2) • M⁻¹.toEuclideanLin ((Ψ w).2 + w.2) ∧
        (Ψ w).2 = w.2 - α • G (Ψ w).1 w.1)
    (hDiffΨ : DifferentiableAt ℝ Ψ z)
    (hDiffG : DifferentiableAt ℝ (Function.uncurry G) ((Ψ z).1, z.1)) :
    (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G (Ψ z).1 z.1)).det * (fderiv ℝ Ψ z).det =
      (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianRight G (Ψ z).1 z.1)).det :=
  det_mul_det_fderiv_aux M⁻¹ hΨ hDiffΨ hDiffG

/-- Global polynomial Jacobian-determinant identity for an implicit trapezoidal-force step `Ψ`
satisfying `(Ψ w).1 = w.1 + (τ / 2) • M⁻¹.toEuclideanLin ((Ψ w).2 + w.2)` and
`(Ψ w).2 = w.2 - α • G (Ψ w).1 w.1` for all `w`. -/
theorem det_mul_det_fderiv_of_implicitForceStep
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {M : Matrix (Fin d) (Fin d) ℝ} {τ α : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ w,
      (Ψ w).1 = w.1 + (τ / 2) • M⁻¹.toEuclideanLin ((Ψ w).2 + w.2) ∧
        (Ψ w).2 = w.2 - α • G (Ψ w).1 w.1)
    (hDiffΨ : DifferentiableAt ℝ Ψ z)
    (hDiffG : DifferentiableAt ℝ (Function.uncurry G) ((Ψ z).1, z.1)) :
    (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G (Ψ z).1 z.1)).det * (fderiv ℝ Ψ z).det =
      (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianRight G (Ψ z).1 z.1)).det :=
  det_mul_det_fderiv_of_eventually_implicitForceStep (Eventually.of_forall hΨ) hDiffΨ hDiffG

/-- Local ratio formula for the Jacobian determinant of an implicit trapezoidal-force step `Ψ`
when `(1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G (Ψ z).1 z.1)).det ≠ 0`. -/
theorem det_fderiv_of_eventually_implicitForceStep
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {M : Matrix (Fin d) (Fin d) ℝ} {τ α : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ᶠ w in 𝓝 z,
      (Ψ w).1 = w.1 + (τ / 2) • M⁻¹.toEuclideanLin ((Ψ w).2 + w.2) ∧
        (Ψ w).2 = w.2 - α • G (Ψ w).1 w.1)
    (hDiffΨ : DifferentiableAt ℝ Ψ z)
    (hDiffG : DifferentiableAt ℝ (Function.uncurry G) ((Ψ z).1, z.1))
    (hdet : (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G (Ψ z).1 z.1)).det ≠ 0) :
    (fderiv ℝ Ψ z).det =
      (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianRight G (Ψ z).1 z.1)).det /
        (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G (Ψ z).1 z.1)).det := by
  rw [eq_div_iff hdet, mul_comm]
  exact det_mul_det_fderiv_of_eventually_implicitForceStep hΨ hDiffΨ hDiffG

/-- Ratio formula for the Jacobian determinant of an implicit trapezoidal-force step `Ψ` when
`(1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G (Ψ z).1 z.1)).det ≠ 0`. -/
theorem det_fderiv_of_implicitForceStep
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {M : Matrix (Fin d) (Fin d) ℝ} {τ α : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ w,
      (Ψ w).1 = w.1 + (τ / 2) • M⁻¹.toEuclideanLin ((Ψ w).2 + w.2) ∧
        (Ψ w).2 = w.2 - α • G (Ψ w).1 w.1)
    (hDiffΨ : DifferentiableAt ℝ Ψ z)
    (hDiffG : DifferentiableAt ℝ (Function.uncurry G) ((Ψ z).1, z.1))
    (hdet : (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G (Ψ z).1 z.1)).det ≠ 0) :
    (fderiv ℝ Ψ z).det =
      (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianRight G (Ψ z).1 z.1)).det /
        (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G (Ψ z).1 z.1)).det :=
  det_fderiv_of_eventually_implicitForceStep (Eventually.of_forall hΨ) hDiffΨ hDiffG hdet

private noncomputable def continuousLinearEquivOfDetNeZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] E) (hL : L.det ≠ 0) : E ≃L[ℝ] E := by
  let b := Module.finBasis ℝ E
  have hmat : IsUnit (LinearMap.toMatrix b b L.toLinearMap).det :=
    Ne.isUnit ((LinearMap.det_toMatrix b L.toLinearMap).trans_ne hL)
  have hunitL : IsUnit L.toLinearMap :=
    (LinearMap.isUnit_toMatrix_iff b).mp ((Matrix.isUnit_iff_isUnit_det _).mpr hmat)
  exact (LinearMap.GeneralLinearGroup.toLinearEquiv hunitL.unit).toContinuousLinearEquiv

private lemma coe_continuousLinearEquivOfDetNeZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] E) (hL : L.det ≠ 0) :
    (continuousLinearEquivOfDetNeZero L hL : E →L[ℝ] E) = L := by
  ext x; rfl

private lemma trapezoid_momentum_elim (N : Matrix (Fin d) (Fin d) ℝ) (τ α : ℝ)
    (p g : EuclideanSpace ℝ (Fin d)) :
    (τ / 2) • N.toEuclideanLin (p - α • g + p) =
      τ • N.toEuclideanLin p - ((τ / 2) * α) • N.toEuclideanLin g := by
  have harg : p - α • g + p = (2 : ℝ) • p - α • g := by rw [two_smul]; abel
  rw [harg, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul]
  have hτ : (τ / 2) * 2 = τ := by ring
  rw [hτ]

private noncomputable def implicitAuxMap
    (N : Matrix (Fin d) (Fin d) ℝ) (τ α : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (x.1, x.2 + ((τ / 2) * α) • N.toEuclideanLin.toContinuousLinearMap (G x.2 x.1))

private lemma fderiv_implicitAuxMap
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (N : Matrix (Fin d) (Fin d) ℝ) (τ α : ℝ)
    {a₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hDiffG₀ : DifferentiableAt ℝ (Function.uncurry G) (a₀.2, a₀.1)) :
    (fderiv ℝ (implicitAuxMap N τ α G) a₀).toLinearMap =
      phaseBlockLin 1 0 (((τ / 2) * α) • (N * partialJacobianRight G a₀.2 a₀.1))
        (1 + ((τ / 2) * α) • (N * partialJacobianLeft G a₀.2 a₀.1)) := by
  let Nclm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    N.toEuclideanLin.toContinuousLinearMap
  have hG' : HasFDerivAt (Function.uncurry G ∘ fun x : _ × _ ↦ (x.2, x.1))
      ((fderiv ℝ (Function.uncurry G) (a₀.2, a₀.1)).comp
        ((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _))) a₀ :=
    hDiffG₀.hasFDerivAt.comp a₀ (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
  have hN' := (Nclm.hasFDerivAt.comp a₀ hG').const_smul ((τ / 2) * α)
  have hΦ' : HasFDerivAt (implicitAuxMap N τ α G)
      ((ContinuousLinearMap.fst ℝ _ _).prod
        (ContinuousLinearMap.snd ℝ _ _ +
          ((τ / 2) * α) • (Nclm.comp ((fderiv ℝ (Function.uncurry G) (a₀.2, a₀.1)).comp
            ((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)))))) a₀ :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hN')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hΦ'.fderiv]
  apply LinearMap.ext
  intro v
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    LinearMap.coe_toContinuousLinearMap', Nclm]
  rw [fderiv_uncurry_apply_eq_partialJacobian hDiffG₀, phaseBlockLin_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [toEuclideanLin_one_apply, map_zero, LinearMap.zero_apply, add_zero]
  · dsimp only
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_apply, toEuclideanLin_mul_apply, smul_add]
    abel

private lemma contDiff_of_implicitForceStep_aux {k : WithTop ℕ∞}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (N : Matrix (Fin d) (Fin d) ℝ) {τ α : ℝ}
    (hk : (1 : WithTop ℕ∞) ≤ k)
    (hG : ContDiff ℝ k (Function.uncurry G))
    (hΨ : ∀ z Z,
      Ψ z = Z ↔
        (Z.1 = z.1 + (τ / 2) • N.toEuclideanLin (Z.2 + z.2) ∧
          Z.2 = z.2 - α • G Z.1 z.1))
    (hdet : ∀ Q q, (1 + ((τ / 2) * α) • (N * partialJacobianLeft G Q q)).det ≠ 0) :
    ContDiff ℝ k Ψ := by
  have hk0 : k ≠ 0 := fun h0 ↦ not_le_of_gt (by decide : (0 : WithTop ℕ∞) < 1) (h0 ▸ hk)
  let Nclm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    N.toEuclideanLin.toContinuousLinearMap
  let ξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (z.1, z.1 + τ • Nclm z.2)
  have hΦ : ContDiff ℝ k (implicitAuxMap N τ α G) :=
    contDiff_fst.prodMk (contDiff_snd.add
      ((Nclm.contDiff.comp (hG.comp (contDiff_snd.prodMk contDiff_fst))).const_smul ((τ / 2) * α)))
  have hξ : ContDiff ℝ k ξ :=
    contDiff_fst.prodMk (contDiff_fst.add ((Nclm.contDiff.comp contDiff_snd).const_smul τ))
  rw [contDiff_iff_contDiffAt]
  intro z₀
  let a₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := (z₀.1, (Ψ z₀).1)
  have hΨ₀ := (hΨ z₀ (Ψ z₀)).mp rfl
  have hΦa₀ : implicitAuxMap N τ α G a₀ = ξ z₀ := by
    refine Prod.ext rfl ?_
    simp only [implicitAuxMap, ξ, Nclm, LinearMap.coe_toContinuousLinearMap', a₀]
    nth_rw 1 [hΨ₀.1]
    rw [hΨ₀.2, trapezoid_momentum_elim]
    abel
  have hDiffG₀ : DifferentiableAt ℝ (Function.uncurry G) (a₀.2, a₀.1) :=
    hG.contDiffAt.differentiableAt hk0
  have hdetΦ : (fderiv ℝ (implicitAuxMap N τ α G) a₀).det ≠ 0 := by
    change LinearMap.det (fderiv ℝ (implicitAuxMap N τ α G) a₀).toLinearMap ≠ 0
    rw [fderiv_implicitAuxMap N τ α hDiffG₀, det_phaseBlockLin,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    exact hdet (Ψ z₀).1 z₀.1
  let e₀ := continuousLinearEquivOfDetNeZero (fderiv ℝ (implicitAuxMap N τ α G) a₀) hdetΦ
  have he₀ : HasFDerivAt (implicitAuxMap N τ α G) (e₀ : _ →L[ℝ] _) a₀ := by
    rw [coe_continuousLinearEquivOfDetNeZero]
    exact (hΦ.contDiffAt.differentiableAt hk0).hasFDerivAt
  let φ := hΦ.contDiffAt.toOpenPartialHomeomorph (implicitAuxMap N τ α G) he₀ hk0
  have hξ_tgt : ξ z₀ ∈ φ.target :=
    hΦa₀ ▸ hΦ.contDiffAt.image_mem_toOpenPartialHomeomorph_target he₀ hk0
  have hsymm_a₀ : φ.symm (ξ z₀) = a₀ :=
    hΦa₀ ▸ φ.left_inv (hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source he₀ hk0)
  have hsymm_smooth : ContDiffAt ℝ k φ.symm (ξ z₀) :=
    φ.contDiffAt_symm hξ_tgt (hsymm_a₀.symm ▸ he₀) (hsymm_a₀.symm ▸ hΦ.contDiffAt)
  let Qloc : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (φ.symm (ξ z)).2
  have hQloc : ContDiffAt ℝ k Qloc z₀ :=
    contDiff_snd.contDiffAt.comp z₀ (hsymm_smooth.comp z₀ hξ.contDiffAt)
  let Ψloc : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (Qloc z, z.2 - α • G (Qloc z) z.1)
  have hΨloc : ContDiffAt ℝ k Ψloc z₀ :=
    hQloc.prodMk (contDiff_snd.contDiffAt.sub
      ((hG.contDiffAt.comp z₀ (hQloc.prodMk contDiff_fst.contDiffAt)).const_smul α))
  refine hΨloc.congr_of_eventuallyEq ?_
  filter_upwards [hξ.continuous.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds hξ_tgt)]
    with z hz
  obtain ⟨y, hy_eq, hinv⟩ : ∃ y, y = φ.symm (ξ z) ∧ implicitAuxMap N τ α G y = ξ z :=
    ⟨φ.symm (ξ z), rfl, φ.right_inv hz⟩
  have hQ_eq : Qloc z = y.2 := congrArg Prod.snd hy_eq.symm
  have hfst : y.1 = z.1 := by simpa [implicitAuxMap, ξ] using congrArg Prod.fst hinv
  have hsnd : y.2 + ((τ / 2) * α) • N.toEuclideanLin (G y.2 z.1) =
      z.1 + τ • N.toEuclideanLin z.2 := by
    have h2 := congrArg Prod.snd hinv
    simp only [implicitAuxMap, ξ, Nclm, LinearMap.coe_toContinuousLinearMap'] at h2
    rwa [hfst] at h2
  refine (hΨ z (Ψloc z)).mpr ⟨?_, rfl⟩
  dsimp only [Ψloc]
  rw [hQ_eq, trapezoid_momentum_elim]
  calc
    y.2 = (y.2 + ((τ / 2) * α) • N.toEuclideanLin (G y.2 z.1)) -
        ((τ / 2) * α) • N.toEuclideanLin (G y.2 z.1) := (add_sub_cancel_right _ _).symm
    _ = (z.1 + τ • N.toEuclideanLin z.2) -
        ((τ / 2) * α) • N.toEuclideanLin (G y.2 z.1) := by rw [hsnd]
    _ = z.1 + (τ • N.toEuclideanLin z.2 -
        ((τ / 2) * α) • N.toEuclideanLin (G y.2 z.1)) := add_sub_assoc _ _ _

/-- Inverse/implicit-function-theorem smoothness bridge: if `Function.uncurry G` is `C^k` with
`1 ≤ k`, `Ψ` uniquely solves the implicit trapezoidal-force equations at every phase-space point,
and `(1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G Q q)).det ≠ 0` everywhere, then `Ψ` is
globally `C^k`. -/
theorem contDiff_of_implicitForceStep {k : WithTop ℕ∞}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {M : Matrix (Fin d) (Fin d) ℝ} {τ α : ℝ}
    (hk : (1 : WithTop ℕ∞) ≤ k)
    (hG : ContDiff ℝ k (Function.uncurry G))
    (hΨ : ∀ z Z,
      Ψ z = Z ↔
        (Z.1 = z.1 + (τ / 2) • M⁻¹.toEuclideanLin (Z.2 + z.2) ∧
          Z.2 = z.2 - α • G Z.1 z.1))
    (hdet : ∀ Q q, (1 + ((τ / 2) * α) • (M⁻¹ * partialJacobianLeft G Q q)).det ≠ 0) :
    ContDiff ℝ k Ψ :=
  contDiff_of_implicitForceStep_aux M⁻¹ hk hG hΨ hdet

end ImplicitForceStep

/-! ### 3. Unit-mass implicit Verlet specialization and coordinate-triangular corollaries -/

section ImplicitVerlet

variable {d : ℕ}

/-- Polynomial Jacobian-determinant identity for the unit-mass implicit Verlet force discretization
`(Ψ w).1 = w.1 + (τ / 2) • ((Ψ w).2 + w.2)` and `(Ψ w).2 = w.2 - τ • G (Ψ w).1 w.1`. -/
theorem det_mul_det_fderiv_implicitVerletStep
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ w, (Ψ w).1 = w.1 + (τ / 2) • ((Ψ w).2 + w.2) ∧ (Ψ w).2 = w.2 - τ • G (Ψ w).1 w.1)
    (hDiffΨ : DifferentiableAt ℝ Ψ z)
    (hDiffG : DifferentiableAt ℝ (Function.uncurry G) ((Ψ z).1, z.1)) :
    (1 + (τ ^ 2 / 2) • partialJacobianLeft G (Ψ z).1 z.1).det * (fderiv ℝ Ψ z).det =
      (1 + (τ ^ 2 / 2) • partialJacobianRight G (Ψ z).1 z.1).det := by
  have hΨ' : ∀ w,
      (Ψ w).1 = w.1 + (τ / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin ((Ψ w).2 + w.2) ∧
        (Ψ w).2 = w.2 - τ • G (Ψ w).1 w.1 := fun w ↦ by simpa [inv_one] using hΨ w
  have h := det_mul_det_fderiv_of_implicitForceStep hΨ' hDiffΨ hDiffG
  have hτ : (τ / 2) * τ = τ ^ 2 / 2 := by ring
  simpa [inv_one, hτ] using h

/-- Ratio formula for the Jacobian determinant of the unit-mass implicit Verlet step
`(Ψ w).1 = w.1 + (τ / 2) • ((Ψ w).2 + w.2)` and `(Ψ w).2 = w.2 - τ • G (Ψ w).1 w.1`. -/
theorem det_fderiv_implicitVerletStep
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ w, (Ψ w).1 = w.1 + (τ / 2) • ((Ψ w).2 + w.2) ∧ (Ψ w).2 = w.2 - τ • G (Ψ w).1 w.1)
    (hDiffΨ : DifferentiableAt ℝ Ψ z)
    (hDiffG : DifferentiableAt ℝ (Function.uncurry G) ((Ψ z).1, z.1))
    (hdet : (1 + (τ ^ 2 / 2) • partialJacobianLeft G (Ψ z).1 z.1).det ≠ 0) :
    (fderiv ℝ Ψ z).det =
      (1 + (τ ^ 2 / 2) • partialJacobianRight G (Ψ z).1 z.1).det /
        (1 + (τ ^ 2 / 2) • partialJacobianLeft G (Ψ z).1 z.1).det := by
  rw [eq_div_iff hdet, mul_comm]
  exact det_mul_det_fderiv_implicitVerletStep hΨ hDiffΨ hDiffG

/-- Global `C^k` smoothness of the unit-mass implicit Verlet step map `Ψ` when `1 ≤ k`,
`Function.uncurry G` is `C^k`, and `(1 + (τ ^ 2 / 2) • partialJacobianLeft G Q q).det ≠ 0`
everywhere. -/
theorem contDiff_implicitVerletStep {k : WithTop ℕ∞}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {τ : ℝ}
    (hk : (1 : WithTop ℕ∞) ≤ k)
    (hG : ContDiff ℝ k (Function.uncurry G))
    (hΨ : ∀ z Z,
      Ψ z = Z ↔ (Z.1 = z.1 + (τ / 2) • (Z.2 + z.2) ∧ Z.2 = z.2 - τ • G Z.1 z.1))
    (hdet : ∀ Q q, (1 + (τ ^ 2 / 2) • partialJacobianLeft G Q q).det ≠ 0) :
    ContDiff ℝ k Ψ := by
  have hτ : (τ / 2) * τ = τ ^ 2 / 2 := by ring
  refine contDiff_of_implicitForceStep (M := 1) (τ := τ) (α := τ) hk hG ?_ ?_
  · intro z Z; simpa [inv_one] using hΨ z Z
  · intro Q q; simpa [inv_one, hτ] using hdet Q q

/-- Coordinate-triangular factorization of the unit-mass implicit Verlet Jacobian determinant:
if `G Q q i` depends only on coordinates `k ≤ i` of `Q` and coordinates `k ≥ i` of `q`, then
`1 + (τ ^ 2 / 2) • partialJacobianLeft G (Ψ z).1 z.1` is lower-triangular and
`1 + (τ ^ 2 / 2) • partialJacobianRight G (Ψ z).1 z.1` is upper-triangular, reducing the
determinant ratio to a ratio of `d`-fold diagonal products. -/
theorem det_fderiv_implicitVerletStep_of_coord_triangular
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ w, (Ψ w).1 = w.1 + (τ / 2) • ((Ψ w).2 + w.2) ∧ (Ψ w).2 = w.2 - τ • G (Ψ w).1 w.1)
    (hDiffΨ : DifferentiableAt ℝ Ψ z)
    (hDiffG : DifferentiableAt ℝ (Function.uncurry G) ((Ψ z).1, z.1))
    (hLeft : ∀ i : Fin d, ∀ Q₁ Q₂ : EuclideanSpace ℝ (Fin d),
      (∀ k ≤ i, Q₁ k = Q₂ k) → G Q₁ z.1 i = G Q₂ z.1 i)
    (hRight : ∀ i : Fin d, ∀ q₁ q₂ : EuclideanSpace ℝ (Fin d),
      (∀ k ≥ i, q₁ k = q₂ k) → G (Ψ z).1 q₁ i = G (Ψ z).1 q₂ i)
    (hdet : (∏ i : Fin d, (1 + (τ ^ 2 / 2) * partialJacobianLeft G (Ψ z).1 z.1 i i)) ≠ 0) :
    (fderiv ℝ Ψ z).det =
      (∏ i : Fin d, (1 + (τ ^ 2 / 2) * partialJacobianRight G (Ψ z).1 z.1 i i)) /
        (∏ i : Fin d, (1 + (τ ^ 2 / 2) * partialJacobianLeft G (Ψ z).1 z.1 i i)) := by
  have hLower : (1 + (τ ^ 2 / 2) • partialJacobianLeft G (Ψ z).1 z.1).IsLowerTriangular :=
    Matrix.blockTriangular_one.add fun i j hij ↦ by
      simp [isLowerTriangular_partialJacobianLeft hLeft hij]
  have hUpper : (1 + (τ ^ 2 / 2) • partialJacobianRight G (Ψ z).1 z.1).IsUpperTriangular :=
    Matrix.blockTriangular_one.add fun i j hji ↦ by
      simp [isUpperTriangular_partialJacobianRight hRight hji]
  have hdetL :
      (1 + (τ ^ 2 / 2) • partialJacobianLeft G (Ψ z).1 z.1).det =
        ∏ i : Fin d, (1 + (τ ^ 2 / 2) * partialJacobianLeft G (Ψ z).1 z.1 i i) := by
    rw [Matrix.det_of_isLowerTriangular _ hLower]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hdetR :
      (1 + (τ ^ 2 / 2) • partialJacobianRight G (Ψ z).1 z.1).det =
        ∏ i : Fin d, (1 + (τ ^ 2 / 2) * partialJacobianRight G (Ψ z).1 z.1 i i) := by
    rw [Matrix.det_of_isUpperTriangular hUpper]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hdetL_ne : (1 + (τ ^ 2 / 2) • partialJacobianLeft G (Ψ z).1 z.1).det ≠ 0 := hdetL.symm ▸ hdet
  rw [det_fderiv_implicitVerletStep hΨ hDiffΨ hDiffG hdetL_ne, hdetR, hdetL]

/-- Volume preservation of a coordinate-triangular unit-mass implicit Verlet step whenever the
diagonal partial derivatives `partialJacobianLeft G (Ψ z).1 z.1 i i` and
`partialJacobianRight G (Ψ z).1 z.1 i i` coincide for every coordinate `i`. -/
theorem det_fderiv_implicitVerletStep_eq_one_of_diag_eq
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ w, (Ψ w).1 = w.1 + (τ / 2) • ((Ψ w).2 + w.2) ∧ (Ψ w).2 = w.2 - τ • G (Ψ w).1 w.1)
    (hDiffΨ : DifferentiableAt ℝ Ψ z)
    (hDiffG : DifferentiableAt ℝ (Function.uncurry G) ((Ψ z).1, z.1))
    (hLeft : ∀ i : Fin d, ∀ Q₁ Q₂ : EuclideanSpace ℝ (Fin d),
      (∀ k ≤ i, Q₁ k = Q₂ k) → G Q₁ z.1 i = G Q₂ z.1 i)
    (hRight : ∀ i : Fin d, ∀ q₁ q₂ : EuclideanSpace ℝ (Fin d),
      (∀ k ≥ i, q₁ k = q₂ k) → G (Ψ z).1 q₁ i = G (Ψ z).1 q₂ i)
    (hdet : (∏ i : Fin d, (1 + (τ ^ 2 / 2) * partialJacobianLeft G (Ψ z).1 z.1 i i)) ≠ 0)
    (hDiag : ∀ i : Fin d,
      partialJacobianLeft G (Ψ z).1 z.1 i i = partialJacobianRight G (Ψ z).1 z.1 i i) :
    (fderiv ℝ Ψ z).det = 1 := by
  rw [det_fderiv_implicitVerletStep_of_coord_triangular hΨ hDiffΨ hDiffG hLeft hRight hdet]
  have hnum :
      (∏ i : Fin d, (1 + (τ ^ 2 / 2) * partialJacobianRight G (Ψ z).1 z.1 i i)) =
        ∏ i : Fin d, (1 + (τ ^ 2 / 2) * partialJacobianLeft G (Ψ z).1 z.1 i i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hDiag i]
  rw [hnum]
  exact div_self hdet

end ImplicitVerlet

/-! ### 4. Quantitative second-order matrix-determinant and ratio expansions -/

section DeterminantExpansion

private lemma abs_one_add_mul_le {x R s : ℝ} (hx : |x| ≤ R) (hs : |s| ≤ 1) :
    |1 + s * x| ≤ 1 + R := by
  have h : |s * x| ≤ R := by
    rw [abs_mul]; exact (mul_le_mul hs hx (abs_nonneg _) zero_le_one).trans_eq (one_mul R)
  exact (abs_add_le 1 _).trans (by rw [abs_one]; linarith)

private lemma abs_prod_one_add_mul_le {ι : Type*} (S : Finset ι) {a : ι → ℝ} {R s : ℝ}
    (ha : ∀ i ∈ S, |a i| ≤ R) (hs : |s| ≤ 1) :
    |∏ i ∈ S, (1 + s * a i)| ≤ (1 + R) ^ S.card := by
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦
    abs_one_add_mul_le (ha i hi) hs).trans_eq (by simp)

private lemma abs_prod_one_add_mul_sub_one_le {ι : Type*} (S : Finset ι)
    {a : ι → ℝ} {R s : ℝ} (hR : 0 ≤ R) (ha : ∀ i ∈ S, |a i| ≤ R) (hs : |s| ≤ 1) :
    |(∏ i ∈ S, (1 + s * a i)) - 1| ≤ (S.card : ℝ) * R * (1 + R) ^ S.card * |s| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have haS : ∀ i ∈ S, |a i| ≤ R := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hax : |a x| ≤ R := ha x (Finset.mem_insert_self x S)
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    let P := ∏ i ∈ S, (1 + s * a i)
    have hP : |P| ≤ (1 + R) ^ S.card := abs_prod_one_add_mul_le S haS hs
    have hpow : (1 + R) ^ S.card ≤ (1 + R) ^ (S.card + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    have h1 : |P - 1| ≤ (S.card : ℝ) * R * (1 + R) ^ (S.card + 1) * |s| :=
      (ih haS).trans (by gcongr)
    have h2 : |s * a x * P| ≤ R * (1 + R) ^ (S.card + 1) * |s| := by
      rw [abs_mul, abs_mul]
      calc
        |s| * |a x| * |P| ≤ |s| * R * (1 + R) ^ S.card := by gcongr
        _ = R * (1 + R) ^ S.card * |s| := by ring
        _ ≤ R * (1 + R) ^ (S.card + 1) * |s| := by gcongr
    have hsplit : (1 + s * a x) * P - 1 = (P - 1) + s * a x * P := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma exists_abs_prod_one_add_mul_sub_quad_le {ι : Type*} (S : Finset ι)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ (a : ι → ℝ) (s : ℝ), (∀ i ∈ S, |a i| ≤ R) → |s| ≤ 1 →
      |(∏ i ∈ S, (1 + s * a i)) - (1 + s * (∑ i ∈ S, a i) +
          (s ^ 2 / 2) * ((∑ i ∈ S, a i) ^ 2 - ∑ i ∈ S, a i ^ 2))| ≤ C * |s| ^ 3 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
  | @insert x S hx ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨(1 + R) * C + R * ((S.card : ℝ) ^ 2 * R ^ 2), by positivity, fun a s ha hs ↦ ?_⟩
    have haS : ∀ i ∈ S, |a i| ≤ R := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hax : |a x| ≤ R := ha x (Finset.mem_insert_self x S)
    let P := ∏ i ∈ S, (1 + s * a i)
    let e1 := ∑ i ∈ S, a i
    let q2 := ∑ i ∈ S, a i ^ 2
    let e2 := (e1 ^ 2 - q2) / 2
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    have hident :
        (1 + s * a x) * P - (1 + s * (a x + e1) + (s ^ 2 / 2) * ((a x + e1) ^ 2 - (a x ^ 2 + q2))) =
          (1 + s * a x) * (P - (1 + s * e1 + (s ^ 2 / 2) * (e1 ^ 2 - q2))) +
            s ^ 3 * (a x * e2) := by dsimp only [e2]; ring
    rw [hident]
    have h1x : |1 + s * a x| ≤ 1 + R := abs_one_add_mul_le hax hs
    have he1 : |e1| ≤ (S.card : ℝ) * R :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum haS).trans_eq (by simp))
    have hq2 : |q2| ≤ (S.card : ℝ) * R ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ R ^ 2) (fun i hi ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (haS i hi) 2)).trans_eq (by simp))
    have he2 : |e2| ≤ (S.card : ℝ) ^ 2 * R ^ 2 := by
      have hcard : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow two_ne_zero S.card
      have hdiv : |e2| = |e1 ^ 2 - q2| / 2 := by dsimp only [e2]; rw [abs_div, Nat.abs_ofNat]
      have h12 : |e1 ^ 2| ≤ ((S.card : ℝ) * R) ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) he1 2
      have hnum : |e1 ^ 2 - q2| ≤ ((S.card : ℝ) * R) ^ 2 + (S.card : ℝ) * R ^ 2 :=
        (abs_sub _ _).trans (add_le_add h12 hq2)
      have hsub : (S.card : ℝ) * R ^ 2 ≤ (S.card : ℝ) ^ 2 * R ^ 2 := by gcongr
      rw [hdiv]; linarith
    have ht1 : |(1 + s * a x) * (P - (1 + s * e1 + (s ^ 2 / 2) * (e1 ^ 2 - q2)))| ≤
        (1 + R) * (C * |s| ^ 3) := by
      rw [abs_mul]; exact mul_le_mul h1x (hC a s haS hs) (abs_nonneg _) (by positivity)
    have ht2 : |s ^ 3 * (a x * e2)| ≤ |s| ^ 3 * (R * ((S.card : ℝ) ^ 2 * R ^ 2)) := by
      rw [abs_mul, abs_pow, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hax he2 (abs_nonneg _) hR) (by positivity)
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

private lemma sum_lt_mul_symm_eq_trace_sq_sub_diag {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), A p.2 p.1 * A p.1 p.2) =
      ((A ^ 2).trace - ∑ i : Fin d, A i i ^ 2) / 2 := by
  let Slt := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)
  let Sgt := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.2 < p.1)
  let Sdiag := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)
  have hbij : ∑ p ∈ Sgt, A p.1 p.2 * A p.2 p.1 = ∑ p ∈ Slt, A p.2 p.1 * A p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp; simpa [Sgt, Slt] using hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
    · intro p hp; exact ⟨(p.2, p.1), by simpa [Sgt, Slt] using hp, rfl⟩
  have hcomm : ∑ p ∈ Slt, A p.1 p.2 * A p.2 p.1 = ∑ p ∈ Slt, A p.2 p.1 * A p.1 p.2 :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hdiag : ∑ p ∈ Sdiag, A p.1 p.2 * A p.2 p.1 = ∑ i : Fin d, A i i ^ 2 := by
    refine (Finset.sum_bij (fun (i : Fin d) _ ↦ (i, i)) ?_ ?_ ?_ ?_).symm
    · intro i _; simp [Sdiag]
    · intro i₁ _ i₂ _ h; exact (Prod.ext_iff.mp h).1
    · rintro ⟨i, j⟩ hp
      simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      subst hp; exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro i _; exact sq (A i i)
  have huniv : (Finset.univ : Finset (Fin d × Fin d)) = (Slt ∪ Sgt) ∪ Sdiag := by
    ext p
    simp only [Slt, Sgt, Sdiag, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj1 : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hdisj2 : Disjoint (Slt ∪ Sgt) Sdiag := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Slt, Sgt, Sdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    exact hp1.elim (fun h ↦ h.ne hp2) (fun h ↦ h.ne' hp2)
  have htr : (A ^ 2).trace =
      (∑ p ∈ Slt, A p.1 p.2 * A p.2 p.1) + (∑ p ∈ Sgt, A p.1 p.2 * A p.2 p.1) +
        ∑ p ∈ Sdiag, A p.1 p.2 * A p.2 p.1 := by
    calc
      (A ^ 2).trace = ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)), A p.1 p.2 * A p.2 p.1 := by
        rw [sq, Matrix.trace, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply]
      _ = _ := by rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  rw [htr, hcomm, hbij, hdiag]; ring

private lemma swap_prod_one_add_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    {i j : Fin d} (hij : i < j) :
    Equiv.Perm.sign (Equiv.swap i j) •
        (∏ k : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (Equiv.swap i j k) k) =
      -(s ^ 2 * (A j i * A i j) * ∏ k ∈ (Finset.univ.erase i).erase j, (1 + s * A k k)) := by
  have hne : i ≠ j := hij.ne
  rw [Equiv.Perm.sign_swap hne, Units.neg_smul, one_smul]; congr 1
  have hj_mem : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hbi : ((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (Equiv.swap i j i) i = s * A j i := by
    simp [Equiv.swap_apply_left, Matrix.one_apply_ne hne.symm]
  have hbj : ((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (Equiv.swap i j j) j = s * A i j := by
    simp [Equiv.swap_apply_right, Matrix.one_apply_ne hne]
  have hrest :
      (∏ k ∈ (Finset.univ.erase i).erase j,
          ((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (Equiv.swap i j k) k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, (1 + s * A k k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hbi, hbj, hrest]; ring

private lemma sum_support_two_eq_sum_lt {d : ℕ} (f : Equiv.Perm (Fin d) → ℝ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ.support.card = 2), f σ) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), f (Equiv.swap p.1 p.2) := by
  refine (Finset.sum_bij (fun (p : Fin d × Fin d) _ ↦ Equiv.swap p.1 p.2) ?_ ?_ ?_
    (fun _ _ ↦ rfl)).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Equiv.Perm.card_support_swap hp.ne
  · intro p₁ hp₁ p₂ hp₂ hswap
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 : Equiv.swap p₁.1 p₁.2 p₁.1 = Equiv.swap p₂.1 p₂.2 p₁.1 := by rw [hswap]
    rw [Equiv.swap_apply_left] at h1
    by_cases hp12 : p₁.1 = p₂.1
    · rw [hp12, Equiv.swap_apply_left] at h1; exact Prod.ext hp12 h1
    · by_cases hp12' : p₁.1 = p₂.2
      · rw [hp12', Equiv.swap_apply_right] at h1
        exact False.elim (lt_asymm (hp₁.trans_eq h1) (hp₂.trans_eq hp12'.symm))
      · rw [Equiv.swap_apply_of_ne_of_ne hp12 hp12'] at h1
        exact False.elim (hp₁.ne' h1)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.card_support_eq_two] at hσ
    obtain ⟨x, y, hxy, rfl⟩ := hσ
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨(x, y), by simp [hlt], rfl⟩
    · exact ⟨(y, x), by simp [hgt], Equiv.swap_comm y x⟩

private lemma abs_det_term_le_of_three_le_support {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {R s : ℝ} (hR : 0 ≤ R) (hA : ∀ i j, |A i j| ≤ R) (hs : |s| ≤ 1)
    {σ : Equiv.Perm (Fin d)} (hσ : 3 ≤ σ.support.card) :
    |Equiv.Perm.sign σ • ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (σ i) i| ≤
      (1 + R) ^ d * |s| ^ 3 := by
  have habs_sign :
      |Equiv.Perm.sign σ • ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (σ i) i| =
        ∏ i : Fin d, |((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (σ i) i| := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Finset.abs_prod]
  rw [habs_sign]
  have hsub : σ.support ⊆ (Finset.univ : Finset (Fin d)) := Finset.subset_univ _
  rw [← Finset.prod_sdiff hsub]
  have hsupp :
      (∏ i ∈ σ.support, |((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (σ i) i|) ≤
        ((1 + R) * |s|) ^ σ.support.card :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ by
      have hne : σ i ≠ i := Equiv.Perm.mem_support.mp hi
      simp only [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.smul_apply,
        smul_eq_mul, abs_mul]
      calc
        |s| * |A (σ i) i| ≤ |s| * R := by gcongr; exact hA (σ i) i
        _ ≤ |s| * (1 + R) := by gcongr; linarith
        _ = (1 + R) * |s| := by ring)).trans_eq (by simp)
  have hcompl :
      (∏ i ∈ Finset.univ \ σ.support, |((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (σ i) i|) ≤
        (1 + R) ^ (Finset.univ \ σ.support).card :=
    (Finset.prod_le_prod₀ (g := fun _ ↦ 1 + R) (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ by
      have hfix : σ i = i := by simpa [Finset.mem_sdiff, Equiv.Perm.mem_support] using hi
      rw [hfix]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      exact abs_one_add_mul_le (hA i i) hs)).trans_eq (by simp)
  have hcard : (Finset.univ \ σ.support).card + σ.support.card = d := by
    simpa using Finset.card_sdiff_add_card_eq_card hsub
  have hs_pow : |s| ^ σ.support.card ≤ |s| ^ 3 := pow_le_pow_of_le_one (abs_nonneg s) hs hσ
  calc
    (∏ i ∈ Finset.univ \ σ.support, |((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (σ i) i|) *
        (∏ i ∈ σ.support, |((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (σ i) i|)
      ≤ (1 + R) ^ (Finset.univ \ σ.support).card * ((1 + R) * |s|) ^ σ.support.card :=
        mul_le_mul hcompl hsupp (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    _ = ((1 + R) ^ (Finset.univ \ σ.support).card * (1 + R) ^ σ.support.card) *
          |s| ^ σ.support.card := by rw [mul_pow]; ring
    _ = (1 + R) ^ d * |s| ^ σ.support.card := by rw [← pow_add, hcard]
    _ ≤ (1 + R) ^ d * |s| ^ 3 := by gcongr

/-- Quantitative uniform second-order expansion of `det (1 + s • A)`: for every dimension `d` and
entry bound `R ≥ 0`, there exists `C ≥ 0` such that for all `A : Matrix (Fin d) (Fin d) ℝ` with
`∀ i j, |A i j| ≤ R` and all `s : ℝ` with `|s| ≤ 1`,
`|(1 + s • A).det - (1 + s * A.trace + (s ^ 2 / 2) * (A.trace ^ 2 - (A ^ 2).trace))| ≤ C * |s| ^ 3`.
-/
theorem exists_abs_det_one_add_smul_sub_le (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ),
      (∀ i j, |A i j| ≤ R) → |s| ≤ 1 →
        |(1 + s • A).det - (1 + s * A.trace + (s ^ 2 / 2) * (A.trace ^ 2 - (A ^ 2).trace))| ≤
          C * |s| ^ 3 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_abs_prod_one_add_mul_sub_quad_le (Finset.univ : Finset (Fin d)) hR
  let C₂ : ℝ := (d : ℝ) ^ 2 * (R ^ 2 * ((d : ℝ) * R * (1 + R) ^ d))
  let C₃ : ℝ := (Nat.factorial d : ℝ) * (1 + R) ^ d
  refine ⟨C₁ + C₂ + C₃, by positivity, fun A s hA hs ↦ ?_⟩
  let term : Equiv.Perm (Fin d) → ℝ := fun σ ↦
    Equiv.Perm.sign σ • ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) + s • A) (σ i) i
  let P0 := (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun σ ↦ σ.support.card = 0)
  let P2 := (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun σ ↦ σ.support.card = 2)
  let P3 := (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun σ ↦ 3 ≤ σ.support.card)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin d))) = (P0 ∪ P2) ∪ P3 := by
    ext σ
    simp only [P0, P2, P3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    have := Equiv.Perm.card_support_ne_one σ; omega
  have hdisj02 : Disjoint P0 P2 := Finset.disjoint_left.mpr fun σ h0 h2 ↦ by
    simp only [P0, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h2; omega
  have hdisj3 : Disjoint (P0 ∪ P2) P3 := Finset.disjoint_left.mpr fun σ h02 h3 ↦ by
    simp only [P0, P2, P3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h02 h3; omega
  have hdet : (1 + s • A).det = (∑ σ ∈ P0, term σ) + (∑ σ ∈ P2, term σ) + ∑ σ ∈ P3, term σ := by
    rw [Matrix.det_apply, huniv, Finset.sum_union hdisj3, Finset.sum_union hdisj02]
  have hP0_eq : P0 = {1} := by ext σ; simp [P0]
  have hterm1 : ∑ σ ∈ P0, term σ = ∏ i : Fin d, (1 + s * A i i) := by
    rw [hP0_eq, Finset.sum_singleton]; dsimp only [term]; rw [map_one, one_smul]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hbound1 :
      |(∑ σ ∈ P0, term σ) -
          (1 + s * A.trace + (s ^ 2 / 2) * (A.trace ^ 2 - ∑ i : Fin d, A i i ^ 2))| ≤
        C₁ * |s| ^ 3 := by
    rw [hterm1]; simpa [Matrix.trace] using hC₁ (fun i ↦ A i i) s (fun i _ ↦ hA i i) hs
  have hlead :
      (s ^ 2 / 2) * ((A ^ 2).trace - ∑ i : Fin d, A i i ^ 2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
          s ^ 2 * (A p.2 p.1 * A p.1 p.2) := by
    calc
      (s ^ 2 / 2) * ((A ^ 2).trace - ∑ i : Fin d, A i i ^ 2)
        = s ^ 2 * (((A ^ 2).trace - ∑ i : Fin d, A i i ^ 2) / 2) := by ring
      _ = s ^ 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
            A p.2 p.1 * A p.1 p.2 := by rw [← sum_lt_mul_symm_eq_trace_sq_sub_diag A]
      _ = _ := Finset.mul_sum _ _ _
  have hP2_sum :
      (∑ σ ∈ P2, term σ) + (s ^ 2 / 2) * ((A ^ 2).trace - ∑ i : Fin d, A i i ^ 2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
          -(s ^ 2 * (A p.2 p.1 * A p.1 p.2) *
            ((∏ k ∈ (Finset.univ.erase p.1).erase p.2, (1 + s * A k k)) - 1)) := by
    rw [sum_support_two_eq_sum_lt, hlead, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [term]; rw [swap_prod_one_add_smul A s hp]; ring
  have hbound2 :
      |(∑ σ ∈ P2, term σ) + (s ^ 2 / 2) * ((A ^ 2).trace - ∑ i : Fin d, A i i ^ 2)| ≤
        C₂ * |s| ^ 3 := by
    let Slt := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)
    rw [hP2_sum]
    have hcard_lt : (Slt.card : ℝ) ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast (by simpa [sq] using Finset.card_le_univ Slt : Slt.card ≤ d ^ 2)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum
      (g := fun _ ↦ (R ^ 2 * ((d : ℝ) * R * (1 + R) ^ d)) * |s| ^ 3) (fun p _ ↦ ?_)).trans ?_
    · let S' := (Finset.univ.erase p.1).erase p.2
      have hcardS' : S'.card ≤ d := by simpa using Finset.card_le_univ S'
      have hcardS'_cast : (S'.card : ℝ) ≤ d := by exact_mod_cast hcardS'
      have hpowS' : (1 + R) ^ S'.card ≤ (1 + R) ^ d := pow_le_pow_right₀ (by linarith) hcardS'
      have hsub : |(∏ k ∈ S', (1 + s * A k k)) - 1| ≤ (d : ℝ) * R * (1 + R) ^ d * |s| :=
        (abs_prod_one_add_mul_sub_one_le S' hR (fun k _ ↦ hA k k) hs).trans (by gcongr)
      have hprodA : |A p.2 p.1 * A p.1 p.2| ≤ R * R := by
        rw [abs_mul]; exact mul_le_mul (hA p.2 p.1) (hA p.1 p.2) (abs_nonneg _) hR
      rw [abs_neg, abs_mul, abs_mul, abs_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hprodA (by positivity)) hsub
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · simp only [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard_lt (by positivity)).trans_eq (by dsimp [C₂]; ring)
  have hbound3 : |∑ σ ∈ P3, term σ| ≤ C₃ * |s| ^ 3 := by
    have hcard3 : (P3.card : ℝ) ≤ (Nat.factorial d : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_perm] using Finset.card_le_univ P3 :
        P3.card ≤ Nat.factorial d)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 + R) ^ d * |s| ^ 3) (fun σ hσ ↦ ?_)).trans ?_
    · simp only [P3, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact abs_det_term_le_of_three_le_support hR hA hs hσ
    · simp only [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard3 (by positivity)).trans_eq (by dsimp [C₃]; ring)
  have hsplit :
      (1 + s • A).det - (1 + s * A.trace + (s ^ 2 / 2) * (A.trace ^ 2 - (A ^ 2).trace)) =
        ((∑ σ ∈ P0, term σ) -
            (1 + s * A.trace + (s ^ 2 / 2) * (A.trace ^ 2 - ∑ i : Fin d, A i i ^ 2))) +
          ((∑ σ ∈ P2, term σ) + (s ^ 2 / 2) * ((A ^ 2).trace - ∑ i : Fin d, A i i ^ 2)) +
          ∑ σ ∈ P3, term σ := by rw [hdet]; ring
  rw [hsplit]
  have htri :
      |(((∑ σ ∈ P0, term σ) -
            (1 + s * A.trace + (s ^ 2 / 2) * (A.trace ^ 2 - ∑ i : Fin d, A i i ^ 2))) +
          ((∑ σ ∈ P2, term σ) + (s ^ 2 / 2) * ((A ^ 2).trace - ∑ i : Fin d, A i i ^ 2))) +
          ∑ σ ∈ P3, term σ| ≤
        |(∑ σ ∈ P0, term σ) -
            (1 + s * A.trace + (s ^ 2 / 2) * (A.trace ^ 2 - ∑ i : Fin d, A i i ^ 2))| +
          |(∑ σ ∈ P2, term σ) + (s ^ 2 / 2) * ((A ^ 2).trace - ∑ i : Fin d, A i i ^ 2)| +
          |∑ σ ∈ P3, term σ| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Asymptotic `=O[𝓝 0]` second-order expansion of `(1 + s • A s).det` for any matrix family
`A : ℝ → Matrix (Fin d) (Fin d) ℝ` that is entrywise bounded near `0`. -/
theorem isBigO_det_one_add_smul {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (hA : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j, |A s i j| ≤ R) :
    (fun s ↦
      (1 + s • A s).det -
        (1 + s * (A s).trace + (s ^ 2 / 2) * ((A s).trace ^ 2 - (A s ^ 2).trace))) =O[𝓝 0]
      fun s ↦ s ^ 3 := by
  obtain ⟨C, _, hC⟩ := exists_abs_det_one_add_smul_sub_le d (le_max_right R 0)
  refine Asymptotics.IsBigO.of_bound C ?_
  have hs1 : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with s hs
    simpa [Real.dist_eq] using hs
  filter_upwards [hA, hs1] with s hsA hs
  simpa [Real.norm_eq_abs, abs_pow] using
    hC (A s) s (fun i j ↦ (hsA i j).trans (le_max_left R 0)) hs

private lemma entry_le_sum_abs {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |M i j| ≤ ∑ x : Fin d, ∑ y : Fin d, |M x y| := by
  have hj : |M i j| ≤ ∑ y : Fin d, |M i y| :=
    Finset.single_le_sum (f := fun y ↦ |M i y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  exact hj.trans (Finset.single_le_sum (f := fun x ↦ ∑ y : Fin d, |M x y|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- Asymptotic `=O[𝓝 0]` second-order expansion of `(1 + s • A).det` for a constant matrix `A`. -/
theorem isBigO_det_one_add_smul_const {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (fun s : ℝ ↦
      (1 + s • A).det - (1 + s * A.trace + (s ^ 2 / 2) * (A.trace ^ 2 - (A ^ 2).trace))) =O[𝓝 0]
      fun s ↦ s ^ 3 :=
  isBigO_det_one_add_smul (R := ∑ x : Fin d, ∑ y : Fin d, |A x y|)
    (Eventually.of_forall fun _ i j ↦ entry_le_sum_abs A i j)

private lemma abs_trace_le_of_entry_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (hM : ∀ i j, |M i j| ≤ R) :
    |M.trace| ≤ (d : ℝ) * R :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ ↦ hM i i)).trans_eq (by simp))

private lemma abs_trace_sq_le_of_entry_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hM : ∀ i j, |M i j| ≤ R) :
    |(M ^ 2).trace| ≤ (d : ℝ) ^ 2 * R ^ 2 := by
  simp only [sq, Matrix.trace, Matrix.diag_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) * (R * R)) (fun i _ ↦ ?_)).trans_eq
    (by simp; ring)
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ R * R) (fun j _ ↦ ?_)).trans_eq (by simp)
  rw [abs_mul]
  exact mul_le_mul (hM i j) (hM j i) (abs_nonneg _) hR

private lemma ratio_quad_poly_remainder_bound {T₁ T₂ s tA tB sA sB : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hs1 : |s| ≤ 1)
    (htA : |tA| ≤ T₁) (htB : |tB| ≤ T₁) (hsA : |sA| ≤ T₂) (hsB : |sB| ≤ T₂) (htB2 : tB ^ 2 ≤ T₂) :
    |(1 + s * tA + (s ^ 2 / 2) * (tA ^ 2 - sA)) -
        (1 + s * tB + (s ^ 2 / 2) * (tB ^ 2 - sB)) *
          (1 + s * (tA - tB) + (s ^ 2 / 2) * ((tB - tA) ^ 2 + (sB - sA)))| ≤
      (T₁ * (2 * T₁ ^ 2 + T₂) + T₂ * (2 * T₁) + T₂ * (2 * T₁ ^ 2 + T₂)) * |s| ^ 3 := by
  have hpoly_id :
      (1 + s * tA + (s ^ 2 / 2) * (tA ^ 2 - sA)) -
          (1 + s * tB + (s ^ 2 / 2) * (tB ^ 2 - sB)) *
            (1 + s * (tA - tB) + (s ^ 2 / 2) * ((tB - tA) ^ 2 + (sB - sA))) =
        -(s ^ 3 * ((tB * ((tB - tA) ^ 2 + (sB - sA)) + (tB ^ 2 - sB) * (tA - tB)) / 2 +
          s * ((tB ^ 2 - sB) * ((tB - tA) ^ 2 + (sB - sA))) / 4)) := by ring
  rw [hpoly_id, abs_neg, abs_mul, abs_pow, mul_comm (|s| ^ 3)]
  have htBA : |tB - tA| ≤ 2 * T₁ := (abs_sub _ _).trans (by linarith)
  have htAB : |tA - tB| ≤ 2 * T₁ := by rw [abs_sub_comm]; exact htBA
  have hdiff_s : |sB - sA| ≤ 2 * T₂ := (abs_sub _ _).trans (by linarith)
  have hB_quad : |tB ^ 2 - sB| ≤ 2 * T₂ := by
    have : |tB ^ 2| ≤ T₂ := by rwa [abs_of_nonneg (sq_nonneg tB)]
    exact (abs_sub _ _).trans (by linarith)
  have hquad_BA : |(tB - tA) ^ 2 + (sB - sA)| ≤ 4 * T₁ ^ 2 + 2 * T₂ := by
    have hsq : |(tB - tA) ^ 2| ≤ 4 * T₁ ^ 2 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) htBA 2).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)
  have hterm1 :
      |(tB * ((tB - tA) ^ 2 + (sB - sA)) + (tB ^ 2 - sB) * (tA - tB)) / 2| ≤
        T₁ * (2 * T₁ ^ 2 + T₂) + T₂ * (2 * T₁) := by
    rw [abs_div, Nat.abs_ofNat]
    have hp1 : |tB * ((tB - tA) ^ 2 + (sB - sA))| ≤ T₁ * (4 * T₁ ^ 2 + 2 * T₂) := by
      rw [abs_mul]; exact mul_le_mul htB hquad_BA (abs_nonneg _) hT₁
    have hp2 : |(tB ^ 2 - sB) * (tA - tB)| ≤ (2 * T₂) * (2 * T₁) := by
      rw [abs_mul]; exact mul_le_mul hB_quad htAB (abs_nonneg _) (by positivity)
    have hsum := (abs_add_le _ _).trans (add_le_add hp1 hp2)
    linarith
  have hterm2 :
      |s * ((tB ^ 2 - sB) * ((tB - tA) ^ 2 + (sB - sA))) / 4| ≤ T₂ * (2 * T₁ ^ 2 + T₂) := by
    rw [abs_div, Nat.abs_ofNat, abs_mul, abs_mul]
    have hp : |tB ^ 2 - sB| * |(tB - tA) ^ 2 + (sB - sA)| ≤ (2 * T₂) * (4 * T₁ ^ 2 + 2 * T₂) :=
      mul_le_mul hB_quad hquad_BA (abs_nonneg _) (by positivity)
    have hs_hp := mul_le_mul hs1 hp (by positivity) zero_le_one
    linarith
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
    (by positivity)

/-- Quantitative uniform second-order expansion of the determinant ratio
`(1 + s • A).det / (1 + s • B).det`: for every dimension `d` and entry bound `R ≥ 0`, there exist
`δ > 0` and `C ≥ 0` such that for all `A B : Matrix (Fin d) (Fin d) ℝ` with
`∀ i j, |A i j| ≤ R` and `∀ i j, |B i j| ≤ R` and all `s : ℝ` with `|s| ≤ δ`, one has
`1 / 2 ≤ (1 + s • B).det` (so the denominator is strictly positive) and the second-order ratio
remainder is bounded in absolute value by `C * |s| ^ 3`. -/
theorem exists_pos_abs_det_one_add_smul_div_sub_le (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (s : ℝ),
      (∀ i j, |A i j| ≤ R) → (∀ i j, |B i j| ≤ R) → |s| ≤ δ →
        1 / 2 ≤ (1 + s • B).det ∧
          |(1 + s • A).det / (1 + s • B).det -
              (1 + s * (A - B).trace +
                (s ^ 2 / 2) * (((B - A).trace) ^ 2 + (B ^ 2 - A ^ 2).trace))| ≤
            C * |s| ^ 3 := by
  obtain ⟨C₀, hC₀, hdetExp⟩ := exists_abs_det_one_add_smul_sub_le d hR
  let T₁ : ℝ := (d : ℝ) * R
  let T₂ : ℝ := (d : ℝ) ^ 2 * R ^ 2
  let K : ℝ := T₁ + T₂ + C₀
  let δ : ℝ := min 1 (1 / (2 * (K + 1)))
  let Qmax : ℝ := 1 + 2 * T₁ + 2 * T₁ ^ 2 + T₂
  let Cpoly : ℝ := T₁ * (2 * T₁ ^ 2 + T₂) + T₂ * (2 * T₁) + T₂ * (2 * T₁ ^ 2 + T₂)
  let C : ℝ := 2 * (Cpoly + C₀ + C₀ * Qmax)
  refine ⟨δ, by positivity, C, by positivity, fun A B s hA hB hsδ ↦ ?_⟩
  have hs1 : |s| ≤ 1 := hsδ.trans (min_le_left _ _)
  have hs_sq : |s| ^ 2 ≤ |s| := by rw [sq]; exact mul_le_of_le_one_right (abs_nonneg s) hs1
  have hs_cube : |s| ^ 3 ≤ |s| := by
    calc
      |s| ^ 3 = |s| ^ 2 * |s| := by ring
      _ ≤ 1 * |s| := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg s) hs1) (abs_nonneg s)
      _ = |s| := one_mul _
  have htA : |A.trace| ≤ T₁ := abs_trace_le_of_entry_le hA
  have htB : |B.trace| ≤ T₁ := abs_trace_le_of_entry_le hB
  have hsA : |(A ^ 2).trace| ≤ T₂ := abs_trace_sq_le_of_entry_le hR hA
  have hsB : |(B ^ 2).trace| ≤ T₂ := abs_trace_sq_le_of_entry_le hR hB
  have htB2 : B.trace ^ 2 ≤ T₂ := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) htB 2).trans_eq (by dsimp only [T₁, T₂]; ring)
  have hremA := hdetExp A s hA hs1
  have hremB := hdetExp B s hB hs1
  have hdetB_half : 1 / 2 ≤ (1 + s • B).det := by
    let PB := 1 + s * B.trace + (s ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace)
    have hsplitB : (1 + s • B).det - 1 =
        ((1 + s • B).det - PB) + s * B.trace + (s ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace) := by
      dsimp only [PB]; ring
    have hB_quad : |B.trace ^ 2 - (B ^ 2).trace| ≤ 2 * T₂ := by
      have : |B.trace ^ 2| ≤ T₂ := by rwa [abs_of_nonneg (sq_nonneg _)]
      exact (abs_sub _ _).trans (by linarith)
    have hp1 : |s * B.trace| ≤ T₁ * |s| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right htB (abs_nonneg s)
    have hp2 : |(s ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace)| ≤ T₂ * |s| := by
      rw [abs_mul, abs_div, Nat.abs_ofNat, abs_pow]
      have hsq : (|s| ^ 2 / 2) * |B.trace ^ 2 - (B ^ 2).trace| ≤ (|s| / 2) * (2 * T₂) :=
        mul_le_mul (by linarith) hB_quad (abs_nonneg _) (by positivity)
      linarith
    have hK_bound : |(1 + s • B).det - 1| ≤ K * |s| := by
      rw [hsplitB]
      have htri :
          |(((1 + s • B).det - PB) + s * B.trace) +
              (s ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace)| ≤
            |(1 + s • B).det - PB| + |s * B.trace| +
              |(s ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hremB1 : |(1 + s • B).det - PB| ≤ C₀ * |s| :=
        hremB.trans (mul_le_mul_of_nonneg_left hs_cube hC₀)
      dsimp only [K] at *; linarith
    have hs_inv : |s| ≤ 1 / (2 * (K + 1)) := hsδ.trans (min_le_right _ _)
    have hle_half : |(1 + s • B).det - 1| ≤ 1 / 2 := by
      have hK0 : 0 ≤ K := by positivity
      have hhalf : (K + 1) * (1 / (2 * (K + 1))) = 1 / 2 := by
        have hne : K + 1 ≠ 0 := by positivity
        field_simp
      calc
        |(1 + s • B).det - 1| ≤ K * |s| := hK_bound
        _ ≤ K * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hs_inv hK0
        _ ≤ (K + 1) * (1 / (2 * (K + 1))) := by gcongr; linarith
        _ = 1 / 2 := hhalf
    have := neg_le_of_abs_le hle_half; linarith
  refine ⟨hdetB_half, ?_⟩
  have hdetB_pos : 0 < (1 + s • B).det := by linarith
  let PA := 1 + s * A.trace + (s ^ 2 / 2) * (A.trace ^ 2 - (A ^ 2).trace)
  let PB := 1 + s * B.trace + (s ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace)
  let Q := 1 + s * (A.trace - B.trace) +
    (s ^ 2 / 2) * ((B.trace - A.trace) ^ 2 + ((B ^ 2).trace - (A ^ 2).trace))
  have hQ_eq :
      1 + s * (A - B).trace + (s ^ 2 / 2) * (((B - A).trace) ^ 2 + (B ^ 2 - A ^ 2).trace) = Q := by
    simp only [Q, Matrix.trace_sub]
  rw [hQ_eq, div_sub' hdetB_pos.ne', abs_div, abs_of_pos hdetB_pos, div_le_iff₀ hdetB_pos]
  have hQ_bound : |Q| ≤ Qmax := by
    have htAB : |A.trace - B.trace| ≤ 2 * T₁ := (abs_sub _ _).trans (by linarith)
    have htBA : |B.trace - A.trace| ≤ 2 * T₁ := (abs_sub _ _).trans (by linarith)
    have hsBA : |(B ^ 2).trace - (A ^ 2).trace| ≤ 2 * T₂ := (abs_sub _ _).trans (by linarith)
    have hq1 : |s * (A.trace - B.trace)| ≤ 2 * T₁ := by
      rw [abs_mul]; exact (mul_le_mul hs1 htAB (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hq2 : |(s ^ 2 / 2) * ((B.trace - A.trace) ^ 2 + ((B ^ 2).trace - (A ^ 2).trace))| ≤
        2 * T₁ ^ 2 + T₂ := by
      rw [abs_mul, abs_div, Nat.abs_ofNat, abs_pow]
      have hs2 : |s| ^ 2 / 2 ≤ 1 / 2 := by
        have h2 : |s| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs1
        linarith
      have hba2 : |(B.trace - A.trace) ^ 2| ≤ 4 * T₁ ^ 2 := by
        rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) htBA 2).trans_eq (by ring)
      have hsq : |(B.trace - A.trace) ^ 2 + ((B ^ 2).trace - (A ^ 2).trace)| ≤
          4 * T₁ ^ 2 + 2 * T₂ :=
        (abs_add_le _ _).trans (by linarith)
      exact (mul_le_mul hs2 hsq (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have htri :
        |(1 + s * (A.trace - B.trace)) +
            (s ^ 2 / 2) * ((B.trace - A.trace) ^ 2 + ((B ^ 2).trace - (A ^ 2).trace))| ≤
          |1| + |s * (A.trace - B.trace)| +
            |(s ^ 2 / 2) * ((B.trace - A.trace) ^ 2 + ((B ^ 2).trace - (A ^ 2).trace))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le (1 : ℝ) _) le_rfl)
    dsimp only [Q, Qmax] at *; rw [abs_one] at htri; linarith
  have hpoly := ratio_quad_poly_remainder_bound (by positivity) (by positivity)
    hs1 htA htB hsA hsB htB2
  have hsplit : (1 + s • A).det - (1 + s • B).det * Q =
      (PA - PB * Q) + ((1 + s • A).det - PA) - ((1 + s • B).det - PB) * Q := by
    dsimp only [PA, PB]; ring
  have hnum : |(1 + s • A).det - (1 + s • B).det * Q| ≤ (Cpoly + C₀ + C₀ * Qmax) * |s| ^ 3 := by
    rw [hsplit]
    have htri : |(PA - PB * Q) + ((1 + s • A).det - PA) - ((1 + s • B).det - PB) * Q| ≤
        |PA - PB * Q| + |(1 + s • A).det - PA| + |(1 + s • B).det - PB| * |Q| := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul]; exact add_le_add (abs_add_le _ _) le_rfl
    have hremBQ : |(1 + s • B).det - PB| * |Q| ≤ (C₀ * |s| ^ 3) * Qmax :=
      mul_le_mul hremB hQ_bound (abs_nonneg _) (by positivity)
    dsimp only [Cpoly] at hpoly ⊢; linarith
  calc
    |(1 + s • A).det - (1 + s • B).det * Q|
      ≤ (Cpoly + C₀ + C₀ * Qmax) * |s| ^ 3 := hnum
    _ = (C * |s| ^ 3) * (1 / 2) := by dsimp only [C]; ring
    _ ≤ (C * |s| ^ 3) * (1 + s • B).det :=
      mul_le_mul_of_nonneg_left hdetB_half (by positivity)

/-- Asymptotic `=O[𝓝 0]` second-order expansion of the determinant ratio
`(1 + s • A s).det / (1 + s • B s).det` for any matrix families `A B : ℝ → Matrix (Fin d) (Fin d) ℝ`
that are entrywise bounded near `0`. -/
theorem isBigO_det_one_add_smul_div {d : ℕ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {R : ℝ}
    (hAB : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j, |A s i j| ≤ R ∧ |B s i j| ≤ R) :
    (fun s ↦
      (1 + s • A s).det / (1 + s • B s).det -
        (1 + s * (A s - B s).trace +
          (s ^ 2 / 2) * (((B s - A s).trace) ^ 2 + (B s ^ 2 - A s ^ 2).trace))) =O[𝓝 0]
      fun s ↦ s ^ 3 := by
  obtain ⟨δ, hδ, C, _, hC⟩ := exists_pos_abs_det_one_add_smul_div_sub_le d (le_max_right R 0)
  refine Asymptotics.IsBigO.of_bound C ?_
  have hsδ : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ δ := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with s hs
    simpa [Real.dist_eq] using hs
  filter_upwards [hAB, hsδ] with s hsAB hs
  simpa [Real.norm_eq_abs, abs_pow] using
    (hC (A s) (B s) s (fun i j ↦ (hsAB i j).1.trans (le_max_left R 0))
      (fun i j ↦ (hsAB i j).2.trans (le_max_left R 0)) hs).2

/-- Asymptotic `=O[𝓝 0]` second-order expansion of `(1 + s • A).det / (1 + s • B).det` for constant
matrices `A, B : Matrix (Fin d) (Fin d) ℝ`. -/
theorem isBigO_det_one_add_smul_div_const {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (fun s : ℝ ↦
      (1 + s • A).det / (1 + s • B).det -
        (1 + s * (A - B).trace +
          (s ^ 2 / 2) * (((B - A).trace) ^ 2 + (B ^ 2 - A ^ 2).trace))) =O[𝓝 0]
      fun s ↦ s ^ 3 := by
  refine isBigO_det_one_add_smul_div
    (R := (∑ x : Fin d, ∑ y : Fin d, |A x y|) + ∑ x : Fin d, ∑ y : Fin d, |B x y|)
    (Eventually.of_forall fun _ i j ↦ ?_)
  have hAij := entry_le_sum_abs A i j
  have hBij := entry_le_sum_abs B i j
  have hAn : 0 ≤ ∑ x : Fin d, ∑ y : Fin d, |A x y| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hBn : 0 ≤ ∑ x : Fin d, ∑ y : Fin d, |B x y| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact ⟨by linarith, by linarith⟩

end DeterminantExpansion

end Papers.arxiv_2206_06901
