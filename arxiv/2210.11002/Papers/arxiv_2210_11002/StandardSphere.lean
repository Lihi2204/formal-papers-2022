module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Cant, "Contactomorphisms of the
   sphere without translated points", arXiv:2210.11002, https://arxiv.org/abs/2210.11002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Contact.Flat
public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Basic

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Standard Contact Structure and Reeb Flow on `S^{2n-1}`

This module formalizes the standard contact geometry of the odd-dimensional unit sphere
`S^{2n-1} ⊂ ℂ^n ≅ ℝ^{2n}` used in Sections 2 and 3 of Dylan Cant, *Contactomorphisms of the
sphere without translated points*, `arXiv:2210.11002`.

## Main declarations

* `Papers.arxiv_2210_11002.stdComplexSymplecticForm`: the standard symplectic form
  `ω(u, v) = 2 Im ⟪u, v⟫_ℂ` on `ℂ^n = EuclideanSpace ℂ (Fin n)`, compatible with the standard
  complex structure (`stdComplexSymplecticForm_compatible`).
* `Papers.arxiv_2210_11002.StdSphere`: the unit sphere `S^{2n-1}` in `EuclideanSpace ℂ (Fin n)`.
* `Papers.arxiv_2210_11002.stdSphereContactForm`: the standard contact form `α_{\mathrm{std}}`
  on `S^{2n-1}`, proved to be a contact form (`isContactForm_stdSphereContactForm`) and shown
  to coincide in real coordinates `(x, y) ∈ ℝ^n × ℝ^n` with `∑ᵢ (xᵢ dyᵢ - yᵢ dxᵢ)`
  (`stdSphereContactForm_realCoords`).
* `Papers.arxiv_2210_11002.mvfderiv_reebVectorField_stdSphereContactForm`: identification of the
  Reeb vector field of `α_{\mathrm{std}}` as `R(z) = i z`.
* `Papers.arxiv_2210_11002.stdSphereReebFlow`,
  `Papers.arxiv_2210_11002.isMIntegralCurve_stdSphereReebFlow`,
  `Papers.arxiv_2210_11002.flowOf_reebVectorField_stdSphereContactForm`: the explicit global Reeb
  flow `(t, z) ↦ e^{it} z` and its identification with the maximal flow of `R`.
* `Papers.arxiv_2210_11002.hopfProj`,
  `Papers.arxiv_2210_11002.hopfProj_eq_iff_exists_reebFlow`,
  `Papers.arxiv_2210_11002.exists_disjoint_reebOrbit_open_nhds`: the Hopf fibration
  `S^{2n-1} → CP^{n-1}`, identification of Reeb orbits with Hopf fibers, and Hausdorff
  separation of points on distinct Reeb orbits by flow-saturated open neighborhoods.

## Source correspondence

* Section 2 (standard contact form `α_{\mathrm{std}} = ∑ᵢ (xᵢ dyᵢ - yᵢ dxᵢ)`):
  `stdSphereContactForm`, `stdSphereContactForm_apply_sum`, `stdSphereContactForm_realCoords`,
  `isContactForm_stdSphereContactForm`.
* Section 2 (Reeb vector field `R(z) = i z` and Reeb flow `z(t) = e^{it} z(0)`):
  `mvfderiv_reebVectorField_stdSphereContactForm`,
  `mvfderiv_reebVectorField_stdSphereContactForm_realCoords`, `stdSphereReebFlow`,
  `isMIntegralCurve_stdSphereReebFlow`, `flowOf_reebVectorField_stdSphereContactForm`.
* Section 2–3 (Reeb orbits as Hopf fibers and open separation via `CP^{n-1}`):
  `hopfProj`, `hopfProj_eq_iff_exists_reebFlow`, `exists_disjoint_reebOrbit_open_nhds`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Metric Module
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2210_11002

/-! ### Standard symplectic form on `ℂ^n` and coordinate identifications -/

/-- The standard symplectic form `ω(u, v) = 2 Im ⟪u, v⟫_ℂ` on `ℂ^n = EuclideanSpace ℂ (Fin n)`.
With `⟪u, v⟫_ℂ = ∑ᵢ conj(uᵢ) vᵢ`, this expands to `2 ∑ᵢ (Re(uᵢ) Im(vᵢ) - Im(uᵢ) Re(vᵢ))`. -/
def stdComplexSymplecticForm (n : ℕ) : TauCeti.SymplecticForm (EuclideanSpace ℂ (Fin n)) where
  toBilinForm :=
    LinearMap.mk₂ ℝ (fun u v : EuclideanSpace ℂ (Fin n) ↦ 2 * (inner ℂ u v).im)
      (fun u₁ u₂ v ↦ by
        rw [inner_add_left, Complex.add_im, mul_add])
      (fun r u v ↦ by
        rw [← IsScalarTower.algebraMap_smul ℂ r u, inner_smul_left]
        simp [mul_left_comm])
      (fun u v₁ v₂ ↦ by
        rw [inner_add_right, Complex.add_im, mul_add])
      (fun r u v ↦ by
        rw [← IsScalarTower.algebraMap_smul ℂ r v, inner_smul_right]
        simp [mul_left_comm])
  isAlt u := by
    simp only [LinearMap.mk₂_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    norm_cast
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl (B := LinearMap.mk₂ ℝ
      (fun u v : EuclideanSpace ℂ (Fin n) ↦ 2 * (inner ℂ u v).im)
      (fun u₁ u₂ v ↦ by rw [inner_add_left, Complex.add_im, mul_add])
      (fun r u v ↦ by
        rw [← IsScalarTower.algebraMap_smul ℂ r u, inner_smul_left]
        simp [mul_left_comm])
      (fun u v₁ v₂ ↦ by rw [inner_add_right, Complex.add_im, mul_add])
      (fun r u v ↦ by
        rw [← IsScalarTower.algebraMap_smul ℂ r v, inner_smul_right]
        simp [mul_left_comm]))
      (fun u ↦ by
        simp only [LinearMap.mk₂_apply, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal]
        norm_cast)).nondegenerate_iff_separatingLeft.mpr ?_
    intro u hu
    have hI := hu (Complex.I • u)
    simp only [LinearMap.mk₂_apply, inner_smul_right, Complex.I_mul_im,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hI
    norm_cast at hI
    have hnorm : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
    exact norm_eq_zero.mp hnorm

/-- Evaluation of the standard symplectic form on `ℂ^n` in terms of the Hermitian inner product. -/
@[simp]
theorem stdComplexSymplecticForm_apply (n : ℕ) (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexSymplecticForm n u v = 2 * (inner ℂ u v).im :=
  rfl

/-- Coordinate expansion of the standard symplectic form on `ℂ^n`:
`ω(u, v) = 2 ∑ᵢ (Re(uᵢ) Im(vᵢ) - Im(uᵢ) Re(vᵢ))`. -/
theorem stdComplexSymplecticForm_apply_sum (n : ℕ) (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexSymplecticForm n u v =
      2 * ∑ i : Fin n, ((u i).re * (v i).im - (u i).im * (v i).re) := by
  rw [stdComplexSymplecticForm_apply, PiLp.inner_apply, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Compatibility identity `ω(u, (1/2) i v) = ⟪u, v⟫_ℝ` between the standard symplectic form,
multiplication by `i`, and the real Euclidean inner product on `ℂ^n`. -/
theorem stdComplexSymplecticForm_compatible (n : ℕ) (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexSymplecticForm n u ((2⁻¹ : ℝ) • (Complex.I • v)) = inner ℝ u v := by
  rw [stdComplexSymplecticForm_apply, ← IsScalarTower.algebraMap_smul ℂ (2⁻¹ : ℝ) (Complex.I • v),
    inner_smul_right, inner_smul_right, Complex.coe_algebraMap, Complex.im_ofReal_mul,
    Complex.I_mul_im]
  have hre : (inner ℂ u v).re = inner ℝ u v := by
    simp [PiLp.inner_apply, Complex.re_sum, Complex.mul_re, mul_comm]
  rw [hre]
  ring

/-- Linear equivalence identifying `ℝ^n × ℝ^n` with `ℂ^n` via `(x, y) ↦ (xᵢ + i yᵢ)ᵢ`. -/
def realToComplexLinearEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun p := WithLp.toLp 2 (fun i : Fin n ↦ (⟨p.1 i, p.2 i⟩ : ℂ))
  invFun z := (WithLp.toLp 2 (fun i : Fin n ↦ (z i).re),
    WithLp.toLp 2 (fun i : Fin n ↦ (z i).im))
  left_inv p := by ext i <;> rfl
  right_inv z := by ext i; exact Complex.eta (z i)
  map_add' p q := by ext i; exact Complex.ext rfl rfl
  map_smul' r p := by
    ext i
    exact Complex.ext (by simp) (by simp)

/-- Continuous `ℝ`-linear equivalence identifying `ℝ^n × ℝ^n` with `ℂ^n` via
`(x, y) ↦ (xᵢ + i yᵢ)ᵢ`. -/
def realToComplexCLE (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  (realToComplexLinearEquiv n).toContinuousLinearEquiv

@[simp]
theorem realToComplexCLE_apply (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    realToComplexCLE n (x, y) i = ⟨x i, y i⟩ :=
  rfl

@[simp]
theorem realToComplexCLE_symm_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (realToComplexCLE n).symm z =
      (WithLp.toLp 2 (fun i : Fin n ↦ (z i).re), WithLp.toLp 2 (fun i : Fin n ↦ (z i).im)) :=
  rfl

/-- Under `(x, y) ↦ x + i y`, the symplectic form `stdComplexSymplecticForm n` is twice the
standard symplectic form `TauCeti.stdSymplecticForm` on `ℝ^n × ℝ^n`. -/
theorem realToComplexCLE_stdComplexSymplecticForm (n : ℕ)
    (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    stdComplexSymplecticForm n (realToComplexCLE n (x₁, y₁)) (realToComplexCLE n (x₂, y₂)) =
      2 * TauCeti.stdSymplecticForm (x₁, y₁) (x₂, y₂) := by
  rw [stdComplexSymplecticForm_apply_sum, TauCeti.stdSymplecticForm_apply,
    PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [realToComplexCLE_apply, mul_comm]

/-- Linear isometry equivalence identifying the `L²` Euclidean space `ℝ^{2n}`
(`EuclideanSpace ℝ (Fin n ⊕ Fin n)`) with `ℂ^n` (`EuclideanSpace ℂ (Fin n)`). -/
def realSumToComplexEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun w := WithLp.toLp 2 (fun i : Fin n ↦ (⟨w (Sum.inl i), w (Sum.inr i)⟩ : ℂ))
  invFun z := WithLp.toLp 2 (Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im))
  left_inv w := by
    ext k
    cases k <;> rfl
  right_inv z := by
    ext i
    exact Complex.eta (z i)
  map_add' w₁ w₂ := by
    ext i
    exact Complex.ext rfl rfl
  map_smul' r w := by
    ext i
    exact Complex.ext (by simp) (by simp)
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_mk]
    simp [sq]

@[simp]
theorem realSumToComplexEquiv_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    realSumToComplexEquiv n w i = ⟨w (Sum.inl i), w (Sum.inr i)⟩ :=
  rfl

/-! ### Standard contact form `α_{\mathrm{std}}` on `S^{2n-1}` -/

/-- For `1 ≤ n`, the real dimension of `ℂ^n` is `(2n - 1) + 1`, equipping the unit sphere
`S^{2n-1} ⊂ ℂ^n` with its smooth manifold structure modelled on `𝓡 (2 * n - 1)`. -/
scoped instance instFactFinrankComplex (n : ℕ) [Fact (1 ≤ n)] :
    Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = (2 * n - 1) + 1) :=
  ⟨by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    have hn : 1 ≤ n := Fact.out
    omega⟩

/-- The unit sphere `S^{2n-1}` in `ℂ^n = EuclideanSpace ℂ (Fin n)`. -/
abbrev StdSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1

/-- The standard contact form `α_{\mathrm{std}}` on `S^{2n-1} ⊂ ℂ^n`, obtained by restricting the
radial primitive `(1/2) ω(z, ·)` of `stdComplexSymplecticForm n` to the unit sphere. -/
def stdSphereContactForm (n : ℕ) [Fact (1 ≤ n)] :
    TauCeti.SmoothForm (𝓡 (2 * n - 1)) (StdSphere n) ℝ 1 :=
  (stdComplexSymplecticForm n).sphereContactForm (2 * n - 1)

/-- Defining formula for `stdSphereContactForm`. -/
theorem stdSphereContactForm_def (n : ℕ) [Fact (1 ≤ n)] :
    stdSphereContactForm n = (stdComplexSymplecticForm n).sphereContactForm (2 * n - 1) :=
  rfl

/-- Evaluation of `α_{\mathrm{std}}` on a tangent vector `v` at `z ∈ S^{2n-1}` equals
`Im ⟪z, dv⟫_ℂ`. -/
@[simp]
theorem stdSphereContactForm_apply (n : ℕ) [Fact (1 ≤ n)] (z : StdSphere n)
    (v : TangentSpace (𝓡 (2 * n - 1)) z) :
    (stdSphereContactForm n).1 z ![v] =
      (inner ℂ (z : EuclideanSpace ℂ (Fin n))
        (mvfderiv (𝓡 (2 * n - 1)) ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) z v)).im := by
  rw [stdSphereContactForm, TauCeti.SymplecticForm.sphereContactForm_apply,
    stdComplexSymplecticForm_apply]
  ring

/-- Complex coordinate sum formula for `α_{\mathrm{std}}` on `S^{2n-1}`:
`α_{\mathrm{std}}(v) = ∑ᵢ (Re(zᵢ) Im(wᵢ) - Im(zᵢ) Re(wᵢ))` where `w = dv`. -/
theorem stdSphereContactForm_apply_sum (n : ℕ) [Fact (1 ≤ n)] (z : StdSphere n)
    (v : TangentSpace (𝓡 (2 * n - 1)) z) :
    (stdSphereContactForm n).1 z ![v] =
      ∑ i : Fin n,
        (((z : EuclideanSpace ℂ (Fin n)) i).re *
            (mvfderiv (𝓡 (2 * n - 1)) ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) z v i).im -
          ((z : EuclideanSpace ℂ (Fin n)) i).im *
            (mvfderiv (𝓡 (2 * n - 1))
              ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) z v i).re) := by
  rw [stdSphereContactForm_apply, PiLp.inner_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Real coordinate formula for `α_{\mathrm{std}}` on `S^{2n-1} ⊂ ℝ^n × ℝ^n`: writing
`z = (x, y)` and `dv = (dx, dy)`, `α_{\mathrm{std}}(v) = ∑ᵢ (xᵢ dyᵢ - yᵢ dxᵢ)`. -/
theorem stdSphereContactForm_realCoords (n : ℕ) [Fact (1 ≤ n)] (z : StdSphere n)
    (v : TangentSpace (𝓡 (2 * n - 1)) z) :
    (stdSphereContactForm n).1 z ![v] =
      ∑ i : Fin n,
        (((realToComplexCLE n).symm (z : EuclideanSpace ℂ (Fin n))).1 i *
            ((realToComplexCLE n).symm (mvfderiv (𝓡 (2 * n - 1))
              ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) z v)).2 i -
          ((realToComplexCLE n).symm (z : EuclideanSpace ℂ (Fin n))).2 i *
            ((realToComplexCLE n).symm (mvfderiv (𝓡 (2 * n - 1))
              ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) z v)).1 i) :=
  stdSphereContactForm_apply_sum n z v

/-- The standard one-form `α_{\mathrm{std}}` on `S^{2n-1}` is a contact form. -/
theorem isContactForm_stdSphereContactForm (n : ℕ) [Fact (1 ≤ n)] :
    (stdSphereContactForm n).IsContactForm :=
  (stdComplexSymplecticForm n).isContactForm_sphereContactForm

/-! ### Reeb vector field and global Reeb flow on `S^{2n-1}` -/

/-- In ambient coordinates on `ℂ^n`, the Reeb vector field `R` of `α_{\mathrm{std}}` is
`R(z) = i • z`. -/
theorem mvfderiv_reebVectorField_stdSphereContactForm (n : ℕ) [Fact (1 ≤ n)]
    (z : StdSphere n) :
    mvfderiv (𝓡 (2 * n - 1)) ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) z
      ((stdSphereContactForm n).reebVectorField z) =
      Complex.I • (z : EuclideanSpace ℂ (Fin n)) := by
  have h := (stdComplexSymplecticForm n).mvfderiv_reebVectorField_sphereContactForm
    (n := 2 * n - 1) (stdComplexSymplecticForm_compatible n) z
  refine h.trans ?_
  rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- In real coordinates `(x, y) ∈ ℝ^n × ℝ^n`, the Reeb vector field of `α_{\mathrm{std}}` is
`R(x, y) = (-y, x)`. -/
theorem mvfderiv_reebVectorField_stdSphereContactForm_realCoords (n : ℕ) [Fact (1 ≤ n)]
    (z : StdSphere n) :
    (realToComplexCLE n).symm
        (mvfderiv (𝓡 (2 * n - 1)) ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) z
          ((stdSphereContactForm n).reebVectorField z)) =
      (-((realToComplexCLE n).symm (z : EuclideanSpace ℂ (Fin n))).2,
        ((realToComplexCLE n).symm (z : EuclideanSpace ℂ (Fin n))).1) := by
  rw [mvfderiv_reebVectorField_stdSphereContactForm]
  ext i <;> simp

/-- The explicit Reeb flow `(t, z) ↦ e^{it} • z` on `S^{2n-1}`. -/
def stdSphereReebFlow (n : ℕ) (t : ℝ) (z : StdSphere n) : StdSphere n :=
  ⟨Complex.exp (Complex.I * (t : ℂ)) • (z : EuclideanSpace ℂ (Fin n)), by
    have hunit : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact (Circle.exp t).norm_coe
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, hunit, one_mul, norm_eq_of_mem_sphere]⟩

/-- Ambient coercion of `stdSphereReebFlow`. -/
@[simp]
theorem coe_stdSphereReebFlow (n : ℕ) (t : ℝ) (z : StdSphere n) :
    (stdSphereReebFlow n t z : EuclideanSpace ℂ (Fin n)) =
      Complex.exp (Complex.I * (t : ℂ)) • (z : EuclideanSpace ℂ (Fin n)) :=
  rfl

/-- At time `t = 0`, the Reeb flow is the identity on `S^{2n-1}`. -/
@[simp]
theorem stdSphereReebFlow_zero (n : ℕ) (z : StdSphere n) :
    stdSphereReebFlow n 0 z = z := by
  ext
  simp

/-- Additive one-parameter group law for `stdSphereReebFlow`. -/
theorem stdSphereReebFlow_add (n : ℕ) (s t : ℝ) (z : StdSphere n) :
    stdSphereReebFlow n (s + t) z = stdSphereReebFlow n s (stdSphereReebFlow n t z) := by
  ext
  simp [Complex.ofReal_add, mul_add, Complex.exp_add, mul_smul]

/-- Flowing backward by `-t` inverts flowing forward by `t`. -/
@[simp]
theorem stdSphereReebFlow_neg_add (n : ℕ) (t : ℝ) (z : StdSphere n) :
    stdSphereReebFlow n (-t) (stdSphereReebFlow n t z) = z := by
  rw [← stdSphereReebFlow_add, neg_add_cancel, stdSphereReebFlow_zero]

/-- Flowing forward by `t` inverts flowing backward by `-t`. -/
@[simp]
theorem stdSphereReebFlow_add_neg (n : ℕ) (t : ℝ) (z : StdSphere n) :
    stdSphereReebFlow n t (stdSphereReebFlow n (-t) z) = z := by
  rw [← stdSphereReebFlow_add, add_neg_cancel, stdSphereReebFlow_zero]

/-- Every Reeb orbit on `(S^{2n-1}, α_{\mathrm{std}})` is `2π`-periodic. -/
theorem stdSphereReebFlow_periodic (n : ℕ) (t : ℝ) (z : StdSphere n) :
    stdSphereReebFlow n (t + 2 * Real.pi) z = stdSphereReebFlow n t z := by
  have hexp : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add,
      Complex.exp_add]
    rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  ext
  simp only [coe_stdSphereReebFlow, hexp]

/-- Joint smoothness of the Reeb flow `ℝ × S^{2n-1} → S^{2n-1}`. -/
theorem contMDiff_stdSphereReebFlow (n : ℕ) [Fact (1 ≤ n)] :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (2 * n - 1))) (𝓡 (2 * n - 1)) ω
      (fun p : ℝ × StdSphere n ↦ stdSphereReebFlow n p.1 p.2) := by
  refine ContMDiff.codRestrict_sphere ?_ _
  have hexp : ContDiff ℝ ω (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ω
      (Prod.fst : ℝ × StdSphere n → ℝ) :=
    contMDiff_fst
  have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (2 * n - 1))) (𝓡 (2 * n - 1)) ω
      (Prod.snd : ℝ × StdSphere n → StdSphere n) :=
    contMDiff_snd
  have hsmul : ContDiff ℝ ω
      (fun q : ℂ × EuclideanSpace ℂ (Fin n) ↦ q.1 • q.2) :=
    (isBoundedBilinearMap_smul (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n))).contDiff.restrict_scalars ℝ
  exact hsmul.contMDiff.comp
    ((hexp.contMDiff.comp hfst).prodMk_space
      ((contMDiff_coe_sphere (n := 2 * n - 1)).comp hsnd))

/-- Smoothness of each individual Reeb trajectory `t ↦ e^{it} • z`. -/
theorem contMDiff_stdSphereReebFlow_time (n : ℕ) [Fact (1 ≤ n)] (z : StdSphere n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 (2 * n - 1)) ω (fun t : ℝ ↦ stdSphereReebFlow n t z) :=
  (contMDiff_stdSphereReebFlow n).comp (contMDiff_id.prodMk contMDiff_const)

/-- Smoothness of the time-`t` Reeb diffeomorphism `z ↦ e^{it} • z`. -/
theorem contMDiff_stdSphereReebFlow_space (n : ℕ) [Fact (1 ≤ n)] (t : ℝ) :
    ContMDiff (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) ω (stdSphereReebFlow n t) :=
  (contMDiff_stdSphereReebFlow n).comp (contMDiff_const.prodMk contMDiff_id)

/-- Each curve `t ↦ e^{it} • z` is a global integral curve of the Reeb vector field of
`α_{\mathrm{std}}`. -/
theorem isMIntegralCurve_stdSphereReebFlow (n : ℕ) [Fact (1 ≤ n)] (z : StdSphere n) :
    IsMIntegralCurve (fun t ↦ stdSphereReebFlow n t z)
      (stdSphereContactForm n).reebVectorField := by
  intro t
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (2 * n - 1)) (fun s ↦ stdSphereReebFlow n s z) t :=
    (contMDiff_stdSphereReebFlow_time n z t).mdifferentiableAt (by simp)
  have hcoe : MDifferentiableAt (𝓡 (2 * n - 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) (stdSphereReebFlow n t z) :=
    (contMDiff_coe_sphere (n := 2 * n - 1) (m := ω)
      (stdSphereReebFlow n t z)).mdifferentiableAt (by simp)
  have hvel := TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ
  have hchain := TauCeti.Manifold.hasDerivAt_comp_curve hcoe hvel
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) (Complex.I * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hsmul : HasDerivAt
      (((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) ∘ fun s ↦ stdSphereReebFlow n s z)
      (Complex.I • (stdSphereReebFlow n t z : EuclideanSpace ℂ (Fin n))) t := by
    simpa [Function.comp_def, coe_stdSphereReebFlow, mul_smul] using
      hexp.smul_const (z : EuclideanSpace ℂ (Fin n))
  have hamb : mvfderiv (𝓡 (2 * n - 1)) ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n))
      (stdSphereReebFlow n t z)
      (TauCeti.Manifold.curveVelocity (𝓡 (2 * n - 1)) (fun s ↦ stdSphereReebFlow n s z) t) =
      mvfderiv (𝓡 (2 * n - 1)) ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n))
        (stdSphereReebFlow n t z)
        ((stdSphereContactForm n).reebVectorField (stdSphereReebFlow n t z)) :=
    (hchain.unique hsmul).trans (mvfderiv_reebVectorField_stdSphereContactForm n _).symm
  have hveq := injective_mvfderiv_subtypeVal_sphere (n := 2 * n - 1)
    (stdSphereReebFlow n t z) hamb
  rwa [← hveq]

/-- The Reeb vector field of `α_{\mathrm{std}}` on `S^{2n-1}` is complete. -/
theorem isComplete_reebVectorField_stdSphereContactForm (n : ℕ) [Fact (1 ≤ n)] :
    TauCeti.IsCompleteVectorField (stdSphereContactForm n).reebVectorField :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun z ↦
    ⟨fun t ↦ stdSphereReebFlow n t z, stdSphereReebFlow_zero n z,
      isMIntegralCurve_stdSphereReebFlow n z⟩

/-- The maximal flow of the Reeb vector field of `α_{\mathrm{std}}` agrees globally with
`stdSphereReebFlow`. -/
theorem flowOf_reebVectorField_stdSphereContactForm (n : ℕ) [Fact (1 ≤ n)] (t : ℝ)
    (z : StdSphere n) :
    TauCeti.flowOf (stdSphereContactForm n).reebVectorField t z = stdSphereReebFlow n t z := by
  have hv : ContMDiff (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)).tangent 1
      (fun y : StdSphere n ↦
        (⟨y, (stdSphereContactForm n).reebVectorField y⟩ :
          TangentBundle (𝓡 (2 * n - 1)) (StdSphere n))) :=
    (isContactForm_stdSphereContactForm n).contMDiff_reebVectorField.of_le (by simp)
  simpa using TauCeti.flowOf_eq_of_isMIntegralCurve hv (isMIntegralCurve_stdSphereReebFlow n z) t

/-! ### Hopf fibration `S^{2n-1} → CP^{n-1}` and separation of disjoint Reeb orbits -/

/-- Reindexing map from `StdSphere n` (`n ≥ 1`) to the unit sphere of
`EuclideanSpace ℂ (Fin ((n - 1) + 1))`. -/
def stdSphereToHopfSphere (n : ℕ) [Fact (1 ≤ n)] (z : StdSphere n) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin ((n - 1) + 1))) 1 :=
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel Fact.out)
  ⟨WithLp.toLp 2 (fun i : Fin ((n - 1) + 1) ↦ (z : EuclideanSpace ℂ (Fin n)) (e i)), by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq,
      Equiv.sum_comp e (fun j : Fin n ↦ ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2),
      ← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere, one_pow]⟩

/-- The Hopf fibration `S^{2n-1} → CP^{n-1}` (`n ≥ 1`). -/
def hopfProj (n : ℕ) [Fact (1 ≤ n)] (z : StdSphere n) :
    TauCeti.ComplexProjectiveSpace (n - 1) :=
  TauCeti.ComplexProjectiveSpace.mk (n - 1) (stdSphereToHopfSphere n z)

/-- The Hopf projection `S^{2n-1} → CP^{n-1}` is continuous. -/
@[continuity, fun_prop]
theorem continuous_hopfProj (n : ℕ) [Fact (1 ≤ n)] : Continuous (hopfProj n) := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel Fact.out)
  let L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin ((n - 1) + 1)) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin ((n - 1) + 1) ↦ z (e i))
      map_add' := fun z₁ z₂ ↦ by ext i; rfl
      map_smul' := fun c z ↦ by ext i; rfl }
  have h1 : Continuous (stdSphereToHopfSphere n) :=
    Continuous.subtype_mk (L.continuous_of_finiteDimensional.comp continuous_subtype_val) _
  exact (TauCeti.ComplexProjectiveSpace.continuous_mk (n - 1)).comp h1

/-- The Hopf projection `S^{2n-1} → CP^{n-1}` is surjective. -/
theorem hopfProj_surjective (n : ℕ) [Fact (1 ≤ n)] : Function.Surjective (hopfProj n) := by
  intro w
  obtain ⟨y, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective (n - 1) w
  let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (Nat.sub_add_cancel Fact.out).symm
  let z : StdSphere n :=
    ⟨WithLp.toLp 2 (fun j : Fin n ↦ (y : EuclideanSpace ℂ (Fin ((n - 1) + 1))) (e j)), by
      rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.norm_sq_eq,
        Equiv.sum_comp e (fun i ↦ ‖(y : EuclideanSpace ℂ (Fin ((n - 1) + 1))) i‖ ^ 2),
        ← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere, one_pow]⟩
  refine ⟨z, congrArg (TauCeti.ComplexProjectiveSpace.mk (n - 1)) ?_⟩
  ext i
  simp [stdSphereToHopfSphere, z, e]

/-- The Hopf projection is constant along every Reeb flow line. -/
@[simp]
theorem hopfProj_reebFlow (n : ℕ) [Fact (1 ≤ n)] (t : ℝ) (z : StdSphere n) :
    hopfProj n (stdSphereReebFlow n t z) = hopfProj n z := by
  let c : Metric.sphere (0 : ℂ) 1 :=
    ⟨Complex.exp (Complex.I * (t : ℂ)), by
      rw [Metric.mem_sphere, dist_zero_right, mul_comm]
      exact (Circle.exp t).norm_coe⟩
  have hsmul : stdSphereToHopfSphere n (stdSphereReebFlow n t z) =
      c • stdSphereToHopfSphere n z := by
    ext i
    rfl
  rw [hopfProj, hopfProj, hsmul, TauCeti.ComplexProjectiveSpace.mk_smul]

/-- Two points of `S^{2n-1}` have the same image under the Hopf fibration `S^{2n-1} → CP^{n-1}`
if and only if they lie on the same Reeb flow line. -/
theorem hopfProj_eq_iff_exists_reebFlow (n : ℕ) [Fact (1 ≤ n)] (p q : StdSphere n) :
    hopfProj n p = hopfProj n q ↔ ∃ t : ℝ, stdSphereReebFlow n t p = q := by
  constructor
  · intro hpq
    obtain ⟨c, hc⟩ := (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff (n - 1)
      (stdSphereToHopfSphere n p) (stdSphereToHopfSphere n q)).1 hpq
    refine ⟨Complex.arg ((c⁻¹ : Metric.sphere (0 : ℂ) 1) : ℂ), ?_⟩
    have hnorm : ‖((c⁻¹ : Metric.sphere (0 : ℂ) 1) : ℂ)‖ = 1 := norm_eq_of_mem_sphere c⁻¹
    have hexp : Complex.exp (Complex.I * (Complex.arg ((c⁻¹ : Metric.sphere (0 : ℂ) 1) : ℂ) : ℂ)) =
        ((c⁻¹ : Metric.sphere (0 : ℂ) 1) : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I ((c⁻¹ : Metric.sphere (0 : ℂ) 1) : ℂ)
      rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel Fact.out)
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    have hci := congrArg (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin ((n - 1) + 1))) 1 ↦
      (w : EuclideanSpace ℂ (Fin ((n - 1) + 1))) i) hc
    simp only [TauCeti.Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul,
      stdSphereToHopfSphere] at hci
    have hmul := congrArg (fun z : ℂ ↦ ((c⁻¹ : Metric.sphere (0 : ℂ) 1) : ℂ) * z) hci
    have hinv : ((c⁻¹ : Metric.sphere (0 : ℂ) 1) : ℂ) * (c : ℂ) = 1 :=
      inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere c)
    rw [← mul_assoc, hinv, one_mul] at hmul
    rw [coe_stdSphereReebFlow, PiLp.smul_apply, smul_eq_mul, hexp]
    exact hmul.symm
  · rintro ⟨t, rfl⟩
    exact (hopfProj_reebFlow n t p).symm

/-- **Hausdorff separation of disjoint Reeb orbits**: if `p, q ∈ S^{2n-1}` do not lie on the
same Reeb flow line, there exist open neighborhoods `U_p` of `p` and `U_q` of `q` such that no
Reeb flow line meets both `U_p` and `U_q`. -/
theorem exists_disjoint_reebOrbit_open_nhds (n : ℕ) [Fact (1 ≤ n)] {p q : StdSphere n}
    (hpq : ∀ t : ℝ, stdSphereReebFlow n t p ≠ q) :
    ∃ U_p U_q : Set (StdSphere n),
      IsOpen U_p ∧ IsOpen U_q ∧ p ∈ U_p ∧ q ∈ U_q ∧
      ∀ x ∈ U_p, ∀ y ∈ U_q, ∀ t : ℝ, stdSphereReebFlow n t x ≠ y := by
  have hne : hopfProj n p ≠ hopfProj n q := by
    intro h
    obtain ⟨t, ht⟩ := (hopfProj_eq_iff_exists_reebFlow n p q).1 h
    exact hpq t ht
  obtain ⟨V_p, V_q, hVp, hVq, hpV, hqV, hdisj⟩ := t2_separation hne
  refine ⟨hopfProj n ⁻¹' V_p, hopfProj n ⁻¹' V_q,
    hVp.preimage (continuous_hopfProj n), hVq.preimage (continuous_hopfProj n),
    hpV, hqV, fun x hx y hy t htxy ↦ ?_⟩
  have heq : hopfProj n x = hopfProj n y := by
    rw [← htxy, hopfProj_reebFlow]
  exact Set.disjoint_left.mp hdisj hx (heq ▸ hy)

end Papers.arxiv_2210_11002
