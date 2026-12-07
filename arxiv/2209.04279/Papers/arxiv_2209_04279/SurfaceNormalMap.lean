module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Manifold.PoincareHopf.Theorem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere

/-!
# Normal Map Vector Field for Surfaces in Euclidean 3-Space

Formalization of Section 4 (*Normal map for surfaces*) of *The normal map as a vector field*
(`arXiv:2209.04279`, lines 152–171):

* **3D surface normal map `surfaceNormalMap`**: for a regular `C²` surface patch
  `σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` with inward unit normal field `n` and
  target point `p : EuclideanSpace ℝ (Fin 3)`, defines
  `F(u, v, ρ) = σ(u, v) + ρ • n(u, v) - p` on `EuclideanSpace ℝ (Fin 3)`.
* **Principal frame Jacobian & 3D Poincaré index (Equation (6))**: at a critical point
  `(u*, v*, ρ*)` where `(e₁, e₂, n)` is a positively oriented orthonormal principal frame with
  principal curvatures `k₁, k₂` (`dn(wᵢ) = -kᵢ • eᵢ`), proves `det DF = (1 - ρ* k₁)(1 - ρ* k₂)`
  and `PoincareHopf.vectorFieldIndex F (u*, v*, ρ*) = SignType.sign ((1 - ρ* k₁) * (1 - ρ* k₂))`,
  identifying maxima (`ρ* > 1/k₁`), minima (`ρ* < 1/k₂`), and saddles (`1/k₂ < ρ* < 1/k₁`) of
  `D²_p(u, v) = ‖σ(u, v) - p‖²` via its second derivative along principal directions
  (`secondDeriv_surfaceDistSq_principal`).
* **Euler characteristic & focal-set winding relations**: establishes the Poincaré–Hopf index sums
  `χ(S²) = 2` and `χ(S³) = 0` on `Metric.sphere 0 1` in `ℝ³` and `ℝ⁴`, abstract index-partition
  identities `n⁺_p + n⁻_p - n⁰_p = 2` and `i_N + i_S = -2` (concrete `S²` `D²_p` Morse sums and
  the `S³` compactification of `surfaceNormalMap` with individual pole indices `i_N = -1` and
  `i_S = -1` are constructed in `SurfaceDistSqMorse` and `SurfaceCompactification`), and algebraic
  consistency of the Section 4 focal-set winding identities `w^{β₁}_p = n⁺_p - d`,
  `w^{β₂}_p = n⁻_p - d`, and `N_p = 2(w^{β₁}_p + w^{β₂}_p) + 2d` (`d = 1` for convex spheres).
* **Triaxial ellipsoid witness**: instantiates the theory on a non-spherical triaxial ellipsoid
  `(a cos u cos v, b sin u cos v, c sin v)` (`0 < c < b < a`) centered at `0`, verifying the axial
  critical points, their 3D Poincaré indices (`+1`, `-1`, `+1`), and the non-umbilic saddle second
  derivatives of `D²_0` (`ellipsoid_saddle_secondDeriv_witness`).

## Main declarations

* `Papers.arxiv_2209_04279.surfaceNormalMap`, `Papers.arxiv_2209_04279.surfaceFocalPoint`,
  `Papers.arxiv_2209_04279.surfaceDistSq`.
* `Papers.arxiv_2209_04279.det_of_orthonormal_principal_action`,
  `Papers.arxiv_2209_04279.vectorFieldIndex_surfaceNormalMap_principal`,
  `Papers.arxiv_2209_04279.sign_principal_product_cases`,
  `Papers.arxiv_2209_04279.secondDeriv_surfaceDistSq_principal`,
  `Papers.arxiv_2209_04279.secondDeriv_surfaceDistSq_principal_of_hasFDerivAt`.
* `Papers.arxiv_2209_04279.sum_vectorFieldIndex_sphereTwo_eq_two`,
  `Papers.arxiv_2209_04279.sum_vectorFieldIndex_sphereThree_eq_zero`,
  `Papers.arxiv_2209_04279.surface_morse_index_sum`,
  `Papers.arxiv_2209_04279.surface_pole_index_sum`,
  `Papers.arxiv_2209_04279.surface_focal_winding_relations`,
  `Papers.arxiv_2209_04279.surface_total_normals_eq`.
* `Papers.arxiv_2209_04279.ellipsoidPatch`, `Papers.arxiv_2209_04279.ellipsoidPolarPatch`,
  `Papers.arxiv_2209_04279.ellipsoid_axial_critical_signs`,
  `Papers.arxiv_2209_04279.ellipsoid_saddle_secondDeriv_witness`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 4, lines 152–171, Equation (6)):
  3D normal map Jacobian, Poincaré index formula, Euler characteristic sums on `S²` and `S³`,
  focal-set winding relations, and triaxial ellipsoid example.

## Formalization Notes

`surface_focal_winding_relations` and `surface_total_normals_eq` formalize the algebraic
consistency of the Section 4 focal-sheet winding relations `w^{β₁}_p = n⁺_p - d` and
`w^{β₂}_p = n⁻_p - d` taking those relations as explicit hypotheses, matching the source paper's
heuristic bifurcation discussion for convex spheres (`d = 1`) and explicit conjecture for general
immersed surfaces of Gauss-map degree `d` (left to future work in the source). For the concrete
`S²` `D²_p` Morse index sum and the `S³` compactification of the normal-map vector field with
individual pole indices `i_N = -1` and `i_S = -1`, see `SurfaceCompactification.lean`.
-/

public section

noncomputable section

open Bundle Filter Metric Module PaperLib Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff EuclideanSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2209_04279

/-! ### Section 4.1: Surface Normal Map, Focal Points, and Principal Frame Jacobian -/

section SurfaceNormalMapDefs

/-- Parameter pair `(u, v) : EuclideanSpace ℝ (Fin 2)` extracted from `(u, v, ρ) : ℝ³`. -/
def projUV (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q 0, q 1]

@[simp, grind =]
theorem projUV_apply_zero (q : EuclideanSpace ℝ (Fin 3)) : projUV q 0 = q 0 := by rfl

@[simp, grind =]
theorem projUV_apply_one (q : EuclideanSpace ℝ (Fin 3)) : projUV q 1 = q 1 := by rfl

/-- The 3D normal map vector field `F(u, v, ρ) = σ(u, v) + ρ • n(u, v) - p` of a surface patch
`σ : ℝ² → ℝ³` with unit normal field `n : ℝ² → ℝ³` relative to `p : ℝ³`. -/
def surfaceNormalMap (σ n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  σ (projUV q) + (q 2) • n (projUV q) - p

theorem surfaceNormalMap_def (σ n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p q : EuclideanSpace ℝ (Fin 3)) :
    surfaceNormalMap σ n p q = σ (projUV q) + (q 2) • n (projUV q) - p := by rfl

@[simp, grind =]
theorem surfaceNormalMap_apply (σ n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p q : EuclideanSpace ℝ (Fin 3)) :
    surfaceNormalMap σ n p q = σ (projUV q) + (q 2) • n (projUV q) - p := by rfl

/-- Focal sheet map `β_i(u, v) = σ(u, v) + k_i⁻¹ • n(u, v)` corresponding to principal curvature
`k_i`. -/
def surfaceFocalPoint (σ n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (k : EuclideanSpace ℝ (Fin 2) → ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  σ uv + (k uv)⁻¹ • n uv

theorem surfaceFocalPoint_def (σ n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (k : EuclideanSpace ℝ (Fin 2) → ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    surfaceFocalPoint σ n k uv = σ uv + (k uv)⁻¹ • n uv := by rfl

/-- Squared Euclidean distance `D²_p(u, v) = ‖σ(u, v) - p‖²` from `p : ℝ³` to the surface. -/
def surfaceDistSq (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) (uv : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖σ uv - p‖ ^ 2

theorem surfaceDistSq_def (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) (uv : EuclideanSpace ℝ (Fin 2)) :
    surfaceDistSq σ p uv = ‖σ uv - p‖ ^ 2 := by rfl

/-- Determinant of a `3 × 3` linear endomorphism on `EuclideanSpace ℝ (Fin 3)` that acts in
orthonormal bases `(b₁, b₂, b₃)` and `(e₁, e₂, n₀)` with `det(e₁, e₂, n₀) = det(b₁, b₂, b₃)` by
scaling `b₁ ↦ λ₁ e₁`, `b₂ ↦ λ₂ e₂`, `b₃ ↦ λ₃ n₀`. -/
theorem det_of_orthonormal_principal_action
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (b e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hdet_basis : b.toBasis.det e.toBasis = 1)
    (lam : Fin 3 → ℝ)
    (hA : ∀ i : Fin 3, A (b i) = lam i • e i) :
    A.det = lam 0 * lam 1 * lam 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap =
      b.toBasis.toMatrix e.toBasis * Matrix.diagonal lam := by
    ext i j
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, hA j, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Module.Basis.toMatrix_apply]
    ring
  have hdet_be : (b.toBasis.toMatrix e.toBasis).det = 1 := by
    rw [← Module.Basis.det_apply]
    exact hdet_basis
  rw [hmat, Matrix.det_mul, hdet_be, one_mul, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]

/-- Fréchet derivative of `surfaceNormalMap σ n p` at `q = (u, v, ρ)` given Fréchet derivatives
`Dσ` of `σ` and `Dn` of `n` at `(u, v)`. -/
theorem hasFDerivAt_surfaceNormalMap
    {σ n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {Dσ Dn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (p q : EuclideanSpace ℝ (Fin 3))
    (hσ : HasFDerivAt σ Dσ (projUV q))
    (hn : HasFDerivAt n Dn (projUV q)) :
    let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
    let p₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
    let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
    let pUV : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      p₀.smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        p₁.smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    HasFDerivAt (surfaceNormalMap σ n p)
      (Dσ.comp pUV + ((q 2) • Dn.comp pUV + p₂.smulRight (n (projUV q)))) q := by
  intro p₀ p₁ p₂ pUV
  have hpUV : HasFDerivAt projUV pUV q := by
    have heq : projUV = fun x : EuclideanSpace ℝ (Fin 3) ↦
        (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (x 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext x i; fin_cases i <;> simp [projUV, EuclideanSpace.basisFun_apply]
    rw [heq]
    exact (p₀.hasFDerivAt.smul_const _).add (p₁.hasFDerivAt.smul_const _)
  exact ((hσ.comp q hpUV).add (p₂.hasFDerivAt.smul (hn.comp q hpUV))).sub_const p

/-- At a critical point `q* = (u*, v*, ρ*)` of `surfaceNormalMap σ n p` whose Jacobian acts in
positively oriented orthonormal bases `(b₁, b₂, b₃)` and `(e₁, e₂, n₀)` with eigenvalues
`1 - ρ* k₁`, `1 - ρ* k₂`, `1`, the 3D Poincaré index equals
`SignType.sign ((1 - ρ* k₁) * (1 - ρ* k₂))`. -/
theorem vectorFieldIndex_surfaceNormalMap_principal
    {σ n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p q : EuclideanSpace ℝ (Fin 3)}
    (hcont : Continuous (surfaceNormalMap σ n p))
    (hcrit : surfaceNormalMap σ n p q = 0)
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : HasFDerivAt (surfaceNormalMap σ n p) A q)
    (b e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hdet_basis : b.toBasis.det e.toBasis = 1)
    {k₁ k₂ : ℝ}
    (hA0 : A (b 0) = (1 - q 2 * k₁) • e 0)
    (hA1 : A (b 1) = (1 - q 2 * k₂) • e 1)
    (hA2 : A (b 2) = (1 : ℝ) • e 2)
    (hk₁ : 1 - q 2 * k₁ ≠ 0) (hk₂ : 1 - q 2 * k₂ ≠ 0) :
    PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace])
        (v := fun x : EuclideanSpace ℝ (Fin 3) ↦
          (surfaceNormalMap σ n p x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
        (PoincareHopf.continuous_totalSpaceMk_model hcont) q =
      SignType.sign ((1 - q 2 * k₁) * (1 - q 2 * k₂)) := by
  have hdet : A.det = (1 - q 2 * k₁) * (1 - q 2 * k₂) := by
    have hd := det_of_orthonormal_principal_action A b e hdet_basis
      ![1 - q 2 * k₁, 1 - q 2 * k₂, 1] fun i ↦ by
        fin_cases i
        · exact hA0
        · exact hA1
        · exact hA2
    simpa [mul_one] using hd
  have hdet_ne : A.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hk₁ hk₂
  rw [PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt
    (by simp [finrank_euclideanSpace])
    (PoincareHopf.continuous_totalSpaceMk_model hcont) hcrit hA hdet_ne, hdet]

/-- Classification of the 3D Poincaré index `SignType.sign ((1 - ρ k₁)(1 - ρ k₂))` for convex
principal curvatures `0 < k₁ ≤ k₂`:
* above `ρ = 1/k₁` (`k₁⁻¹ < ρ`), index is `+1` (local maximum of `D²`);
* below `ρ = 1/k₂` (`ρ < k₂⁻¹`), index is `+1` (local minimum of `D²`);
* between the focal sheets (`k₂⁻¹ < ρ < k₁⁻¹`), index is `-1` (saddle of `D²`). -/
theorem sign_principal_product_cases {k₁ k₂ ρ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (k₁⁻¹ < ρ → (SignType.sign ((1 - ρ * k₁) * (1 - ρ * k₂)) : ℤ) = 1) ∧
    (ρ < k₂⁻¹ → (SignType.sign ((1 - ρ * k₁) * (1 - ρ * k₂)) : ℤ) = 1) ∧
    (k₂⁻¹ < ρ ∧ ρ < k₁⁻¹ → (SignType.sign ((1 - ρ * k₁) * (1 - ρ * k₂)) : ℤ) = -1) := by
  have hk₂ : 0 < k₂ := lt_of_lt_of_le hk₁ hk₁₂
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have h1 : 1 < ρ * k₁ := (inv_lt_iff_one_lt_mul₀ hk₁).1 hgt
    have h2 : 1 < ρ * k₂ := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hk₁₂
      (lt_trans (inv_pos.2 hk₁) hgt).le)
    have hprod : 0 < (1 - ρ * k₁) * (1 - ρ * k₂) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [sign_pos hprod]; rfl
  · have h2 : ρ * k₂ < 1 := by
      have hmul := (mul_lt_mul_iff_of_pos_right hk₂).2 hlt
      rwa [inv_mul_cancel₀ hk₂.ne'] at hmul
    have h1 : ρ * k₁ < 1 := by
      rcases le_total ρ 0 with hρ | hρ
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hρ hk₁.le) zero_lt_one
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk₁₂ hρ) h2
    have hprod : 0 < (1 - ρ * k₁) * (1 - ρ * k₂) := mul_pos (by linarith) (by linarith)
    rw [sign_pos hprod]; rfl
  · have h2 : 1 < ρ * k₂ := (inv_lt_iff_one_lt_mul₀ hk₂).1 hlo
    have h1 : ρ * k₁ < 1 := by
      have hmul := (mul_lt_mul_iff_of_pos_right hk₁).2 hhi
      rwa [inv_mul_cancel₀ hk₁.ne'] at hmul
    have hprod : (1 - ρ * k₁) * (1 - ρ * k₂) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [sign_neg hprod]; rfl

/-- Second derivative of `t ↦ surfaceDistSq σ p (uv + t • w)` at `t = 0` along a principal
direction `w` where `dσ(w) = e`, `dn(w) = -k • e`, `‖e‖ = 1`, `n` is orthogonal to `dσ(w)` near
`0`, and `σ uv - p = (-ρ) • n uv`: equals `2 * (1 - ρ * k)`. -/
theorem secondDeriv_surfaceDistSq_principal
    {σ n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} {uv w : EuclideanSpace ℝ (Fin 2)}
    {e : EuclideanSpace ℝ (Fin 3)} {k ρ : ℝ}
    (hσ : ContDiff ℝ 2 σ)
    (hn : HasDerivAt (fun t : ℝ ↦ n (uv + t • w)) ((-k) • e) 0)
    (hn_perp : ∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (fderiv ℝ σ (uv + t • w) w) (n (uv + t • w)) = 0)
    (hσw : fderiv ℝ σ uv w = e)
    (he : ‖e‖ = 1)
    (hcrit : σ uv - p = (-ρ) • n uv) :
    deriv (deriv fun t : ℝ ↦ surfaceDistSq σ p (uv + t • w)) 0 = 2 * (1 - ρ * k) := by
  let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ uv + t • w
  have hline_cd : ContDiff ℝ 2 line :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_d (t : ℝ) : HasDerivAt line w t := by
    simpa [line] using ((hasDerivAt_id t).smul_const w).const_add uv
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ σ (line t) - p
  have hγ_cd : ContDiff ℝ 2 γ := (hσ.comp hline_cd).sub contDiff_const
  have hγ_d (t : ℝ) : HasDerivAt γ (fderiv ℝ σ (line t) w) t := by
    have h1 := ((hσ.differentiable (by norm_num) (line t)).hasFDerivAt.comp_hasDerivAt t
      (hline_d t)).sub_const p
    simpa [γ] using h1
  have hγ_deriv_eq : deriv γ = fun t ↦ fderiv ℝ σ (line t) w :=
    funext fun t ↦ (hγ_d t).deriv
  have h0 : line 0 = uv := by simp [line]
  have hγ_d0 : deriv γ 0 = e := by
    rw [hγ_deriv_eq]
    dsimp only
    rw [h0, hσw]
  have hd2_at : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 :=
    (((contDiff_succ_iff_deriv.mp hγ_cd).2.2).differentiable one_ne_zero 0).hasDerivAt
  have hdn : HasDerivAt (fun t ↦ n (line t)) ((-k) • e) 0 := hn
  have horth_d : HasDerivAt (fun t ↦ inner ℝ (deriv γ t) (n (line t)))
      (inner ℝ (deriv γ 0) ((-k) • e) + inner ℝ (deriv (deriv γ) 0) (n (line 0))) 0 :=
    hd2_at.inner ℝ hdn
  have horth_zero :
      (fun t ↦ inner ℝ (deriv γ t) (n (line t))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
    hn_perp.mono fun t ht ↦ by
      rw [hγ_deriv_eq]
      exact ht
  have horth_uniq := horth_d.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
    horth_zero)
  rw [h0, hγ_d0, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    at horth_uniq
  have hinner_n : inner ℝ (n uv) (deriv (deriv γ) 0) = k := by
    rw [real_inner_comm]
    linarith
  have hf_eq : (fun t : ℝ ↦ surfaceDistSq σ p (uv + t • w)) = fun t ↦ inner ℝ (γ t) (γ t) :=
    funext fun t ↦ by simp [surfaceDistSq, γ, line]
  have hf_d1 (t : ℝ) :
      HasDerivAt (fun s ↦ inner ℝ (γ s) (γ s)) (2 * inner ℝ (γ t) (deriv γ t)) t := by
    convert (hγ_d t).inner ℝ (hγ_d t) using 1
    rw [← (hγ_d t).deriv, real_inner_comm (deriv γ t) (γ t)]
    ring
  have hf_deriv_eq : deriv (fun s ↦ inner ℝ (γ s) (γ s)) = fun t ↦ 2 * inner ℝ (γ t) (deriv γ t) :=
    funext fun t ↦ (hf_d1 t).deriv
  have hf_d2 : HasDerivAt (fun t ↦ 2 * inner ℝ (γ t) (deriv γ t))
      (2 * (inner ℝ (γ 0) (deriv (deriv γ) 0) + inner ℝ (deriv γ 0) (deriv γ 0))) 0 := by
    convert ((hγ_d 0).inner ℝ hd2_at).const_mul 2 using 2
    simp [hγ_deriv_eq]
  rw [hf_eq, hf_deriv_eq, hf_d2.deriv]
  have hγ0 : γ 0 = (-ρ) • n uv := by
    change σ (line 0) - p = (-ρ) • n uv
    rw [h0, hcrit]
  rw [hγ0, hγ_d0, real_inner_smul_left, hinner_n, real_inner_self_eq_norm_sq, he, one_pow]
  ring

/-- Convenience specialization of `secondDeriv_surfaceDistSq_principal` when `n` has Fréchet
derivative `Dn` at `uv` satisfying `Dn w = (-k) • e` along the principal direction `w`. -/
theorem secondDeriv_surfaceDistSq_principal_of_hasFDerivAt
    {σ n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} {uv w : EuclideanSpace ℝ (Fin 2)}
    {e : EuclideanSpace ℝ (Fin 3)} {k ρ : ℝ}
    {Dn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hσ : ContDiff ℝ 2 σ)
    (hn : HasFDerivAt n Dn uv)
    (hnw : Dn w = (-k) • e)
    (hn_perp : ∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (fderiv ℝ σ (uv + t • w) w) (n (uv + t • w)) = 0)
    (hσw : fderiv ℝ σ uv w = e)
    (he : ‖e‖ = 1)
    (hcrit : σ uv - p = (-ρ) • n uv) :
    deriv (deriv fun t : ℝ ↦ surfaceDistSq σ p (uv + t • w)) 0 = 2 * (1 - ρ * k) := by
  refine secondDeriv_surfaceDistSq_principal hσ ?_ hn_perp hσw he hcrit
  have hl : HasDerivAt (fun t : ℝ ↦ uv + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add uv
  have hn' : HasFDerivAt n Dn (uv + (0 : ℝ) • w) := by rwa [zero_smul, add_zero]
  have hcomp : HasDerivAt (fun t : ℝ ↦ n (uv + t • w)) (Dn w) 0 := hn'.comp_hasDerivAt 0 hl
  rw [hnw] at hcomp
  exact hcomp

end SurfaceNormalMapDefs

/-! ### Section 4.2: Euler Characteristic Sums on `S²` and `S³` and Focal-Set Winding -/

section SurfaceEulerAndFocalWinding

/-- Poincaré–Hopf index sum on the unit 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`:
the local indices of any continuous tangent vector field with finitely many zeros sum to
`χ(S²) = 2`. -/
theorem sum_vectorFieldIndex_sphereTwo_eq_two
    {v : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (v x))
    (hZ : {x | v x = 0}.Finite) :
    ∑ z ∈ hZ.toFinset,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
        (by simp [finrank_euclideanSpace]) hv z = 2 := by
  have hsum := PoincareHopf.sum_vectorFieldIndex_eq_eulerChar
    (E := EuclideanSpace ℝ (Fin 2)) (n := 1) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (by simp [finrank_euclideanSpace]) hv hZ
  have hchi : eulerChar (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
    rw [eulerChar_sphere (n := 2) (by simp [finrank_euclideanSpace])]
    norm_num
  exact hsum.trans hchi

/-- Poincaré–Hopf index sum on the unit 3-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`:
the local indices of any continuous tangent vector field with finitely many zeros sum to
`χ(S³) = 0`. -/
theorem sum_vectorFieldIndex_sphereThree_eq_zero
    {v : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (v x))
    (hZ : {x | v x = 0}.Finite) :
    ∑ z ∈ hZ.toFinset,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace]) hv z = 0 := by
  have hsum := PoincareHopf.sum_vectorFieldIndex_eq_eulerChar
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (by simp [finrank_euclideanSpace]) hv hZ
  have hchi : eulerChar (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 0 := by
    rw [eulerChar_sphere (n := 3) (by simp [finrank_euclideanSpace])]
    norm_num
  exact hsum.trans hchi

/-- On a topological 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, if the zeros of a
continuous tangent vector field partition into `posPts` (maxima, index `+1`), `negPts` (minima,
index `+1`), and `zeroPts` (saddles, index `-1`), Poincaré–Hopf (`χ(S²) = 2`) forces
`n⁺ + n⁻ - n⁰ = 2`. -/
theorem surface_morse_index_sum
    {v : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (v x))
    (hZ : {x | v x = 0}.Finite)
    (posPts negPts zeroPts : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hpart : hZ.toFinset = posPts ∪ (negPts ∪ zeroPts))
    (hd1 : Disjoint posPts (negPts ∪ zeroPts))
    (hd2 : Disjoint negPts zeroPts)
    (hpos : ∀ z ∈ posPts, PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
      (by simp [finrank_euclideanSpace]) hv z = 1)
    (hneg : ∀ z ∈ negPts, PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
      (by simp [finrank_euclideanSpace]) hv z = 1)
    (hzero : ∀ z ∈ zeroPts, PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
      (by simp [finrank_euclideanSpace]) hv z = -1) :
    (posPts.card : ℤ) + (negPts.card : ℤ) - (zeroPts.card : ℤ) = 2 := by
  have hsum := sum_vectorFieldIndex_sphereTwo_eq_two hv hZ
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_congr rfl hpos,
    Finset.sum_congr rfl hneg, Finset.sum_congr rfl hzero] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at hsum
  linarith

/-- On the two-point compactification `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`
(`χ(S³) = 0`), if the zeros of the compactified normal vector field consist of the two poles
`northPole ≠ southPole` together with a finite set `finPts` of finite critical points whose
indices sum to `2`, then the two pole indices satisfy `i_N + i_S = -2`. -/
theorem surface_pole_index_sum
    {V : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x}
    (hV : Continuous fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (V x))
    (hZ : {x | V x = 0}.Finite)
    (northPole southPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hne : northPole ≠ southPole)
    (finPts : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hN_not_mem : northPole ∉ finPts) (hS_not_mem : southPole ∉ finPts)
    (hpart : hZ.toFinset = insert northPole (insert southPole finPts))
    (hfin_sum : ∑ z ∈ finPts,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace]) hV z = 2) :
    PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace]) hV northPole +
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace]) hV southPole = -2 := by
  have hsum := sum_vectorFieldIndex_sphereThree_eq_zero hV hZ
  rw [hpart, Finset.sum_insert (by simp [hne, hN_not_mem]),
    Finset.sum_insert hS_not_mem, hfin_sum] at hsum
  linarith

/-- Focal-set winding and total-normal count: for a convex topological sphere (`d = 1`) or
degree-`d` surface with `n⁺_p + n⁻_p - n⁰_p = 2d` and focal-sheet winding indices
`w^{β₁}_p = n⁺_p - d` and `w^{β₂}_p = n⁻_p - d`, the total number of normals
`N_p = n⁺_p + n⁻_p + n⁰_p` satisfies `N_p = 2 * (w^{β₁}_p + w^{β₂}_p) + 2d` (specializing to
`w^{β₁}_p = n⁺_p - 1`, `w^{β₂}_p = n⁻_p - 1`, `N_p = 2(w^{β₁}_p + w^{β₂}_p) + 2` at `d = 1`). -/
theorem surface_focal_winding_relations {nPos nNeg nZero : ℕ} {d wβ₁ wβ₂ : ℤ}
    (hmorse : (nPos : ℤ) + (nNeg : ℤ) - (nZero : ℤ) = 2 * d)
    (hw₁ : wβ₁ = (nPos : ℤ) - d)
    (hw₂ : wβ₂ = (nNeg : ℤ) - d) :
    ((nPos + nNeg + nZero : ℕ) : ℤ) = 2 * (wβ₁ + wβ₂) + 2 * d := by
  push_cast
  linarith

/-- Convex-sphere specialization (`d = 1`) of `surface_focal_winding_relations`. -/
theorem surface_total_normals_eq {nPos nNeg nZero : ℕ} {wβ₁ wβ₂ : ℤ}
    (hmorse : (nPos : ℤ) + (nNeg : ℤ) - (nZero : ℤ) = 2)
    (hw₁ : wβ₁ = (nPos : ℤ) - 1)
    (hw₂ : wβ₂ = (nNeg : ℤ) - 1) :
    ((nPos + nNeg + nZero : ℕ) : ℤ) = 2 * (wβ₁ + wβ₂) + 2 := by
  simpa using surface_focal_winding_relations (d := 1) hmorse hw₁ hw₂

end SurfaceEulerAndFocalWinding

/-! ### Section 4.3: Concrete Triaxial Ellipsoid Witness (`a > b > c > 0`) -/

section TriaxialEllipsoidWitness

/-- Right-handed equatorial triaxial ellipsoid parametrization
`(a cos v cos u, b sin v cos u, c sin u)` with `(σ_u, σ_v, n)` positively oriented. -/
def ellipsoidPatch (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a * Real.cos (uv 1) * Real.cos (uv 0),
    b * Real.sin (uv 1) * Real.cos (uv 0), c * Real.sin (uv 0)]

theorem ellipsoidPatch_def (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidPatch a b c uv =
      WithLp.toLp 2 ![a * Real.cos (uv 1) * Real.cos (uv 0),
        b * Real.sin (uv 1) * Real.cos (uv 0), c * Real.sin (uv 0)] := by rfl

/-- Unnormalized inward normal vector field `(-b c cos v cos u, -a c sin v cos u, -a b sin u)`
along `ellipsoidPatch a b c`. -/
def ellipsoidRawNormal (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-b * c * Real.cos (uv 1) * Real.cos (uv 0),
    -a * c * Real.sin (uv 1) * Real.cos (uv 0), -a * b * Real.sin (uv 0)]

/-- Inward unit normal vector field along `ellipsoidPatch a b c`. -/
def ellipsoidUnitNormal (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖ellipsoidRawNormal a b c uv‖⁻¹ • ellipsoidRawNormal a b c uv

/-- Right-handed polar triaxial ellipsoid parametrization `(a sin v, b sin u cos v, c cos u cos v)`,
regular at the vertical poles `(0, 0, ±c)` with `(σ_u, σ_v, n)` positively oriented. -/
def ellipsoidPolarPatch (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a * Real.sin (uv 1),
    b * Real.sin (uv 0) * Real.cos (uv 1), c * Real.cos (uv 0) * Real.cos (uv 1)]

theorem ellipsoidPolarPatch_def (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidPolarPatch a b c uv =
      WithLp.toLp 2 ![a * Real.sin (uv 1),
        b * Real.sin (uv 0) * Real.cos (uv 1), c * Real.cos (uv 0) * Real.cos (uv 1)] := by rfl

/-- Unnormalized inward normal vector field `(-b c sin v, -a c sin u cos v, -a b cos u cos v)`
along `ellipsoidPolarPatch a b c`. -/
def ellipsoidPolarRawNormal (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-b * c * Real.sin (uv 1),
    -a * c * Real.sin (uv 0) * Real.cos (uv 1), -a * b * Real.cos (uv 0) * Real.cos (uv 1)]

/-- Inward unit normal vector field along `ellipsoidPolarPatch a b c`. -/
def ellipsoidPolarUnitNormal (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖ellipsoidPolarRawNormal a b c uv‖⁻¹ • ellipsoidPolarRawNormal a b c uv

private theorem ellipsoidRawNormal_ne_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (uv : EuclideanSpace ℝ (Fin 2)) : ellipsoidRawNormal a b c uv ≠ 0 := by
  intro h0
  have hsq : (b * c * Real.cos (uv 1) * Real.cos (uv 0)) ^ 2 +
      (a * c * Real.sin (uv 1) * Real.cos (uv 0)) ^ 2 +
      (a * b * Real.sin (uv 0)) ^ 2 = 0 := by
    have h0' : ‖ellipsoidRawNormal a b c uv‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
    rw [EuclideanSpace.norm_sq_eq] at h0'
    simpa [Fin.sum_univ_three, ellipsoidRawNormal, sq_abs] using h0'
  have h1 : (b * c * Real.cos (uv 1) * Real.cos (uv 0)) ^ 2 =
      (b * c) ^ 2 * (Real.cos (uv 1) ^ 2 * Real.cos (uv 0) ^ 2) := by ring
  have h2 : (a * c * Real.sin (uv 1) * Real.cos (uv 0)) ^ 2 =
      (a * c) ^ 2 * (Real.sin (uv 1) ^ 2 * Real.cos (uv 0) ^ 2) := by ring
  have h3 : (a * b * Real.sin (uv 0)) ^ 2 = (a * b) ^ 2 * Real.sin (uv 0) ^ 2 := by ring
  rw [h1, h2, h3] at hsq
  let m : ℝ := min (b * c) (min (a * c) (a * b))
  have hm : 0 < m := lt_min (mul_pos hb hc) (lt_min (mul_pos ha hc) (mul_pos ha hb))
  have hm1 : m ^ 2 ≤ (b * c) ^ 2 := sq_le_sq.2 (by
    rw [abs_of_pos hm, abs_of_pos (mul_pos hb hc)]; exact min_le_left _ _)
  have hm2 : m ^ 2 ≤ (a * c) ^ 2 := sq_le_sq.2 (by
    rw [abs_of_pos hm, abs_of_pos (mul_pos ha hc)]
    exact (min_le_right _ _).trans (min_le_left _ _))
  have hm3 : m ^ 2 ≤ (a * b) ^ 2 := sq_le_sq.2 (by
    rw [abs_of_pos hm, abs_of_pos (mul_pos ha hb)]
    exact (min_le_right _ _).trans (min_le_right _ _))
  have hge : m ^ 2 ≤ (b * c) ^ 2 * (Real.cos (uv 1) ^ 2 * Real.cos (uv 0) ^ 2) +
      (a * c) ^ 2 * (Real.sin (uv 1) ^ 2 * Real.cos (uv 0) ^ 2) +
      (a * b) ^ 2 * Real.sin (uv 0) ^ 2 := by
    have htrig : Real.cos (uv 1) ^ 2 * Real.cos (uv 0) ^ 2 +
        Real.sin (uv 1) ^ 2 * Real.cos (uv 0) ^ 2 + Real.sin (uv 0) ^ 2 = 1 := by
      calc
        Real.cos (uv 1) ^ 2 * Real.cos (uv 0) ^ 2 +
            Real.sin (uv 1) ^ 2 * Real.cos (uv 0) ^ 2 + Real.sin (uv 0) ^ 2
          = (Real.cos (uv 1) ^ 2 + Real.sin (uv 1) ^ 2) * Real.cos (uv 0) ^ 2 +
              Real.sin (uv 0) ^ 2 := by ring
        _ = 1 * Real.cos (uv 0) ^ 2 + Real.sin (uv 0) ^ 2 := by
              rw [Real.cos_sq_add_sin_sq]
        _ = 1 := by rw [one_mul, Real.cos_sq_add_sin_sq]
    nlinarith [sq_nonneg (Real.cos (uv 1) * Real.cos (uv 0)),
      sq_nonneg (Real.sin (uv 1) * Real.cos (uv 0)), sq_nonneg (Real.sin (uv 0))]
  nlinarith [sq_pos_of_pos hm]

private theorem ellipsoidPolarRawNormal_ne_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (uv : EuclideanSpace ℝ (Fin 2)) : ellipsoidPolarRawNormal a b c uv ≠ 0 := by
  intro h0
  have hsq : (b * c * Real.sin (uv 1)) ^ 2 +
      (a * c * Real.sin (uv 0) * Real.cos (uv 1)) ^ 2 +
      (a * b * Real.cos (uv 0) * Real.cos (uv 1)) ^ 2 = 0 := by
    have h0' : ‖ellipsoidPolarRawNormal a b c uv‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
    rw [EuclideanSpace.norm_sq_eq] at h0'
    simpa [Fin.sum_univ_three, ellipsoidPolarRawNormal, sq_abs] using h0'
  have h1 : (b * c * Real.sin (uv 1)) ^ 2 = (b * c) ^ 2 * Real.sin (uv 1) ^ 2 := by ring
  have h2 : (a * c * Real.sin (uv 0) * Real.cos (uv 1)) ^ 2 =
      (a * c) ^ 2 * (Real.sin (uv 0) ^ 2 * Real.cos (uv 1) ^ 2) := by ring
  have h3 : (a * b * Real.cos (uv 0) * Real.cos (uv 1)) ^ 2 =
      (a * b) ^ 2 * (Real.cos (uv 0) ^ 2 * Real.cos (uv 1) ^ 2) := by ring
  rw [h1, h2, h3] at hsq
  let m : ℝ := min (b * c) (min (a * c) (a * b))
  have hm : 0 < m := lt_min (mul_pos hb hc) (lt_min (mul_pos ha hc) (mul_pos ha hb))
  have hm1 : m ^ 2 ≤ (b * c) ^ 2 := sq_le_sq.2 (by
    rw [abs_of_pos hm, abs_of_pos (mul_pos hb hc)]; exact min_le_left _ _)
  have hm2 : m ^ 2 ≤ (a * c) ^ 2 := sq_le_sq.2 (by
    rw [abs_of_pos hm, abs_of_pos (mul_pos ha hc)]
    exact (min_le_right _ _).trans (min_le_left _ _))
  have hm3 : m ^ 2 ≤ (a * b) ^ 2 := sq_le_sq.2 (by
    rw [abs_of_pos hm, abs_of_pos (mul_pos ha hb)]
    exact (min_le_right _ _).trans (min_le_right _ _))
  have hge : m ^ 2 ≤ (b * c) ^ 2 * Real.sin (uv 1) ^ 2 +
      (a * c) ^ 2 * (Real.sin (uv 0) ^ 2 * Real.cos (uv 1) ^ 2) +
      (a * b) ^ 2 * (Real.cos (uv 0) ^ 2 * Real.cos (uv 1) ^ 2) := by
    have htrig : Real.sin (uv 1) ^ 2 +
        Real.sin (uv 0) ^ 2 * Real.cos (uv 1) ^ 2 +
        Real.cos (uv 0) ^ 2 * Real.cos (uv 1) ^ 2 = 1 := by
      calc
        Real.sin (uv 1) ^ 2 +
            Real.sin (uv 0) ^ 2 * Real.cos (uv 1) ^ 2 +
            Real.cos (uv 0) ^ 2 * Real.cos (uv 1) ^ 2
          = Real.sin (uv 1) ^ 2 +
              (Real.sin (uv 0) ^ 2 + Real.cos (uv 0) ^ 2) * Real.cos (uv 1) ^ 2 := by ring
        _ = Real.sin (uv 1) ^ 2 + 1 * Real.cos (uv 1) ^ 2 := by
              rw [Real.sin_sq_add_cos_sq]
        _ = 1 := by rw [one_mul, Real.sin_sq_add_cos_sq]
    nlinarith [sq_nonneg (Real.sin (uv 1)),
      sq_nonneg (Real.sin (uv 0) * Real.cos (uv 1)), sq_nonneg (Real.cos (uv 0) * Real.cos (uv 1))]
  nlinarith [sq_pos_of_pos hm]

private theorem continuous_r3_of_coords {f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h0 : Continuous f₀) (h1 : Continuous f₁) (h2 : Continuous f₂) :
    Continuous fun uv : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![f₀ uv, f₁ uv, f₂ uv] : EuclideanSpace ℝ (Fin 3)) := by
  have heq : (fun uv : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![f₀ uv, f₁ uv, f₂ uv] : EuclideanSpace ℝ (Fin 3))) = fun uv ↦
      f₀ uv • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      f₁ uv • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
      f₂ uv • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    ext uv i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [heq]
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

private theorem hasFDerivAt_r3_of_coords {f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {df₀ df₁ df₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {uv₀ : EuclideanSpace ℝ (Fin 2)}
    (h0 : HasFDerivAt f₀ df₀ uv₀) (h1 : HasFDerivAt f₁ df₁ uv₀) (h2 : HasFDerivAt f₂ df₂ uv₀) :
    HasFDerivAt (fun uv : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![f₀ uv, f₁ uv, f₂ uv] : EuclideanSpace ℝ (Fin 3)))
      (df₀.smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
       df₁.smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
       df₂.smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 2)) uv₀ := by
  have heq : (fun uv : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![f₀ uv, f₁ uv, f₂ uv] : EuclideanSpace ℝ (Fin 3))) = fun uv ↦
      f₀ uv • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      f₁ uv • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
      f₂ uv • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    ext uv i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [heq]
  exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)

private theorem hasFDerivAt_unitNormalize
    {N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {DN : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {uv₀ : EuclideanSpace ℝ (Fin 2)}
    (hN : HasFDerivAt N DN uv₀) (hN_ne : N uv₀ ≠ 0)
    (horth : ∀ w, inner ℝ (N uv₀) (DN w) = 0) :
    HasFDerivAt (fun uv ↦ ‖N uv‖⁻¹ • N uv) (‖N uv₀‖⁻¹ • DN) uv₀ := by
  have hnorm_sq : HasFDerivAt (fun uv ↦ ‖N uv‖ ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) uv₀ := by
    have h1 := hN.norm_sq
    have h0 : (2 • (innerSL ℝ (N uv₀)).comp DN) = 0 := by
      ext w
      simp [horth w]
    rwa [h0] at h1
  have hnorm : HasFDerivAt (fun uv ↦ ‖N uv‖) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) uv₀ := by
    have hsq_pos : ‖N uv₀‖ ^ 2 ≠ 0 := (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hN_ne)).ne'
    have h1 := ((Real.hasDerivAt_sqrt hsq_pos).hasFDerivAt.comp uv₀ hnorm_sq)
    have h0 : (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (‖N uv₀‖ ^ 2)))).comp
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = 0 := by ext w; simp
    rw [h0] at h1
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h1
  have hinv : HasFDerivAt (fun uv ↦ ‖N uv‖⁻¹) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) uv₀ := by
    have h1 := (hasDerivAt_inv (norm_ne_zero_iff.2 hN_ne)).hasFDerivAt.comp uv₀ hnorm
    have h0 : (ContinuousLinearMap.toSpanSingleton ℝ (-((‖N uv₀‖ ^ 2)⁻¹))).comp
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = 0 := by ext w; simp
    rwa [h0] at h1
  convert hinv.smul hN using 1
  ext w; simp

private theorem hasFDerivAt_cos_coord0 (uv : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0))
      ((-Real.sin (uv 0)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) uv := by
  have h1 := (Real.hasDerivAt_cos (uv 0)).hasFDerivAt.comp uv
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (uv 0)) ∘SL
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 =
      (-Real.sin (uv 0)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := by
    ext w; simp [smul_eq_mul, mul_comm]
  rwa [hclm] at h1

private theorem hasFDerivAt_sin_coord0 (uv : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 0))
      (Real.cos (uv 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) uv := by
  have h1 := (Real.hasDerivAt_sin (uv 0)).hasFDerivAt.comp uv
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (uv 0)) ∘SL
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 =
      Real.cos (uv 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := by
    ext w; simp [smul_eq_mul, mul_comm]
  rwa [hclm] at h1

private theorem hasFDerivAt_cos_coord1 (uv : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 1))
      ((-Real.sin (uv 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) uv := by
  have h1 := (Real.hasDerivAt_cos (uv 1)).hasFDerivAt.comp uv
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (uv 1)) ∘SL
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 =
      (-Real.sin (uv 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := by
    ext w; simp [smul_eq_mul, mul_comm]
  rwa [hclm] at h1

private theorem hasFDerivAt_sin_coord1 (uv : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 1))
      (Real.cos (uv 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) uv := by
  have h1 := (Real.hasDerivAt_sin (uv 1)).hasFDerivAt.comp uv
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (uv 1)) ∘SL
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 =
      Real.cos (uv 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := by
    ext w; simp [smul_eq_mul, mul_comm]
  rwa [hclm] at h1

private def rotBasisEquiv1 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![-x 2, x 1, x 0]
  invFun y := WithLp.toLp 2 ![y 2, y 1, -y 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (-x 2) ^ 2 + x 1 ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring

private def rotBasisEquiv2 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![-x 1, -x 2, x 0]
  invFun y := WithLp.toLp 2 ![y 2, -y 0, -y 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (-x 1) ^ 2 + (-x 2) ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring

private def rotBasisEquiv3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 1, x 0, -x 2]
  invFun y := WithLp.toLp 2 ![y 1, y 0, -y 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change x 1 ^ 2 + x 0 ^ 2 + (-x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring

private theorem det_std_rotBasisEquiv1 :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ((EuclideanSpace.basisFun (Fin 3) ℝ).map rotBasisEquiv1).toBasis = 1 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, rotBasisEquiv1, EuclideanSpace.basisFun_apply]

private theorem det_std_rotBasisEquiv2 :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ((EuclideanSpace.basisFun (Fin 3) ℝ).map rotBasisEquiv2).toBasis = 1 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, rotBasisEquiv2, EuclideanSpace.basisFun_apply]

private theorem det_std_rotBasisEquiv3 :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ((EuclideanSpace.basisFun (Fin 3) ℝ).map rotBasisEquiv3).toBasis = 1 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, rotBasisEquiv3, EuclideanSpace.basisFun_apply]

private noncomputable def ellipsoidPatchFDeriv (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  ((((-a * Real.sin (uv 1) * Real.cos (uv 0)) • p1 +
      (-a * Real.cos (uv 1) * Real.sin (uv 0)) • p0).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ 0)) +
    (((b * Real.cos (uv 1) * Real.cos (uv 0)) • p1 +
      (-b * Real.sin (uv 1) * Real.sin (uv 0)) • p0).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ 1)) +
    ((c * Real.cos (uv 0)) • p0).smulRight
      (EuclideanSpace.basisFun (Fin 3) ℝ 2))

private theorem hasFDerivAt_ellipsoidPatch (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ellipsoidPatch a b c) (ellipsoidPatchFDeriv a b c uv) uv := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * Real.cos (x 1) * Real.cos (x 0))
      ((-a * Real.sin (uv 1) * Real.cos (uv 0)) • p1 +
        (-a * Real.cos (uv 1) * Real.sin (uv 0)) • p0) uv := by
    convert (((hasFDerivAt_cos_coord1 uv).const_mul a).mul (hasFDerivAt_cos_coord0 uv)) using 1
    ext w; simp [p0, p1, smul_eq_mul]; ring
  have hc1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ b * Real.sin (x 1) * Real.cos (x 0))
      ((b * Real.cos (uv 1) * Real.cos (uv 0)) • p1 +
        (-b * Real.sin (uv 1) * Real.sin (uv 0)) • p0) uv := by
    convert (((hasFDerivAt_sin_coord1 uv).const_mul b).mul (hasFDerivAt_cos_coord0 uv)) using 1
    ext w; simp [p0, p1, smul_eq_mul]; ring
  have hc2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * Real.sin (x 0))
      ((c * Real.cos (uv 0)) • p0) uv := by
    convert ((hasFDerivAt_sin_coord0 uv).const_mul c) using 1
    ext w; simp [p0, smul_eq_mul]; ring
  exact hasFDerivAt_r3_of_coords hc0 hc1 hc2

private noncomputable def ellipsoidRawNormalFDeriv (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  ((((b * c * Real.sin (uv 1) * Real.cos (uv 0)) • p1 +
      (b * c * Real.cos (uv 1) * Real.sin (uv 0)) • p0).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ 0)) +
    (((-a * c * Real.cos (uv 1) * Real.cos (uv 0)) • p1 +
      (a * c * Real.sin (uv 1) * Real.sin (uv 0)) • p0).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ 1)) +
    ((-a * b * Real.cos (uv 0)) • p0).smulRight
      (EuclideanSpace.basisFun (Fin 3) ℝ 2))

private theorem hasFDerivAt_ellipsoidRawNormal (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ellipsoidRawNormal a b c) (ellipsoidRawNormalFDeriv a b c uv) uv := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hc0 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -b * c * Real.cos (x 1) * Real.cos (x 0))
      ((b * c * Real.sin (uv 1) * Real.cos (uv 0)) • p1 +
        (b * c * Real.cos (uv 1) * Real.sin (uv 0)) • p0) uv := by
    convert (((hasFDerivAt_cos_coord1 uv).const_mul (-b * c)).mul
      (hasFDerivAt_cos_coord0 uv)) using 1
    ext w; simp [p0, p1, smul_eq_mul]; ring
  have hc1 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -a * c * Real.sin (x 1) * Real.cos (x 0))
      ((-a * c * Real.cos (uv 1) * Real.cos (uv 0)) • p1 +
        (a * c * Real.sin (uv 1) * Real.sin (uv 0)) • p0) uv := by
    convert (((hasFDerivAt_sin_coord1 uv).const_mul (-a * c)).mul
      (hasFDerivAt_cos_coord0 uv)) using 1
    ext w; simp [p0, p1, smul_eq_mul]; ring
  have hc2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -a * b * Real.sin (x 0))
      ((-a * b * Real.cos (uv 0)) • p0) uv := by
    convert ((hasFDerivAt_sin_coord0 uv).const_mul (-a * b)) using 1
    ext w; simp [p0, smul_eq_mul]; ring
  exact hasFDerivAt_r3_of_coords hc0 hc1 hc2

private noncomputable def ellipsoidPolarPatchFDeriv (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  (((a * Real.cos (uv 1)) • p1).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
    (((b * Real.cos (uv 0) * Real.cos (uv 1)) • p0 +
      (-b * Real.sin (uv 0) * Real.sin (uv 1)) • p1).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ 1)) +
    (((-c * Real.sin (uv 0) * Real.cos (uv 1)) • p0 +
      (-c * Real.cos (uv 0) * Real.sin (uv 1)) • p1).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ 2)))

private theorem hasFDerivAt_ellipsoidPolarPatch (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ellipsoidPolarPatch a b c) (ellipsoidPolarPatchFDeriv a b c uv) uv := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * Real.sin (x 1))
      ((a * Real.cos (uv 1)) • p1) uv := by
    convert ((hasFDerivAt_sin_coord1 uv).const_mul a) using 1
    ext w; simp [p1, smul_eq_mul]; ring
  have hc1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ b * Real.sin (x 0) * Real.cos (x 1))
      ((b * Real.cos (uv 0) * Real.cos (uv 1)) • p0 +
        (-b * Real.sin (uv 0) * Real.sin (uv 1)) • p1) uv := by
    convert (((hasFDerivAt_sin_coord0 uv).const_mul b).mul (hasFDerivAt_cos_coord1 uv)) using 1
    ext w; simp [p0, p1, smul_eq_mul]; ring
  have hc2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (x 0) * Real.cos (x 1))
      ((-c * Real.sin (uv 0) * Real.cos (uv 1)) • p0 +
        (-c * Real.cos (uv 0) * Real.sin (uv 1)) • p1) uv := by
    convert (((hasFDerivAt_cos_coord0 uv).const_mul c).mul (hasFDerivAt_cos_coord1 uv)) using 1
    ext w; simp [p0, p1, smul_eq_mul]; ring
  exact hasFDerivAt_r3_of_coords hc0 hc1 hc2

private noncomputable def ellipsoidPolarRawNormalFDeriv (a b c : ℝ)
    (uv : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  ((((-b * c * Real.cos (uv 1)) • p1).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0)) +
    (((-a * c * Real.cos (uv 0) * Real.cos (uv 1)) • p0 +
      (a * c * Real.sin (uv 0) * Real.sin (uv 1)) • p1).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ 1)) +
    (((a * b * Real.sin (uv 0) * Real.cos (uv 1)) • p0 +
      (a * b * Real.cos (uv 0) * Real.sin (uv 1)) • p1).smulRight
        (EuclideanSpace.basisFun (Fin 3) ℝ 2)))

private theorem hasFDerivAt_ellipsoidPolarRawNormal (a b c : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ellipsoidPolarRawNormal a b c) (ellipsoidPolarRawNormalFDeriv a b c uv) uv := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -b * c * Real.sin (x 1))
      ((-b * c * Real.cos (uv 1)) • p1) uv := by
    convert ((hasFDerivAt_sin_coord1 uv).const_mul (-b * c)) using 1
    ext w; simp [p1, smul_eq_mul]; ring
  have hc1 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -a * c * Real.sin (x 0) * Real.cos (x 1))
      ((-a * c * Real.cos (uv 0) * Real.cos (uv 1)) • p0 +
        (a * c * Real.sin (uv 0) * Real.sin (uv 1)) • p1) uv := by
    convert (((hasFDerivAt_sin_coord0 uv).const_mul (-a * c)).mul
      (hasFDerivAt_cos_coord1 uv)) using 1
    ext w; simp [p0, p1, smul_eq_mul]; ring
  have hc2 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -a * b * Real.cos (x 0) * Real.cos (x 1))
      ((a * b * Real.sin (uv 0) * Real.cos (uv 1)) • p0 +
        (a * b * Real.cos (uv 0) * Real.sin (uv 1)) • p1) uv := by
    convert (((hasFDerivAt_cos_coord0 uv).const_mul (-a * b)).mul
      (hasFDerivAt_cos_coord1 uv)) using 1
    ext w; simp [p0, p1, smul_eq_mul]; ring
  exact hasFDerivAt_r3_of_coords hc0 hc1 hc2

private theorem continuous_projUV : Continuous projUV := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1 := PiLp.continuous_apply 2 _ 1
  have heq : projUV = fun q : EuclideanSpace ℝ (Fin 3) ↦
      q 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        q 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext q i; fin_cases i <;> simp [projUV, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact (h0.smul continuous_const).add (h1.smul continuous_const)

private theorem continuous_surfaceNormalMap_ellipsoid {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Continuous (surfaceNormalMap (ellipsoidPatch a b c) (ellipsoidUnitNormal a b c) 0) := by
  have hu0 : Continuous fun uv : EuclideanSpace ℝ (Fin 2) ↦ uv 0 := PiLp.continuous_apply 2 _ 0
  have hu1 : Continuous fun uv : EuclideanSpace ℝ (Fin 2) ↦ uv 1 := PiLp.continuous_apply 2 _ 1
  have hσ : Continuous (ellipsoidPatch a b c) :=
    continuous_r3_of_coords
      ((continuous_const.mul (Real.continuous_cos.comp hu1)).mul (Real.continuous_cos.comp hu0))
      ((continuous_const.mul (Real.continuous_sin.comp hu1)).mul (Real.continuous_cos.comp hu0))
      (continuous_const.mul (Real.continuous_sin.comp hu0))
  have hN : Continuous (ellipsoidRawNormal a b c) :=
    continuous_r3_of_coords
      ((continuous_const.mul (Real.continuous_cos.comp hu1)).mul (Real.continuous_cos.comp hu0))
      ((continuous_const.mul (Real.continuous_sin.comp hu1)).mul (Real.continuous_cos.comp hu0))
      (continuous_const.mul (Real.continuous_sin.comp hu0))
  have hn : Continuous (ellipsoidUnitNormal a b c) :=
    (hN.norm.inv₀ fun uv ↦ norm_ne_zero_iff.2 (ellipsoidRawNormal_ne_zero ha hb hc uv)).smul hN
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2 := PiLp.continuous_apply 2 _ 2
  exact ((hσ.comp continuous_projUV).add (h2.smul (hn.comp continuous_projUV))).sub continuous_const

private theorem continuous_surfaceNormalMap_ellipsoidPolar {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Continuous (surfaceNormalMap (ellipsoidPolarPatch a b c)
      (ellipsoidPolarUnitNormal a b c) 0) := by
  have hu0 : Continuous fun uv : EuclideanSpace ℝ (Fin 2) ↦ uv 0 := PiLp.continuous_apply 2 _ 0
  have hu1 : Continuous fun uv : EuclideanSpace ℝ (Fin 2) ↦ uv 1 := PiLp.continuous_apply 2 _ 1
  have hσ : Continuous (ellipsoidPolarPatch a b c) :=
    continuous_r3_of_coords
      (continuous_const.mul (Real.continuous_sin.comp hu1))
      ((continuous_const.mul (Real.continuous_sin.comp hu0)).mul (Real.continuous_cos.comp hu1))
      ((continuous_const.mul (Real.continuous_cos.comp hu0)).mul (Real.continuous_cos.comp hu1))
  have hN : Continuous (ellipsoidPolarRawNormal a b c) :=
    continuous_r3_of_coords
      (continuous_const.mul (Real.continuous_sin.comp hu1))
      ((continuous_const.mul (Real.continuous_sin.comp hu0)).mul (Real.continuous_cos.comp hu1))
      ((continuous_const.mul (Real.continuous_cos.comp hu0)).mul (Real.continuous_cos.comp hu1))
  have hn : Continuous (ellipsoidPolarUnitNormal a b c) :=
    (hN.norm.inv₀ fun uv ↦ norm_ne_zero_iff.2 (ellipsoidPolarRawNormal_ne_zero ha hb hc uv)).smul hN
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2 := PiLp.continuous_apply 2 _ 2
  exact ((hσ.comp continuous_projUV).add (h2.smul (hn.comp continuous_projUV))).sub continuous_const

private theorem ellipsoid_index_q₁ {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hba : b < a) :
    let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, a]
    let F_eq := surfaceNormalMap (ellipsoidPatch a b c) (ellipsoidUnitNormal a b c) 0
    ∃ hcont : Continuous F_eq,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace])
        (v := fun x : EuclideanSpace ℝ (Fin 3) ↦
          (F_eq x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
        (PoincareHopf.continuous_totalSpaceMk_model hcont) q₁ = 1 := by
  intro q₁ F_eq
  have hb : 0 < b := lt_trans hc hcb
  have ha : 0 < a := lt_trans hb hba
  have hF_eq_cont : Continuous F_eq := continuous_surfaceNormalMap_ellipsoid ha hb hc
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  let pUV : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hσ₁ : ellipsoidPatch a b c (projUV q₁) = WithLp.toLp 2 ![a, 0, 0] := by
    ext i; fin_cases i <;> simp [ellipsoidPatch, projUV, q₁]
  have hN0 : ellipsoidRawNormal a b c (projUV q₁) = WithLp.toLp 2 ![-b * c, 0, 0] := by
    ext i; fin_cases i <;> simp [ellipsoidRawNormal, projUV, q₁]
  have hnorm : ‖ellipsoidRawNormal a b c (projUV q₁)‖ = b * c := by
    rw [hN0, ← sq_eq_sq₀ (norm_nonneg _) (mul_pos hb hc).le, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, sq]
  have hn₁ : ellipsoidUnitNormal a b c (projUV q₁) = WithLp.toLp 2 ![-1, 0, 0] := by
    rw [ellipsoidUnitNormal, hnorm, hN0]
    ext i; fin_cases i <;> simp
    field_simp [hb.ne', hc.ne']
  have hF₁ : F_eq q₁ = 0 := by
    ext i; fin_cases i <;> simp [F_eq, surfaceNormalMap_apply, hσ₁, hn₁, q₁]
  let stdB := EuclideanSpace.basisFun (Fin 3) ℝ
  have hn_d := hasFDerivAt_unitNormalize (hasFDerivAt_ellipsoidRawNormal a b c (projUV q₁))
    (ellipsoidRawNormal_ne_zero ha hb hc (projUV q₁)) fun w ↦ by
      rw [hN0]; simp [ellipsoidRawNormalFDeriv, PiLp.inner_apply, Fin.sum_univ_three, projUV, q₁,
        EuclideanSpace.basisFun_apply]
  let A₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ellipsoidPatchFDeriv a b c (projUV q₁)).comp pUV +
      ((q₁ 2) • (‖ellipsoidRawNormal a b c (projUV q₁)‖⁻¹ •
        ellipsoidRawNormalFDeriv a b c (projUV q₁)).comp pUV +
        p₂.smulRight (ellipsoidUnitNormal a b c (projUV q₁)))
  have hA₁ : HasFDerivAt F_eq A₁ q₁ :=
    hasFDerivAt_surfaceNormalMap 0 q₁ (hasFDerivAt_ellipsoidPatch a b c (projUV q₁)) hn_d
  let e₁ := stdB.map rotBasisEquiv1
  have hdet₁ : A₁.det =
      (c * (1 - a * (a / c ^ 2))) * (b * (1 - a * (a / b ^ 2))) * 1 := by
    refine det_of_orthonormal_principal_action A₁ stdB e₁ det_std_rotBasisEquiv1
      ![c * (1 - a * (a / c ^ 2)), b * (1 - a * (a / b ^ 2)), 1] fun i ↦ ?_
    fin_cases i <;> dsimp only
    · ext j; fin_cases j
      · dsimp only [A₁]; rw [hnorm]
        simp [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₁,
          rotBasisEquiv1, projUV, q₁, EuclideanSpace.basisFun_apply, Fin.zero_eta]
      · dsimp only [A₁]; rw [hnorm]
        simp [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₁,
          rotBasisEquiv1, projUV, q₁, EuclideanSpace.basisFun_apply, Fin.zero_eta, Fin.mk_one]
      · suffices c + -(a * (c⁻¹ * b⁻¹ * (a * b))) = c * (1 - a * (a / c ^ 2)) by
          dsimp only [A₁]; rw [hnorm]
          simpa [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₁,
            rotBasisEquiv1, projUV, q₁, EuclideanSpace.basisFun_apply,
            Fin.zero_eta, Fin.mk_one] using this
        field_simp [hb.ne', hc.ne']; ring
    · ext j; fin_cases j
      · dsimp only [A₁]; rw [hnorm]
        simp [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₁,
          rotBasisEquiv1, projUV, q₁, EuclideanSpace.basisFun_apply, Fin.zero_eta, Fin.mk_one]
      · suffices b + -(a * (c⁻¹ * b⁻¹ * (a * c))) = b * (1 - a * (a / b ^ 2)) by
          dsimp only [A₁]; rw [hnorm]
          simpa [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₁,
            rotBasisEquiv1, projUV, q₁, EuclideanSpace.basisFun_apply,
            Fin.zero_eta, Fin.mk_one] using this
        field_simp [hb.ne', hc.ne']; ring
      · dsimp only [A₁]; rw [hnorm]
        simp [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₁,
          rotBasisEquiv1, projUV, q₁, EuclideanSpace.basisFun_apply, Fin.mk_one]
    · have hA₁2 : A₁ (stdB 2) = ellipsoidUnitNormal a b c (projUV q₁) := by
        ext k; fin_cases k <;> simp [A₁, pUV, p₂, stdB, EuclideanSpace.basisFun_apply]
      have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      rw [h2, hA₁2, hn₁]
      ext j; fin_cases j <;> simp [e₁, rotBasisEquiv1, stdB, EuclideanSpace.basisFun_apply]
  have ha1 : (a / b ^ 2)⁻¹ < a := by rw [inv_div, div_lt_iff₀ ha]; nlinarith
  have ha12 : a / b ^ 2 ≤ a / c ^ 2 :=
    div_le_div_of_nonneg_left ha.le (sq_pos_of_pos hc) (by nlinarith)
  have hsign_prod := (sign_principal_product_cases (div_pos ha (sq_pos_of_pos hb)) ha12).1 ha1
  have hprod_pos : 0 < (1 - a * (a / b ^ 2)) * (1 - a * (a / c ^ 2)) := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq0
    · rw [sign_neg hlt] at hsign_prod; contradiction
    · rw [heq0, sign_zero] at hsign_prod; contradiction
  have hdet_pos : 0 < A₁.det := by
    rw [hdet₁, mul_one]
    have hcomm : (c * (1 - a * (a / c ^ 2))) * (b * (1 - a * (a / b ^ 2))) =
        (c * b) * ((1 - a * (a / b ^ 2)) * (1 - a * (a / c ^ 2))) := by ring
    rw [hcomm]
    exact mul_pos (mul_pos hc hb) hprod_pos
  refine ⟨hF_eq_cont, ?_⟩
  rw [PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt
    (by simp [finrank_euclideanSpace])
    (PoincareHopf.continuous_totalSpaceMk_model hF_eq_cont) hF₁ hA₁ hdet_pos.ne',
    sign_pos hdet_pos]
  rfl

private theorem ellipsoid_index_q₂ {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hba : b < a) :
    let q₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, Real.pi / 2, b]
    let F_eq := surfaceNormalMap (ellipsoidPatch a b c) (ellipsoidUnitNormal a b c) 0
    ∃ hcont : Continuous F_eq,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace])
        (v := fun x : EuclideanSpace ℝ (Fin 3) ↦
          (F_eq x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
        (PoincareHopf.continuous_totalSpaceMk_model hcont) q₂ = -1 := by
  intro q₂ F_eq
  have hb : 0 < b := lt_trans hc hcb
  have ha : 0 < a := lt_trans hb hba
  have hF_eq_cont : Continuous F_eq := continuous_surfaceNormalMap_ellipsoid ha hb hc
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  let pUV : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hσ₂ : ellipsoidPatch a b c (projUV q₂) = WithLp.toLp 2 ![0, b, 0] := by
    ext i; fin_cases i <;> simp [ellipsoidPatch, projUV, q₂]
  have hN0 : ellipsoidRawNormal a b c (projUV q₂) = WithLp.toLp 2 ![0, -a * c, 0] := by
    ext i; fin_cases i <;> simp [ellipsoidRawNormal, projUV, q₂]
  have hnorm : ‖ellipsoidRawNormal a b c (projUV q₂)‖ = a * c := by
    rw [hN0, ← sq_eq_sq₀ (norm_nonneg _) (mul_pos ha hc).le, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, sq]
  have hn₂ : ellipsoidUnitNormal a b c (projUV q₂) = WithLp.toLp 2 ![0, -1, 0] := by
    rw [ellipsoidUnitNormal, hnorm, hN0]
    ext i; fin_cases i <;> simp
    field_simp [ha.ne', hc.ne']
  have hF₂ : F_eq q₂ = 0 := by
    ext i; fin_cases i <;> simp [F_eq, surfaceNormalMap_apply, hσ₂, hn₂, q₂]
  let stdB := EuclideanSpace.basisFun (Fin 3) ℝ
  have hn_d := hasFDerivAt_unitNormalize (hasFDerivAt_ellipsoidRawNormal a b c (projUV q₂))
    (ellipsoidRawNormal_ne_zero ha hb hc (projUV q₂)) fun w ↦ by
      rw [hN0]; simp [ellipsoidRawNormalFDeriv, PiLp.inner_apply, Fin.sum_univ_three, projUV, q₂,
        EuclideanSpace.basisFun_apply]
  let A₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ellipsoidPatchFDeriv a b c (projUV q₂)).comp pUV +
      ((q₂ 2) • (‖ellipsoidRawNormal a b c (projUV q₂)‖⁻¹ •
        ellipsoidRawNormalFDeriv a b c (projUV q₂)).comp pUV +
        p₂.smulRight (ellipsoidUnitNormal a b c (projUV q₂)))
  have hA₂ : HasFDerivAt F_eq A₂ q₂ :=
    hasFDerivAt_surfaceNormalMap 0 q₂ (hasFDerivAt_ellipsoidPatch a b c (projUV q₂)) hn_d
  let e₂ := stdB.map rotBasisEquiv2
  have hdet₂ : A₂.det =
      (c * (1 - b * (b / c ^ 2))) * (a * (1 - b * (b / a ^ 2))) * 1 := by
    refine det_of_orthonormal_principal_action A₂ stdB e₂ det_std_rotBasisEquiv2
      ![c * (1 - b * (b / c ^ 2)), a * (1 - b * (b / a ^ 2)), 1] fun i ↦ ?_
    fin_cases i <;> dsimp only
    · ext j; fin_cases j
      · dsimp only [A₂]; rw [hnorm]
        simp [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₂,
          rotBasisEquiv2, projUV, q₂, EuclideanSpace.basisFun_apply, Fin.zero_eta]
      · dsimp only [A₂]; rw [hnorm]
        simp [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₂,
          rotBasisEquiv2, projUV, q₂, EuclideanSpace.basisFun_apply, Fin.zero_eta, Fin.mk_one]
      · suffices c + -(b * (c⁻¹ * a⁻¹ * (a * b))) = c * (1 - b * (b / c ^ 2)) by
          dsimp only [A₂]; rw [hnorm]
          simpa [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₂,
            rotBasisEquiv2, projUV, q₂, EuclideanSpace.basisFun_apply,
            Fin.zero_eta, Fin.mk_one] using this
        field_simp [ha.ne', hc.ne']; ring
    · ext j; fin_cases j
      · suffices -a + b * (c⁻¹ * a⁻¹ * (b * c)) = -(a * (1 - b * (b / a ^ 2))) by
          dsimp only [A₂]; rw [hnorm]
          simpa [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₂,
            rotBasisEquiv2, projUV, q₂, EuclideanSpace.basisFun_apply,
            Fin.zero_eta, Fin.mk_one] using this
        field_simp [ha.ne', hc.ne']; ring
      · dsimp only [A₂]; rw [hnorm]
        simp [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₂,
          rotBasisEquiv2, projUV, q₂, EuclideanSpace.basisFun_apply, Fin.mk_one]
      · dsimp only [A₂]; rw [hnorm]
        simp [ellipsoidPatchFDeriv, ellipsoidRawNormalFDeriv, pUV, p₂, stdB, e₂,
          rotBasisEquiv2, projUV, q₂, EuclideanSpace.basisFun_apply, Fin.mk_one]
    · have hA₂2 : A₂ (stdB 2) = ellipsoidUnitNormal a b c (projUV q₂) := by
        ext k; fin_cases k <;> simp [A₂, pUV, p₂, stdB, EuclideanSpace.basisFun_apply]
      have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      rw [h2, hA₂2, hn₂]
      ext j; fin_cases j <;> simp [e₂, rotBasisEquiv2, stdB, EuclideanSpace.basisFun_apply]
  have hb1 : (b / c ^ 2)⁻¹ < b ∧ b < (b / a ^ 2)⁻¹ := by
    refine ⟨?_, ?_⟩
    · rw [inv_div, div_lt_iff₀ hb]; nlinarith
    · rw [inv_div, lt_div_iff₀ hb]; nlinarith
  have hb12 : b / a ^ 2 ≤ b / c ^ 2 :=
    div_le_div_of_nonneg_left hb.le (sq_pos_of_pos hc) (by nlinarith)
  have hsign_prod := (sign_principal_product_cases (div_pos hb (sq_pos_of_pos ha)) hb12).2.2 hb1
  have hprod_neg : (1 - b * (b / a ^ 2)) * (1 - b * (b / c ^ 2)) < 0 := by
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq0
    · rw [sign_pos hgt] at hsign_prod; contradiction
    · rw [← heq0, sign_zero] at hsign_prod; contradiction
  have hdet_neg : A₂.det < 0 := by
    rw [hdet₂, mul_one]
    have hcomm : (c * (1 - b * (b / c ^ 2))) * (a * (1 - b * (b / a ^ 2))) =
        (c * a) * ((1 - b * (b / a ^ 2)) * (1 - b * (b / c ^ 2))) := by ring
    rw [hcomm]
    exact mul_neg_of_pos_of_neg (mul_pos hc ha) hprod_neg
  refine ⟨hF_eq_cont, ?_⟩
  rw [PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt
    (by simp [finrank_euclideanSpace])
    (PoincareHopf.continuous_totalSpaceMk_model hF_eq_cont) hF₂ hA₂ hdet_neg.ne,
    sign_neg hdet_neg]
  rfl

private theorem ellipsoid_index_q₃ {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hba : b < a) :
    let q₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, c]
    let F_pol := surfaceNormalMap (ellipsoidPolarPatch a b c) (ellipsoidPolarUnitNormal a b c) 0
    ∃ hcont : Continuous F_pol,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace])
        (v := fun x : EuclideanSpace ℝ (Fin 3) ↦
          (F_pol x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
        (PoincareHopf.continuous_totalSpaceMk_model hcont) q₃ = 1 := by
  intro q₃ F_pol
  have hb : 0 < b := lt_trans hc hcb
  have ha : 0 < a := lt_trans hb hba
  have hF_pol_cont : Continuous F_pol := continuous_surfaceNormalMap_ellipsoidPolar ha hb hc
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  let pUV : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hσ₃ : ellipsoidPolarPatch a b c (projUV q₃) = WithLp.toLp 2 ![0, 0, c] := by
    ext i; fin_cases i <;> simp [ellipsoidPolarPatch, projUV, q₃]
  have hN0 : ellipsoidPolarRawNormal a b c (projUV q₃) = WithLp.toLp 2 ![0, 0, -a * b] := by
    ext i; fin_cases i <;> simp [ellipsoidPolarRawNormal, projUV, q₃]
  have hnorm : ‖ellipsoidPolarRawNormal a b c (projUV q₃)‖ = a * b := by
    rw [hN0, ← sq_eq_sq₀ (norm_nonneg _) (mul_pos ha hb).le, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, sq]
  have hn₃ : ellipsoidPolarUnitNormal a b c (projUV q₃) = WithLp.toLp 2 ![0, 0, -1] := by
    rw [ellipsoidPolarUnitNormal, hnorm, hN0]
    ext i; fin_cases i <;> simp
    field_simp [ha.ne', hb.ne']
  have hF₃ : F_pol q₃ = 0 := by
    ext i; fin_cases i <;> simp [F_pol, surfaceNormalMap_apply, hσ₃, hn₃, q₃]
  let stdB := EuclideanSpace.basisFun (Fin 3) ℝ
  have hn_d := hasFDerivAt_unitNormalize (hasFDerivAt_ellipsoidPolarRawNormal a b c (projUV q₃))
    (ellipsoidPolarRawNormal_ne_zero ha hb hc (projUV q₃)) fun w ↦ by
      rw [hN0]; simp [ellipsoidPolarRawNormalFDeriv, PiLp.inner_apply, Fin.sum_univ_three,
        projUV, q₃, EuclideanSpace.basisFun_apply]
  let A₃ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ellipsoidPolarPatchFDeriv a b c (projUV q₃)).comp pUV +
      ((q₃ 2) • (‖ellipsoidPolarRawNormal a b c (projUV q₃)‖⁻¹ •
        ellipsoidPolarRawNormalFDeriv a b c (projUV q₃)).comp pUV +
        p₂.smulRight (ellipsoidPolarUnitNormal a b c (projUV q₃)))
  have hA₃ : HasFDerivAt F_pol A₃ q₃ :=
    hasFDerivAt_surfaceNormalMap 0 q₃ (hasFDerivAt_ellipsoidPolarPatch a b c (projUV q₃)) hn_d
  let e₃ := stdB.map rotBasisEquiv3
  have hdet₃ : A₃.det =
      (b * (1 - c * (c / b ^ 2))) * (a * (1 - c * (c / a ^ 2))) * 1 := by
    refine det_of_orthonormal_principal_action A₃ stdB e₃ det_std_rotBasisEquiv3
      ![b * (1 - c * (c / b ^ 2)), a * (1 - c * (c / a ^ 2)), 1] fun i ↦ ?_
    fin_cases i <;> dsimp only
    · ext j; fin_cases j
      · dsimp only [A₃]; rw [hnorm]
        simp [ellipsoidPolarPatchFDeriv, ellipsoidPolarRawNormalFDeriv, pUV, p₂, stdB, e₃,
          rotBasisEquiv3, projUV, q₃, EuclideanSpace.basisFun_apply, Fin.zero_eta]
      · suffices b + -(c * (b⁻¹ * a⁻¹ * (a * c))) = b * (1 - c * (c / b ^ 2)) by
          dsimp only [A₃]; rw [hnorm]
          simpa [ellipsoidPolarPatchFDeriv, ellipsoidPolarRawNormalFDeriv, pUV, p₂, stdB, e₃,
            rotBasisEquiv3, projUV, q₃, EuclideanSpace.basisFun_apply,
            Fin.zero_eta, Fin.mk_one] using this
        field_simp [ha.ne', hb.ne']; ring
      · dsimp only [A₃]; rw [hnorm]
        simp [ellipsoidPolarPatchFDeriv, ellipsoidPolarRawNormalFDeriv, pUV, p₂, stdB, e₃,
          rotBasisEquiv3, projUV, q₃, EuclideanSpace.basisFun_apply, Fin.zero_eta]
    · ext j; fin_cases j
      · suffices a + -(c * (b⁻¹ * a⁻¹ * (b * c))) = a * (1 - c * (c / a ^ 2)) by
          dsimp only [A₃]; rw [hnorm]
          simpa [ellipsoidPolarPatchFDeriv, ellipsoidPolarRawNormalFDeriv, pUV, p₂, stdB, e₃,
            rotBasisEquiv3, projUV, q₃, EuclideanSpace.basisFun_apply,
            Fin.zero_eta, Fin.mk_one] using this
        field_simp [ha.ne', hb.ne']; ring
      · dsimp only [A₃]; rw [hnorm]
        simp [ellipsoidPolarPatchFDeriv, ellipsoidPolarRawNormalFDeriv, pUV, p₂, stdB, e₃,
          rotBasisEquiv3, projUV, q₃, EuclideanSpace.basisFun_apply, Fin.mk_one]
      · dsimp only [A₃]; rw [hnorm]
        simp [ellipsoidPolarPatchFDeriv, ellipsoidPolarRawNormalFDeriv, pUV, p₂, stdB, e₃,
          rotBasisEquiv3, projUV, q₃, EuclideanSpace.basisFun_apply, Fin.mk_one]
    · have hA₃2 : A₃ (stdB 2) = ellipsoidPolarUnitNormal a b c (projUV q₃) := by
        ext k; fin_cases k <;> simp [A₃, pUV, p₂, stdB, EuclideanSpace.basisFun_apply]
      have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      rw [h2, hA₃2, hn₃]
      ext j; fin_cases j <;> simp [e₃, rotBasisEquiv3, stdB, EuclideanSpace.basisFun_apply]
  have hc1 : c < (c / b ^ 2)⁻¹ := by rw [inv_div, lt_div_iff₀ hc]; nlinarith
  have hc12 : c / a ^ 2 ≤ c / b ^ 2 :=
    div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hb) (by nlinarith)
  have hsign_prod := (sign_principal_product_cases (div_pos hc (sq_pos_of_pos ha)) hc12).2.1 hc1
  have hprod_pos : 0 < (1 - c * (c / a ^ 2)) * (1 - c * (c / b ^ 2)) := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq0
    · rw [sign_neg hlt] at hsign_prod; contradiction
    · rw [heq0, sign_zero] at hsign_prod; contradiction
  have hdet_pos : 0 < A₃.det := by
    rw [hdet₃, mul_one]
    have hcomm : (b * (1 - c * (c / b ^ 2))) * (a * (1 - c * (c / a ^ 2))) =
        (b * a) * ((1 - c * (c / a ^ 2)) * (1 - c * (c / b ^ 2))) := by ring
    rw [hcomm]
    exact mul_pos (mul_pos hb ha) hprod_pos
  refine ⟨hF_pol_cont, ?_⟩
  rw [PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt
    (by simp [finrank_euclideanSpace])
    (PoincareHopf.continuous_totalSpaceMk_model hF_pol_cont) hF₃ hA₃ hdet_pos.ne',
    sign_pos hdet_pos]
  rfl

/-- At the axial critical points of a triaxial ellipsoid with semi-axes `0 < c < b < a` and
origin `p = 0`:
* `q₁ = (0, 0, a)` on `ellipsoidPatch` maps to `(a, 0, 0)`, is a critical point of
  `surfaceNormalMap` with principal curvatures `k₁ = a/b²`, `k₂ = a/c²` (`ρ* = a` above both focal
  sheets), and has 3D `PoincareHopf.vectorFieldIndex` equal to `1` (maximum of `D²`);
* `q₂ = (0, π/2, b)` on `ellipsoidPatch` maps to `(0, b, 0)`, is a critical point of
  `surfaceNormalMap` with principal curvatures `k₁ = b/a²`, `k₂ = b/c²` (`ρ* = b` strictly between
  the focal sheets), and has 3D `PoincareHopf.vectorFieldIndex` equal to `-1` (saddle of `D²`);
* `q₃ = (0, 0, c)` on `ellipsoidPolarPatch` maps to `(0, 0, c)`, is a critical point of
  `surfaceNormalMap` with principal curvatures `k₁ = c/a²`, `k₂ = c/b²` (`ρ* = c` below both focal
  sheets), and has 3D `PoincareHopf.vectorFieldIndex` equal to `1` (minimum of `D²`);
and the six axial critical points `(n⁺₀ = 2, n⁰₀ = 2, n⁻₀ = 2)` with `w^{β₁}₀ = 1, w^{β₂}₀ = 1`
satisfy `surface_total_normals_eq` (`N₀ = 6 = 2(1 + 1) + 2`). -/
theorem ellipsoid_axial_critical_signs {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hba : b < a) :
    let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, a]
    let q₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, Real.pi / 2, b]
    let q₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, c]
    let F_eq := surfaceNormalMap (ellipsoidPatch a b c) (ellipsoidUnitNormal a b c) 0
    let F_pol := surfaceNormalMap (ellipsoidPolarPatch a b c) (ellipsoidPolarUnitNormal a b c) 0
    ellipsoidPatch a b c (projUV q₁) = WithLp.toLp 2 ![a, 0, 0] ∧
    ellipsoidPatch a b c (projUV q₂) = WithLp.toLp 2 ![0, b, 0] ∧
    ellipsoidPolarPatch a b c (projUV q₃) = WithLp.toLp 2 ![0, 0, c] ∧
    F_eq q₁ = 0 ∧
    F_eq q₂ = 0 ∧
    F_pol q₃ = 0 ∧
    (∃ hcont : Continuous F_eq,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace])
        (v := fun x : EuclideanSpace ℝ (Fin 3) ↦
          (F_eq x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
        (PoincareHopf.continuous_totalSpaceMk_model hcont) q₁ = 1) ∧
    (∃ hcont : Continuous F_eq,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace])
        (v := fun x : EuclideanSpace ℝ (Fin 3) ↦
          (F_eq x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
        (PoincareHopf.continuous_totalSpaceMk_model hcont) q₂ = -1) ∧
    (∃ hcont : Continuous F_pol,
      PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (by simp [finrank_euclideanSpace])
        (v := fun x : EuclideanSpace ℝ (Fin 3) ↦
          (F_pol x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
        (PoincareHopf.continuous_totalSpaceMk_model hcont) q₃ = 1) ∧
    ((2 + 2 + 2 : ℕ) : ℤ) = 2 * ((1 : ℤ) + 1) + 2 := by
  intro q₁ q₂ q₃ F_eq F_pol
  have hb : 0 < b := lt_trans hc hcb
  have ha : 0 < a := lt_trans hb hba
  have hσ₁ : ellipsoidPatch a b c (projUV q₁) = WithLp.toLp 2 ![a, 0, 0] := by
    ext i; fin_cases i <;> simp [ellipsoidPatch, projUV, q₁]
  have hσ₂ : ellipsoidPatch a b c (projUV q₂) = WithLp.toLp 2 ![0, b, 0] := by
    ext i; fin_cases i <;> simp [ellipsoidPatch, projUV, q₂]
  have hσ₃ : ellipsoidPolarPatch a b c (projUV q₃) = WithLp.toLp 2 ![0, 0, c] := by
    ext i; fin_cases i <;> simp [ellipsoidPolarPatch, projUV, q₃]
  have hn₁ : ellipsoidUnitNormal a b c (projUV q₁) = WithLp.toLp 2 ![-1, 0, 0] := by
    have hN0 : ellipsoidRawNormal a b c (projUV q₁) = WithLp.toLp 2 ![-b * c, 0, 0] := by
      ext i; fin_cases i <;> simp [ellipsoidRawNormal, projUV, q₁]
    have hnorm : ‖ellipsoidRawNormal a b c (projUV q₁)‖ = b * c := by
      rw [hN0, ← sq_eq_sq₀ (norm_nonneg _) (mul_pos hb hc).le, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, sq]
    rw [ellipsoidUnitNormal, hnorm, hN0]
    ext i; fin_cases i <;> simp
    field_simp [hb.ne', hc.ne']
  have hn₂ : ellipsoidUnitNormal a b c (projUV q₂) = WithLp.toLp 2 ![0, -1, 0] := by
    have hN0 : ellipsoidRawNormal a b c (projUV q₂) = WithLp.toLp 2 ![0, -a * c, 0] := by
      ext i; fin_cases i <;> simp [ellipsoidRawNormal, projUV, q₂]
    have hnorm : ‖ellipsoidRawNormal a b c (projUV q₂)‖ = a * c := by
      rw [hN0, ← sq_eq_sq₀ (norm_nonneg _) (mul_pos ha hc).le, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, sq]
    rw [ellipsoidUnitNormal, hnorm, hN0]
    ext i; fin_cases i <;> simp
    field_simp [ha.ne', hc.ne']
  have hn₃ : ellipsoidPolarUnitNormal a b c (projUV q₃) = WithLp.toLp 2 ![0, 0, -1] := by
    have hN0 : ellipsoidPolarRawNormal a b c (projUV q₃) = WithLp.toLp 2 ![0, 0, -a * b] := by
      ext i; fin_cases i <;> simp [ellipsoidPolarRawNormal, projUV, q₃]
    have hnorm : ‖ellipsoidPolarRawNormal a b c (projUV q₃)‖ = a * b := by
      rw [hN0, ← sq_eq_sq₀ (norm_nonneg _) (mul_pos ha hb).le, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, sq]
    rw [ellipsoidPolarUnitNormal, hnorm, hN0]
    ext i; fin_cases i <;> simp
    field_simp [ha.ne', hb.ne']
  have hF₁ : F_eq q₁ = 0 := by
    ext i; fin_cases i <;> simp [F_eq, surfaceNormalMap_apply, hσ₁, hn₁, q₁]
  have hF₂ : F_eq q₂ = 0 := by
    ext i; fin_cases i <;> simp [F_eq, surfaceNormalMap_apply, hσ₂, hn₂, q₂]
  have hF₃ : F_pol q₃ = 0 := by
    ext i; fin_cases i <;> simp [F_pol, surfaceNormalMap_apply, hσ₃, hn₃, q₃]
  exact ⟨hσ₁, hσ₂, hσ₃, hF₁, hF₂, hF₃,
    ellipsoid_index_q₁ hc hcb hba,
    ellipsoid_index_q₂ hc hcb hba,
    ellipsoid_index_q₃ hc hcb hba,
    surface_total_normals_eq (nPos := 2) (nNeg := 2) (nZero := 2)
      (wβ₁ := 1) (wβ₂ := 1) rfl rfl rfl⟩

/-- Non-umbilic saddle witness for `secondDeriv_surfaceDistSq_principal`: at the saddle
`uv₂ = (0, π/2)` (`ρ* = b`, `k₁ = b/a² < k₂ = b/c²`) of the triaxial ellipsoid (`0 < c < b < a`),
the second derivative of `D²_0` along the two principal directions equals `2 * (1 - b²/c²) < 0`
and `2 * (1 - b²/a²) > 0`. -/
theorem ellipsoid_saddle_secondDeriv_witness {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hba : b < a) :
    let uv₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.pi / 2]
    let w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c⁻¹, 0]
    let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, a⁻¹]
    deriv (deriv fun t : ℝ ↦ surfaceDistSq (ellipsoidPatch a b c) 0 (uv₂ + t • w₁)) 0 =
      2 * (1 - b * (b / c ^ 2)) ∧
    deriv (deriv fun t : ℝ ↦ surfaceDistSq (ellipsoidPatch a b c) 0 (uv₂ + t • w₁)) 0 < 0 ∧
    deriv (deriv fun t : ℝ ↦ surfaceDistSq (ellipsoidPatch a b c) 0 (uv₂ + t • w₂)) 0 =
      2 * (1 - b * (b / a ^ 2)) ∧
    0 < deriv (deriv fun t : ℝ ↦ surfaceDistSq (ellipsoidPatch a b c) 0 (uv₂ + t • w₂)) 0 := by
  intro uv₂ w₁ w₂
  have hb : 0 < b := lt_trans hc hcb
  have ha : 0 < a := lt_trans hb hba
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hσ_cd : ContDiff ℝ 2 (ellipsoidPatch a b c) := by
    have h0 : ContDiff ℝ 2 (fun uv : EuclideanSpace ℝ (Fin 2) ↦
        a * Real.cos (uv 1) * Real.cos (uv 0)) :=
      (contDiff_const.mul (Real.contDiff_cos.comp p1.contDiff)).mul
        (Real.contDiff_cos.comp p0.contDiff)
    have h1 : ContDiff ℝ 2 (fun uv : EuclideanSpace ℝ (Fin 2) ↦
        b * Real.sin (uv 1) * Real.cos (uv 0)) :=
      (contDiff_const.mul (Real.contDiff_sin.comp p1.contDiff)).mul
        (Real.contDiff_cos.comp p0.contDiff)
    have h2 : ContDiff ℝ 2 (fun uv : EuclideanSpace ℝ (Fin 2) ↦ c * Real.sin (uv 0)) :=
      contDiff_const.mul (Real.contDiff_sin.comp p0.contDiff)
    change ContDiff ℝ 2 (fun uv : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![a * Real.cos (uv 1) * Real.cos (uv 0),
        b * Real.sin (uv 1) * Real.cos (uv 0), c * Real.sin (uv 0)])
    have hsum : (fun uv : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![a * Real.cos (uv 1) * Real.cos (uv 0),
          b * Real.sin (uv 1) * Real.cos (uv 0), c * Real.sin (uv 0)]) =
        fun uv ↦ (a * Real.cos (uv 1) * Real.cos (uv 0)) •
            EuclideanSpace.basisFun (Fin 3) ℝ 0 +
          (b * Real.sin (uv 1) * Real.cos (uv 0)) • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
          (c * Real.sin (uv 0)) • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
      ext uv i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
    rw [hsum]
    exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)
  have hσ₂ : ellipsoidPatch a b c uv₂ = WithLp.toLp 2 ![0, b, 0] := by
    ext i; fin_cases i <;> simp [ellipsoidPatch, uv₂]
  have hN0 : ellipsoidRawNormal a b c uv₂ = WithLp.toLp 2 ![0, -a * c, 0] := by
    ext i; fin_cases i <;> simp [ellipsoidRawNormal, uv₂]
  have hnorm : ‖ellipsoidRawNormal a b c uv₂‖ = a * c := by
    rw [hN0, ← sq_eq_sq₀ (norm_nonneg _) (mul_pos ha hc).le, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, sq]
  have hn₂ : ellipsoidUnitNormal a b c uv₂ = WithLp.toLp 2 ![0, -1, 0] := by
    rw [ellipsoidUnitNormal, hnorm, hN0]
    ext i; fin_cases i <;> simp
    field_simp [ha.ne', hc.ne']
  have hcrit : ellipsoidPatch a b c uv₂ - 0 = (-b) • ellipsoidUnitNormal a b c uv₂ := by
    ext i; fin_cases i <;> simp [hσ₂, hn₂]
  have hn_d := hasFDerivAt_unitNormalize (hasFDerivAt_ellipsoidRawNormal a b c uv₂)
    (ellipsoidRawNormal_ne_zero ha hb hc uv₂) fun w ↦ by
      rw [hN0]; simp [ellipsoidRawNormalFDeriv, PiLp.inner_apply, Fin.sum_univ_three, uv₂,
        EuclideanSpace.basisFun_apply]
  have horth_all : ∀ (uv w : EuclideanSpace ℝ (Fin 2)),
      inner ℝ (fderiv ℝ (ellipsoidPatch a b c) uv w) (ellipsoidUnitNormal a b c uv) = 0 := by
    intro uv w
    rw [(hasFDerivAt_ellipsoidPatch a b c uv).fderiv, ellipsoidUnitNormal, real_inner_smul_right]
    have hraw : inner ℝ (ellipsoidPatchFDeriv a b c uv w) (ellipsoidRawNormal a b c uv) = 0 := by
      have hraw_eq : inner ℝ (ellipsoidPatchFDeriv a b c uv w) (ellipsoidRawNormal a b c uv) =
          a * b * c * Real.sin (uv 0) * Real.cos (uv 0) * w 0 *
            (Real.cos (uv 1) ^ 2 + Real.sin (uv 1) ^ 2 - 1) := by
        simp [-Real.cos_sq_add_sin_sq, ellipsoidPatchFDeriv, ellipsoidRawNormal,
          PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
        ring
      rw [hraw_eq, Real.cos_sq_add_sin_sq, sub_self, mul_zero]
    rw [hraw, mul_zero]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₁, Fin.sum_univ_three]
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [e₂, Fin.sum_univ_three]
  have hσw₁ : fderiv ℝ (ellipsoidPatch a b c) uv₂ w₁ = e₁ := by
    rw [(hasFDerivAt_ellipsoidPatch a b c uv₂).fderiv]
    ext i; fin_cases i <;>
      simp [ellipsoidPatchFDeriv, uv₂, w₁, e₁, EuclideanSpace.basisFun_apply, hc.ne']
  have hσw₂ : fderiv ℝ (ellipsoidPatch a b c) uv₂ w₂ = e₂ := by
    rw [(hasFDerivAt_ellipsoidPatch a b c uv₂).fderiv]
    ext i; fin_cases i <;>
      simp [ellipsoidPatchFDeriv, uv₂, w₂, e₂, EuclideanSpace.basisFun_apply, ha.ne']
  have hnw₁ : (‖ellipsoidRawNormal a b c uv₂‖⁻¹ •
      ellipsoidRawNormalFDeriv a b c uv₂) w₁ = (-(b / c ^ 2)) • e₁ := by
    rw [hnorm]
    ext i; fin_cases i
    · simp [ellipsoidRawNormalFDeriv, uv₂, w₁, e₁, EuclideanSpace.basisFun_apply]
    · simp [ellipsoidRawNormalFDeriv, uv₂, w₁, e₁, EuclideanSpace.basisFun_apply]
    · simp [ellipsoidRawNormalFDeriv, uv₂, w₁, e₁, EuclideanSpace.basisFun_apply]
      field_simp [ha.ne', hc.ne']
  have hnw₂ : (‖ellipsoidRawNormal a b c uv₂‖⁻¹ •
      ellipsoidRawNormalFDeriv a b c uv₂) w₂ = (-(b / a ^ 2)) • e₂ := by
    rw [hnorm]
    ext i; fin_cases i
    · simp [ellipsoidRawNormalFDeriv, uv₂, w₂, e₂, EuclideanSpace.basisFun_apply]
      field_simp [ha.ne', hc.ne']
    · simp [ellipsoidRawNormalFDeriv, uv₂, w₂, e₂, EuclideanSpace.basisFun_apply]
    · simp [ellipsoidRawNormalFDeriv, uv₂, w₂, e₂, EuclideanSpace.basisFun_apply]
  have hd1 := secondDeriv_surfaceDistSq_principal_of_hasFDerivAt hσ_cd hn_d hnw₁
    (Filter.Eventually.of_forall fun t ↦ horth_all (uv₂ + t • w₁) w₁) hσw₁ he₁_norm hcrit
  have hd2 := secondDeriv_surfaceDistSq_principal_of_hasFDerivAt hσ_cd hn_d hnw₂
    (Filter.Eventually.of_forall fun t ↦ horth_all (uv₂ + t • w₂) w₂) hσw₂ he₂_norm hcrit
  have hneg1 : 2 * (1 - b * (b / c ^ 2)) < 0 := by
    have : 1 < b * (b / c ^ 2) := by
      rw [← mul_div_assoc, one_lt_div (sq_pos_of_pos hc)]
      nlinarith
    linarith
  have hpos2 : 0 < 2 * (1 - b * (b / a ^ 2)) := by
    have : b * (b / a ^ 2) < 1 := by
      rw [← mul_div_assoc, div_lt_one (sq_pos_of_pos ha)]
      nlinarith
    linarith
  exact ⟨hd1, hd1 ▸ hneg1, hd2, hd2 ▸ hpos2⟩

end TriaxialEllipsoidWitness

end Papers.arxiv_2209_04279
