module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Leonardo Colombo,
   "Variational problems on Riemannian manifolds with constrained accelerations",
   arXiv:2202.11600, https://arxiv.org/abs/2202.11600. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
/-!
# Planar Rigid Body Configuration Space, Mass-Inertia Metric, and Flatness

Formalizes the configuration space `SE(2) ≅ ℝ² × S¹`, coordinate tangent frame
`(∂_x, ∂_y, ∂_θ)`, mass-inertia Riemannian metric `g_{m,J} = m (dx ⊗ dx + dy ⊗ dy) + J dθ ⊗ dθ`
(`m, J > 0`), vanishing curvature, parallel coordinate fields, and covariant derivatives along
curves (`samplepaper.tex` lines 346–350) under standard Lean axioms.
-/
public section
open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
  TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology
noncomputable section
namespace Papers.arxiv_2202_11600
scoped instance circleFinrankFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by norm_num [Complex.finrank_real_complex]⟩
/-! ### 1. Configuration Space `SE(2) ≅ ℝ² × S¹`, Coordinate Frame & Mass-Inertia Metric -/
section ConfigAndMetric
/-- Configuration space `SE(2) ≅ ℝ² × S¹` of a planar rigid body. -/
abbrev PlanarRigidBodyConfig := EuclideanSpace ℝ (Fin 2) × Circle
/-- Canonical product `ModelWithCorners` on `PlanarRigidBodyConfig`. -/
abbrev planarRigidBodyModel := (𝓡 2).prod (𝓡 1)
/-- Model vector space for `PlanarRigidBodyConfig`. -/
abbrev PlanarRigidBodyModelVec := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)
/-- Tangent bundle family on `Circle`. -/
abbrev CircleTangent := fun z : Circle ↦ TangentSpace (𝓡 1) z
/-- Tangent bundle family on `PlanarRigidBodyConfig`. -/
abbrev PlanarTangent := fun q : PlanarRigidBodyConfig ↦ TangentSpace planarRigidBodyModel q
private theorem norm_mul_I_circle (z : Circle) : ‖Complex.I * (z : ℂ)‖ = 1 := by
  rw [norm_mul, Complex.norm_I, one_mul, norm_eq_of_mem_sphere z]
/-- Unit tangent vector `∂_θ` on `Metric.sphere (0 : ℂ) 1` with ambient image `i x`. -/
def sphereUnitTangent (x : ↑(Metric.sphere (0 : ℂ) 1)) : TangentSpace (𝓡 1) x :=
  (TauCeti.sphereTangentEquiv (E := ℂ) (n := 1) x).symm
    (⟨Complex.I * (x : ℂ), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [Complex.inner, mul_assoc, Complex.mul_conj]; simp)⟩ : (ℝ ∙ (x : ℂ))ᗮ)
private theorem mfderiv_coe_sphereUnitTangent (x : ↑(Metric.sphere (0 : ℂ) 1)) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : ↑(Metric.sphere (0 : ℂ) 1) → ℂ) x (sphereUnitTangent x) =
      Complex.I * (x : ℂ) := by
  have h1 := TauCeti.coe_sphereTangentEquiv_apply (E := ℂ) (n := 1) x (sphereUnitTangent x)
  dsimp only [sphereUnitTangent] at h1
  rw [LinearIsometryEquiv.apply_symm_apply] at h1; exact h1.symm
/-- The canonical positively-oriented unit tangent vector `∂_θ` at `z : Circle`, whose ambient
image in `ℂ` is `i z`. -/
def circleUnitTangent (z : Circle) : TangentSpace (𝓡 1) z := sphereUnitTangent z
@[simp] theorem mfderiv_coe_circleUnitTangent (z : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle ↦ (q : ℂ)) z (circleUnitTangent z) =
      Complex.I * (z : ℂ) := mfderiv_coe_sphereUnitTangent z
/-- The smooth round `ContMDiffRiemannianMetric` on `Circle` induced by `sphereRoundMetric`. -/
abbrev circleRoundContMDiffMetric :
    ContMDiffRiemannianMetric (𝓡 1) ω (EuclideanSpace ℝ (Fin 1)) CircleTangent :=
  TauCeti.sphereRoundMetric (E := ℂ) (n := 1)
/-- Exposed `RiemannianBundle` for the round metric on `Circle`. -/
@[instance_reducible] def circleRoundBundle : RiemannianBundle CircleTangent :=
  ⟨circleRoundContMDiffMetric.toRiemannianMetric⟩
private theorem circleRound_inner_eq (z : Circle) (v w : TangentSpace (𝓡 1) z) :
    let _ := circleRoundBundle
    inner ℝ v w = inner ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle ↦ (q : ℂ)) z v)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle ↦ (q : ℂ)) z w) := by
  let _ : RiemannianBundle CircleTangent := circleRoundBundle
  change (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).inner z v w = _
  rw [← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply]
  exact TauCeti.inner_tangentSpace_sphere (E := ℂ) (n := 1) z v w
theorem inner_circleUnitTangent_self (z : Circle) : let _ := circleRoundBundle
    inner ℝ (circleUnitTangent z) (circleUnitTangent z) = 1 := by
  dsimp only; let _ : RiemannianBundle CircleTangent := circleRoundBundle
  rw [circleRound_inner_eq, mfderiv_coe_circleUnitTangent]; let w : ℂ := (z : ℂ)
  change inner ℝ (Complex.I * w) (Complex.I * w) = 1
  rw [Complex.inner]; simp only [map_mul, Complex.conj_I]
  rw [show Complex.I * w * (-Complex.I * starRingEnd ℂ w) =
      (Complex.I * -Complex.I) * (w * starRingEnd ℂ w) by ring, Complex.mul_conj]; simp [w]
@[simp] theorem norm_circleUnitTangent (z : Circle) : let _ := circleRoundBundle
    ‖circleUnitTangent z‖ = 1 := by
  dsimp only; let _ : RiemannianBundle CircleTangent := circleRoundBundle
  rw [norm_eq_sqrt_real_inner, inner_circleUnitTangent_self, Real.sqrt_one]
private theorem mvfderiv_inner_circle (c : ℂ) (z : Circle) (w : TangentSpace (𝓡 1) z) :
    mvfderiv (𝓡 1) (fun q : Circle ↦ inner ℝ c (q : ℂ)) z w =
      inner ℝ c (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle ↦ (q : ℂ)) z w) := by
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle ↦ (q : ℂ)) z :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).mdifferentiableAt one_ne_zero
  change mvfderiv (𝓡 1) ((innerSL ℝ c) ∘ fun q : Circle ↦ (q : ℂ)) z w = _
  rw [(innerSL ℝ c).mvfderiv_comp_apply hcoe, mvfderiv_apply_eq_mfderiv_apply]; rfl
private theorem circleUnitTangent_eq_mgradient_linComb (z : Circle) : let _ := circleRoundBundle
    circleUnitTangent z =
      (-((z : ℂ).im)) • mgradient (𝓡 1) (fun q : Circle ↦ inner ℝ (1 : ℂ) (q : ℂ)) z +
        ((z : ℂ).re) • mgradient (𝓡 1) (fun q : Circle ↦ inner ℝ Complex.I (q : ℂ)) z := by
  dsimp only; let _ : RiemannianBundle CircleTangent := circleRoundBundle
  apply ext_inner_right ℝ; intro w
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_mgradient (f := fun q : Circle ↦ inner ℝ (1 : ℂ) (q : ℂ)) w,
    inner_mgradient (f := fun q : Circle ↦ inner ℝ Complex.I (q : ℂ)) w,
    mvfderiv_inner_circle, mvfderiv_inner_circle, circleRound_inner_eq,
    mfderiv_coe_circleUnitTangent]
  let dz : ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle ↦ (q : ℂ)) z w; let u : ℂ := (z : ℂ)
  change inner ℝ (Complex.I * u) dz = -u.im * inner ℝ (1 : ℂ) dz + u.re * inner ℝ Complex.I dz
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  have hz : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ ↦ r ^ 2) (norm_eq_of_mem_sphere z)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h; linear_combination h
  ring
private theorem contMDiff_circleUnitTangent : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun z : Circle ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) z (circleUnitTangent z)) := by
  let _ : RiemannianBundle CircleTangent := circleRoundBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      CircleTangent := Bundle.instIsContMDiffRiemannianBundle circleRoundContMDiffMetric
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) (∞ + 1) (fun q : Circle ↦ (q : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have h1 := contMDiff_mgradient (I := 𝓡 1) (n := ∞)
    (((innerSL ℝ (1 : ℂ)).contDiff (n := ∞ + 1)).contMDiff.comp hcoe)
  have hI := contMDiff_mgradient (I := 𝓡 1) (n := ∞)
    (((innerSL ℝ Complex.I).contDiff (n := ∞ + 1)).contMDiff.comp hcoe)
  have him : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun z : Circle ↦ -((z : ℂ).im)) :=
    (Complex.imCLM.contDiff.contMDiff.comp (hcoe.of_le le_self_add)).neg
  have hre : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun z : Circle ↦ ((z : ℂ).re)) :=
    Complex.reCLM.contDiff.contMDiff.comp (hcoe.of_le le_self_add)
  exact ((him.smul_section h1).add_section (hre.smul_section hI)).congr fun z ↦ by
    simp only [Pi.add_apply]; exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) z)
      (circleUnitTangent_eq_mgradient_linComb z)
/-- Construct the tangent vector `u_x ∂_x + u_y ∂_y + u_θ ∂_θ` at `q : PlanarRigidBodyConfig`. -/
def planarTangentVec (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    TangentSpace planarRigidBodyModel q := (tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 1) q).symm
    ((NormedSpace.fromTangentSpace q.1).symm
        (u_x • EuclideanSpace.single 0 1 + u_y • EuclideanSpace.single 1 1),
      u_θ • circleUnitTangent q.2)
/-- The `∂_x` coordinate of a tangent vector on `PlanarRigidBodyConfig`. -/
def tangentX (q : PlanarRigidBodyConfig) (v : TangentSpace planarRigidBodyModel q) : ℝ :=
  (NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q v).1) 0
/-- The `∂_y` coordinate of a tangent vector on `PlanarRigidBodyConfig`. -/
def tangentY (q : PlanarRigidBodyConfig) (v : TangentSpace planarRigidBodyModel q) : ℝ :=
  (NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q v).1) 1
/-- The `∂_θ` coordinate of a tangent vector on `PlanarRigidBodyConfig`. -/
def tangentTheta (q : PlanarRigidBodyConfig) (v : TangentSpace planarRigidBodyModel q) : ℝ :=
  let _ := circleRoundBundle; inner ℝ (circleUnitTangent q.2) (tangentSpaceProdEquiv q v).2
/-- The coordinate vector field `∂_x` on `PlanarRigidBodyConfig`. -/
def partialX (q : PlanarRigidBodyConfig) : TangentSpace planarRigidBodyModel q :=
  planarTangentVec q 1 0 0
/-- The coordinate vector field `∂_y` on `PlanarRigidBodyConfig`. -/
def partialY (q : PlanarRigidBodyConfig) : TangentSpace planarRigidBodyModel q :=
  planarTangentVec q 0 1 0
/-- The coordinate vector field `∂_θ` on `PlanarRigidBodyConfig`. -/
def partialTheta (q : PlanarRigidBodyConfig) : TangentSpace planarRigidBodyModel q :=
  planarTangentVec q 0 0 1
@[simp] theorem tangentX_planarTangentVec (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    tangentX q (planarTangentVec q u_x u_y u_θ) = u_x := by
  dsimp only [tangentX, planarTangentVec]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]; simp
@[simp] theorem tangentY_planarTangentVec (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    tangentY q (planarTangentVec q u_x u_y u_θ) = u_y := by
  dsimp only [tangentY, planarTangentVec]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]; simp
@[simp] theorem tangentTheta_planarTangentVec (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    tangentTheta q (planarTangentVec q u_x u_y u_θ) = u_θ := by
  let _ : RiemannianBundle CircleTangent := circleRoundBundle
  dsimp only [tangentTheta, planarTangentVec]
  rw [ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_right,
    inner_circleUnitTangent_self, mul_one]
/-- Image of `planarTangentVec q u_x u_y u_θ` under `tangentSpaceProdEquiv`. -/
theorem tangentSpaceProdEquiv_planarTangentVec (q : PlanarRigidBodyConfig)
    (u_x u_y u_θ : ℝ) :
    tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 1) q (planarTangentVec q u_x u_y u_θ) =
      ((NormedSpace.fromTangentSpace q.1).symm
          (u_x • EuclideanSpace.single 0 1 + u_y • EuclideanSpace.single 1 1),
        u_θ • circleUnitTangent q.2) := by
  dsimp only [planarTangentVec]; rw [ContinuousLinearEquiv.apply_symm_apply]
@[simp] theorem planarTangentVec_zero (q : PlanarRigidBodyConfig) :
    planarTangentVec q 0 0 0 = 0 := by
  apply (tangentSpaceProdEquiv q).injective
  dsimp only [planarTangentVec]; rw [ContinuousLinearEquiv.apply_symm_apply, map_zero]; simp
theorem planarTangentVec_add (q : PlanarRigidBodyConfig) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    planarTangentVec q a₁ b₁ c₁ + planarTangentVec q a₂ b₂ c₂ =
      planarTangentVec q (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  apply (tangentSpaceProdEquiv q).injective; dsimp only [planarTangentVec]
  simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.mk_add_mk]
  refine Prod.ext ?_ (by module)
  apply (NormedSpace.fromTangentSpace q.1).injective
  simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]; ext i; fin_cases i <;> simp
theorem smul_planarTangentVec (q : PlanarRigidBodyConfig) (r a b c : ℝ) :
    r • planarTangentVec q a b c = planarTangentVec q (r * a) (r * b) (r * c) := by
  apply (tangentSpaceProdEquiv q).injective; dsimp only [planarTangentVec]
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk]
  refine Prod.ext ?_ (by module)
  apply (NormedSpace.fromTangentSpace q.1).injective
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]; ext i; fin_cases i <;> simp
theorem planarTangentVec_eq_linComb (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    planarTangentVec q u_x u_y u_θ =
      u_x • partialX q + u_y • partialY q + u_θ • partialTheta q := by
  apply (tangentSpaceProdEquiv q).injective
  dsimp only [planarTangentVec, partialX, partialY, partialTheta]
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    Prod.mk_add_mk, Prod.smul_mk]
  refine Prod.ext ?_ (by module)
  apply (NormedSpace.fromTangentSpace q.1).injective
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp
private theorem eq_smul_circleUnitTangent (z : Circle) (w : TangentSpace (𝓡 1) z) :
    let _ := circleRoundBundle
    w = (inner ℝ (circleUnitTangent z) w) • circleUnitTangent z := by
  dsimp only; let _ : RiemannianBundle CircleTangent := circleRoundBundle
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 1) z) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1; simp
  have h0 : circleUnitTangent z ≠ 0 := by
    intro h; have hn := norm_circleUnitTangent z; rw [h] at hn; simp at hn
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim h0 w
  subst hc; simp only [real_inner_smul_right, inner_circleUnitTangent_self, mul_one]
/-- Every tangent vector `v` on `PlanarRigidBodyConfig` decomposes uniquely in `(∂_x, ∂_y, ∂_θ)`. -/
theorem eq_planarTangentVec (q : PlanarRigidBodyConfig) (v : TangentSpace planarRigidBodyModel q) :
    v = planarTangentVec q (tangentX q v) (tangentY q v) (tangentTheta q v) := by
  apply (tangentSpaceProdEquiv q).injective
  dsimp only [planarTangentVec]; rw [ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ (eq_smul_circleUnitTangent q.2 (tangentSpaceProdEquiv q v).2)
  apply (NormedSpace.fromTangentSpace q.1).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]; ext i; fin_cases i <;> simp [tangentX, tangentY]
/-- Negation of a coordinate tangent vector on `PlanarRigidBodyConfig`. -/
theorem neg_planarTangentVec (q : PlanarRigidBodyConfig) (a b c : ℝ) :
    -planarTangentVec q a b c = planarTangentVec q (-a) (-b) (-c) := by
  rw [planarTangentVec_eq_linComb, planarTangentVec_eq_linComb]; module
theorem planarTangentVec_injective (q : PlanarRigidBodyConfig) :
    Function.Injective (fun t : ℝ × ℝ × ℝ ↦ planarTangentVec q t.1 t.2.1 t.2.2) := by
  intro a b h; have hx := congrArg (tangentX q) h; have hy := congrArg (tangentY q) h
  have hθ := congrArg (tangentTheta q) h
  simp only [tangentX_planarTangentVec, tangentY_planarTangentVec,
    tangentTheta_planarTangentVec] at hx hy hθ
  exact Prod.ext hx (Prod.ext hy hθ)
/-- The scaled Euclidean metric `m (dx ⊗ dx + dy ⊗ dy)` on `ℝ²` (`m > 0`). -/
@[expose] def euclideanMassMetric (m : ℝ) (hm : 0 < m) :
    ContMDiffRiemannianMetric (𝓡 2) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
  (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).rescale
    (fun _ ↦ m) contMDiff_const (fun _ ↦ hm)
/-- The scaled round metric `J dθ ⊗ dθ` on `S¹` (`J > 0`). -/
@[expose] def circleInertiaMetric (J : ℝ) (hJ : 0 < J) :
    ContMDiffRiemannianMetric (𝓡 1) ω (EuclideanSpace ℝ (Fin 1)) CircleTangent :=
  circleRoundContMDiffMetric.rescale (fun _ ↦ J) contMDiff_const (fun _ ↦ hJ)
/-- The mass-inertia Riemannian metric `g_{m,J} = m (dx ⊗ dx + dy ⊗ dy) + J dθ ⊗ dθ` on
`SE(2) ≅ ℝ² × S¹` (`m > 0`, `J > 0`). -/
@[expose] def planarRigidBodyMetric (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) :
    ContMDiffRiemannianMetric planarRigidBodyModel ω PlanarRigidBodyModelVec PlanarTangent :=
  (euclideanMassMetric m hm).prodTangentSpace (circleInertiaMetric J hJ)
/-- Riemannian bundle typeclass on `PlanarRigidBodyConfig`. -/
abbrev PlanarBundle := RiemannianBundle PlanarTangent
/-- The `RiemannianBundle` induced by `planarRigidBodyMetric m J hm hJ`. -/
@[expose, instance_reducible] def planarRigidBodyRiemannianBundle (m J : ℝ) (hm : 0 < m)
    (hJ : 0 < J) : PlanarBundle :=
  ⟨(planarRigidBodyMetric m J hm hJ).toRiemannianMetric⟩
/-- Smooth `ω`-Riemannian bundle witness for `planarRigidBodyMetric m J hm hJ`. -/
theorem instPlanarBundleOmega (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    IsContMDiffRiemannianBundle planarRigidBodyModel ω PlanarRigidBodyModelVec PlanarTangent :=
  let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  Bundle.instIsContMDiffRiemannianBundle (planarRigidBodyMetric m J hm hJ)
/-- Smooth `C^1`-Riemannian bundle witness for `planarRigidBodyMetric m J hm hJ`. -/
theorem instPlanarBundleOne (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    IsContMDiffRiemannianBundle planarRigidBodyModel 1 PlanarRigidBodyModelVec PlanarTangent :=
  let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  let _ : IsContMDiffRiemannianBundle planarRigidBodyModel ω PlanarRigidBodyModelVec
      PlanarTangent := instPlanarBundleOmega m J hm hJ
  IsContMDiffRiemannianBundle.of_le (by norm_num : (1 : ℕ∞ω) ≤ ω)
/-- Smooth `C^∞`-Riemannian bundle witness for `planarRigidBodyMetric m J hm hJ`. -/
theorem instPlanarBundleInfty (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    IsContMDiffRiemannianBundle planarRigidBodyModel ∞ PlanarRigidBodyModelVec PlanarTangent :=
  let _ := planarRigidBodyRiemannianBundle m J hm hJ
  let _ := instPlanarBundleOmega m J hm hJ
  IsContMDiffRiemannianBundle.of_le le_top
/-- Inner product formula for the mass-inertia metric `g_{m,J}` (`samplepaper.tex:348`):
`⟪(u_x, u_y, u_θ), (v_x, v_y, v_θ)⟫_{m,J} = m * (u_x * v_x + u_y * v_y) + J * u_θ * v_θ`. -/
theorem inner_planarTangentVec (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (q : PlanarRigidBodyConfig) (u_x u_y u_θ v_x v_y v_θ : ℝ) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    inner ℝ (planarTangentVec q u_x u_y u_θ) (planarTangentVec q v_x v_y v_θ) =
      m * (u_x * v_x + u_y * v_y) + J * u_θ * v_θ := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  change (planarRigidBodyMetric m J hm hJ).inner q
    (planarTangentVec q u_x u_y u_θ) (planarTangentVec q v_x v_y v_θ) = _
  rw [planarRigidBodyMetric, ContMDiffRiemannianMetric.prodTangentSpace_inner,
    euclideanMassMetric, circleInertiaMetric, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.rescale_inner]; dsimp only [planarTangentVec]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have heuc : (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).inner q.1
        ((NormedSpace.fromTangentSpace q.1).symm
          (u_x • EuclideanSpace.single 0 1 + u_y • EuclideanSpace.single 1 1))
        ((NormedSpace.fromTangentSpace q.1).symm
          (v_x • EuclideanSpace.single 0 1 + v_y • EuclideanSpace.single 1 1)) =
      u_x * v_x + u_y * v_y := by
    change inner ℝ (u_x • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        u_y • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)
      (v_x • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        v_y • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) = _
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left]; ring
  have hcirc : circleRoundContMDiffMetric.inner q.2
        (u_θ • circleUnitTangent q.2) (v_θ • circleUnitTangent q.2) = u_θ * v_θ := by
    let _ : RiemannianBundle CircleTangent := circleRoundBundle
    change inner ℝ (u_θ • circleUnitTangent q.2) (v_θ • circleUnitTangent q.2) = u_θ * v_θ
    rw [real_inner_smul_left, real_inner_smul_right, inner_circleUnitTangent_self]; ring
  rw [heuc, hcirc]; ring
end ConfigAndMetric
/-! ### 2. Flatness of `(SE(2), g_{m,J})` and Covariant Derivatives Along Curves -/
section FlatnessAndCurves
private theorem curvatureTensor_circle_eq_zero (z : Circle) : let _ := circleRoundBundle
    (leviCivitaConnection (𝓡 1) Circle).curvatureTensor z = 0 := by
  dsimp only; let _ : RiemannianBundle CircleTangent := circleRoundBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1)) CircleTangent :=
    Bundle.instIsContMDiffRiemannianBundle circleRoundContMDiffMetric
  let _ : IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1)) CircleTangent :=
    IsContMDiffRiemannianBundle.of_le (by norm_num : (1 : ℕ∞ω) ≤ ω)
  ext u v w; have hsph : (leviCivitaConnection (𝓡 1) Circle).curvatureTensor z u v w =
      inner ℝ v w • u - inner ℝ u w • v :=
    TauCeti.curvatureTensor_sphere (E := ℂ) (n := 1) z u v w
  refine hsph.trans ?_
  rw [eq_smul_circleUnitTangent z u, eq_smul_circleUnitTangent z v,
    real_inner_smul_left, real_inner_smul_left, smul_smul, smul_smul, ← sub_smul,
    show inner ℝ (circleUnitTangent z) v * inner ℝ (circleUnitTangent z) w *
      inner ℝ (circleUnitTangent z) u - inner ℝ (circleUnitTangent z) u *
      inner ℝ (circleUnitTangent z) w * inner ℝ (circleUnitTangent z) v = 0 by ring,
    zero_smul]; rfl
private theorem leviCivitaConnection_circleUnitTangent_eq_zero (z : Circle)
    (v : TangentSpace (𝓡 1) z) :
    let _ := circleRoundBundle
    leviCivitaConnection (𝓡 1) Circle circleUnitTangent z v = 0 := by
  dsimp only; let _ : RiemannianBundle CircleTangent := circleRoundBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1)) CircleTangent :=
    Bundle.instIsContMDiffRiemannianBundle circleRoundContMDiffMetric
  let _ : IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1)) CircleTangent :=
    IsContMDiffRiemannianBundle.of_le (by norm_num : (1 : ℕ∞ω) ≤ ω)
  have hmd : MDiffAt (T% circleUnitTangent) z :=
    (contMDiff_circleUnitTangent z).mdifferentiableAt (by simp)
  have hm : (leviCivitaConnection (𝓡 1) Circle).IsMetricCompatible :=
    isMetricCompatible_leviCivitaConnection (I := 𝓡 1) (M := Circle)
  have h0 : mvfderiv (𝓡 1)
      (fun y : Circle ↦ inner ℝ (circleUnitTangent y) (circleUnitTangent y)) z = 0 := by
    rw [show (fun y : Circle ↦ inner ℝ (circleUnitTangent y) (circleUnitTangent y)) =
        fun _ ↦ (1 : ℝ) from funext fun y ↦ inner_circleUnitTangent_self y, mvfderiv_const]
  have hself : inner ℝ (leviCivitaConnection (𝓡 1) Circle circleUnitTangent z
      (circleUnitTangent z)) (circleUnitTangent z) = 0 := by
    have h1 := hm.mvfderiv_inner_eq circleUnitTangent hmd hmd (x := z)
    simp only [h0, zero_apply] at h1
    rw [real_inner_comm (circleUnitTangent z)] at h1 ⊢; linarith
  have hdiag : leviCivitaConnection (𝓡 1) Circle circleUnitTangent z (circleUnitTangent z) = 0 := by
    rw [eq_smul_circleUnitTangent z (leviCivitaConnection (𝓡 1) Circle circleUnitTangent z
      (circleUnitTangent z)), real_inner_comm, hself, zero_smul]
  rw [eq_smul_circleUnitTangent z v]; simp only [map_smul, hdiag, smul_zero]
private theorem curvatureTensor_planar_congr {rb₁ rb₂ : PlanarBundle} (h : rb₁ = rb₂)
    (h₁ : let _ := rb₁; IsContMDiffRiemannianBundle planarRigidBodyModel ω
      PlanarRigidBodyModelVec PlanarTangent)
    (h₂ : let _ := rb₂; IsContMDiffRiemannianBundle planarRigidBodyModel ω
      PlanarRigidBodyModelVec PlanarTangent)
      (q : PlanarRigidBodyConfig)
    (hq : (let _ := rb₂
    let _ := h₂;
      (leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig).curvatureTensor q) = 0) :
    (let _ := rb₁
    let _ := h₁;
      (leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig).curvatureTensor q) = 0 := by
  subst h; exact hq
private theorem leviCivitaConnection_planar_apply_congr {rb₁ rb₂ : PlanarBundle} (h : rb₁ = rb₂)
    (h₁ : let _ := rb₁; IsContMDiffRiemannianBundle planarRigidBodyModel ω
      PlanarRigidBodyModelVec PlanarTangent)
    (h₂ : let _ := rb₂; IsContMDiffRiemannianBundle planarRigidBodyModel ω
      PlanarRigidBodyModelVec PlanarTangent)
      (X : ∀ q : PlanarRigidBodyConfig, PlanarTangent q)
    (q : PlanarRigidBodyConfig) (v : PlanarTangent q) (hX : (let _ := rb₂
    let _ := h₂; leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig X q v) = 0) :
    (let _ := rb₁
    let _ := h₁;
      leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig X q v) = 0 := by
  subst h; exact hX
/-- The Riemann curvature tensor of `(PlanarRigidBodyConfig, g_{m,J})` vanishes identically
(`samplepaper.tex:349`). -/
theorem curvatureTensor_planarRigidBody_eq_zero (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (q : PlanarRigidBodyConfig) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    (leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig).curvatureTensor q = 0 := by
  dsimp only; let _ : RiemannianBundle (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
    ⟨(euclideanMassMetric m hm).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
    Bundle.instIsContMDiffRiemannianBundle (euclideanMassMetric m hm)
  let _ : RiemannianBundle CircleTangent := ⟨(circleInertiaMetric J hJ).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1)) CircleTangent :=
    Bundle.instIsContMDiffRiemannianBundle (circleInertiaMetric J hJ)
  have hcurv1 : (leviCivitaConnection (𝓡 2)
      (EuclideanSpace ℝ (Fin 2))).curvatureTensor q.1 = 0 := by
    have h := curvatureTensor_congr _ (fun _ hσ y ↦
      ContMDiffRiemannianMetric.leviCivitaConnection_rescale_const_apply
        (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))) (by simp) hm
        (hσ.mdifferentiable (by simp) y)) q.1
    rw [curvatureTensor_leviCivitaConnection_model_space] at h; exact h
  have hcurv2 : (leviCivitaConnection (𝓡 1) Circle).curvatureTensor q.2 = 0 := by
    have h := curvatureTensor_congr _ (fun _ hσ y ↦
      ContMDiffRiemannianMetric.leviCivitaConnection_rescale_const_apply
        circleRoundContMDiffMetric (by simp) hJ (hσ.mdifferentiable (by simp) y)) q.2
    rw [curvatureTensor_circle_eq_zero] at h; exact h
  have hrb : planarRigidBodyRiemannianBundle m J hm hJ =
      TauCeti.Manifold.instRiemannianBundleProd := by
    dsimp only [planarRigidBodyRiemannianBundle, planarRigidBodyMetric]
    rw [ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric]
    exact congrArg RiemannianBundle.mk TauCeti.Manifold.riemannianBundleProd_g.symm
  have hωp : (let _ : PlanarBundle := TauCeti.Manifold.instRiemannianBundleProd
      IsContMDiffRiemannianBundle planarRigidBodyModel ω PlanarRigidBodyModelVec
        PlanarTangent) := by
    have h := instPlanarBundleOmega m J hm hJ; dsimp only at h; exact hrb ▸ h
  refine curvatureTensor_planar_congr hrb (instPlanarBundleOmega m J hm hJ) hωp q ?_
  let _ : PlanarBundle := TauCeti.Manifold.instRiemannianBundleProd; let _ := hωp; let _ := hωp
  ext u v w; apply (tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 1) q).injective
  rw [tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod
      (I := 𝓡 2) (M := EuclideanSpace ℝ (Fin 2)) (J := 𝓡 1) (N := Circle),
    hcurv1, hcurv2]; simp only [LinearMap.zero_apply, map_zero, Prod.mk_eq_zero, and_self]
private theorem planarTangentVec_const_eq_prodVectorField (a b c : ℝ) :
    (fun q : PlanarRigidBodyConfig ↦ planarTangentVec q a b c) = prodVectorField
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (NormedSpace.fromTangentSpace x).symm
            (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1))
        (fun z : Circle ↦ c • circleUnitTangent z) := by
  funext q; apply (tangentSpaceProdEquiv q).injective
  rw [tangentSpaceProdEquiv_prodVectorField]
  dsimp only [planarTangentVec]; rw [ContinuousLinearEquiv.apply_symm_apply]
private theorem contMDiff_planarTangentVec_const (a b c : ℝ) :
    ContMDiff planarRigidBodyModel planarRigidBodyModel.tangent ∞
      (fun q : PlanarRigidBodyConfig ↦
        TotalSpace.mk' PlanarRigidBodyModelVec q (planarTangentVec q a b c)) := by
  have hfn : (fun q : PlanarRigidBodyConfig ↦
      TotalSpace.mk' PlanarRigidBodyModelVec q (planarTangentVec q a b c)) =
      fun q ↦ TotalSpace.mk' PlanarRigidBodyModelVec q
      (prodVectorField
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ (NormedSpace.fromTangentSpace x).symm
              (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1))
          (fun z : Circle ↦ c • circleUnitTangent z) q) :=
    funext fun q ↦ congrArg (TotalSpace.mk' PlanarRigidBodyModelVec q)
      (congrFun (planarTangentVec_const_eq_prodVectorField a b c) q); rw [hfn]
  refine contMDiff_prodVectorField ?_ (contMDiff_const.smul_section contMDiff_circleUnitTangent)
  exact fun _ ↦ (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (n := ∞)
    (V := fun _ : EuclideanSpace ℝ (Fin 2) ↦ a • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        b • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)).2 contDiffAt_const
/-- Smoothness of the coordinate vector field `∂_x`. -/
theorem contMDiff_partialX :
    ContMDiff planarRigidBodyModel planarRigidBodyModel.tangent ∞
      (fun q : PlanarRigidBodyConfig ↦ TotalSpace.mk' PlanarRigidBodyModelVec q (partialX q)) :=
  contMDiff_planarTangentVec_const 1 0 0
/-- Smoothness of the coordinate vector field `∂_y`. -/
theorem contMDiff_partialY :
    ContMDiff planarRigidBodyModel planarRigidBodyModel.tangent ∞
      (fun q : PlanarRigidBodyConfig ↦ TotalSpace.mk' PlanarRigidBodyModelVec q (partialY q)) :=
  contMDiff_planarTangentVec_const 0 1 0
/-- Smoothness of the coordinate vector field `∂_θ`. -/
theorem contMDiff_partialTheta :
    ContMDiff planarRigidBodyModel planarRigidBodyModel.tangent ∞
      (fun q : PlanarRigidBodyConfig ↦
        TotalSpace.mk' PlanarRigidBodyModelVec q (partialTheta q)) :=
  contMDiff_planarTangentVec_const 0 0 1
private theorem leviCivitaConnection_planarTangentVec_const_eq_zero
    (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) (a b c : ℝ)
    (q : PlanarRigidBodyConfig) (v : TangentSpace planarRigidBodyModel q) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
      (fun p ↦ planarTangentVec p a b c) q v = 0 := by
  dsimp only; let _ : RiemannianBundle (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
    ⟨(euclideanMassMetric m hm).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
    Bundle.instIsContMDiffRiemannianBundle (euclideanMassMetric m hm)
  let _ : RiemannianBundle CircleTangent := ⟨(circleInertiaMetric J hJ).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      CircleTangent := Bundle.instIsContMDiffRiemannianBundle (circleInertiaMetric J hJ)
  let X₁ : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) x :=
    fun x ↦ (NormedSpace.fromTangentSpace x).symm
      (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1)
  let X₂ : Π z : Circle, TangentSpace (𝓡 1) z := fun z ↦ c • circleUnitTangent z
  have hX₁ : MDiffAt (T% X₁) q.1 := (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (n := ∞)
      (V := fun _ : EuclideanSpace ℝ (Fin 2) ↦
        a • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
          b • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)).2
      contDiffAt_const |>.mdifferentiableAt (by simp)
  have hX₂ : MDiffAt (T% X₂) q.2 :=
    ((contMDiff_const.smul_section contMDiff_circleUnitTangent) q.2).mdifferentiableAt (by simp)
  have hrb : planarRigidBodyRiemannianBundle m J hm hJ =
      TauCeti.Manifold.instRiemannianBundleProd := by
    dsimp only [planarRigidBodyRiemannianBundle, planarRigidBodyMetric]
    rw [ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric]
    exact congrArg RiemannianBundle.mk TauCeti.Manifold.riemannianBundleProd_g.symm
  rw [planarTangentVec_const_eq_prodVectorField]
  have hωp : (let _ : PlanarBundle := TauCeti.Manifold.instRiemannianBundleProd
      IsContMDiffRiemannianBundle planarRigidBodyModel ω PlanarRigidBodyModelVec
        PlanarTangent) := by
    have h := instPlanarBundleOmega m J hm hJ; dsimp only at h; exact hrb ▸ h
  refine leviCivitaConnection_planar_apply_congr hrb (instPlanarBundleOmega m J hm hJ) hωp
    (prodVectorField X₁ X₂) q v ?_
  let _ : PlanarBundle := TauCeti.Manifold.instRiemannianBundleProd; let _ := hωp
  apply (tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 1) q).injective
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (I := 𝓡 2) (M := EuclideanSpace ℝ (Fin 2)) (J := 𝓡 1) (N := Circle) hX₁ hX₂ v,
    map_zero, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · have h1 := ContMDiffRiemannianMetric.leviCivitaConnection_rescale_const_apply
      (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))) (by simp) hm hX₁
    refine (DFunLike.congr_fun h1 (tangentSpaceProdEquiv q v).1).trans ?_
    dsimp only [X₁]; exact DFunLike.congr_fun (leviCivitaConnection_const_model_space
      (a • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        b • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) q.1) (tangentSpaceProdEquiv q v).1
  · have h2 := ContMDiffRiemannianMetric.leviCivitaConnection_rescale_const_apply
      circleRoundContMDiffMetric (by simp) hJ hX₂
    let _ : RiemannianBundle CircleTangent := circleRoundBundle
    let _ : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1)) CircleTangent :=
      Bundle.instIsContMDiffRiemannianBundle circleRoundContMDiffMetric
    let _ : IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1)) CircleTangent :=
      IsContMDiffRiemannianBundle.of_le (by norm_num : (1 : ℕ∞ω) ≤ ω)
    refine (DFunLike.congr_fun h2 (tangentSpaceProdEquiv q v).2).trans ?_
    have hleib := (leviCivitaConnection (𝓡 1) Circle).isCovariantDerivativeOnUniv.leibniz
      ((contMDiff_circleUnitTangent q.2).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := c))
    have h0 := DFunLike.congr_fun hleib (tangentSpaceProdEquiv q v).2
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
      zero_apply, zero_smul, add_zero] at h0
    change leviCivitaConnection (𝓡 1) Circle X₂ q.2 (tangentSpaceProdEquiv q v).2 =
      c • leviCivitaConnection (𝓡 1) Circle circleUnitTangent q.2
        (tangentSpaceProdEquiv q v).2 at h0
    rw [h0, leviCivitaConnection_circleUnitTangent_eq_zero, smul_zero]; rfl
/-- The coordinate frame fields `∂_x`, `∂_y`, and `∂_θ` are parallel for the Levi-Civita
connection of `g_{m,J}` (`samplepaper.tex:349`). -/
theorem leviCivitaConnection_partialX_eq_zero (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (q : PlanarRigidBodyConfig) (v : TangentSpace planarRigidBodyModel q) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig partialX q v = 0 :=
  leviCivitaConnection_planarTangentVec_const_eq_zero m J hm hJ 1 0 0 q v
theorem leviCivitaConnection_partialY_eq_zero (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (q : PlanarRigidBodyConfig) (v : TangentSpace planarRigidBodyModel q) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig partialY q v = 0 :=
  leviCivitaConnection_planarTangentVec_const_eq_zero m J hm hJ 0 1 0 q v
theorem leviCivitaConnection_partialTheta_eq_zero (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (q : PlanarRigidBodyConfig) (v : TangentSpace planarRigidBodyModel q) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig partialTheta q v = 0 :=
  leviCivitaConnection_planarTangentVec_const_eq_zero m J hm hJ 0 0 1 q v
attribute [local irreducible] planarRigidBodyMetric
/-- Parametrized curve `c(t) = (x(t) e_x + y(t) e_y, Circle.exp (θ(t)))` in
`PlanarRigidBodyConfig`. -/
@[expose] def planarCurve (x y θ : ℝ → ℝ) (t : ℝ) : PlanarRigidBodyConfig :=
  (x t • EuclideanSpace.single 0 1 + y t • EuclideanSpace.single 1 1, Circle.exp (θ t))
@[simp] theorem planarCurve_fst_zero (x y θ : ℝ → ℝ) (t : ℝ) :
    (planarCurve x y θ t).1 0 = x t := by simp [planarCurve]
@[simp] theorem planarCurve_fst_one (x y θ : ℝ → ℝ) (t : ℝ) :
    (planarCurve x y θ t).1 1 = y t := by simp [planarCurve]
@[simp] theorem planarCurve_snd (x y θ : ℝ → ℝ) (t : ℝ) :
    (planarCurve x y θ t).2 = Circle.exp (θ t) := by rfl
/-- Regularity of `planarCurve x y θ` from coordinate `ContDiffAt` hypotheses. -/
theorem contMDiffAt_planarCurve {n : ℕ∞ω} {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ n x t) (hy : ContDiffAt ℝ n y t) (hθ : ContDiffAt ℝ n θ t) :
    ContMDiffAt 𝓘(ℝ, ℝ) planarRigidBodyModel n (planarCurve x y θ) t :=
  ((hx.smul contDiffAt_const).add (hy.smul contDiffAt_const)).contMDiffAt.prodMk
    ((contMDiff_circleExp (m := n) (θ t)).comp t hθ.contMDiffAt)
private theorem curveVelocity_circle_exp {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    curveVelocity (𝓡 1) (fun r ↦ Circle.exp (θ r)) t =
      deriv θ t • circleUnitTangent (Circle.exp (θ t)) := by
  let _ : RiemannianBundle CircleTangent := circleRoundBundle; let z := Circle.exp (θ t)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun r ↦ Circle.exp (θ r)) t :=
    ((contMDiff_circleExp (m := 1) (θ t)).mdifferentiableAt one_ne_zero).comp t
      hθ.mdifferentiableAt
  have hfn : (fun r : ℝ ↦ (Circle.exp (θ r) : ℂ)) =
      (fun w : ℂ ↦ Complex.exp w) ∘ (fun r : ℝ ↦ (θ r : ℂ) * Complex.I) := by
    ext r; simp [Circle.coe_exp]
  have hderiv : HasDerivAt (fun r : ℝ ↦ (Circle.exp (θ r) : ℂ))
      ((deriv θ t) • (Complex.I * (z : ℂ))) t := by
    rw [hfn]
    simpa [z, Circle.coe_exp, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using
      (Complex.hasDerivAt_exp ((θ t : ℂ) * Complex.I)).comp t
        (hθ.hasDerivAt.ofReal_comp.mul_const Complex.I)
  have h1 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle ↦ (q : ℂ)) z
      (curveVelocity (𝓡 1) (fun r ↦ Circle.exp (θ r)) t) =
      deriv θ t • (Complex.I * (z : ℂ)) := by
    rw [← mvfderiv_apply_eq_mfderiv_apply]
    exact (hasDerivAt_comp_curve ((contMDiff_coe_sphere (E := ℂ) (n := 1)).mdifferentiableAt
      one_ne_zero) (hasMFDerivAt_curveVelocity hmd)).unique hderiv
  have hv := eq_smul_circleUnitTangent z (curveVelocity (𝓡 1) (fun r ↦ Circle.exp (θ r)) t)
  have h2 := congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun q : Circle ↦ (q : ℂ)) z) hv
  rw [map_smul, mfderiv_coe_circleUnitTangent, h1] at h2
  have hne : Complex.I * (z : ℂ) ≠ 0 := by
    intro h0; have hn := norm_mul_I_circle z; rw [h0, norm_zero] at hn; norm_num at hn
  have hc : inner ℝ (circleUnitTangent z) (curveVelocity (𝓡 1) (fun r ↦ Circle.exp (θ r)) t) =
      deriv θ t := (smul_left_injective ℝ hne h2).symm; rw [hv, hc]
/-- Velocity of `c(t) = (x(t) e_x + y(t) e_y, Circle.exp (θ(t)))` in coordinates
`(∂_x, ∂_y, ∂_θ)`. -/
theorem curveVelocity_planarCurve {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 1 x t) (hy : ContDiffAt ℝ 1 y t) (hθ : ContDiffAt ℝ 1 θ t) :
    curveVelocity planarRigidBodyModel (planarCurve x y θ) t =
      planarTangentVec (planarCurve x y θ t) (deriv x t) (deriv y t) (deriv θ t) := by
  have hx1 := hx.differentiableAt one_ne_zero; have hy1 := hy.differentiableAt one_ne_zero
  have hθ1 := hθ.differentiableAt one_ne_zero
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) planarRigidBodyModel (planarCurve x y θ) t :=
    (contMDiffAt_planarCurve hx hy hθ).mdifferentiableAt one_ne_zero
  apply (tangentSpaceProdEquiv (planarCurve x y θ t)).injective
  dsimp only [planarTangentVec]; rw [ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · have hfst := hasDerivAt_comp_curve
      (mdifferentiableAt_fst (I := 𝓡 2) (I' := 𝓡 1)) (hasMFDerivAt_curveVelocity hc)
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_fst] at hfst
    have hfst' : HasDerivAt (Prod.fst ∘ planarCurve x y θ)
        (tangentSpaceProdEquiv (planarCurve x y θ t)
          (curveVelocity planarRigidBodyModel (planarCurve x y θ) t)).1 t := by
      rw [tangentSpaceProdEquiv_apply]; exact hfst
    apply (NormedSpace.fromTangentSpace (planarCurve x y θ t).1).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hfst'.unique ((hx1.hasDerivAt.smul_const _).add (hy1.hasDerivAt.smul_const _))
  · have hsnd := (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓡 1)
      (x := planarCurve x y θ t)).comp t (hasMFDerivAt_curveVelocity hc)
    have h1 : (tangentSpaceProdEquiv (planarCurve x y θ t)
        (curveVelocity planarRigidBodyModel (planarCurve x y θ) t)).2 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Prod.snd ∘ planarCurve x y θ) t 1 := by
      have hs : ((1 : ℝ) • curveVelocity ((𝓡 2).prod (𝓡 1)) (planarCurve x y θ) t).2 =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Prod.snd ∘ planarCurve x y θ) t 1 :=
        (DFunLike.congr_fun hsnd.mfderiv 1).symm
      rw [one_smul] at hs; dsimp only [planarRigidBodyModel]; rw [tangentSpaceProdEquiv_apply]
      exact hs
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r ↦ Circle.exp (θ r)) t 1 =
        deriv θ t • circleUnitTangent (Circle.exp (θ t)) := by
      have hmd_c : MDiffAt (fun r ↦ Circle.exp (θ r)) t :=
        ((contMDiff_circleExp (m := 1) (θ t)).mdifferentiableAt one_ne_zero).comp t
          hθ1.mdifferentiableAt
      have hcv : (1 : ℝ) • curveVelocity (𝓡 1) (fun r ↦ Circle.exp (θ r)) t =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r ↦ Circle.exp (θ r)) t 1 :=
        (DFunLike.congr_fun (hasMFDerivAt_curveVelocity hmd_c).mfderiv 1).symm
      rw [one_smul] at hcv; exact hcv.symm.trans (curveVelocity_circle_exp hθ1)
    exact h1.trans h2
/-- Neighborhood `ContDiffAt` propagation for triples `(x, y, θ)`. -/
theorem eventually_contDiffAt_triple {m : ℕ} {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) x t) (hy : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) y t)
    (hθ : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) θ t) : ∀ᶠ r in 𝓝 t,
      ContDiffAt ℝ (m : ℕ∞ω) x r ∧ ContDiffAt ℝ (m : ℕ∞ω) y r ∧ ContDiffAt ℝ (m : ℕ∞ω) θ r := by
  obtain ⟨U₁, hU₁, hxU⟩ := hx.contDiffOn (m := m) (by exact_mod_cast Nat.le_succ m) (by simp)
  obtain ⟨U₂, hU₂, hyU⟩ := hy.contDiffOn (m := m) (by exact_mod_cast Nat.le_succ m) (by simp)
  obtain ⟨U₃, hU₃, hθU⟩ := hθ.contDiffOn (m := m) (by exact_mod_cast Nat.le_succ m) (by simp)
  obtain ⟨V₁, hV₁_sub, hV₁_open, htV₁⟩ := _root_.mem_nhds_iff.mp hU₁
  obtain ⟨V₂, hV₂_sub, hV₂_open, htV₂⟩ := _root_.mem_nhds_iff.mp hU₂
  obtain ⟨V₃, hV₃_sub, hV₃_open, htV₃⟩ := _root_.mem_nhds_iff.mp hU₃
  filter_upwards [(hV₁_open.inter (hV₂_open.inter hV₃_open)).mem_nhds ⟨htV₁, htV₂, htV₃⟩]
    with r hr
  exact ⟨hxU.contDiffAt (Filter.mem_of_superset (hV₁_open.mem_nhds hr.1) hV₁_sub),
    hyU.contDiffAt (Filter.mem_of_superset (hV₂_open.mem_nhds hr.2.1) hV₂_sub),
    hθU.contDiffAt (Filter.mem_of_superset (hV₃_open.mem_nhds hr.2.2) hV₃_sub)⟩
/-- Covariant derivative along a curve of a section written in coordinates `(∂_x, ∂_y, ∂_θ)`. -/
theorem alongCurve_planarTangentVec (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    {γ : ℝ → PlanarRigidBodyConfig} {a b d : ℝ → ℝ} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) planarRigidBodyModel 1 γ t)
    (ha : ContDiffAt ℝ 1 a t) (hb : ContDiffAt ℝ 1 b t) (hd : ContDiffAt ℝ 1 d t) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    alongCurve (leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig) γ
      (fun r ↦ planarTangentVec (γ r) (a r) (b r) (d r)) t =
      planarTangentVec (γ t) (deriv a t) (deriv b t) (deriv d t) := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
  have hγ_md := hγ.mdifferentiableAt one_ne_zero
  have hcoord (f : ℝ → ℝ) (hf : ContDiffAt ℝ 1 f t) (X : ∀ q, (fun q : PlanarRigidBodyConfig ↦
    TangentSpace planarRigidBodyModel q) q)
      (hX : ContMDiff planarRigidBodyModel planarRigidBodyModel.tangent ∞
        (fun q ↦ TotalSpace.mk' PlanarRigidBodyModelVec q (X q))) := by
    have h1 := (hf.differentiableAt one_ne_zero).smul
      (differentiableAt_sectionCoord γ (fun r ↦ X (γ r))
        (((hX (γ t)).mdifferentiableAt (by simp)).comp t hγ_md)
        (FiberBundle.mem_baseSet_trivializationAt PlanarRigidBodyModelVec
          (TangentSpace planarRigidBodyModel) (γ t)))
    rw [← sectionCoord_smul] at h1
    exact h1
  have hterm (f : ℝ → ℝ) (hf : ContDiffAt ℝ 1 f t) (X : ∀ q, (fun q : PlanarRigidBodyConfig ↦
    TangentSpace planarRigidBodyModel q) q)
      (hX : ContMDiff planarRigidBodyModel planarRigidBodyModel.tangent ∞
        (fun q ↦ TotalSpace.mk' PlanarRigidBodyModelVec q (X q)))
      (hpar : ∀ q v, cov X q v = 0) :
      alongCurve cov γ (fun r ↦ f r • X (γ r)) t = deriv f t • X (γ t) := by
    rw [alongCurve_smul cov γ (fun r ↦ X (γ r)) f (hf.differentiableAt one_ne_zero)
        (differentiableAt_sectionCoord γ _ (((hX (γ t)).mdifferentiableAt (by simp)).comp t hγ_md)
          (FiberBundle.mem_baseSet_trivializationAt PlanarRigidBodyModelVec
            (TangentSpace planarRigidBodyModel) (γ t))),
      alongCurve_pullback cov γ X (hasMFDerivAt_curveVelocity hγ_md)
        ((hX (γ t)).mdifferentiableAt (by simp)), hpar, smul_zero, add_zero]
  have hsum_coord := by
    have h1 := (hcoord a ha partialX contMDiff_partialX).add
      (hcoord b hb partialY contMDiff_partialY)
    rw [← sectionCoord_add] at h1
    exact h1
  calc cov.alongCurve γ (fun r ↦ planarTangentVec (γ r) (a r) (b r) (d r)) t
      = cov.alongCurve γ
          (fun r ↦ (a r • partialX (γ r) + b r • partialY (γ r)) + d r • partialTheta (γ r)) t :=
          congrArg (fun V ↦ cov.alongCurve γ V t)
            (funext fun r ↦ planarTangentVec_eq_linComb (γ r) (a r) (b r) (d r))
    _ = cov.alongCurve γ (fun r ↦ a r • partialX (γ r) + b r • partialY (γ r)) t +
          cov.alongCurve γ (fun r ↦ d r • partialTheta (γ r)) t :=
          alongCurve_add cov γ _ _ hsum_coord (hcoord d hd partialTheta contMDiff_partialTheta)
    _ = (cov.alongCurve γ (fun r ↦ a r • partialX (γ r)) t +
          cov.alongCurve γ (fun r ↦ b r • partialY (γ r)) t) +
          cov.alongCurve γ (fun r ↦ d r • partialTheta (γ r)) t :=
          congrArg (· + _) (alongCurve_add cov γ _ _ (hcoord a ha partialX contMDiff_partialX)
            (hcoord b hb partialY contMDiff_partialY))
    _ = (deriv a t • partialX (γ t) + deriv b t • partialY (γ t)) +
          deriv d t • partialTheta (γ t) := by
          rw [hterm a ha partialX contMDiff_partialX
              (leviCivitaConnection_partialX_eq_zero m J hm hJ),
            hterm b hb partialY contMDiff_partialY
              (leviCivitaConnection_partialY_eq_zero m J hm hJ),
            hterm d hd partialTheta contMDiff_partialTheta
              (leviCivitaConnection_partialTheta_eq_zero m J hm hJ)]
    _ = planarTangentVec (γ t) (deriv a t) (deriv b t) (deriv d t) :=
          (planarTangentVec_eq_linComb (γ t) (deriv a t) (deriv b t) (deriv d t)).symm
/-- Regularity of iterated derivatives `deriv^[k] f`. -/
theorem contDiffAt_iteratedDeriv {n k : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ ((n + k : ℕ) : ℕ∞ω) f t) : ContDiffAt ℝ (n : ℕ∞ω) (deriv^[k] f) t := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hk : ContDiffAt ℝ (((n + 1) + k : ℕ) : ℕ∞ω) f t := by
      have heq : (n + 1) + k = n + (k + 1) := by omega
      rwa [heq]
    have hsucc : ContDiffAt ℝ ((n : ℕ∞ω) + 1) (deriv^[k] f) t := by exact_mod_cast ih hk
    exact (hsucc.fderiv_right le_rfl).clm_apply contDiffAt_const
/-- Covariant acceleration of `c(t)` in `(SE(2), g_{m,J})` has components
`(ẍ(t), ÿ(t), θ̈(t))`. -/
theorem acceleration_planarCurve (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hθ : ContDiffAt ℝ 2 θ t) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    acceleration (leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig)
      (planarCurve x y θ) t =
      planarTangentVec (planarCurve x y θ t) (deriv^[2] x t) (deriv^[2] y t) (deriv^[2] θ t) := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
  have hev : curveVelocity planarRigidBodyModel (planarCurve x y θ) =ᶠ[𝓝 t]
      fun r ↦ planarTangentVec (planarCurve x y θ r) (deriv x r) (deriv y r) (deriv θ r) :=
    (eventually_contDiffAt_triple (m := 1) hx hy hθ).mono fun _ hr ↦
      curveVelocity_planarCurve hr.1 hr.2.1 hr.2.2
  have hac := alongCurve_planarTangentVec m J hm hJ
    ((contMDiffAt_planarCurve hx hy hθ).of_le (by norm_num))
    (contDiffAt_iteratedDeriv (n := 1) (k := 1) hx)
    (contDiffAt_iteratedDeriv (n := 1) (k := 1) hy)
    (contDiffAt_iteratedDeriv (n := 1) (k := 1) hθ)
  dsimp only at hac; simp only [Function.iterate_one] at hac
  rw [acceleration_def, alongCurve_congr cov (planarCurve x y θ) _ hev, hac]; rfl
/-- Third covariant derivative `D³c/dt³` of `c(t)` has components `(x^{(3)}, y^{(3)}, θ^{(3)})`. -/
theorem alongCurve_acceleration_planarCurve (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hy : ContDiffAt ℝ 3 y t) (hθ : ContDiffAt ℝ 3 θ t) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    alongCurve (leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig)
      (planarCurve x y θ)
      (acceleration (leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig)
        (planarCurve x y θ)) t =
      planarTangentVec (planarCurve x y θ t) (deriv^[3] x t) (deriv^[3] y t) (deriv^[3] θ t) := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
  have hev : acceleration cov (planarCurve x y θ) =ᶠ[𝓝 t]
      fun r ↦ planarTangentVec (planarCurve x y θ r)
        (deriv^[2] x r) (deriv^[2] y r) (deriv^[2] θ r) :=
    (eventually_contDiffAt_triple (m := 2) hx hy hθ).mono fun _ hr ↦ by
      have h := acceleration_planarCurve m J hm hJ hr.1 hr.2.1 hr.2.2; dsimp only at h; exact h
  have hac := alongCurve_planarTangentVec m J hm hJ
    ((contMDiffAt_planarCurve hx hy hθ).of_le (by norm_num))
    (contDiffAt_iteratedDeriv (n := 1) (k := 2) hx)
    (contDiffAt_iteratedDeriv (n := 1) (k := 2) hy)
    (contDiffAt_iteratedDeriv (n := 1) (k := 2) hθ)
  dsimp only at hac; rw [alongCurve_congr cov (planarCurve x y θ) _ hev, hac]; rfl
/-- Fourth covariant derivative plus curvature term `D⁴c/dt⁴ + R(D²c/dt², \dot{c})\dot{c}` along
`c(t)` has components `(x^{(4)}(t), y^{(4)}(t), θ^{(4)}(t))` (`samplepaper.tex:349`). -/
theorem bitension_planarCurve (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hy : ContDiffAt ℝ 4 y t) (hθ : ContDiffAt ℝ 4 θ t) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
    alongCurve cov (planarCurve x y θ)
        (alongCurve cov (planarCurve x y θ) (acceleration cov (planarCurve x y θ))) t +
      cov.curvatureTensor (planarCurve x y θ t) (acceleration cov (planarCurve x y θ) t)
        (curveVelocity planarRigidBodyModel (planarCurve x y θ) t)
        (curveVelocity planarRigidBodyModel (planarCurve x y θ) t) =
      planarTangentVec (planarCurve x y θ t) (deriv^[4] x t) (deriv^[4] y t) (deriv^[4] θ t) := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
  have hcurv := curvatureTensor_planarRigidBody_eq_zero m J hm hJ (planarCurve x y θ t)
  dsimp only at hcurv
  have hev : alongCurve cov (planarCurve x y θ) (acceleration cov (planarCurve x y θ)) =ᶠ[𝓝 t]
      fun r ↦ planarTangentVec (planarCurve x y θ r)
        (deriv^[3] x r) (deriv^[3] y r) (deriv^[3] θ r) :=
    (eventually_contDiffAt_triple (m := 3) hx hy hθ).mono fun _ hr ↦ by
      have h := alongCurve_acceleration_planarCurve m J hm hJ hr.1 hr.2.1 hr.2.2
      dsimp only at h; exact h
  have hac := alongCurve_planarTangentVec m J hm hJ
    ((contMDiffAt_planarCurve hx hy hθ).of_le (by norm_num))
    (contDiffAt_iteratedDeriv (n := 1) (k := 3) hx)
    (contDiffAt_iteratedDeriv (n := 1) (k := 3) hy)
    (contDiffAt_iteratedDeriv (n := 1) (k := 3) hθ)
  dsimp only at hac; rw [hcurv]; simp only [LinearMap.zero_apply, add_zero]
  rw [alongCurve_congr cov (planarCurve x y θ) _ hev, hac]; rfl
end FlatnessAndCurves
end Papers.arxiv_2202_11600
