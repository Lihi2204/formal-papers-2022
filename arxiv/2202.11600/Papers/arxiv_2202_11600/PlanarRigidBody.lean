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
public import Papers.arxiv_2202_11600.AccelerationConstraints
public import Papers.arxiv_2202_11600.PlanarRigidBodyMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!
# Planar Rigid Body Example 1 (Section 3)

Formalizes Example 1 of A. Anahory Simoes and L. Colombo,
*Variational problems on Riemannian manifolds with constrained accelerations* (`arXiv:2202.11600v2`,
`samplepaper.tex` lines 346–376) on `(SE(2), g_{m,J})` (`PlanarRigidBodyMetric.lean`) under
standard Lean axioms (see `Papers.arxiv_2202_11600.PlanarObstacleAvoidance` for Example 2):

- **Constraint & orthonormal control system**: `μ = sin θ dx - cos θ dy`, `g_{m,J}` orthonormal
  frame `planarOrthonormalFrame` (`isOrthonormalDistributionFrame_planarConstraint`), rescaled
  bienergy identity `(1/2)(u_r² / m + u_θ² / J)` matching `(1/2)(u_r² + u_θ²)` iff `m = J = 1`,
  and counterexample `example1_unscaled_control_cost_counterexample` (`m = 2, J = 1`).
- **Geometric objects & Theorem 1 specialization**: `X`, `∇_{D²c/dt²} X`, `S`, and normal extremal
  ODEs specializing `normalExtremal_acceleration_el` and
  `isAccelerationConstraintNormalExtremal_iff` (`normalExtremal_planarExample1_el_of_mem_Ioo`,
  `normalExtremal_planarExample1_el`, `isAccelerationConstraintNormalExtremal_planarExample1_iff`).
-/
public section
open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
  TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology
noncomputable section
namespace Papers.arxiv_2202_11600
private theorem mvfderiv_const_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (c : ℝ) (hf : MDiffAt f x) :
    mvfderiv I (fun p ↦ c • f p) x = c • mvfderiv I f x := by
  ext v; change mvfderiv I ((c • ContinuousLinearMap.id ℝ ℝ) ∘ f) x v = _
  rw [(c • ContinuousLinearMap.id ℝ ℝ).mvfderiv_comp_apply hf]; rfl
/-! ### Example 1 (`samplepaper.tex:346-376`): Underactuated Planar Rigid Body -/
section Example1
/-- The smooth `x`-coordinate function on `PlanarRigidBodyConfig`. -/
def planarCoordX : C^∞⟮planarRigidBodyModel, PlanarRigidBodyConfig; ℝ⟯ :=
  ⟨fun q ↦ q.1 0, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff.comp contMDiff_fst⟩
/-- The smooth `y`-coordinate function on `PlanarRigidBodyConfig`. -/
def planarCoordY : C^∞⟮planarRigidBodyModel, PlanarRigidBodyConfig; ℝ⟯ :=
  ⟨fun q ↦ q.1 1, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contMDiff.comp contMDiff_fst⟩
/-- The smooth function `sin θ` on `PlanarRigidBodyConfig` (`(q.2 : ℂ).im`). -/
def planarSinTheta : C^∞⟮planarRigidBodyModel, PlanarRigidBodyConfig; ℝ⟯ :=
  ⟨fun q ↦ (q.2 : ℂ).im, Complex.imCLM.contDiff.contMDiff.comp
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)⟩
/-- The smooth function `cos θ` on `PlanarRigidBodyConfig` (`(q.2 : ℂ).re`). -/
def planarCosTheta : C^∞⟮planarRigidBodyModel, PlanarRigidBodyConfig; ℝ⟯ :=
  ⟨fun q ↦ (q.2 : ℂ).re, Complex.reCLM.contDiff.contMDiff.comp
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)⟩
/-- The coordinate one-form `dx` on `PlanarRigidBodyConfig`. -/
def coordFormX : TauCeti.SmoothForm planarRigidBodyModel PlanarRigidBodyConfig ℝ 1 :=
  TauCeti.mextDerivₗ planarRigidBodyModel 0 (TauCeti.SmoothForm.ofFunction planarCoordX)
/-- The coordinate one-form `dy` on `PlanarRigidBodyConfig`. -/
def coordFormY : TauCeti.SmoothForm planarRigidBodyModel PlanarRigidBodyConfig ℝ 1 :=
  TauCeti.mextDerivₗ planarRigidBodyModel 0 (TauCeti.SmoothForm.ofFunction planarCoordY)
/-- The nonholonomic acceleration constraint one-form `μ = sin θ dx - cos θ dy` on
`PlanarRigidBodyConfig` (`samplepaper.tex:358`). -/
def planarConstraintForm : TauCeti.SmoothForm planarRigidBodyModel PlanarRigidBodyConfig ℝ 1 :=
  TauCeti.SmoothForm.funSMulₗ planarSinTheta coordFormX -
    TauCeti.SmoothForm.funSMulₗ planarCosTheta coordFormY
/-- Single-constraint family `Fin 1 → SmoothForm ... 1` for the planar rigid body. -/
def planarConstraintFamily :
    Fin 1 → TauCeti.SmoothForm planarRigidBodyModel PlanarRigidBodyConfig ℝ 1 :=
  fun _ ↦ planarConstraintForm
@[simp] theorem planarConstraintFamily_apply (a : Fin 1) :
    planarConstraintFamily a = planarConstraintForm := by rfl
/-- Directional derivative of the planar coordinate projection `p ↦ p.1 i` (`i : Fin 2`). -/
theorem mvfderiv_planarCoord (i : Fin 2) (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    mvfderiv planarRigidBodyModel (fun p : PlanarRigidBodyConfig ↦ p.1 i) q
      (planarTangentVec q u_x u_y u_θ) = (u_x • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        u_y • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) i := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  change mvfderiv planarRigidBodyModel (L ∘ Prod.fst) q (planarTangentVec q u_x u_y u_θ) = _
  rw [ContinuousLinearMap.mvfderiv_comp_apply (𝕜 := ℝ) L
      (mdifferentiableAt_fst (I := 𝓡 2) (I' := 𝓡 1)),
    mvfderiv_apply_eq_mfderiv_apply, mfderiv_fst]
  have h1 : ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) q.1) (TangentSpace (𝓡 1) q.2)
      (planarTangentVec q u_x u_y u_θ) =
      (tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 1) q (planarTangentVec q u_x u_y u_θ)).1 :=
    (congrArg Prod.fst (tangentSpaceProdEquiv_apply (I := 𝓡 2) (J := 𝓡 1) q
      (planarTangentVec q u_x u_y u_θ))).symm
  refine (congrArg L h1).trans ?_
  rw [tangentSpaceProdEquiv_planarTangentVec]
  change (EuclideanSpace.proj (𝕜 := ℝ) i)
    (u_x • EuclideanSpace.single 0 1 + u_y • EuclideanSpace.single 1 1) = _; simp
private theorem coordFormX_apply_planarTangentVec (q : PlanarRigidBodyConfig)
    (u_x u_y u_θ : ℝ) : coordFormX.1 q ![planarTangentVec q u_x u_y u_θ] = u_x := by
  dsimp only [coordFormX]; rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction,
    TauCeti.mextDeriv_ofFunction_apply]
  change mvfderiv planarRigidBodyModel (fun p : PlanarRigidBodyConfig ↦ p.1 0) q _ = u_x
  rw [mvfderiv_planarCoord]; simp
private theorem coordFormY_apply_planarTangentVec (q : PlanarRigidBodyConfig)
    (u_x u_y u_θ : ℝ) : coordFormY.1 q ![planarTangentVec q u_x u_y u_θ] = u_y := by
  dsimp only [coordFormY]; rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction,
    TauCeti.mextDeriv_ofFunction_apply]
  change mvfderiv planarRigidBodyModel (fun p : PlanarRigidBodyConfig ↦ p.1 1) q _ = u_y
  rw [mvfderiv_planarCoord]; simp
/-- Evaluation of `μ = sin θ dx - cos θ dy` on `(u_x, u_y, u_θ)` at `q`. -/
@[simp] theorem planarConstraintForm_apply_planarTangentVec (q : PlanarRigidBodyConfig)
    (u_x u_y u_θ : ℝ) : planarConstraintForm.1 q ![planarTangentVec q u_x u_y u_θ] =
      (q.2 : ℂ).im * u_x - (q.2 : ℂ).re * u_y := by
  change (TauCeti.SmoothForm.funSMulₗ planarSinTheta coordFormX).1 q
      ![planarTangentVec q u_x u_y u_θ] -
    (TauCeti.SmoothForm.funSMulₗ planarCosTheta coordFormY).1 q
      ![planarTangentVec q u_x u_y u_θ] = _
  rw [TauCeti.SmoothForm.coe_funSMulₗ, TauCeti.SmoothForm.coe_funSMulₗ]
  change planarSinTheta q * coordFormX.1 q ![planarTangentVec q u_x u_y u_θ] -
    planarCosTheta q * coordFormY.1 q ![planarTangentVec q u_x u_y u_θ] = _
  rw [coordFormX_apply_planarTangentVec, coordFormY_apply_planarTangentVec]; rfl
/-- Evaluation of `μ = sin θ dx - cos θ dy` at `(xy, Circle.exp θ)`. -/
theorem planarConstraintForm_apply_planarTangentVec_exp (xy : EuclideanSpace ℝ (Fin 2))
    (θ u_x u_y u_θ : ℝ) : planarConstraintForm.1 (xy, Circle.exp θ)
        ![planarTangentVec (xy, Circle.exp θ) u_x u_y u_θ] =
      Real.sin θ * u_x - Real.cos θ * u_y := by
  rw [planarConstraintForm_apply_planarTangentVec (xy, Circle.exp θ), Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
/-- Acceleration constraint pairing along `c(t)` (`samplepaper.tex:358`):
`⟪μ(c(t)), D²c/dt²⟫ = sin θ(t) ẍ(t) - cos θ(t) ÿ(t)`. -/
theorem planarConstraintForm_acceleration_planarCurve (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hθ : ContDiffAt ℝ 2 θ t) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    planarConstraintForm.1 (planarCurve x y θ t)
        ![acceleration (leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig)
          (planarCurve x y θ) t] =
      Real.sin (θ t) * deriv^[2] x t - Real.cos (θ t) * deriv^[2] y t := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  have hacc := acceleration_planarCurve m J hm hJ hx hy hθ; dsimp only at hacc
  rw [hacc]; exact planarConstraintForm_apply_planarTangentVec_exp _ (θ t) _ _ _
/-- Control system implication (`samplepaper.tex:351-361`): `m ẍ = cos θ u_r`,
`m ÿ = sin θ u_r`, `J θ̈ = u_θ` imply `sin θ ẍ - cos θ ÿ = 0` and
`(1/2)(u_r² + u_θ²) = (1/2)(m²(ẍ² + ÿ²) + J² θ̈²)`. -/
theorem underactuatedControl_implies_constraint_and_cost
    {m J θ xdd ydd θdd ur uθ : ℝ} (hm : 0 < m)
    (hx : m * xdd = Real.cos θ * ur) (hy : m * ydd = Real.sin θ * ur) (hθ : J * θdd = uθ) :
    (Real.sin θ * xdd - Real.cos θ * ydd = 0) ∧ (1 / 2 : ℝ) * (ur ^ 2 + uθ ^ 2) =
        (1 / 2 : ℝ) * (m ^ 2 * (xdd ^ 2 + ydd ^ 2) + J ^ 2 * θdd ^ 2) := by
  have htrig := Real.sin_sq_add_cos_sq θ; refine ⟨(mul_eq_zero.mp (by
    calc m * (Real.sin θ * xdd - Real.cos θ * ydd)
        = Real.sin θ * (m * xdd) - Real.cos θ * (m * ydd) := by ring
      _ = 0 := by rw [hx, hy]; ring)).resolve_left hm.ne', ?_⟩
  calc (1 / 2 : ℝ) * (ur ^ 2 + uθ ^ 2)
      = (1 / 2 : ℝ) * ((Real.cos θ * ur) ^ 2 + (Real.sin θ * ur) ^ 2 + uθ ^ 2) := by
          linear_combination (1 / 2 : ℝ) * ur ^ 2 * htrig.symm
    _ = (1 / 2 : ℝ) * (m ^ 2 * (xdd ^ 2 + ydd ^ 2) + J ^ 2 * θdd ^ 2) := by
          rw [← hx, ← hy, ← hθ]; ring
/-- Converse control recovery (`samplepaper.tex:351-361`): whenever `sin θ ẍ - cos θ ÿ = 0`,
setting `u_r = m (cos θ ẍ + sin θ ÿ)` and `u_θ = J θ̈` recovers the underactuated dynamics
with identical quadratic control cost. -/
theorem exists_underactuatedControl_of_constraint
    {m J θ xdd ydd θdd : ℝ} (hcon : Real.sin θ * xdd - Real.cos θ * ydd = 0) :
    let ur := m * (Real.cos θ * xdd + Real.sin θ * ydd)
    let uθ := J * θdd
    m * xdd = Real.cos θ * ur ∧ m * ydd = Real.sin θ * ur ∧ J * θdd = uθ ∧
      (1 / 2 : ℝ) * (ur ^ 2 + uθ ^ 2) =
        (1 / 2 : ℝ) * (m ^ 2 * (xdd ^ 2 + ydd ^ 2) + J ^ 2 * θdd ^ 2) := by
  have htrig := Real.sin_sq_add_cos_sq θ
  refine ⟨by linear_combination m * xdd * htrig.symm + m * Real.sin θ * hcon,
    by linear_combination m * ydd * htrig.symm - m * Real.cos θ * hcon, rfl, ?_⟩
  linear_combination -(1 / 2 : ℝ) * m ^ 2 * (xdd ^ 2 + ydd ^ 2) * htrig.symm -
    (1 / 2 : ℝ) * m ^ 2 * (Real.sin θ * xdd - Real.cos θ * ydd) * hcon
/-- Riemannian acceleration kinetic energy along `c(t)` (`samplepaper.tex:360`). -/
theorem half_inner_acceleration_planarCurve (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hθ : ContDiffAt ℝ 2 θ t) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
    (1 / 2 : ℝ) * inner ℝ (acceleration cov (planarCurve x y θ) t)
        (acceleration cov (planarCurve x y θ) t) =
      (1 / 2 : ℝ) * (m * (deriv^[2] x t ^ 2 + deriv^[2] y t ^ 2) + J * deriv^[2] θ t ^ 2) := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  have hacc := acceleration_planarCurve m J hm hJ hx hy hθ; dsimp only at hacc
  rw [hacc, inner_planarTangentVec]; ring
/-- Exact bienergy integrand for the underactuated planar rigid body control system
(`samplepaper.tex:351-361` repaired): `(1/2)(u_r² / m + u_θ² / J) = (1/2) ‖D²c/dt²‖²_{g_{m,J}}`. -/
theorem underactuatedControl_scaled_cost_eq_half_inner_acceleration (m J : ℝ) (hm : 0 < m)
    (hJ : 0 < J) {x y θ : ℝ → ℝ} {t ur uθ : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hθ : ContDiffAt ℝ 2 θ t)
    (hux : m * deriv^[2] x t = Real.cos (θ t) * ur)
    (huy : m * deriv^[2] y t = Real.sin (θ t) * ur) (huθ : J * deriv^[2] θ t = uθ) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
    (1 / 2 : ℝ) * (ur ^ 2 / m + uθ ^ 2 / J) = (1 / 2 : ℝ) *
      inner ℝ (acceleration cov (planarCurve x y θ) t)
        (acceleration cov (planarCurve x y θ) t) := by
  dsimp only; let _ := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  rw [half_inner_acceleration_planarCurve m J hm hJ hx hy hθ]
  have hur : ur ^ 2 = m ^ 2 * (deriv^[2] x t ^ 2 + deriv^[2] y t ^ 2) := by
    calc ur ^ 2 = (Real.cos (θ t) * ur) ^ 2 + (Real.sin (θ t) * ur) ^ 2 := by
          linear_combination ur ^ 2 * (Real.sin_sq_add_cos_sq (θ t)).symm
      _ = m ^ 2 * (deriv^[2] x t ^ 2 + deriv^[2] y t ^ 2) := by rw [← hux, ← huy]; ring
  rw [hur, ← huθ]; field_simp [hm.ne', hJ.ne']
/-- Unscaled control cost `(1/2)(u_r² + u_θ²)` matches `g_{m,J}`-bienergy when `m = J = 1`. -/
theorem underactuatedControl_cost_eq_half_inner_acceleration_of_one
    {x y θ : ℝ → ℝ} {t ur uθ : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hθ : ContDiffAt ℝ 2 θ t)
    (hux : deriv^[2] x t = Real.cos (θ t) * ur)
    (huy : deriv^[2] y t = Real.sin (θ t) * ur) (huθ : deriv^[2] θ t = uθ) :
    let _ := planarRigidBodyRiemannianBundle 1 1 one_pos one_pos
    let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
    (1 / 2 : ℝ) * (ur ^ 2 + uθ ^ 2) = (1 / 2 : ℝ) *
      inner ℝ (acceleration cov (planarCurve x y θ) t)
        (acceleration cov (planarCurve x y θ) t) := by
  simpa using underactuatedControl_scaled_cost_eq_half_inner_acceleration 1 1 one_pos one_pos
    hx hy hθ (by simpa using hux) (by simpa using huy) (by simpa using huθ)
/-- `g_{m,J}`-orthonormal frame `{Y₁, Y₂}` spanning `D = ker(sin θ dx - cos θ dy)`
(`samplepaper.tex:351-361`): `Y₁ = (1/√m)(cos θ ∂_x + sin θ ∂_y)`, `Y₂ = (1/√J) ∂_θ`. -/
def planarOrthonormalFrame (m J : ℝ) :
    Fin 2 → ∀ q : PlanarRigidBodyConfig, TangentSpace planarRigidBodyModel q
  | 0, q => planarTangentVec q ((q.2 : ℂ).re / Real.sqrt m) ((q.2 : ℂ).im / Real.sqrt m) 0
  | 1, q => planarTangentVec q 0 0 (1 / Real.sqrt J)
/-- `{Y₁, Y₂}` (`planarOrthonormalFrame m J`) satisfies `IsOrthonormalDistributionFrame`. -/
theorem isOrthonormalDistributionFrame_planarConstraint (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    IsOrthonormalDistributionFrame planarRigidBodyModel planarConstraintFamily
      (planarOrthonormalFrame m J) := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hsq_m : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hsq_J : Real.sqrt J ^ 2 = J := Real.sq_sqrt hJ.le
  have hunit (q : PlanarRigidBodyConfig) : (q.2 : ℂ).re ^ 2 + (q.2 : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, ← sq] using Circle.normSq_coe q.2
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hsJ : Real.sqrt J ≠ 0 := (Real.sqrt_pos.mpr hJ).ne'
  refine ⟨fun i q ↦ ?_, fun q ↦ ?_, fun q v hv ↦ ?_⟩
  · rw [mem_constraintDistribution_iff]; intro _
    fin_cases i <;>
      simp only [planarOrthonormalFrame, planarConstraintFamily,
        planarConstraintForm_apply_planarTangentVec] <;> ring
  · rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp only [planarOrthonormalFrame, inner_planarTangentVec]
    · simp only [↓reduceIte]; field_simp [hm.ne', hsm]; linear_combination m * hunit q - hsq_m
    · simp
    · simp
    · simp only [↓reduceIte]; field_simp [hJ.ne', hsJ]; linear_combination -hsq_J
  · have hv0 : (q.2 : ℂ).im * tangentX q v - (q.2 : ℂ).re * tangentY q v = 0 := by
      rw [mem_constraintDistribution_iff] at hv
      have hmem := hv 0
      change planarConstraintForm.1 q ![v] = 0 at hmem
      rwa [eq_planarTangentVec q v, planarConstraintForm_apply_planarTangentVec] at hmem
    refine ⟨![Real.sqrt m * ((q.2 : ℂ).re * tangentX q v + (q.2 : ℂ).im * tangentY q v),
      Real.sqrt J * tangentTheta q v], ?_⟩
    rw [Fin.sum_univ_two]
    conv_lhs => rw [eq_planarTangentVec q v]
    simp only [planarOrthonormalFrame, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_planarTangentVec, planarTangentVec_add]
    congr 1
    · field_simp [hsm]; linear_combination tangentX q v * (hunit q).symm + (q.2 : ℂ).im * hv0
    · field_simp [hsm]; linear_combination tangentY q v * (hunit q).symm - (q.2 : ℂ).re * hv0
    · field_simp [hsJ]; ring
/-- **Counterexample (`samplepaper.tex:351-361`)**: for `m = 2, J = 1` along `c(t) = ((t²/2, 0), 1)`
with `u_r = 2, u_θ = 0`, `(1/2)(u_r² + u_θ²) = 2 ≠ 1 = (1/2)‖D²c/dt²‖²`. -/
theorem example1_unscaled_control_cost_counterexample :
    let hm : (0 : ℝ) < 2 := by norm_num
    let hJ : (0 : ℝ) < 1 := by norm_num
    let x : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let y : ℝ → ℝ := fun _ ↦ 0
    let θ : ℝ → ℝ := fun _ ↦ 0
    let _ := planarRigidBodyRiemannianBundle 2 1 hm hJ
    let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
    (2 * deriv^[2] x 0 = Real.cos (θ 0) * 2) ∧ (2 * deriv^[2] y 0 = Real.sin (θ 0) * 2) ∧
      (1 * deriv^[2] θ 0 = (0 : ℝ)) ∧ ((1 / 2 : ℝ) * ((2 : ℝ) ^ 2 + 0 ^ 2) = 2) ∧
      ((1 / 2 : ℝ) * inner ℝ (acceleration cov (planarCurve x y θ) 0)
        (acceleration cov (planarCurve x y θ) 0) = 1) ∧
      ((1 / 2 : ℝ) * ((2 : ℝ) ^ 2 + 0 ^ 2) ≠ (1 / 2 : ℝ) * inner ℝ
        (acceleration cov (planarCurve x y θ) 0) (acceleration cov (planarCurve x y θ) 0)) := by
  intro hm hJ x y θ; dsimp only; let _ := planarRigidBodyRiemannianBundle 2 1 hm hJ
  have hdx : deriv x = fun t ↦ t := funext fun t ↦
    (by simpa [x] using ((hasDerivAt_pow 2 t).div_const 2) : HasDerivAt x t t).deriv
  have hd2x : deriv^[2] x 0 = 1 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hdx, deriv_id'']
  have hx : ContDiffAt ℝ 2 x 0 := ((contDiffAt_id.pow 2).div_const 2 : ContDiffAt ℝ 2 x 0)
  have he := half_inner_acceleration_planarCurve 2 1 hm hJ (x := x) (y := y) (θ := θ)
    hx contDiffAt_const contDiffAt_const
  dsimp only at he; rw [he, hd2x]; simp [y, θ]; norm_num
/-- **Geometric object 1 (`samplepaper.tex:371`)**: `X = (sin θ / m) ∂_x - (cos θ / m) ∂_y`. -/
theorem metricVectorField_planarConstraint (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (q : PlanarRigidBodyConfig) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    metricVectorField planarRigidBodyModel planarConstraintFamily 0 q =
      ((q.2 : ℂ).im / m) • partialX q - ((q.2 : ℂ).re / m) • partialY q := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  apply ext_inner_right ℝ; intro v
  rw [inner_metricVectorField_left, eq_planarTangentVec q v, planarConstraintFamily,
    planarConstraintForm_apply_planarTangentVec,
    show ((q.2 : ℂ).im / m) • partialX q - ((q.2 : ℂ).re / m) • partialY q =
      planarTangentVec q ((q.2 : ℂ).im / m) (-((q.2 : ℂ).re / m)) 0 by
      rw [planarTangentVec_eq_linComb]; simp [sub_eq_add_neg, neg_smul],
    inner_planarTangentVec]; field_simp [hm.ne']; ring
theorem metricVectorField_planarConstraint_exp (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (xy : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    metricVectorField planarRigidBodyModel planarConstraintFamily 0 (xy, Circle.exp θ) =
      (Real.sin θ / m) • partialX (xy, Circle.exp θ) -
        (Real.cos θ / m) • partialY (xy, Circle.exp θ) := by
  let _ := planarRigidBodyRiemannianBundle m J hm hJ
  have hX := metricVectorField_planarConstraint m J hm hJ (xy, Circle.exp θ); dsimp only at hX
  refine hX.trans ?_
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
private theorem mvfderiv_coe_snd_planar (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    mvfderiv planarRigidBodyModel (fun p : PlanarRigidBodyConfig ↦ (p.2 : ℂ)) q
      (planarTangentVec q u_x u_y u_θ) = u_θ • (Complex.I * (q.2 : ℂ)) := by
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) q.2 :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).mdifferentiableAt one_ne_zero
  have hsnd_md : MDifferentiableAt planarRigidBodyModel (𝓡 1) Prod.snd q :=
    mdifferentiableAt_snd (I := 𝓡 2) (I' := 𝓡 1); rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv planarRigidBodyModel 𝓘(ℝ, ℂ) ((fun z : Circle ↦ (z : ℂ)) ∘ Prod.snd) q
    (planarTangentVec q u_x u_y u_θ) = _
  rw [mfderiv_comp q hcoe hsnd_md, ContinuousLinearMap.comp_apply, mfderiv_snd]
  have h2 : ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) q.1) (TangentSpace (𝓡 1) q.2)
      (planarTangentVec q u_x u_y u_θ) = u_θ • circleUnitTangent q.2 := by
    refine (congrArg Prod.snd (tangentSpaceProdEquiv_apply (I := 𝓡 2) (J := 𝓡 1) q
      (planarTangentVec q u_x u_y u_θ))).symm.trans ?_
    rw [tangentSpaceProdEquiv_planarTangentVec]
  refine (congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) q.2) h2).trans ?_
  rw [map_smul, mfderiv_coe_circleUnitTangent]; rfl
private theorem mvfderiv_planarSinTheta (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    mvfderiv planarRigidBodyModel planarSinTheta q (planarTangentVec q u_x u_y u_θ) =
      u_θ * (q.2 : ℂ).re := by
  have hmd : MDifferentiableAt planarRigidBodyModel 𝓘(ℝ, ℂ)
      (fun p : PlanarRigidBodyConfig ↦ (p.2 : ℂ)) q :=
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).mdifferentiableAt one_ne_zero).comp q
      (mdifferentiableAt_snd (I := 𝓡 2) (I' := 𝓡 1))
  change mvfderiv planarRigidBodyModel
    (Complex.imCLM ∘ fun p : PlanarRigidBodyConfig ↦ (p.2 : ℂ)) q _ = _
  rw [Complex.imCLM.mvfderiv_comp_apply hmd, mvfderiv_coe_snd_planar]; simp [mul_comm]
private theorem mvfderiv_planarCosTheta (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    mvfderiv planarRigidBodyModel planarCosTheta q (planarTangentVec q u_x u_y u_θ) =
      -(u_θ * (q.2 : ℂ).im) := by
  have hmd : MDifferentiableAt planarRigidBodyModel 𝓘(ℝ, ℂ)
      (fun p : PlanarRigidBodyConfig ↦ (p.2 : ℂ)) q :=
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).mdifferentiableAt one_ne_zero).comp q
      (mdifferentiableAt_snd (I := 𝓡 2) (I' := 𝓡 1))
  change mvfderiv planarRigidBodyModel
    (Complex.reCLM ∘ fun p : PlanarRigidBodyConfig ↦ (p.2 : ℂ)) q _ = _
  rw [Complex.reCLM.mvfderiv_comp_apply hmd, mvfderiv_coe_snd_planar]; simp [mul_comm]
/-- Directional covariant derivative `∇_v X` of the metric constraint vector field `X`
(`samplepaper.tex:373`). -/
theorem leviCivitaConnection_metricVectorField_planarConstraint (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (q : PlanarRigidBodyConfig) (u_x u_y u_θ : ℝ) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
        (metricVectorField planarRigidBodyModel planarConstraintFamily 0) q
        (planarTangentVec q u_x u_y u_θ) =
      (u_θ * (q.2 : ℂ).re / m) • partialX q + (u_θ * (q.2 : ℂ).im / m) • partialY q := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
  have heq : metricVectorField planarRigidBodyModel planarConstraintFamily 0 =
      (fun p : PlanarRigidBodyConfig ↦ planarSinTheta p / m) • partialX -
        (fun p : PlanarRigidBodyConfig ↦ planarCosTheta p / m) • partialY := funext fun p ↦ by
      have hp := metricVectorField_planarConstraint m J hm hJ p; dsimp only at hp; exact hp
  rw [heq, sub_eq_add_neg,
    show -((fun p : PlanarRigidBodyConfig ↦ planarCosTheta p / m) • partialY) =
      (fun p : PlanarRigidBodyConfig ↦ -(planarCosTheta p / m)) • partialY by
      funext p; simp [neg_smul],
    cov.isCovariantDerivativeOnUniv.add
      ((planarSinTheta.contMDiff.div_const m).mdifferentiable (by simp) _ |>.smul_section
        ((contMDiff_partialX q).mdifferentiableAt (by simp)))
      ((planarCosTheta.contMDiff.div_const m).neg.mdifferentiable (by simp) _ |>.smul_section
        ((contMDiff_partialY q).mdifferentiableAt (by simp))),
    cov.isCovariantDerivativeOnUniv.leibniz ((contMDiff_partialX q).mdifferentiableAt (by simp))
      ((planarSinTheta.contMDiff.div_const m).mdifferentiable (by simp) q),
    cov.isCovariantDerivativeOnUniv.leibniz ((contMDiff_partialY q).mdifferentiableAt (by simp))
      ((planarCosTheta.contMDiff.div_const m).neg.mdifferentiable (by simp) q)]
  have hpx0 : ∀ p v, cov partialX p v = 0 := fun p v ↦ by
    have h := leviCivitaConnection_partialX_eq_zero m J hm hJ p v; dsimp only at h; exact h
  have hpy0 : ∀ p v, cov partialY p v = 0 := fun p v ↦ by
    have h := leviCivitaConnection_partialY_eq_zero m J hm hJ p v; dsimp only at h; exact h
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    hpx0, hpy0, smul_zero, zero_add]
  have hds : mvfderiv planarRigidBodyModel (fun p ↦ planarSinTheta p / m) q
      (planarTangentVec q u_x u_y u_θ) = u_θ * (q.2 : ℂ).re / m := by
    rw [show (fun p ↦ planarSinTheta p / m) = (fun p ↦ m⁻¹ • planarSinTheta p) by
        funext p; simp [div_eq_inv_mul],
      mvfderiv_const_smul_real m⁻¹ (planarSinTheta.mdifferentiable q)]
    simp only [smul_apply, mvfderiv_planarSinTheta, smul_eq_mul]; ring
  have hdc : mvfderiv planarRigidBodyModel (fun p ↦ -(planarCosTheta p / m)) q
      (planarTangentVec q u_x u_y u_θ) = u_θ * (q.2 : ℂ).im / m := by
    rw [show (fun p ↦ -(planarCosTheta p / m)) = (fun p ↦ (-m⁻¹) • planarCosTheta p) by
        funext p; simp [div_eq_inv_mul],
      mvfderiv_const_smul_real (-m⁻¹) (planarCosTheta.mdifferentiable q)]
    simp only [smul_apply, mvfderiv_planarCosTheta, smul_eq_mul]; ring
  rw [hds, hdc]
/-- **Geometric object 2 (`samplepaper.tex:373`)**:
`∇_{D²c/dt²} X = θ̈ ((cos θ / m) ∂_x + (sin θ / m) ∂_y)`. -/
theorem leviCivitaConnection_metricVectorField_acceleration_planarCurve
    (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) {x y θ : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hθ : ContDiffAt ℝ 2 θ t) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
        (metricVectorField planarRigidBodyModel planarConstraintFamily 0)
        (planarCurve x y θ t)
        (acceleration (leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig)
          (planarCurve x y θ) t) =
      deriv^[2] θ t • ((Real.cos (θ t) / m) • partialX (planarCurve x y θ t) +
        (Real.sin (θ t) / m) • partialY (planarCurve x y θ t)) := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  have hacc := acceleration_planarCurve m J hm hJ hx hy hθ
  have hcov := leviCivitaConnection_metricVectorField_planarConstraint m J hm hJ
    (planarCurve x y θ t) (deriv^[2] x t) (deriv^[2] y t) (deriv^[2] θ t)
  dsimp only at hacc hcov; rw [hacc, hcov]
  simp only [planarCurve_snd, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, smul_add, smul_smul]; congr 2 <;> ring
/-- **Geometric object 3 (`samplepaper.tex:375`)**:
`S(a ∂_x + b ∂_y + c ∂_θ) = (c / m) cos θ ∂_x + (c / m) sin θ ∂_y - ((a cos θ + b sin θ) / J) ∂_θ`.
-/
theorem constraintBundleOp_planarConstraint (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (q : PlanarRigidBodyConfig) (a b c : ℝ) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    constraintBundleOp planarRigidBodyModel planarConstraintFamily 0 q
        (a • partialX q + b • partialY q + c • partialTheta q) =
      ((c / m) * (q.2 : ℂ).re) • partialX q + ((c / m) * (q.2 : ℂ).im) • partialY q -
        ((a * (q.2 : ℂ).re + b * (q.2 : ℂ).im) / J) • partialTheta q := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1
  let _ := hΩ
  let _ := h1
  have hvec (u v z : ℝ) :
      u • partialX q + v • partialY q + z • partialTheta q = planarTangentVec q u v z :=
    (planarTangentVec_eq_linComb q u v z).symm
  have hvec2 (u v : ℝ) : u • partialX q + v • partialY q = planarTangentVec q u v 0 := by
    simpa using hvec u v 0
  apply ext_inner_right ℝ; intro w
  have hc1 := leviCivitaConnection_metricVectorField_planarConstraint m J hm hJ q a b c
  have hc2 := leviCivitaConnection_metricVectorField_planarConstraint m J hm hJ q
    (tangentX q w) (tangentY q w) (tangentTheta q w); dsimp only at hc1 hc2
  rw [inner_constraintBundleOp_apply, eq_planarTangentVec q w, hvec, hc1, hc2, hvec2, hvec2,
    show ((c / m) * (q.2 : ℂ).re) • partialX q + ((c / m) * (q.2 : ℂ).im) • partialY q -
        ((a * (q.2 : ℂ).re + b * (q.2 : ℂ).im) / J) • partialTheta q =
      planarTangentVec q ((c / m) * (q.2 : ℂ).re) ((c / m) * (q.2 : ℂ).im)
        (-((a * (q.2 : ℂ).re + b * (q.2 : ℂ).im) / J)) by
      rw [planarTangentVec_eq_linComb]; simp [sub_eq_add_neg, neg_smul],
    inner_planarTangentVec, inner_planarTangentVec, inner_planarTangentVec]
  field_simp [hm.ne', hJ.ne']; ring
theorem constraintBundleOp_planarConstraint_exp (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (xy : EuclideanSpace ℝ (Fin 2)) (θ a b c : ℝ) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    constraintBundleOp planarRigidBodyModel planarConstraintFamily 0 (xy, Circle.exp θ)
        (a • partialX (xy, Circle.exp θ) + b • partialY (xy, Circle.exp θ) +
          c • partialTheta (xy, Circle.exp θ)) =
      ((c / m) * Real.cos θ) • partialX (xy, Circle.exp θ) +
        ((c / m) * Real.sin θ) • partialY (xy, Circle.exp θ) -
        ((a * Real.cos θ + b * Real.sin θ) / J) • partialTheta (xy, Circle.exp θ) := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hS := constraintBundleOp_planarConstraint m J hm hJ (xy, Circle.exp θ) a b c
  dsimp only at hS; refine hS.trans ?_
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
/-- Intrinsic normal extremal Euler–Lagrange vector field for Example 1
(`samplepaper.tex:259-260`). -/
def planarExample1EulerLagrange (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (c : ℝ → PlanarRigidBodyConfig) (lam : ℝ → ℝ) (t : ℝ) :
    TangentSpace planarRigidBodyModel (c t) :=
  let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  let _ : IsContMDiffRiemannianBundle planarRigidBodyModel ω PlanarRigidBodyModelVec
      PlanarTangent := instPlanarBundleOmega m J hm hJ
  let _ : IsContMDiffRiemannianBundle planarRigidBodyModel 1 PlanarRigidBodyModelVec
      PlanarTangent := instPlanarBundleOne m J hm hJ
  let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
  let X := metricVectorField planarRigidBodyModel planarConstraintFamily 0
  let S := constraintBundleOp planarRigidBodyModel planarConstraintFamily 0
  alongCurve cov c (alongCurve cov c (acceleration cov c)) t +
    cov.curvatureTensor (c t) (acceleration cov c t)
      (curveVelocity planarRigidBodyModel c t) (curveVelocity planarRigidBodyModel c t) +
    deriv^[2] lam t • X (c t) + (2 * deriv lam t) • alongCurve cov c (fun r ↦ X (c r)) t +
    lam t • alongCurve cov c (alongCurve cov c (fun r ↦ X (c r))) t +
    lam t • (cov.curvatureTensor (c t) (X (c t))
        (curveVelocity planarRigidBodyModel c t) (curveVelocity planarRigidBodyModel c t) +
      cov X (c t) (acceleration cov c t) - S (c t) (acceleration cov c t))
/-- Coordinate formula for `planarExample1EulerLagrange` along `planarCurve x y θ`. -/
theorem planarExample1EulerLagrange_planarCurve (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    {x y θ lam : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hy : ContDiffAt ℝ 4 y t) (hθ : ContDiffAt ℝ 4 θ t) :
    planarExample1EulerLagrange m J hm hJ (planarCurve x y θ) lam t =
      planarTangentVec (planarCurve x y θ t)
        (deriv^[4] x t + (deriv^[2] lam t / m) * Real.sin (θ t) +
          2 * (deriv lam t / m) * deriv θ t * Real.cos (θ t) +
          (lam t / m) * (deriv^[2] θ t * Real.cos (θ t) - deriv θ t ^ 2 * Real.sin (θ t)))
        (deriv^[4] y t - (deriv^[2] lam t / m) * Real.cos (θ t) +
          2 * (deriv lam t / m) * deriv θ t * Real.sin (θ t) +
          (lam t / m) * (deriv^[2] θ t * Real.sin (θ t) + deriv θ t ^ 2 * Real.cos (θ t)))
        (deriv^[4] θ t + (lam t / J) *
          (Real.cos (θ t) * deriv^[2] x t + Real.sin (θ t) * deriv^[2] y t)) := by
  let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
  let X := metricVectorField planarRigidBodyModel planarConstraintFamily 0
  let S := constraintBundleOp planarRigidBodyModel planarConstraintFamily 0
  have hX_curve : ∀ r, X (planarCurve x y θ r) =
      planarTangentVec (planarCurve x y θ r) (Real.sin (θ r) / m) (-Real.cos (θ r) / m) 0 := by
    intro r; change metricVectorField planarRigidBodyModel planarConstraintFamily 0
      ((planarCurve x y θ r).1, Circle.exp (θ r)) = _
    have hX0 := metricVectorField_planarConstraint_exp m J hm hJ (planarCurve x y θ r).1 (θ r)
    dsimp only at hX0; refine hX0.trans ?_
    rw [planarTangentVec_eq_linComb]; simp [sub_eq_add_neg, neg_div, neg_smul]; rfl
  have hDX_all : ∀ r, ContDiffAt ℝ 1 x r → ContDiffAt ℝ 1 y r → ContDiffAt ℝ 2 θ r →
      alongCurve cov (planarCurve x y θ) (fun s ↦ X (planarCurve x y θ s)) r =
        planarTangentVec (planarCurve x y θ r)
          (deriv θ r * Real.cos (θ r) / m) (deriv θ r * Real.sin (θ r) / m) 0 := by
    intro r hxr hyr hθr
    have hθ_diff : DifferentiableAt ℝ θ r := (hθr.of_le (by norm_num)).differentiableAt one_ne_zero
    have hd1 : HasDerivAt (fun s ↦ Real.sin (θ s) / m) (deriv θ r * Real.cos (θ r) / m) r :=
      (((Real.hasDerivAt_sin (θ r)).comp r hθ_diff.hasDerivAt).div_const m).congr_deriv
        (by simp [mul_comm])
    have hd2 : HasDerivAt (fun s ↦ -Real.cos (θ s) / m) (deriv θ r * Real.sin (θ r) / m) r :=
      ((((Real.hasDerivAt_cos (θ r)).comp r hθ_diff.hasDerivAt).neg).div_const m).congr_deriv
        (by simp [mul_comm])
    have hac := alongCurve_planarTangentVec m J hm hJ
      (a := fun s ↦ Real.sin (θ s) / m) (b := fun s ↦ -Real.cos (θ s) / m)
      (d := fun _ ↦ (0 : ℝ))
      (contMDiffAt_planarCurve hxr hyr (hθr.of_le (by norm_num)))
      ((Real.contDiff_sin.contDiffAt.comp r (hθr.of_le (by norm_num))).div_const m)
      ((Real.contDiff_cos.contDiffAt.comp r (hθr.of_le (by norm_num))).neg.div_const m)
      contDiffAt_const; dsimp only at hac; rw [show (fun s ↦ X (planarCurve x y θ s)) = fun s ↦
          planarTangentVec (planarCurve x y θ s) (Real.sin (θ s) / m) (-Real.cos (θ s) / m) 0 from
        funext hX_curve, hac, hd1.deriv, hd2.deriv, deriv_const']
  have hDX := hDX_all t (hx.of_le (by norm_num)) (hy.of_le (by norm_num)) (hθ.of_le (by norm_num))
  have hD2X : alongCurve cov (planarCurve x y θ)
      (alongCurve cov (planarCurve x y θ) (fun s ↦ X (planarCurve x y θ s))) t =
      planarTangentVec (planarCurve x y θ t)
        ((deriv^[2] θ t * Real.cos (θ t) - deriv θ t ^ 2 * Real.sin (θ t)) / m)
        ((deriv^[2] θ t * Real.sin (θ t) + deriv θ t ^ 2 * Real.cos (θ t)) / m) 0 := by
    have hev : alongCurve cov (planarCurve x y θ) (fun s ↦ X (planarCurve x y θ s)) =ᶠ[𝓝 t]
        fun r ↦ planarTangentVec (planarCurve x y θ r)
          (deriv θ r * Real.cos (θ r) / m) (deriv θ r * Real.sin (θ r) / m) 0 :=
      (eventually_contDiffAt_triple (m := 3) hx hy hθ).mono fun _ hr ↦
        hDX_all _ (hr.1.of_le (by norm_num)) (hr.2.1.of_le (by norm_num))
          (hr.2.2.of_le (by norm_num))
    have hθ_diff : DifferentiableAt ℝ θ t := (hθ.of_le (by norm_num)).differentiableAt one_ne_zero
    have hdθ_c1 : ContDiffAt ℝ 1 (deriv θ) t :=
      contDiffAt_iteratedDeriv (n := 1) (k := 1) (hθ.of_le (by norm_num))
    have hdθ_diff : DifferentiableAt ℝ (deriv θ) t := hdθ_c1.differentiableAt one_ne_zero
    have hd1 : HasDerivAt (fun r ↦ deriv θ r * Real.cos (θ r) / m)
        ((deriv^[2] θ t * Real.cos (θ t) - deriv θ t ^ 2 * Real.sin (θ t)) / m) t := by
      have hprod := hdθ_diff.hasDerivAt.mul ((Real.hasDerivAt_cos (θ t)).comp t hθ_diff.hasDerivAt)
      rw [← Function.comp_def] at hprod; rw [Function.iterate_succ_apply', Function.iterate_one]
      exact (hprod.div_const m).congr_deriv (by simp; ring)
    have hd2 : HasDerivAt (fun r ↦ deriv θ r * Real.sin (θ r) / m)
        ((deriv^[2] θ t * Real.sin (θ t) + deriv θ t ^ 2 * Real.cos (θ t)) / m) t := by
      have hprod := hdθ_diff.hasDerivAt.mul ((Real.hasDerivAt_sin (θ t)).comp t hθ_diff.hasDerivAt)
      rw [← Function.comp_def] at hprod; rw [Function.iterate_succ_apply', Function.iterate_one]
      exact (hprod.div_const m).congr_deriv (by simp; ring)
    have hac2 := alongCurve_planarTangentVec m J hm hJ
      (a := fun r ↦ deriv θ r * Real.cos (θ r) / m)
      (b := fun r ↦ deriv θ r * Real.sin (θ r) / m) (d := fun _ ↦ (0 : ℝ))
      ((contMDiffAt_planarCurve hx hy hθ).of_le (by norm_num))
      ((hdθ_c1.mul (Real.contDiff_cos.contDiffAt.comp t (hθ.of_le (by norm_num)))).div_const m)
      ((hdθ_c1.mul (Real.contDiff_sin.contDiffAt.comp t (hθ.of_le (by norm_num)))).div_const m)
      contDiffAt_const; dsimp only at hac2
    rw [alongCurve_congr cov (planarCurve x y θ) _ hev, hac2, hd1.deriv, hd2.deriv, deriv_const']
  have hS : S (planarCurve x y θ t) (acceleration cov (planarCurve x y θ) t) =
      planarTangentVec (planarCurve x y θ t)
        ((deriv^[2] θ t / m) * Real.cos (θ t)) ((deriv^[2] θ t / m) * Real.sin (θ t))
        (-((deriv^[2] x t * Real.cos (θ t) + deriv^[2] y t * Real.sin (θ t)) / J)) := by
    have hacc := acceleration_planarCurve m J hm hJ
      (hx.of_le (by norm_num)) (hy.of_le (by norm_num)) (hθ.of_le (by norm_num))
    have hS0 := constraintBundleOp_planarConstraint_exp m J hm hJ (planarCurve x y θ t).1 (θ t)
      (deriv^[2] x t) (deriv^[2] y t) (deriv^[2] θ t)
    dsimp only at hacc hS0; rw [hacc, planarTangentVec_eq_linComb]; refine hS0.trans ?_
    rw [planarTangentVec_eq_linComb]; simp only [sub_eq_add_neg, neg_smul]; rfl
  have hcurv := curvatureTensor_planarRigidBody_eq_zero m J hm hJ (planarCurve x y θ t)
  have hbit := bitension_planarCurve m J hm hJ hx hy hθ
  have hcov := leviCivitaConnection_metricVectorField_acceleration_planarCurve m J hm hJ
    (hx.of_le (by norm_num)) (hy.of_le (by norm_num)) (hθ.of_le (by norm_num))
  dsimp only at hcurv hbit hcov; dsimp only [planarExample1EulerLagrange]
  dsimp only [X] at hX_curve; rw [hbit, hcurv]; simp only [LinearMap.zero_apply, zero_add]
  rw [hcov, hX_curve t, hDX, hD2X, hS,
    show (Real.cos (θ t) / m) • partialX (planarCurve x y θ t) +
        (Real.sin (θ t) / m) • partialY (planarCurve x y θ t) =
      planarTangentVec (planarCurve x y θ t) (Real.cos (θ t) / m) (Real.sin (θ t) / m) 0 by
      rw [planarTangentVec_eq_linComb]; simp,
    sub_eq_add_neg, sub_eq_add_neg, neg_planarTangentVec]
  simp only [smul_planarTangentVec, planarTangentVec_add]; congr 1 <;> ring
private theorem derivWithin_Icc_eq_deriv_of_mem_Ioo {f : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    derivWithin f (Icc 0 T) t = deriv f t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
private theorem derivWithin_derivWithin_Icc_eq_of_mem_Ioo {f : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ Ioo 0 T) : derivWithin (derivWithin f (Icc 0 T)) (Icc 0 T) t = deriv^[2] f t := by
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (IsOpen.mem_nhds isOpen_Ioo ht) fun _ hr ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2))]
  rfl
private theorem derivWithin_Icc_eq_deriv_of_contDiffAt {f : ℝ → ℝ} {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hf : ContDiffAt ℝ 1 f t) : derivWithin f (Icc 0 T) t = deriv f t :=
  (hf.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hT t ht)
private theorem derivWithin_derivWithin_Icc_eq_of_contDiffAt {f : ℝ → ℝ} {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hf : ∀ r ∈ Icc 0 T, ContDiffAt ℝ 2 f r) :
    derivWithin (derivWithin f (Icc 0 T)) (Icc 0 T) t = deriv^[2] f t := by
  have hd_eq : EqOn (derivWithin f (Icc 0 T)) (deriv f) (Icc 0 T) := fun r hr ↦
    derivWithin_Icc_eq_deriv_of_contDiffAt hT hr ((hf r hr).of_le (by norm_num))
  rw [derivWithin_congr hd_eq (hd_eq ht)]
  exact (derivWithin_Icc_eq_deriv_of_contDiffAt hT ht
    (contDiffAt_iteratedDeriv (n := 1) (k := 1) (hf t ht))).trans rfl
/-- Agreement on `(0, T)` between Theorem 1's Euler–Lagrange vector field and
`planarExample1EulerLagrange`. -/
theorem accelerationEl_planarConstraint_eq_planarExample1EulerLagrange_of_mem_Ioo
    (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) (c : ℝ → PlanarRigidBodyConfig)
    (lam : ℝ → ℝ) {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
    alongCurve cov c (alongCurve cov c (acceleration cov c)) t +
      cov.curvatureTensor (c t) (acceleration cov c t)
        (curveVelocity planarRigidBodyModel c t) (curveVelocity planarRigidBodyModel c t) +
      ∑ a : Fin 1, (derivWithin (derivWithin ((fun _ : Fin 1 ↦ lam) a) (Icc 0 T)) (Icc 0 T) t •
          metricVectorField planarRigidBodyModel planarConstraintFamily a (c t) +
        (2 : ℝ) • derivWithin ((fun _ : Fin 1 ↦ lam) a) (Icc 0 T) t • alongCurve cov c
          (fun r ↦ metricVectorField planarRigidBodyModel planarConstraintFamily a (c r)) t +
        (fun _ : Fin 1 ↦ lam) a t • alongCurve cov c (alongCurve cov c
          (fun r ↦ metricVectorField planarRigidBodyModel planarConstraintFamily a (c r))) t +
        (fun _ : Fin 1 ↦ lam) a t • (cov.curvatureTensor (c t)
            (metricVectorField planarRigidBodyModel planarConstraintFamily a (c t))
            (curveVelocity planarRigidBodyModel c t) (curveVelocity planarRigidBodyModel c t) +
          cov (metricVectorField planarRigidBodyModel planarConstraintFamily a) (c t)
            (acceleration cov c t) -
          constraintBundleOp planarRigidBodyModel planarConstraintFamily a (c t)
            (acceleration cov c t))) = planarExample1EulerLagrange m J hm hJ c lam t := by
  dsimp only [planarExample1EulerLagrange]; let _ := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  rw [Fin.sum_univ_one, derivWithin_derivWithin_Icc_eq_of_mem_Ioo ht,
    derivWithin_Icc_eq_deriv_of_mem_Ioo ht]; simp only [smul_smul]; abel
/-- Agreement on `[0, T]` (`0 < T`) between Theorem 1's Euler–Lagrange vector field and
`planarExample1EulerLagrange` when `λ` is `C²` near `[0, T]`. -/
theorem accelerationEl_planarConstraint_eq_planarExample1EulerLagrange
    (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) (c : ℝ → PlanarRigidBodyConfig)
    {lam : ℝ → ℝ} {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hlam : ∀ r ∈ Icc 0 T, ContDiffAt ℝ 2 lam r) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
    alongCurve cov c (alongCurve cov c (acceleration cov c)) t +
      cov.curvatureTensor (c t) (acceleration cov c t)
        (curveVelocity planarRigidBodyModel c t) (curveVelocity planarRigidBodyModel c t) +
      ∑ a : Fin 1, (derivWithin (derivWithin ((fun _ : Fin 1 ↦ lam) a) (Icc 0 T)) (Icc 0 T) t •
          metricVectorField planarRigidBodyModel planarConstraintFamily a (c t) +
        (2 : ℝ) • derivWithin ((fun _ : Fin 1 ↦ lam) a) (Icc 0 T) t • alongCurve cov c
          (fun r ↦ metricVectorField planarRigidBodyModel planarConstraintFamily a (c r)) t +
        (fun _ : Fin 1 ↦ lam) a t • alongCurve cov c (alongCurve cov c
          (fun r ↦ metricVectorField planarRigidBodyModel planarConstraintFamily a (c r))) t +
        (fun _ : Fin 1 ↦ lam) a t • (cov.curvatureTensor (c t)
            (metricVectorField planarRigidBodyModel planarConstraintFamily a (c t))
            (curveVelocity planarRigidBodyModel c t) (curveVelocity planarRigidBodyModel c t) +
          cov (metricVectorField planarRigidBodyModel planarConstraintFamily a) (c t)
            (acceleration cov c t) -
          constraintBundleOp planarRigidBodyModel planarConstraintFamily a (c t)
            (acceleration cov c t))) = planarExample1EulerLagrange m J hm hJ c lam t := by
  dsimp only [planarExample1EulerLagrange]; let _ := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  rw [Fin.sum_univ_one, derivWithin_derivWithin_Icc_eq_of_contDiffAt hT ht hlam,
    derivWithin_Icc_eq_deriv_of_contDiffAt hT ht ((hlam t ht).of_le (by norm_num))]
  simp only [smul_smul]; abel
attribute [local irreducible] planarExample1EulerLagrange
/-- **Example 1 Normal Extremal Equations (`samplepaper.tex:365-367`)**: coordinate equivalence
for `c(t) = (x(t) e_x + y(t) e_y, Circle.exp (θ(t)))` with Lagrange multiplier `λ(t)`. -/
theorem planarExample1EulerLagrange_eq_zero_iff (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    {x y θ lam : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hy : ContDiffAt ℝ 4 y t) (hθ : ContDiffAt ℝ 4 θ t) :
    planarExample1EulerLagrange m J hm hJ (planarCurve x y θ) lam t =
        planarTangentVec (planarCurve x y θ t) 0 0 0 ↔
      (deriv^[4] x t + (deriv^[2] lam t / m) * Real.sin (θ t) +
          2 * (deriv lam t / m) * deriv θ t * Real.cos (θ t) +
          (lam t / m) * (deriv^[2] θ t * Real.cos (θ t) - deriv θ t ^ 2 * Real.sin (θ t)) = 0) ∧
        (deriv^[4] y t - (deriv^[2] lam t / m) * Real.cos (θ t) +
          2 * (deriv lam t / m) * deriv θ t * Real.sin (θ t) +
          (lam t / m) * (deriv^[2] θ t * Real.sin (θ t) + deriv θ t ^ 2 * Real.cos (θ t)) = 0) ∧
        (deriv^[4] θ t + (lam t / J) *
          (Real.cos (θ t) * deriv^[2] x t + Real.sin (θ t) * deriv^[2] y t) = 0) := by
  have hEL1 := planarExample1EulerLagrange_planarCurve m J hm hJ (lam := lam) hx hy hθ
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have h' := hEL1.symm.trans h
    have hx0 := congrArg (tangentX (planarCurve x y θ t)) h'
    have hy0 := congrArg (tangentY (planarCurve x y θ t)) h'
    have hθ0 := congrArg (tangentTheta (planarCurve x y θ t)) h'
    simp only [tangentX_planarTangentVec, tangentY_planarTangentVec,
      tangentTheta_planarTangentVec] at hx0 hy0 hθ0
    exact ⟨hx0, hy0, hθ0⟩
  · exact hEL1.trans (by rw [h1, h2, h3])
/-- **Example 1 (`samplepaper.tex:365-367`, interior `(0, T)`)**: specializing Theorem 1
(`normalExtremal_acceleration_el`) to `planarCurve x y θ`. -/
theorem normalExtremal_planarExample1_el_of_mem_Ioo (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    {x y θ lam : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hx : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 4 x t) (hy : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 4 y t)
    (hθ : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 4 θ t)
    (hext : let _ := planarRigidBodyRiemannianBundle m J hm hJ
      let _ := instPlanarBundleInfty m J hm hJ
      IsAccelerationConstraintNormalExtremal planarRigidBodyModel planarConstraintFamily
        (planarCurve x y θ) (fun _ ↦ lam) T) :
    (∀ t ∈ Ioo 0 T,
      (deriv^[4] x t + (deriv^[2] lam t / m) * Real.sin (θ t) + 2 * (deriv lam t / m) *
          deriv θ t * Real.cos (θ t) + (lam t / m) *
          (deriv^[2] θ t * Real.cos (θ t) - deriv θ t ^ 2 * Real.sin (θ t)) = 0) ∧
        (deriv^[4] y t - (deriv^[2] lam t / m) * Real.cos (θ t) + 2 * (deriv lam t / m) *
          deriv θ t * Real.sin (θ t) + (lam t / m) *
          (deriv^[2] θ t * Real.sin (θ t) + deriv θ t ^ 2 * Real.cos (θ t)) = 0) ∧
        (deriv^[4] θ t + (lam t / J) *
          (Real.cos (θ t) * deriv^[2] x t + Real.sin (θ t) * deriv^[2] y t) = 0)) ∧
      (∀ t ∈ Icc 0 T, Real.sin (θ t) * deriv^[2] x t - Real.cos (θ t) * deriv^[2] y t = 0) := by
  let _ := planarRigidBodyRiemannianBundle m J hm hJ; let _ := instPlanarBundleInfty m J hm hJ
  obtain ⟨hEL, hcon⟩ := normalExtremal_acceleration_el planarRigidBodyModel
    planarConstraintFamily hT hext
  rw [satisfiesAccelerationConstraints_iff] at hcon
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hcc := Ioo_subset_Icc_self ht
    have h0 : planarExample1EulerLagrange m J hm hJ (planarCurve x y θ) lam t =
        planarTangentVec (planarCurve x y θ t) 0 0 0 := by
      rw [planarTangentVec_zero]
      exact (accelerationEl_planarConstraint_eq_planarExample1EulerLagrange_of_mem_Ioo m J hm hJ
        (planarCurve x y θ) lam ht).symm.trans (hEL t hcc)
    exact (planarExample1EulerLagrange_eq_zero_iff m J hm hJ (hx t hcc) (hy t hcc) (hθ t hcc)).mp h0
  · have h0 := hcon 0 t ht
    change planarConstraintForm.1 (planarCurve x y θ t)
      ![acceleration _ (planarCurve x y θ) t] = 0 at h0
    rwa [planarConstraintForm_acceleration_planarCurve m J hm hJ ((hx t ht).of_le (by norm_num))
      ((hy t ht).of_le (by norm_num)) ((hθ t ht).of_le (by norm_num))] at h0
/-- **Example 1 (`samplepaper.tex:365-367`, closed interval `[0, T]`)**: specializing Theorem 1
(`normalExtremal_acceleration_el`) when `λ` is `C²` near `[0, T]`. -/
theorem normalExtremal_planarExample1_el (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    {x y θ lam : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hx : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 4 x t) (hy : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 4 y t)
    (hθ : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 4 θ t) (hlam : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 lam t)
    (hext : let _ := planarRigidBodyRiemannianBundle m J hm hJ
      let _ := instPlanarBundleInfty m J hm hJ
      IsAccelerationConstraintNormalExtremal planarRigidBodyModel planarConstraintFamily
        (planarCurve x y θ) (fun _ ↦ lam) T) :
    (∀ t ∈ Icc 0 T,
      (deriv^[4] x t + (deriv^[2] lam t / m) * Real.sin (θ t) + 2 * (deriv lam t / m) *
          deriv θ t * Real.cos (θ t) + (lam t / m) *
          (deriv^[2] θ t * Real.cos (θ t) - deriv θ t ^ 2 * Real.sin (θ t)) = 0) ∧
        (deriv^[4] y t - (deriv^[2] lam t / m) * Real.cos (θ t) + 2 * (deriv lam t / m) *
          deriv θ t * Real.sin (θ t) + (lam t / m) *
          (deriv^[2] θ t * Real.sin (θ t) + deriv θ t ^ 2 * Real.cos (θ t)) = 0) ∧
        (deriv^[4] θ t + (lam t / J) *
          (Real.cos (θ t) * deriv^[2] x t + Real.sin (θ t) * deriv^[2] y t) = 0)) ∧
      (∀ t ∈ Icc 0 T, Real.sin (θ t) * deriv^[2] x t - Real.cos (θ t) * deriv^[2] y t = 0) := by
  let _ := planarRigidBodyRiemannianBundle m J hm hJ; let _ := instPlanarBundleInfty m J hm hJ
  obtain ⟨hEL, hcon⟩ := normalExtremal_acceleration_el planarRigidBodyModel
    planarConstraintFamily hT hext
  rw [satisfiesAccelerationConstraints_iff] at hcon
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h0 : planarExample1EulerLagrange m J hm hJ (planarCurve x y θ) lam t =
        planarTangentVec (planarCurve x y θ t) 0 0 0 := by
      rw [planarTangentVec_zero]
      exact (accelerationEl_planarConstraint_eq_planarExample1EulerLagrange m J hm hJ
        (planarCurve x y θ) hT ht hlam).symm.trans (hEL t ht)
    exact (planarExample1EulerLagrange_eq_zero_iff m J hm hJ (hx t ht) (hy t ht) (hθ t ht)).mp h0
  · have h0 := hcon 0 t ht
    change planarConstraintForm.1 (planarCurve x y θ t)
      ![acceleration _ (planarCurve x y θ) t] = 0 at h0
    rwa [planarConstraintForm_acceleration_planarCurve m J hm hJ ((hx t ht).of_le (by norm_num))
      ((hy t ht).of_le (by norm_num)) ((hθ t ht).of_le (by norm_num))] at h0
/-- **Example 1 Theorem 1 Equivalence (`samplepaper.tex:365-367`)**: `C⁴` curve `(x, y, θ)` and
`C²` multiplier `λ` form a normal extremal on `[0, T]` iff the coordinate ODEs & constraint hold. -/
theorem isAccelerationConstraintNormalExtremal_planarExample1_iff
    (m J : ℝ) (hm : 0 < m) (hJ : 0 < J) {x y θ lam : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hx : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 4 x t) (hy : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 4 y t)
    (hθ : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 4 θ t) (hlam : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 lam t) :
    (let _ := planarRigidBodyRiemannianBundle m J hm hJ
      let _ := instPlanarBundleInfty m J hm hJ
      IsAccelerationConstraintNormalExtremal planarRigidBodyModel planarConstraintFamily
        (planarCurve x y θ) (fun _ ↦ lam) T) ↔
      (∀ t ∈ Icc 0 T,
        (deriv^[4] x t + (deriv^[2] lam t / m) * Real.sin (θ t) + 2 * (deriv lam t / m) *
            deriv θ t * Real.cos (θ t) + (lam t / m) *
            (deriv^[2] θ t * Real.cos (θ t) - deriv θ t ^ 2 * Real.sin (θ t)) = 0) ∧
          (deriv^[4] y t - (deriv^[2] lam t / m) * Real.cos (θ t) + 2 * (deriv lam t / m) *
            deriv θ t * Real.sin (θ t) + (lam t / m) *
            (deriv^[2] θ t * Real.sin (θ t) + deriv θ t ^ 2 * Real.cos (θ t)) = 0) ∧
          (deriv^[4] θ t + (lam t / J) *
            (Real.cos (θ t) * deriv^[2] x t + Real.sin (θ t) * deriv^[2] y t) = 0) ∧
          (Real.sin (θ t) * deriv^[2] x t - Real.cos (θ t) * deriv^[2] y t = 0)) := by
  let _ := planarRigidBodyRiemannianBundle m J hm hJ; let _ := instPlanarBundleInfty m J hm hJ
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ?_⟩
  · have h1 := normalExtremal_planarExample1_el m J hm hJ hT hx hy hθ hlam h
    exact ⟨(h1.1 t ht).1, (h1.1 t ht).2.1, (h1.1 t ht).2.2, h1.2 t ht⟩
  · refine (isAccelerationConstraintNormalExtremal_iff planarRigidBodyModel planarConstraintFamily
      hT (fun t ht ↦ contMDiffAt_planarCurve (hx t ht) (hy t ht) (hθ t ht))
      (fun _ t ht ↦ (hlam t ht).contDiffWithinAt)).mpr ⟨fun t ht ↦ ?_, ?_⟩
    · have h0 := (planarExample1EulerLagrange_eq_zero_iff m J hm hJ (hx t ht) (hy t ht)
        (hθ t ht)).mpr ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2.1⟩
      rw [planarTangentVec_zero] at h0
      exact (accelerationEl_planarConstraint_eq_planarExample1EulerLagrange m J hm hJ
        (planarCurve x y θ) hT ht hlam).trans h0
    · rw [satisfiesAccelerationConstraints_iff]; intro _ t ht
      change planarConstraintForm.1 (planarCurve x y θ t)
        ![acceleration _ (planarCurve x y θ) t] = 0
      rw [planarConstraintForm_acceleration_planarCurve m J hm hJ ((hx t ht).of_le (by norm_num))
        ((hy t ht).of_le (by norm_num)) ((hθ t ht).of_le (by norm_num))]
      exact (h t ht).2.2.2
end Example1
end Papers.arxiv_2202_11600

