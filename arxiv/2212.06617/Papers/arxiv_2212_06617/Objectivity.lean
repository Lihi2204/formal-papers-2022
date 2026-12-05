module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Kaszás, Tiemo Pedergnana, George
   Haller, "The Objective Deformation Component of a Velocity Field", arXiv:2212.06617 (v1),
   https://arxiv.org/abs/2212.06617, DOI: https://doi.org/10.1016/j.euromechflu.2022.12.007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2212_06617.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2212_06617.Optimization
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Objectivity of the Deformation Velocity and the Co-Moving Frame

This module formalizes the transformation laws of the $L^2$-optimal rigid-body decomposition
under time-dependent Euclidean frame changes $\mathbf{x} = \mathbf{Q}(t)\mathbf{y} + \mathbf{b}(t)$
with $\mathbf{Q}(t) \in \mathrm{SO}(3)$, proving that the deformation velocity $\mathbf{v}_d$ is
objective, that a unique co-moving frame $(\mathbf{Q}_{RB}, \mathbf{b}_{RB})$ exists globally in
which the full velocity field coincides with $\mathbf{v}_d$, and that trajectories in the
co-moving frame are smoothly conjugate to trajectories of the original velocity field (whereas
trajectories of $\mathbf{v}$ and $\mathbf{v}_d$ need not be conjugate).

## Main declarations

- `frameChange`, `frameChangeInv`, `pullbackMeasure`, `transformedVel`,
  `hasDerivAt_frameChange_trajectory`, `hasDerivAt_frameChange_trajectory_iff`: Euclidean observer
  change $\mathbf{x} = \mathbf{Q}\mathbf{y} + \mathbf{b}$, its inverse, the pulled-back mass
  measure $\hat{\mu}$, the transformed velocity field
  $\hat{\mathbf{v}}(\mathbf{y}) = \mathbf{Q}^T(\mathbf{v}(\mathbf{Q}\mathbf{y}+\mathbf{b}) -
  \dot{\mathbf{Q}}\mathbf{y} - \dot{\mathbf{b}})$, and its derivation by differentiating
  $\mathbf{x}(t) = \mathbf{Q}(t)\mathbf{y}(t) + \mathbf{b}(t)$ in time.
- `centerOfMass_pullbackMeasure`, `meanVel_transformedVel`: Transformation rules for the center
  of mass and mean velocity.
- `inertiaTensor_pullbackMeasure`, `inertiaTensor_pullbackMeasure_inv`: Objectivity of the moment
  of inertia tensor $\hat{\boldsymbol{\Theta}} = \mathbf{Q}^T \boldsymbol{\Theta} \mathbf{Q}$
  and its inverse.
- `hasDerivAt_mul_transpose_eq_zero`,
  `existsUnique_crossProductMatrix_eq_mul_transpose_deriv`, `optimalAngularVel_transformedVel`:
  Skew-symmetry of $\dot{\mathbf{Q}}\mathbf{Q}^T$, existence and uniqueness of its axial vector
  $\dot{\mathbf{q}}$, and transformation law
  $\hat{\boldsymbol{\omega}} = \mathbf{Q}^T(\boldsymbol{\omega} - \dot{\mathbf{q}})$.
- `deformationVel_objective`: Objectivity of the deformation velocity
  $\hat{\mathbf{v}}_d(\mathbf{y}) = \mathbf{Q}^T \mathbf{v}_d(\mathbf{Q}\mathbf{y}+\mathbf{b})$.
- `IsComovingFrame`, `IsComovingFrame.mem_specialOrthogonalGroup`, `isComovingFrame_unique`,
  `exists_isComovingFrame`, `transformedVel_comoving`,
  `transformedVel_eq_deformationVel_comoving`, `meanVel_comoving`, `optimalAngularVel_comoving`,
  `trajectory_iff_comoving_trajectory`, `exists_not_conjugate_trajectories_deformationVel`:
  Co-moving frame ODEs, $\mathrm{SO}(3)$ invariance, global existence and uniqueness, physical
  observability $\hat{\mathbf{v}} = \hat{\mathbf{v}}_d = \mathbf{Q}_{RB}^T \mathbf{v}_d$,
  vanishing mean and angular velocity, smooth trajectory conjugacy, and non-conjugacy example for
  $\mathbf{v}$ vs $\mathbf{v}_d$.

## Source correspondence

- Sections 3.2.2 and 3.2.3 (`eq:Frame change`–`eq:equivalent deformation velocity ODE`) and
  Appendices C, D, and E (`subsec:Appendix-C`–`subsec:Appendix-E`) in
  `main.tex` (`arXiv:2212.06617v1`).

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2212_06617

open MeasureTheory
open scoped Matrix ENNReal Topology

/-! ### 1. Euclidean Observer Transformations -/

/-- Forward Euclidean frame change $\mathbf{x} = \mathbf{Q}\mathbf{y} + \mathbf{b}$. -/
@[expose] def frameChange (Q : Mat3) (b y : Vec3) : Vec3 :=
  Q *ᵥ y + b

/-- Unfolding lemma for `frameChange`. -/
lemma frameChange_def (Q : Mat3) (b y : Vec3) :
    frameChange Q b y = Q *ᵥ y + b := rfl

/-- Inverse Euclidean frame change $\mathbf{y} = \mathbf{Q}^T(\mathbf{x} - \mathbf{b})$. -/
@[expose] def frameChangeInv (Q : Mat3) (b x : Vec3) : Vec3 :=
  Qᵀ *ᵥ (x - b)

/-- Unfolding lemma for `frameChangeInv`. -/
lemma frameChangeInv_def (Q : Mat3) (b x : Vec3) :
    frameChangeInv Q b x = Qᵀ *ᵥ (x - b) := rfl

/-- Proper orthogonal matrices satisfy $\mathbf{Q}\mathbf{Q}^T = \mathbf{I}$. -/
theorem mul_transpose_eq_one_of_mem_SO3 {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    ((Matrix.mem_specialOrthogonalGroup_iff).mp hQ).1

/-- Proper orthogonal matrices satisfy $\mathbf{Q}^T\mathbf{Q} = \mathbf{I}$. -/
theorem transpose_mul_eq_one_of_mem_SO3 {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    ((Matrix.mem_specialOrthogonalGroup_iff).mp hQ).1

/-- Proper orthogonal matrices have determinant $1$. -/
theorem det_eq_one_of_mem_SO3 {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Q.det = 1 :=
  ((Matrix.mem_specialOrthogonalGroup_iff).mp hQ).2

/-- The transpose of a proper orthogonal matrix is proper orthogonal. -/
theorem transpose_mem_SO3 {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine (Matrix.mem_specialOrthogonalGroup_iff).mpr ⟨?_, ?_⟩
  · refine (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_
    rw [Matrix.transpose_transpose]
    exact transpose_mul_eq_one_of_mem_SO3 hQ
  · rw [Matrix.det_transpose]
    exact det_eq_one_of_mem_SO3 hQ

/-- `frameChange Q b` is a right inverse to `frameChangeInv Q b` for
$\mathbf{Q} \in \mathrm{SO}(3)$. -/
theorem frameChange_frameChangeInv {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b x : Vec3) :
    frameChange Q b (frameChangeInv Q b x) = x := by
  rw [frameChange_def, frameChangeInv_def, Matrix.mulVec_mulVec,
    mul_transpose_eq_one_of_mem_SO3 hQ, Matrix.one_mulVec, sub_add_cancel]

/-- `frameChangeInv Q b` is a left inverse to `frameChange Q b` for
$\mathbf{Q} \in \mathrm{SO}(3)$. -/
theorem frameChangeInv_frameChange {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b y : Vec3) :
    frameChangeInv Q b (frameChange Q b y) = y := by
  rw [frameChangeInv_def, frameChange_def, add_sub_cancel_right, Matrix.mulVec_mulVec,
    transpose_mul_eq_one_of_mem_SO3 hQ, Matrix.one_mulVec]

private lemma continuous_frameChange (Q : Mat3) (b : Vec3) :
    Continuous (frameChange Q b) := by
  unfold frameChange
  fun_prop

private lemma continuous_frameChangeInv (Q : Mat3) (b : Vec3) :
    Continuous (frameChangeInv Q b) := by
  unfold frameChangeInv
  fun_prop

private def frameChangeHomeo {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) : Vec3 ≃ₜ Vec3 where
  toFun := frameChange Q b
  invFun := frameChangeInv Q b
  left_inv := frameChangeInv_frameChange hQ b
  right_inv := frameChange_frameChangeInv hQ b
  continuous_toFun := continuous_frameChange Q b
  continuous_invFun := continuous_frameChangeInv Q b

/-- Mass measure pushed forward to the transformed $\mathbf{y}$-coordinates via
$\mathbf{x} \mapsto \mathbf{Q}^T(\mathbf{x} - \mathbf{b})$. -/
@[expose] noncomputable def pullbackMeasure (Q : Mat3) (b : Vec3) (μ : Measure Vec3) :
    Measure Vec3 :=
  μ.map (frameChangeInv Q b)

/-- Unfolding lemma for `pullbackMeasure`. -/
lemma pullbackMeasure_def (Q : Mat3) (b : Vec3) (μ : Measure Vec3) :
    pullbackMeasure Q b μ = μ.map (frameChangeInv Q b) := rfl

/-- Total mass is preserved under a Euclidean frame change. -/
theorem pullbackMeasure_real_univ (Q : Mat3) (b : Vec3) (μ : Measure Vec3) :
    (pullbackMeasure Q b μ).real Set.univ = μ.real Set.univ := by
  rw [pullbackMeasure_def, Measure.real, Measure.real,
    Measure.map_apply (continuous_frameChangeInv Q b).measurable MeasurableSet.univ,
    Set.preimage_univ]

/-- Change of variables for Bochner integrals over `pullbackMeasure Q b μ`. -/
theorem integral_pullbackMeasure {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) (μ : Measure Vec3)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec3 → E) :
    ∫ y, f y ∂(pullbackMeasure Q b μ) = ∫ x, f (frameChangeInv Q b x) ∂μ := by
  let e : Vec3 ≃ᵐ Vec3 := (frameChangeHomeo hQ b).toMeasurableEquiv
  have he : (⇑e.symm : Vec3 → Vec3) = frameChangeInv Q b := rfl
  rw [pullbackMeasure_def, ← he]
  exact integral_map_equiv e.symm f

/-- Change of variables for mass-weighted averages over `pullbackMeasure Q b μ`. -/
theorem massAvg_pullbackMeasure {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) (μ : Measure Vec3)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec3 → E) :
    massAvg (pullbackMeasure Q b μ) f = massAvg μ (fun x ↦ f (frameChangeInv Q b x)) := by
  rw [massAvg_def, massAvg_def, pullbackMeasure_real_univ, integral_pullbackMeasure hQ]

private lemma isFiniteMeasure_of_real_univ_pos {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) :
    IsFiniteMeasure μ := ⟨by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  simp [Measure.real, htop] at hM⟩

private lemma integrable_mulVec (M : Mat3) {μ : Measure Vec3} {f : Vec3 → Vec3}
    (hf : Integrable f μ) :
    Integrable (fun x ↦ M *ᵥ f x) μ := by
  rw [integrable_pi_iff] at hf ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ((hf 0).const_mul _).add ((hf 1).const_mul _) |>.add ((hf 2).const_mul _)

private lemma massAvg_mulVec (M : Mat3) {μ : Measure Vec3} {f : Vec3 → Vec3}
    (hf : Integrable f μ) :
    massAvg μ (fun x ↦ M *ᵥ f x) = M *ᵥ massAvg μ f := by
  have hfc := integrable_pi_iff.mp hf
  have hMfc := integrable_pi_iff.mp (integrable_mulVec M hf)
  rw [massAvg_def, massAvg_def]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, eval_integral hMfc, eval_integral hfc,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h01 := integral_add ((hfc 0).const_mul (M i 0)) ((hfc 1).const_mul (M i 1))
  have h012 :
      ∫ x, (M i 0 * f x 0 + M i 1 * f x 1 + M i 2 * f x 2) ∂μ =
        (∫ x, M i 0 * f x 0 ∂μ) + (∫ x, M i 1 * f x 1 ∂μ) + (∫ x, M i 2 * f x 2 ∂μ) :=
    (integral_add (((hfc 0).const_mul (M i 0)).add ((hfc 1).const_mul (M i 1)))
      ((hfc 2).const_mul (M i 2))).trans (congrArg (· + _) h01)
  rw [h012, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- The center of mass transforms equivariantly:
$\mathbf{Q}\bar{\mathbf{y}} + \mathbf{b} = \bar{\mathbf{x}}$. -/
theorem centerOfMass_pullbackMeasure {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) {μ : Measure Vec3}
    (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ) :
    Q *ᵥ centerOfMass (pullbackMeasure Q b μ) + b = centerOfMass μ := by
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_real_univ_pos hM
  rw [centerOfMass_def, massAvg_pullbackMeasure hQ]
  have hid : (fun x ↦ id (frameChangeInv Q b x)) = fun x ↦ Qᵀ *ᵥ (x - b) := rfl
  have hid' : (fun x : Vec3 ↦ x) = id := rfl
  have hsub_int : Integrable (fun x : Vec3 ↦ x - b) μ := hx.sub (integrable_const b)
  have hsub : massAvg μ (fun x ↦ x - b) = massAvg μ (fun x ↦ x) - massAvg μ (fun _ ↦ b) :=
    massAvg_sub hx (integrable_const b)
  rw [hid, massAvg_mulVec Qᵀ hsub_int, hsub, hid', massAvg_const hM, ← centerOfMass_def,
    Matrix.mulVec_mulVec, mul_transpose_eq_one_of_mem_SO3 hQ, Matrix.one_mulVec,
    sub_add_cancel]

/-- Relative position vector transforms by $\mathbf{Q}$:
$(\mathbf{Q}\mathbf{y} + \mathbf{b}) - \bar{\mathbf{x}} =
\mathbf{Q}(\mathbf{y} - \bar{\mathbf{y}})$. -/
theorem frameChange_sub_centerOfMass {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) {μ : Measure Vec3}
    (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ) (y : Vec3) :
    frameChange Q b y - centerOfMass μ = Q *ᵥ (y - centerOfMass (pullbackMeasure Q b μ)) := by
  rw [← centerOfMass_pullbackMeasure hQ b hM hx, frameChange_def, Matrix.mulVec_sub]
  abel

/-- Relative position vector in the transformed frame:
$\mathbf{y} - \bar{\mathbf{y}} = \mathbf{Q}^T(\mathbf{x} - \bar{\mathbf{x}})$. -/
theorem sub_centerOfMass_pullbackMeasure {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) {μ : Measure Vec3}
    (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ) (x : Vec3) :
    frameChangeInv Q b x - centerOfMass (pullbackMeasure Q b μ) =
      Qᵀ *ᵥ (x - centerOfMass μ) := by
  have h1 := frameChange_sub_centerOfMass hQ b hM hx (frameChangeInv Q b x)
  rw [frameChange_frameChangeInv hQ b x] at h1
  calc
    frameChangeInv Q b x - centerOfMass (pullbackMeasure Q b μ)
      = (Qᵀ * Q) *ᵥ (frameChangeInv Q b x - centerOfMass (pullbackMeasure Q b μ)) := by
        rw [transpose_mul_eq_one_of_mem_SO3 hQ, Matrix.one_mulVec]
    _ = Qᵀ *ᵥ (Q *ᵥ (frameChangeInv Q b x - centerOfMass (pullbackMeasure Q b μ))) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = Qᵀ *ᵥ (x - centerOfMass μ) := by rw [← h1]

/-- Observer-transformed velocity field (`eq:transform v`):
$\hat{\mathbf{v}}(\mathbf{y}) = \mathbf{Q}^T(\mathbf{v}(\mathbf{Q}\mathbf{y} + \mathbf{b}) -
\dot{\mathbf{Q}}\mathbf{y} - \dot{\mathbf{b}})$. -/
@[expose] def transformedVel (Q Qdot : Mat3) (b bdot : Vec3) (v : Vec3 → Vec3)
    (y : Vec3) : Vec3 :=
  Qᵀ *ᵥ (v (Q *ᵥ y + b) - Qdot *ᵥ y - bdot)

/-- Unfolding lemma for `transformedVel`. -/
lemma transformedVel_def (Q Qdot : Mat3) (b bdot : Vec3) (v : Vec3 → Vec3) (y : Vec3) :
    transformedVel Q Qdot b bdot v y = Qᵀ *ᵥ (v (Q *ᵥ y + b) - Qdot *ᵥ y - bdot) := rfl

/-- Transformation rule for the mass-weighted mean velocity (`eq:v-transform`):
$\hat{\bar{\mathbf{v}}} = \mathbf{Q}^T(\bar{\mathbf{v}} - \dot{\mathbf{Q}}\bar{\mathbf{y}} -
\dot{\mathbf{b}})$. -/
theorem meanVel_transformedVel {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Qdot : Mat3) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) :
    meanVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) =
      Qᵀ *ᵥ (meanVel μ v - Qdot *ᵥ centerOfMass (pullbackMeasure Q b μ) - bdot) := by
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_real_univ_pos hM
  rw [meanVel_def, massAvg_pullbackMeasure hQ]
  have hIntegrand : (fun x ↦ transformedVel Q Qdot b bdot v (frameChangeInv Q b x)) =
      fun x ↦ Qᵀ *ᵥ (v x - Qdot *ᵥ frameChangeInv Q b x - bdot) := by
    ext x
    rw [transformedVel_def, ← frameChange_def Q b, frameChange_frameChangeInv hQ b x]
  have hInvInt : Integrable (frameChangeInv Q b) μ :=
    integrable_mulVec Qᵀ (hx.sub (integrable_const b))
  have hQdotInt : Integrable (fun x ↦ Qdot *ᵥ frameChangeInv Q b x) μ :=
    integrable_mulVec Qdot hInvInt
  have hv_sub_int : Integrable (fun x ↦ v x - Qdot *ᵥ frameChangeInv Q b x - bdot) μ :=
    (hv.sub hQdotInt).sub (integrable_const bdot)
  have hsub1 :
      massAvg μ (fun x ↦ v x - Qdot *ᵥ frameChangeInv Q b x - bdot) =
        massAvg μ (fun x ↦ v x - Qdot *ᵥ frameChangeInv Q b x) - massAvg μ (fun _ ↦ bdot) :=
    massAvg_sub (hv.sub hQdotInt) (integrable_const bdot)
  have hsub2 :
      massAvg μ (fun x ↦ v x - Qdot *ᵥ frameChangeInv Q b x) =
        massAvg μ v - massAvg μ (fun x ↦ Qdot *ᵥ frameChangeInv Q b x) :=
    massAvg_sub hv hQdotInt
  have hIdInv : massAvg μ (frameChangeInv Q b) = massAvg μ (fun x ↦ id (frameChangeInv Q b x)) :=
    rfl
  rw [hIntegrand, massAvg_mulVec Qᵀ hv_sub_int,
    hsub1, hsub2, massAvg_mulVec Qdot hInvInt, massAvg_const hM, ← meanVel_def, hIdInv,
    ← massAvg_pullbackMeasure hQ b μ id, ← centerOfMass_def]

/-- Velocity fluctuation transformation (`eq:omega-transf1`):
$\hat{\mathbf{v}}(\mathbf{y}) - \hat{\bar{\mathbf{v}}} =
\mathbf{Q}^T(\mathbf{v}(\mathbf{x}) - \bar{\mathbf{v}} -
\dot{\mathbf{Q}}\mathbf{Q}^T(\mathbf{x} - \bar{\mathbf{x}}))$. -/
theorem transformedVel_sub_meanVel {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Qdot : Mat3) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (y : Vec3) :
    transformedVel Q Qdot b bdot v y -
        meanVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) =
      Qᵀ *ᵥ ((v (frameChange Q b y) - meanVel μ v) -
        (Qdot * Qᵀ) *ᵥ (frameChange Q b y - centerOfMass μ)) := by
  rw [transformedVel_def, meanVel_transformedVel hQ Qdot b bdot hM hx hv,
    ← frameChange_def Q b y, ← Matrix.mulVec_sub]
  congr 1
  have hrel := frameChange_sub_centerOfMass hQ b hM hx y
  calc
    v (frameChange Q b y) - Qdot *ᵥ y - bdot -
        (meanVel μ v - Qdot *ᵥ centerOfMass (pullbackMeasure Q b μ) - bdot)
      = (v (frameChange Q b y) - meanVel μ v) -
          Qdot *ᵥ (y - centerOfMass (pullbackMeasure Q b μ)) := by
        rw [Matrix.mulVec_sub]
        abel
    _ = (v (frameChange Q b y) - meanVel μ v) -
          (Qdot * (Qᵀ * Q)) *ᵥ (y - centerOfMass (pullbackMeasure Q b μ)) := by
        rw [transpose_mul_eq_one_of_mem_SO3 hQ, Matrix.mul_one]
    _ = (v (frameChange Q b y) - meanVel μ v) -
          (Qdot * Qᵀ) *ᵥ (Q *ᵥ (y - centerOfMass (pullbackMeasure Q b μ))) := by
        rw [← Matrix.mul_assoc, (Matrix.mulVec_mulVec _ _ _).symm]
    _ = (v (frameChange Q b y) - meanVel μ v) -
          (Qdot * Qᵀ) *ᵥ (frameChange Q b y - centerOfMass μ) := by
        rw [← hrel]

/-! ### 2. Objectivity of the Moment of Inertia Tensor -/

private lemma inertiaIntegrand_mulVec_orthogonal {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Vec3) :
    inertiaIntegrand u 0 = Qᵀ * inertiaIntegrand (Q *ᵥ u) 0 * Q := by
  have hOrth : Qᵀ * Q = 1 := transpose_mul_eq_one_of_mem_SO3 hQ
  have hQu : Qᵀ *ᵥ (Q *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hOrth, Matrix.one_mulVec]
  have hdot : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQu]
  have hvec : Qᵀ * Matrix.vecMulVec (Q *ᵥ u) (Q *ᵥ u) * Q = Matrix.vecMulVec u u := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
    have hi : (∑ k, Q k i * (Q *ᵥ u) k) = u i := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congr_fun hQu i
    have hj : (∑ k, (Q *ᵥ u) k * Q k j) = u j := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congr_fun hQu j
    have hsum :
        ∑ k, (∑ l, Q l i * ((Q *ᵥ u) l * (Q *ᵥ u) k)) * Q k j =
          (∑ l, Q l i * (Q *ᵥ u) l) * (∑ k, (Q *ᵥ u) k * Q k j) := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hsum, hi, hj]
  rw [inertiaIntegrand_def, inertiaIntegrand_def, sub_zero, sub_zero, hdot,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hOrth, hvec]

private lemma inertiaIntegrand_eq_zero_right (x xBar : Vec3) :
    inertiaIntegrand x xBar = inertiaIntegrand (x - xBar) 0 := by
  simp [inertiaIntegrand_def]

/-- Objectivity of the moment of inertia tensor (`eq:transf of moment of inertia tensor`):
$\hat{\boldsymbol{\Theta}} = \mathbf{Q}^T \boldsymbol{\Theta} \mathbf{Q}$. -/
theorem inertiaTensor_pullbackMeasure {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) {μ : Measure Vec3}
    (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ) :
    inertiaTensor (pullbackMeasure Q b μ) = Qᵀ * inertiaTensor μ * Q := by
  have hM' : 0 < (pullbackMeasure Q b μ).real Set.univ := by
    rwa [pullbackMeasure_real_univ]
  ext i j
  rw [inertiaTensor_apply_eq_integral hM', integral_pullbackMeasure hQ]
  have hpt : ∀ x : Vec3,
      inertiaIntegrand (frameChangeInv Q b x) (centerOfMass (pullbackMeasure Q b μ)) =
        Qᵀ * inertiaIntegrand x (centerOfMass μ) * Q := by
    intro x
    rw [inertiaIntegrand_eq_zero_right,
      inertiaIntegrand_mulVec_orthogonal hQ
        (frameChangeInv Q b x - centerOfMass (pullbackMeasure Q b μ)),
      sub_centerOfMass_pullbackMeasure hQ b hM hx x, Matrix.mulVec_mulVec,
      mul_transpose_eq_one_of_mem_SO3 hQ, Matrix.one_mulVec,
      ← inertiaIntegrand_eq_zero_right]
  have hpt_ij : ∀ x : Vec3,
      inertiaIntegrand (frameChangeInv Q b x) (centerOfMass (pullbackMeasure Q b μ)) i j =
        (Qᵀ * inertiaIntegrand x (centerOfMass μ) * Q) i j := fun x ↦
    congr_fun (congr_fun (hpt x) i) j
  simp_rw [hpt_ij, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  let row : Fin 3 → Vec3 → ℝ := fun k x ↦
    Q k i * inertiaIntegrand x (centerOfMass μ) k 0 * Q 0 j +
      Q k i * inertiaIntegrand x (centerOfMass μ) k 1 * Q 1 j +
      Q k i * inertiaIntegrand x (centerOfMass μ) k 2 * Q 2 j
  have hrow : ∀ k : Fin 3, Integrable (row k) μ := by
    intro k
    exact (((hInt k 0).const_mul _).mul_const _ |>.add
      (((hInt k 1).const_mul _).mul_const _)).add
      (((hInt k 2).const_mul _).mul_const _)
  have hrearr :
      (∫ x, ((Q 0 i * inertiaIntegrand x (centerOfMass μ) 0 0 +
          Q 1 i * inertiaIntegrand x (centerOfMass μ) 1 0 +
          Q 2 i * inertiaIntegrand x (centerOfMass μ) 2 0) * Q 0 j +
        (Q 0 i * inertiaIntegrand x (centerOfMass μ) 0 1 +
          Q 1 i * inertiaIntegrand x (centerOfMass μ) 1 1 +
          Q 2 i * inertiaIntegrand x (centerOfMass μ) 2 1) * Q 1 j +
        (Q 0 i * inertiaIntegrand x (centerOfMass μ) 0 2 +
          Q 1 i * inertiaIntegrand x (centerOfMass μ) 1 2 +
          Q 2 i * inertiaIntegrand x (centerOfMass μ) 2 2) * Q 2 j) ∂μ) =
      ∫ x, (row 0 x + row 1 x + row 2 x) ∂μ := by
    congr 1 with x
    dsimp only [row]
    ring
  have h01 : ∫ x, (row 0 x + row 1 x) ∂μ = (∫ x, row 0 x ∂μ) + (∫ x, row 1 x ∂μ) :=
    integral_add (hrow 0) (hrow 1)
  have h012 : ∫ x, (row 0 x + row 1 x + row 2 x) ∂μ =
      (∫ x, (row 0 x + row 1 x) ∂μ) + (∫ x, row 2 x ∂μ) :=
    integral_add ((hrow 0).add (hrow 1)) (hrow 2)
  have hint_row : ∀ k : Fin 3,
      ∫ x, row k x ∂μ =
        Q k i * inertiaTensor μ k 0 * Q 0 j +
          Q k i * inertiaTensor μ k 1 * Q 1 j +
          Q k i * inertiaTensor μ k 2 * Q 2 j := by
    intro k
    dsimp only [row]
    have ha : ∫ x, (Q k i * inertiaIntegrand x (centerOfMass μ) k 0 * Q 0 j +
          Q k i * inertiaIntegrand x (centerOfMass μ) k 1 * Q 1 j) ∂μ =
        (∫ x, Q k i * inertiaIntegrand x (centerOfMass μ) k 0 * Q 0 j ∂μ) +
          (∫ x, Q k i * inertiaIntegrand x (centerOfMass μ) k 1 * Q 1 j ∂μ) :=
      integral_add (((hInt k 0).const_mul (Q k i)).mul_const (Q 0 j))
        (((hInt k 1).const_mul (Q k i)).mul_const (Q 1 j))
    have hb : ∫ x, row k x ∂μ =
        (∫ x, (Q k i * inertiaIntegrand x (centerOfMass μ) k 0 * Q 0 j +
          Q k i * inertiaIntegrand x (centerOfMass μ) k 1 * Q 1 j) ∂μ) +
          (∫ x, Q k i * inertiaIntegrand x (centerOfMass μ) k 2 * Q 2 j ∂μ) :=
      integral_add ((((hInt k 0).const_mul (Q k i)).mul_const (Q 0 j)).add
        (((hInt k 1).const_mul (Q k i)).mul_const (Q 1 j)))
        (((hInt k 2).const_mul (Q k i)).mul_const (Q 2 j))
    rw [hb, ha]
    simp only [integral_mul_const, integral_const_mul, inertiaTensor_apply_eq_integral hM]
  rw [hrearr, h012, h01, hint_row 0, hint_row 1, hint_row 2]
  ring

/-- Invertibility of the moment of inertia tensor is preserved under $\mathrm{SO}(3)$ frame
changes. -/
theorem isUnit_inertiaTensor_pullbackMeasure {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) {μ : Measure Vec3}
    (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    IsUnit (inertiaTensor (pullbackMeasure Q b μ)) := by
  rw [inertiaTensor_pullbackMeasure hQ b hM hx hInt]
  have hQUnit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (by
    rw [det_eq_one_of_mem_SO3 hQ]; exact isUnit_one)
  have hQTUnit : IsUnit Qᵀ := (Matrix.isUnit_iff_isUnit_det Qᵀ).mpr (by
    rw [Matrix.det_transpose, det_eq_one_of_mem_SO3 hQ]; exact isUnit_one)
  exact (hQTUnit.mul hInv).mul hQUnit

/-- Inverse of the transformed moment of inertia tensor:
$\hat{\boldsymbol{\Theta}}^{-1} = \mathbf{Q}^T \boldsymbol{\Theta}^{-1} \mathbf{Q}$. -/
theorem inertiaTensor_pullbackMeasure_inv {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) {μ : Measure Vec3}
    (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    (inertiaTensor (pullbackMeasure Q b μ))⁻¹ = Qᵀ * (inertiaTensor μ)⁻¹ * Q := by
  rw [inertiaTensor_pullbackMeasure hQ b hM hx hInt]
  refine Matrix.inv_eq_right_inv ?_
  calc
    (Qᵀ * inertiaTensor μ * Q) * (Qᵀ * (inertiaTensor μ)⁻¹ * Q)
      = Qᵀ * (inertiaTensor μ * ((Q * Qᵀ) * (inertiaTensor μ)⁻¹)) * Q := by
        simp only [Matrix.mul_assoc]
    _ = Qᵀ * (inertiaTensor μ * (inertiaTensor μ)⁻¹) * Q := by
        rw [mul_transpose_eq_one_of_mem_SO3 hQ, Matrix.one_mul]
    _ = Qᵀ * 1 * Q := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv)]
    _ = 1 := by
        rw [Matrix.mul_one, transpose_mul_eq_one_of_mem_SO3 hQ]

/-! ### 3. Frame Angular Velocity and Appendix C -/

private lemma hasDerivAt_transpose {Q : ℝ → Mat3} {Qdot : Mat3} {t : ℝ}
    (hQ : HasDerivAt Q Qdot t) :
    HasDerivAt (fun s ↦ (Q s)ᵀ) Qdotᵀ t := by
  have hQ' : ∀ i j, HasDerivAt (fun s ↦ Q s i j) (Qdot i j) t :=
    fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hQ i) j
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  exact hQ' j i

private lemma hasDerivAt_mul {A B : ℝ → Mat3} {Adot Bdot : Mat3} {t : ℝ}
    (hA : HasDerivAt A Adot t) (hB : HasDerivAt B Bdot t) :
    HasDerivAt (fun s ↦ A s * B s) (Adot * B t + A t * Bdot) t := by
  have hA' : ∀ i j, HasDerivAt (fun s ↦ A s i j) (Adot i j) t :=
    fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j
  have hB' : ∀ i j, HasDerivAt (fun s ↦ B s i j) (Bdot i j) t :=
    fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hB i) j
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three]
  convert ((hA' i 0).mul (hB' 0 j) |>.add ((hA' i 1).mul (hB' 1 j))).add
    ((hA' i 2).mul (hB' 2 j)) using 1
  ring

private lemma hasDerivAt_mulVec {A : ℝ → Mat3} {Adot : Mat3} {u : ℝ → Vec3} {udot : Vec3} {t : ℝ}
    (hA : HasDerivAt A Adot t) (hu : HasDerivAt u udot t) :
    HasDerivAt (fun s ↦ A s *ᵥ u s) (Adot *ᵥ u t + A t *ᵥ udot) t := by
  have hA' : ∀ i j, HasDerivAt (fun s ↦ A s i j) (Adot i j) t :=
    fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j
  have hu' : ∀ j, HasDerivAt (fun s ↦ u s j) (udot j) t :=
    fun j ↦ hasDerivAt_pi.mp hu j
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_three]
  convert ((hA' i 0).mul (hu' 0) |>.add ((hA' i 1).mul (hu' 1))).add
    ((hA' i 2).mul (hu' 2)) using 1
  ring

/-- Differentiating the Euclidean frame change
$\mathbf{x}(t) = \mathbf{Q}(t)\mathbf{y}(t) + \mathbf{b}(t)$ with respect to time yields the
velocity transformation law
$\dot{\mathbf{y}}(t) = \mathbf{Q}(t)^T(\mathbf{v}(\mathbf{x}(t), t) -
\dot{\mathbf{Q}}(t)\mathbf{y}(t) - \dot{\mathbf{b}}(t))$. -/
theorem hasDerivAt_frameChange_trajectory {Q : ℝ → Mat3} {Qdot : Mat3}
    {b : ℝ → Vec3} {bdot : Vec3} {x y : ℝ → Vec3} {ydot : Vec3}
    {v : ℝ → Vec3 → Vec3} {t : ℝ}
    (hx_eq : ∀ s, x s = frameChange (Q s) (b s) (y s))
    (hQSO : Q t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ : HasDerivAt Q Qdot t) (hb : HasDerivAt b bdot t)
    (hx : HasDerivAt x (v t (x t)) t) (hy : HasDerivAt y ydot t) :
    ydot = transformedVel (Q t) Qdot (b t) bdot (v t) (y t) := by
  have hx' : HasDerivAt x (Qdot *ᵥ y t + Q t *ᵥ ydot + bdot) t := by
    have hfun : x = fun s ↦ Q s *ᵥ y s + b s := funext fun s ↦ by
      rw [hx_eq s, frameChange_def]
    rw [hfun]
    exact (hasDerivAt_mulVec hQ hy).add hb
  have hderiv : Qdot *ᵥ y t + Q t *ᵥ ydot + bdot = v t (x t) := hx'.unique hx
  have hQydot : Q t *ᵥ ydot = v t (Q t *ᵥ y t + b t) - Qdot *ᵥ y t - bdot := by
    rw [← frameChange_def, ← hx_eq t, ← hderiv]
    abel
  rw [transformedVel_def, ← hQydot, Matrix.mulVec_mulVec,
    transpose_mul_eq_one_of_mem_SO3 hQSO, Matrix.one_mulVec]

/-- Equivalence between the trajectory differential equations
$\dot{\mathbf{x}}(t) = \mathbf{v}(\mathbf{x}(t), t)$ and
$\dot{\mathbf{y}}(t) = \hat{\mathbf{v}}(\mathbf{y}(t), t)$ under the Euclidean frame change
$\mathbf{x}(t) = \mathbf{Q}(t)\mathbf{y}(t) + \mathbf{b}(t)$ when $\mathbf{y}$ is differentiable
at $t$. -/
theorem hasDerivAt_frameChange_trajectory_iff {Q : ℝ → Mat3} {Qdot : Mat3}
    {b : ℝ → Vec3} {bdot : Vec3} {x y : ℝ → Vec3} {v : ℝ → Vec3 → Vec3} {t : ℝ}
    (hx_eq : ∀ s, x s = frameChange (Q s) (b s) (y s))
    (hQSO : Q t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ : HasDerivAt Q Qdot t) (hb : HasDerivAt b bdot t)
    (hy_diff : DifferentiableAt ℝ y t) :
    HasDerivAt x (v t (x t)) t ↔
      HasDerivAt y (transformedVel (Q t) Qdot (b t) bdot (v t) (y t)) t := by
  constructor
  · intro hx
    have hy : HasDerivAt y (deriv y t) t := hy_diff.hasDerivAt
    rwa [hasDerivAt_frameChange_trajectory hx_eq hQSO hQ hb hx hy] at hy
  · intro hy
    have hfun : x = fun s ↦ Q s *ᵥ y s + b s := funext fun s ↦ by
      rw [hx_eq s, frameChange_def]
    have hx' : HasDerivAt x
        (Qdot *ᵥ y t + Q t *ᵥ transformedVel (Q t) Qdot (b t) bdot (v t) (y t) + bdot) t := by
      rw [hfun]
      exact (hasDerivAt_mulVec hQ hy).add hb
    have hvel : Qdot *ᵥ y t + Q t *ᵥ transformedVel (Q t) Qdot (b t) bdot (v t) (y t) + bdot =
        v t (x t) := by
      rw [transformedVel_def, Matrix.mulVec_mulVec, mul_transpose_eq_one_of_mem_SO3 hQSO,
        Matrix.one_mulVec, hx_eq t, frameChange_def]
      abel
    rwa [hvel] at hx'

/-- Differentiating $\mathbf{Q}(t)\mathbf{Q}(t)^T = \mathbf{I}$ yields skew-symmetry
$\dot{\mathbf{Q}}\mathbf{Q}^T + \mathbf{Q}\dot{\mathbf{Q}}^T = \mathbf{0}$. -/
theorem hasDerivAt_mul_transpose_eq_zero {Q : ℝ → Mat3} {Qdot : Mat3} {t : ℝ}
    (hOrth : ∀ s, Q s * (Q s)ᵀ = 1) (hDeriv : HasDerivAt Q Qdot t) :
    Qdot * (Q t)ᵀ + Q t * Qdotᵀ = 0 := by
  have hprod := hasDerivAt_mul hDeriv (hasDerivAt_transpose hDeriv)
  ext i j
  have h1 : HasDerivAt (fun s ↦ (Q s * (Q s)ᵀ) i j) ((Qdot * (Q t)ᵀ + Q t * Qdotᵀ) i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hprod i) j
  have h2 : HasDerivAt (fun s ↦ (Q s * (Q s)ᵀ) i j) 0 t := by
    simpa [hOrth] using hasDerivAt_const t ((1 : Mat3) i j)
  exact h1.unique h2

/-- Every skew-symmetric $3 \times 3$ matrix `M` (`M + Mᵀ = 0`) has a unique dual (axial) vector
`q` satisfying `TauCeti.crossProductMatrix ℝ q = M`. -/
theorem existsUnique_crossProductMatrix_eq_of_skew {M : Mat3} (hSkew : M + Mᵀ = 0) :
    ∃! q : Vec3, TauCeti.crossProductMatrix ℝ q = M := by
  have hEntry : ∀ i j, M j i = -M i j := fun i j ↦ by
    have hij := congr_fun (congr_fun hSkew i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
    linarith
  have hDiag : ∀ i, M i i = 0 := fun i ↦ by
    have hii := hEntry i i
    linarith
  refine ⟨![M 2 1, M 0 2, M 1 0], ?_, ?_⟩
  · ext i j
    have h00 : M 0 0 = 0 := hDiag 0
    have h11 : M 1 1 = 0 := hDiag 1
    have h22 : M 2 2 = 0 := hDiag 2
    have h01 : M 0 1 = -M 1 0 := hEntry 1 0
    have h02 : M 0 2 = -M 2 0 := hEntry 2 0
    have h12 : M 1 2 = -M 2 1 := hEntry 2 1
    fin_cases i <;> fin_cases j <;>
      simp [TauCeti.crossProductMatrix_apply, h00, h11, h22, h01, h02, h12]
  · intro q hq
    ext i
    have hij : ∀ r s, TauCeti.crossProductMatrix ℝ q r s = M r s := fun r s ↦
      congr_fun (congr_fun hq r) s
    fin_cases i
    · simpa [TauCeti.crossProductMatrix_apply] using hij 2 1
    · simpa [TauCeti.crossProductMatrix_apply] using hij 0 2
    · simpa [TauCeti.crossProductMatrix_apply] using hij 1 0

/-- Existence and uniqueness of the frame angular velocity dual vector $\dot{\mathbf{q}}$ solving
$\dot{\mathbf{Q}}\mathbf{Q}^T = \mathrm{crossProductMatrix}(\dot{\mathbf{q}})$ (`eq:qdot_def`). -/
theorem existsUnique_crossProductMatrix_eq_mul_transpose_deriv {Q : ℝ → Mat3} {Qdot : Mat3}
    {t : ℝ} (hOrth : ∀ s, Q s * (Q s)ᵀ = 1) (hDeriv : HasDerivAt Q Qdot t) :
    ∃! qdot : Vec3, TauCeti.crossProductMatrix ℝ qdot = Qdot * (Q t)ᵀ := by
  refine existsUnique_crossProductMatrix_eq_of_skew ?_
  have hzero := hasDerivAt_mul_transpose_eq_zero hOrth hDeriv
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact hzero

/-- Appendix C (`eq:transform omega`): transformation law for the optimal rigid-body angular
velocity vector $\hat{\boldsymbol{\omega}} = \mathbf{Q}^T(\boldsymbol{\omega} - \dot{\mathbf{q}})$,
where $\dot{\mathbf{q}}$ is the axial vector of $\dot{\mathbf{Q}}\mathbf{Q}^T$. -/
theorem optimalAngularVel_transformedVel {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    optimalAngularVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) =
      Qᵀ *ᵥ (optimalAngularVel μ v - qdot) := by
  have hL : angularMomentum (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) =
      Qᵀ *ᵥ (angularMomentum μ v - inertiaTensor μ *ᵥ qdot) := by
    rw [angularMomentum_def, massAvg_pullbackMeasure hQ]
    have hpt : ∀ x : Vec3,
        (frameChangeInv Q b x - centerOfMass (pullbackMeasure Q b μ)) ⨯₃
          (transformedVel Q Qdot b bdot v (frameChangeInv Q b x) -
            meanVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v)) =
        Qᵀ *ᵥ ((x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) -
          inertiaIntegrand x (centerOfMass μ) *ᵥ qdot) := by
      intro x
      have hvel := transformedVel_sub_meanVel hQ Qdot b bdot hM hx hv (frameChangeInv Q b x)
      rw [frameChange_frameChangeInv hQ b x] at hvel
      rw [sub_centerOfMass_pullbackMeasure hQ b hM hx x, hvel,
        Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup (transpose_mem_SO3 hQ),
        map_sub (crossProduct (x - centerOfMass μ)), ← hqdot,
        TauCeti.crossProductMatrix_mulVec, inertiaIntegrand_mulVec x (centerOfMass μ) qdot]
    simp_rw [hpt]
    have hInertiaVecInt : Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) *ᵥ qdot) μ := by
      rw [integrable_pi_iff]
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      exact ((hInt i 0).mul_const _).add ((hInt i 1).mul_const _) |>.add ((hInt i 2).mul_const _)
    rw [pullbackMeasure_real_univ,
      massAvg_mulVec Qᵀ (f := fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) -
        inertiaIntegrand x (centerOfMass μ) *ᵥ qdot) (hCrossInt.sub hInertiaVecInt),
      massAvg_sub (f := fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v))
        (g := fun x ↦ inertiaIntegrand x (centerOfMass μ) *ᵥ qdot) hCrossInt hInertiaVecInt,
      Matrix.mulVec_sub, smul_sub, ← Matrix.mulVec_smul, ← angularMomentum_def,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    congr 2
    ext i
    have hqdotInt := integrable_pi_iff.mp hInertiaVecInt
    simp only [Pi.smul_apply, smul_eq_mul, massAvg_def, eval_integral hqdotInt,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, inertiaTensor_apply]
    have hsum :
        ∫ x, (inertiaIntegrand x (centerOfMass μ) i 0 * qdot 0 +
          inertiaIntegrand x (centerOfMass μ) i 1 * qdot 1 +
          inertiaIntegrand x (centerOfMass μ) i 2 * qdot 2) ∂μ =
        (∫ x, inertiaIntegrand x (centerOfMass μ) i 0 * qdot 0 ∂μ) +
          (∫ x, inertiaIntegrand x (centerOfMass μ) i 1 * qdot 1 ∂μ) +
          (∫ x, inertiaIntegrand x (centerOfMass μ) i 2 * qdot 2 ∂μ) := by
      have ha := integral_add (f := fun x ↦ inertiaIntegrand x (centerOfMass μ) i 0 * qdot 0)
        (g := fun x ↦ inertiaIntegrand x (centerOfMass μ) i 1 * qdot 1)
        ((hInt i 0).mul_const (qdot 0)) ((hInt i 1).mul_const (qdot 1))
      have hb := integral_add
        (f := fun x ↦ inertiaIntegrand x (centerOfMass μ) i 0 * qdot 0 +
          inertiaIntegrand x (centerOfMass μ) i 1 * qdot 1)
        (g := fun x ↦ inertiaIntegrand x (centerOfMass μ) i 2 * qdot 2)
        (((hInt i 0).mul_const (qdot 0)).add ((hInt i 1).mul_const (qdot 1)))
        ((hInt i 2).mul_const (qdot 2))
      exact hb.trans (congrArg (· + ∫ x, inertiaIntegrand x (centerOfMass μ) i 2 * qdot 2 ∂μ) ha)
    rw [hsum, integral_mul_const, integral_mul_const, integral_mul_const]
    ring
  rw [optimalAngularVel_def,
    inertiaTensor_pullbackMeasure_inv hQ b hM hx hInt hInv, hL]
  calc
    (Qᵀ * (inertiaTensor μ)⁻¹ * Q) *ᵥ (Qᵀ *ᵥ (angularMomentum μ v - inertiaTensor μ *ᵥ qdot))
      = ((Qᵀ * (inertiaTensor μ)⁻¹ * Q) * Qᵀ) *ᵥ
          (angularMomentum μ v - inertiaTensor μ *ᵥ qdot) :=
        Matrix.mulVec_mulVec _ _ _
    _ = (Qᵀ * ((inertiaTensor μ)⁻¹ * (Q * Qᵀ))) *ᵥ
          (angularMomentum μ v - inertiaTensor μ *ᵥ qdot) := by
        simp only [Matrix.mul_assoc]
    _ = (Qᵀ * (inertiaTensor μ)⁻¹) *ᵥ
          (angularMomentum μ v - inertiaTensor μ *ᵥ qdot) := by
        rw [mul_transpose_eq_one_of_mem_SO3 hQ, Matrix.mul_one]
    _ = Qᵀ *ᵥ ((inertiaTensor μ)⁻¹ *ᵥ (angularMomentum μ v - inertiaTensor μ *ᵥ qdot)) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = Qᵀ *ᵥ (optimalAngularVel μ v - qdot) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv),
          Matrix.one_mulVec, ← optimalAngularVel_def]

/-! ### 4. Objectivity of the Deformation Velocity and Appendix D -/

/-- Main Theorem 2 (`eq:deformation velocity is objective`, Appendix D `eq:Def velocity is obj`):
the deformation velocity is an objective vector field, transforming as
$\hat{\mathbf{v}}_d(\mathbf{y}) = \mathbf{Q}^T \mathbf{v}_d(\mathbf{Q}\mathbf{y} + \mathbf{b})$. -/
theorem deformationVel_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) (y : Vec3) :
    deformationVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) y =
      Qᵀ *ᵥ deformationVel μ v (Q *ᵥ y + b) := by
  have hy_rel : y - centerOfMass (pullbackMeasure Q b μ) =
      Qᵀ *ᵥ (frameChange Q b y - centerOfMass μ) := by
    have h := sub_centerOfMass_pullbackMeasure hQ b hM hx (frameChange Q b y)
    rwa [frameChangeInv_frameChange hQ b y] at h
  rw [deformationVel_apply,
    transformedVel_sub_meanVel hQ Qdot b bdot hM hx hv y,
    optimalAngularVel_transformedVel hQ hqdot b bdot hM hx hv hInt hCrossInt hInv,
    hy_rel,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup (transpose_mem_SO3 hQ),
    map_sub crossProduct, LinearMap.sub_apply, ← hqdot, TauCeti.crossProductMatrix_mulVec,
    ← Matrix.mulVec_sub, deformationVel_apply, frameChange_def]
  congr 1
  abel

/-! ### 5. Physical Observability in the Co-Moving Frame and Appendix E -/

/-- Predicate asserting that $(\mathbf{Q}_{RB}, \mathbf{b}_{RB})$ solves the co-moving rigid-body
observer system (`eq:specific frame change`) with initial conditions
$\mathbf{Q}_{RB}(t_0) = \mathbf{I}$ and $\mathbf{b}_{RB}(t_0) = \mathbf{0}$. -/
def IsComovingFrame (μ : ℝ → Measure Vec3) (v : ℝ → Vec3 → Vec3)
    (QRB : ℝ → Mat3) (bRB : ℝ → Vec3) (t₀ : ℝ) : Prop :=
  QRB t₀ = 1 ∧
  bRB t₀ = 0 ∧
  (∀ t, HasDerivAt QRB
    (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) * QRB t) t) ∧
  (∀ t, HasDerivAt bRB
    (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ bRB t +
      meanVel (μ t) (v t) -
      TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ
        centerOfMass (μ t)) t)

/-- Unfolding lemma for `IsComovingFrame`. -/
lemma isComovingFrame_def (μ : ℝ → Measure Vec3) (v : ℝ → Vec3 → Vec3)
    (QRB : ℝ → Mat3) (bRB : ℝ → Vec3) (t₀ : ℝ) :
    IsComovingFrame μ v QRB bRB t₀ ↔
      QRB t₀ = 1 ∧
      bRB t₀ = 0 ∧
      (∀ t, HasDerivAt QRB
        (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) * QRB t) t) ∧
      (∀ t, HasDerivAt bRB
        (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ bRB t +
          meanVel (μ t) (v t) -
          TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ
            centerOfMass (μ t)) t) := Iff.rfl

/-- Initial rotation condition $\mathbf{Q}_{RB}(t_0) = \mathbf{I}$. -/
lemma IsComovingFrame.init_QRB {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) : QRB t₀ = 1 := h.1

/-- Initial translation condition $\mathbf{b}_{RB}(t_0) = \mathbf{0}$. -/
lemma IsComovingFrame.init_bRB {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) : bRB t₀ = 0 := h.2.1

/-- Differential equation for $\mathbf{Q}_{RB}(t)$. -/
lemma IsComovingFrame.hasDerivAt_QRB {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ) :
    HasDerivAt QRB
      (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) * QRB t) t :=
  h.2.2.1 t

/-- Differential equation for $\mathbf{b}_{RB}(t)$. -/
lemma IsComovingFrame.hasDerivAt_bRB {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ) :
    HasDerivAt bRB
      (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ bRB t +
        meanVel (μ t) (v t) -
        TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ
          centerOfMass (μ t)) t :=
  h.2.2.2 t

private lemma hasDerivAt_matrix_deriv {f : ℝ → Mat3} {f' : Mat3} {t : ℝ}
    (h : HasDerivAt f f' t) : deriv f t = f' := by
  rw [deriv, h.hasFDerivAt.fderiv]
  simp

private lemma mem_specialOrthogonalGroup_of_hasDerivAt {ω : ℝ → Vec3} {Q : ℝ → Mat3} {t₀ : ℝ}
    (hInit : Q t₀ = 1)
    (hDeriv : ∀ t, HasDerivAt Q (TauCeti.crossProductMatrix ℝ (ω t) * Q t) t) (t : ℝ) :
    Q t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let P : ℝ → Mat3 := fun s ↦ (Q s)ᵀ * Q s
  have hP_deriv : ∀ s, HasDerivAt P 0 s := by
    intro s
    have hd := hasDerivAt_mul (hasDerivAt_transpose (hDeriv s)) (hDeriv s)
    have hzero : (TauCeti.crossProductMatrix ℝ (ω s) * Q s)ᵀ * Q s +
        (Q s)ᵀ * (TauCeti.crossProductMatrix ℝ (ω s) * Q s) = 0 := by
      rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
    rwa [hzero] at hd
  have hOrth : ∀ s, (Q s)ᵀ * Q s = 1 := by
    intro s
    ext i j
    have hij : ∀ r, HasDerivAt (fun τ ↦ P τ i j) 0 r := fun r ↦
      hasDerivAt_pi.mp (hasDerivAt_pi.mp (hP_deriv r) i) j
    have hs := is_const_of_deriv_eq_zero (fun r ↦ (hij r).differentiableAt)
      (fun r ↦ (hij r).deriv) s t₀
    dsimp only [P] at hs
    rw [hInit, Matrix.transpose_one, Matrix.mul_one] at hs
    exact hs
  have hDetSq : ∀ s, (Q s).det ^ 2 = 1 := by
    intro s
    have hdet := congrArg Matrix.det (hOrth s)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
    exact hdet
  have hQ_cont : Continuous Q :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hDeriv s) i) j).continuousAt
  have hDet_cont : Continuous (fun s ↦ (Q s).det) := hQ_cont.matrix_det
  let S : Set ℝ := {s : ℝ | (Q s).det = 1}
  have hS_closed : IsClosed S := isClosed_eq hDet_cont continuous_const
  have hS_compl : Sᶜ = {s : ℝ | (Q s).det = -1} := by
    ext s
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rcases sq_eq_one_iff.mp (hDetSq s) with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hS_open : IsOpen S := by
    rw [← isClosed_compl_iff, hS_compl]
    exact isClosed_eq hDet_cont continuous_const
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hemp | huniv
    · exfalso
      have ht₀ : t₀ ∈ S := by simp [S, hInit]
      rw [hemp] at ht₀
      exact ht₀
    · exact huniv
  have ht_det : (Q t).det = 1 := by
    have ht : t ∈ S := hS_univ ▸ Set.mem_univ t
    exact ht
  exact (Matrix.mem_specialOrthogonalGroup_iff).mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr (hOrth t), ht_det⟩

/-- Since $\boldsymbol{\Omega}(t)$ is skew-symmetric and $\mathbf{Q}_{RB}(t_0) = \mathbf{I}$,
$\mathbf{Q}_{RB}(t) \in \mathrm{SO}(3)$ for all $t \in \mathbb{R}$. -/
theorem IsComovingFrame.mem_specialOrthogonalGroup {μ : ℝ → Measure Vec3}
    {v : ℝ → Vec3 → Vec3} {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ) :
    QRB t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  mem_specialOrthogonalGroup_of_hasDerivAt h.init_QRB h.hasDerivAt_QRB t

/-- Uniqueness of the co-moving observer frame solving (`eq:specific frame change`) with initial
conditions $\mathbf{Q}_{RB}(t_0) = \mathbf{I}$ and $\mathbf{b}_{RB}(t_0) = \mathbf{0}$. -/
theorem isComovingFrame_unique {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB₁ QRB₂ : ℝ → Mat3} {bRB₁ bRB₂ : ℝ → Vec3} {t₀ : ℝ}
    (h₁ : IsComovingFrame μ v QRB₁ bRB₁ t₀) (h₂ : IsComovingFrame μ v QRB₂ bRB₂ t₀) :
    QRB₁ = QRB₂ ∧ bRB₁ = bRB₂ := by
  let Ω : ℝ → Mat3 := fun t ↦ TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t))
  let P : ℝ → Mat3 := fun s ↦ (QRB₁ s)ᵀ * QRB₂ s
  have hP_deriv : ∀ s, HasDerivAt P 0 s := by
    intro s
    have hd := hasDerivAt_mul (hasDerivAt_transpose (h₁.hasDerivAt_QRB s)) (h₂.hasDerivAt_QRB s)
    have hzero : (Ω s * QRB₁ s)ᵀ * QRB₂ s + (QRB₁ s)ᵀ * (Ω s * QRB₂ s) = 0 := by
      dsimp only [Ω]
      rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
    rwa [hzero] at hd
  have hP_eq : ∀ s, (QRB₁ s)ᵀ * QRB₂ s = 1 := by
    intro s
    ext i j
    have hij : ∀ r, HasDerivAt (fun τ ↦ P τ i j) 0 r := fun r ↦
      hasDerivAt_pi.mp (hasDerivAt_pi.mp (hP_deriv r) i) j
    have hs := is_const_of_deriv_eq_zero (fun r ↦ (hij r).differentiableAt)
      (fun r ↦ (hij r).deriv) s t₀
    dsimp only [P] at hs
    rw [h₁.init_QRB, h₂.init_QRB, Matrix.transpose_one, Matrix.mul_one] at hs
    exact hs
  have hQ_eq : QRB₁ = QRB₂ := by
    ext s i j
    have hSO₁ := h₁.mem_specialOrthogonalGroup s
    have hmul : QRB₂ s = QRB₁ s := by
      calc
        QRB₂ s = (QRB₁ s * (QRB₁ s)ᵀ) * QRB₂ s := by
          rw [mul_transpose_eq_one_of_mem_SO3 hSO₁, Matrix.one_mul]
        _ = QRB₁ s * ((QRB₁ s)ᵀ * QRB₂ s) := by rw [Matrix.mul_assoc]
        _ = QRB₁ s := by rw [hP_eq s, Matrix.mul_one]
    rw [hmul]
  let u : ℝ → Vec3 := fun s ↦ (QRB₁ s)ᵀ *ᵥ (bRB₁ s - bRB₂ s)
  have hu_deriv : ∀ s, HasDerivAt u 0 s := by
    intro s
    have hbdiff : HasDerivAt (fun τ ↦ bRB₁ τ - bRB₂ τ) (Ω s *ᵥ (bRB₁ s - bRB₂ s)) s := by
      have hd := (h₁.hasDerivAt_bRB s).sub (h₂.hasDerivAt_bRB s)
      have hsub : (Ω s *ᵥ bRB₁ s + meanVel (μ s) (v s) - Ω s *ᵥ centerOfMass (μ s)) -
          (Ω s *ᵥ bRB₂ s + meanVel (μ s) (v s) - Ω s *ᵥ centerOfMass (μ s)) =
          Ω s *ᵥ (bRB₁ s - bRB₂ s) := by
        rw [Matrix.mulVec_sub]
        abel
      rwa [hsub] at hd
    have hd := hasDerivAt_mulVec (hasDerivAt_transpose (h₁.hasDerivAt_QRB s)) hbdiff
    have hzero : (Ω s * QRB₁ s)ᵀ *ᵥ (bRB₁ s - bRB₂ s) +
        (QRB₁ s)ᵀ *ᵥ (Ω s *ᵥ (bRB₁ s - bRB₂ s)) = 0 := by
      dsimp only [Ω]
      rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.mul_neg,
        Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
    rwa [hzero] at hd
  have hb_eq : bRB₁ = bRB₂ := by
    ext s i
    have hu_zero : u s = 0 := by
      ext j
      have hj : ∀ r, HasDerivAt (fun τ ↦ u τ j) 0 r := fun r ↦
        hasDerivAt_pi.mp (hu_deriv r) j
      have hs := is_const_of_deriv_eq_zero (fun r ↦ (hj r).differentiableAt)
        (fun r ↦ (hj r).deriv) s t₀
      dsimp only [u] at hs
      rw [h₁.init_bRB, h₂.init_bRB, sub_self, Matrix.mulVec_zero] at hs
      exact hs
    have hdiff0 : bRB₁ s - bRB₂ s = 0 := by
      calc
        bRB₁ s - bRB₂ s = (QRB₁ s * (QRB₁ s)ᵀ) *ᵥ (bRB₁ s - bRB₂ s) := by
          rw [mul_transpose_eq_one_of_mem_SO3 (h₁.mem_specialOrthogonalGroup s),
            Matrix.one_mulVec]
        _ = QRB₁ s *ᵥ u s := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hu_zero, Matrix.mulVec_zero]
    exact congr_fun (sub_eq_zero.mp hdiff0) i
  exact ⟨hQ_eq, hb_eq⟩

private noncomputable def matCLM (A : Mat3) : Vec3 →L[ℝ] Vec3 :=
  A.mulVecLin.toContinuousLinearMap

private lemma matCLM_apply (A : Mat3) (x : Vec3) : matCLM A x = A *ᵥ x := rfl

private noncomputable def basisElemCLM (i j : Fin 3) : Vec3 →L[ℝ] Vec3 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).smulRight
    (Pi.single i (1 : ℝ))

private lemma basisElemCLM_apply (i j : Fin 3) (x : Vec3) (k : Fin 3) :
    basisElemCLM i j x k = if k = i then x j else 0 := by
  simp [basisElemCLM, Pi.single_apply, eq_comm]

private lemma continuous_matCLM_comp {M : ℝ → Mat3} (hM : Continuous M) :
    Continuous (fun s ↦ matCLM (M s)) := by
  have hsum : (fun s ↦ matCLM (M s)) = fun s ↦
      ((M s 0 0 • basisElemCLM 0 0 + M s 0 1 • basisElemCLM 0 1 + M s 0 2 • basisElemCLM 0 2) +
       (M s 1 0 • basisElemCLM 1 0 + M s 1 1 • basisElemCLM 1 1 + M s 1 2 • basisElemCLM 1 2)) +
      (M s 2 0 • basisElemCLM 2 0 + M s 2 1 • basisElemCLM 2 1 + M s 2 2 • basisElemCLM 2 2) := by
    ext s x k
    fin_cases k <;>
      simp [matCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, basisElemCLM_apply]
  have hc : ∀ i j, Continuous (fun s ↦ M s i j • basisElemCLM i j) := fun i j ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hM)).smul continuous_const
  rw [hsum]
  exact (((hc 0 0).add (hc 0 1)).add (hc 0 2)).add
    (((hc 1 0).add (hc 1 1)).add (hc 1 2)) |>.add
    (((hc 2 0).add (hc 2 1)).add (hc 2 2))

/-- Global existence of the co-moving observer frame solving (`eq:specific frame change`)
whenever $\boldsymbol{\omega}(t)$, $\bar{\mathbf{v}}(t)$, and $\bar{\mathbf{x}}(t)$ are
continuous in time. -/
theorem exists_isComovingFrame {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    (hω : Continuous (fun t ↦ optimalAngularVel (μ t) (v t)))
    (hvbar : Continuous (fun t ↦ meanVel (μ t) (v t)))
    (hxbar : Continuous (fun t ↦ centerOfMass (μ t))) (t₀ : ℝ) :
    ∃ QRB bRB, IsComovingFrame μ v QRB bRB t₀ := by
  let Ω : ℝ → Mat3 := fun t ↦ TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t))
  have hΩ_cont : Continuous Ω := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hc : ∀ r, Continuous (fun t ↦ optimalAngularVel (μ t) (v t) r) := fun r ↦
      (continuous_apply r).comp hω
    fin_cases i <;> fin_cases j <;> simp only [Ω, TauCeti.crossProductMatrix_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact continuous_const
    · exact (hc 2).neg
    · exact hc 1
    · exact hc 2
    · exact continuous_const
    · exact (hc 0).neg
    · exact (hc 1).neg
    · exact hc 0
    · exact continuous_const
  let p : ℝ → (Vec3 →L[ℝ] Vec3) := fun s ↦ matCLM (Ω (s + t₀))
  have hp_cont : Continuous p := continuous_matCLM_comp (hΩ_cont.comp (continuous_id.add
    continuous_const))
  let QRB : ℝ → Mat3 := fun t ↦
    Matrix.of fun i j ↦ (TauCeti.dysonSeriesLeft p (t - t₀) (Pi.single j 1)) i
  have hQRB_init : QRB t₀ = 1 := by
    ext i j
    simp [QRB, TauCeti.dysonSeriesLeft_zero, Pi.single_apply, Matrix.one_apply]
  have hQRB_deriv : ∀ t, HasDerivAt QRB (Ω t * QRB t) t := by
    intro t
    have hd_dyson : HasDerivAt (fun s ↦ TauCeti.dysonSeriesLeft p (s - t₀))
        ((1 : ℝ) • (p (t - t₀) * TauCeti.dysonSeriesLeft p (t - t₀))) t :=
      HasDerivAt.scomp t (TauCeti.hasDerivAt_dysonSeriesLeft hp_cont (t - t₀))
        ((hasDerivAt_id' t).sub_const t₀)
    have h_entry : ∀ i j,
        HasDerivAt (fun s ↦ QRB s i j) ((Ω t * QRB t) i j) t := by
      intro i j
      have hd_vec := hd_dyson.clm_apply (hasDerivAt_const t (Pi.single j (1 : ℝ)))
      have hd_i := hasDerivAt_pi.mp hd_vec i
      have hder_eq : (((1 : ℝ) • (p (t - t₀) * TauCeti.dysonSeriesLeft p (t - t₀)))
          (Pi.single j 1) + TauCeti.dysonSeriesLeft p (t - t₀) 0) i = (Ω t * QRB t) i j := by
        have hmul_app : (p (t - t₀) * TauCeti.dysonSeriesLeft p (t - t₀)) (Pi.single j 1) =
            matCLM (Ω t) (TauCeti.dysonSeriesLeft p (t - t₀) (Pi.single j 1)) := by
          simp [p, sub_add_cancel]
        simp only [map_zero, Pi.add_apply, Pi.zero_apply, add_zero, one_smul, hmul_app,
          matCLM_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, QRB, Matrix.of_apply]
      rwa [hder_eq] at hd_i
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h_entry i j
  have hQRB_SO : ∀ t, QRB t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_of_hasDerivAt hQRB_init hQRB_deriv
  have hQRB_cont : Continuous QRB :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hQRB_deriv s) i) j).continuousAt
  let f : ℝ → Vec3 := fun t ↦ meanVel (μ t) (v t) - Ω t *ᵥ centerOfMass (μ t)
  have hf_cont : Continuous f := by
    refine hvbar.sub ?_
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine (((continuous_apply 0).comp ((continuous_apply i).comp hΩ_cont)).mul
      ((continuous_apply 0).comp hxbar)).add ?_ |>.add ?_
    · exact ((continuous_apply 1).comp ((continuous_apply i).comp hΩ_cont)).mul
        ((continuous_apply 1).comp hxbar)
    · exact ((continuous_apply 2).comp ((continuous_apply i).comp hΩ_cont)).mul
        ((continuous_apply 2).comp hxbar)
  let g : ℝ → Vec3 := fun s ↦ (QRB s)ᵀ *ᵥ f s
  have hg_cont : Continuous g := by
    rw [continuous_pi_iff]
    intro i
    simp only [g, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three]
    refine (((continuous_apply i).comp ((continuous_apply 0).comp hQRB_cont)).mul
      ((continuous_apply 0).comp hf_cont)).add ?_ |>.add ?_
    · exact ((continuous_apply i).comp ((continuous_apply 1).comp hQRB_cont)).mul
        ((continuous_apply 1).comp hf_cont)
    · exact ((continuous_apply i).comp ((continuous_apply 2).comp hQRB_cont)).mul
        ((continuous_apply 2).comp hf_cont)
  let bRB : ℝ → Vec3 := fun t ↦ QRB t *ᵥ (∫ s in t₀..t, g s)
  have hbRB_init : bRB t₀ = 0 := by
    simp [bRB]
  have hbRB_deriv : ∀ t, HasDerivAt bRB (Ω t *ᵥ bRB t + f t) t := by
    intro t
    have hint : HasDerivAt (fun τ ↦ ∫ s in t₀..τ, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t₀ t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
    have hd := hasDerivAt_mulVec (hQRB_deriv t) hint
    have hEq : (Ω t * QRB t) *ᵥ (∫ s in t₀..t, g s) + QRB t *ᵥ g t = Ω t *ᵥ bRB t + f t := by
      have h1 : (Ω t * QRB t) *ᵥ (∫ s in t₀..t, g s) = Ω t *ᵥ bRB t := by
        simp [bRB, Matrix.mulVec_mulVec]
      have h2 : QRB t *ᵥ g t = f t := by
        dsimp only [g]
        rw [Matrix.mulVec_mulVec, mul_transpose_eq_one_of_mem_SO3 (hQRB_SO t),
          Matrix.one_mulVec]
      rw [h1, h2]
    rwa [hEq] at hd
  refine ⟨QRB, bRB, hQRB_init, hbRB_init, hQRB_deriv, fun t ↦ ?_⟩
  convert hbRB_deriv t using 2
  dsimp only [Ω, f]
  abel

/-- Main Theorem 3, Part 1 (`eq:v hat in special frame`, Appendix E): in the co-moving frame
$(\mathbf{Q}_{RB}, \mathbf{b}_{RB})$, the transformed velocity field equals
$\mathbf{Q}_{RB}(t)^T \mathbf{v}_d(\mathbf{Q}_{RB}(t)\mathbf{y} + \mathbf{b}_{RB}(t), t)$. -/
theorem transformedVel_comoving {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ) (y : Vec3) :
    transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t) y =
      (QRB t)ᵀ *ᵥ deformationVel (μ t) (v t) (QRB t *ᵥ y + bRB t) := by
  rw [hasDerivAt_matrix_deriv (h.hasDerivAt_QRB t), (h.hasDerivAt_bRB t).deriv,
    transformedVel_def, deformationVel_apply]
  congr 1
  rw [(Matrix.mulVec_mulVec _ _ _).symm]
  simp only [TauCeti.crossProductMatrix_mulVec, map_sub (crossProduct _), map_add (crossProduct _)]
  abel

/-- Main Theorem 3, Part 2 (`eq:velocity is the deformation velocity in hat frame`, Appendix E):
in the co-moving frame, the transformed velocity field coincides identically with its own
deformation velocity component: $\hat{\mathbf{v}} = \hat{\mathbf{v}}_d$. -/
theorem transformedVel_eq_deformationVel_comoving {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ)
    (hM : 0 < (μ t).real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) (μ t))
    (hv : Integrable (v t) (μ t))
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass (μ t)) i j) (μ t))
    (hCrossInt : Integrable
      (fun x ↦ (x - centerOfMass (μ t)) ⨯₃ (v t x - meanVel (μ t) (v t))) (μ t))
    (hInv : IsUnit (inertiaTensor (μ t))) (y : Vec3) :
    transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t) y =
      deformationVel (pullbackMeasure (QRB t) (bRB t) (μ t))
        (transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t)) y := by
  have hSO := h.mem_specialOrthogonalGroup t
  have hqdot : TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) =
      (deriv QRB t) * (QRB t)ᵀ := by
    rw [hasDerivAt_matrix_deriv (h.hasDerivAt_QRB t), Matrix.mul_assoc,
      mul_transpose_eq_one_of_mem_SO3 hSO, Matrix.mul_one]
  rw [transformedVel_comoving h t y,
    deformationVel_objective hSO hqdot (bRB t) (deriv bRB t) hM hx hv hInt hCrossInt hInv y]

/-- In the co-moving frame $(\mathbf{Q}_{RB}, \mathbf{b}_{RB})$, the mass-weighted mean
velocity vanishes: $\hat{\bar{\mathbf{v}}} = \mathbf{0}$. -/
theorem meanVel_comoving {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ)
    (hM : 0 < (μ t).real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) (μ t))
    (hv : Integrable (v t) (μ t)) :
    meanVel (pullbackMeasure (QRB t) (bRB t) (μ t))
      (transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t)) = 0 := by
  have hSO := h.mem_specialOrthogonalGroup t
  rw [meanVel_transformedVel hSO (deriv QRB t) (bRB t) (deriv bRB t) hM hx hv,
    hasDerivAt_matrix_deriv (h.hasDerivAt_QRB t), (h.hasDerivAt_bRB t).deriv]
  have hcom := centerOfMass_pullbackMeasure hSO (bRB t) hM hx
  have hzero : meanVel (μ t) (v t) -
      (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) * QRB t) *ᵥ
        centerOfMass (pullbackMeasure (QRB t) (bRB t) (μ t)) -
      (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ bRB t +
        meanVel (μ t) (v t) -
        TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ centerOfMass (μ t)) =
      0 := by
    rw [(Matrix.mulVec_mulVec _ _ _).symm, ← hcom]
    simp only [TauCeti.crossProductMatrix_mulVec, map_add (crossProduct _)]
    abel
  rw [hzero, Matrix.mulVec_zero]

/-- In the co-moving frame $(\mathbf{Q}_{RB}, \mathbf{b}_{RB})$, the optimal rigid-body angular
velocity vanishes: $\hat{\boldsymbol{\omega}} = \mathbf{0}$. -/
theorem optimalAngularVel_comoving {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ)
    (hM : 0 < (μ t).real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) (μ t))
    (hv : Integrable (v t) (μ t))
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass (μ t)) i j) (μ t))
    (hCrossInt : Integrable
      (fun x ↦ (x - centerOfMass (μ t)) ⨯₃ (v t x - meanVel (μ t) (v t))) (μ t))
    (hInv : IsUnit (inertiaTensor (μ t))) :
    optimalAngularVel (pullbackMeasure (QRB t) (bRB t) (μ t))
      (transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t)) = 0 := by
  have hSO := h.mem_specialOrthogonalGroup t
  have hqdot : TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) =
      (deriv QRB t) * (QRB t)ᵀ := by
    rw [hasDerivAt_matrix_deriv (h.hasDerivAt_QRB t), Matrix.mul_assoc,
      mul_transpose_eq_one_of_mem_SO3 hSO, Matrix.mul_one]
  rw [optimalAngularVel_transformedVel hSO hqdot (bRB t) (deriv bRB t) hM hx hv hInt hCrossInt hInv,
    sub_self, Matrix.mulVec_zero]

/-- Smooth trajectory conjugacy (`eq:equivalent deformation velocity ODE`):
a curve $\mathbf{x}(t)$ is a trajectory of $\mathbf{v}$ if and only if
$\mathbf{y}(t) = \mathbf{Q}_{RB}(t)^T(\mathbf{x}(t) - \mathbf{b}_{RB}(t))$ is a trajectory of
$\dot{\mathbf{y}} = \mathbf{Q}_{RB}(t)^T \mathbf{v}_d(\mathbf{Q}_{RB}(t)\mathbf{y} +
\mathbf{b}_{RB}(t), t)$. -/
theorem trajectory_iff_comoving_trajectory {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (x : ℝ → Vec3) :
    let y : ℝ → Vec3 := fun t ↦ (QRB t)ᵀ *ᵥ (x t - bRB t)
    (∀ t, HasDerivAt x (v t (x t)) t) ↔
      (∀ t, HasDerivAt y
        ((QRB t)ᵀ *ᵥ deformationVel (μ t) (v t) (QRB t *ᵥ y t + bRB t)) t) := by
  dsimp only
  have hSO : ∀ t, QRB t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    h.mem_specialOrthogonalGroup
  have hxy : ∀ t, QRB t *ᵥ ((QRB t)ᵀ *ᵥ (x t - bRB t)) + bRB t = x t := by
    intro t
    exact frameChange_frameChangeInv (hSO t) (bRB t) (x t)
  constructor
  · intro hx t
    have hd :
        HasDerivAt (fun s ↦ (QRB s)ᵀ *ᵥ (x s - bRB s))
          ((TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) * QRB t)ᵀ *ᵥ
              (x t - bRB t) +
            (QRB t)ᵀ *ᵥ (v t (x t) -
              (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ bRB t +
                meanVel (μ t) (v t) -
                TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ
                  centerOfMass (μ t)))) t :=
      hasDerivAt_mulVec (hasDerivAt_transpose (h.hasDerivAt_QRB t))
        (HasDerivAt.sub (hx t) (h.hasDerivAt_bRB t))
    have hEq :
        (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) * QRB t)ᵀ *ᵥ
          (x t - bRB t) +
        (QRB t)ᵀ *ᵥ (v t (x t) -
          (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ bRB t +
            meanVel (μ t) (v t) -
            TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ centerOfMass (μ t))) =
        (QRB t)ᵀ *ᵥ deformationVel (μ t) (v t)
          (QRB t *ᵥ ((QRB t)ᵀ *ᵥ (x t - bRB t)) + bRB t) := by
      rw [hxy t, Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix,
        Matrix.mul_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_neg,
        ← Matrix.mulVec_add, deformationVel_apply]
      congr 1
      simp only [TauCeti.crossProductMatrix_mulVec, map_sub (crossProduct _)]
      abel
    rwa [hEq] at hd
  · intro hy
    have hx_eq : x = fun s ↦ QRB s *ᵥ ((QRB s)ᵀ *ᵥ (x s - bRB s)) + bRB s :=
      funext fun s ↦ (hxy s).symm
    rw [hx_eq]
    intro t
    have hd :
        HasDerivAt (fun s ↦ QRB s *ᵥ ((QRB s)ᵀ *ᵥ (x s - bRB s)) + bRB s)
          ((TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) * QRB t) *ᵥ
              ((QRB t)ᵀ *ᵥ (x t - bRB t)) +
            QRB t *ᵥ ((QRB t)ᵀ *ᵥ deformationVel (μ t) (v t)
              (QRB t *ᵥ ((QRB t)ᵀ *ᵥ (x t - bRB t)) + bRB t)) +
            (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ bRB t +
              meanVel (μ t) (v t) -
              TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ
                centerOfMass (μ t))) t :=
      HasDerivAt.add (hasDerivAt_mulVec (h.hasDerivAt_QRB t) (hy t))
        (h.hasDerivAt_bRB t)
    have hEq :
        (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) * QRB t) *ᵥ
          ((QRB t)ᵀ *ᵥ (x t - bRB t)) +
        QRB t *ᵥ ((QRB t)ᵀ *ᵥ deformationVel (μ t) (v t)
          (QRB t *ᵥ ((QRB t)ᵀ *ᵥ (x t - bRB t)) + bRB t)) +
        (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ bRB t +
          meanVel (μ t) (v t) -
          TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ centerOfMass (μ t)) =
        v t (QRB t *ᵥ ((QRB t)ᵀ *ᵥ (x t - bRB t)) + bRB t) := by
      have hterm1 : (TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) * QRB t) *ᵥ
          ((QRB t)ᵀ *ᵥ (x t - bRB t)) =
          TauCeti.crossProductMatrix ℝ (optimalAngularVel (μ t) (v t)) *ᵥ (x t - bRB t) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_transpose_eq_one_of_mem_SO3 (hSO t),
          Matrix.mul_one]
      have hterm2 : QRB t *ᵥ ((QRB t)ᵀ *ᵥ deformationVel (μ t) (v t)
          (QRB t *ᵥ ((QRB t)ᵀ *ᵥ (x t - bRB t)) + bRB t)) =
          deformationVel (μ t) (v t) (x t) := by
        rw [hxy t, Matrix.mulVec_mulVec, mul_transpose_eq_one_of_mem_SO3 (hSO t), Matrix.one_mulVec]
      rw [hterm1, hterm2, hxy t, deformationVel_apply]
      simp only [TauCeti.crossProductMatrix_mulVec, map_sub (crossProduct _)]
      abel
    rwa [hEq] at hd

/-- Counterexample showing that in general there is no conjugacy between trajectories of
$\mathbf{v}$ and trajectories of $\mathbf{v}_d$ (`line 633`): for the rigid rotation
$\mathbf{v}(\mathbf{x}) = \mathbf{e}_3 \times \mathbf{x}$ on the unit cube $[-1, 1]^3$, every
trajectory of $\mathbf{v}_d = \mathbf{0}$ is constant while $\mathbf{v}$ admits non-constant
circular trajectories, so no injective map sends trajectories of $\mathbf{v}$ to trajectories of
$\mathbf{v}_d$. -/
theorem exists_not_conjugate_trajectories_deformationVel :
    ∃ (μ : Measure Vec3) (v : Vec3 → Vec3),
      0 < μ.real Set.univ ∧
      (inertiaTensor μ).PosDef ∧
      Integrable (fun x : Vec3 ↦ x) μ ∧
      Integrable v μ ∧
      (∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ) ∧
      (∃ x : ℝ → Vec3, (∀ t, HasDerivAt x (v (x t)) t) ∧ ¬ (∀ t, x t = x 0)) ∧
      (∀ y : ℝ → Vec3, (∀ t, HasDerivAt y (deformationVel μ v (y t)) t) → ∀ t, y t = y 0) ∧
      ¬ ∃ h : Vec3 → Vec3, Function.Injective h ∧
        ∀ x : ℝ → Vec3, (∀ t, HasDerivAt x (v (x t)) t) →
          ∀ t, HasDerivAt (fun s ↦ h (x s)) (deformationVel μ v (h (x t))) t := by
  let U : Set Vec3 := Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1
  let μ : Measure Vec3 := massMeasure U (fun _ ↦ 1)
  let v : Vec3 → Vec3 := rigidBodyVel 0 0 ![0, 0, 1]
  have hμ_eq : μ = volume.restrict U := by
    simp [μ, massMeasure_def]
  have hU_compact : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hM : 0 < μ.real Set.univ := by
    have hsub : (Set.univ.pi fun _ : Fin 3 ↦ Set.Ioc (-1 : ℝ) 1) ⊆ U :=
      Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self
    have hlt : volume U < ⊤ := hU_compact.measure_lt_top
    have hvol_pos : (0 : ℝ≥0∞) < volume U := by
      have hprod : (0 : ℝ≥0∞) < volume (Set.univ.pi fun _ : Fin 3 ↦ Set.Ioc (-1 : ℝ) 1) := by
        rw [Real.volume_pi_Ioc]
        norm_num
      exact lt_of_lt_of_le hprod (measure_mono hsub)
    rw [hμ_eq, Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hvol_pos.ne' hlt.ne
  have hx : Integrable (fun x : Vec3 ↦ x) μ := by
    rw [hμ_eq]
    exact (continuous_id.continuousOn).integrableOn_compact hU_compact
  have hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ := by
    rw [hμ_eq]
    refine ContinuousOn.integrableOn_compact hU_compact ?_
    exact (Continuous.dotProduct continuous_id continuous_id).continuousOn
  have hv : Integrable v μ := by
    rw [hμ_eq]
    have hvc : Continuous v := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp only [v, rigidBodyVel_def, Pi.add_apply, Pi.zero_apply, zero_add,
        sub_zero, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact (continuous_const.mul (continuous_apply 2)).sub
          (continuous_const.mul (continuous_apply 1))
      · exact (continuous_const.mul (continuous_apply 0)).sub
          (continuous_const.mul (continuous_apply 2))
      · exact (continuous_const.mul (continuous_apply 1)).sub
          (continuous_const.mul (continuous_apply 0))
    exact hvc.continuousOn.integrableOn_compact hU_compact
  have hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ := by
    intro i j
    rw [hμ_eq]
    have hc : Continuous
        (fun x : Vec3 ↦ inertiaIntegrand x (centerOfMass (volume.restrict U)) i j) := by
      simp only [inertiaIntegrand_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      exact (((Continuous.dotProduct (continuous_id.sub continuous_const)
        (continuous_id.sub continuous_const)).mul continuous_const).sub
        (((continuous_apply i).comp (continuous_id.sub continuous_const)).mul
          ((continuous_apply j).comp (continuous_id.sub continuous_const))))
    exact hc.continuousOn.integrableOn_compact hU_compact
  have hPos : (inertiaTensor μ).PosDef := by
    refine inertiaTensor_posDef hM hInt fun ω hω ↦ ?_
    let U₀ : Set Vec3 := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-1 : ℝ) 1
    have hU₀_open : IsOpen U₀ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hU₀_sub : U₀ ⊆ U := Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self
    let S : Set Vec3 := {x | ω ⨯₃ (x - centerOfMass μ) ≠ 0}
    have hS_cont : Continuous (fun x ↦ ω ⨯₃ (x - centerOfMass μ)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp only [cross_apply]
      · exact (continuous_const.mul ((continuous_apply 2).comp
          (continuous_id.sub continuous_const))).sub
          (continuous_const.mul ((continuous_apply 1).comp (continuous_id.sub continuous_const)))
      · exact (continuous_const.mul ((continuous_apply 0).comp
          (continuous_id.sub continuous_const))).sub
          (continuous_const.mul ((continuous_apply 2).comp (continuous_id.sub continuous_const)))
      · exact (continuous_const.mul ((continuous_apply 1).comp
          (continuous_id.sub continuous_const))).sub
          (continuous_const.mul ((continuous_apply 0).comp (continuous_id.sub continuous_const)))
    have hS_open : IsOpen S := isOpen_ne_fun hS_cont continuous_const
    have hne : (U₀ ∩ S).Nonempty := by
      have hj : ∃ j : Fin 3, ω ⨯₃ Pi.single j 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hω
        have h0 := congr_fun (hall 0) 1
        have h1 := congr_fun (hall 0) 2
        have h2 := congr_fun (hall 1) 2
        simp [cross_apply] at h0 h1 h2
        ext i
        fin_cases i <;> simp <;> linarith
      obtain ⟨j, hj⟩ := hj
      let p : Vec3 := (1 / 2 : ℝ) • Pi.single j 1
      have h0_in : (0 : Vec3) ∈ U₀ := by
        intro i _; simp
      have hp_in : p ∈ U₀ := by
        intro i _
        simp only [p, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Set.mem_Ioo]
        split_ifs <;> norm_num
      by_cases h0S : (0 : Vec3) ∈ S
      · exact ⟨0, h0_in, h0S⟩
      · refine ⟨p, hp_in, ?_⟩
        intro hp0
        simp only [S, Set.mem_ofPred_eq, not_not] at h0S hp0
        have hsub : ω ⨯₃ p = 0 := by
          have : p = (p - centerOfMass μ) - (0 - centerOfMass μ) := by abel
          rw [this, map_sub, hp0, h0S, sub_zero]
        apply hj
        have hp_smul : p = (1 / 2 : ℝ) • Pi.single j 1 := rfl
        rw [hp_smul, map_smul, smul_eq_zero] at hsub
        exact hsub.resolve_left (by norm_num)
    have hvol : 0 < volume (U₀ ∩ S) := (hU₀_open.inter hS_open).measure_pos volume hne
    have hsub_meas : volume (U₀ ∩ S) ≤ (volume.restrict U) S := by
      rw [Measure.restrict_apply hS_open.measurableSet, Set.inter_comm]
      exact measure_mono (Set.inter_subset_inter_right S hU₀_sub)
    have hpos_res : 0 < (volume.restrict U) S := lt_of_lt_of_le hvol hsub_meas
    dsimp only [S] at hpos_res
    rw [hμ_eq] at hpos_res ⊢
    exact hpos_res.ne'
  have hvd0 : deformationVel μ v = 0 :=
    deformationVel_rigidBodyVel hM hx hx2 hPos.isUnit 0 0 ![0, 0, 1]
  have hConstTraj :
      ∀ y : ℝ → Vec3, (∀ t, HasDerivAt y (deformationVel μ v (y t)) t) → ∀ t, y t = y 0 := by
    intro y hy t
    ext i
    have hi : ∀ s, HasDerivAt (fun τ ↦ y τ i) 0 s := fun s ↦ by
      have hs := hasDerivAt_pi.mp (hy s) i
      rw [hvd0, Pi.zero_apply] at hs
      exact hs
    exact is_const_of_deriv_eq_zero (fun s ↦ (hi s).differentiableAt) (fun s ↦ (hi s).deriv) t 0
  let x₀ : ℝ → Vec3 := fun t ↦ ![Real.cos t, Real.sin t, 0]
  have hx₀_traj : ∀ t, HasDerivAt x₀ (v (x₀ t)) t := by
    intro t
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · change HasDerivAt (fun s ↦ Real.cos s) (v (x₀ t) 0) t
      have hv0 : v (x₀ t) 0 = -Real.sin t := by
        simp [v, x₀, rigidBodyVel_def, cross_apply]
      rw [hv0]
      exact Real.hasDerivAt_cos t
    · change HasDerivAt (fun s ↦ Real.sin s) (v (x₀ t) 1) t
      have hv1 : v (x₀ t) 1 = Real.cos t := by
        simp [v, x₀, rigidBodyVel_def, cross_apply]
      rw [hv1]
      exact Real.hasDerivAt_sin t
    · change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (v (x₀ t) 2) t
      have hv2 : v (x₀ t) 2 = 0 := by
        simp [v, x₀, rigidBodyVel_def, cross_apply]
      rw [hv2]
      exact hasDerivAt_const t 0
  have hx₀_nonconst : ¬ (∀ t, x₀ t = x₀ 0) := by
    intro hconst
    have hpi := congr_fun (hconst Real.pi) 0
    simp [x₀] at hpi
    norm_num at hpi
  refine ⟨μ, v, hM, hPos, hx, hv, hInt, ⟨x₀, hx₀_traj, hx₀_nonconst⟩, hConstTraj, ?_⟩
  rintro ⟨h, hinj, hconj⟩
  have h_const_hx₀ := hConstTraj (fun s ↦ h (x₀ s)) (hconj x₀ hx₀_traj)
  apply hx₀_nonconst
  intro t
  exact hinj (h_const_hx₀ t)

end Papers.arxiv_2212_06617
