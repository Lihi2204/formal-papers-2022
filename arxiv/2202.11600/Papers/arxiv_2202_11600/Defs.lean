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

public import PaperLib.Geometry.Riemannian.CurveBienergy
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Core Definitions and Geometric Identities for Constrained Riemannian Cubics

Core geometric definitions and preliminary lemmas from Sections 2–4 of
Alexandre Anahory Simoes and Leonardo Colombo,
*Variational problems on Riemannian manifolds with constrained accelerations* (`arXiv:2202.11600`):

1. Clamped endpoint boundary conditions (Eq. (1), `samplepaper.tex:102`) on a Riemannian manifold
   `Q` (`SatisfiesClampedBoundary`), annihilator distribution `constraintDistribution`,
   metric-equivalent constraint vector fields `X_a` via the Riesz musical isomorphism
   (Eq. (3), `metricVectorField`), and fiberwise skew-adjoint bundle operators `S_a : TQ → TQ`
   via the exterior derivative `dμ^a(X, Y) = ⟪S_a(X), Y⟫` (Eq. (4), `constraintBundleOp`).
2. Lemma 1 (`samplepaper.tex:233-239`, `inner_constraintBundleOp_eq_leviCivita_sub` and pointwise
   `inner_constraintBundleOp_apply`): `⟪S_a(X), Y⟫ = ⟪∇_X X_a, Y⟫ - ⟪∇_Y X_a, X⟫` for the
   Levi-Civita connection `∇`.
3. Lemma 2 (`samplepaper.tex:250-253`, `alongCurve_acceleration_eq_iterated_add_curvature`):
   commutation of transverse and longitudinal covariant derivatives along a two-parameter curve
   variation, `D/ds (D²c/dt²) = D²/dt² (∂c/∂s) + R(∂c/∂s, ∂c/∂t) ∂c/∂t`.
4. Pointwise first variation of the acceleration constraint pairing `⟪μ^a(c_s(t)), D²c_s/dt²⟫` at
   `s = 0` (`hasDerivAt_eval_acceleration`).

## Main declarations
* `Papers.«arxiv-2202.11600».SatisfiesClampedBoundary`: boundary conditions on positions and
  velocities at `0` and `T`.
* `Papers.«arxiv-2202.11600».constraintDistribution`: annihilator subbundle `D_q = ⋂_a ker(μ^a_q)`.
* `Papers.«arxiv-2202.11600».metricVectorField`: metric-equivalent vector fields `X_a = ♯(μ^a)`.
* `Papers.«arxiv-2202.11600».constraintBundleOp`: fiberwise linear bundle operators `S_a` defined
  by `⟪S_a(u), v⟫ = dμ^a(u, v)`.
* `Papers.«arxiv-2202.11600».inner_constraintBundleOp_eq_leviCivita_sub`,
  `Papers.«arxiv-2202.11600».inner_constraintBundleOp_apply`: Lemma 1.
* `Papers.«arxiv-2202.11600».alongCurve_acceleration_eq_iterated_add_curvature`: Lemma 2.
* `Papers.«arxiv-2202.11600».hasDerivAt_eval_acceleration`: pointwise `s = 0` derivative of the
  constraint pairing along a smooth curve variation.

## Source correspondence
* `samplepaper.tex`:
  * Eq. (1) (`samplepaper.tex:102`): `SatisfiesClampedBoundary`
  * Eq. (3) (`samplepaper.tex:136`): `metricVectorField`
  * Eq. (4) (`samplepaper.tex:144`): `constraintBundleOp`
  * Lemma 1 (`samplepaper.tex:233-239`): `inner_constraintBundleOp_eq_leviCivita_sub`,
    `inner_constraintBundleOp_apply`
  * Lemma 2 (`samplepaper.tex:250-253`): `alongCurve_acceleration_eq_iterated_add_curvature`
-/

public section

open Bundle CovariantDerivative Filter Manifold Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_11600

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

/-- Boundary condition class `\Omega` (Eq. (1), `samplepaper.tex:102`): a curve `c : ℝ → Q` on
`[0, T]` satisfies `c(0) = q₀`, `c(T) = qT`, `\dot{c}(0) = v₀`, and `\dot{c}(T) = vT` in the total
space of the tangent bundle `TQ`. -/
def SatisfiesClampedBoundary (q₀ qT : Q) (v₀ : TangentSpace I q₀) (vT : TangentSpace I qT)
    (T : ℝ) (c : ℝ → Q) : Prop :=
  c 0 = q₀ ∧ c T = qT ∧
    TotalSpace.mk' E (c 0) (curveVelocity I c 0) = TotalSpace.mk' E q₀ v₀ ∧
    TotalSpace.mk' E (c T) (curveVelocity I c T) = TotalSpace.mk' E qT vT

/-- Unfolding lemma for `SatisfiesClampedBoundary`. -/
theorem satisfiesClampedBoundary_def (q₀ qT : Q) (v₀ : TangentSpace I q₀)
    (vT : TangentSpace I qT) (T : ℝ) (c : ℝ → Q) :
    SatisfiesClampedBoundary I q₀ qT v₀ vT T c ↔
      c 0 = q₀ ∧ c T = qT ∧
        TotalSpace.mk' E (c 0) (curveVelocity I c 0) = TotalSpace.mk' E q₀ v₀ ∧
        TotalSpace.mk' E (c T) (curveVelocity I c T) = TotalSpace.mk' E qT vT :=
  Iff.rfl

/-- Characterization of `SatisfiesClampedBoundary`. -/
@[simp, grind =]
theorem satisfiesClampedBoundary_iff (q₀ qT : Q) (v₀ : TangentSpace I q₀)
    (vT : TangentSpace I qT) (T : ℝ) (c : ℝ → Q) :
    SatisfiesClampedBoundary I q₀ qT v₀ vT T c ↔
      c 0 = q₀ ∧ c T = qT ∧
        TotalSpace.mk' E (c 0) (curveVelocity I c 0) = TotalSpace.mk' E q₀ v₀ ∧
        TotalSpace.mk' E (c T) (curveVelocity I c T) = TotalSpace.mk' E qT vT :=
  Iff.rfl

end Boundary

section Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 1 Q]

/-- The annihilator distribution fiber `D_q = { v ∈ T_q Q | ∀ a, μ^a_q(v) = 0 }` determined by a
family of smooth one-forms `μ : Fin m → SmoothForm I Q ℝ 1`. -/
def constraintDistribution {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (q : Q) :
    Submodule ℝ (TangentSpace I q) :=
  ⨅ a, LinearMap.ker ((μ a).1 q).toAlternatingMap.curryLeft

/-- A tangent vector `v ∈ T_q Q` lies in `constraintDistribution I μ q` iff every constraint
one-form `μ^a` annihilates `v`. -/
@[simp, grind =]
theorem mem_constraintDistribution_iff {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (q : Q)
    (v : TangentSpace I q) :
    v ∈ constraintDistribution I μ q ↔ ∀ a, (μ a).1 q ![v] = 0 := by
  simp only [constraintDistribution, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' fun a ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun f ↦ f ![]) h
    simpa [AlternatingMap.curryLeft_apply_apply] using h0
  · ext w
    have hw : Matrix.vecCons v w = ![v] := by
      ext i; fin_cases i; rfl
    simpa [AlternatingMap.curryLeft_apply_apply, hw] using h

end Distribution

section MusicalAndBundleOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 1 Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]

/-- The metric-equivalent vector field `X_a` (Eq. (3), `samplepaper.tex:136`) associated to the
`a`-th constraint one-form `μ^a`, uniquely characterized by `⟪X_a(q), v⟫ = μ^a_q(v)` via the
fibrewise Fréchet–Riesz equivalence `Riemannian.Tensor.rieszDual`. -/
def metricVectorField {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) (q : Q) :
    TangentSpace I q :=
  Riemannian.Tensor.rieszDual (I := I) q
    ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I q) ℝ (0 : Fin 1)).symm ((μ a).1 q))

/-- Unfolding identity for `metricVectorField`. -/
theorem metricVectorField_def {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) (q : Q) :
    metricVectorField I μ a q =
      Riemannian.Tensor.rieszDual (I := I) q
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I q) ℝ
          (0 : Fin 1)).symm ((μ a).1 q)) := by
  rfl

/-- Characteristic property of `metricVectorField`: `⟪X_a(q), v⟫ = μ^a_q(v)`. -/
@[simp, grind =]
theorem inner_metricVectorField_left {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m)
    (q : Q) (v : TangentSpace I q) :
    inner ℝ (metricVectorField I μ a q) v = (μ a).1 q ![v] := by
  rw [metricVectorField_def, Riemannian.Tensor.inner_rieszDual,
    ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, Matrix.vec_single_eq_const]

/-- Right-hand inner product evaluation of `metricVectorField`: `⟪v, X_a(q)⟫ = μ^a_q(v)`. -/
@[simp, grind =]
theorem inner_metricVectorField_right {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m)
    (q : Q) (v : TangentSpace I q) :
    inner ℝ v (metricVectorField I μ a q) = (μ a).1 q ![v] := by
  rw [real_inner_comm, inner_metricVectorField_left]

/-- Membership in the constraint distribution `D_q` is equivalent to orthogonality to all
metric-equivalent vector fields `X_a(q)`. -/
theorem mem_constraintDistribution_iff_inner_eq_zero {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) (q : Q) (v : TangentSpace I q) :
    v ∈ constraintDistribution I μ q ↔ ∀ a, inner ℝ (metricVectorField I μ a q) v = 0 := by
  simp

/-- The fiberwise linear bundle operator `S_a : T_q Q →L[ℝ] T_q Q` (Eq. (4),
`samplepaper.tex:144`) defined by `⟪S_a(u), v⟫ = dμ^a_q(u, v)`. -/
def constraintBundleOp {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) (q : Q) :
    TangentSpace I q →L[ℝ] TangentSpace I q :=
  ((Riemannian.Tensor.rieszDual (I := I) q).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I q) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap)).comp
    (mextDeriv (μ a).1 q).curryLeft

/-- Unfolding identity for `constraintBundleOp`. -/
theorem constraintBundleOp_def {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) (q : Q) :
    constraintBundleOp I μ a q =
      ((Riemannian.Tensor.rieszDual (I := I) q).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I q) (F := ℝ)
          (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap)).comp
        (mextDeriv (μ a).1 q).curryLeft := by
  rfl

/-- Defining pairing identity `⟪S_a(u), v⟫ = dμ^a_q(u, v)` (Eq. (4), `samplepaper.tex:144`). -/
@[simp, grind =]
theorem inner_constraintBundleOp {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m)
    (q : Q) (u v : TangentSpace I q) :
    inner ℝ (constraintBundleOp I μ a q u) v = mextDeriv (μ a).1 q ![u, v] := by
  simp only [constraintBundleOp_def, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    Riemannian.Tensor.inner_rieszDual]
  change ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I q) ℝ (0 : Fin 1)).symm
    ((mextDeriv (μ a).1 q).curryLeft u)) v = mextDeriv (μ a).1 q ![u, v]
  rw [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, Matrix.vec_single_eq_const,
    ContinuousAlternatingMap.curryLeft_apply_apply]

/-- The fiberwise bundle operator `S_a` is skew-adjoint with respect to the Riemannian metric:
`⟪S_a(u), v⟫ = -⟪u, S_a(v)⟫`. -/
theorem inner_constraintBundleOp_skew {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m)
    (q : Q) (u v : TangentSpace I q) :
    inner ℝ (constraintBundleOp I μ a q u) v = -inner ℝ u (constraintBundleOp I μ a q v) := by
  rw [inner_constraintBundleOp, real_inner_comm (constraintBundleOp I μ a q v) u,
    inner_constraintBundleOp]
  have hs :=
    (mextDeriv (μ a).1 q).map_swap ![v, u] (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  change (mextDeriv (μ a).1 q).toAlternatingMap ![u, v] =
    -(mextDeriv (μ a).1 q).toAlternatingMap ![v, u]
  rw [← hs]; congr 1; ext i; fin_cases i <;> rfl

end MusicalAndBundleOp

section SmoothnessAndLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)]

omit [T2Space Q] in
/-- A smooth constraint one-form `μ^a` induces a smooth metric-equivalent vector field `X_a`. -/
theorem contMDiff_metricVectorField {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) :
    ContMDiff I I.tangent ∞
      (fun q ↦ TotalSpace.mk' E q (metricVectorField I μ a q)) := by
  intro q₀
  have hmem : q₀ ∈ (chartAt H q₀).source := mem_chart_source H q₀
  have hopen : IsOpen (chartAt H q₀).source := (chartAt H q₀).open_source
  let _ : IsManifold I (∞ + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  have hframe : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffAt I I.tangent ∞
        (fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.chartLocalFrame (I := I) q₀ j y)) q₀ :=
    fun j ↦ by
      have hon : ContMDiffOn I I.tangent ∞
          (fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.chartLocalFrame (I := I) q₀ j y))
          (chartAt H q₀).source := by
        simpa only [TangentBundle.trivializationAt_baseSet] using
          Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) q₀ j
      exact hon.contMDiffAt (hopen.mem_nhds hmem)
  have hΦ : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ ((ContinuousAlternatingMap.ofSubsingleton ℝ
          (TangentSpace I y) ℝ (0 : Fin 1)).symm ((μ a).1 y))
            (Riemannian.Tensor.chartLocalFrame (I := I) q₀ j y)) q₀ := fun j ↦ by
    have hev : (fun y ↦ ((ContinuousAlternatingMap.ofSubsingleton ℝ
          (TangentSpace I y) ℝ (0 : Fin 1)).symm ((μ a).1 y))
            (Riemannian.Tensor.chartLocalFrame (I := I) q₀ j y)) =
        fun y ↦ (μ a).1 y (fun _ : Fin 1 ↦ Riemannian.Tensor.chartLocalFrame (I := I) q₀ j y) := by
      funext y
      simp
    rw [hev]
    have hbundle := ((μ a).contMDiff q₀).continuousAlternatingMap_bundle_apply
      (b := id) (fun _ : Fin 1 ↦ hframe j)
    exact (Bundle.contMDiffAt_totalSpace_iff.mp hbundle).2
  exact Riemannian.Tensor.contMDiffAt_rieszDual (I := I) (n := ∞) q₀ hmem hΦ

omit [T2Space Q] in
/-- **Lemma 1** (`samplepaper.tex:233-239`): for smooth vector fields `X, Y` on `Q`,
`⟪S_a(X(q)), Y(q)⟫ = ⟪∇_{X(q)} X_a, Y(q)⟫ - ⟪∇_{Y(q)} X_a, X(q)⟫`. -/
theorem inner_constraintBundleOp_eq_leviCivita_sub {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m)
    {X Y : (q : Q) → TangentSpace I q} (q : Q)
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    inner ℝ (constraintBundleOp I μ a q (X q)) (Y q) =
      inner ℝ (leviCivitaConnection I Q (metricVectorField I μ a) q (X q)) (Y q) -
        inner ℝ (leviCivitaConnection I Q (metricVectorField I μ a) q (Y q)) (X q) := by
  let cov := leviCivitaConnection I Q
  let Xa := metricVectorField I μ a
  have hXa_smooth := contMDiff_metricVectorField I μ a
  have hXa_md : MDiffAt (T% Xa) q := (hXa_smooth q).mdifferentiableAt (by simp)
  have hm : cov.IsMetricCompatible (M := Q) (V := TangentSpace I) :=
    isMetricCompatible_leviCivitaConnection (I := I) (M := Q)
  have htor0 := torsion_leviCivitaConnection_eq_zero I (M := Q)
  have hdμ := mextDeriv_apply_one ((μ a).mdifferentiableAt q) (hV := hX) (hW := hY)
  have hevalY : (fun y ↦ (μ a).1 y ![Y y]) = fun y ↦ inner ℝ (Xa y) (Y y) :=
    funext fun y ↦ (inner_metricVectorField_left I μ a y (Y y)).symm
  have hevalX : (fun y ↦ (μ a).1 y ![X y]) = fun y ↦ inner ℝ (Xa y) (X y) :=
    funext fun y ↦ (inner_metricVectorField_left I μ a y (X y)).symm
  have h1 := hm.mvfderiv_inner_eq X hXa_md hY (x := q)
  have h2 := hm.mvfderiv_inner_eq Y hXa_md hX (x := q)
  have h3 : inner ℝ (Xa q) (cov.torsion q (X q) (Y q)) = 0 := by rw [htor0]; simp
  rw [CovariantDerivative.torsion_apply, inner_sub_right, inner_sub_right] at h3
  · rw [inner_constraintBundleOp, hdμ, hevalY, hevalX,
      ← inner_metricVectorField_left I μ a q (mlieBracket I X Y q), h1, h2]
    dsimp only at h3 ⊢
    linarith
  · exact hX
  · exact hY

/-- Pointwise fiberwise version of **Lemma 1** (`samplepaper.tex:233-239`): for arbitrary tangent
vectors `u, v ∈ T_q Q`, `⟪S_a(u), v⟫ = ⟪∇_u X_a, v⟫ - ⟪∇_v X_a, u⟫`. -/
theorem inner_constraintBundleOp_apply {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) (q : Q) (u v : TangentSpace I q) :
    inner ℝ (constraintBundleOp I μ a q u) v =
      inner ℝ (leviCivitaConnection I Q (metricVectorField I μ a) q u) v -
        inner ℝ (leviCivitaConnection I Q (metricVectorField I μ a) q v) u := by
  let _ : IsManifold I ((⊤ : ℕ∞) + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (⊤ : ℕ∞) E (TangentSpace I : Q → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨X, hX, hXq⟩ := FiberBundle.exists_contMDiff_section_eq I E (⊤ : ℕ∞) u
  obtain ⟨Y, hY, hYq⟩ := FiberBundle.exists_contMDiff_section_eq I E (⊤ : ℕ∞) v
  have h := inner_constraintBundleOp_eq_leviCivita_sub I μ a q
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  simpa only [hXq, hYq] using h

omit [FiniteDimensional ℝ E] [T2Space Q] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
/-- Along a `C^{m+1}` two-parameter family `F : ℝ → ℝ → Q` (`1 ≤ m`), the partial velocity
`(s, t) ↦ ∂F/∂t(s, t)` is `C^m` in the total space `TQ`. -/
theorem contMDiffAt_curveVelocity_snd {m : ℕ} (hm : 1 ≤ m) {F : ℝ → ℝ → Q} {s₀ t₀ : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ((m : ℕ∞) + 1) (fun z : ℝ × ℝ ↦ F z.1 z.2) (s₀, t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent m
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (curveVelocity I (F z.1) z.2)) (s₀, t₀) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ (m : ℕ∞) + 1 := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have hm_le : (m : WithTop ℕ∞) ≤ (m : ℕ∞) + 1 := by exact_mod_cast (by omega : m ≤ m + 1)
  have hm_ne : (m : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let _ : IsManifold I ((m : ℕ∞) + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt E (TangentSpace I) (F s₀ t₀)
  have hbase : F s₀ t₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  set φ : ℝ × ℝ → E := fun z ↦ extChartAt I (F s₀ t₀) (F z.1 z.2)
  have hφ3 : ContDiffAt ℝ ((m : ℕ∞) + 1) φ (s₀, t₀) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (mem_chart_source H (F s₀ t₀))).comp (s₀, t₀) hf)
  have hφ_t : ContDiffAt ℝ m (fun z : ℝ × ℝ ↦ fderiv ℝ φ z (0, 1)) (s₀, t₀) :=
    (hφ3.fderiv_right (m := m) le_rfl).clm_apply contDiffAt_const
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨hf.of_le hm_le,
    contMDiffAt_iff_contDiffAt.mpr (hφ_t.congr_of_eventuallyEq ?_)⟩
  let S3 := {z : ℝ × ℝ |
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ((m : ℕ∞) + 1) (fun z : ℝ × ℝ ↦ F z.1 z.2) z}
  obtain ⟨w₁, hw₁, hφw⟩ := hφ3.contDiffOn (m := 1) hm1 (by simp)
  have hdiff_ev : ∀ᶠ z in 𝓝 (s₀, t₀), DifferentiableAt ℝ φ z :=
    (hφw.differentiableOn one_ne_zero).eventually_differentiableAt hw₁
  obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ := mem_nhds_prod_iff.mp <| Filter.inter_mem
    (Filter.inter_mem ((TauCeti.isOpen_setOfPred_contMDiffAt (by simp)).mem_nhds hf) hdiff_ev)
    (hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase))
  obtain ⟨Uo, hUo_sub, hUo_open, hsUo⟩ := _root_.mem_nhds_iff.mp hU_nhds
  obtain ⟨Vo, hVo_sub, hVo_open, htVo⟩ := _root_.mem_nhds_iff.mp hV_nhds
  have hUVo : Uo ×ˢ Vo ⊆ (S3 ∩ {z : ℝ × ℝ | DifferentiableAt ℝ φ z}) ∩
      {z : ℝ × ℝ | F z.1 z.2 ∈ e.baseSet} := (prod_mono hUo_sub hVo_sub).trans hUV
  filter_upwards [(hUo_open.prod hVo_open).mem_nhds ⟨hsUo, htVo⟩] with z hz
  have hz' := hUVo hz
  have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) I (F z.1) z.2 :=
    ((hz'.1.1.of_le hm_le).comp z.2
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := m) z.1)).contMDiffAt
      ).mdifferentiableAt hm_ne
  have hvel := derivWithin_extChartAt_comp (x := F s₀ t₀) (F z.1) hz'.2 uniqueDiffWithinAt_univ
    (hasMFDerivAt_curveVelocity hcurve).hasMFDerivWithinAt
  rw [derivWithin_univ, Function.comp_def] at hvel
  rw [← (trivializationAt E (TangentSpace I) (F s₀ t₀)).continuousLinearMapAt_apply_of_mem ℝ hz'.2,
    ← hvel]
  exact (hz'.1.2.hasFDerivAt.comp_hasDerivAt z.2 (hasDerivAt_prodMk_right z.1 z.2)).deriv

/-- **Lemma 2** (`samplepaper.tex:250-253`): for a two-parameter variation `F : ℝ → ℝ → Q` that
is `C³` at `(0, t)`,
`D/ds|_{s=0} (D²F_s/dt²)(t) = D²/dt² (∂F/∂s|_{s=0})(t) + R(∂F/∂s|_{s=0}(t), ∂F/∂t(0,t)) ∂F/∂t(0,t)`.
-/
theorem alongCurve_acceleration_eq_iterated_add_curvature {F : ℝ → ℝ → Q} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    alongCurve (leviCivitaConnection I Q) (fun s ↦ F s t)
        (fun s ↦ acceleration (leviCivitaConnection I Q) (F s) t) 0 =
      alongCurve (leviCivitaConnection I Q) (F 0)
          (alongCurve (leviCivitaConnection I Q) (F 0) (variationField I F)) t +
        (leviCivitaConnection I Q).curvatureTensor (F 0 t)
          (variationField I F t) (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) := by
  let cov := leviCivitaConnection I Q
  have htor : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have : IsManifold I (minSmoothness ℝ 2) Q := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, V, _, hVo, h0U, htV, hUV⟩ :=
    isOpen_prod_iff.mp (TauCeti.isOpen_setOfPred_contMDiffAt (by simp)) 0 t hf
  let T : ∀ s r : ℝ, TangentSpace I (F s r) := fun s r ↦ curveVelocity I (F s) r
  have hcomm := alongCurve_alongCurve_sub_alongCurve_alongCurve cov (f := F) (W := T) (u := 0)
    (v := t) (contMDiffAt_curveVelocity_snd I (m := 2) (by norm_num) hf)
  rw [show (fun q ↦ alongCurve cov (F q) (T q) t) = fun q ↦ acceleration cov (F q) t from
    funext fun q ↦ (acceleration_def cov (F q) t).symm] at hcomm
  have hDtDs :
      alongCurve cov (F 0) (fun r ↦ alongCurve cov (fun q ↦ F q r) (fun q ↦ T q r) 0) t =
        alongCurve cov (F 0) (alongCurve cov (F 0) (variationField I F)) t :=
    alongCurve_congr cov (F 0) _ <| by
      filter_upwards [hVo.mem_nhds htV] with r hr
      rw [variationField_def]
      exact (alongCurve_curveVelocity_comm cov htor (f := F) (u := 0) (v := r)
        ((hUV ⟨h0U, hr⟩).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num))).symm
  rw [sub_eq_iff_eq_add.mp hcomm, hDtDs, add_comm, ← variationField_apply F t]

/-- Curvature pair symmetry used in Theorem 1:
`⟪X_a(c(t)), R(δc(t), \dot{c}(t))\dot{c}(t)⟫ = ⟪R(X_a(c(t)), \dot{c}(t))\dot{c}(t), δc(t)⟫`. -/
theorem inner_curvatureTensor_variation_eq {q : Q} (Xa δc v : TangentSpace I q) :
    inner ℝ Xa ((leviCivitaConnection I Q).curvatureTensor q δc v v) =
      inner ℝ ((leviCivitaConnection I Q).curvatureTensor q Xa v v) δc := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := Q)
  calc inner ℝ Xa ((leviCivitaConnection I Q).curvatureTensor q δc v v)
      = inner ℝ ((leviCivitaConnection I Q).curvatureTensor q δc v v) Xa := real_inner_comm _ _
    _ = inner ℝ ((leviCivitaConnection I Q).curvatureTensor q v Xa δc) v :=
          hm.inner_curvatureTensor_swap_pairs (torsion_leviCivitaConnection_eq_zero I) q δc v v Xa
    _ = -inner ℝ (leviCivitaConnection I Q |>.curvatureTensor q v Xa v) δc := by
          rw [hm.inner_curvatureTensor_eq_neg q v Xa δc v, real_inner_comm]
    _ = inner ℝ ((leviCivitaConnection I Q).curvatureTensor q Xa v v) δc := by
          rw [(leviCivitaConnection I Q).curvatureTensor_antisymm q v Xa, LinearMap.neg_apply,
            inner_neg_left, neg_neg]

/-- Pointwise first variation at `s = 0` of `s ↦ μ^a(F_s(t))(D²F_s/dt²(t))` along a `C⁴` curve
variation `F` (Eq. (8)–(15) in the proof of Theorem 1, `samplepaper.tex:281-294`). -/
theorem hasDerivAt_eval_acceleration {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m)
    {F : ℝ → ℝ → Q} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun s ↦ (μ a).1 (F s t) ![acceleration (leviCivitaConnection I Q) (F s) t])
      (inner ℝ (leviCivitaConnection I Q (metricVectorField I μ a) (F 0 t)
            (acceleration (leviCivitaConnection I Q) (F 0) t) -
          constraintBundleOp I μ a (F 0 t) (acceleration (leviCivitaConnection I Q) (F 0) t) +
          (leviCivitaConnection I Q).curvatureTensor (F 0 t)
            (metricVectorField I μ a (F 0 t))
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))
        (variationField I F t) +
        inner ℝ (metricVectorField I μ a (F 0 t))
          (alongCurve (leviCivitaConnection I Q) (F 0)
            (alongCurve (leviCivitaConnection I Q) (F 0) (variationField I F)) t)) 0 := by
  let cov := leviCivitaConnection I Q
  let Xa := metricVectorField I μ a
  let V := variationField I F
  let A₀ := acceleration cov (F 0) t
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := Q)
  have hrew : (fun s ↦ (μ a).1 (F s t) ![acceleration cov (F s) t]) =
      fun s ↦ inner ℝ (Xa (F s t)) (acceleration cov (F s) t) :=
    funext fun s ↦ (inner_metricVectorField_left I μ a (F s t) _).symm
  rw [hrew]
  have hcurve0_c2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun s ↦ F s t) 0 :=
    (hf.of_le (by norm_num)).comp 0
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) t)).contMDiffAt
  have hcurve0 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F s t) 0 :=
    hcurve0_c2.mdifferentiableAt two_ne_zero
  have hXa_c2 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun s ↦ TotalSpace.mk' E (F s t) (Xa (F s t))) 0 :=
    ((contMDiff_metricVectorField I μ a (F 0 t)).of_le (by norm_num)).comp 0 hcurve0_c2
  have hXa_diff :=
    differentiableAt_sectionCoord (fun s ↦ F s t) (fun s ↦ Xa (F s t))
      (hXa_c2.mdifferentiableAt two_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))
  have hA_surf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (acceleration cov (F z.1) z.2)) (0, t) := by
    let e := trivializationAt E (TangentSpace I) (F 0 t)
    have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
    let Γ := christoffelMap (finBasis ℝ E) hcov
    have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
      contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
    let _ : IsManifold I ((⊤ : ℕ∞) + 1) Q := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I ((⊤ : ℕ∞) + 1 + 1) Q := IsManifold.of_le (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ((⊤ : ℕ∞) + 1) E (TangentSpace I : Q → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have hbase : F 0 t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
    set φ : ℝ × ℝ → E := fun z ↦ extChartAt I (F 0 t) (F z.1 z.2)
    have hφ4 : ContDiffAt ℝ 4 φ (0, t) := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (mem_chart_source H (F 0 t))).comp (0, t) hf)
    have hφ_t : ContDiffAt ℝ 3 (fun z : ℝ × ℝ ↦ fderiv ℝ φ z (0, 1)) (0, t) :=
      (hφ4.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
    have hφ_tt : ContDiffAt ℝ 2
        (fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z (0, 1)) (0, t) :=
      (hφ_t.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have hΓ_z : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ Γ (F z.1 z.2)) (0, t) :=
      contMDiffAt_iff_contDiffAt.mp
        ((((contMDiffOn_christoffelMap (n := (⊤ : ℕ∞)) (finBasis ℝ E) hcov).contMDiffAt
          (e.open_baseSet.mem_nhds hbase)).of_le (by simp)).comp (0, t) (hf.of_le (by norm_num)))
    have hcoord : ContDiffAt ℝ 2
        (fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z (0, 1) +
          Γ (F z.1 z.2) (fderiv ℝ φ z (0, 1)) (fderiv ℝ φ z (0, 1))) (0, t) :=
      hφ_tt.add ((hΓ_z.clm_apply (hφ_t.of_le (by norm_num))).clm_apply (hφ_t.of_le (by norm_num)))
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨hf.of_le (by norm_num),
      contMDiffAt_iff_contDiffAt.mpr (hcoord.congr_of_eventuallyEq ?_)⟩
    let S4 := {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) z}
    obtain ⟨w₁, hw₁, hφw⟩ := hφ4.contDiffOn (m := 1) (by norm_num) (by simp)
    obtain ⟨w₂, hw₂, hφtw⟩ := hφ_t.contDiffOn (m := 1) (by norm_num) (by simp)
    have hdiff_ev : ∀ᶠ z in 𝓝 (0, t), DifferentiableAt ℝ φ z ∧
        DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z :=
      ((hφw.differentiableOn one_ne_zero).eventually_differentiableAt hw₁).and
        ((hφtw.differentiableOn one_ne_zero).eventually_differentiableAt hw₂)
    obtain ⟨U, hU_nhds, W, hW_nhds, hUW⟩ := mem_nhds_prod_iff.mp <| Filter.inter_mem
      (Filter.inter_mem ((TauCeti.isOpen_setOfPred_contMDiffAt (by simp)).mem_nhds hf) hdiff_ev)
      (hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase))
    obtain ⟨Uo, hUo_sub, hUo_open, hsUo⟩ := _root_.mem_nhds_iff.mp hU_nhds
    obtain ⟨Wo, hWo_sub, hWo_open, htWo⟩ := _root_.mem_nhds_iff.mp hW_nhds
    have hUW_sub : Uo ×ˢ Wo ⊆ (S4 ∩ {z : ℝ × ℝ | DifferentiableAt ℝ φ z ∧
        DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z}) ∩
        {z : ℝ × ℝ | F z.1 z.2 ∈ e.baseSet} := (prod_mono hUo_sub hWo_sub).trans hUW
    filter_upwards [(hUo_open.prod hWo_open).mem_nhds ⟨hsUo, htWo⟩] with z hz
    have hz' := hUW_sub hz
    have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (F z.1) Wo := fun r hr ↦ by
      have hzr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun w : ℝ × ℝ ↦ F w.1 w.2) (z.1, r) :=
        (hUW_sub (show (z.1, r) ∈ Uo ×ˢ Wo from ⟨hz.1, hr⟩)).1.1
      exact ((hzr.of_le (by norm_num)).comp r
        (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 2) z.1)).contMDiffAt)
        |>.contMDiffWithinAt
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hz'.2,
      ← accelerationWithin_of_mem_nhds cov (F z.1) (hWo_open.mem_nhds hz.2),
      accelerationWithin_eq_symmL cov (F z.1) hWo_open.uniqueDiffOn hcurve hz.2 hz'.2,
      e.continuousLinearMapAt_symmL (R := ℝ) hz'.2]
    have hd1 : derivWithin (extChartAt I (F 0 t) ∘ F z.1) Wo =ᶠ[𝓝 z.2]
        fun r ↦ fderiv ℝ φ (z.1, r) (0, 1) := by
      filter_upwards [hWo_open.mem_nhds hz.2] with r hr
      rw [derivWithin_of_mem_nhds (hWo_open.mem_nhds hr), Function.comp_def]
      exact ((hUW_sub (show (z.1, r) ∈ Uo ×ˢ Wo from ⟨hz.1, hr⟩)).1.2.1.hasFDerivAt.comp_hasDerivAt
        r (hasDerivAt_prodMk_right z.1 r)).deriv
    have hpathz : HasDerivAt (fun q : ℝ ↦ (z.1, q)) (0, 1) z.2 :=
      hasDerivAt_prodMk_right z.1 z.2
    have hd0 : derivWithin (extChartAt I (F 0 t) ∘ F z.1) Wo z.2 = fderiv ℝ φ z (0, 1) := by
      rw [derivWithin_of_mem_nhds (hWo_open.mem_nhds hz.2), Function.comp_def]
      exact (hz'.1.2.1.hasFDerivAt.comp_hasDerivAt z.2 hpathz).deriv
    have hd2 : deriv (fun r ↦ fderiv ℝ φ (z.1, r) (0, 1)) z.2 =
        fderiv ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z (0, 1) :=
      (HasFDerivAt.comp_hasDerivAt (f := fun q : ℝ ↦ (z.1, q)) z.2 hz'.1.2.2.hasFDerivAt
        hpathz).deriv
    rw [derivWithin_of_mem_nhds (hWo_open.mem_nhds hz.2), hd1.deriv_eq, hd2, hd0]
  have hA_diff :=
    differentiableAt_sectionCoord (fun s ↦ F s t) (fun s ↦ acceleration cov (F s) t)
      ((hA_surf.comp 0 (contMDiff_iff_contDiff.mpr
        (contDiff_prodMk_left (n := 2) t)).contMDiffAt).mdifferentiableAt two_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))
  have hprod := hm.hasDerivAt_inner_alongCurve hcurve0 hXa_diff hA_diff
  have hpull := alongCurve_pullback cov (fun s ↦ F s t) Xa (hasMFDerivAt_curveVelocity hcurve0)
    ((contMDiff_metricVectorField I μ a (F 0 t)).mdifferentiableAt (by simp))
  have hlem1 := inner_constraintBundleOp_apply I μ a (F 0 t) A₀ (V t)
  have hlem2 := alongCurve_acceleration_eq_iterated_add_curvature I (hf.of_le (by norm_num))
  have hcurv := inner_curvatureTensor_variation_eq I (Xa (F 0 t)) (V t) (curveVelocity I (F 0) t)
  refine hprod.congr_deriv ?_
  rw [hpull, ← variationField_apply F t, hlem2, inner_add_right, hcurv]
  have h1 : inner ℝ (cov Xa (F 0 t) (V t)) A₀ =
      inner ℝ (cov Xa (F 0 t) A₀ - constraintBundleOp I μ a (F 0 t) A₀) (V t) := by
    rw [inner_sub_left, hlem1]
    ring
  rw [h1, add_comm (inner ℝ (Xa (F 0 t)) _), ← add_assoc, ← inner_add_left]

omit [T2Space Q] in
/-- Along a curve `γ : ℝ → Q` and a section `W : ∀ r, TangentSpace I (γ r)` whose total-space
lift is continuous at `r₀`, the image `r ↦ constraintBundleOp I μ a (γ r) (W r)` is continuous in
`TQ` at `r₀`. -/
theorem continuousAt_constraintBundleOp_sectionAlong {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m)
    {γ : ℝ → Q} {W : ∀ r : ℝ, TangentSpace I (γ r)} {r₀ : ℝ}
    (hγ : ContinuousAt γ r₀)
    (hW : ContinuousAt (fun r ↦ TotalSpace.mk' E (γ r) (W r)) r₀) :
    ContinuousAt
      (fun r ↦ TotalSpace.mk' E (γ r) (constraintBundleOp I μ a (γ r) (W r))) r₀ := by
  let q₀ := γ r₀
  have hmem : q₀ ∈ (chartAt H q₀).source := mem_chart_source H q₀
  have hopen : IsOpen (chartAt H q₀).source := (chartAt H q₀).open_source
  let _ : IsManifold I (0 + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : Q ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let frame : Fin (Module.finrank ℝ E) → ∀ y : Q, TangentSpace I y :=
    fun j y ↦ Riemannian.Tensor.chartLocalFrame (I := I) q₀ j y
  let Ginv : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ → ℝ :=
    fun i j r ↦ Riemannian.Tensor.chartInvGramMatrix (I := I) q₀ (γ r) i j
  let Dμ : Fin (Module.finrank ℝ E) → ℝ → ℝ :=
    fun j r ↦ mextDeriv (μ a).1 (γ r) ![W r, frame j (γ r)]
  have hframe : ∀ j : Fin (Module.finrank ℝ E),
      ContinuousAt (fun r ↦ TotalSpace.mk' E (γ r) (frame j (γ r))) r₀ := fun j ↦ by
    have hon : ContMDiffOn I I.tangent 0
        (fun y ↦ TotalSpace.mk' E y (frame j y)) (chartAt H q₀).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := 0) q₀ j
    exact (hon.contMDiffAt (hopen.mem_nhds hmem)).continuousAt.comp hγ
  have hGinv : ∀ i j : Fin (Module.finrank ℝ E), ContinuousAt (Ginv i j) r₀ := fun i j ↦ by
    have hon : ContMDiffOn I 𝓘(ℝ) 0
        (fun y ↦ Riemannian.Tensor.chartInvGramMatrix (I := I) q₀ y i j)
        (chartAt H q₀).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 0) q₀ i j
    exact (hon.contMDiffAt (hopen.mem_nhds hmem)).continuousAt.comp hγ
  have hdμ : ∀ j : Fin (Module.finrank ℝ E), ContinuousAt (Dμ j) r₀ := fun j ↦ by
    dsimp only [Dμ]
    simp only [← mextDerivₗ_apply]
    exact ((mextDerivₗ (I := I) 1 (μ a)).isSmoothForm.of_le (by simp)).tendsto_apply
      (v := fun r ↦ ![W r, frame j (γ r)])
      (v₀ := ![W r₀, frame j (γ r₀)]) hγ fun i ↦ by
      fin_cases i
      · exact hW
      · exact hframe j
  have hcoeff : ∀ i : Fin (Module.finrank ℝ E),
      ContinuousAt (fun r ↦ ∑ j, Ginv i j r * Dμ j r) r₀ := fun i ↦ by
    have hcoeff_set : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        ContinuousAt (fun r ↦ ∑ j ∈ s, Ginv i j r * Dμ j r) r₀ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert j s hj ih =>
        have hstep : ContinuousAt (fun r ↦ Ginv i j r * Dμ j r + ∑ k ∈ s, Ginv i k r * Dμ k r) r₀ :=
          ((hGinv i j).mul (hdμ j)).add ih
        exact hstep.congr (Eventually.of_forall fun r ↦ by dsimp only; rw [Finset.sum_insert hj])
    exact hcoeff_set Finset.univ
  have hev : (fun r ↦ TotalSpace.mk' E (γ r) (constraintBundleOp I μ a (γ r) (W r))) =ᶠ[𝓝 r₀]
      fun r ↦ TotalSpace.mk' E (γ r)
        (∑ i, (∑ j, Ginv i j r * Dμ j r) • frame i (γ r)) := by
    filter_upwards [hγ.preimage_mem_nhds (hopen.mem_nhds hmem)] with r hr
    congr 1
    change Riemannian.Tensor.rieszDual (I := I) (γ r) _ = _
    rw [Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := I) q₀ hr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Ginv, Dμ, frame]
    congr 2
    ext j
    congr 1
    simp [Matrix.vec_single_eq_const]
  refine ContinuousAt.congr_of_eventuallyEq ?_ hev
  let e := trivializationAt E (TangentSpace I) q₀
  have hbase : q₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q₀
  have hframe_coord : ∀ i : Fin (Module.finrank ℝ E),
      ContinuousAt (fun r ↦ (e (TotalSpace.mk' E (γ r) (frame i (γ r)))).2) r₀ := fun i ↦
    ContinuousAt.snd
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr hbase))).comp
        (hframe i))
  have hsum_coord : ContinuousAt
      (fun r ↦ ∑ i, (∑ j, Ginv i j r * Dμ j r) •
        (e (TotalSpace.mk' E (γ r) (frame i (γ r)))).2) r₀ := by
    have hsum_set : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        ContinuousAt (fun r ↦ ∑ i ∈ s, (∑ j, Ginv i j r * Dμ j r) •
          (e (TotalSpace.mk' E (γ r) (frame i (γ r)))).2) r₀ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert i s hi ih =>
        have hstep : ContinuousAt
            (fun r ↦ (∑ j, Ginv i j r * Dμ j r) •
                (e (TotalSpace.mk' E (γ r) (frame i (γ r)))).2 +
              ∑ k ∈ s, (∑ j, Ginv k j r * Dμ j r) •
                (e (TotalSpace.mk' E (γ r) (frame k (γ r)))).2) r₀ :=
          ((hcoeff i).smul (hframe_coord i)).add ih
        exact hstep.congr (Eventually.of_forall fun r ↦ by dsimp only; rw [Finset.sum_insert hi])
    exact hsum_set Finset.univ
  have hback : (fun r ↦ TotalSpace.mk' E (γ r)
      (e.symmL ℝ (γ r) (∑ i, (∑ j, Ginv i j r * Dμ j r) •
        (e (TotalSpace.mk' E (γ r) (frame i (γ r)))).2)))
      =ᶠ[𝓝 r₀]
      fun r ↦ TotalSpace.mk' E (γ r)
        (∑ i, (∑ j, Ginv i j r * Dμ j r) • frame i (γ r)) := by
    filter_upwards [hγ.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)] with r hr
    congr 1
    have hlin : (e (TotalSpace.mk' E (γ r)
        (∑ i, (∑ j, Ginv i j r * Dμ j r) • frame i (γ r)))).2 =
        ∑ i, (∑ j, Ginv i j r * Dμ j r) •
          (e (TotalSpace.mk' E (γ r) (frame i (γ r)))).2 := by
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hr, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, e.continuousLinearMapAt_apply_of_mem ℝ hr]
    rw [← hlin, ← e.continuousLinearMapAt_apply_of_mem ℝ hr,
      e.symmL_continuousLinearMapAt (R := ℝ) hr]
  refine ContinuousAt.congr_of_eventuallyEq ?_ hback.symm
  refine ContinuousAt.congr_of_eventuallyEq
    ((e.continuousOn_symm.continuousAt
      ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hbase, trivial⟩)).comp
      (hγ.prodMk hsum_coord)) ?_
  filter_upwards [hγ.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)] with r hr
  simp only [Function.comp_def, e.symmL_apply (R := ℝ) hr]

end SmoothnessAndLemmas

end Papers.arxiv_2202_11600
