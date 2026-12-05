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

public import Papers.arxiv_2202_11600.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Energy

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Papers.arxiv_2202_11600.SectionAlong
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Variational Problems with Linear Constraints on Covariant Accelerations (Sections 3 and 4)

Formalizes Sections 3 (`\label{lin:acceleration:sec}`) and 4 (`\label{Obs:avoidance:sec}`) of
Alexandre Anahory Simoes and Leonardo Colombo,
*Variational problems on Riemannian manifolds with constrained accelerations* (`arXiv:2202.11600`):

1. Linear covariant acceleration constraints `\eqref{Cov:accel:constraints}`
   (`SatisfiesAccelerationConstraints`,
   `satisfiesAccelerationConstraints_iff_mem_constraintDistribution`),
   orthonormal distribution frames (`IsOrthonormalDistributionFrame`), and equivalence with
   underactuated affine-connection control systems
   (`satisfiesAccelerationConstraints_iff_exists_control`,
   `satisfiesAccelerationConstraints_iff_existsUnique_control`,
   `curveBienergy_eq_half_integral_controlNormSq`).
2. Augmented acceleration-constrained bienergy functional (`augmentedAccelerationBienergy`),
   normal extremality (`IsAccelerationConstraintNormalExtremal`), first variation formula
   (`hasDerivAt_integral_accelerationConstraint`, `hasDerivAt_augmentedAccelerationBienergy`),
   and **Theorem 1** (`\label{main:theorem}`, `normalExtremal_acceleration_el`,
   `isAccelerationConstraintNormalExtremal_iff`).
3. Section 4 obstacle avoidance (`augmentedAccelerationObstacleEnergy`,
   `IsAccelerationObstacleNormalExtremal`, `hasDerivAt_augmentedAccelerationObstacleEnergy`,
   `normalExtremal_accelerationObstacle_el`, `isAccelerationObstacleNormalExtremal_iff`).
4. Curved Riemannian intended-domain witness on the round unit 2-sphere `S²`
   (`exists_sphereTwo_accelerationConstraintNormalExtremal`) under standard Lean axioms.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_11600

section AccelerationDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 2 Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I 1 E (fun q : Q ↦ TangentSpace I q)]

/-- Linear constraints on covariant accelerations (`\eqref{Cov:accel:constraints}`):
`μ^a(c(t))(D²c/dt²) = 0` for every `a : Fin m` and `t ∈ [0, T]`. -/
def SatisfiesAccelerationConstraints {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (T : ℝ) : Prop :=
  ∀ (a : Fin m) (t : ℝ), t ∈ Icc 0 T →
    (μ a).1 (c t) ![acceleration (leviCivitaConnection I Q) c t] = 0

/-- Unfolding lemma for `SatisfiesAccelerationConstraints`. -/
theorem satisfiesAccelerationConstraints_def {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (T : ℝ) :
    SatisfiesAccelerationConstraints I μ c T ↔
      ∀ (a : Fin m) (t : ℝ), t ∈ Icc 0 T →
        (μ a).1 (c t) ![acceleration (leviCivitaConnection I Q) c t] = 0 :=
  Iff.rfl

/-- Characterization of `SatisfiesAccelerationConstraints`. -/
@[simp, grind =]
theorem satisfiesAccelerationConstraints_iff {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (T : ℝ) :
    SatisfiesAccelerationConstraints I μ c T ↔
      ∀ (a : Fin m) (t : ℝ), t ∈ Icc 0 T →
        (μ a).1 (c t) ![acceleration (leviCivitaConnection I Q) c t] = 0 :=
  Iff.rfl

/-- A curve satisfies the linear acceleration constraints on `[0, T]` iff its covariant
acceleration lies in `constraintDistribution I μ (c t)` for every `t ∈ [0, T]`. -/
theorem satisfiesAccelerationConstraints_iff_mem_constraintDistribution {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) (c : ℝ → Q) (T : ℝ) :
    SatisfiesAccelerationConstraints I μ c T ↔
      ∀ t ∈ Icc 0 T,
        acceleration (leviCivitaConnection I Q) c t ∈ constraintDistribution I μ (c t) := by
  simp only [satisfiesAccelerationConstraints_iff, mem_constraintDistribution_iff]
  exact ⟨fun h t ht a ↦ h a t ht, fun h a t ht ↦ h t ht a⟩

/-- An orthonormal reference frame `{Y_1, ..., Y_k}` spanning the constraint distribution
`constraintDistribution I μ` pointwise on `Q` (Section 3, lines 196–202). -/
structure IsOrthonormalDistributionFrame {m k : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (Y : Fin k → ∀ q : Q, TangentSpace I q) : Prop where
  /-- Each frame vector field lies in the constraint distribution `D_q`. -/
  mem_distribution : ∀ (i : Fin k) (q : Q), Y i q ∈ constraintDistribution I μ q
  /-- At every point `q : Q`, the frame vectors `{Y_i(q)}` are orthonormal. -/
  orthonormal : ∀ q : Q, Orthonormal ℝ (fun i : Fin k ↦ Y i q)
  /-- Every vector in `D_q` is a linear combination of `{Y_i(q)}`. -/
  span_eq : ∀ (q : Q) (v : TangentSpace I q),
    v ∈ constraintDistribution I μ q → ∃ u : Fin k → ℝ, v = ∑ i : Fin k, u i • Y i q

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I 1 E (fun q : Q ↦ TangentSpace I q)] in
private theorem orthonormalFrame_coord_eq {m k : ℕ} {μ : Fin m → SmoothForm I Q ℝ 1}
    {Y : Fin k → ∀ q : Q, TangentSpace I q} (hY : IsOrthonormalDistributionFrame I μ Y)
    {q : Q} {v : TangentSpace I q} {u : Fin k → ℝ}
    (hv : v = ∑ i : Fin k, u i • Y i q) (j : Fin k) : inner ℝ v (Y j q) = u j := by
  rw [hv, sum_inner]
  simp only [real_inner_smul_left, orthonormal_iff_ite.mp (hY.orthonormal q), mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I 1 E (fun q : Q ↦ TangentSpace I q)] in
private theorem orthonormalFrame_norm_sq {m k : ℕ} {μ : Fin m → SmoothForm I Q ℝ 1}
    {Y : Fin k → ∀ q : Q, TangentSpace I q} (hY : IsOrthonormalDistributionFrame I μ Y)
    (q : Q) (u : Fin k → ℝ) : ‖∑ i : Fin k, u i • Y i q‖ ^ 2 = ∑ i : Fin k, (u i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_comm,
    orthonormalFrame_coord_eq I hY (v := ∑ j : Fin k, u j • Y j q) rfl i, sq]

/-- **Affine-connection control equivalence (Section 3, lines 196–202)**: given an orthonormal
frame `{Y_i}` of the constraint distribution `D`, a curve `c` satisfies the linear acceleration
constraints on `[0, T]` iff there exist control functions `u : Fin k → ℝ → ℝ` (explicitly given by
`u i t = ⟪D²c/dt²(t), Y_i(c(t))⟫`) such that `D²c/dt²(t) = ∑_i u^i(t) Y_i(c(t))`. -/
theorem satisfiesAccelerationConstraints_iff_exists_control {m k : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {Y : Fin k → ∀ q : Q, TangentSpace I q}
    (hY : IsOrthonormalDistributionFrame I μ Y) (c : ℝ → Q) (T : ℝ) :
    SatisfiesAccelerationConstraints I μ c T ↔
      ∃ u : Fin k → ℝ → ℝ, ∀ t ∈ Icc 0 T,
        acceleration (leviCivitaConnection I Q) c t = ∑ i : Fin k, u i t • Y i (c t) := by
  rw [satisfiesAccelerationConstraints_iff_mem_constraintDistribution]
  refine ⟨fun hc ↦ ⟨fun i t ↦ inner ℝ (acceleration (leviCivitaConnection I Q) c t) (Y i (c t)),
    fun t ht ↦ ?_⟩, fun ⟨u, hu⟩ t ht ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hY.span_eq (c t) (acceleration (leviCivitaConnection I Q) c t) (hc t ht)
    rw [hu₀]; exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only; rw [orthonormalFrame_coord_eq I hY hu₀ i]
  · rw [hu t ht]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (u i t) (hY.mem_distribution i (c t))

/-- Pointwise unique-control equivalence for an orthonormal distribution frame `{Y_i}`:
`c` satisfies the linear acceleration constraints on `[0, T]` iff at every `t ∈ [0, T]` there exists
a unique control vector `u ∈ ℝ^k` with `D²c/dt²(t) = ∑_i u^i Y_i(c(t))`. -/
theorem satisfiesAccelerationConstraints_iff_existsUnique_control {m k : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {Y : Fin k → ∀ q : Q, TangentSpace I q}
    (hY : IsOrthonormalDistributionFrame I μ Y) (c : ℝ → Q) (T : ℝ) :
    SatisfiesAccelerationConstraints I μ c T ↔
      ∀ t ∈ Icc 0 T, ∃! u : Fin k → ℝ,
        acceleration (leviCivitaConnection I Q) c t = ∑ i : Fin k, u i • Y i (c t) := by
  rw [satisfiesAccelerationConstraints_iff_mem_constraintDistribution]
  refine ⟨fun hc t ht ↦ ?_, fun huniq t ht ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hY.span_eq (c t) (acceleration (leviCivitaConnection I Q) c t) (hc t ht)
    exact ⟨u₀, hu₀, fun u' hu' ↦ funext fun i ↦ by
      rw [← orthonormalFrame_coord_eq I hY hu' i, orthonormalFrame_coord_eq I hY hu₀ i]⟩
  · obtain ⟨u, hu, _⟩ := huniq t ht; rw [hu]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (u i) (hY.mem_distribution i (c t))

/-- Along an affine-connection control trajectory `D²c/dt²(t) = ∑_i u^i(t) Y_i(c(t))` in an
orthonormal distribution frame `{Y_i}` on `[0, T]` (`0 ≤ T`), the curve bienergy equals the
control quadratic cost `∫_0^T (1/2) ∑_i (u^i(t))² dt` (Section 3, line 198). -/
theorem curveBienergy_eq_half_integral_controlNormSq {m k : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {Y : Fin k → ∀ q : Q, TangentSpace I q}
    (hY : IsOrthonormalDistributionFrame I μ Y) {c : ℝ → Q} {u : Fin k → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T,
      acceleration (leviCivitaConnection I Q) c t = ∑ i : Fin k, u i t • Y i (c t)) :
    curveBienergy I c 0 T = ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * ∑ i : Fin k, (u i t) ^ 2 := by
  rw [curveBienergy_def, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht; rw [hu t ht, orthonormalFrame_norm_sq I hY, div_eq_mul_inv]; ring

/-- The augmented bienergy functional with Lagrange multipliers `λ_a : ℝ → ℝ` for covariant
acceleration constraints (`\mathcal{J}` in Theorem 1, line 269):
`∫_0^T (½ ‖D²c/dt²‖² + ∑_a λ_a(t) μ^a(c(t))(D²c/dt²)) dt`. -/
def augmentedAccelerationBienergy {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) : ℝ :=
  curveBienergy I c 0 T +
    ∫ t in (0 : ℝ)..T, ∑ a : Fin m,
      lam a t * (μ a).1 (c t) ![acceleration (leviCivitaConnection I Q) c t]

/-- Unfolding lemma for `augmentedAccelerationBienergy`. -/
theorem augmentedAccelerationBienergy_def {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) :
    augmentedAccelerationBienergy I μ c lam T =
      curveBienergy I c 0 T +
        ∫ t in (0 : ℝ)..T, ∑ a : Fin m,
          lam a t * (μ a).1 (c t) ![acceleration (leviCivitaConnection I Q) c t] :=
  rfl

/-- The potential- and acceleration-constrained functional of Section 4
(`\label{Obs:avoidance:sec}`):
`∫_0^T (½ (‖D²c/dt²‖² + σ ‖\dot{c}‖² + V(c(t))) + ∑_a λ_a(t) μ^a(c(t))(D²c/dt²)) dt`. -/
def augmentedAccelerationObstacleEnergy {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (σ : ℝ) (V : Q → ℝ) (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) : ℝ :=
  curveBienergy I c 0 T + σ * energy I c 0 T +
    (∫ t in (0 : ℝ)..T, V (c t)) / 2 +
    ∫ t in (0 : ℝ)..T, ∑ a : Fin m,
      lam a t * (μ a).1 (c t) ![acceleration (leviCivitaConnection I Q) c t]

/-- Unfolding lemma for `augmentedAccelerationObstacleEnergy`. -/
theorem augmentedAccelerationObstacleEnergy_def {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (σ : ℝ) (V : Q → ℝ) (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) :
    augmentedAccelerationObstacleEnergy I μ σ V c lam T =
      curveBienergy I c 0 T + σ * energy I c 0 T +
        (∫ t in (0 : ℝ)..T, V (c t)) / 2 +
        ∫ t in (0 : ℝ)..T, ∑ a : Fin m,
          lam a t * (μ a).1 (c t) ![acceleration (leviCivitaConnection I Q) c t] :=
  rfl

end AccelerationDefs

section AccelerationVariational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)]

/-- A pair `(c, λ)` is a **normal extremal** of the acceleration-constrained bienergy problem on
`[0, T]` when `c` is `C⁴` on `[0, T]`, `λ_a` is `C²` on `[0, T]`, and `(c, λ)` is stationary
for `augmentedAccelerationBienergy` under all `C⁴` clamped curve variations `F` of `c` and all
`C²` multiplier variations `Λ` of `λ`. -/
def IsAccelerationConstraintNormalExtremal {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t) ∧
    (∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) ∧
    (∀ ⦃F : ℝ → ℝ → Q⦄, F 0 = c → IsClampedCurveVariation I 4 F 0 T →
      HasDerivAt (fun s ↦ augmentedAccelerationBienergy I μ (F s) lam T) 0 0) ∧
    (∀ ⦃Λ : ℝ → Fin m → ℝ → ℝ⦄, Λ 0 = lam →
      (∀ a, ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) →
      HasDerivAt (fun s ↦ augmentedAccelerationBienergy I μ c (Λ s) T) 0 0)

/-- A pair `(c, λ)` is a **normal extremal** of the Section 4 acceleration-constrained obstacle
avoidance problem on `[0, T]`. -/
def IsAccelerationObstacleNormalExtremal {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (σ : ℝ) (V : Q → ℝ) (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t) ∧
    (∀ t ∈ Icc 0 T, ContMDiffAt I 𝓘(ℝ) 1 V (c t)) ∧
    (∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) ∧
    (∀ ⦃F : ℝ → ℝ → Q⦄, F 0 = c → IsClampedCurveVariation I 4 F 0 T →
      HasDerivAt (fun s ↦ augmentedAccelerationObstacleEnergy I μ σ V (F s) lam T) 0 0) ∧
    (∀ ⦃Λ : ℝ → Fin m → ℝ → ℝ⦄, Λ 0 = lam →
      (∀ a, ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) →
      HasDerivAt (fun s ↦ augmentedAccelerationObstacleEnergy I μ σ V c (Λ s) T) 0 0)

private theorem contMDiffAt_acceleration_snd {F : ℝ → ℝ → Q} {s₀ t₀ : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s₀, t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦
        TotalSpace.mk' E (F z.1 z.2) (acceleration (leviCivitaConnection I Q) (F z.1) z.2))
      (s₀, t₀) := by
  let cov := leviCivitaConnection I Q
  let e := trivializationAt E (TangentSpace I) (F s₀ t₀)
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  let _ : IsManifold I ((⊤ : ℕ∞) + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((⊤ : ℕ∞) + 1 + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ((⊤ : ℕ∞) + 1) E (TangentSpace I : Q → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hbase : F s₀ t₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  set φ : ℝ × ℝ → E := fun z ↦ extChartAt I (F s₀ t₀) (F z.1 z.2)
  have hφ4 : ContDiffAt ℝ 4 φ (s₀, t₀) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (mem_chart_source H (F s₀ t₀))).comp (s₀, t₀) hf)
  have hφ_t : ContDiffAt ℝ 3 (fun z : ℝ × ℝ ↦ fderiv ℝ φ z (0, 1)) (s₀, t₀) :=
    (hφ4.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hφ_tt : ContDiffAt ℝ 2
      (fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) z (0, 1)) (s₀, t₀) :=
    (hφ_t.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hΓ_z : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ christoffelMap (finBasis ℝ E) hcov (F z.1 z.2))
      (s₀, t₀) := contMDiffAt_iff_contDiffAt.mp
    ((((contMDiffOn_christoffelMap (n := (⊤ : ℕ∞)) (finBasis ℝ E) hcov).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).of_le (by simp)).comp (s₀, t₀) (hf.of_le (by norm_num)))
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨hf.of_le (by norm_num), contMDiffAt_iff_contDiffAt.mpr
    ((hφ_tt.add ((hΓ_z.clm_apply (hφ_t.of_le (by norm_num))).clm_apply
      (hφ_t.of_le (by norm_num)))).congr_of_eventuallyEq ?_)⟩
  obtain ⟨w₁, hw₁, hφw⟩ := hφ4.contDiffOn (m := 1) (by norm_num) (by simp)
  obtain ⟨w₂, hw₂, hφtw⟩ := hφ_t.contDiffOn (m := 1) (by norm_num) (by simp)
  obtain ⟨U, hU_nhds, W, hW_nhds, hUV⟩ := mem_nhds_prod_iff.mp <| Filter.inter_mem
    (Filter.inter_mem ((TauCeti.isOpen_setOfPred_contMDiffAt (by simp)).mem_nhds hf)
      (((hφw.differentiableOn one_ne_zero).eventually_differentiableAt hw₁).and
        ((hφtw.differentiableOn one_ne_zero).eventually_differentiableAt hw₂)))
    (hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase))
  obtain ⟨Uo, hUo_sub, hUo_open, hsUo⟩ := _root_.mem_nhds_iff.mp hU_nhds
  obtain ⟨Wo, hWo_sub, hWo_open, htWo⟩ := _root_.mem_nhds_iff.mp hW_nhds
  have hUV_sub := (prod_mono hUo_sub hWo_sub).trans hUV
  filter_upwards [(hUo_open.prod hWo_open).mem_nhds ⟨hsUo, htWo⟩] with z hz
  have hz' := hUV_sub hz
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (F z.1) Wo := fun r hr ↦
    (((hUV_sub (show (z.1, r) ∈ Uo ×ˢ Wo from ⟨hz.1, hr⟩)).1.1.of_le (by norm_num)).comp r
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 2) z.1)).contMDiffAt)
      |>.contMDiffWithinAt
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hz'.2,
    ← accelerationWithin_of_mem_nhds cov (F z.1) (hWo_open.mem_nhds hz.2),
    accelerationWithin_eq_symmL cov (F z.1) hWo_open.uniqueDiffOn hcurve hz.2 hz'.2,
    e.continuousLinearMapAt_symmL (R := ℝ) hz'.2]
  have hd1 : derivWithin (extChartAt I (F s₀ t₀) ∘ F z.1) Wo =ᶠ[𝓝 z.2]
      fun r ↦ fderiv ℝ φ (z.1, r) (0, 1) := by
    filter_upwards [hWo_open.mem_nhds hz.2] with r hr
    rw [derivWithin_of_mem_nhds (hWo_open.mem_nhds hr), Function.comp_def]
    exact ((hUV_sub (show (z.1, r) ∈ Uo ×ˢ Wo from ⟨hz.1, hr⟩)).1.2.1.hasFDerivAt.comp_hasDerivAt
      r (hasDerivAt_prodMk_right z.1 r)).deriv
  have hpathz := hasDerivAt_prodMk_right z.1 z.2
  rw [derivWithin_of_mem_nhds (hWo_open.mem_nhds hz.2), hd1.deriv_eq]
  change deriv ((fun w : ℝ × ℝ ↦ fderiv ℝ φ w (0, 1)) ∘ fun q : ℝ ↦ (z.1, q)) z.2 + _ = _
  rw [(HasFDerivAt.comp_hasDerivAt (f := fun q : ℝ ↦ (z.1, q)) z.2 hz'.1.2.2.hasFDerivAt
      hpathz).deriv,
    derivWithin_of_mem_nhds (hWo_open.mem_nhds hz.2)]
  change _ + ((christoffelMap (finBasis ℝ E) hcov (F z.1 z.2))
      (deriv (φ ∘ fun q : ℝ ↦ (z.1, q)) z.2))
    (deriv (φ ∘ fun q : ℝ ↦ (z.1, q)) z.2) = _
  rw [(hz'.1.2.1.hasFDerivAt.comp_hasDerivAt z.2 hpathz).deriv]

omit [FiniteDimensional ℝ E] [T2Space Q] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
private theorem exists_open_contMDiffOn_four {c : ℝ → Q} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t) :
    ∃ W : Set ℝ, IsOpen W ∧ Icc 0 T ⊆ W ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 4 c W := by
  have hc_u : ∀ t ∈ uIcc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t := by rwa [uIcc_of_le hT.le]
  obtain ⟨U₀, W₀, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (4 : ℕ∞ω)) (by simp)
      (fun t ht ↦ (hc_u t ht).comp (0, t)
        (contMDiff_iff_contDiff.mpr (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).contMDiffAt)
  rw [uIcc_of_le hT.le] at hW_sub
  exact ⟨W₀, hWo, hW_sub, fun r hr ↦
    (((hfUW.contMDiffAt ((hUo.prod hWo).mem_nhds ⟨h0U, hr⟩)).comp r
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 4) (0 : ℝ))).contMDiffAt))
      |>.contMDiffWithinAt⟩

omit [FiniteDimensional ℝ E] [T2Space Q] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
private theorem exists_open_variation_contMDiffOn {F : ℝ → ℝ → Q} {T : ℝ} (hT : 0 < T)
    (hF : IsClampedCurveVariation I 4 F 0 T) :
    ∃ W : Set ℝ, IsOpen W ∧ Icc 0 T ⊆ W ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 4 (F 0) W ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
        (fun r ↦ TotalSpace.mk' E (F 0 r) (variationField I F r)) W := by
  obtain ⟨U, W, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (4 : ℕ∞ω)) (by simp)
      (fun t ht ↦ hF.contMDiffAt ht)
  rw [uIcc_of_le hT.le] at hW_sub
  refine ⟨W, hWo, hW_sub, fun r hr ↦
    (((hfUW.contMDiffAt ((hUo.prod hWo).mem_nhds ⟨h0U, hr⟩)).comp r
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 4) (0 : ℝ))).contMDiffAt))
      |>.contMDiffWithinAt, fun r hr ↦ ?_⟩
  have hswap : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.2 z.1) (r, 0) :=
    (hfUW.contMDiffAt ((hUo.prod hWo).mem_nhds ⟨h0U, hr⟩)).comp (f := fun z : ℝ × ℝ ↦ (z.2, z.1))
      (r, 0) (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt
  exact ((ContMDiffAt.comp
    (g := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.2 z.1) (curveVelocity I (fun q ↦ F q z.1) z.2))
    (f := fun q : ℝ ↦ (q, (0 : ℝ))) r
    (contMDiffAt_curveVelocity_snd I (F := fun a b ↦ F b a) (m := 3) (by norm_num) hswap)
    (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 3) (0 : ℝ))).contMDiffAt)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [variationField_apply]))
    |>.contMDiffWithinAt

omit [T2Space Q] in
private theorem contMDiffOn_alongCurve_open {γ : ℝ → Q} {V : ∀ r : ℝ, TangentSpace I (γ r)}
    {W : Set ℝ} (hWo : IsOpen W) (k : ℕ∞)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ((k : ℕ∞ω) + 1)
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) W) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent k
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurve (leviCivitaConnection I Q) γ V r)) W :=
  (contMDiffOn_alongCurveWithin_lc I k hWo.uniqueDiffOn hV).congr fun _ hr ↦ by
    rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr)]

private theorem continuousOn_covariantMetricVectorField_accel {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) {γ : ℝ → Q} {W : Set ℝ} (hWo : IsOpen W)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 4 γ W) :
    ContinuousOn
      (fun r ↦ TotalSpace.mk' E (γ r)
        (leviCivitaConnection I Q (metricVectorField I μ a) (γ r)
          (acceleration (leviCivitaConnection I Q) γ r))) W := by
  let cov := leviCivitaConnection I Q
  have hcovXa : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E) q (cov (metricVectorField I μ a) q)) univ :=
    contMDiffOn_leviCivitaConnection (m := ∞) (k := ∞) isOpen_univ (by simp) (by simp)
      ((contMDiff_metricVectorField I μ a).of_le (by simp)).contMDiffOn
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun r ↦ TotalSpace.mk' (E →L[ℝ] E) (γ r) (cov (metricVectorField I μ a) (γ r))) W :=
    (hcovXa.comp (hγ.of_le (by norm_num)) (fun _ _ ↦ trivial)).congr fun _ _ ↦ rfl
  exact (hcomp.clm_bundle_apply
    ((contMDiffOn_open_bienergy_el_lift I hWo hγ).1.of_le zero_le_two)).continuousOn

private def lagrangeElSummand {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (γ : ℝ → Q)
    (lam : Fin m → ℝ → ℝ) (T : ℝ) (a : Fin m) (t : ℝ) : TangentSpace I (γ t) :=
  derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t • metricVectorField I μ a (γ t) +
    (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
      alongCurve (leviCivitaConnection I Q) γ (fun r ↦ metricVectorField I μ a (γ r)) t +
    lam a t • alongCurve (leviCivitaConnection I Q) γ
      (alongCurve (leviCivitaConnection I Q) γ (fun r ↦ metricVectorField I μ a (γ r))) t +
    lam a t • ((leviCivitaConnection I Q).curvatureTensor (γ t) (metricVectorField I μ a (γ t))
        (curveVelocity I γ t) (curveVelocity I γ t) +
      leviCivitaConnection I Q (metricVectorField I μ a) (γ t)
        (acceleration (leviCivitaConnection I Q) γ t) -
      constraintBundleOp I μ a (γ t) (acceleration (leviCivitaConnection I Q) γ t))

private theorem continuousOn_lagrangeSummand_sectionAlong {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) {γ : ℝ → Q} {lam : Fin m → ℝ → ℝ}
    {T : ℝ} {W : Set ℝ} (hT : 0 < T) (hWo : IsOpen W) (hW_sub : Icc 0 T ⊆ W)
    (hγ_W : ContMDiffOn 𝓘(ℝ, ℝ) I 4 γ W) (hlam : ∀ b, ContDiffOn ℝ 2 (lam b) (Icc 0 T)) :
    ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (lagrangeElSummand I μ γ lam T a t))
      (Icc 0 T) := by
  let cov := leviCivitaConnection I Q
  have hvel_W : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) W := fun r hr ↦
    (contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num)
      ((hγ_W r hr).contMDiffAt (hWo.mem_nhds hr))).contMDiffWithinAt
  have hdlam_cd : ContDiffOn ℝ 1 (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) :=
    (hlam a).derivWithin (uniqueDiffOn_Icc hT) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2lam_c : ContinuousOn (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T)) (Icc 0 T) :=
    (hdlam_cd.derivWithin (uniqueDiffOn_Icc hT)
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hXa_W : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (γ r) (metricVectorField I μ a (γ r))) W := fun r hr ↦
    (((contMDiff_metricVectorField I μ a (γ r)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp r
      (((hγ_W r hr).contMDiffAt (hWo.mem_nhds hr)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 4))).contMDiffWithinAt
  exact continuousOn_add_sectionAlong I
    (continuousOn_add_sectionAlong I
      (continuousOn_add_sectionAlong I
        (continuousOn_smul_sectionAlong I hd2lam_c (hXa_W.continuousOn.mono hW_sub))
        (continuousOn_smul_sectionAlong I (φ := fun _ : ℝ ↦ (2 : ℝ))
          (fun _ _ ↦ continuousWithinAt_const)
          (continuousOn_smul_sectionAlong I hdlam_cd.continuousOn
            ((contMDiffOn_alongCurve_open I hWo 1 hXa_W).continuousOn.mono hW_sub))))
      (continuousOn_smul_sectionAlong I (hlam a).continuousOn
        ((contMDiffOn_alongCurve_open I hWo 0
          (contMDiffOn_alongCurve_open I hWo 1 hXa_W)).continuousOn.mono hW_sub)))
    (continuousOn_smul_sectionAlong I (hlam a).continuousOn
      (continuousOn_sub_sectionAlong I
        (continuousOn_add_sectionAlong I
          ((contMDiffOn_curvatureTensor_sectionAlong cov (hXa_W.of_le zero_le_two)
            (hvel_W.of_le (by norm_num)) (hvel_W.of_le (by norm_num))).continuousOn.mono hW_sub)
          ((continuousOn_covariantMetricVectorField_accel I μ a hWo hγ_W).mono hW_sub))
        fun t ht ↦ (continuousAt_constraintBundleOp_sectionAlong I μ a
          ((hγ_W t (hW_sub ht)).contMDiffAt (hWo.mem_nhds (hW_sub ht))).continuousAt
          (((contMDiffOn_open_bienergy_el_lift I hWo hγ_W).1 t (hW_sub ht)).contMDiffAt
            (hWo.mem_nhds (hW_sub ht))).continuousAt).continuousWithinAt))

private theorem continuousOn_accelerationElVec {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {c : ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hlam : ∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) :
    ContinuousOn
      (fun t ↦ TotalSpace.mk' E (c t)
        (alongCurve (leviCivitaConnection I Q) c
            (alongCurve (leviCivitaConnection I Q) c
              (acceleration (leviCivitaConnection I Q) c)) t +
          (leviCivitaConnection I Q).curvatureTensor (c t)
            (acceleration (leviCivitaConnection I Q) c t)
            (curveVelocity I c t) (curveVelocity I c t) +
          ∑ a : Fin m, lagrangeElSummand I μ c lam T a t)) (Icc 0 T) := by
  let cov := leviCivitaConnection I Q
  obtain ⟨W₀, hWo, hW_sub, hc_W⟩ := exists_open_contMDiffOn_four I hT hc
  exact continuousOn_add_sectionAlong I
    (((contMDiffOn_open_bienergy_el_lift I hWo hc_W).2.2.2.congr fun r _ ↦
      congrArg (TotalSpace.mk' E (c r))
        (curveBitension_eq_iterated_alongCurve_add_curvature cov c r).symm).continuousOn.mono
      hW_sub)
    (continuousOn_finset_sum_sectionAlong I (hc_W.continuousOn.mono hW_sub) fun a ↦
      continuousOn_lagrangeSummand_sectionAlong I μ a hT hWo hW_sub hc_W hlam)

omit [FiniteDimensional ℝ E] [T2Space Q] [IsManifold I ∞ Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
private theorem hasDerivAt_integral_Icc_of_contDiffOn {Φ : ℝ → ℝ → ℝ} {U : Set ℝ} {T : ℝ}
    (hT : 0 < T) (hUo : IsOpen U) (h0U : (0 : ℝ) ∈ U)
    (hΦ : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Φ z.1 z.2) (U ×ˢ Icc 0 T))
    {g : ℝ → ℝ} (hg : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ Φ s t) (g t) 0) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..T, Φ s t) (∫ t in (0 : ℝ)..T, g t) 0 := by
  obtain ⟨ε, hε, hε_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hUo.mem_nhds h0U)
  let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ) ε ×ˢ Icc 0 T
  have hK_sub : K ⊆ U ×ˢ Icc 0 T := Set.prod_mono hε_sub subset_rfl
  let Φ' : ℝ → ℝ → ℝ :=
    fun s t ↦ fderivWithin ℝ (fun z : ℝ × ℝ ↦ Φ z.1 z.2) (U ×ˢ Icc 0 T) (s, t) (1, 0)
  have hΦ_cont : ContinuousOn (fun z : ℝ × ℝ ↦ Φ z.1 z.2) K := hΦ.continuousOn.mono hK_sub
  have hΦ'_cont : ContinuousOn (fun z : ℝ × ℝ ↦ Φ' z.1 z.2) K :=
    ((hΦ.fderivWithin (hUo.uniqueDiffOn.prod (uniqueDiffOn_Icc hT))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).continuousOn.mono hK_sub
  obtain ⟨B, hB_bound⟩ :=
    ((isCompact_closedBall 0 ε).prod isCompact_Icc).exists_bound_of_continuousOn hΦ'_cont
  have h_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (Φ s) (volume.restrict (uIoc 0 T)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
    exact (hΦ_cont.comp (f := fun t : ℝ ↦ (s, t))
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
        ⟨Metric.ball_subset_closedBall hs,
          Ioc_subset_Icc_self (uIoc_of_le hT.le ▸ ht)⟩).aestronglyMeasurable measurableSet_uIoc
  have h0_int : IntervalIntegrable (Φ 0) volume 0 T :=
    (hΦ_cont.comp (f := fun t : ℝ ↦ ((0 : ℝ), t))
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
        ⟨Metric.mem_closedBall_self hε.le, ht⟩).intervalIntegrable_of_Icc hT.le
  have h'_meas : AEStronglyMeasurable (Φ' 0) (volume.restrict (uIoc 0 T)) :=
    (hΦ'_cont.comp (f := fun t : ℝ ↦ ((0 : ℝ), t))
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
        ⟨Metric.mem_closedBall_self hε.le,
          Ioc_subset_Icc_self (uIoc_of_le hT.le ▸ ht)⟩).aestronglyMeasurable measurableSet_uIoc
  have hae_end : ∀ᵐ t ∂volume, t ∉ ({0, T} : Set ℝ) :=
    compl_mem_ae_iff.mpr ((Set.toFinite {0, T}).measure_zero volume)
  have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      ∀ s ∈ Metric.ball (0 : ℝ) ε, HasDerivAt (fun r ↦ Φ r t) (Φ' s t) s := by
    rw [uIoc_of_le hT.le]
    filter_upwards [hae_end] with t ht_ne ht_ioc s hs
    have ht_ioo : t ∈ Ioo 0 T := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 fun h ↦ ht_ne (by simp [h])⟩
    have hnhds : U ×ˢ Icc 0 T ∈ 𝓝 (s, t) := mem_nhds_prod_iff.mpr
      ⟨U, hUo.mem_nhds (hε_sub (Metric.ball_subset_closedBall hs)),
        Ioo 0 T, Ioo_mem_nhds ht_ioo.1 ht_ioo.2, Set.prod_mono subset_rfl Ioo_subset_Icc_self⟩
    have hdiff_at := (hΦ.differentiableOn one_ne_zero (s, t)
      ⟨hε_sub (Metric.ball_subset_closedBall hs), Ioo_subset_Icc_self ht_ioo⟩).differentiableAt
      hnhds
    dsimp only [Φ']; rw [fderivWithin_of_mem_nhds hnhds]
    exact HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (r, t)) s
      hdiff_at.hasFDerivAt (hasDerivAt_prodMk_left s t)
  obtain ⟨_, hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hε) h_meas h0_int h'_meas
    (by rw [uIoc_of_le hT.le]; exact Eventually.of_forall fun t ht s hs ↦
      hB_bound (s, t) ⟨Metric.ball_subset_closedBall hs, Ioc_subset_Icc_self ht⟩)
    (intervalIntegrable_const (c := B)) h_diff
  refine hd.congr_deriv (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [hae_end, h_diff] with t ht_ne hdt ht_ioc
  have ht_ioc' : t ∈ Ioc 0 T := by rwa [uIoc_of_le hT.le] at ht_ioc
  exact (hdt ht_ioc 0 (Metric.mem_ball_self hε)).unique
    (hg t ⟨ht_ioc'.1, lt_of_le_of_ne ht_ioc'.2 fun h ↦ ht_ne (by simp [h])⟩)

omit [FiniteDimensional ℝ E] [T2Space Q] [IsManifold I ∞ Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
private theorem contDiffOn_finset_sum_mul {m : ℕ} {f g : Fin m → ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {n : WithTop ℕ∞} (hf : ∀ a, ContDiffOn ℝ n (f a) S) (hg : ∀ a, ContDiffOn ℝ n (g a) S) :
    ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ ∑ a : Fin m, f a z * g a z) S := by
  classical
  have hset : ∀ A : Finset (Fin m), ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ ∑ a ∈ A, f a z * g a z) S := by
    intro A; induction A using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using contDiffOn_const
    | @insert a A ha ih =>
      exact (((hf a).mul (hg a)).add ih).congr fun z _ ↦
        Finset.sum_insert (f := fun b ↦ f b z * g b z) ha
  exact hset Finset.univ

private theorem contDiffOn_eval_acceleration_curve {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {γ : ℝ → Q} {T : ℝ} (hT : 0 < T)
    (hγ : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 γ t) (a : Fin m) :
    ContDiffOn ℝ 2
      (fun t ↦ (μ a).1 (γ t) ![acceleration (leviCivitaConnection I Q) γ t]) (Icc 0 T) := by
  obtain ⟨W₀, hWo, hW_sub, hγ_W⟩ := exists_open_contMDiffOn_four I hT hγ
  refine contMDiffOn_iff_contDiffOn.mp fun r hr ↦ ?_
  have htot := ((((μ a).contMDiff (γ r)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp
    r ((hγ r hr).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))).continuousAlternatingMap_bundle_apply
    (b := γ) (fun _ : Fin 1 ↦
      ((contMDiffOn_open_bienergy_el_lift I hWo hγ_W).1 r (hW_sub hr)).contMDiffAt
        (hWo.mem_nhds (hW_sub hr)))
  exact (((Bundle.contMDiffAt_totalSpace_iff).mp htot).2.congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ by congr 1; ext i; fin_cases i; simp)).contMDiffWithinAt

private theorem hasDerivAt_integral_accelerationConstraint_fderiv {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {F : ℝ → ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hF : IsClampedCurveVariation I 4 F 0 T)
    (hlam : ∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) :
    HasDerivAt
      (fun s ↦ ∫ t in (0 : ℝ)..T, ∑ a : Fin m,
        lam a t * (μ a).1 (F s t) ![acceleration (leviCivitaConnection I Q) (F s) t])
      (∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t *
        (inner ℝ (leviCivitaConnection I Q (metricVectorField I μ a) (F 0 t)
              (acceleration (leviCivitaConnection I Q) (F 0) t) -
            constraintBundleOp I μ a (F 0 t) (acceleration (leviCivitaConnection I Q) (F 0) t) +
            (leviCivitaConnection I Q).curvatureTensor (F 0 t)
              (metricVectorField I μ a (F 0 t))
              (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))
          (variationField I F t) +
          inner ℝ (metricVectorField I μ a (F 0 t))
            (alongCurve (leviCivitaConnection I Q) (F 0)
              (alongCurve (leviCivitaConnection I Q) (F 0) (variationField I F)) t))) 0 := by
  let cov := leviCivitaConnection I Q
  obtain ⟨U, W, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (4 : ℕ∞ω)) (by simp)
      (fun t ht ↦ hF.contMDiffAt ht)
  have hUVo : IsOpen (U ×ˢ W) := hUo.prod hWo
  rw [uIcc_of_le hT.le] at hW_sub
  have hsurf : ∀ {s t : ℝ}, s ∈ U → t ∈ W →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
    fun hs ht ↦ hfUW.contMDiffAt (hUVo.mem_nhds ⟨hs, ht⟩)
  have hμ_eval_all : ∀ a : Fin m, ContDiffOn ℝ 1
      (fun z : ℝ × ℝ ↦ (μ a).1 (F z.1 z.2) ![acceleration cov (F z.1) z.2]) (U ×ˢ Icc 0 T) := by
    intro a
    let Fb : ℝ × ℝ → Q := fun w ↦ F w.1 w.2
    have hacc_surf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent 2
        (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (Fb z) (acceleration cov (F z.1) z.2)) (U ×ˢ W) :=
      fun z hz ↦ (contMDiffAt_acceleration_snd I (F := F) (hsurf hz.1 hz.2)).contMDiffWithinAt
    refine contMDiffOn_iff_contDiffOn.mp fun z hz ↦ ?_
    have hzW : z ∈ U ×ˢ W := ⟨hz.1, hW_sub hz.2⟩
    have hb := (((μ a).contMDiff (Fb z)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp z
      ((hsurf hz.1 (hW_sub hz.2)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4))
    have htot := hb.continuousAlternatingMap_bundle_apply (b := Fb) (fun _ : Fin 1 ↦
      ((hacc_surf z hzW).contMDiffAt (hUVo.mem_nhds hzW)).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    exact (((Bundle.contMDiffAt_totalSpace_iff).mp htot).2.contMDiffWithinAt).congr
      (fun x _ ↦ by simp only [Fb]; congr 2; ext i; fin_cases i; rfl)
      (by simp only [Fb]; congr 2; ext i; fin_cases i; rfl)
  have hΦ_cd := contDiffOn_finset_sum_mul
    (fun a ↦ ((hlam a).of_le one_le_two).comp
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn (fun _ hz ↦ (mem_prod.mp hz).2))
    hμ_eval_all
  exact hasDerivAt_integral_Icc_of_contDiffOn hT hUo h0U hΦ_cd fun t ht ↦
    HasDerivAt.fun_sum fun a _ ↦
      (hasDerivAt_eval_acceleration I μ a (hsurf h0U (hW_sub (Ioo_subset_Icc_self ht)))).const_mul
        (lam a t)

omit [T2Space Q] in
private theorem integral_mul_inner_alongCurve_eq_sub {γ : ℝ → Q} {T : ℝ} {W : Set ℝ}
    (hT : 0 < T) (hWo : IsOpen W) (hW_sub : Icc 0 T ⊆ W) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 4 γ W)
    {f : ℝ → ℝ} {U_sec W_sec : ∀ r : ℝ, TangentSpace I (γ r)} (hf_cd : ContDiffOn ℝ 1 f (Icc 0 T))
    (hU_md : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (U_sec r)) W)
    (hW_md : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W_sec r)) W)
    (hW0 : W_sec 0 = 0) (hWT : W_sec T = 0) :
    (∫ t in (0 : ℝ)..T, f t *
      inner ℝ (U_sec t) (alongCurve (leviCivitaConnection I Q) γ W_sec t)) =
    -(∫ t in (0 : ℝ)..T, derivWithin f (Icc 0 T) t * inner ℝ (U_sec t) (W_sec t)) -
    (∫ t in (0 : ℝ)..T, f t *
      inner ℝ (alongCurve (leviCivitaConnection I Q) γ U_sec t) (W_sec t)) := by
  let cov := leviCivitaConnection I Q
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := Q)
  let B : ℝ → ℝ := fun t ↦ f t * inner ℝ (U_sec t) (W_sec t)
  have hB_cont : ContinuousOn B (Icc 0 T) := hf_cd.continuousOn.mul
    ((continuousOn_inner_sectionAlong hU_md.continuousOn hW_md.continuousOn).mono hW_sub)
  have h1_int : IntervalIntegrable
      (fun t ↦ derivWithin f (Icc 0 T) t * inner ℝ (U_sec t) (W_sec t)) volume 0 T :=
    (((hf_cd.derivWithin (uniqueDiffOn_Icc hT)
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn).mul
      ((continuousOn_inner_sectionAlong hU_md.continuousOn hW_md.continuousOn).mono
        hW_sub)).intervalIntegrable_of_Icc (μ := volume) hT.le
  have h2_int : IntervalIntegrable
      (fun t ↦ f t * inner ℝ (alongCurve cov γ U_sec t) (W_sec t)) volume 0 T :=
    (hf_cd.continuousOn.mul
      ((continuousOn_inner_sectionAlong (contMDiffOn_alongCurve_open I hWo 1 hU_md).continuousOn
        hW_md.continuousOn).mono hW_sub)).intervalIntegrable_of_Icc (μ := volume) hT.le
  have h3_int : IntervalIntegrable
      (fun t ↦ f t * inner ℝ (U_sec t) (alongCurve cov γ W_sec t)) volume 0 T :=
    (hf_cd.continuousOn.mul
      ((continuousOn_inner_sectionAlong hU_md.continuousOn
        (contMDiffOn_alongCurve_open I hWo 0 hW_md).continuousOn).mono
        hW_sub)).intervalIntegrable_of_Icc (μ := volume) hT.le
  have h23_int : IntervalIntegrable
      (fun t ↦ f t * (inner ℝ (alongCurve cov γ U_sec t) (W_sec t) +
        inner ℝ (U_sec t) (alongCurve cov γ W_sec t))) volume 0 T :=
    (h2_int.add h3_int).congr fun t _ ↦ by ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (hab := hT)
    (hderiv := fun t ht ↦ by
      have htIcc := Ioo_subset_Icc_self ht
      have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
      exact ((hf_cd.differentiableOn one_ne_zero t htIcc).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).mul
        (hm.hasDerivAt_inner_alongCurve
          (((hγ t (hW_sub htIcc)).contMDiffAt
            (hWo.mem_nhds (hW_sub htIcc))).mdifferentiableAt (by norm_num))
          (differentiableAt_sectionCoord γ U_sec
            (((hU_md t (hW_sub htIcc)).contMDiffAt
              (hWo.mem_nhds (hW_sub htIcc))).mdifferentiableAt two_ne_zero) hbase)
          (differentiableAt_sectionCoord γ W_sec
            (((hW_md t (hW_sub htIcc)).contMDiffAt
              (hWo.mem_nhds (hW_sub htIcc))).mdifferentiableAt one_ne_zero) hbase)))
    (ha := nhdsWithin_Ioo_eq_nhdsGT hT ▸
      (hB_cont 0 (left_mem_Icc.mpr hT.le)).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self))
    (hb := nhdsWithin_Ioo_eq_nhdsLT hT ▸
      (hB_cont T (right_mem_Icc.mpr hT.le)).mono_left (nhdsWithin_mono T Ioo_subset_Icc_self))
    (hint := h1_int.add h23_int)
  have hB0 : B 0 = 0 := by dsimp only [B]; rw [hW0, inner_zero_right, mul_zero]
  have hBT : B T = 0 := by dsimp only [B]; rw [hWT, inner_zero_right, mul_zero]
  rw [hBT, hB0, sub_self, intervalIntegral.integral_add h1_int h23_int,
    show (∫ t in (0 : ℝ)..T, f t * (inner ℝ (alongCurve cov γ U_sec t) (W_sec t) +
        inner ℝ (U_sec t) (alongCurve cov γ W_sec t))) =
      (∫ t in (0 : ℝ)..T, f t * inner ℝ (alongCurve cov γ U_sec t) (W_sec t)) +
      (∫ t in (0 : ℝ)..T, f t * inner ℝ (U_sec t) (alongCurve cov γ W_sec t)) by
        rw [← intervalIntegral.integral_add h2_int h3_int]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring] at hFTC
  linarith

omit [T2Space Q] in
private theorem integral_double_ibp_acceleration {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (a : Fin m) {F : ℝ → ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : IsClampedCurveVariation I 4 F 0 T)
    (hlam : ∀ b, ContDiffOn ℝ 2 (lam b) (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, lam a t *
      inner ℝ (metricVectorField I μ a (F 0 t))
        (alongCurve (leviCivitaConnection I Q) (F 0)
          (alongCurve (leviCivitaConnection I Q) (F 0) (variationField I F)) t)) =
    ∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
      (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t •
          metricVectorField I μ a (F 0 t) +
        (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
          alongCurve (leviCivitaConnection I Q) (F 0)
            (fun r ↦ metricVectorField I μ a (F 0 r)) t +
        lam a t • alongCurve (leviCivitaConnection I Q) (F 0)
          (alongCurve (leviCivitaConnection I Q) (F 0)
            (fun r ↦ metricVectorField I μ a (F 0 r))) t) := by
  let cov := leviCivitaConnection I Q
  let V := variationField I F
  have htor : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  obtain ⟨W, hWo, hW_sub, hF0_on, hV_on⟩ := exists_open_variation_contMDiffOn I hT hF
  have hDV_on := contMDiffOn_alongCurve_open I hWo 2 hV_on
  let Xa_γ : ∀ r : ℝ, TangentSpace I (F 0 r) := fun r ↦ metricVectorField I μ a (F 0 r)
  let DXa_γ := alongCurve cov (F 0) Xa_γ
  let D2Xa_γ := alongCurve cov (F 0) DXa_γ
  let DV := alongCurve cov (F 0) V
  let dlam := derivWithin (lam a) (Icc 0 T)
  let d2lam := derivWithin dlam (Icc 0 T)
  have hdlam_cd : ContDiffOn ℝ 1 dlam (Icc 0 T) :=
    (hlam a).derivWithin (uniqueDiffOn_Icc hT) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2lam_c : ContinuousOn d2lam (Icc 0 T) :=
    (hdlam_cd.derivWithin (uniqueDiffOn_Icc hT)
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hXa_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
      (fun r ↦ TotalSpace.mk' E (F 0 r) (Xa_γ r)) W := fun r hr ↦
    (((contMDiff_metricVectorField I μ a (F 0 r)).of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).comp r
      (((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr)).of_le
        (by norm_num : (3 : WithTop ℕ∞) ≤ 4))).contMDiffWithinAt
  have hDXa_on := contMDiffOn_alongCurve_open I hWo 2 hXa_on
  have hD2Xa_on := contMDiffOn_alongCurve_open I hWo 1 hDXa_on
  have hstep1 := integral_mul_inner_alongCurve_eq_sub I hT hWo hW_sub hF0_on
    ((hlam a).of_le one_le_two) (hXa_on.of_le (by norm_num)) (hDV_on.of_le one_le_two)
    (hF.alongCurve_variationField_left_eq_zero cov htor (by norm_num))
    (hF.alongCurve_variationField_right_eq_zero cov htor (by norm_num))
  have hstep2 := integral_mul_inner_alongCurve_eq_sub I hT hWo hW_sub hF0_on
    hdlam_cd (hXa_on.of_le (by norm_num)) (hV_on.of_le (by norm_num))
    hF.variationField_left_eq_zero hF.variationField_right_eq_zero
  have hstep3 := integral_mul_inner_alongCurve_eq_sub I hT hWo hW_sub hF0_on
    ((hlam a).of_le one_le_two) hDXa_on (hV_on.of_le (by norm_num))
    hF.variationField_left_eq_zero hF.variationField_right_eq_zero
  have hsum_rhs :
      (∫ t in (0 : ℝ)..T, d2lam t * inner ℝ (Xa_γ t) (V t)) +
      (2 : ℝ) * (∫ t in (0 : ℝ)..T, dlam t * inner ℝ (DXa_γ t) (V t)) +
      (∫ t in (0 : ℝ)..T, lam a t * inner ℝ (D2Xa_γ t) (V t)) =
      ∫ t in (0 : ℝ)..T, inner ℝ (V t)
        (d2lam t • Xa_γ t + (2 : ℝ) • dlam t • DXa_γ t + lam a t • D2Xa_γ t) := by
    have hJ₁ : IntervalIntegrable (fun t ↦ d2lam t * inner ℝ (Xa_γ t) (V t)) volume 0 T :=
      (hd2lam_c.mul ((continuousOn_inner_sectionAlong hXa_on.continuousOn
        hV_on.continuousOn).mono hW_sub)).intervalIntegrable_of_Icc (μ := volume) hT.le
    have hJ₂ : IntervalIntegrable (fun t ↦ dlam t * inner ℝ (DXa_γ t) (V t)) volume 0 T :=
      (hdlam_cd.continuousOn.mul ((continuousOn_inner_sectionAlong hDXa_on.continuousOn
        hV_on.continuousOn).mono hW_sub)).intervalIntegrable_of_Icc (μ := volume) hT.le
    have hK₁ : IntervalIntegrable (fun t ↦ lam a t * inner ℝ (D2Xa_γ t) (V t)) volume 0 T :=
      ((hlam a).continuousOn.mul ((continuousOn_inner_sectionAlong hD2Xa_on.continuousOn
        hV_on.continuousOn).mono hW_sub)).intervalIntegrable_of_Icc (μ := volume) hT.le
    rw [← intervalIntegral.integral_const_mul (2 : ℝ),
      ← intervalIntegral.integral_add hJ₁ (hJ₂.const_mul (2 : ℝ)),
      ← intervalIntegral.integral_add (hJ₁.add (hJ₂.const_mul (2 : ℝ))) hK₁]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm (V t) (Xa_γ t),
      real_inner_comm (V t) (DXa_γ t), real_inner_comm (V t) (D2Xa_γ t)]
  change (∫ t in (0 : ℝ)..T, lam a t * inner ℝ (Xa_γ t) (alongCurve cov (F 0) DV t)) = _
  linarith

/-- First variation of the acceleration-constraint Lagrange multiplier integral for a `C⁴` clamped
curve variation `F` and `C²` multipliers `λ_a` on `[0, T]` (`0 < T`), obtained from
`hasDerivAt_eval_acceleration` and double integration by parts along `F 0`. -/
theorem hasDerivAt_integral_accelerationConstraint {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {F : ℝ → ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : IsClampedCurveVariation I 4 F 0 T)
    (hlam : ∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) :
    HasDerivAt
      (fun s ↦ ∫ t in (0 : ℝ)..T, ∑ a : Fin m,
        lam a t * (μ a).1 (F s t) ![acceleration (leviCivitaConnection I Q) (F s) t])
      (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (∑ a : Fin m,
          (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t •
              metricVectorField I μ a (F 0 t) +
            (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
              alongCurve (leviCivitaConnection I Q) (F 0)
                (fun r ↦ metricVectorField I μ a (F 0 r)) t +
            lam a t • alongCurve (leviCivitaConnection I Q) (F 0)
              (alongCurve (leviCivitaConnection I Q) (F 0)
                (fun r ↦ metricVectorField I μ a (F 0 r))) t +
            lam a t • ((leviCivitaConnection I Q).curvatureTensor (F 0 t)
                (metricVectorField I μ a (F 0 t))
                (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) +
              leviCivitaConnection I Q (metricVectorField I μ a) (F 0 t)
                (acceleration (leviCivitaConnection I Q) (F 0) t) -
              constraintBundleOp I μ a (F 0 t)
                (acceleration (leviCivitaConnection I Q) (F 0) t))))) 0 := by
  let cov := leviCivitaConnection I Q
  let V := variationField I F
  let A_alg : Fin m → ∀ t : ℝ, TangentSpace I (F 0 t) := fun a t ↦
    cov (metricVectorField I μ a) (F 0 t) (acceleration cov (F 0) t) -
      constraintBundleOp I μ a (F 0 t) (acceleration cov (F 0) t) +
      cov.curvatureTensor (F 0 t) (metricVectorField I μ a (F 0 t))
        (curveVelocity I (F 0) t) (curveVelocity I (F 0) t)
  obtain ⟨W, hWo, hW_sub, hF0_on, hV_on⟩ := exists_open_variation_contMDiffOn I hT hF
  have hD2V_on := contMDiffOn_alongCurve_open I hWo 1 (contMDiffOn_alongCurve_open I hWo 2 hV_on)
  have hvel_W : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
      (fun r ↦ TotalSpace.mk' E (F 0 r) (curveVelocity I (F 0) r)) W := fun r hr ↦
    (contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num)
      ((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr))).contMDiffWithinAt
  have hterm_int : ∀ a : Fin m,
      IntervalIntegrable (fun t ↦ lam a t * inner ℝ (A_alg a t) (V t)) volume 0 T ∧
      IntervalIntegrable (fun t ↦ lam a t * inner ℝ (metricVectorField I μ a (F 0 t))
        (alongCurve cov (F 0) (alongCurve cov (F 0) V) t)) volume 0 T := by
    intro a
    have hXa_W : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
        (fun r ↦ TotalSpace.mk' E (F 0 r) (metricVectorField I μ a (F 0 r))) W := fun r hr ↦
      (((contMDiff_metricVectorField I μ a (F 0 r)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp r
        (((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr)).of_le
          (by norm_num : (2 : WithTop ℕ∞) ≤ 4))).contMDiffWithinAt
    exact ⟨((hlam a).continuousOn.mul ((continuousOn_inner_sectionAlong
        (continuousOn_add_sectionAlong I (continuousOn_sub_sectionAlong I
          ((continuousOn_covariantMetricVectorField_accel I μ a hWo hF0_on).mono hW_sub)
          fun t ht ↦ (continuousAt_constraintBundleOp_sectionAlong I μ a
            ((hF0_on t (hW_sub ht)).contMDiffAt (hWo.mem_nhds (hW_sub ht))).continuousAt
            (((contMDiffOn_open_bienergy_el_lift I hWo hF0_on).1 t (hW_sub ht)).contMDiffAt
              (hWo.mem_nhds (hW_sub ht))).continuousAt).continuousWithinAt)
          ((contMDiffOn_curvatureTensor_sectionAlong cov hXa_W
            (hvel_W.of_le (by norm_num)) (hvel_W.of_le (by norm_num))).continuousOn.mono
            hW_sub))
        (hV_on.continuousOn.mono hW_sub)))).intervalIntegrable_of_Icc hT.le,
      ((hlam a).continuousOn.mul ((continuousOn_inner_sectionAlong
        (hXa_W.continuousOn.mono hW_sub)
        (hD2V_on.continuousOn.mono hW_sub)))).intervalIntegrable_of_Icc hT.le⟩
  have hrhs_int : ∀ a : Fin m,
      IntervalIntegrable (fun t ↦ inner ℝ (V t) (lagrangeElSummand I μ (F 0) lam T a t))
        volume 0 T := fun a ↦
    (continuousOn_inner_sectionAlong (hV_on.continuousOn.mono hW_sub)
      (continuousOn_lagrangeSummand_sectionAlong I μ a hT hWo hW_sub hF0_on
        hlam)).intervalIntegrable_of_Icc hT.le
  refine (hasDerivAt_integral_accelerationConstraint_fderiv I μ hT hF hlam).congr_deriv ?_
  change (∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t * (inner ℝ (A_alg a t) (V t) +
      inner ℝ (metricVectorField I μ a (F 0 t))
        (alongCurve cov (F 0) (alongCurve cov (F 0) V) t))) =
    ∫ t in (0 : ℝ)..T, inner ℝ (V t) (∑ a : Fin m, lagrangeElSummand I μ (F 0) lam T a t)
  calc (∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t * (inner ℝ (A_alg a t) (V t) +
          inner ℝ (metricVectorField I μ a (F 0 t))
            (alongCurve cov (F 0) (alongCurve cov (F 0) V) t)))
      = ∑ a : Fin m, ∫ t in (0 : ℝ)..T, lam a t * (inner ℝ (A_alg a t) (V t) +
          inner ℝ (metricVectorField I μ a (F 0 t))
            (alongCurve cov (F 0) (alongCurve cov (F 0) V) t)) :=
          intervalIntegral.integral_finsetSum (μ := volume) fun a _ ↦
            ((hterm_int a).1.add (hterm_int a).2).congr fun t _ ↦ by ring
    _ = ∑ a : Fin m, ∫ t in (0 : ℝ)..T, inner ℝ (V t) (lagrangeElSummand I μ (F 0) lam T a t) :=
          Finset.sum_congr rfl fun a _ ↦ ?_
    _ = ∫ t in (0 : ℝ)..T, ∑ a : Fin m, inner ℝ (V t) (lagrangeElSummand I μ (F 0) lam T a t) :=
          (intervalIntegral.integral_finsetSum (μ := volume) fun a _ ↦ hrhs_int a).symm
    _ = _ := intervalIntegral.integral_congr fun t _ ↦ by rw [← inner_sum]
  obtain ⟨halg_int, hdiff_int⟩ := hterm_int a
  have hpt : ∀ t, lam a t * inner ℝ (A_alg a t) (V t) +
      inner ℝ (V t)
        (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t •
            metricVectorField I μ a (F 0 t) +
          (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
            alongCurve cov (F 0) (fun r ↦ metricVectorField I μ a (F 0 r)) t +
          lam a t • alongCurve cov (F 0)
            (alongCurve cov (F 0) (fun r ↦ metricVectorField I μ a (F 0 r))) t) =
      inner ℝ (V t) (lagrangeElSummand I μ (F 0) lam T a t) := fun t ↦ by
    rw [real_inner_comm (V t) (A_alg a t)]
    dsimp only [A_alg, lagrangeElSummand]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  rw [show (fun t ↦ lam a t * (inner ℝ (A_alg a t) (V t) +
        inner ℝ (metricVectorField I μ a (F 0 t))
          (alongCurve cov (F 0) (alongCurve cov (F 0) V) t))) =
      fun t ↦ lam a t * inner ℝ (A_alg a t) (V t) +
        lam a t * inner ℝ (metricVectorField I μ a (F 0 t))
          (alongCurve cov (F 0) (alongCurve cov (F 0) V) t) from funext fun t ↦ by ring,
    intervalIntegral.integral_add halg_int hdiff_int,
    integral_double_ibp_acceleration I μ a hT hF hlam,
    ← intervalIntegral.integral_add halg_int
      (((hrhs_int a).sub halg_int).congr fun t _ ↦ by have := hpt t; linarith)]
  exact intervalIntegral.integral_congr fun t _ ↦ hpt t

/-- First variation of `augmentedAccelerationBienergy` along a `C⁴` clamped curve variation `F`. -/
theorem hasDerivAt_augmentedAccelerationBienergy {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {F : ℝ → ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : IsClampedCurveVariation I 4 F 0 T)
    (hlam : ∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) :
    HasDerivAt (fun s ↦ augmentedAccelerationBienergy I μ (F s) lam T)
      (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (alongCurve (leviCivitaConnection I Q) (F 0)
            (alongCurve (leviCivitaConnection I Q) (F 0)
              (acceleration (leviCivitaConnection I Q) (F 0))) t +
          (leviCivitaConnection I Q).curvatureTensor (F 0 t)
            (acceleration (leviCivitaConnection I Q) (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) +
          ∑ a : Fin m,
            (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t •
                metricVectorField I μ a (F 0 t) +
              (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
                alongCurve (leviCivitaConnection I Q) (F 0)
                  (fun r ↦ metricVectorField I μ a (F 0 r)) t +
              lam a t • alongCurve (leviCivitaConnection I Q) (F 0)
                (alongCurve (leviCivitaConnection I Q) (F 0)
                  (fun r ↦ metricVectorField I μ a (F 0 r))) t +
              lam a t • ((leviCivitaConnection I Q).curvatureTensor (F 0 t)
                  (metricVectorField I μ a (F 0 t))
                  (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) +
                leviCivitaConnection I Q (metricVectorField I μ a) (F 0 t)
                  (acceleration (leviCivitaConnection I Q) (F 0) t) -
                constraintBundleOp I μ a (F 0 t)
                  (acceleration (leviCivitaConnection I Q) (F 0) t))))) 0 := by
  simp only [augmentedAccelerationBienergy_def]
  refine (hF.hasDerivAt_curveBienergy.add
    (hasDerivAt_integral_accelerationConstraint I μ hT hF hlam)).congr_deriv ?_
  obtain ⟨W₀, hWo, hW_sub, hF0_W, hV_W⟩ := exists_open_variation_contMDiffOn I hT hF
  let cov := leviCivitaConnection I Q
  have hV_cont := hV_W.continuousOn.mono hW_sub
  have hJ1 := (continuousOn_inner_sectionAlong hV_cont
    (((contMDiffOn_open_bienergy_el_lift I hWo hF0_W).2.2.2.congr fun r _ ↦
      congrArg (TotalSpace.mk' E (F 0 r))
        (curveBitension_eq_iterated_alongCurve_add_curvature cov (F 0) r).symm).continuousOn.mono
      hW_sub)).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hJ2 := (continuousOn_inner_sectionAlong hV_cont
    (continuousOn_finset_sum_sectionAlong I (hF0_W.continuousOn.mono hW_sub) fun a ↦
      continuousOn_lagrangeSummand_sectionAlong I μ a hT hWo hW_sub hF0_W
        hlam)).intervalIntegrable_of_Icc (μ := volume) hT.le
  exact (intervalIntegral.integral_add hJ1 hJ2).symm.trans
    (intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [lagrangeElSummand]; rw [← inner_add_right])

private theorem hasDerivAt_accel_multiplier_integral {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {c : ℝ → Q} {T : ℝ} (hT : 0 < T) (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    {Λ : ℝ → Fin m → ℝ → ℝ}
    (hΛ : ∀ a, ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) :
    HasDerivAt
      (fun s ↦ ∫ t in (0 : ℝ)..T, ∑ a : Fin m,
        Λ s a t * (μ a).1 (c t) ![acceleration (leviCivitaConnection I Q) c t])
      (∫ t in (0 : ℝ)..T, ∑ a : Fin m,
        deriv (fun s ↦ Λ s a t) 0 *
          (μ a).1 (c t) ![acceleration (leviCivitaConnection I Q) c t]) 0 := by
  have hΛ1 : ∀ a, ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T) := fun a ↦
    (hΛ a).of_le one_le_two
  have hΦ_cd := contDiffOn_finset_sum_mul hΛ1 fun a ↦
    ((contDiffOn_eval_acceleration_curve I μ hT hc a).of_le one_le_two).comp
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn (fun _ hz ↦ hz.2)
  refine hasDerivAt_integral_Icc_of_contDiffOn hT isOpen_univ trivial hΦ_cd fun t ht ↦
    HasDerivAt.fun_sum fun a _ ↦ ?_
  have hdiff_at := ((hΛ1 a).differentiableOn one_ne_zero (0, t)
    ⟨trivial, Ioo_subset_Icc_self ht⟩).differentiableAt (mem_nhds_prod_iff.mpr
      ⟨univ, univ_mem, Ioo 0 T, Ioo_mem_nhds ht.1 ht.2,
        Set.prod_mono subset_rfl Ioo_subset_Icc_self⟩)
  have hd_a := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, t)) 0
    hdiff_at.hasFDerivAt (hasDerivAt_prodMk_left 0 t)
  exact (hd_a.mul_const _).congr_deriv (congrArg (· * _) hd_a.deriv.symm)

private theorem multiplier_stationarity_iff_accelerationConstraints {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {c : ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hlam : ∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) :
    (∀ ⦃Λ : ℝ → Fin m → ℝ → ℝ⦄, Λ 0 = lam →
      (∀ a, ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) →
      HasDerivAt (fun s ↦ augmentedAccelerationBienergy I μ c (Λ s) T) 0 0) ↔
    SatisfiesAccelerationConstraints I μ c T := by
  let cov := leviCivitaConnection I Q
  refine ⟨fun hstat a₀ t ht ↦ ?_, fun hcons Λ _ hΛ ↦ ?_⟩
  · classical
    let η : ℝ → ℝ := fun r ↦ (μ a₀).1 (c r) ![acceleration cov c r]
    let Λ : ℝ → Fin m → ℝ → ℝ := fun s a r ↦ lam a r + if a = a₀ then s * η r else 0
    have hη_cd : ContDiffOn ℝ 2 η (Icc 0 T) := contDiffOn_eval_acceleration_curve I μ hT hc a₀
    have hΛ_cd : ∀ a, ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T) := fun a ↦ by
      have hlam_z : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ lam a z.2) (univ ×ˢ Icc 0 T) :=
        (hlam a).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn (fun _ hz ↦ hz.2)
      by_cases ha : a = a₀
      · subst ha
        simpa [Λ] using hlam_z.add ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn.mul
          (hη_cd.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn (fun _ hz ↦ hz.2)))
      · simp [Λ, ha, hlam_z]
    have hd1 : HasDerivAt (fun s ↦ curveBienergy I c 0 T +
        ∫ r in (0 : ℝ)..T, ∑ a : Fin m, Λ s a r * (μ a).1 (c r) ![acceleration cov c r]) 0 0 := by
      simpa only [augmentedAccelerationBienergy_def] using hstat (by ext a r; simp [Λ]) hΛ_cd
    have heq := hd1.unique
      ((hasDerivAt_accel_multiplier_integral I μ hT hc hΛ_cd).const_add (curveBienergy I c 0 T))
    have hderiv_Λ : ∀ r : ℝ, ∑ a : Fin m, deriv (fun s ↦ Λ s a r) 0 *
        (μ a).1 (c r) ![acceleration cov c r] = η r ^ 2 := fun r ↦ by
      have h1 : ∀ a : Fin m, deriv (fun s ↦ Λ s a r) 0 = if a = a₀ then η r else 0 := fun a ↦ by
        by_cases ha : a = a₀ <;> simp [Λ, ha]
      simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, η, sq]
    rw [intervalIntegral.integral_congr fun r _ ↦ hderiv_Λ r] at heq
    have hsq_cont : ContinuousOn (fun r ↦ η r ^ 2) (Icc 0 T) := hη_cd.continuousOn.pow 2
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ sq_nonneg (η r))
      (hsq_cont.intervalIntegrable_of_Icc hT.le)).mp heq.symm
    exact sq_eq_zero_iff.mp (Set.EqOn.of_subset_closure
      (Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae)
        isOpen_Ioo (hsq_cont.mono Ioo_subset_Icc_self) continuousOn_const)
      hsq_cont continuousOn_const Ioo_subset_Icc_self (closure_Ioo hT.ne).symm.subset ht)
  · simp only [augmentedAccelerationBienergy_def]
    refine ((hasDerivAt_accel_multiplier_integral I μ hT hc hΛ).const_add
      (curveBienergy I c 0 T)).congr_deriv ((intervalIntegral.integral_congr fun t ht ↦ ?_).trans
        (intervalIntegral.integral_zero (μ := volume)))
    rw [uIcc_of_le hT.le] at ht
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hcons a t ht, mul_zero]

private theorem clamped_stationarity_iff_el_zero [I.Boundaryless] {J : (ℝ → Q) → ℝ}
    {c : ℝ → Q} {E_vec : ∀ t : ℝ, TangentSpace I (c t)} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hE_cont : ContinuousOn (fun t ↦ TotalSpace.mk' E (c t) (E_vec t)) (Icc 0 T))
    (hvar : ∀ ⦃F : ℝ → ℝ → Q⦄ (hF0 : F 0 = c), IsClampedCurveVariation I 4 F 0 T →
      HasDerivAt (fun s ↦ J (F s))
        (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t) (hF0 ▸ E_vec t)) 0) :
    (∀ ⦃F : ℝ → ℝ → Q⦄, F 0 = c → IsClampedCurveVariation I 4 F 0 T →
      HasDerivAt (fun s ↦ J (F s)) 0 0) ↔ (∀ t ∈ Icc 0 T, E_vec t = 0) := by
  refine ⟨fun hstat t ht ↦ eq_zero_on_Icc_of_integral_clamped_eq_zero (n := 4) (by norm_num) hT hc
      hE_cont (fun F hF0 hF ↦ by
        have hd := hvar hF0 hF; subst hF0; exact hd.unique (hstat rfl hF)) t ht,
    fun hEL F hF0 hF ↦ ?_⟩
  have hd := hvar hF0 hF; subst hF0
  refine hd.congr_deriv ((intervalIntegral.integral_congr fun t ht ↦ ?_).trans
    (intervalIntegral.integral_zero (μ := volume)))
  rw [uIcc_of_le hT.le] at ht; rw [hEL t ht, inner_zero_right]

/-- **Theorem 1** (`\label{main:theorem}`): necessary and sufficient Euler–Lagrange equations for
a `C⁴` curve `c` and `C²` multipliers `λ_a` on `[0, T]` (`0 < T`) to be a normal extremal of the
acceleration-constrained bienergy problem. -/
theorem isAccelerationConstraintNormalExtremal_iff [I.Boundaryless] {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {c : ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hlam : ∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) :
    IsAccelerationConstraintNormalExtremal I μ c lam T ↔
      (∀ t ∈ Icc 0 T,
        alongCurve (leviCivitaConnection I Q) c
          (alongCurve (leviCivitaConnection I Q) c (acceleration (leviCivitaConnection I Q) c)) t +
        (leviCivitaConnection I Q).curvatureTensor (c t)
          (acceleration (leviCivitaConnection I Q) c t)
          (curveVelocity I c t) (curveVelocity I c t) +
        ∑ a : Fin m,
          (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t • metricVectorField I μ a (c t) +
            (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
              alongCurve (leviCivitaConnection I Q) c (fun r ↦ metricVectorField I μ a (c r)) t +
            lam a t • alongCurve (leviCivitaConnection I Q) c
              (alongCurve (leviCivitaConnection I Q) c
                (fun r ↦ metricVectorField I μ a (c r))) t +
            lam a t • ((leviCivitaConnection I Q).curvatureTensor (c t)
                (metricVectorField I μ a (c t)) (curveVelocity I c t) (curveVelocity I c t) +
              leviCivitaConnection I Q (metricVectorField I μ a) (c t)
                (acceleration (leviCivitaConnection I Q) c t) -
              constraintBundleOp I μ a (c t) (acceleration (leviCivitaConnection I Q) c t))) = 0) ∧
      SatisfiesAccelerationConstraints I μ c T := by
  have hEL_iff := clamped_stationarity_iff_el_zero I
    (J := fun γ ↦ augmentedAccelerationBienergy I μ γ lam T) hT hc
    (continuousOn_accelerationElVec I μ hT hc hlam)
    (fun F hF0 hF ↦ by
      subst hF0; dsimp only [lagrangeElSummand]
      exact hasDerivAt_augmentedAccelerationBienergy I μ hT hF hlam)
  have hmul_iff := multiplier_stationarity_iff_accelerationConstraints I μ hT hc hlam
  exact ⟨fun ⟨_, _, hF_stat, hΛ_stat⟩ ↦ ⟨hEL_iff.mp hF_stat, hmul_iff.mp hΛ_stat⟩,
    fun ⟨hEL, hcons⟩ ↦ ⟨hc, hlam, hEL_iff.mpr hEL, hmul_iff.mpr hcons⟩⟩

/-- **Theorem 1** (`\label{main:theorem}`, necessity statement): every normal extremal `(c, λ)` of
the acceleration-constrained bienergy problem on `[0, T]` (`0 < T`) satisfies the fourth-order
covariant Euler–Lagrange equation together with the linear acceleration constraints. -/
theorem normalExtremal_acceleration_el [I.Boundaryless] {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {c : ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hext : IsAccelerationConstraintNormalExtremal I μ c lam T) :
    (∀ t ∈ Icc 0 T,
      alongCurve (leviCivitaConnection I Q) c
        (alongCurve (leviCivitaConnection I Q) c (acceleration (leviCivitaConnection I Q) c)) t +
      (leviCivitaConnection I Q).curvatureTensor (c t) (acceleration (leviCivitaConnection I Q) c t)
        (curveVelocity I c t) (curveVelocity I c t) +
      ∑ a : Fin m,
        (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t • metricVectorField I μ a (c t) +
          (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
            alongCurve (leviCivitaConnection I Q) c (fun r ↦ metricVectorField I μ a (c r)) t +
          lam a t • alongCurve (leviCivitaConnection I Q) c
            (alongCurve (leviCivitaConnection I Q) c
              (fun r ↦ metricVectorField I μ a (c r))) t +
          lam a t • ((leviCivitaConnection I Q).curvatureTensor (c t)
              (metricVectorField I μ a (c t)) (curveVelocity I c t) (curveVelocity I c t) +
            leviCivitaConnection I Q (metricVectorField I μ a) (c t)
              (acceleration (leviCivitaConnection I Q) c t) -
            constraintBundleOp I μ a (c t) (acceleration (leviCivitaConnection I Q) c t))) = 0) ∧
    SatisfiesAccelerationConstraints I μ c T :=
  (isAccelerationConstraintNormalExtremal_iff I μ hT hext.1 hext.2.1).mp hext

omit [T2Space Q] in
private theorem continuousOn_mgradient_along {V : Q → ℝ} {γ : ℝ → Q} {T : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 γ t)
    (hV : ∀ t ∈ Icc 0 T, ContMDiffAt I 𝓘(ℝ) 1 V (γ t)) :
    ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (mgradient I V (γ t))) (Icc 0 T) := by
  let _ : IsManifold I (0 + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : Q ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact fun t ht ↦ (((contMDiffAt_mgradient (n := 0) (by simpa using hV t ht)).comp t
    ((hγ t ht).of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 4))).continuousAt.continuousWithinAt)

private theorem continuousOn_obstacleElVec {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {σ : ℝ} {V : Q → ℝ} {c : ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hV : ∀ t ∈ Icc 0 T, ContMDiffAt I 𝓘(ℝ) 1 V (c t))
    (hlam : ∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) :
    ContinuousOn
      (fun t ↦ TotalSpace.mk' E (c t)
        (alongCurve (leviCivitaConnection I Q) c
          (alongCurve (leviCivitaConnection I Q) c (acceleration (leviCivitaConnection I Q) c)) t +
        (leviCivitaConnection I Q).curvatureTensor (c t)
          (acceleration (leviCivitaConnection I Q) c t)
          (curveVelocity I c t) (curveVelocity I c t) -
        σ • acceleration (leviCivitaConnection I Q) c t + (1 / 2 : ℝ) • mgradient I V (c t) +
        ∑ a : Fin m, lagrangeElSummand I μ c lam T a t)) (Icc 0 T) := by
  obtain ⟨W₀, hWo, hW_sub, hc_W⟩ := exists_open_contMDiffOn_four I hT hc
  refine (continuousOn_add_sectionAlong I
    (continuousOn_sub_sectionAlong I (continuousOn_accelerationElVec I μ hT hc hlam)
      (continuousOn_smul_sectionAlong I (φ := fun _ : ℝ ↦ σ)
        (fun _ _ ↦ continuousWithinAt_const)
        ((contMDiffOn_open_bienergy_el_lift I hWo hc_W).1.continuousOn.mono hW_sub)))
    (continuousOn_smul_sectionAlong I (φ := fun _ : ℝ ↦ (1 / 2 : ℝ))
      (fun _ _ ↦ continuousWithinAt_const)
      (continuousOn_mgradient_along I hc hV))).congr fun t _ ↦ ?_
  dsimp only; congr 1; abel

/-- First variation of `augmentedAccelerationObstacleEnergy` (Section 4) along a `C⁴` clamped
curve variation `F`. -/
theorem hasDerivAt_augmentedAccelerationObstacleEnergy {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {σ : ℝ} {V : Q → ℝ} {F : ℝ → ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : IsClampedCurveVariation I 4 F 0 T)
    (hV : ∀ t ∈ Icc 0 T, ContMDiffAt I 𝓘(ℝ) 1 V (F 0 t))
    (hlam : ∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) :
    HasDerivAt (fun s ↦ augmentedAccelerationObstacleEnergy I μ σ V (F s) lam T)
      (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (alongCurve (leviCivitaConnection I Q) (F 0)
          (alongCurve (leviCivitaConnection I Q) (F 0)
            (acceleration (leviCivitaConnection I Q) (F 0))) t +
        (leviCivitaConnection I Q).curvatureTensor (F 0 t)
          (acceleration (leviCivitaConnection I Q) (F 0) t)
          (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) -
        σ • acceleration (leviCivitaConnection I Q) (F 0) t +
        (1 / 2 : ℝ) • mgradient I V (F 0 t) +
        ∑ a : Fin m,
          (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t •
              metricVectorField I μ a (F 0 t) +
            (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
              alongCurve (leviCivitaConnection I Q) (F 0)
                (fun r ↦ metricVectorField I μ a (F 0 r)) t +
            lam a t • alongCurve (leviCivitaConnection I Q) (F 0)
              (alongCurve (leviCivitaConnection I Q) (F 0)
                (fun r ↦ metricVectorField I μ a (F 0 r))) t +
            lam a t • ((leviCivitaConnection I Q).curvatureTensor (F 0 t)
                (metricVectorField I μ a (F 0 t))
                (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) +
              leviCivitaConnection I Q (metricVectorField I μ a) (F 0 t)
                (acceleration (leviCivitaConnection I Q) (F 0) t) -
              constraintBundleOp I μ a (F 0 t)
                (acceleration (leviCivitaConnection I Q) (F 0) t))))) 0 := by
  have hF0 : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 (F 0) t := fun t ht ↦
    hF.contMDiffAt_apply_zero (by rwa [uIcc_of_le hT.le])
  rw [show (fun s ↦ augmentedAccelerationObstacleEnergy I μ σ V (F s) lam T) =
      fun s ↦ augmentedAccelerationBienergy I μ (F s) lam T +
        σ * energy I (F s) 0 T + (∫ t in (0 : ℝ)..T, V (F s t)) / 2 from funext fun s ↦ by
      dsimp only [augmentedAccelerationObstacleEnergy, augmentedAccelerationBienergy]; ring]
  refine (((hasDerivAt_augmentedAccelerationBienergy I μ hT hF hlam).fun_add
    ((hF.isFixedEndpointVariation.of_le (by norm_num)).hasDerivAt_energy.const_mul σ)).fun_add
      ((hasDerivAt_integral_potential
        (fun t ht ↦ (hF.contMDiffAt ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4))
        (by rwa [uIcc_of_le hT.le])).div_const 2)).congr_deriv ?_
  obtain ⟨W₀, hWo, hW_sub, hF0_W, hV_W⟩ := exists_open_variation_contMDiffOn I hT hF
  have hVF_cont := hV_W.continuousOn.mono hW_sub
  have hint_el := (continuousOn_inner_sectionAlong hVF_cont
    (continuousOn_accelerationElVec I μ hT hF0 hlam)).intervalIntegrable_of_Icc (μ := volume) hT.le
  dsimp only [lagrangeElSummand] at hint_el
  have hint_en := (continuousOn_inner_sectionAlong hVF_cont
    ((contMDiffOn_open_bienergy_el_lift I hWo hF0_W).1.continuousOn.mono
      hW_sub)).intervalIntegrable_of_Icc (μ := volume) hT.le
  rw [show ((∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t) _) +
        σ * (-∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
          (acceleration (leviCivitaConnection I Q) (F 0) t)) +
        (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t) (mgradient I V (F 0 t))) / 2) =
      (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t) _) -
        σ * (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
          (acceleration (leviCivitaConnection I Q) (F 0) t)) +
        (1 / 2 : ℝ) *
          (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t) (mgradient I V (F 0 t))) by ring,
    ← intervalIntegral.integral_const_mul σ, ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
    ← intervalIntegral.integral_sub hint_el (hint_en.const_mul σ),
    ← intervalIntegral.integral_add (hint_el.sub (hint_en.const_mul σ))
      (((continuousOn_inner_sectionAlong hVF_cont
        (continuousOn_mgradient_along I hF0 hV)).intervalIntegrable_of_Icc
        (μ := volume) hT.le).const_mul (1 / 2 : ℝ))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]; ring

/-- **Section 4 Theorem** (`\label{Obs:avoidance:sec}`, lines 388–397): necessary and sufficient
Euler–Lagrange equations for a `C⁴` curve `c` and `C²` multipliers `λ_a` on `[0, T]` (`0 < T`) to be
a normal extremal of the acceleration-constrained obstacle avoidance functional. -/
theorem isAccelerationObstacleNormalExtremal_iff [I.Boundaryless] {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {σ : ℝ} {V : Q → ℝ} {c : ℝ → Q} {lam : Fin m → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hV : ∀ t ∈ Icc 0 T, ContMDiffAt I 𝓘(ℝ) 1 V (c t))
    (hlam : ∀ a, ContDiffOn ℝ 2 (lam a) (Icc 0 T)) :
    IsAccelerationObstacleNormalExtremal I μ σ V c lam T ↔
      (∀ t ∈ Icc 0 T,
        alongCurve (leviCivitaConnection I Q) c
          (alongCurve (leviCivitaConnection I Q) c (acceleration (leviCivitaConnection I Q) c)) t +
        (leviCivitaConnection I Q).curvatureTensor (c t)
          (acceleration (leviCivitaConnection I Q) c t)
          (curveVelocity I c t) (curveVelocity I c t) -
        σ • acceleration (leviCivitaConnection I Q) c t + (1 / 2 : ℝ) • mgradient I V (c t) +
        ∑ a : Fin m,
          (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t • metricVectorField I μ a (c t) +
            (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
              alongCurve (leviCivitaConnection I Q) c (fun r ↦ metricVectorField I μ a (c r)) t +
            lam a t • alongCurve (leviCivitaConnection I Q) c
              (alongCurve (leviCivitaConnection I Q) c
                (fun r ↦ metricVectorField I μ a (c r))) t +
            lam a t • ((leviCivitaConnection I Q).curvatureTensor (c t)
                (metricVectorField I μ a (c t)) (curveVelocity I c t) (curveVelocity I c t) +
              leviCivitaConnection I Q (metricVectorField I μ a) (c t)
                (acceleration (leviCivitaConnection I Q) c t) -
              constraintBundleOp I μ a (c t) (acceleration (leviCivitaConnection I Q) c t))) = 0) ∧
      SatisfiesAccelerationConstraints I μ c T := by
  have hEL_iff := clamped_stationarity_iff_el_zero I
    (J := fun γ ↦ augmentedAccelerationObstacleEnergy I μ σ V γ lam T) hT hc
    (continuousOn_obstacleElVec I μ hT hc hV hlam)
    (fun F hF0 hF ↦ by
      subst hF0; dsimp only [lagrangeElSummand]
      exact hasDerivAt_augmentedAccelerationObstacleEnergy I μ hT hF hV hlam)
  have hmul :
      (∀ ⦃Λ : ℝ → Fin m → ℝ → ℝ⦄, Λ 0 = lam →
        (∀ a, ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) →
        HasDerivAt (fun s ↦ augmentedAccelerationObstacleEnergy I μ σ V c (Λ s) T) 0 0) ↔
      SatisfiesAccelerationConstraints I μ c T := by
    simp_rw [show ∀ Λ : ℝ → Fin m → ℝ → ℝ,
        (fun s ↦ augmentedAccelerationObstacleEnergy I μ σ V c (Λ s) T) =
        fun s ↦ (σ * energy I c 0 T + (∫ t in (0 : ℝ)..T, V (c t)) / 2) +
          augmentedAccelerationBienergy I μ c (Λ s) T from fun Λ ↦ funext fun s ↦ by
      dsimp only [augmentedAccelerationObstacleEnergy, augmentedAccelerationBienergy]; ring]
    have hiff := multiplier_stationarity_iff_accelerationConstraints I μ hT hc hlam
    exact ⟨fun h ↦ hiff.mp fun Λ hΛ0 hΛ ↦ ((h hΛ0 hΛ).const_add
        (-(σ * energy I c 0 T + (∫ t in (0 : ℝ)..T, V (c t)) / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring),
      fun hcons Λ hΛ0 hΛ ↦ (hiff.mpr hcons hΛ0 hΛ).const_add _⟩
  exact ⟨fun ⟨_, _, _, hF_stat, hΛ_stat⟩ ↦ ⟨hEL_iff.mp hF_stat, hmul.mp hΛ_stat⟩,
    fun ⟨hEL, hcons⟩ ↦ ⟨hc, hV, hlam, hEL_iff.mpr hEL, hmul.mpr hcons⟩⟩

/-- **Section 4 Theorem** (`\label{Obs:avoidance:sec}`, necessity statement): every normal extremal
`(c, λ)` of the acceleration-constrained obstacle avoidance problem on `[0, T]` (`0 < T`) satisfies
the modified fourth-order Euler–Lagrange equation with `- σ D²c/dt² + (1/2) grad V` and the
linear acceleration constraints. -/
theorem normalExtremal_accelerationObstacle_el [I.Boundaryless] {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {σ : ℝ} {V : Q → ℝ} {c : ℝ → Q} {lam : Fin m → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T)
    (hext : IsAccelerationObstacleNormalExtremal I μ σ V c lam T) :
    (∀ t ∈ Icc 0 T,
      alongCurve (leviCivitaConnection I Q) c
        (alongCurve (leviCivitaConnection I Q) c (acceleration (leviCivitaConnection I Q) c)) t +
      (leviCivitaConnection I Q).curvatureTensor (c t) (acceleration (leviCivitaConnection I Q) c t)
        (curveVelocity I c t) (curveVelocity I c t) -
      σ • acceleration (leviCivitaConnection I Q) c t + (1 / 2 : ℝ) • mgradient I V (c t) +
      ∑ a : Fin m,
        (derivWithin (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) t • metricVectorField I μ a (c t) +
          (2 : ℝ) • derivWithin (lam a) (Icc 0 T) t •
            alongCurve (leviCivitaConnection I Q) c (fun r ↦ metricVectorField I μ a (c r)) t +
          lam a t • alongCurve (leviCivitaConnection I Q) c
            (alongCurve (leviCivitaConnection I Q) c
              (fun r ↦ metricVectorField I μ a (c r))) t +
          lam a t • ((leviCivitaConnection I Q).curvatureTensor (c t)
              (metricVectorField I μ a (c t)) (curveVelocity I c t) (curveVelocity I c t) +
            leviCivitaConnection I Q (metricVectorField I μ a) (c t)
              (acceleration (leviCivitaConnection I Q) c t) -
            constraintBundleOp I μ a (c t) (acceleration (leviCivitaConnection I Q) c t))) = 0) ∧
    SatisfiesAccelerationConstraints I μ c T :=
  (isAccelerationObstacleNormalExtremal_iff I μ hT hext.1 hext.2.1 hext.2.2.1).mp hext

end AccelerationVariational

section SphereWitness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private theorem fact_finrank_E3 : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
attribute [local instance] fact_finrank_E3

private def sphereE (i : Fin 3) : E3 := EuclideanSpace.single i 1
private theorem inner_sphereE_eq (i j : Fin 3) :
    inner ℝ (sphereE i) (sphereE j) = if i = j then 1 else 0 := by
  simp [sphereE, EuclideanSpace.inner_single_left]

private theorem norm_sphereE_comb {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • sphereE 0 + b • sphereE 1‖ = 1 := by
  have hsq : ‖a • sphereE 0 + b • sphereE 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_sphereE_eq]; norm_num; linear_combination hab
  nlinarith [norm_nonneg (a • sphereE 0 + b • sphereE 1)]

private def equatorAmb (t : ℝ) : E3 := Real.cos t • sphereE 0 + Real.sin t • sphereE 1
private def equatorCurve (t : ℝ) : Metric.sphere (0 : E3) 1 :=
  ⟨equatorAmb t, by simp [equatorAmb, norm_sphereE_comb (Real.cos_sq_add_sin_sq t)]⟩
private theorem contMDiff_equatorCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ω equatorCurve :=
  ((Real.contDiff_cos.smul contDiff_const).add
    (Real.contDiff_sin.smul contDiff_const)).contMDiff.codRestrict_sphere _
private def equatorVelAmb (t : ℝ) : E3 := (-Real.sin t) • sphereE 0 + Real.cos t • sphereE 1

private theorem mvfderiv_coe_curveVelocity_equator (t : ℝ) :
    mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : E3) 1 → E3)
      (equatorCurve t) (curveVelocity (𝓡 2) equatorCurve t) = equatorVelAmb t :=
  (hasDerivAt_comp_curve
    ((contMDiff_coe_sphere.mdifferentiable (by norm_num : (ω : WithTop ℕ∞) ≠ 0)) (equatorCurve t))
    (hasMFDerivAt_curveVelocity
      ((contMDiff_equatorCurve t).mdifferentiableAt (by norm_num)))).unique
    (((Real.hasDerivAt_cos t).smul_const (sphereE 0)).add
      ((Real.hasDerivAt_sin t).smul_const (sphereE 1)))

private theorem curveVelocity_equator_ne_zero (t : ℝ) :
    curveVelocity (𝓡 2) equatorCurve t ≠ 0 := by
  intro h0
  have hv := mvfderiv_coe_curveVelocity_equator t; rw [h0, map_zero] at hv
  have hnorm : ‖equatorVelAmb t‖ = 1 :=
    norm_sphereE_comb (by linear_combination Real.cos_sq_add_sin_sq t)
  rw [← hv, norm_zero] at hnorm; norm_num at hnorm

private theorem exists_sphere_section_eq (p : Metric.sphere (0 : E3) 1)
    (v : TangentSpace (𝓡 2) p) :
    ∃ X : ∀ q : Metric.sphere (0 : E3) 1, TangentSpace (𝓡 2) q,
      (∀ q : Metric.sphere (0 : E3) 1, MDifferentiableAt (𝓡 2) (𝓡 2).tangent
        (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y (X y)) q) ∧ X p = v := by
  let a₀ : E3 := mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : E3) 1 → E3) p v
  let X : ∀ q : Metric.sphere (0 : E3) 1, TangentSpace (𝓡 2) q :=
    fun q ↦ Manifold.mgradient (𝓡 2) (fun y : Metric.sphere (0 : E3) 1 ↦ inner ℝ a₀ (y : E3)) q
  have hX_sm : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun q ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) q (X q)) :=
    Manifold.contMDiff_mgradient
      (((innerSL ℝ a₀).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top)
  refine ⟨X, fun q ↦ (hX_sm q).mdifferentiableAt (by simp), ?_⟩
  apply injective_mvfderiv_subtypeVal_sphere p
  rw [mvfderiv_coe_mgradient_inner_coe_sphere, real_inner_comm,
    inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]

private theorem acceleration_equator_eq_zero (t : ℝ) :
    acceleration (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : E3) 1)) equatorCurve t = 0 := by
  let cov := leviCivitaConnection (𝓡 2) (Metric.sphere (0 : E3) 1)
  let ι : Metric.sphere (0 : E3) 1 → E3 := (↑)
  have hm := isMetricCompatible_leviCivitaConnection (I := 𝓡 2) (M := Metric.sphere (0 : E3) 1)
  have hlc := isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2) (M := Metric.sphere (0 : E3) 1)
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_zero_left]
  obtain ⟨W, hW_md, hWt⟩ := exists_sphere_section_eq (equatorCurve t) w
  obtain ⟨Xv, hXv_md, hXvt⟩ :=
    exists_sphere_section_eq (equatorCurve t) (curveVelocity (𝓡 2) equatorCurve t)
  have hc_md : ∀ r : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) equatorCurve r := fun r ↦
    (contMDiff_equatorCurve r).mdifferentiableAt (by norm_num)
  have hvel_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2).tangent 2
      (fun r ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2))
        (equatorCurve r) (curveVelocity (𝓡 2) equatorCurve r)) := fun r ↦
    contMDiffAt_curveVelocity_of_contMDiffAt (𝓡 2) (m := 2) (by norm_num)
      ((contMDiff_equatorCurve r).of_le (by simp))
  have hbase := FiberBundle.mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 2))
    (TangentSpace (𝓡 2)) (equatorCurve t)
  have hprod1 := hm.hasDerivAt_inner_alongCurve (hc_md t)
    (differentiableAt_sectionCoord equatorCurve (curveVelocity (𝓡 2) equatorCurve)
      ((hvel_sm t).mdifferentiableAt two_ne_zero) hbase)
    (differentiableAt_sectionCoord equatorCurve (fun r ↦ W (equatorCurve r))
      ((hW_md (equatorCurve t)).comp t (hc_md t)) hbase)
  rw [← acceleration_def, alongCurve_pullback cov equatorCurve W
    (hasMFDerivAt_curveVelocity (hc_md t)) (hW_md (equatorCurve t))] at hprod1
  have hι_sm : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ω ι := contMDiff_coe_sphere
  have hd_vel : HasDerivAt equatorVelAmb (-equatorAmb t) t :=
    (((Real.hasDerivAt_sin t).neg.smul_const (sphereE 0)).add
      ((Real.hasDerivAt_cos t).smul_const (sphereE 1))).congr_deriv
      (by simp only [equatorAmb, neg_add_rev, neg_smul]; abel)
  have heq : (fun r : ℝ ↦ inner ℝ (curveVelocity (𝓡 2) equatorCurve r) (W (equatorCurve r))) =
      fun r : ℝ ↦ inner ℝ (equatorVelAmb r)
        (mvfderiv (𝓡 2) ι (equatorCurve r) (W (equatorCurve r))) := funext fun r ↦ by
    rw [inner_tangentSpace_sphere, mvfderiv_coe_curveVelocity_equator r]
  have hprod2 := (hd_vel.inner ℝ (hasDerivAt_comp_curve
    (TauCeti.mdifferentiableAt_mvfderiv_apply
      ((hι_sm (equatorCurve t)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ω))
      (by simp) (hW_md (equatorCurve t)))
    (hasMFDerivAt_curveVelocity (hc_md t)))).congr_deriv (add_comm _ _)
  simp only [Function.comp_def] at hprod2
  rw [← heq] at hprod2
  have heq_deriv := hprod1.unique hprod2
  have hgauss := hlc.inner_apply_eq_inner_mvfderiv
    ((hι_sm (equatorCurve t)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ω))
    (fun y u v ↦ inner_tangentSpace_sphere y u v)
    (hXv_md (equatorCurve t)) (hW_md (equatorCurve t)) (curveVelocity (𝓡 2) equatorCurve t)
  rw [hXvt] at hgauss; dsimp only [cov] at heq_deriv
  rw [real_inner_comm ((leviCivitaConnection (𝓡 2) (Metric.sphere (0 : E3) 1)) W (equatorCurve t)
      (curveVelocity (𝓡 2) equatorCurve t)) (curveVelocity (𝓡 2) equatorCurve t),
    hgauss, mvfderiv_coe_curveVelocity_equator t, hWt] at heq_deriv
  have horth : inner ℝ (-equatorAmb t) (mvfderiv (𝓡 2) ι (equatorCurve t) w) = 0 := by
    rw [inner_neg_left]
    change -inner ℝ (equatorCurve t : E3) (mvfderiv (𝓡 2) Subtype.val (equatorCurve t) w) = 0
    rw [inner_coe_mvfderiv_subtypeVal_sphere, neg_zero]
  rw [horth, zero_add, real_inner_comm (equatorVelAmb t)
    (mvfderiv (𝓡 2) (fun y ↦ mvfderiv (𝓡 2) ι y (W y)) (equatorCurve t)
      (curveVelocity (𝓡 2) equatorCurve t))] at heq_deriv
  linarith

private def sphereHeightZ : C^∞⟮𝓡 2, Metric.sphere (0 : E3) 1; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun p : Metric.sphere (0 : E3) 1 ↦ inner ℝ (sphereE 2) (p : E3),
    (innerSL ℝ (sphereE 2)).contDiff.contMDiff.comp contMDiff_coe_sphere⟩

private def sphereConstraintForm : Fin 1 → SmoothForm (𝓡 2) (Metric.sphere (0 : E3) 1) ℝ 1 :=
  fun _ ↦ mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction sphereHeightZ)

private theorem metricVectorField_sphereConstraintForm_equator_ne_zero (t : ℝ) :
    metricVectorField (𝓡 2) sphereConstraintForm 0 (equatorCurve t) ≠ 0 := by
  intro h0
  have hsq := norm_mgradient_inner_coe_sphere_sq (n := 2) (sphereE 2) (equatorCurve t)
  have hgrad : metricVectorField (𝓡 2) sphereConstraintForm 0 (equatorCurve t) =
      Manifold.mgradient (𝓡 2)
        (fun q : Metric.sphere (0 : E3) 1 ↦ inner ℝ (sphereE 2) (q : E3)) (equatorCurve t) := by
    refine ext_inner_left ℝ fun v ↦ ?_
    simp only [inner_metricVectorField_right, sphereConstraintForm, mextDerivₗ_zero_apply,
      SmoothForm.ofFunction_apply_zero]
    change mvfderiv (𝓡 2) (fun q : Metric.sphere (0 : E3) 1 ↦ inner ℝ (sphereE 2) (q : E3))
      (equatorCurve t) v = _
    rw [← Manifold.inner_mgradient (I := 𝓡 2)
        (f := fun q : Metric.sphere (0 : E3) 1 ↦ inner ℝ (sphereE 2) (q : E3)),
      real_inner_comm]
  rw [← hgrad, h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hnorm2 : ‖sphereE 2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sphereE_eq]; simp
  have hz : inner ℝ (sphereE 2) (equatorCurve t : E3) = 0 := by
    change inner ℝ (sphereE 2) (equatorAmb t) = 0
    simp [equatorAmb, inner_add_right, real_inner_smul_right, inner_sphereE_eq]
  rw [hnorm2, hz] at hsq; norm_num at hsq

/-- **Curved Riemannian intended-domain witness on `S²`**: on the round unit 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` over `[0, 1]`, there exist a smooth constraint
one-form `μ`, a smooth curve `c`, and smooth Lagrange multipliers `λ` such that `(c, λ)` is a
normal extremal of Theorem 1 satisfying the linear acceleration constraints, with non-constant
velocity `c'(t) ≠ 0`, nonvanishing constraint vector field `X_0(c(t)) ≠ 0`, and nonvanishing
Riemann curvature tensor `R(X_0(c(0)), c'(0)) c'(0) ≠ 0`. -/
theorem exists_sphereTwo_accelerationConstraintNormalExtremal :
    ∃ (μ : Fin 1 → SmoothForm (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 1)
      (c : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (lam : Fin 1 → ℝ → ℝ),
      IsAccelerationConstraintNormalExtremal (𝓡 2) μ c lam 1 ∧
      SatisfiesAccelerationConstraints (𝓡 2) μ c 1 ∧
      (∀ t : ℝ, curveVelocity (𝓡 2) c t ≠ 0) ∧
      (∀ t : ℝ, metricVectorField (𝓡 2) μ 0 (c t) ≠ 0) ∧
      (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).curvatureTensor
        (c 0) (metricVectorField (𝓡 2) μ 0 (c 0)) (curveVelocity (𝓡 2) c 0)
        (curveVelocity (𝓡 2) c 0) ≠ 0 := by
  have hacc0 : ∀ (a : Fin 1) (t : ℝ), (sphereConstraintForm a).1 (equatorCurve t)
      ![acceleration (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : E3) 1)) equatorCurve t] = 0 :=
    fun a t ↦ by
      rw [acceleration_equator_eq_zero]
      exact ((sphereConstraintForm a).1 (equatorCurve t)).map_coord_zero (0 : Fin 1) rfl
  refine ⟨sphereConstraintForm, equatorCurve, fun _ _ ↦ 0, ?_, fun a t _ ↦ hacc0 a t,
    curveVelocity_equator_ne_zero, metricVectorField_sphereConstraintForm_equator_ne_zero, ?_⟩
  · refine (isAccelerationConstraintNormalExtremal_iff (𝓡 2) sphereConstraintForm zero_lt_one
      (fun t _ ↦ (contMDiff_equatorCurve t).of_le (by simp))
      (fun _ ↦ contDiffOn_const)).mpr ⟨fun t _ ↦ ?_, fun a t _ ↦ hacc0 a t⟩
    have h0_sec :
        acceleration (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : E3) 1)) equatorCurve =
          fun _ ↦ 0 := funext acceleration_equator_eq_zero
    have halong0 : (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : E3) 1)).alongCurve
        equatorCurve (fun _ ↦ 0) = fun _ ↦ 0 := by
      ext r; simp [alongCurve_apply, alongCurveInChartWithin_apply, map_zero, zero_apply]
    rw [h0_sec, halong0, halong0]; simp
  · rw [curvatureTensor_sphere]
    have hu_norm : inner ℝ (curveVelocity (𝓡 2) equatorCurve 0)
        (curveVelocity (𝓡 2) equatorCurve 0) = 1 := by
      rw [inner_tangentSpace_sphere, mvfderiv_coe_curveVelocity_equator 0]
      simp [equatorVelAmb, sphereE]
    have hwu : inner ℝ (metricVectorField (𝓡 2) sphereConstraintForm 0 (equatorCurve 0))
        (curveVelocity (𝓡 2) equatorCurve 0) = 0 := by
      simp only [inner_metricVectorField_left, sphereConstraintForm, mextDerivₗ_zero_apply,
        SmoothForm.ofFunction_apply_zero]
      change mvfderiv (𝓡 2) (fun q : Metric.sphere (0 : E3) 1 ↦ inner ℝ (sphereE 2) (q : E3))
        (equatorCurve 0) (curveVelocity (𝓡 2) equatorCurve 0) = 0
      rw [mvfderiv_inner_coe_sphere, mvfderiv_coe_curveVelocity_equator 0]
      simp [equatorVelAmb, inner_sphereE_eq]
    rw [hu_norm, hwu, one_smul, zero_smul, sub_zero]
    exact metricVectorField_sphereConstraintForm_equator_ne_zero 0

end SphereWitness

end Papers.arxiv_2202_11600
