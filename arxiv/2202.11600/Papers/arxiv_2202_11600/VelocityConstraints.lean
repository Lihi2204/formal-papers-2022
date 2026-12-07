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
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Variational Problems with Linear Constraints on Velocities (Section 2 & Remark 1)

Formalizes Section 2 (`samplepaper.tex` lines 99–175) and Remark 1 of
Alexandre Anahory Simoes and Leonardo Colombo,
*Variational problems on Riemannian manifolds with constrained accelerations* (`arXiv:2202.11600`):

1. Linear velocity constraints (Eq. (2), `SatisfiesVelocityConstraints`), the
   augmented velocity-constrained bienergy functional `augmentedVelocityBienergy`, and normal
   extremality (`IsVelocityConstraintNormalExtremal`).
2. First variation formula (`hasDerivAt_augmentedVelocityBienergy`) and Euler–Lagrange
   characterization (`isVelocityConstraintNormalExtremal_iff`):
   `D⁴c/dt⁴ + R(D²c/dt², \dot{c})\dot{c} = ∑_a (\dot{λ}_a X_a + λ_a S_a(\dot{c}))`.
3. Remark 1 (`augmentedVelocityObstacleEnergy`, `IsVelocityObstacleNormalExtremal`,
   `isVelocityObstacleNormalExtremal_iff`): extension with squared-speed penalty `σ ‖\dot{c}‖²` and
   potential `V : Q → ℝ`, yielding
   `D⁴c/dt⁴ + R(D²c/dt², \dot{c})\dot{c} - σ D²c/dt² + (1/2) grad V =`
   `∑_a (\dot{λ}_a X_a + λ_a S_a(\dot{c}))`.

## Main declarations
* `Papers.«arxiv-2202.11600».SatisfiesVelocityConstraints`: linear nonholonomic velocity
  constraints `⟪μ^a(c(t)), \dot{c}(t)⟫ = 0`.
* `Papers.«arxiv-2202.11600».augmentedVelocityBienergy`,
  `Papers.«arxiv-2202.11600».IsVelocityConstraintNormalExtremal`: augmented Lagrangian functional
  and normal extremal predicate for velocity-constrained cubics.
* `Papers.«arxiv-2202.11600».isVelocityConstraintNormalExtremal_iff`: necessary and sufficient
  Euler–Lagrange equations for normal extremals in Section 2.
* `Papers.«arxiv-2202.11600».augmentedVelocityObstacleEnergy`,
  `Papers.«arxiv-2202.11600».IsVelocityObstacleNormalExtremal`,
  `Papers.«arxiv-2202.11600».isVelocityObstacleNormalExtremal_iff`: Remark 1 with speed weight `σ`
  and obstacle potential `V`.

## Source correspondence
* `samplepaper.tex`:
  * Eq. (2) (`samplepaper.tex:116`): `SatisfiesVelocityConstraints`
  * Section 2 Euler–Lagrange equation (lines 127–142):
    `isVelocityConstraintNormalExtremal_iff`
  * Remark 1 (lines 167–175): `isVelocityObstacleNormalExtremal_iff`
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_11600

section VelocityDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 2 Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I 1 E (fun q : Q ↦ TangentSpace I q)]

/-- Linear nonholonomic constraints on velocities (Eq. (2), `samplepaper.tex:116`):
`⟪μ^a(c(t)), \dot{c}(t)⟫ = 0` for every `a : Fin m` and `t ∈ [0, T]`. -/
def SatisfiesVelocityConstraints {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (T : ℝ) : Prop :=
  ∀ (a : Fin m) (t : ℝ), t ∈ Icc 0 T → (μ a).1 (c t) ![curveVelocity I c t] = 0

omit [FiniteDimensional ℝ E]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I 1 E (fun q : Q ↦ TangentSpace I q)] in
/-- Unfolding lemma for `SatisfiesVelocityConstraints`. -/
theorem satisfiesVelocityConstraints_def {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (T : ℝ) :
    SatisfiesVelocityConstraints I μ c T ↔
      ∀ (a : Fin m) (t : ℝ), t ∈ Icc 0 T → (μ a).1 (c t) ![curveVelocity I c t] = 0 :=
  Iff.rfl

omit [FiniteDimensional ℝ E]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I 1 E (fun q : Q ↦ TangentSpace I q)] in
/-- Characterization of `SatisfiesVelocityConstraints`. -/
@[simp, grind =]
theorem satisfiesVelocityConstraints_iff {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (T : ℝ) :
    SatisfiesVelocityConstraints I μ c T ↔
      ∀ (a : Fin m) (t : ℝ), t ∈ Icc 0 T → (μ a).1 (c t) ![curveVelocity I c t] = 0 :=
  Iff.rfl

/-- The augmented bienergy functional with Lagrange multipliers `λ_a : ℝ → ℝ` for velocity
constraints (`\mathcal{L}` in Section 2):
`∫_0^T (½ ‖D²c/dt²‖² + ∑_a λ_a(t) ⟪μ^a(c(t)), \dot{c}(t)⟫) dt`. -/
def augmentedVelocityBienergy {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) : ℝ :=
  curveBienergy I c 0 T +
    ∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t * (μ a).1 (c t) ![curveVelocity I c t]

/-- Unfolding lemma for `augmentedVelocityBienergy`. -/
theorem augmentedVelocityBienergy_def {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) :
    augmentedVelocityBienergy I μ c lam T =
      curveBienergy I c 0 T +
        ∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t * (μ a).1 (c t) ![curveVelocity I c t] := by
  rfl

/-- The potential- and velocity-augmented functional of Remark 1:
`∫_0^T (½ (‖D²c/dt²‖² + σ ‖\dot{c}‖² + V(c(t))) + ∑_a λ_a(t) ⟪μ^a(c(t)), \dot{c}(t)⟫) dt`. -/
def augmentedVelocityObstacleEnergy {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (σ : ℝ) (V : Q → ℝ) (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) : ℝ :=
  curveBienergy I c 0 T + σ * energy I c 0 T +
    (∫ t in (0 : ℝ)..T, V (c t)) / 2 +
    ∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t * (μ a).1 (c t) ![curveVelocity I c t]

/-- Unfolding lemma for `augmentedVelocityObstacleEnergy`. -/
theorem augmentedVelocityObstacleEnergy_def {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (σ : ℝ) (V : Q → ℝ) (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) :
    augmentedVelocityObstacleEnergy I μ σ V c lam T =
      curveBienergy I c 0 T + σ * energy I c 0 T +
        (∫ t in (0 : ℝ)..T, V (c t)) / 2 +
        ∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t * (μ a).1 (c t) ![curveVelocity I c t] := by
  rfl

end VelocityDefs

section VelocityVariational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)]

/-- A pair `(c, λ)` is a **normal extremal** of the velocity-constrained bienergy problem on
`[0, T]` when `c` is `C⁴` on `[0, T]`, `λ_a` is `C¹` on `[0, T]`, and `(c, λ)` is stationary
for `augmentedVelocityBienergy` under all `C⁴` clamped curve variations `F` of `c` and all `C¹`
multiplier variations `Λ` of `λ`. -/
def IsVelocityConstraintNormalExtremal {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t) ∧
    (∀ a, ContDiffOn ℝ 1 (lam a) (Icc 0 T)) ∧
    (∀ ⦃F : ℝ → ℝ → Q⦄, F 0 = c → IsClampedCurveVariation I 4 F 0 T →
      HasDerivAt (fun s ↦ augmentedVelocityBienergy I μ (F s) lam T) 0 0) ∧
    (∀ ⦃Λ : ℝ → Fin m → ℝ → ℝ⦄, Λ 0 = lam →
      (∀ a, ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) →
      HasDerivAt (fun s ↦ augmentedVelocityBienergy I μ c (Λ s) T) 0 0)

/-- A pair `(c, λ)` is a **normal extremal** of the Remark 1 velocity-constrained obstacle
avoidance problem on `[0, T]`. -/
def IsVelocityObstacleNormalExtremal {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    (σ : ℝ) (V : Q → ℝ) (c : ℝ → Q) (lam : Fin m → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t) ∧
    (∀ a, ContDiffOn ℝ 1 (lam a) (Icc 0 T)) ∧
    (∀ ⦃F : ℝ → ℝ → Q⦄, F 0 = c → IsClampedCurveVariation I 4 F 0 T →
      HasDerivAt (fun s ↦ augmentedVelocityObstacleEnergy I μ σ V (F s) lam T) 0 0) ∧
    (∀ ⦃Λ : ℝ → Fin m → ℝ → ℝ⦄, Λ 0 = lam →
      (∀ a, ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) →
      HasDerivAt (fun s ↦ augmentedVelocityObstacleEnergy I μ σ V c (Λ s) T) 0 0)

/-- Pointwise first variation at `s = 0` of `s ↦ μ^a(F_s(t))(\dot{F}_s(t))` along a `C²` variation
`F` at `(0, t)`. -/
theorem hasDerivAt_eval_curveVelocity {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m)
    {F : ℝ → ℝ → Q} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun s ↦ (μ a).1 (F s t) ![curveVelocity I (F s) t])
      (inner ℝ (leviCivitaConnection I Q (metricVectorField I μ a) (F 0 t)
            (curveVelocity I (F 0) t) -
          constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t))
        (variationField I F t) +
        inner ℝ (metricVectorField I μ a (F 0 t))
          (alongCurve (leviCivitaConnection I Q) (F 0) (variationField I F) t)) 0 := by
  let cov := leviCivitaConnection I Q
  let Xa := metricVectorField I μ a
  let V := variationField I F
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := Q)
  have htor : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have : IsManifold I (minSmoothness ℝ 2) Q := IsManifold.of_le (n := ∞) (by simp)
  have hrew : (fun s ↦ (μ a).1 (F s t) ![curveVelocity I (F s) t]) =
      fun s ↦ inner ℝ (Xa (F s t)) (curveVelocity I (F s) t) :=
    funext fun s ↦ (inner_metricVectorField_left I μ a (F s t) _).symm
  rw [hrew]
  have hcurve0_c2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun s ↦ F s t) 0 :=
    hf.comp 0 (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) t)).contMDiffAt
  have hcurve0 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F s t) 0 :=
    hcurve0_c2.mdifferentiableAt two_ne_zero
  have hXa_c2 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun s ↦ TotalSpace.mk' E (F s t) (Xa (F s t))) 0 :=
    ((contMDiff_metricVectorField I μ a (F 0 t)).of_le (by norm_num)).comp 0 hcurve0_c2
  have hXa_diff :=
    differentiableAt_sectionCoord (fun s ↦ F s t) (fun s ↦ Xa (F s t))
      (hXa_c2.mdifferentiableAt two_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))
  have hvel_surf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (curveVelocity I (F z.1) z.2)) (0, t) :=
    contMDiffAt_curveVelocity_snd I (m := 1) (by norm_num) hf
  have hvel_diff :=
    differentiableAt_sectionCoord (fun s ↦ F s t) (fun s ↦ curveVelocity I (F s) t)
      ((hvel_surf.comp 0 (contMDiff_iff_contDiff.mpr
        (contDiff_prodMk_left (n := 1) t)).contMDiffAt).mdifferentiableAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))
  have hprod := hm.hasDerivAt_inner_alongCurve hcurve0 hXa_diff hvel_diff
  have hpull := alongCurve_pullback cov (fun s ↦ F s t) Xa (hasMFDerivAt_curveVelocity hcurve0)
    ((contMDiff_metricVectorField I μ a (F 0 t)).mdifferentiableAt (by simp))
  have hcomm := alongCurve_curveVelocity_comm cov htor (f := F) (u := 0) (v := t)
    (hf.of_le (by rw [minSmoothness_of_isRCLikeNormedField] :
      (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 2))
  have hlem1 := inner_constraintBundleOp_apply I μ a (F 0 t) (curveVelocity I (F 0) t) (V t)
  refine hprod.congr_deriv ?_
  rw [hpull, ← variationField_apply F t, ← hcomm, ← variationField_def]
  have h1 : inner ℝ (cov Xa (F 0 t) (V t)) (curveVelocity I (F 0) t) =
      inner ℝ (cov Xa (F 0 t) (curveVelocity I (F 0) t) -
        constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)) (V t) := by
    have hc := real_inner_comm (cov Xa (F 0 t) (V t)) (curveVelocity I (F 0) t)
    rw [inner_sub_left, hlem1, ← hc]
    ring
  rw [h1]

/-- First variation of the velocity-constraint Lagrange multiplier integral for a `C⁴` clamped
curve variation `F` and `C¹` multipliers `λ_a` on `[0, T]` (`0 < T`). -/
theorem hasDerivAt_integral_velocityConstraint {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {F : ℝ → ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : IsClampedCurveVariation I 4 F 0 T)
    (hlam : ∀ a, ContDiffOn ℝ 1 (lam a) (Icc 0 T)) :
    HasDerivAt
      (fun s ↦ ∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t * (μ a).1 (F s t) ![curveVelocity I (F s) t])
      (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (-∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
          lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) 0 := by
  let cov := leviCivitaConnection I Q
  let V := variationField I F
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := Q)
  have hF_u : ∀ t ∈ uIcc 0 T, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    fun t ht ↦ hF.contMDiffAt ht
  obtain ⟨U, W, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (4 : ℕ∞ω)) (by simp) hF_u
  have hUVo : IsOpen (U ×ˢ W) := hUo.prod hWo
  rw [uIcc_of_le hT.le] at hW_sub
  have hsurf : ∀ {s t : ℝ}, s ∈ U → t ∈ W →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
    fun hs ht ↦ hfUW.contMDiffAt (hUVo.mem_nhds ⟨hs, ht⟩)
  have hμ_eval_all : ∀ a : Fin m, ContDiffOn ℝ 1
      (fun z : ℝ × ℝ ↦ (μ a).1 (F z.1 z.2) ![curveVelocity I (F z.1) z.2]) (U ×ˢ W) := by
    intro a
    let Fb : ℝ × ℝ → Q := fun w ↦ F w.1 w.2
    have hvel_surf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent 3
        (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (Fb z) (curveVelocity I (F z.1) z.2)) (U ×ˢ W) :=
      fun z hz ↦ (contMDiffAt_curveVelocity_snd I (F := F) (m := 3) (by norm_num)
        (hsurf hz.1 hz.2)).contMDiffWithinAt
    refine contMDiffOn_iff_contDiffOn.mp fun z hz ↦ ?_
    have hb := (((μ a).contMDiff (Fb z)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp z
      ((hsurf hz.1 hz.2).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4))
    have htot := hb.continuousAlternatingMap_bundle_apply
      (b := Fb) (fun _ : Fin 1 ↦
        ((hvel_surf z hz).contMDiffAt (hUVo.mem_nhds hz)).of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
    exact (((Bundle.contMDiffAt_totalSpace_iff).mp htot).2.contMDiffWithinAt).congr
      (fun x _ ↦ by simp only [Fb]; congr 2; ext i; fin_cases i; rfl)
      (by simp only [Fb]; congr 2; ext i; fin_cases i; rfl)
  set G : ℝ × ℝ → ℝ := fun z ↦
    ∑ a : Fin m, lam a z.2 * (μ a).1 (F z.1 z.2) ![curveVelocity I (F z.1) z.2]
  let G' : ℝ × ℝ → ℝ := fun z ↦
    ∑ a : Fin m, lam a z.2 *
      fderiv ℝ (fun w : ℝ × ℝ ↦ (μ a).1 (F w.1 w.2) ![curveVelocity I (F w.1) w.2]) z (1, 0)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hUo.mem_nhds h0U)
  have hK_comp : IsCompact (Metric.closedBall (0 : ℝ) ε ×ˢ Icc 0 T) :=
    (isCompact_closedBall 0 ε).prod isCompact_Icc
  have hK_sub : Metric.closedBall (0 : ℝ) ε ×ˢ Icc 0 T ⊆ U ×ˢ W :=
    Set.prod_mono hε_sub hW_sub
  have hG_cont : ContinuousOn G (Metric.closedBall (0 : ℝ) ε ×ˢ Icc 0 T) := by
    classical
    have hset : ∀ A : Finset (Fin m), ContinuousOn
        (fun z : ℝ × ℝ ↦ ∑ a ∈ A, lam a z.2 * (μ a).1 (F z.1 z.2) ![curveVelocity I (F z.1) z.2])
        (Metric.closedBall (0 : ℝ) ε ×ˢ Icc 0 T) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuousOn_const
      | @insert a A ha ih =>
        have hterm := ((hlam a).continuousOn.comp continuous_snd.continuousOn
          (fun _ hz ↦ (mem_prod.mp hz).2)).mul
          ((hμ_eval_all a).continuousOn.mono hK_sub)
        exact (hterm.add ih).congr fun z _ ↦
          Finset.sum_insert (f := fun b ↦
            lam b z.2 * (μ b).1 (F z.1 z.2) ![curveVelocity I (F z.1) z.2]) ha
    exact hset Finset.univ
  have hG'_cont : ContinuousOn G' (Metric.closedBall (0 : ℝ) ε ×ˢ Icc 0 T) := by
    classical
    have hset : ∀ A : Finset (Fin m), ContinuousOn
        (fun z : ℝ × ℝ ↦ ∑ a ∈ A, lam a z.2 *
          fderiv ℝ (fun w : ℝ × ℝ ↦ (μ a).1 (F w.1 w.2) ![curveVelocity I (F w.1) w.2]) z (1, 0))
        (Metric.closedBall (0 : ℝ) ε ×ˢ Icc 0 T) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuousOn_const
      | @insert a A ha ih =>
        have hfd_uw : ContinuousOn
            (fun z : ℝ × ℝ ↦
              fderiv ℝ (fun w : ℝ × ℝ ↦ (μ a).1 (F w.1 w.2) ![curveVelocity I (F w.1) w.2])
                z (1, 0))
            (U ×ˢ W) := by
          have hfd := ((hμ_eval_all a).fderivWithin hUVo.uniqueDiffOn
            (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
            (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))
          exact hfd.continuousOn.congr fun z hz ↦ by
            dsimp only
            rw [fderivWithin_of_mem_nhds (hUVo.mem_nhds hz)]
        have hterm := ((hlam a).continuousOn.comp continuous_snd.continuousOn
          (fun _ hz ↦ (mem_prod.mp hz).2)).mul
          (hfd_uw.mono hK_sub)
        exact (hterm.add ih).congr fun z _ ↦
          Finset.sum_insert (f := fun b ↦ lam b z.2 *
            fderiv ℝ (fun w : ℝ × ℝ ↦ (μ b).1 (F w.1 w.2) ![curveVelocity I (F w.1) w.2])
              z (1, 0)) ha
    exact hset Finset.univ
  obtain ⟨B, hB_bound⟩ := hK_comp.exists_bound_of_continuousOn hG'_cont
  have hG_meas : ∀ᶠ s in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun t ↦ G (s, t)) (volume.restrict (uIoc 0 T)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
    refine (hG_cont.comp (f := fun t : ℝ ↦ (s, t))
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ?_).aestronglyMeasurable
      measurableSet_uIoc
    rw [uIoc_of_le hT.le] at ht
    exact ⟨Metric.ball_subset_closedBall hs, Ioc_subset_Icc_self ht⟩
  have hG0_int : IntervalIntegrable (fun t ↦ G (0, t)) volume 0 T :=
    (hG_cont.comp (f := fun t : ℝ ↦ ((0 : ℝ), t))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨Metric.mem_closedBall_self hε.le, ht⟩)).intervalIntegrable_of_Icc hT.le
  have hG'_meas : AEStronglyMeasurable (fun t ↦ G' (0, t)) (volume.restrict (uIoc 0 T)) := by
    refine (hG'_cont.comp (f := fun t : ℝ ↦ ((0 : ℝ), t))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ?_)).aestronglyMeasurable measurableSet_uIoc
    rw [uIoc_of_le hT.le] at ht
    exact ⟨Metric.mem_closedBall_self hε.le, Ioc_subset_Icc_self ht⟩
  have h_dom : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      ∀ s ∈ Metric.ball (0 : ℝ) ε, ‖G' (s, t)‖ ≤ B := by
    rw [uIoc_of_le hT.le]
    exact Eventually.of_forall fun t ht_ioc s hs ↦
      hB_bound (s, t) ⟨Metric.ball_subset_closedBall hs, Ioc_subset_Icc_self ht_ioc⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      ∀ s ∈ Metric.ball (0 : ℝ) ε, HasDerivAt (fun r ↦ G (r, t)) (G' (s, t)) s := by
    rw [uIoc_of_le hT.le]
    refine Eventually.of_forall fun t ht_ioc s hs ↦ ?_
    have hz : (s, t) ∈ U ×ˢ W :=
      hK_sub ⟨Metric.ball_subset_closedBall hs, Ioc_subset_Icc_self ht_ioc⟩
    refine HasDerivAt.fun_sum fun a _ ↦ ?_
    have hdiff_at : DifferentiableAt ℝ
        (fun w : ℝ × ℝ ↦ (μ a).1 (F w.1 w.2) ![curveVelocity I (F w.1) w.2]) (s, t) :=
      ((hμ_eval_all a).differentiableOn one_ne_zero (s, t) hz).differentiableAt (hUVo.mem_nhds hz)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (r, t)) s
      hdiff_at.hasFDerivAt (hasDerivAt_prodMk_left s t)).const_mul (lam a t)
  obtain ⟨_, hGd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hε) hG_meas hG0_int hG'_meas h_dom
    (intervalIntegrable_const (c := B)) h_diff
  have hF0_on : ContMDiffOn 𝓘(ℝ, ℝ) I 4 (F 0) W := fun r hr ↦
    ((hsurf h0U hr).comp r (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_right (n := 4) (0 : ℝ))).contMDiffAt).contMDiffWithinAt
  have hV_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3 (fun r ↦ TotalSpace.mk' E (F 0 r) (V r)) W :=
    fun r hr ↦ by
      have hswapF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.2 z.1) (r, 0) :=
        ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ F z.1 z.2)
          (f := fun z : ℝ × ℝ ↦ (z.2, z.1)) (r, 0) (hsurf h0U hr)
          (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt
      exact ((ContMDiffAt.comp
        (g := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.2 z.1)
          (curveVelocity I (fun q ↦ F q z.1) z.2))
        (f := fun q : ℝ ↦ (q, (0 : ℝ))) r
        (contMDiffAt_curveVelocity_snd I (F := fun a b ↦ F b a) (m := 3) (by norm_num) hswapF)
        (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 3) (0 : ℝ))).contMDiffAt)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [V, variationField_apply]))
        |>.contMDiffWithinAt
  have hDV_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (F 0 r) (alongCurve cov (F 0) V r)) W := by
    let _ : IsManifold I ((2 : ℕ∞) + 1) Q := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I ((2 : ℕ∞) + 1 + 1) Q := IsManifold.of_le (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ((2 : ℕ∞) + 1) E (TangentSpace I : Q → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    exact (CovariantDerivative.contMDiffOn_alongCurveWithin (n := 2) cov (F 0) V
      (fun x ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
        (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp))
      hWo.uniqueDiffOn hV_on).congr fun _ hr ↦ by
        rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr)]
  have hG_pt : ∀ t ∈ Icc 0 T,
      (∑ a : Fin m, lam a t *
        fderiv ℝ (fun w : ℝ × ℝ ↦ (μ a).1 (F w.1 w.2) ![curveVelocity I (F w.1) w.2])
          (0, t) (1, 0)) =
      ∑ a : Fin m, lam a t *
        (inner ℝ (cov (metricVectorField I μ a) (F 0 t) (curveVelocity I (F 0) t) -
            constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)) (V t) +
          inner ℝ (metricVectorField I μ a (F 0 t)) (alongCurve cov (F 0) V t)) := by
    intro t ht
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (lam a t * ·) ?_
    have htW := hW_sub ht
    have hGs : HasDerivAt
        (fun s ↦ (μ a).1 (F s t) ![curveVelocity I (F s) t])
        (fderiv ℝ (fun w : ℝ × ℝ ↦ (μ a).1 (F w.1 w.2) ![curveVelocity I (F w.1) w.2])
          (0, t) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, t)) 0
        ((((hμ_eval_all a).differentiableOn one_ne_zero (0, t) ⟨h0U, htW⟩).differentiableAt
          (hUVo.mem_nhds ⟨h0U, htW⟩)).hasFDerivAt)
        (hasDerivAt_prodMk_left (0 : ℝ) t)
    exact hGs.unique (hasDerivAt_eval_curveVelocity I μ a
      ((hsurf h0U htW).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)))
  have hIBP : ∀ a : Fin m,
      (∫ t in (0 : ℝ)..T, lam a t *
        (inner ℝ (cov (metricVectorField I μ a) (F 0 t) (curveVelocity I (F 0) t) -
            constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)) (V t) +
          inner ℝ (metricVectorField I μ a (F 0 t)) (alongCurve cov (F 0) V t))) =
      ∫ t in (0 : ℝ)..T, inner ℝ (V t)
        (-(derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
          lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t))) := fun a ↦ by
    let Xa := metricVectorField I μ a
    set B : ℝ → ℝ := fun t ↦ lam a t * inner ℝ (Xa (F 0 t)) (V t)
    have hXa_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
        (fun r ↦ TotalSpace.mk' E (F 0 r) (Xa (F 0 r))) W := fun r hr ↦
      (((contMDiff_metricVectorField I μ a (F 0 r)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp r
        (((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr)).of_le
          (by norm_num : (2 : WithTop ℕ∞) ≤ 4))).contMDiffWithinAt
    have hDXa_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun r ↦ TotalSpace.mk' E (F 0 r) (alongCurve cov (F 0) (fun q ↦ Xa (F 0 q)) r)) W := by
      let _ : IsManifold I ((1 : ℕ∞) + 1) Q := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsManifold I ((1 : ℕ∞) + 1 + 1) Q := IsManifold.of_le (n := ∞) (by simp)
      let _ : ContMDiffVectorBundle ((1 : ℕ∞) + 1) E (TangentSpace I : Q → Type _) I :=
        TangentBundle.contMDiffVectorBundle
      exact (CovariantDerivative.contMDiffOn_alongCurveWithin (n := 1) cov (F 0)
        (fun q ↦ Xa (F 0 q))
        (fun x ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
          (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp))
        hWo.uniqueDiffOn hXa_on).congr fun _ hr ↦ by
          rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr)]
    have hB_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt B
        (derivWithin (lam a) (Icc 0 T) t * inner ℝ (Xa (F 0 t)) (V t) +
          lam a t * (inner ℝ (cov Xa (F 0 t) (curveVelocity I (F 0) t)) (V t) +
            inner ℝ (Xa (F 0 t)) (alongCurve cov (F 0) V t))) t := fun t ht ↦ by
      have htIcc := Ioo_subset_Icc_self ht
      have hlam_hd : HasDerivAt (lam a) (derivWithin (lam a) (Icc 0 T) t) t :=
        ((hlam a).differentiableOn one_ne_zero t htIcc).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)
      have hF0_md : MDifferentiableAt 𝓘(ℝ, ℝ) I (F 0) t :=
        ((hF0_on t (hW_sub htIcc)).contMDiffAt (hWo.mem_nhds (hW_sub htIcc))).mdifferentiableAt
          (by norm_num)
      have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t)
      have hXa_d := differentiableAt_sectionCoord (F 0) (fun r ↦ Xa (F 0 r))
        (((hXa_on t (hW_sub htIcc)).contMDiffAt (hWo.mem_nhds (hW_sub htIcc))).mdifferentiableAt
          (by norm_num)) hbase
      have hV_d := differentiableAt_sectionCoord (F 0) V
        (((hV_on t (hW_sub htIcc)).contMDiffAt (hWo.mem_nhds (hW_sub htIcc))).mdifferentiableAt
          (by norm_num)) hbase
      have hin_hd := hm.hasDerivAt_inner_alongCurve hF0_md hXa_d hV_d
      rw [alongCurve_pullback cov (F 0) Xa (hasMFDerivAt_curveVelocity hF0_md)
        ((contMDiff_metricVectorField I μ a (F 0 t)).mdifferentiableAt (by simp))] at hin_hd
      exact hlam_hd.mul hin_hd
    have hB_cont : ContinuousOn B (Icc 0 T) :=
      (hlam a).continuousOn.mul
        ((continuousOn_inner_sectionAlong hXa_on.continuousOn hV_on.continuousOn).mono hW_sub)
    have hcovXa_cont : ContinuousOn
        (fun r ↦ TotalSpace.mk' E (F 0 r) (cov Xa (F 0 r) (curveVelocity I (F 0) r))) W :=
      hDXa_on.continuousOn.congr fun r hr ↦ by
        have hF0_md := ((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr)).mdifferentiableAt (by norm_num)
        exact congrArg (TotalSpace.mk' E (F 0 r))
          (alongCurve_pullback cov (F 0) Xa (hasMFDerivAt_curveVelocity hF0_md)
            ((contMDiff_metricVectorField I μ a (F 0 r)).mdifferentiableAt (by simp))).symm
    have hSa_cont : ContinuousOn
        (fun r ↦ TotalSpace.mk' E (F 0 r)
          (constraintBundleOp I μ a (F 0 r) (curveVelocity I (F 0) r))) W := fun r hr ↦
      (continuousAt_constraintBundleOp_sectionAlong I μ a
        ((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr)).continuousAt
        (contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num)
          ((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr))).continuousAt).continuousWithinAt
    have hdlam_cont : ContinuousOn (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) :=
      ((hlam a).derivWithin (uniqueDiffOn_Icc hT)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have hterm1_int : IntervalIntegrable
        (fun t ↦ derivWithin (lam a) (Icc 0 T) t * inner ℝ (Xa (F 0 t)) (V t)) volume 0 T :=
      (hdlam_cont.mul ((continuousOn_inner_sectionAlong hXa_on.continuousOn
        hV_on.continuousOn).mono hW_sub)).intervalIntegrable_of_Icc hT.le
    have hterm2_int : IntervalIntegrable
        (fun t ↦ lam a t * (inner ℝ (cov Xa (F 0 t) (curveVelocity I (F 0) t)) (V t) +
          inner ℝ (Xa (F 0 t)) (alongCurve cov (F 0) V t))) volume 0 T :=
      ((hlam a).continuousOn.mul
        (((continuousOn_inner_sectionAlong hcovXa_cont hV_on.continuousOn).add
          (continuousOn_inner_sectionAlong hXa_on.continuousOn hDV_on.continuousOn)).mono
          hW_sub)).intervalIntegrable_of_Icc hT.le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (hab := hT) (hderiv := hB_deriv)
      (ha := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hT]
        exact (hB_cont 0 (left_mem_Icc.mpr hT.le)).mono_left
          (nhdsWithin_mono 0 Ioo_subset_Icc_self))
      (hb := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hT]
        exact (hB_cont T (right_mem_Icc.mpr hT.le)).mono_left
          (nhdsWithin_mono T Ioo_subset_Icc_self))
      (hint := hterm1_int.add hterm2_int)
    have hB0 : B 0 = 0 := by
      dsimp only [B, V]; rw [hF.variationField_left_eq_zero, inner_zero_right, mul_zero]
    have hBT : B T = 0 := by
      dsimp only [B, V]; rw [hF.variationField_right_eq_zero, inner_zero_right, mul_zero]
    rw [hBT, hB0, sub_self, intervalIntegral.integral_add hterm1_int hterm2_int] at hFTC
    have hterm3_int : IntervalIntegrable
        (fun t ↦ lam a t *
          inner ℝ (constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)) (V t))
        volume 0 T :=
      ((hlam a).continuousOn.mul
        ((continuousOn_inner_sectionAlong hSa_cont hV_on.continuousOn).mono
          hW_sub)).intervalIntegrable_of_Icc hT.le
    have hterm4_int : IntervalIntegrable
        (fun t ↦ inner ℝ (V t)
          (-(derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) volume 0 T := by
      have hpos : ContinuousOn
          (fun t ↦ TotalSpace.mk' E (F 0 t)
            (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
              lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))
          (Icc 0 T) :=
        continuousOn_add_sectionAlong I
          (continuousOn_smul_sectionAlong I hdlam_cont (hXa_on.continuousOn.mono hW_sub))
          (continuousOn_smul_sectionAlong I (hlam a).continuousOn (hSa_cont.mono hW_sub))
      have hsec := (continuousOn_smul_sectionAlong I (φ := fun _ : ℝ ↦ (-1 : ℝ))
        (fun _ _ ↦ continuousWithinAt_const) hpos).congr fun t _ ↦
          congrArg (TotalSpace.mk' E (F 0 t)) (neg_one_smul ℝ _).symm
      exact (continuousOn_inner_sectionAlong (hV_on.continuousOn.mono hW_sub)
        hsec).intervalIntegrable_of_Icc hT.le
    have hsplit_lhs :
        (∫ t in (0 : ℝ)..T, lam a t *
          (inner ℝ (cov (metricVectorField I μ a) (F 0 t) (curveVelocity I (F 0) t) -
              constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)) (V t) +
            inner ℝ (metricVectorField I μ a (F 0 t)) (alongCurve cov (F 0) V t))) =
        (∫ t in (0 : ℝ)..T, lam a t *
          (inner ℝ (cov Xa (F 0 t) (curveVelocity I (F 0) t)) (V t) +
            inner ℝ (Xa (F 0 t)) (alongCurve cov (F 0) V t))) -
        (∫ t in (0 : ℝ)..T, lam a t *
          inner ℝ (constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)) (V t)) := by
      rw [← intervalIntegral.integral_sub hterm2_int hterm3_int]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [inner_sub_left, Xa]
      ring
    have hsum_neg :
        (∫ t in (0 : ℝ)..T, derivWithin (lam a) (Icc 0 T) t * inner ℝ (Xa (F 0 t)) (V t)) +
        (∫ t in (0 : ℝ)..T, lam a t *
          inner ℝ (constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)) (V t)) +
        (∫ t in (0 : ℝ)..T, inner ℝ (V t)
          (-(derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) = 0 := by
      rw [← intervalIntegral.integral_add hterm1_int hterm3_int,
        ← intervalIntegral.integral_add (hterm1_int.add hterm3_int) hterm4_int]
      refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
      simp only [inner_neg_right, inner_add_right, real_inner_smul_right]
      dsimp only [Xa]
      have hc1 := real_inner_comm (V t) (constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t))
      have hc2 := real_inner_comm (V t) (metricVectorField I μ a (F 0 t))
      rw [← hc1, ← hc2]
      ring
    linarith
  refine hGd.congr_deriv ?_
  dsimp only [G']
  calc (∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t *
          fderiv ℝ (fun w : ℝ × ℝ ↦ (μ a).1 (F w.1 w.2) ![curveVelocity I (F w.1) w.2])
            (0, t) (1, 0))
      = ∫ t in (0 : ℝ)..T, ∑ a : Fin m, lam a t *
          (inner ℝ (cov (metricVectorField I μ a) (F 0 t) (curveVelocity I (F 0) t) -
              constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)) (V t) +
            inner ℝ (metricVectorField I μ a (F 0 t)) (alongCurve cov (F 0) V t)) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hT.le] at ht; exact hG_pt t ht
    _ = ∑ a : Fin m, ∫ t in (0 : ℝ)..T, lam a t *
          (inner ℝ (cov (metricVectorField I μ a) (F 0 t) (curveVelocity I (F 0) t) -
              constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)) (V t) +
            inner ℝ (metricVectorField I μ a (F 0 t)) (alongCurve cov (F 0) V t)) :=
          intervalIntegral.integral_finsetSum fun a _ ↦ ?_
    _ = ∑ a : Fin m, ∫ t in (0 : ℝ)..T, inner ℝ (V t)
          (-(derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t))) :=
          Finset.sum_congr rfl fun a _ ↦ hIBP a
    _ = ∫ t in (0 : ℝ)..T, ∑ a : Fin m, inner ℝ (V t)
          (-(derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t))) :=
          (intervalIntegral.integral_finsetSum fun a _ ↦ ?_).symm
    _ = _ := intervalIntegral.integral_congr fun t _ ↦ by
          dsimp only [V]
          rw [← inner_sum]
          congr 1
          rw [Finset.sum_neg_distrib]
  · have hμ_c : ContinuousOn
        (fun t ↦ (μ a).1 (F 0 t) ![curveVelocity I (F 0) t]) (Icc 0 T) := by
      have hev : (fun t ↦ (μ a).1 (F 0 t) ![curveVelocity I (F 0) t]) =
          fun t ↦ inner ℝ (metricVectorField I μ a (F 0 t)) (curveVelocity I (F 0) t) :=
        funext fun t ↦ (inner_metricVectorField_left I μ a (F 0 t) _).symm
      rw [hev]
      have hvel_on : ContinuousOn
          (fun t ↦ TotalSpace.mk' E (F 0 t) (curveVelocity I (F 0) t)) (Icc 0 T) := fun t ht ↦
        ((contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num)
          ((hF0_on t (hW_sub ht)).contMDiffAt
            (hWo.mem_nhds (hW_sub ht)))).continuousAt).continuousWithinAt
      have hXa_c : ContinuousOn
          (fun t ↦ TotalSpace.mk' E (F 0 t) (metricVectorField I μ a (F 0 t))) (Icc 0 T) :=
        fun t ht ↦ (((contMDiff_metricVectorField I μ a (F 0 t)).of_le
          (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp t
          (((hF0_on t (hW_sub ht)).contMDiffAt (hWo.mem_nhds (hW_sub ht))).of_le
            (by norm_num : (2 : WithTop ℕ∞) ≤ 4))).continuousAt.continuousWithinAt
      exact continuousOn_inner_sectionAlong hXa_c hvel_on
    have hμ_eval : ContDiffOn ℝ 1
        (fun z : ℝ × ℝ ↦ (μ a).1 (F z.1 z.2) ![curveVelocity I (F z.1) z.2]) (U ×ˢ W) := by
      let Fb : ℝ × ℝ → Q := fun w ↦ F w.1 w.2
      have hvel_surf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent 3
          (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (Fb z) (curveVelocity I (F z.1) z.2))
          (U ×ˢ W) :=
        fun z hz ↦ (contMDiffAt_curveVelocity_snd I (m := 3) (by norm_num)
          (hsurf hz.1 hz.2)).contMDiffWithinAt
      refine contMDiffOn_iff_contDiffOn.mp fun z hz ↦ ?_
      have hb := (((μ a).contMDiff (Fb z)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
        z ((hsurf hz.1 hz.2).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4))
      have htot := hb.continuousAlternatingMap_bundle_apply
        (b := Fb) (fun _ : Fin 1 ↦
          ((hvel_surf z hz).contMDiffAt (hUVo.mem_nhds hz)).of_le
            (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
      exact (((Bundle.contMDiffAt_totalSpace_iff).mp htot).2.contMDiffWithinAt).congr
        (fun x _ ↦ by simp only [Fb]; congr 2; ext i; fin_cases i; rfl)
        (by simp only [Fb]; congr 2; ext i; fin_cases i; rfl)
    have hcont_t : ContinuousOn (fun t ↦ fderiv ℝ
        (fun z : ℝ × ℝ ↦ (μ a).1 (F z.1 z.2) ![curveVelocity I (F z.1) z.2])
        (0, t) (1, 0)) (Icc 0 T) := by
      have hfd := (hμ_eval.fderivWithin (hUVo.uniqueDiffOn)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))
      refine (hfd.continuousOn.comp (f := fun t : ℝ ↦ ((0 : ℝ), t))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨h0U, hW_sub ht⟩)).congr fun t ht ↦ ?_
      dsimp only [Function.comp_def]
      rw [fderivWithin_of_mem_nhds (hUVo.mem_nhds ⟨h0U, hW_sub ht⟩)]
    have hfd_int : IntervalIntegrable (fun t ↦ lam a t * fderiv ℝ
        (fun z : ℝ × ℝ ↦ (μ a).1 (F z.1 z.2) ![curveVelocity I (F z.1) z.2])
        (0, t) (1, 0)) volume 0 T :=
      ((hlam a).continuousOn.mul hcont_t).intervalIntegrable_of_Icc hT.le
    refine ⟨hfd_int.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc,
      hfd_int.2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc⟩
    · have htIcc := Ioc_subset_Icc_self ht
      have hGs : HasDerivAt
          (fun s ↦ (μ a).1 (F s t) ![curveVelocity I (F s) t])
          (fderiv ℝ (fun z : ℝ × ℝ ↦ (μ a).1 (F z.1 z.2) ![curveVelocity I (F z.1) z.2])
            (0, t) (1, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, t)) 0
          (((hμ_eval.differentiableOn one_ne_zero (0, t) ⟨h0U, hW_sub htIcc⟩).differentiableAt
            (hUVo.mem_nhds ⟨h0U, hW_sub htIcc⟩)).hasFDerivAt)
          (hasDerivAt_prodMk_left (0 : ℝ) t)
      have hderiv_eq := hGs.unique (hasDerivAt_eval_curveVelocity I μ a
        ((hsurf h0U (hW_sub htIcc)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)))
      exact congrArg (lam a t * ·) hderiv_eq
    · exfalso; linarith [ht.1, ht.2]
  · have hSa_cont : ContinuousOn
        (fun r ↦ TotalSpace.mk' E (F 0 r)
          (constraintBundleOp I μ a (F 0 r) (curveVelocity I (F 0) r))) W := fun r hr ↦
      (continuousAt_constraintBundleOp_sectionAlong I μ a
        ((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr)).continuousAt
        (contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num)
          ((hF0_on r hr).contMDiffAt (hWo.mem_nhds hr))).continuousAt).continuousWithinAt
    have hXa_c : ContinuousOn
        (fun t ↦ TotalSpace.mk' E (F 0 t) (metricVectorField I μ a (F 0 t))) (Icc 0 T) :=
      fun t ht ↦ (((contMDiff_metricVectorField I μ a (F 0 t)).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp t
        (((hF0_on t (hW_sub ht)).contMDiffAt (hWo.mem_nhds (hW_sub ht))).of_le
          (by norm_num : (2 : WithTop ℕ∞) ≤ 4))).continuousAt.continuousWithinAt
    have hdlam_cont : ContinuousOn (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) :=
      ((hlam a).derivWithin (uniqueDiffOn_Icc hT)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have hsec : ContinuousOn
        (fun t ↦ TotalSpace.mk' E (F 0 t)
          (-(derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t))))
        (Icc 0 T) :=
      (continuousOn_smul_sectionAlong I (φ := fun _ : ℝ ↦ (-1 : ℝ))
        (fun _ _ ↦ continuousWithinAt_const)
        (continuousOn_add_sectionAlong I
          (continuousOn_smul_sectionAlong I hdlam_cont hXa_c)
          (continuousOn_smul_sectionAlong I (hlam a).continuousOn (hSa_cont.mono hW_sub)))).congr
        fun t _ ↦ congrArg (TotalSpace.mk' E (F 0 t)) (neg_one_smul ℝ _).symm
    exact (continuousOn_inner_sectionAlong (hV_on.continuousOn.mono hW_sub)
      hsec).intervalIntegrable_of_Icc hT.le

omit [T2Space Q] in
private theorem continuousOn_metricVectorField_along {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) {γ : ℝ → Q} {s : Set ℝ}
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ, ℝ) I 4 γ t) :
    ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (metricVectorField I μ a (γ t))) s :=
  fun t ht ↦ (((contMDiff_metricVectorField I μ a (γ t)).of_le
    (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp t
    ((hγ t ht).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))).continuousAt.continuousWithinAt

omit [T2Space Q] in
private theorem continuousOn_pairing_curveVelocity {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) (a : Fin m) {γ : ℝ → Q} {s : Set ℝ}
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ, ℝ) I 4 γ t) :
    ContinuousOn (fun t ↦ (μ a).1 (γ t) ![curveVelocity I γ t]) s := by
  have hev : (fun t ↦ (μ a).1 (γ t) ![curveVelocity I γ t]) =
      fun t ↦ inner ℝ (metricVectorField I μ a (γ t)) (curveVelocity I γ t) :=
    funext fun t ↦ (inner_metricVectorField_left I μ a (γ t) _).symm
  rw [hev]
  have hvel_on : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) s := fun t ht ↦
    (contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num)
      (hγ t ht)).continuousAt.continuousWithinAt
  exact continuousOn_inner_sectionAlong (continuousOn_metricVectorField_along I μ a hγ) hvel_on

private theorem continuousOn_velocityElVec {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {c : ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hlam : ∀ a, ContDiffOn ℝ 1 (lam a) (Icc 0 T)) :
    ContinuousOn
      (fun t ↦ TotalSpace.mk' E (c t)
        (alongCurve (leviCivitaConnection I Q) c
            (alongCurve (leviCivitaConnection I Q) c
              (acceleration (leviCivitaConnection I Q) c)) t +
          (leviCivitaConnection I Q).curvatureTensor (c t)
            (acceleration (leviCivitaConnection I Q) c t)
            (curveVelocity I c t) (curveVelocity I c t) -
          ∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (c t) +
            lam a t • constraintBundleOp I μ a (c t) (curveVelocity I c t))))
      (Icc 0 T) := by
  let cov := leviCivitaConnection I Q
  have hc_u : ∀ t ∈ uIcc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t := by rwa [uIcc_of_le hT.le]
  obtain ⟨U₀, W₀, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (4 : ℕ∞ω)) (by simp)
      (fun t ht ↦ (hc_u t ht).comp (0, t)
        (contMDiff_iff_contDiff.mpr (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).contMDiffAt)
  have hc_W : ContMDiffOn 𝓘(ℝ, ℝ) I 4 c W₀ := fun r hr ↦
    (((hfUW.contMDiffAt ((hUo.prod hWo).mem_nhds ⟨h0U, hr⟩)).comp r
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 4) (0 : ℝ))).contMDiffAt))
      |>.contMDiffWithinAt
  have hbt_cont : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (c t)
        (alongCurve cov c (alongCurve cov c (acceleration cov c)) t +
          cov.curvatureTensor (c t) (acceleration cov c t)
            (curveVelocity I c t) (curveVelocity I c t))) (Icc 0 T) :=
    ((contMDiffOn_open_bienergy_el_lift I hWo hc_W).2.2.2.congr fun r _ ↦
      congrArg (TotalSpace.mk' E (c r))
        (curveBitension_eq_iterated_alongCurve_add_curvature cov c r).symm).continuousOn.mono
      (by rwa [uIcc_of_le hT.le] at hW_sub)
  have hsum_cont : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (c t)
        (∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (c t) +
          lam a t • constraintBundleOp I μ a (c t) (curveVelocity I c t)))) (Icc 0 T) := by
    refine continuousOn_finset_sum_sectionAlong I
      (fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt) fun a ↦ ?_
    have hdlam_c : ContinuousOn (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) :=
      ((hlam a).derivWithin (uniqueDiffOn_Icc hT)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have hSa_c : ContinuousOn
        (fun t ↦ TotalSpace.mk' E (c t)
          (constraintBundleOp I μ a (c t) (curveVelocity I c t))) (Icc 0 T) :=
      fun t ht ↦ (continuousAt_constraintBundleOp_sectionAlong I μ a
        (hc t ht).continuousAt
        (contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num) (hc t ht)).continuousAt
        ).continuousWithinAt
    exact continuousOn_add_sectionAlong I
      (continuousOn_smul_sectionAlong I hdlam_c (continuousOn_metricVectorField_along I μ a hc))
      (continuousOn_smul_sectionAlong I (hlam a).continuousOn hSa_c)
  exact continuousOn_sub_sectionAlong I hbt_cont hsum_cont

/-- First variation of `augmentedVelocityBienergy` along a `C⁴` clamped curve variation `F`. -/
theorem hasDerivAt_augmentedVelocityBienergy {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {F : ℝ → ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : IsClampedCurveVariation I 4 F 0 T)
    (hlam : ∀ a, ContDiffOn ℝ 1 (lam a) (Icc 0 T)) :
    HasDerivAt (fun s ↦ augmentedVelocityBienergy I μ (F s) lam T)
      (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (alongCurve (leviCivitaConnection I Q) (F 0)
            (alongCurve (leviCivitaConnection I Q) (F 0)
              (acceleration (leviCivitaConnection I Q) (F 0))) t +
          (leviCivitaConnection I Q).curvatureTensor (F 0 t)
            (acceleration (leviCivitaConnection I Q) (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) -
          ∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) 0 := by
  simp only [augmentedVelocityBienergy_def]
  refine (hF.hasDerivAt_curveBienergy.add
    (hasDerivAt_integral_velocityConstraint I μ hT hF hlam)).congr_deriv ?_
  have hF0 : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 (F 0) t := fun t ht ↦
    hF.contMDiffAt_apply_zero (by rwa [uIcc_of_le hT.le])
  have hV_cont : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (F 0 t) (variationField I F t)) (Icc 0 T) := fun t ht ↦ by
    have hswapF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.2 z.1) (t, 0) :=
      ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ F z.1 z.2)
        (f := fun z : ℝ × ℝ ↦ (z.2, z.1)) (t, 0)
        (hF.contMDiffAt (by rwa [uIcc_of_le hT.le]))
        (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt
    exact ((ContMDiffAt.comp
      (g := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.2 z.1)
        (curveVelocity I (fun q ↦ F q z.1) z.2))
      (f := fun q : ℝ ↦ (q, (0 : ℝ))) t
      (contMDiffAt_curveVelocity_snd I (F := fun a b ↦ F b a) (m := 3) (by norm_num) hswapF)
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 3) (0 : ℝ))).contMDiffAt)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [variationField_apply])
      ).continuousAt.continuousWithinAt
  have hel_cont := continuousOn_velocityElVec I μ hT hF0 hlam
  let cov := leviCivitaConnection I Q
  have hsum_c : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (F 0 t)
        (∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
          lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) (Icc 0 T) := by
    refine continuousOn_finset_sum_sectionAlong I
      (fun t ht ↦ (hF0 t ht).continuousAt.continuousWithinAt) fun a ↦ ?_
    have hdlam_c : ContinuousOn (derivWithin (lam a) (Icc 0 T)) (Icc 0 T) :=
      ((hlam a).derivWithin (uniqueDiffOn_Icc hT)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have hXa_c : ContinuousOn
        (fun t ↦ TotalSpace.mk' E (F 0 t) (metricVectorField I μ a (F 0 t))) (Icc 0 T) :=
      fun t ht ↦ (((contMDiff_metricVectorField I μ a (F 0 t)).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp t
        ((hF0 t ht).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))).continuousAt.continuousWithinAt
    have hSa_c : ContinuousOn
        (fun t ↦ TotalSpace.mk' E (F 0 t)
          (constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t))) (Icc 0 T) :=
      fun t ht ↦ (continuousAt_constraintBundleOp_sectionAlong I μ a
        (hF0 t ht).continuousAt
        (contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num) (hF0 t ht)).continuousAt
        ).continuousWithinAt
    exact continuousOn_add_sectionAlong I
      (continuousOn_smul_sectionAlong I hdlam_c hXa_c)
      (continuousOn_smul_sectionAlong I (hlam a).continuousOn hSa_c)
  have hbt_c : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (F 0 t)
        (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
          cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) (Icc 0 T) :=
    (continuousOn_add_sectionAlong I hel_cont hsum_c).congr fun t _ ↦
      congrArg (TotalSpace.mk' E (F 0 t)) (sub_add_cancel _ _).symm
  have hint1 : IntervalIntegrable
      (fun t ↦ inner ℝ (variationField I F t)
        (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
          cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) volume 0 T :=
    (continuousOn_inner_sectionAlong hV_cont hbt_c).intervalIntegrable_of_Icc hT.le
  have hneg_sum_c : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (F 0 t)
        (-∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
          lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) (Icc 0 T) :=
    (continuousOn_smul_sectionAlong I (φ := fun _ : ℝ ↦ (-1 : ℝ))
      (fun _ _ ↦ continuousWithinAt_const) hsum_c).congr fun t _ ↦ by
      simp
  have hint2 : IntervalIntegrable
      (fun t ↦ inner ℝ (variationField I F t)
        (-∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
          lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) volume 0 T :=
    (continuousOn_inner_sectionAlong hV_cont hneg_sum_c).intervalIntegrable_of_Icc hT.le
  rw [← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [← inner_add_right, ← sub_eq_add_neg]

omit [T2Space Q] in
private theorem hasDerivAt_multiplier_integral {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {c : ℝ → Q} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    {Λ : ℝ → Fin m → ℝ → ℝ}
    (hΛ : ∀ a, ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) :
    HasDerivAt
      (fun s ↦ ∫ t in (0 : ℝ)..T, ∑ a : Fin m, Λ s a t * (μ a).1 (c t) ![curveVelocity I c t])
      (∫ t in (0 : ℝ)..T, ∑ a : Fin m,
        deriv (fun s ↦ Λ s a t) 0 * (μ a).1 (c t) ![curveVelocity I c t]) 0 := by
  have hμ_c : ∀ a : Fin m, ContinuousOn
      (fun t ↦ (μ a).1 (c t) ![curveVelocity I c t]) (Icc 0 T) := fun a ↦
    continuousOn_pairing_curveVelocity I μ a hc
  have hterm : ∀ a : Fin m, HasDerivAt
      (fun s ↦ ∫ t in (0 : ℝ)..T, Λ s a t * (μ a).1 (c t) ![curveVelocity I c t])
      (∫ t in (0 : ℝ)..T, deriv (fun s ↦ Λ s a t) 0 * (μ a).1 (c t) ![curveVelocity I c t]) 0 := by
    intro a
    let f : ℝ → ℝ := fun t ↦ (μ a).1 (c t) ![curveVelocity I c t]
    let F_int : ℝ → ℝ → ℝ := fun s t ↦ Λ s a t * f t
    let F'_int : ℝ → ℝ → ℝ :=
      fun s t ↦ fderivWithin ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T) (s, t) (1, 0) * f t
    have hK_comp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Icc 0 T) :=
      (isCompact_closedBall 0 1).prod isCompact_Icc
    have hF_cont : ContinuousOn (fun z : ℝ × ℝ ↦ F_int z.1 z.2)
        (Metric.closedBall (0 : ℝ) 1 ×ˢ Icc 0 T) :=
      ((hΛ a).continuousOn.mono (fun z hz ↦ ⟨trivial, (mem_prod.mp hz).2⟩)).mul
        ((hμ_c a).comp continuous_snd.continuousOn fun _ hz ↦ (mem_prod.mp hz).2)
    have hF'_cont : ContinuousOn (fun z : ℝ × ℝ ↦ F'_int z.1 z.2)
        (Metric.closedBall (0 : ℝ) 1 ×ˢ Icc 0 T) := by
      have hfd := ((hΛ a).fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))
      exact (hfd.continuousOn.mono (fun z hz ↦ ⟨trivial, (mem_prod.mp hz).2⟩)).mul
        ((hμ_c a).comp continuous_snd.continuousOn fun _ hz ↦ (mem_prod.mp hz).2)
    obtain ⟨B, hB_bound⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont
    have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (F_int s) (volume.restrict (uIoc 0 T)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
      have hs_cb : s ∈ Metric.closedBall (0 : ℝ) 1 := Metric.ball_subset_closedBall hs
      refine (hF_cont.comp (f := fun t : ℝ ↦ (s, t))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ?_)).aestronglyMeasurable measurableSet_uIoc
      rw [uIoc_of_le hT.le] at ht
      exact ⟨hs_cb, Ioc_subset_Icc_self ht⟩
    have hF0_int : IntervalIntegrable (F_int 0) volume 0 T :=
      (hF_cont.comp (f := fun t : ℝ ↦ ((0 : ℝ), t))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨Metric.mem_closedBall_self zero_le_one, ht⟩)).intervalIntegrable_of_Icc hT.le
    have hF'_meas : AEStronglyMeasurable (F'_int 0) (volume.restrict (uIoc 0 T)) := by
      refine (hF'_cont.comp (f := fun t : ℝ ↦ ((0 : ℝ), t))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ?_)).aestronglyMeasurable measurableSet_uIoc
      rw [uIoc_of_le hT.le] at ht
      exact ⟨Metric.mem_closedBall_self zero_le_one, Ioc_subset_Icc_self ht⟩
    have h_dom : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
        ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F'_int s t‖ ≤ B := by
      rw [uIoc_of_le hT.le]
      exact Eventually.of_forall fun t ht_ioc s hs ↦
        hB_bound (s, t) ⟨Metric.ball_subset_closedBall hs, Ioc_subset_Icc_self ht_ioc⟩
    have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
        ∀ s ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun r ↦ F_int r t) (F'_int s t) s := by
      rw [uIoc_of_le hT.le]
      have hae : ∀ᵐ t ∂volume, t ∉ ({0, T} : Set ℝ) :=
        compl_mem_ae_iff.mpr ((Set.toFinite {0, T}).measure_zero volume)
      filter_upwards [hae] with t ht_ne ht_ioc s _
      have ht_ioo : t ∈ Ioo 0 T :=
        ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 (fun h ↦ ht_ne (by simp [h]))⟩
      have hnhds : univ ×ˢ Icc 0 T ∈ 𝓝 (s, t) :=
        mem_nhds_prod_iff.mpr ⟨univ, univ_mem, Ioo 0 T, Ioo_mem_nhds ht_ioo.1 ht_ioo.2,
          Set.prod_mono subset_rfl Ioo_subset_Icc_self⟩
      have hdiff_at : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (s, t) :=
        ((hΛ a).differentiableOn one_ne_zero (s, t)
          ⟨trivial, Ioo_subset_Icc_self ht_ioo⟩).differentiableAt hnhds
      have hfd_eq : fderivWithin ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T) (s, t) (1, 0) =
          fderiv ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (s, t) (1, 0) := by
        rw [fderivWithin_of_mem_nhds hnhds]
      dsimp only [F_int, F'_int]
      rw [hfd_eq]
      exact (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (r, t)) s
        hdiff_at.hasFDerivAt (hasDerivAt_prodMk_left s t)).mul_const (f t)
    obtain ⟨_, hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF0_int hF'_meas h_dom
      (intervalIntegrable_const (c := B)) h_diff
    refine hd.congr_deriv (intervalIntegral.integral_congr_ae ?_)
    rw [uIoc_of_le hT.le]
    have hae : ∀ᵐ t ∂volume, t ∉ ({0, T} : Set ℝ) :=
      compl_mem_ae_iff.mpr ((Set.toFinite {0, T}).measure_zero volume)
    filter_upwards [hae] with t ht_ne ht_ioc
    have ht_ioo : t ∈ Ioo 0 T :=
      ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 (fun h ↦ ht_ne (by simp [h]))⟩
    have hnhds : univ ×ˢ Icc 0 T ∈ 𝓝 ((0 : ℝ), t) :=
      mem_nhds_prod_iff.mpr ⟨univ, univ_mem, Ioo 0 T, Ioo_mem_nhds ht_ioo.1 ht_ioo.2,
        Set.prod_mono subset_rfl Ioo_subset_Icc_self⟩
    have hdiff_at : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (0, t) :=
      ((hΛ a).differentiableOn one_ne_zero (0, t)
        ⟨trivial, Ioo_subset_Icc_self ht_ioo⟩).differentiableAt hnhds
    have h0 := (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (r, t)) 0
      hdiff_at.hasFDerivAt (hasDerivAt_prodMk_left 0 t)).deriv
    dsimp only [F'_int]
    rw [fderivWithin_of_mem_nhds hnhds, ← h0]
    rfl
  have hsum_hd : HasDerivAt
      (fun s ↦ ∑ a : Fin m, ∫ t in (0 : ℝ)..T, Λ s a t * (μ a).1 (c t) ![curveVelocity I c t])
      (∑ a : Fin m, ∫ t in (0 : ℝ)..T,
        deriv (fun s ↦ Λ s a t) 0 * (μ a).1 (c t) ![curveVelocity I c t]) 0 :=
    HasDerivAt.fun_sum fun a _ ↦ hterm a
  refine hsum_hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · dsimp only
    refine intervalIntegral.integral_finsetSum (E := ℝ) fun a _ ↦ ?_
    exact (((hΛ a).continuousOn.comp (f := fun t : ℝ ↦ (s, t))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨trivial, ht⟩)).mul (hμ_c a)).intervalIntegrable_of_Icc hT.le
  · refine (intervalIntegral.integral_finsetSum (E := ℝ) fun a _ ↦ ?_).symm
    have hfd_a : ContinuousOn
        (fun t ↦ fderivWithin ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T) (0, t) (1, 0))
        (Icc 0 T) := by
      have hfd := ((hΛ a).fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))
      exact hfd.continuousOn.comp (f := fun t : ℝ ↦ ((0 : ℝ), t))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨trivial, ht⟩)
    have hfd_int : IntervalIntegrable
        (fun t ↦ fderivWithin ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T) (0, t) (1, 0) *
          (μ a).1 (c t) ![curveVelocity I c t]) volume 0 T :=
      (hfd_a.mul (hμ_c a)).intervalIntegrable_of_Icc hT.le
    refine ⟨hfd_int.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc,
      hfd_int.2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc⟩
    · have hae_eq : ∀ t ∈ Ioo 0 T,
          fderiv ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (0, t) (1, 0) = deriv (fun s ↦ Λ s a t) 0 := by
        intro r hr
        have hnhds : univ ×ˢ Icc 0 T ∈ 𝓝 ((0 : ℝ), r) :=
          mem_nhds_prod_iff.mpr ⟨univ, univ_mem, Ioo 0 T, Ioo_mem_nhds hr.1 hr.2,
            Set.prod_mono subset_rfl Ioo_subset_Icc_self⟩
        have hdiff_at : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (0, r) :=
          ((hΛ a).differentiableOn one_ne_zero (0, r)
            ⟨trivial, Ioo_subset_Icc_self hr⟩).differentiableAt hnhds
        exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, r)) 0
          hdiff_at.hasFDerivAt (hasDerivAt_prodMk_left 0 r)).deriv.symm
      refine congrArg (· * (μ a).1 (c t) ![curveVelocity I c t]) ?_
      by_cases htT : t = T
      · rw [htT]
        have hhd_w : HasDerivWithinAt (fun s ↦ Λ s a T)
            (fderivWithin ℝ (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T) (0, T) (1, 0))
            univ 0 := by
          have hf := ((hΛ a).differentiableOn one_ne_zero (0, T)
            ⟨trivial, right_mem_Icc.mpr hT.le⟩).hasFDerivWithinAt
          have hg : HasDerivWithinAt (fun s : ℝ ↦ (s, T)) (1, 0) univ 0 :=
            (hasDerivAt_prodMk_left (0 : ℝ) T).hasDerivWithinAt
          have hmaps : MapsTo (fun s : ℝ ↦ (s, T)) univ (univ ×ˢ Icc 0 T) := fun _ _ ↦
            ⟨trivial, right_mem_Icc.mpr hT.le⟩
          exact hf.comp_hasDerivWithinAt 0 hg hmaps
        rw [hasDerivWithinAt_univ] at hhd_w
        exact hhd_w.deriv.symm
      · have ht_ioo : t ∈ Ioo 0 T := ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩
        have hnhds : univ ×ˢ Icc 0 T ∈ 𝓝 ((0 : ℝ), t) :=
          mem_nhds_prod_iff.mpr ⟨univ, univ_mem, Ioo 0 T, Ioo_mem_nhds ht_ioo.1 ht_ioo.2,
            Set.prod_mono subset_rfl Ioo_subset_Icc_self⟩
        rw [fderivWithin_of_mem_nhds hnhds]
        exact hae_eq t ht_ioo
    · exfalso; linarith [ht.1, ht.2]

omit [T2Space Q] in
private theorem multiplier_stationarity_iff_velocityConstraints {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {c : ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hlam : ∀ a, ContDiffOn ℝ 1 (lam a) (Icc 0 T)) :
    (∀ ⦃Λ : ℝ → Fin m → ℝ → ℝ⦄, Λ 0 = lam →
      (∀ a, ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) →
      HasDerivAt (fun s ↦ augmentedVelocityBienergy I μ c (Λ s) T) 0 0) ↔
    SatisfiesVelocityConstraints I μ c T := by
  have hμ_c : ∀ a : Fin m, ContinuousOn
      (fun t ↦ (μ a).1 (c t) ![curveVelocity I c t]) (Icc 0 T) := fun a ↦
    continuousOn_pairing_curveVelocity I μ a hc
  constructor
  · intro hstat a₀ t ht
    classical
    let η : ℝ → ℝ := fun r ↦ (μ a₀).1 (c r) ![curveVelocity I c r]
    let Λ : ℝ → Fin m → ℝ → ℝ := fun s a r ↦ lam a r + if a = a₀ then s * η r else 0
    have hη_cd : ContDiffOn ℝ 1 η (Icc 0 T) := by
      refine contMDiffOn_iff_contDiffOn.mp fun r hr ↦ ?_
      have hvel_r : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
          (fun q ↦ TotalSpace.mk' E (c q) (curveVelocity I c q)) r :=
        (contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num) (hc r hr)).of_le
          (by norm_num)
      have hb := (((μ a₀).contMDiff (c r)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
        r ((hc r hr).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4))
      have htot := hb.continuousAlternatingMap_bundle_apply
        (b := c) (fun _ : Fin 1 ↦ hvel_r)
      have htot2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 η r :=
        ((Bundle.contMDiffAt_totalSpace_iff).mp htot).2.congr_of_eventuallyEq
          (Eventually.of_forall fun q ↦ by
            dsimp only [η]
            congr 1
            ext i
            fin_cases i
            simp)
      exact htot2.contMDiffWithinAt
    have hΛ0 : Λ 0 = lam := by ext a r; simp [Λ]
    have hΛ_cd : ∀ a, ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T) := by
      intro a
      have hlam_z : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ lam a z.2) (univ ×ˢ Icc 0 T) :=
        (hlam a).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn (fun _ hz ↦ hz.2)
      by_cases ha : a = a₀
      · subst ha
        have hη_z : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ z.1 * η z.2) (univ ×ˢ Icc 0 T) :=
          (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn.mul
            (hη_cd.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffOn (fun _ hz ↦ hz.2))
        simpa [Λ] using hlam_z.add hη_z
      · simp [Λ, ha, hlam_z]
    have hd1 : HasDerivAt
        (fun s ↦ curveBienergy I c 0 T +
          ∫ r in (0 : ℝ)..T, ∑ a : Fin m, Λ s a r * (μ a).1 (c r) ![curveVelocity I c r]) 0 0 := by
      have h0 := hstat hΛ0 hΛ_cd
      simpa only [augmentedVelocityBienergy_def] using h0
    have hd2 := (hasDerivAt_multiplier_integral I μ hT hc hΛ_cd).const_add (curveBienergy I c 0 T)
    have hint0 : (∫ r in (0 : ℝ)..T, η r ^ 2) = 0 := by
      have heq := hd1.unique hd2
      have hderiv_Λ : ∀ r : ℝ, ∑ a : Fin m, deriv (fun s ↦ Λ s a r) 0 *
          (μ a).1 (c r) ![curveVelocity I c r] = η r ^ 2 := fun r ↦ by
        have h1 : ∀ a : Fin m, deriv (fun s ↦ Λ s a r) 0 = if a = a₀ then η r else 0 := fun a ↦ by
          by_cases ha : a = a₀
          · subst ha
            have hd : HasDerivAt (fun s : ℝ ↦ lam a r + s * η r) (η r) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η r)).const_add (lam a r)
            simp [Λ, hd.deriv]
          · simp [Λ, ha]
        simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, η, sq]
      simp_rw [hderiv_Λ] at heq
      exact heq.symm
    have hsq_cont : ContinuousOn (fun r ↦ η r ^ 2) (Icc 0 T) := (hμ_c a₀).pow 2
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ sq_nonneg (η r))
      (hsq_cont.intervalIntegrable_of_Icc hT.le)).mp hint0
    have hIoo : EqOn (fun r ↦ η r ^ 2) 0 (Ioo 0 T) :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae)
        isOpen_Ioo (hsq_cont.mono Ioo_subset_Icc_self) continuousOn_const
    have hsq0 : η t ^ 2 = 0 :=
      Set.EqOn.of_subset_closure hIoo hsq_cont continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo hT.ne).symm.subset ht
    exact sq_eq_zero_iff.mp hsq0
  · intro hcons Λ hΛ0 hΛ
    simp only [augmentedVelocityBienergy_def]
    refine ((hasDerivAt_multiplier_integral I μ hT hc hΛ).const_add
      (curveBienergy I c 0 T)).congr_deriv ?_
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hT.le] at ht
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hcons a t ht, mul_zero]

/-- **Euler–Lagrange characterization for velocity-constrained normal extremals (Section 2)**:
a `C⁴` curve `c` and `C¹` multipliers `λ_a` on `[0, T]` (`0 < T`) form a normal extremal iff
`D⁴c/dt⁴ + R(D²c/dt², \dot{c})\dot{c} = ∑_a (\dot{λ}_a X_a + λ_a S_a(\dot{c}))` and
`⟪μ^a(c(t)), \dot{c}(t)⟫ = 0` on `[0, T]`. -/
theorem isVelocityConstraintNormalExtremal_iff [I.Boundaryless] {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {c : ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hlam : ∀ a, ContDiffOn ℝ 1 (lam a) (Icc 0 T)) :
    IsVelocityConstraintNormalExtremal I μ c lam T ↔
      (∀ t ∈ Icc 0 T,
        alongCurve (leviCivitaConnection I Q) c
            (alongCurve (leviCivitaConnection I Q) c
              (acceleration (leviCivitaConnection I Q) c)) t +
          (leviCivitaConnection I Q).curvatureTensor (c t)
            (acceleration (leviCivitaConnection I Q) c t)
            (curveVelocity I c t) (curveVelocity I c t) =
          ∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (c t) +
            lam a t • constraintBundleOp I μ a (c t) (curveVelocity I c t))) ∧
      SatisfiesVelocityConstraints I μ c T := by
  constructor
  · rintro ⟨_, _, hF_stat, hΛ_stat⟩
    refine ⟨fun t ht ↦ ?_,
      (multiplier_stationarity_iff_velocityConstraints I μ hT hc hlam).mp hΛ_stat⟩
    have hzero := eq_zero_on_Icc_of_integral_clamped_eq_zero (n := 4) (by norm_num) hT hc
      (continuousOn_velocityElVec I μ hT hc hlam) fun F hF0 hF ↦ by
        subst hF0
        exact (hasDerivAt_augmentedVelocityBienergy I μ hT hF hlam).unique (hF_stat rfl hF)
    exact sub_eq_zero.mp (hzero t ht)
  · rintro ⟨hEL, hcons⟩
    refine ⟨hc, hlam, fun F hF0 hF ↦ ?_,
      (multiplier_stationarity_iff_velocityConstraints I μ hT hc hlam).mpr hcons⟩
    subst hF0
    refine (hasDerivAt_augmentedVelocityBienergy I μ hT hF hlam).congr_deriv ?_
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hT.le] at ht
    rw [hEL t ht, sub_self, inner_zero_right]

/-- First variation of `augmentedVelocityObstacleEnergy` (Remark 1) along a `C⁴` clamped curve
variation `F`. -/
theorem hasDerivAt_augmentedVelocityObstacleEnergy {m : ℕ} (μ : Fin m → SmoothForm I Q ℝ 1)
    {σ : ℝ} {V : Q → ℝ} {F : ℝ → ℝ → Q} {lam : Fin m → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : IsClampedCurveVariation I 4 F 0 T)
    (hV : ∀ t ∈ Icc 0 T, ContMDiffAt I 𝓘(ℝ) 1 V (F 0 t))
    (hlam : ∀ a, ContDiffOn ℝ 1 (lam a) (Icc 0 T)) :
    HasDerivAt (fun s ↦ augmentedVelocityObstacleEnergy I μ σ V (F s) lam T)
      (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (alongCurve (leviCivitaConnection I Q) (F 0)
            (alongCurve (leviCivitaConnection I Q) (F 0)
              (acceleration (leviCivitaConnection I Q) (F 0))) t +
          (leviCivitaConnection I Q).curvatureTensor (F 0 t)
            (acceleration (leviCivitaConnection I Q) (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) -
          σ • acceleration (leviCivitaConnection I Q) (F 0) t +
          (1 / 2 : ℝ) • mgradient I V (F 0 t) -
          ∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) 0 := by
  let cov := leviCivitaConnection I Q
  have hF0 : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 (F 0) t := fun t ht ↦
    hF.contMDiffAt_apply_zero (by rwa [uIcc_of_le hT.le])
  have hV_u : ∀ t ∈ uIcc 0 T, ContMDiffAt I 𝓘(ℝ) 1 V (F 0 t) := by rwa [uIcc_of_le hT.le]
  have hd_bi := hF.hasDerivAt_curveBienergy
  have hd_en := (hF.isFixedEndpointVariation.of_le (by norm_num)).hasDerivAt_energy.const_mul σ
  have hd_pot := (hasDerivAt_integral_potential
    (fun t ht ↦ (hF.contMDiffAt ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)) hV_u).div_const 2
  have hd_con := hasDerivAt_integral_velocityConstraint I μ hT hF hlam
  simp only [augmentedVelocityObstacleEnergy_def]
  refine (((hd_bi.fun_add hd_en).fun_add hd_pot).fun_add hd_con).congr_deriv ?_
  have hVF_cont : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (F 0 t) (variationField I F t)) (Icc 0 T) := fun t ht ↦ by
    have hswapF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 4 (fun z : ℝ × ℝ ↦ F z.2 z.1) (t, 0) :=
      ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ F z.1 z.2)
        (f := fun z : ℝ × ℝ ↦ (z.2, z.1)) (t, 0)
        (hF.contMDiffAt (by rwa [uIcc_of_le hT.le]))
        (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt
    exact ((ContMDiffAt.comp
      (g := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.2 z.1)
        (curveVelocity I (fun q ↦ F q z.1) z.2))
      (f := fun q : ℝ ↦ (q, (0 : ℝ))) t
      (contMDiffAt_curveVelocity_snd I (F := fun a b ↦ F b a) (m := 3) (by norm_num) hswapF)
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 3) (0 : ℝ))).contMDiffAt)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [variationField_apply])
      ).continuousAt.continuousWithinAt
  have hel_cont := continuousOn_velocityElVec I μ hT hF0 hlam
  obtain ⟨U₀, W₀, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (4 : ℕ∞ω)) (by simp)
      (fun r hr ↦ hF.contMDiffAt hr)
  have hF0_W : ContMDiffOn 𝓘(ℝ, ℝ) I 4 (F 0) W₀ := fun r hr ↦
    (((hfUW.contMDiffAt ((hUo.prod hWo).mem_nhds ⟨h0U, hr⟩)).comp r
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 4) (0 : ℝ))).contMDiffAt))
      |>.contMDiffWithinAt
  have hA_cont : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (F 0 t) (acceleration cov (F 0) t)) (Icc 0 T) :=
    (contMDiffOn_open_bienergy_el_lift I hWo hF0_W).1.continuousOn.mono
      (by rwa [uIcc_of_le hT.le] at hW_sub)
  let _ : IsManifold I (0 + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : Q ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad_cont : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (F 0 t) (mgradient I V (F 0 t))) (Icc 0 T) := fun t ht ↦
    (((contMDiffAt_mgradient (n := 0) (by simpa using hV t ht)).comp t
      ((hF0 t ht).of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 4))).continuousAt.continuousWithinAt)
  have hint_el : IntervalIntegrable
      (fun t ↦ inner ℝ (variationField I F t)
        (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
          cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) -
          ∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) volume 0 T :=
    (continuousOn_inner_sectionAlong hVF_cont hel_cont).intervalIntegrable_of_Icc hT.le
  have hint_en : IntervalIntegrable
      (fun t ↦ inner ℝ (variationField I F t) (acceleration cov (F 0) t)) volume 0 T :=
    (continuousOn_inner_sectionAlong hVF_cont hA_cont).intervalIntegrable_of_Icc hT.le
  have hint_gr : IntervalIntegrable
      (fun t ↦ inner ℝ (variationField I F t) (mgradient I V (F 0 t))) volume 0 T :=
    (continuousOn_inner_sectionAlong hVF_cont hgrad_cont).intervalIntegrable_of_Icc hT.le
  have hbi_con :
      ((∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
          cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) +
      ∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (-∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
          lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) =
      ∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
          cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) -
          ∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t))) :=
    (hF.hasDerivAt_curveBienergy.fun_add
      (hasDerivAt_integral_velocityConstraint I μ hT hF hlam)).unique
      (by simpa only [augmentedVelocityBienergy_def] using
        hasDerivAt_augmentedVelocityBienergy I μ hT hF hlam)
  have h1 :
      (((∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
          (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
            cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
              (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) +
        σ * (-∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t) (acceleration cov (F 0) t))) +
        (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t) (mgradient I V (F 0 t))) / 2) +
        (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
          (-∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) =
      (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t)
        (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
          cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) -
          ∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (F 0 t) +
            lam a t • constraintBundleOp I μ a (F 0 t) (curveVelocity I (F 0) t)))) -
      σ * (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t) (acceleration cov (F 0) t)) +
      (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..T, inner ℝ (variationField I F t) (mgradient I V (F 0 t))) := by
    rw [← hbi_con]; ring
  rw [h1, ← intervalIntegral.integral_const_mul σ,
    ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
    ← intervalIntegral.integral_sub hint_el (hint_en.const_mul σ),
    ← intervalIntegral.integral_add (hint_el.sub (hint_en.const_mul σ))
      (hint_gr.const_mul (1 / 2 : ℝ))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
  ring

/-- **Euler–Lagrange characterization for Remark 1 (velocity-constrained obstacle avoidance)**:
a `C⁴` curve `c` and `C¹` multipliers `λ_a` on `[0, T]` (`0 < T`) form a normal extremal of
`augmentedVelocityObstacleEnergy` iff
`D⁴c/dt⁴ + R(D²c/dt², \dot{c})\dot{c} - σ D²c/dt² + (1/2) grad V =`
`∑_a (\dot{λ}_a X_a + λ_a S_a(\dot{c}))` and `⟪μ^a(c(t)), \dot{c}(t)⟫ = 0` on `[0, T]`. -/
theorem isVelocityObstacleNormalExtremal_iff [I.Boundaryless] {m : ℕ}
    (μ : Fin m → SmoothForm I Q ℝ 1) {σ : ℝ} {V : Q → ℝ} {c : ℝ → Q} {lam : Fin m → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T)
    (hc : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ, ℝ) I 4 c t)
    (hV : ∀ t ∈ Icc 0 T, ContMDiffAt I 𝓘(ℝ) 1 V (c t))
    (hlam : ∀ a, ContDiffOn ℝ 1 (lam a) (Icc 0 T)) :
    IsVelocityObstacleNormalExtremal I μ σ V c lam T ↔
      (∀ t ∈ Icc 0 T,
        alongCurve (leviCivitaConnection I Q) c
            (alongCurve (leviCivitaConnection I Q) c
              (acceleration (leviCivitaConnection I Q) c)) t +
          (leviCivitaConnection I Q).curvatureTensor (c t)
            (acceleration (leviCivitaConnection I Q) c t)
            (curveVelocity I c t) (curveVelocity I c t) -
          σ • acceleration (leviCivitaConnection I Q) c t +
          (1 / 2 : ℝ) • mgradient I V (c t) =
          ∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (c t) +
            lam a t • constraintBundleOp I μ a (c t) (curveVelocity I c t))) ∧
      SatisfiesVelocityConstraints I μ c T := by
  let cov := leviCivitaConnection I Q
  have hmul :
      (∀ ⦃Λ : ℝ → Fin m → ℝ → ℝ⦄, Λ 0 = lam →
        (∀ a, ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Λ z.1 a z.2) (univ ×ˢ Icc 0 T)) →
        HasDerivAt (fun s ↦ augmentedVelocityObstacleEnergy I μ σ V c (Λ s) T) 0 0) ↔
      SatisfiesVelocityConstraints I μ c T := by
    have hshift : ∀ Λ : ℝ → Fin m → ℝ → ℝ,
        (fun s ↦ augmentedVelocityObstacleEnergy I μ σ V c (Λ s) T) =
        fun s ↦ (σ * energy I c 0 T + (∫ t in (0 : ℝ)..T, V (c t)) / 2) +
          augmentedVelocityBienergy I μ c (Λ s) T := fun Λ ↦ funext fun s ↦ by
      dsimp only [augmentedVelocityObstacleEnergy, augmentedVelocityBienergy]; ring
    simp_rw [hshift]
    have hiff := multiplier_stationarity_iff_velocityConstraints I μ hT hc hlam
    constructor
    · intro h
      refine hiff.mp fun Λ hΛ0 hΛ ↦ ?_
      simpa using (h hΛ0 hΛ).const_add (-(σ * energy I c 0 T + (∫ t in (0 : ℝ)..T, V (c t)) / 2))
    · intro hcons Λ hΛ0 hΛ
      exact (hiff.mpr hcons hΛ0 hΛ).const_add _
  constructor
  · rintro ⟨_, _, hF_stat, hΛ_stat⟩
    refine ⟨fun t ht ↦ ?_, hmul.mp hΛ_stat⟩
    obtain ⟨U₀, W₀, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
      TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (4 : ℕ∞ω)) (by simp)
        (fun r hr ↦ (hc r (by rwa [uIcc_of_le hT.le] at hr)).comp (0, r)
          (contMDiff_iff_contDiff.mpr (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).contMDiffAt)
    have hc_W : ContMDiffOn 𝓘(ℝ, ℝ) I 4 c W₀ := fun r hr ↦
      (((hfUW.contMDiffAt ((hUo.prod hWo).mem_nhds ⟨h0U, hr⟩)).comp r
        (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 4) (0 : ℝ))).contMDiffAt))
        |>.contMDiffWithinAt
    have hA_cont : ContinuousOn
        (fun t ↦ TotalSpace.mk' E (c t) (acceleration cov c t)) (Icc 0 T) :=
      (contMDiffOn_open_bienergy_el_lift I hWo hc_W).1.continuousOn.mono
        (by rwa [uIcc_of_le hT.le] at hW_sub)
    let _ : IsManifold I (0 + 1) Q := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 0 E (fun x : Q ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hgrad_cont : ContinuousOn
        (fun t ↦ TotalSpace.mk' E (c t) (mgradient I V (c t))) (Icc 0 T) := fun t ht ↦
      (((contMDiffAt_mgradient (n := 0) (by simpa using hV t ht)).comp t
        ((hc t ht).of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 4))).continuousAt.continuousWithinAt)
    have hfull_cont : ContinuousOn
        (fun t ↦ TotalSpace.mk' E (c t)
          (alongCurve cov c (alongCurve cov c (acceleration cov c)) t +
            cov.curvatureTensor (c t) (acceleration cov c t)
              (curveVelocity I c t) (curveVelocity I c t) -
            σ • acceleration cov c t + (1 / 2 : ℝ) • mgradient I V (c t) -
            ∑ a : Fin m, (derivWithin (lam a) (Icc 0 T) t • metricVectorField I μ a (c t) +
              lam a t • constraintBundleOp I μ a (c t) (curveVelocity I c t)))) (Icc 0 T) := by
      have h1 := continuousOn_add_sectionAlong I
        (continuousOn_sub_sectionAlong I (continuousOn_velocityElVec I μ hT hc hlam)
          (continuousOn_smul_sectionAlong I (φ := fun _ : ℝ ↦ σ)
            (fun _ _ ↦ continuousWithinAt_const) hA_cont))
        (continuousOn_smul_sectionAlong I (φ := fun _ : ℝ ↦ (1 / 2 : ℝ))
          (fun _ _ ↦ continuousWithinAt_const) hgrad_cont)
      exact h1.congr fun t _ ↦ congrArg (TotalSpace.mk' E (c t)) (by abel)
    have hzero := eq_zero_on_Icc_of_integral_clamped_eq_zero (n := 4) (by norm_num) hT hc
      hfull_cont fun F hF0 hF ↦ by
        subst hF0
        exact (hasDerivAt_augmentedVelocityObstacleEnergy I μ hT hF hV hlam).unique (hF_stat rfl hF)
    exact sub_eq_zero.mp (hzero t ht)
  · rintro ⟨hEL, hcons⟩
    refine ⟨hc, hlam, fun F hF0 hF ↦ ?_, hmul.mpr hcons⟩
    subst hF0
    refine (hasDerivAt_augmentedVelocityObstacleEnergy I μ hT hF hV hlam).congr_deriv ?_
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hT.le] at ht
    rw [hEL t ht, sub_self, inner_zero_right]

end VelocityVariational

end Papers.arxiv_2202_11600
