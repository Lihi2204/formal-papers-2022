module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.Covering.Quotient

/-!
# Section 1 Preliminaries: Planar Curve Indices and Relative Circle Degree

Foundational definitions and lemmas for the formalization of *The normal map as a vector field*
(`arXiv:2209.04279`, Sections 1 and 3):

* Linear isometric identification `euclideanFin2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`,
  unit normalization `normalizeCircleMap`, and descent of `T`-periodic (`0 < T`) maps `ℝ → α` to
  `Circle` (`periodicToCircle`).
* **Winding index** `windingIndex` (`w^α_p = deg((α - p) / |α - p|)`) and **rotation index**
  `rotationIndex` (`r^α = deg(α̇ / |α̇|)`) for closed regular planar curves, together with
  equivalence to the normal degree `deg(n)`, the curvature integral `2π r^α = ∫₀ᵀ ‖α'‖ κ`,
  local constancy off `range α`, and arc-length reparametrization (`exists_unitSpeed_reparam`).
* **Relative circle degree** `relCircleDegree u v = (u / v).circleDegree` with its cocycle law
  and invariance under continuous `GL⁺(2, ℝ)` bundle actions on `Circle`.

## Main declarations

* `Papers.arxiv_2209_04279.euclideanFin2EquivComplex`,
  `Papers.arxiv_2209_04279.periodicToCircle`,
  `Papers.arxiv_2209_04279.normalizeCircleMap`,
  `Papers.arxiv_2209_04279.normalizePlanarCircleMap`.
* `Papers.arxiv_2209_04279.windingIndex`, `Papers.arxiv_2209_04279.rotationIndex`,
  `Papers.arxiv_2209_04279.rotationIndex_eq_normal_degree`,
  `Papers.arxiv_2209_04279.rotationIndex_eq_integral_curvature`,
  `Papers.arxiv_2209_04279.exists_unitSpeed_reparam`.
* `Papers.arxiv_2209_04279.relCircleDegree`, `Papers.arxiv_2209_04279.relCircleDegree_eq_add`,
  `Papers.arxiv_2209_04279.relCircleDegree_frame_invariant`,
  `Papers.arxiv_2209_04279.relCircleDegree_glPos_invariant`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 1
  items 1–2 and Section 3 Lemma 1): winding index `w^α_o`, rotation index `r^α`, arc-length
  parametrization `s`, and relative circle degree `deg(u, v)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex EuclideanGeometry Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2209_04279

/-! ### Section 1: `EuclideanSpace ℝ (Fin 2) ↔ ℂ`, `Circle` normalization, and periodic descent -/

section PlanarComplexAndCircle

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`
(`v ↦ v 0 + v 1 * I`). -/
def euclideanFin2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' u v := by apply Complex.ext <;> simp
  map_smul' c v := by apply Complex.ext <;> simp
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sq]

@[simp, grind =]
theorem euclideanFin2EquivComplex_apply_re (v : EuclideanSpace ℝ (Fin 2)) :
    (euclideanFin2EquivComplex v).re = v 0 := by rfl

@[simp, grind =]
theorem euclideanFin2EquivComplex_apply_im (v : EuclideanSpace ℝ (Fin 2)) :
    (euclideanFin2EquivComplex v).im = v 1 := by rfl

@[simp, grind =]
theorem euclideanFin2EquivComplex_symm_apply_zero (z : ℂ) :
    euclideanFin2EquivComplex.symm z 0 = z.re := by rfl

@[simp, grind =]
theorem euclideanFin2EquivComplex_symm_apply_one (z : ℂ) :
    euclideanFin2EquivComplex.symm z 1 = z.im := by rfl

/-- `euclideanFin2EquivComplex` sends `rot90 v` to `Complex.I * euclideanFin2EquivComplex v`. -/
@[simp]
theorem euclideanFin2EquivComplex_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    euclideanFin2EquivComplex (rot90 v) = Complex.I * euclideanFin2EquivComplex v := by
  apply Complex.ext <;> simp

theorem euclideanFin2EquivComplex_toLp (a b : ℝ) :
    euclideanFin2EquivComplex (WithLp.toLp 2 ![a, b]) = (a : ℂ) + (b : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

/-- `planarCross u v` equals `(starRingEnd ℂ (φ u) * φ v).im` where
`φ = euclideanFin2EquivComplex`. -/
theorem planarCross_eq_conj_mul_im (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v =
      (starRingEnd ℂ (euclideanFin2EquivComplex u) * euclideanFin2EquivComplex v).im := by
  rw [planarCross_def]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, euclideanFin2EquivComplex_apply_re,
    euclideanFin2EquivComplex_apply_im]
  ring

/-- Unit normalization of a nonzero complex number into `Circle`. -/
def unitCircleOfNeZero (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨(‖w‖⁻¹ : ℝ) • w, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩

theorem unitCircleOfNeZero_def (w : ℂ) (hw : w ≠ 0) :
    unitCircleOfNeZero w hw =
      ⟨(‖w‖⁻¹ : ℝ) • w, mem_sphere_zero_iff_norm.2 <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩ := by rfl

@[simp, grind =]
theorem coe_unitCircleOfNeZero (w : ℂ) (hw : w ≠ 0) :
    (unitCircleOfNeZero w hw : ℂ) = (‖w‖⁻¹ : ℝ) • w := by rfl

/-- Normalize a continuous nowhere-zero map `g : X → ℂ` to a continuous map `X → Circle`. -/
def normalizeCircleMap {X : Type*} [TopologicalSpace X] (g : X → ℂ) (hg : Continuous g)
    (hne : ∀ x, g x ≠ 0) : C(X, Circle) :=
  ⟨fun x ↦ unitCircleOfNeZero (g x) (hne x),
    Continuous.subtype_mk
      (((continuous_norm.comp hg).inv₀ fun x ↦ norm_ne_zero_iff.2 (hne x)).smul hg) _⟩

@[simp, grind =]
theorem coe_normalizeCircleMap_apply {X : Type*} [TopologicalSpace X] (g : X → ℂ)
    (hg : Continuous g) (hne : ∀ x, g x ≠ 0) (x : X) :
    (normalizeCircleMap g hg hne x : ℂ) = (‖g x‖⁻¹ : ℝ) • g x := by rfl

/-- Normalize a continuous nowhere-zero map `g : X → EuclideanSpace ℝ (Fin 2)` to `Circle`. -/
def normalizePlanarCircleMap {X : Type*} [TopologicalSpace X]
    (g : X → EuclideanSpace ℝ (Fin 2)) (hg : Continuous g) (hne : ∀ x, g x ≠ 0) :
    C(X, Circle) :=
  normalizeCircleMap (fun x ↦ euclideanFin2EquivComplex (g x))
    (euclideanFin2EquivComplex.continuous.comp hg)
    fun x ↦ fun h ↦ hne x (euclideanFin2EquivComplex.injective (by simpa using h))

@[simp, grind =]
theorem coe_normalizePlanarCircleMap_apply {X : Type*} [TopologicalSpace X]
    (g : X → EuclideanSpace ℝ (Fin 2)) (hg : Continuous g) (hne : ∀ x, g x ≠ 0) (x : X) :
    (normalizePlanarCircleMap g hg hne x : ℂ) =
      (‖g x‖⁻¹ : ℝ) • euclideanFin2EquivComplex (g x) := by
  simp [normalizePlanarCircleMap]

/-- Period-`T` exponential parametrization `s ↦ Circle.exp (2 * π * s / T)`. -/
def circleParam (T s : ℝ) : Circle :=
  Circle.exp (2 * π * s / T)

theorem circleParam_def (T s : ℝ) :
    circleParam T s = Circle.exp (2 * π * s / T) := by rfl

@[simp]
theorem circleParam_add_period {T : ℝ} (hT : 0 < T) (s : ℝ) :
    circleParam T (s + T) = circleParam T s := by
  rw [circleParam, circleParam,
    show 2 * π * (s + T) / T = 2 * π * s / T + 2 * π by field_simp [hT.ne'],
    Circle.exp_add_two_pi]

theorem continuous_circleParam (T : ℝ) : Continuous (circleParam T) :=
  Circle.exp.continuous.comp ((continuous_const.mul continuous_id).div_const T)

theorem circleParam_surjective {T : ℝ} (hT : 0 < T) : Function.Surjective (circleParam T) := by
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨t * T / (2 * π), ?_⟩
  rw [circleParam, show 2 * π * (t * T / (2 * π)) / T = t by
    field_simp [hT.ne', (by positivity : (2 * π : ℝ) ≠ 0)]]

theorem circleParam_eq_circleParam {T : ℝ} (hT : 0 < T) {s₁ s₂ : ℝ} :
    circleParam T s₁ = circleParam T s₂ ↔ ∃ m : ℤ, s₁ = s₂ + m * T := by
  rw [circleParam, circleParam, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    have h : 2 * π * s₁ = 2 * π * (s₂ + m * T) := by
      have h1 := congrArg (· * T) hm
      field_simp [hT.ne'] at h1
      rw [h1]; ring
    exact mul_left_cancel₀ h2pi h
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    field_simp [hT.ne']

theorem circleParam_injOn_Ico {T : ℝ} (hT : 0 < T) : Set.InjOn (circleParam T) (Set.Ico 0 T) := by
  intro s₁ hs₁ s₂ hs₂ hcp
  obtain ⟨m, rfl⟩ := (circleParam_eq_circleParam hT).1 hcp
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hs₁.1, hs₂.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hs₁.2, hs₂.1]
  rw [hm0, Int.cast_zero, zero_mul, add_zero]

/-- Descend a continuous `T`-periodic (`0 < T`) map `f : ℝ → α` to `C(Circle, α)` along
`circleParam T`. -/
def periodicToCircle {α : Type*} [TopologicalSpace α] {T : ℝ} (hT : 0 < T) (f : ℝ → α)
    (hf : Continuous f) (hper : Function.Periodic f T) : C(Circle, α) :=
  let c : C(ℝ, Circle) := ⟨fun t ↦ Circle.exp t, Circle.exp.continuous⟩
  let fScaled : C(ℝ, α) := ⟨fun t ↦ f (T * t / (2 * π)),
    hf.comp ((continuous_const.mul continuous_id).div_const (2 * π))⟩
  have hq : Topology.IsQuotientMap c :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have hfac : Function.FactorsThrough fScaled c := fun s t hst ↦ by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hst
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    have harg : T * (t + m * (2 * π)) / (2 * π) = T * t / (2 * π) + m * T := by
      field_simp [h2pi]
    simp only [fScaled, ContinuousMap.coe_mk, harg]
    exact hper.int_mul m _
  hq.lift fScaled hfac

@[simp, grind =]
theorem periodicToCircle_circleParam {α : Type*} [TopologicalSpace α] {T : ℝ} (hT : 0 < T)
    (f : ℝ → α) (hf : Continuous f) (hper : Function.Periodic f T) (s : ℝ) :
    periodicToCircle hT f hf hper (circleParam T s) = f s := by
  let c : C(ℝ, Circle) := ⟨fun t ↦ Circle.exp t, Circle.exp.continuous⟩
  let fScaled : C(ℝ, α) := ⟨fun t ↦ f (T * t / (2 * π)),
    hf.comp ((continuous_const.mul continuous_id).div_const (2 * π))⟩
  have hq : Topology.IsQuotientMap c :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have hfac : Function.FactorsThrough fScaled c := fun s t hst ↦ by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hst
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    have harg : T * (t + m * (2 * π)) / (2 * π) = T * t / (2 * π) + m * T := by
      field_simp [h2pi]
    simp only [fScaled, ContinuousMap.coe_mk, harg]
    exact hper.int_mul m _
  have hl := DFunLike.congr_fun (hq.lift_comp fScaled hfac) (2 * π * s / T)
  rw [ContinuousMap.comp_apply] at hl
  have harg : T * (2 * π * s / T) / (2 * π) = s := by
    field_simp [hT.ne', (by positivity : (2 * π : ℝ) ≠ 0)]
  change hq.lift fScaled hfac (c (2 * π * s / T)) = f s
  rw [hl]
  simp [fScaled, harg]

theorem periodicToCircle_apply_exp {α : Type*} [TopologicalSpace α] {T : ℝ} (hT : 0 < T)
    (f : ℝ → α) (hf : Continuous f) (hper : Function.Periodic f T) (t : ℝ) :
    periodicToCircle hT f hf hper (Circle.exp t) = f (T * t / (2 * π)) := by
  have h := periodicToCircle_circleParam hT f hf hper (T * t / (2 * π))
  rwa [circleParam, show 2 * π * (T * t / (2 * π)) / T = t by
    field_simp [hT.ne', (by positivity : (2 * π : ℝ) ≠ 0)]] at h

theorem periodicToCircle_eq_of_eq {α : Type*} [TopologicalSpace α] {T : ℝ} (hT : 0 < T)
    {f g : ℝ → α} (hf : Continuous f) (hpf : Function.Periodic f T)
    (hg : Continuous g) (hpg : Function.Periodic g T) (hfg : ∀ s, f s = g s) :
    periodicToCircle hT f hf hpf = periodicToCircle hT g hg hpg := by
  ext z
  obtain ⟨s, rfl⟩ := circleParam_surjective hT z
  simp [hfg]

theorem contDiff_deriv_of_contDiff_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

theorem periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hf : Differentiable ℝ f) (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun t ↦ by
  have h1 : HasDerivAt (fun x ↦ f (x + T)) (deriv f (t + T)) t := by
    have hs := (hf (t + T)).hasDerivAt.scomp t ((hasDerivAt_id t).add_const T)
    simpa only [Function.comp_def, id_eq, one_smul] using hs
  have h2 : (fun x ↦ f (x + T)) = f := funext hper
  rw [← h1.deriv, h2]

end PlanarComplexAndCircle

/-! ### Section 2: Winding Index, Rotation Index, and Curvature Integral -/

section WindingAndRotation

theorem periodic_normalizePlanarCircleMap {T : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : Continuous g) (hne : ∀ s, g s ≠ 0)
    (hper : Function.Periodic g T) :
    Function.Periodic (normalizePlanarCircleMap g hg hne) T := fun s ↦ by
  apply Subtype.ext
  simp only [coe_normalizePlanarCircleMap_apply, hper s]

/-- The **winding index** `w^α_p` of a continuous `T`-periodic (`0 < T`) planar curve
`α : ℝ → EuclideanSpace ℝ (Fin 2)` around `p`, defined as `deg((α - p) / ‖α - p‖)`. -/
def windingIndex {T : ℝ} (hT : 0 < T) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : Continuous α) (hper : Function.Periodic α T)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ∀ s, α s ≠ p) : ℤ :=
  let u := normalizePlanarCircleMap (fun s ↦ α s - p) (hα.sub continuous_const)
    fun s ↦ sub_ne_zero.2 (hp s)
  (periodicToCircle hT u u.continuous
    (periodic_normalizePlanarCircleMap _ _ fun s ↦ by simp [hper s])).circleDegree

theorem windingIndex_def {T : ℝ} (hT : 0 < T) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : Continuous α) (hper : Function.Periodic α T)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ∀ s, α s ≠ p) :
    windingIndex hT α hα hper p hp =
      (periodicToCircle hT
        (normalizePlanarCircleMap (fun s ↦ α s - p) (hα.sub continuous_const)
          fun s ↦ sub_ne_zero.2 (hp s))
        (normalizePlanarCircleMap _ _ _).continuous
        (periodic_normalizePlanarCircleMap _ _ fun s ↦ by simp [hper s])).circleDegree := by rfl

theorem windingIndex_eq_circleDegree_normalize {T : ℝ} (hT : 0 < T)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : Continuous α) (hper : Function.Periodic α T)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ∀ s, α s ≠ p) :
    windingIndex hT α hα hper p hp =
      (normalizePlanarCircleMap
        (fun z ↦ periodicToCircle hT α hα hper z - p)
        ((periodicToCircle hT α hα hper).continuous.sub continuous_const)
        fun z ↦ by
          obtain ⟨s, rfl⟩ := circleParam_surjective hT z
          simpa [sub_ne_zero] using hp s).circleDegree := by
  rw [windingIndex_def]
  refine congrArg ContinuousMap.circleDegree (ContinuousMap.ext fun z ↦ Circle.ext ?_)
  obtain ⟨s, rfl⟩ := circleParam_surjective hT z
  simp

/-- Translation invariance: winding of `α` around `p` equals winding of `α - p` around `0`. -/
theorem windingIndex_eq_sub_zero {T : ℝ} (hT : 0 < T) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : Continuous α) (hper : Function.Periodic α T)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ∀ s, α s ≠ p) :
    windingIndex hT α hα hper p hp =
      windingIndex hT (fun s ↦ α s - p) (hα.sub continuous_const)
        (fun s ↦ by simp [hper s]) 0 (fun s ↦ sub_ne_zero.2 (hp s)) := by
  simp only [windingIndex_def]
  congr 1
  apply periodicToCircle_eq_of_eq
  intro s
  simp

/-- Homotopy invariance of the winding index for `T`-periodic curves avoiding `p`. -/
theorem windingIndex_eq_of_homotopy {T : ℝ} (hT : 0 < T)
    (H : unitInterval × ℝ → EuclideanSpace ℝ (Fin 2))
    (hH : Continuous H)
    (hper : ∀ t s, H (t, s + T) = H (t, s))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ∀ t s, H (t, s) ≠ p)
    (h₀ : Continuous fun s ↦ H (0, s)) (hp₀ : Function.Periodic (fun s ↦ H (0, s)) T)
    (h₁ : Continuous fun s ↦ H (1, s)) (hp₁ : Function.Periodic (fun s ↦ H (1, s)) T) :
    windingIndex hT (fun s ↦ H (0, s)) h₀ hp₀ p (fun s ↦ hp 0 s) =
      windingIndex hT (fun s ↦ H (1, s)) h₁ hp₁ p (fun s ↦ hp 1 s) := by
  rw [windingIndex_eq_circleDegree_normalize, windingIndex_eq_circleDegree_normalize]
  apply ContinuousMap.circleDegree_eq_of_homotopic
  let c : C(ℝ, Circle) := ⟨fun t ↦ Circle.exp t, Circle.exp.continuous⟩
  let q : C(unitInterval × ℝ, unitInterval × Circle) :=
    ⟨Prod.map id c, continuous_id.prodMap c.continuous⟩
  have hqp : Topology.IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap
      (Circle.isCoveringMap_exp.isOpenQuotientMap Circle.exp_surjective)).isQuotientMap
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  let φFun : unitInterval × ℝ → Circle := fun q' ↦ unitCircleOfNeZero
    (euclideanFin2EquivComplex (H (q'.1, T * q'.2 / (2 * π)) - p))
    fun h ↦ hp q'.1 (T * q'.2 / (2 * π))
      (sub_eq_zero.1 (euclideanFin2EquivComplex.injective (by simpa using h)))
  let Φ : C(unitInterval × ℝ, Circle) :=
    ⟨φFun, Continuous.subtype_mk (by
      have hsub : Continuous fun q' : unitInterval × ℝ ↦
          euclideanFin2EquivComplex (H (q'.1, T * q'.2 / (2 * π)) - p) :=
        euclideanFin2EquivComplex.continuous.comp
          ((hH.comp (continuous_fst.prodMk
            ((continuous_const.mul continuous_snd).div_const (2 * π)))).sub continuous_const)
      exact ((continuous_norm.comp hsub).inv₀ fun q' ↦ norm_ne_zero_iff.2 fun h ↦
        hp q'.1 _ (sub_eq_zero.1 (euclideanFin2EquivComplex.injective (by simpa using h)))).smul
        hsub) _⟩
  have hfac : Function.FactorsThrough Φ q := by
    rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ h
    simp only [q, ContinuousMap.coe_mk, Prod.map_apply, id_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, hu⟩ := h
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hu
    have harg : T * (u₂ + m * (2 * π)) / (2 * π) = T * u₂ / (2 * π) + m * T := by
      field_simp [h2pi]
    have hper_m : H (t₁, T * (u₂ + m * (2 * π)) / (2 * π)) = H (t₁, T * u₂ / (2 * π)) := by
      rw [harg]
      exact Function.Periodic.int_mul (f := fun x ↦ H (t₁, x)) (fun x ↦ hper t₁ x) m _
    apply Subtype.ext
    change (φFun (t₁, u₂ + m * (2 * π)) : ℂ) = (φFun (t₁, u₂) : ℂ)
    simp only [φFun, coe_unitCircleOfNeZero, hper_m]
  let Hc := hqp.lift Φ hfac
  have hHc (t : unitInterval) (u : ℝ) : Hc (t, Circle.exp u) = Φ (t, u) :=
    DFunLike.congr_fun (hqp.lift_comp Φ hfac) (t, u)
  refine ⟨⟨Hc, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    change Hc (0, Circle.exp u) = _
    rw [hHc 0 u]
    apply Subtype.ext
    change (φFun (0, u) : ℂ) = _
    rw [coe_unitCircleOfNeZero, coe_normalizePlanarCircleMap_apply,
      periodicToCircle_apply_exp, LinearIsometryEquiv.norm_map, map_sub]
  · obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    change Hc (1, Circle.exp u) = _
    rw [hHc 1 u]
    apply Subtype.ext
    change (φFun (1, u) : ℂ) = _
    rw [coe_unitCircleOfNeZero, coe_normalizePlanarCircleMap_apply,
      periodicToCircle_apply_exp, LinearIsometryEquiv.norm_map, map_sub]

/-- Winding index is constant along any line segment disjoint from the curve image. -/
theorem windingIndex_eq_of_segment_disjoint {T : ℝ} (hT : 0 < T)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : Continuous α) (hper : Function.Periodic α T)
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℝ, α s ≠ (1 - t) • p + t • q) :
    windingIndex hT α hα hper p (fun s ↦ by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩ s) =
      windingIndex hT α hα hper q (fun s ↦ by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩ s) := by
  let γ (t : unitInterval) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    α s - ((1 - (t : ℝ)) • p + (t : ℝ) • q)
  have hγ_cont : Continuous fun r : unitInterval × ℝ ↦ γ r.1 r.2 :=
    (hα.comp continuous_snd).sub
      (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
  have h0 : windingIndex hT (fun s ↦ γ 0 s)
      (hγ_cont.comp (continuous_const.prodMk continuous_id)) (fun s ↦ by simp [γ, hper s]) 0
      (fun s ↦ sub_ne_zero.2 <| by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩ s) =
      windingIndex hT α hα hper p (fun s ↦ by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩ s) := by
    rw [windingIndex_eq_sub_zero]
    congr 1; ext s; simp [γ]
  have h1 : windingIndex hT (fun s ↦ γ 1 s)
      (hγ_cont.comp (continuous_const.prodMk continuous_id)) (fun s ↦ by simp [γ, hper s]) 0
      (fun s ↦ sub_ne_zero.2 <| by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩ s) =
      windingIndex hT α hα hper q (fun s ↦ by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩ s) := by
    rw [windingIndex_eq_sub_zero]
    congr 1; ext s; simp [γ]
  rw [← h0, ← h1]
  exact windingIndex_eq_of_homotopy hT (fun r ↦ γ r.1 r.2) hγ_cont
    (fun t s ↦ by simp [γ, hper s]) 0
    (fun t s ↦ sub_ne_zero.2 (hseg t.1 t.2 s)) _ _ _ _

/-- Winding index is locally constant on the complement of `Set.range α`. -/
theorem isLocallyConstant_windingIndex {T : ℝ} (hT : 0 < T)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : Continuous α) (hper : Function.Periodic α T)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ Set.range α) :
    ∃ r > 0, ∀ q ∈ Metric.ball p r, ∃ hq : (∀ s, α s ≠ q),
      windingIndex hT α hα hper q hq =
        windingIndex hT α hα hper p (fun s h ↦ hp ⟨s, h⟩) := by
  have hcomp : IsCompact (α '' Set.Icc 0 T) := isCompact_Icc.image hα
  have hrange : Set.range α = α '' Set.Icc 0 T := by
    ext x; constructor
    · rintro ⟨s, rfl⟩
      let k : ℤ := ⌊s / T⌋
      have hk1 : (k : ℝ) ≤ s / T := Int.floor_le _
      have hk2 : s / T < k + 1 := Int.lt_floor_add_one _
      have hlo : 0 ≤ s - (k : ℝ) * T := by
        have hmul := (mul_le_mul_iff_left₀ hT).2 hk1
        rw [div_mul_cancel₀ _ hT.ne'] at hmul
        linarith
      have hhi : s - (k : ℝ) * T ≤ T := by
        have hmul := (mul_lt_mul_iff_left₀ hT).2 hk2
        rw [div_mul_cancel₀ _ hT.ne'] at hmul
        linarith
      refine ⟨s - k * T, ⟨hlo, hhi⟩, ?_⟩
      simpa [sub_eq_add_neg, Int.cast_neg] using hper.int_mul (-k) s
    · rintro ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have hcl : IsClosed (Set.range α) := hrange ▸ hcomp.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl p hp
  refine ⟨r, hr, fun q hq ↦ ⟨fun s h ↦ hball hq ⟨s, h⟩, ?_⟩⟩
  symm
  refine windingIndex_eq_of_segment_disjoint hT α hα hper fun t ht s heq ↦ ?_
  have hmem : p + t • (q - p) ∈ Metric.ball p r :=
    (convex_ball p r).add_smul_sub_mem (Metric.mem_ball_self hr) hq ht
  rw [show (1 - t) • p + t • q = p + t • (q - p) by module] at heq
  exact hball hmem ⟨s, heq⟩

theorem continuous_planarUnitTangent {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 1 α) (hreg : ∀ s, deriv α s ≠ 0) :
    Continuous (planarUnitTangent α) := by
  have hfun : planarUnitTangent α = fun s ↦ ‖deriv α s‖⁻¹ • deriv α s :=
    funext (planarUnitTangent_def α)
  rw [hfun]
  exact ((hα.continuous_deriv le_rfl).norm.inv₀ fun s ↦ norm_ne_zero_iff.2 (hreg s)).smul
    (hα.continuous_deriv le_rfl)

theorem periodic_planarUnitTangent {T : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α T) :
    Function.Periodic (planarUnitTangent α) T := fun s ↦ by
  have hd := periodic_deriv (hα.differentiable one_ne_zero) hper s
  simp [planarUnitTangent_def, hd]

theorem planarUnitTangent_ne_zero {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hreg : ∀ s, deriv α s ≠ 0) (s : ℝ) : planarUnitTangent α s ≠ 0 := by
  intro h
  have hn := norm_planarUnitTangent (hreg s)
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem continuous_planarUnitNormal {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 1 α) (hreg : ∀ s, deriv α s ≠ 0) :
    Continuous (planarUnitNormal α) := by
  have hfun : planarUnitNormal α = rot90CLM ∘ planarUnitTangent α := funext fun s ↦ by
    rw [Function.comp_apply, planarUnitNormal_def, rot90CLM_apply]
  rw [hfun]
  exact rot90CLM.continuous.comp (continuous_planarUnitTangent hα hreg)

theorem periodic_planarUnitNormal {T : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α T) :
    Function.Periodic (planarUnitNormal α) T := fun s ↦ by
  simp [planarUnitNormal_def, periodic_planarUnitTangent hα hper s]

theorem planarUnitNormal_ne_zero {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hreg : ∀ s, deriv α s ≠ 0) (s : ℝ) : planarUnitNormal α s ≠ 0 := by
  intro h
  have hn := norm_planarUnitNormal (hreg s)
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- The **rotation index** `r^α` of a `T`-periodic (`0 < T`) `C¹` regular planar curve `α`:
`deg(α̇ / ‖α̇‖)`. -/
def rotationIndex {T : ℝ} (hT : 0 < T) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α T)
    (hreg : ∀ s, deriv α s ≠ 0) : ℤ :=
  have hd_cont : Continuous (deriv α) := hα.continuous_deriv le_rfl
  have hd_per : Function.Periodic (deriv α) T :=
    periodic_deriv (hα.differentiable one_ne_zero) hper
  windingIndex hT (deriv α) hd_cont hd_per 0 hreg

theorem rotationIndex_def {T : ℝ} (hT : 0 < T) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α T)
    (hreg : ∀ s, deriv α s ≠ 0) :
    rotationIndex hT α hα hper hreg =
      windingIndex hT (deriv α) (ContDiff.continuous_deriv hα le_rfl)
        (periodic_deriv (ContDiff.differentiable hα one_ne_zero) hper) 0 hreg := by rfl

/-- Rotation index equals the mapping degree of the unit tangent `planarUnitTangent α`. -/
theorem rotationIndex_eq_unitTangent_degree {T : ℝ} (hT : 0 < T)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α T)
    (hreg : ∀ s, deriv α s ≠ 0) :
    rotationIndex hT α hα hper hreg =
      (periodicToCircle hT
        (normalizePlanarCircleMap (planarUnitTangent α)
          (continuous_planarUnitTangent hα hreg) (planarUnitTangent_ne_zero hreg))
        (normalizePlanarCircleMap _ _ _).continuous
        (periodic_normalizePlanarCircleMap _ _
          (periodic_planarUnitTangent hα hper))).circleDegree := by
  rw [rotationIndex_def, windingIndex_def]
  congr 1
  apply periodicToCircle_eq_of_eq
  intro s
  apply Circle.ext
  rw [coe_normalizePlanarCircleMap_apply, coe_normalizePlanarCircleMap_apply,
    sub_zero, norm_planarUnitTangent (hreg s), inv_one, one_smul, planarUnitTangent_def,
    map_smul, Complex.real_smul]

/-- Rotation index equals the mapping degree of the unit normal `planarUnitNormal α`. -/
theorem rotationIndex_eq_normal_degree {T : ℝ} (hT : 0 < T)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α T)
    (hreg : ∀ s, deriv α s ≠ 0) :
    rotationIndex hT α hα hper hreg =
      (periodicToCircle hT
        (normalizePlanarCircleMap (planarUnitNormal α)
          (continuous_planarUnitNormal hα hreg) (planarUnitNormal_ne_zero hreg))
        (normalizePlanarCircleMap _ _ _).continuous
        (periodic_normalizePlanarCircleMap _ _
          (periodic_planarUnitNormal hα hper))).circleDegree := by
  rw [rotationIndex_eq_unitTangent_degree]
  let uT := periodicToCircle hT
    (normalizePlanarCircleMap (planarUnitTangent α)
      (continuous_planarUnitTangent hα hreg) (planarUnitTangent_ne_zero hreg))
    (normalizePlanarCircleMap _ _ _).continuous
    (periodic_normalizePlanarCircleMap _ _ (periodic_planarUnitTangent hα hper))
  let uN := periodicToCircle hT
    (normalizePlanarCircleMap (planarUnitNormal α)
      (continuous_planarUnitNormal hα hreg) (planarUnitNormal_ne_zero hreg))
    (normalizePlanarCircleMap _ _ _).continuous
    (periodic_normalizePlanarCircleMap _ _ (periodic_planarUnitNormal hα hper))
  have hmul : uN = ContinuousMap.const Circle (Circle.exp (π / 2)) * uT := by
    ext z
    obtain ⟨s, rfl⟩ := circleParam_surjective hT z
    rw [ContinuousMap.mul_apply, ContinuousMap.const_apply, Circle.coe_mul,
      Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      zero_add, one_mul, periodicToCircle_circleParam, periodicToCircle_circleParam,
      coe_normalizePlanarCircleMap_apply, coe_normalizePlanarCircleMap_apply,
      norm_planarUnitNormal (hreg s), norm_planarUnitTangent (hreg s), inv_one, one_smul, one_smul,
      planarUnitNormal_def, euclideanFin2EquivComplex_rot90]
  change uT.circleDegree = uN.circleDegree
  rw [hmul, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const, zero_add]

/-- Concrete witness: the counterclockwise circle `s ↦ c + R • (cos s, sin s)` (`0 < R`) has
period `2π`, positive constant curvature `R⁻¹`, rotation index `1`, and winding index `1` around
`c`. -/
def circleCurve (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c + WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]

theorem contDiff_circleCurve (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (circleCurve c R) := by
  have hfun : circleCurve c R = fun s ↦
      c + (R * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (R * Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [circleCurve, EuclideanSpace.basisFun_apply, add_assoc]
  rw [hfun]
  exact ((contDiff_const.add ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const)).add
    ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const))

theorem periodic_circleCurve (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Function.Periodic (circleCurve c R) (2 * π) := fun s ↦ by
  ext i; fin_cases i <;> simp [circleCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem deriv_circleCurve (c : EuclideanSpace ℝ (Fin 2)) (R s : ℝ) :
    deriv (circleCurve c R) s = WithLp.toLp 2 ![-(R * Real.sin s), R * Real.cos s] := by
  have hfun : circleCurve c R = fun t ↦
      c + (R * Real.cos t) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (R * Real.sin t) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext t i; fin_cases i <;> simp [circleCurve, EuclideanSpace.basisFun_apply, add_assoc]
  rw [hfun]
  have hd : HasDerivAt (fun t ↦
      c + (R * Real.cos t) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (R * Real.sin t) • EuclideanSpace.basisFun (Fin 2) ℝ 1)
      ((R * -Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (R * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 1) s :=
    ((((Real.hasDerivAt_cos s).const_mul R).smul_const
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).const_add c).add
      (((Real.hasDerivAt_sin s).const_mul R).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  rw [hd.deriv]
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem norm_deriv_circleCurve (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    ‖deriv (circleCurve c R) s‖ = R := by
  rw [deriv_circleCurve, ← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq s

theorem rotationIndex_circleCurve (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    rotationIndex Real.two_pi_pos (circleCurve c R)
      (contDiff_circleCurve c R 1) (periodic_circleCurve c R)
      (fun s ↦ norm_ne_zero_iff.1 (by rw [norm_deriv_circleCurve c hR s]; exact hR.ne')) = 1 := by
  rw [rotationIndex_eq_unitTangent_degree]
  have hsub :
      periodicToCircle Real.two_pi_pos
        (normalizePlanarCircleMap (planarUnitTangent (circleCurve c R))
          (continuous_planarUnitTangent (contDiff_circleCurve c R 1)
            (fun s ↦ norm_ne_zero_iff.1 (by rw [norm_deriv_circleCurve c hR s]; exact hR.ne')))
          (planarUnitTangent_ne_zero
            (fun s ↦ norm_ne_zero_iff.1 (by rw [norm_deriv_circleCurve c hR s]; exact hR.ne'))))
        (normalizePlanarCircleMap _ _ _).continuous
        (periodic_normalizePlanarCircleMap _ _
          (periodic_planarUnitTangent (contDiff_circleCurve c R 1) (periodic_circleCurve c R))) =
        ContinuousMap.const Circle (Circle.exp (π / 2)) * Circle.zpowContinuousMap 1 := by
    refine ContinuousMap.ext fun z ↦ Circle.ext ?_
    obtain ⟨s, rfl⟩ := circleParam_surjective Real.two_pi_pos z
    rw [ContinuousMap.mul_apply, ContinuousMap.const_apply, Circle.coe_mul,
      Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      zero_add, one_mul, periodicToCircle_circleParam, coe_normalizePlanarCircleMap_apply,
      norm_planarUnitTangent
        (norm_ne_zero_iff.1 (by rw [norm_deriv_circleCurve c hR s]; exact hR.ne')),
      inv_one, one_smul, planarUnitTangent_def, norm_deriv_circleCurve c hR s, deriv_circleCurve,
      Circle.zpowContinuousMap_apply, zpow_one, circleParam,
      show 2 * π * s / (2 * π) = s by field_simp [(by positivity : (2 * π : ℝ) ≠ 0)],
      Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      map_smul, euclideanFin2EquivComplex_toLp, Complex.real_smul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    field_simp [hR.ne']
  rw [hsub, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
    ContinuousMap.circleDegree_zpowContinuousMap, zero_add]

theorem windingIndex_circleCurve_center (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    windingIndex Real.two_pi_pos (circleCurve c R)
      ((contDiff_circleCurve c R 1).continuous) (periodic_circleCurve c R) c
      (fun s h ↦ by
        have hd : ‖circleCurve c R s - c‖ = R := by
          rw [show circleCurve c R s - c = WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s] by
            simp [circleCurve]]
          rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two]
          linear_combination R ^ 2 * Real.sin_sq_add_cos_sq s
        rw [h, sub_self, norm_zero] at hd
        exact hR.ne hd) = 1 := by
  rw [windingIndex_def]
  have hp : ∀ s, circleCurve c R s ≠ c := fun s h ↦ by
    have hd : ‖circleCurve c R s - c‖ = R := by
      rw [show circleCurve c R s - c = WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s] by
        simp [circleCurve]]
      rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq s
    rw [h, sub_self, norm_zero] at hd
    exact hR.ne hd
  have hsub :
      periodicToCircle Real.two_pi_pos
        (normalizePlanarCircleMap (fun s ↦ circleCurve c R s - c)
          ((contDiff_circleCurve c R 1).continuous.sub continuous_const)
          fun s ↦ sub_ne_zero.2 (hp s))
        (normalizePlanarCircleMap _ _ _).continuous
        (periodic_normalizePlanarCircleMap _ _ fun s ↦ by
          simp [periodic_circleCurve c R s]) =
        Circle.zpowContinuousMap 1 := by
    refine ContinuousMap.ext fun z ↦ Circle.ext ?_
    obtain ⟨s, rfl⟩ := circleParam_surjective Real.two_pi_pos z
    rw [periodicToCircle_circleParam, coe_normalizePlanarCircleMap_apply,
      Circle.zpowContinuousMap_apply, zpow_one, circleParam,
      show 2 * π * s / (2 * π) = s by field_simp [(by positivity : (2 * π : ℝ) ≠ 0)],
      Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnorm : ‖circleCurve c R s - c‖ = R := by
      rw [show circleCurve c R s - c = WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s] by
        simp [circleCurve]]
      rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq s
    rw [hnorm, show circleCurve c R s - c = WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s] by
      simp [circleCurve], euclideanFin2EquivComplex_toLp, Complex.real_smul]
    push_cast
    field_simp [hR.ne']
  rw [hsub, ContinuousMap.circleDegree_zpowContinuousMap]

/-- Integral curvature formula:
`2 * π * r^α = ∫ t in 0..T, ‖deriv α t‖ * planarSignedCurvature α t`. -/
theorem rotationIndex_eq_integral_curvature {T : ℝ} (hT : 0 < T)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α T)
    (hreg : ∀ s, deriv α s ≠ 0) :
    2 * π * (rotationIndex hT α (hα.of_le (by norm_num)) hper hreg : ℝ) =
      ∫ t in (0 : ℝ)..T, ‖deriv α t‖ * planarSignedCurvature α t := by
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by norm_num)
  have hd_cont : Continuous (deriv α) := hα1.continuous_deriv le_rfl
  have hd2_cont : Continuous (deriv (deriv α)) :=
    (contDiff_deriv_of_contDiff_two hα).continuous_deriv le_rfl
  have hk_cont : Continuous fun t ↦ ‖deriv α t‖ * planarSignedCurvature α t := by
    have hnorm : Continuous fun t ↦ ‖deriv α t‖ := hd_cont.norm
    have hcross : Continuous fun t ↦ planarCross (deriv α t) (deriv (deriv α) t) := by
      simp only [planarCross_def]
      exact (((PiLp.continuous_apply 2 _ 0).comp hd_cont).mul
          ((PiLp.continuous_apply 2 _ 1).comp hd2_cont)).sub
        (((PiLp.continuous_apply 2 _ 1).comp hd_cont).mul
          ((PiLp.continuous_apply 2 _ 0).comp hd2_cont))
    have hκ_eq : planarSignedCurvature α =
        fun t ↦ planarCross (deriv α t) (deriv (deriv α) t) / ‖deriv α t‖ ^ 3 :=
      funext (planarSignedCurvature_def α)
    have hκ : Continuous (planarSignedCurvature α) := by
      rw [hκ_eq]
      exact hcross.div ((hd_cont.norm.pow 3)) fun t ↦ pow_ne_zero 3 (norm_ne_zero_iff.2 (hreg t))
    exact hnorm.mul hκ
  let uT := periodicToCircle hT
    (normalizePlanarCircleMap (planarUnitTangent α)
      (continuous_planarUnitTangent hα1 hreg) (planarUnitTangent_ne_zero hreg))
    (normalizePlanarCircleMap _ _ _).continuous
    (periodic_normalizePlanarCircleMap _ _ (periodic_planarUnitTangent hα1 hper))
  obtain ⟨F, hF⟩ := uT.exists_isCircleLift
  let φ : ℝ → ℝ := fun t ↦ F (2 * π * t / T)
  have hφ_cont : Continuous φ :=
    hF.continuous.comp ((continuous_const.mul continuous_id).div_const T)
  have hφ_exp (t : ℝ) : Circle.exp (φ t) =
      normalizePlanarCircleMap (planarUnitTangent α)
        (continuous_planarUnitTangent hα1 hreg) (planarUnitTangent_ne_zero hreg) t := by
    dsimp [φ]
    rw [hF.exp_eq]
    change uT (circleParam T t) = _
    rw [periodicToCircle_circleParam]
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have hφ_diff : φ T - φ 0 = 2 * π * (uT.circleDegree : ℝ) := by
    have hTarg : 2 * π * T / T = 2 * π := by field_simp [hT.ne']
    have h0arg : 2 * π * 0 / T = 0 := by ring
    have hF0 := hF.add_two_pi 0
    rw [zero_add] at hF0
    dsimp [φ]
    rw [hTarg, h0arg]
    linarith
  let θtilde : ℝ → ℝ := fun t ↦ φ 0 + ∫ u in (0 : ℝ)..t, ‖deriv α u‖ * planarSignedCurvature α u
  have hθ_deriv (t : ℝ) :
      HasDerivAt θtilde (‖deriv α t‖ * planarSignedCurvature α t) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hk_cont.intervalIntegrable 0 t) (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt
    exact hi.const_add (φ 0)
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-((θtilde t : ℂ) * Complex.I)) * euclideanFin2EquivComplex (planarUnitTangent α t)
  have hg_deriv (t : ℝ) : HasDerivAt g 0 t := by
    have h1 : HasDerivAt (fun s ↦ Complex.exp (-((θtilde s : ℂ) * Complex.I)))
        (Complex.exp (-((θtilde t : ℂ) * Complex.I)) *
          (-((‖deriv α t‖ * planarSignedCurvature α t : ℝ) : ℂ) * Complex.I)) t := by
      have ha : HasDerivAt (fun s ↦ -((θtilde s : ℂ) * Complex.I))
          (-(((‖deriv α t‖ * planarSignedCurvature α t : ℝ) : ℂ) * Complex.I)) t :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hθ_deriv t)).mul_const Complex.I).neg
      simpa [mul_neg, neg_mul] using ha.cexp
    have h2 : HasDerivAt (fun s ↦ euclideanFin2EquivComplex (planarUnitTangent α s))
        (((‖deriv α t‖ * planarSignedCurvature α t : ℝ) : ℂ) *
          (Complex.I * euclideanFin2EquivComplex (planarUnitTangent α t))) t := by
      have hTan := hasDerivAt_planarUnitTangent hα.contDiffAt (hreg t)
      have h2' := euclideanFin2EquivComplex.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hTan
      have hfun : (⇑euclideanFin2EquivComplex.toContinuousLinearMap ∘ planarUnitTangent α) =
          fun s ↦ euclideanFin2EquivComplex (planarUnitTangent α s) := funext fun _ ↦ rfl
      rw [hfun] at h2'
      refine h2'.congr_deriv ?_
      change euclideanFin2EquivComplex
          ((‖deriv α t‖ * planarSignedCurvature α t) • planarUnitNormal α t) =
        ((‖deriv α t‖ * planarSignedCurvature α t : ℝ) : ℂ) *
          (Complex.I * euclideanFin2EquivComplex (planarUnitTangent α t))
      rw [map_smul, planarUnitNormal_def, euclideanFin2EquivComplex_rot90, Complex.real_smul]
    convert h1.mul h2 using 1
    ring
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
  have hg_const : ∀ t, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero hg_diff (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 1 := by
    have hT0 : euclideanFin2EquivComplex (planarUnitTangent α 0) =
        Complex.exp ((φ 0 : ℂ) * Complex.I) := by
      have he := congrArg (fun z : Circle ↦ (z : ℂ)) (hφ_exp 0)
      rw [Circle.coe_exp, coe_normalizePlanarCircleMap_apply,
        norm_planarUnitTangent (hreg 0), inv_one, one_smul] at he
      exact he.symm
    dsimp [g, θtilde]
    rw [intervalIntegral.integral_same, add_zero, hT0, ← Complex.exp_add]
    simp
  have hexp_eq (t : ℝ) : Circle.exp (θtilde t) = Circle.exp (φ t) := by
    have hgt := (hg_const t).trans hg0
    have hT_eq : euclideanFin2EquivComplex (planarUnitTangent α t) =
        Complex.exp ((θtilde t : ℂ) * Complex.I) := by
      have hmul := congrArg (Complex.exp ((θtilde t : ℂ) * Complex.I) * ·) hgt
      dsimp [g] at hmul
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
        mul_one] at hmul
      exact hmul
    apply Circle.ext
    have he := congrArg (fun z : Circle ↦ (z : ℂ)) (hφ_exp t)
    rw [Circle.coe_exp, coe_normalizePlanarCircleMap_apply, norm_planarUnitTangent (hreg t),
      inv_one, one_smul, hT_eq] at he
    change (Circle.exp (θtilde t) : ℂ) = (Circle.exp (φ t) : ℂ)
    rw [Circle.coe_exp, Circle.coe_exp]
    exact he.symm
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
    (continuous_iff_continuousAt.2 fun t ↦ (hθ_deriv t).continuousAt) hφ_cont hexp_eq
  have hm0 : (m : ℝ) * (2 * π) = 0 := by
    have h0 := hm 0
    dsimp [θtilde] at h0
    simp only [intervalIntegral.integral_same, add_zero] at h0
    linarith
  have hTm := hm T
  rw [hm0, add_zero] at hTm
  have hdeg : rotationIndex hT α hα1 hper hreg = uT.circleDegree :=
    rotationIndex_eq_unitTangent_degree hT α hα1 hper hreg
  rw [hdeg, ← hφ_diff, ← hTm]
  dsimp [θtilde]
  ring

/-- Every `T`-periodic (`0 < T`) `C^n` (`1 ≤ n`) regular planar curve admits a `C^n` positive
unit-speed reparametrization `α ∘ τ` of period `L > 0`. -/
theorem exists_unitSpeed_reparam {T : ℝ} (hT : 0 < T)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : 1 ≤ n)
    (hα : ContDiff ℝ n α) (hper : Function.Periodic α T)
    (hreg : ∀ t, deriv α t ≠ 0) :
    ∃ L > 0, ∃ τ : ℝ → ℝ, ContDiff ℝ n τ ∧ StrictMono τ ∧
      (∀ s, τ (s + L) = τ s + T) ∧
      (∀ s, 0 < deriv τ s) ∧
      ContDiff ℝ n (α ∘ τ) ∧ Function.Periodic (α ∘ τ) L ∧
      (∀ s, ‖deriv (α ∘ τ) s‖ = 1) := by
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by exact_mod_cast hn)
  have hd_cont : Continuous (deriv α) := hα1.continuous_deriv le_rfl
  let spd : ℝ → ℝ := fun t ↦ ‖deriv α t‖
  have hspd_cont : Continuous spd := hd_cont.norm
  have hspd_pos : ∀ t, 0 < spd t := fun t ↦ norm_pos_iff.2 (hreg t)
  have hspd_per : Function.Periodic spd T := fun t ↦ by
    dsimp [spd]
    rw [periodic_deriv (hα1.differentiable one_ne_zero) hper t]
  have hspd_cd : ContDiff ℝ (n - 1 : ℕ) spd := by
    have hn_eq : (n : WithTop ℕ∞) = ((n - 1 : ℕ) : WithTop ℕ∞) + 1 := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      exact_mod_cast this
    have hd_cd : ContDiff ℝ (n - 1 : ℕ) (deriv α) := by
      rw [hn_eq] at hα
      exact hα.deriv'
    exact contDiff_iff_contDiffAt.2 fun t ↦ (contDiffAt_norm ℝ (hreg t)).comp t hd_cd.contDiffAt
  let S : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, spd u
  have hS_deriv (t : ℝ) : HasDerivAt S (spd t) t :=
    intervalIntegral.integral_hasDerivAt_right (hspd_cont.intervalIntegrable 0 t)
      (hspd_cont.stronglyMeasurableAtFilter _ _) hspd_cont.continuousAt
  have hS_cd : ContDiff ℝ n S := by
    have hn_eq : (n : WithTop ℕ∞) = ((n - 1 : ℕ) : WithTop ℕ∞) + 1 := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      exact_mod_cast this
    rw [hn_eq, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hS_deriv t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have hdS : deriv S = spd := funext fun t ↦ (hS_deriv t).deriv
    rw [hdS]
    exact hspd_cd
  have hS_strict : StrictMono S :=
    strictMono_of_deriv_pos fun t ↦ by rw [(hS_deriv t).deriv]; exact hspd_pos t
  let L : ℝ := S T
  have hL_pos : 0 < L := by
    simpa [L, S] using intervalIntegral.intervalIntegral_pos_of_pos
      (hspd_cont.intervalIntegrable 0 T) hspd_pos hT
  have hS_per (t : ℝ) : S (t + T) = S t + L := by
    simpa [S, L] using hspd_per.intervalIntegral_add_eq_add 0 t
      fun a b ↦ hspd_cont.intervalIntegrable a b
  have hbij : Function.Bijective S :=
    ⟨hS_strict.injective, hS_cd.continuous.surjective
      (hspd_per.tendsto_atTop_intervalIntegral_of_pos' (hspd_cont.intervalIntegrable 0 T)
        hspd_pos hT)
      (hspd_per.tendsto_atBot_intervalIntegral_of_pos' (hspd_cont.intervalIntegrable 0 T)
        hspd_pos hT)⟩
  let τ : ℝ → ℝ := Function.invFun S
  have hSτ (s : ℝ) : S (τ s) = s := Function.invFun_eq (hbij.2 s)
  have hτS (t : ℝ) : τ (S t) = t := Function.leftInverse_invFun hS_strict.injective t
  have hτ_strict : StrictMono τ := fun a b hab ↦ by
    by_contra hle
    exact absurd (hS_strict.monotone (not_lt.1 hle)) (by rw [hSτ a, hSτ b]; exact not_le_of_gt hab)
  have hτ_per (s : ℝ) : τ (s + L) = τ s + T := by
    apply hS_strict.injective
    rw [hSτ, hS_per, hSτ]
  have hτ_loc (s : ℝ) : ContDiffAt ℝ n τ s ∧ HasDerivAt τ (spd (τ s))⁻¹ s := by
    let t := τ s
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun x ↦ spd t * x
        invFun := fun x ↦ (spd t)⁻¹ * x
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun c x ↦ by simp; ring
        left_inv := fun x ↦ by simp [inv_mul_cancel_left₀ (hspd_pos t).ne']
        right_inv := fun x ↦ by simp [mul_inv_cancel_left₀ (hspd_pos t).ne']
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hSf : HasFDerivAt S (e : ℝ →L[ℝ] ℝ) t := by
      convert (hS_deriv t).hasFDerivAt using 1
      apply ContinuousLinearMap.ext
      intro x
      simp [e, mul_comm]
    have hS_at : ContDiffAt ℝ n S t := hS_cd.contDiffAt
    have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp hn).ne'
    have hstrict := hS_at.hasStrictFDerivAt hSf hn0
    let locInv := hstrict.localInverse S e t
    have hev : τ =ᶠ[𝓝 s] locInv := by
      have hst : S t = s := hSτ s
      have hri := hst ▸ hstrict.eventually_right_inverse
      filter_upwards [hri] with v hv
      calc τ v = τ (S (locInv v)) := by rw [hv]
        _ = locInv v := hτS (locInv v)
    have hcd_loc : ContDiffAt ℝ n locInv s := (hSτ s) ▸ hS_at.to_localInverse hSf hn0
    have hfd_loc : HasFDerivAt locInv (e.symm : ℝ →L[ℝ] ℝ) s :=
      (hSτ s) ▸ hstrict.to_localInverse.hasFDerivAt
    have hd_loc : HasDerivAt locInv (spd t)⁻¹ s := by
      convert hfd_loc.hasDerivAt using 1
      exact (mul_one _).symm
    exact ⟨hcd_loc.congr_of_eventuallyEq hev, hd_loc.congr_of_eventuallyEq hev⟩
  have hτ_cd : ContDiff ℝ n τ := contDiff_iff_contDiffAt.2 fun s ↦ (hτ_loc s).1
  have hτ_deriv_pos (s : ℝ) : 0 < deriv τ s := by
    rw [(hτ_loc s).2.deriv]
    exact inv_pos.2 (hspd_pos (τ s))
  have hcomp_per : Function.Periodic (α ∘ τ) L := fun s ↦ by
    simp only [Function.comp_apply, hτ_per s, hper (τ s)]
  have hunit (s : ℝ) : ‖deriv (α ∘ τ) s‖ = 1 := by
    have hαd : HasDerivAt α (deriv α (τ s)) (τ s) :=
      (hα1.differentiable one_ne_zero (τ s)).hasDerivAt
    have hcomp := hαd.scomp s (hτ_loc s).2
    rw [hcomp.deriv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hspd_pos (τ s)).le)]
    exact inv_mul_cancel₀ (hspd_pos (τ s)).ne'
  exact ⟨L, hL_pos, τ, hτ_cd, hτ_strict, hτ_per, hτ_deriv_pos, hα.comp hτ_cd, hcomp_per, hunit⟩

end WindingAndRotation

/-! ### Section 3: Relative Circle Degree and GL⁺(2, ℝ) Bundle Invariance -/

section RelativeCircleDegree

/-- Relative mapping degree `deg(u, v) = deg(u / v)` measuring total counterclockwise turns of `u`
with respect to `v` around `Circle`. -/
def relCircleDegree (u v : C(Circle, Circle)) : ℤ :=
  (u / v).circleDegree

theorem relCircleDegree_def (u v : C(Circle, Circle)) :
    relCircleDegree u v = (u / v).circleDegree := by rfl

/-- Composition / additivity of relative circle degree (`deg(u, v) = deg(u, w) + deg(w, v)`). -/
theorem relCircleDegree_eq_add (u v w : C(Circle, Circle)) :
    relCircleDegree u v = relCircleDegree u w + relCircleDegree w v := by
  simp only [relCircleDegree_def, ContinuousMap.circleDegree_div]
  ring

@[simp]
theorem relCircleDegree_refl (u : C(Circle, Circle)) : relCircleDegree u u = 0 := by
  simp [relCircleDegree_def]

theorem relCircleDegree_neg (u v : C(Circle, Circle)) :
    relCircleDegree u v = -relCircleDegree v u := by
  simp [relCircleDegree_def]

/-- Pushing a pair of unit tangent fields `(u, v)` on `Circle` forward by any continuous family of
positively oriented bases `(c₁ z, c₂ z)` (`0 < planarCross (c₁ z) (c₂ z)`) preserves relative
circle degree. -/
theorem relCircleDegree_frame_invariant (u v : C(Circle, Circle))
    (c₁ c₂ : Circle → EuclideanSpace ℝ (Fin 2)) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hpos : ∀ z, 0 < planarCross (c₁ z) (c₂ z))
    (u' v' : C(Circle, Circle))
    (hu' : ∀ z, (u' z : ℂ) = (‖((euclideanFin2EquivComplex.symm (u z : ℂ) 0) • c₁ z +
        (euclideanFin2EquivComplex.symm (u z : ℂ) 1) • c₂ z)‖⁻¹ : ℝ) •
      euclideanFin2EquivComplex ((euclideanFin2EquivComplex.symm (u z : ℂ) 0) • c₁ z +
        (euclideanFin2EquivComplex.symm (u z : ℂ) 1) • c₂ z))
    (hv' : ∀ z, (v' z : ℂ) = (‖((euclideanFin2EquivComplex.symm (v z : ℂ) 0) • c₁ z +
        (euclideanFin2EquivComplex.symm (v z : ℂ) 1) • c₂ z)‖⁻¹ : ℝ) •
      euclideanFin2EquivComplex ((euclideanFin2EquivComplex.symm (v z : ℂ) 0) • c₁ z +
        (euclideanFin2EquivComplex.symm (v z : ℂ) 1) • c₂ z)) :
    relCircleDegree u' v' = relCircleDegree u v := by
  let M (t : unitInterval) (z w : Circle) : EuclideanSpace ℝ (Fin 2) :=
    (w : ℂ).re • c₁ z + (w : ℂ).im • (((1 - (t : ℝ)) • c₂ z) + (t : ℝ) • rot90 (c₁ z))
  have hcross_pos (t : unitInterval) (z : Circle) :
      0 < planarCross (c₁ z) (((1 - (t : ℝ)) • c₂ z) + (t : ℝ) • rot90 (c₁ z)) := by
    rw [planarCross_add_right, planarCross_smul_right, planarCross_smul_right,
      planarCross_self_rot90]
    have hc1_ne : c₁ z ≠ 0 := fun h0 ↦ by
      have hp := hpos z
      rw [h0, planarCross_zero_left] at hp
      exact lt_irrefl _ hp
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have hnorm_pos : 0 < ‖c₁ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hc1_ne)
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · rw [← h0, sub_zero, one_mul, zero_mul, add_zero]
      exact hpos z
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 (hpos z).le) (mul_pos h0 hnorm_pos)
  have hM_ne (t : unitInterval) (z w : Circle) : M t z w ≠ 0 := fun h0 ↦ by
    let e2 := ((1 - (t : ℝ)) • c₂ z) + (t : ℝ) • rot90 (c₁ z)
    have h1 := congrArg (fun v ↦ planarCross (c₁ z) v) h0
    rw [planarCross_zero_right, planarCross_add_right, planarCross_smul_right,
      planarCross_smul_right, planarCross_self, mul_zero, zero_add] at h1
    have hw_im : (w : ℂ).im = 0 := (mul_eq_zero.1 h1).resolve_right (hcross_pos t z).ne'
    have h2 := congrArg (fun v ↦ planarCross v e2) h0
    rw [planarCross_zero_left, planarCross_add_left, planarCross_smul_left,
      planarCross_smul_left, planarCross_self, mul_zero, add_zero] at h2
    have hw_re : (w : ℂ).re = 0 := (mul_eq_zero.1 h2).resolve_right (hcross_pos t z).ne'
    have hw0 : (w : ℂ) = 0 := Complex.ext hw_re hw_im
    exact Circle.coe_ne_zero w hw0
  have hM_cont (f : C(Circle, Circle)) : Continuous fun q : unitInterval × Circle ↦
      euclideanFin2EquivComplex (M q.1 q.2 (f q.2)) := by
    refine euclideanFin2EquivComplex.continuous.comp ?_
    have hre : Continuous fun q : unitInterval × Circle ↦ (f q.2 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    have him : Continuous fun q : unitInterval × Circle ↦ (f q.2 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    have hc1' : Continuous fun q : unitInterval × Circle ↦ c₁ q.2 := hc₁.comp continuous_snd
    have hc2' : Continuous fun q : unitInterval × Circle ↦ c₂ q.2 := hc₂.comp continuous_snd
    have hrot : Continuous fun q : unitInterval × Circle ↦ rot90 (c₁ q.2) :=
      (rot90CLM.continuous.comp hc1').congr fun q ↦ by simp [rot90CLM_apply]
    exact (hre.smul hc1').add
      (him.smul (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hc2').add
        ((continuous_subtype_val.comp continuous_fst).smul hrot)))
  let normF (f : C(Circle, Circle)) (q : unitInterval × Circle) : Circle :=
    unitCircleOfNeZero (euclideanFin2EquivComplex (M q.1 q.2 (f q.2)))
      fun h ↦ hM_ne q.1 q.2 (f q.2) (euclideanFin2EquivComplex.injective (by simpa using h))
  have hnormF_cont (f : C(Circle, Circle)) : Continuous (normF f) :=
    Continuous.subtype_mk
      (((continuous_norm.comp (hM_cont f)).inv₀ fun q ↦ norm_ne_zero_iff.2 fun h ↦
        hM_ne q.1 q.2 (f q.2) (euclideanFin2EquivComplex.injective (by simpa using h))).smul
        (hM_cont f)) _
  let H : ContinuousMap (unitInterval × Circle) Circle :=
    ⟨fun q ↦ normF u q / normF v q, (hnormF_cont u).div' (hnormF_cont v)⟩
  have hH0 (z : Circle) : H (0, z) = (u' / v') z := by
    apply Circle.ext
    rw [ContinuousMap.div_apply, Circle.coe_div]
    change (normF u (0, z) : ℂ) * (normF v (0, z) : ℂ)⁻¹ = (u' z : ℂ) * (v' z : ℂ)⁻¹
    have hnorm0 (f : C(Circle, Circle)) :
        (normF f (0, z) : ℂ) =
          (‖((euclideanFin2EquivComplex.symm (f z : ℂ) 0) • c₁ z +
            (euclideanFin2EquivComplex.symm (f z : ℂ) 1) • c₂ z)‖⁻¹ : ℝ) •
          euclideanFin2EquivComplex
            ((euclideanFin2EquivComplex.symm (f z : ℂ) 0) • c₁ z +
              (euclideanFin2EquivComplex.symm (f z : ℂ) 1) • c₂ z) := by
      dsimp only [normF]
      rw [coe_unitCircleOfNeZero, LinearIsometryEquiv.norm_map]
      simp only [M, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero,
        euclideanFin2EquivComplex_symm_apply_zero, euclideanFin2EquivComplex_symm_apply_one]
    rw [hnorm0 u, hnorm0 v, ← hu' z, ← hv' z]
  have hH1 (z : Circle) : H (1, z) = (u / v) z := by
    have hc1_ne : c₁ z ≠ 0 := fun h0 ↦ by
      have hp := hpos z
      rw [h0, planarCross_zero_left] at hp
      exact lt_irrefl _ hp
    let w1 : Circle := unitCircleOfNeZero (euclideanFin2EquivComplex (c₁ z))
      fun h ↦ hc1_ne (euclideanFin2EquivComplex.injective (by simpa using h))
    have hM1 (f : C(Circle, Circle)) :
        euclideanFin2EquivComplex (M 1 z (f z)) = (f z : ℂ) * euclideanFin2EquivComplex (c₁ z) := by
      have hre : (f z : ℂ) = ↑(f z : ℂ).re + ↑(f z : ℂ).im * Complex.I :=
        (Complex.re_add_im (f z : ℂ)).symm
      dsimp [M]
      rw [sub_self, zero_smul, zero_add, one_smul, map_add, map_smul, map_smul,
        euclideanFin2EquivComplex_rot90, Complex.real_smul, Complex.real_smul]
      conv_rhs => rw [hre]
      ring
    have hnorm1 (f : C(Circle, Circle)) : normF f (1, z) = f z * w1 := by
      apply Circle.ext
      rw [Circle.coe_mul]
      change (‖euclideanFin2EquivComplex (M 1 z (f z))‖⁻¹ : ℝ) •
          euclideanFin2EquivComplex (M 1 z (f z)) =
        (f z : ℂ) * ((‖euclideanFin2EquivComplex (c₁ z)‖⁻¹ : ℝ) • euclideanFin2EquivComplex (c₁ z))
      rw [hM1 f, norm_mul, Circle.norm_coe, one_mul, Complex.real_smul, Complex.real_smul]
      ring
    change normF u (1, z) / normF v (1, z) = u z / v z
    rw [hnorm1 u, hnorm1 v]
    simp
  exact ContinuousMap.circleDegree_eq_of_homotopic ⟨⟨H, hH0, hH1⟩⟩

/-- `GL⁺(2, ℝ)` bundle invariance of relative circle degree: pushing `(u, v)` forward along any
continuous family of orientation-preserving linear maps `A : Circle → (E2 →L[ℝ] E2)` preserves
`relCircleDegree`. -/
theorem relCircleDegree_glPos_invariant (u v : C(Circle, Circle))
    (A : Circle → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hA : Continuous A)
    (hpos : ∀ z, 0 < planarCross (A z (WithLp.toLp 2 ![1, 0])) (A z (WithLp.toLp 2 ![0, 1])))
    (u' v' : C(Circle, Circle))
    (hu' : ∀ z, (u' z : ℂ) = (‖A z (euclideanFin2EquivComplex.symm (u z : ℂ))‖⁻¹ : ℝ) •
      euclideanFin2EquivComplex (A z (euclideanFin2EquivComplex.symm (u z : ℂ))))
    (hv' : ∀ z, (v' z : ℂ) = (‖A z (euclideanFin2EquivComplex.symm (v z : ℂ))‖⁻¹ : ℝ) •
      euclideanFin2EquivComplex (A z (euclideanFin2EquivComplex.symm (v z : ℂ)))) :
    relCircleDegree u' v' = relCircleDegree u v := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hdecomp (z : Circle) (w : ℂ) :
      A z (euclideanFin2EquivComplex.symm w) =
        (euclideanFin2EquivComplex.symm w 0) • A z e₀ +
          (euclideanFin2EquivComplex.symm w 1) • A z e₁ := by
    have hv : euclideanFin2EquivComplex.symm w =
        (euclideanFin2EquivComplex.symm w 0) • e₀ + (euclideanFin2EquivComplex.symm w 1) • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
  refine relCircleDegree_frame_invariant u v (fun z ↦ A z e₀) (fun z ↦ A z e₁)
    (hA.clm_apply continuous_const) (hA.clm_apply continuous_const) hpos u' v'
    (fun z ↦ by rw [← hdecomp z (u z : ℂ)]; exact hu' z)
    (fun z ↦ by rw [← hdecomp z (v z : ℂ)]; exact hv' z)

end RelativeCircleDegree

end Papers.arxiv_2209_04279
