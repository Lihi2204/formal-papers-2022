module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# The Polyenergetic CT Geometry and Polar Measure Layer

This module formalizes in Lean with standard axioms the Euclidean CT geometry, smooth
non-self-intersecting source trajectories, active sinogram domain, and Hausdorff polar-coordinate
measure decomposition needed for the divergent X-ray transform in Section 2.1 of Georgios Papanikos
and Benedikt Wirth, *"A non-convex variational model for joint polyenergetic CT reconstruction,
sensor denoising and material decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.SpaceDim`, `Papers.arxiv_2206_02908.RaySpace`: ambient Euclidean
  space $\mathbb{R}^n$ and Euclidean product ray space $\mathbb{R}^n \times \mathbb{R}^n$.
* `Papers.arxiv_2206_02908.halfLine`: emanating X-ray half-line
  $L^+_{x,\theta} = \{x + s\theta : s \ge 0\}$.
* `Papers.arxiv_2206_02908.IsSmoothSourceCurve`,
  `Papers.arxiv_2206_02908.circularSourceCurve`: smooth finite-length non-self-intersecting
  source trajectories $\xi \subset \mathbb{R}^n$ and the canonical circular CT trajectory in
  $\mathbb{R}^2$.
* `Papers.arxiv_2206_02908.rayDomain`, `Papers.arxiv_2206_02908.domainMeasure`,
  `Papers.arxiv_2206_02908.rayMeasure`: active sinogram domain
  $\Sigma = \{(x,\theta) \in \xi \times \mathbb{S}^{n-1} :
  \mathcal{H}^1(L^+_{x,\theta}\cap\Omega)>0\}$
  equipped with $n$-dimensional Hausdorff measure $\mathcal{H}^n$, together with the product
  Hausdorff decomposition on $\xi \times \mathbb{S}^{n-1}$ and finiteness/positivity of
  `rayMeasure`.
* `Papers.arxiv_2206_02908.lintegral_rayMeasure_halfLine_eq`: Tonelli/Fubini polar-coordinate
  identity relating ray integrals over $\Sigma$ and source-curve integrals over $\Omega$.

## Source correspondence

* Section 2.1 ("The polyenergetic CT forward operator"):
  * Geometric setup (`halfLine`, `IsSmoothSourceCurve`, `circularSourceCurve`, `rayDomain`,
    `domainMeasure`, `rayMeasure`, `setLIntegral_prod_sphere_raySpace`,
    `lintegral_rayMeasure_halfLine_eq`, `rayMeasure_univ_pos`, `rayMeasure_univ_lt_top`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Module Set Filter Function
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2206_02908

/-! ### 1. Euclidean CT Geometry and Smooth Source Trajectories -/

/-- Ambient $n$-dimensional Euclidean space $\mathbb{R}^n$ for the imaged domain and X-ray
source trajectory. -/
abbrev SpaceDim (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Ambient $2n$-dimensional Euclidean product space $\mathbb{R}^n \times \mathbb{R}^n$ carrying
source positions and ray directions with the $\ell^2$ product metric. -/
abbrev RaySpace (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- The half-line $L^+_{x,\theta} = \{x + s\theta : s \in [0, \infty)\}$ emanating from source
position $x \in \mathbb{R}^n$ in direction $\theta \in \mathbb{R}^n$. -/
def halfLine {n : ℕ} (x θ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun s : ℝ ↦ x + s • θ) '' Set.Ici (0 : ℝ)

theorem halfLine_def {n : ℕ} (x θ : EuclideanSpace ℝ (Fin n)) :
    halfLine x θ = (fun s : ℝ ↦ x + s • θ) '' Set.Ici (0 : ℝ) := by
  rfl

@[simp, grind =]
theorem mem_halfLine_iff {n : ℕ} {x θ z : EuclideanSpace ℝ (Fin n)} :
    z ∈ halfLine x θ ↔ ∃ s : ℝ, 0 ≤ s ∧ x + s • θ = z :=
  Set.mem_image _ _ _

theorem mem_halfLine_self {n : ℕ} (x θ : EuclideanSpace ℝ (Fin n)) : x ∈ halfLine x θ :=
  ⟨0, le_rfl, by simp⟩

/-- A smooth source curve $\xi \subset \mathbb{R}^n$ of finite length without self-intersections:
the image of a compact interval $[a, b]$ ($a < b$) under a smooth immersion $\gamma$ that is
injective on the open interval $(a, b)$ (accommodating both compact arcs and simple closed curves
such as circular CT trajectories where $\gamma(a) = \gamma(b)$). -/
class IsSmoothSourceCurve {n : ℕ} (ξ : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  exists_param :
    ∃ (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
      a < b ∧ ContDiff ℝ ∞ γ ∧ (∀ t ∈ Set.Icc a b, deriv γ t ≠ 0) ∧
        Set.InjOn γ (Set.Ioo a b) ∧ ξ = γ '' Set.Icc a b

private lemma euclideanHausdorffMeasure_singleton_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} (hd : 0 < d) (x : X) :
    (μHE[d] : Measure X) {x} = 0 := by
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hd ({x} : Set X) with h | h
  · exact h
  · exfalso
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_zero,
      TauCeti.hausdorffMeasure_zero_eq_count, Measure.count_singleton] at h
    exact ENNReal.one_ne_top h

private lemma setLIntegral_union_null_right {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s t : Set α} (ht : μ t = 0) (f : α → ℝ≥0∞) :
    ∫⁻ x in s ∪ t, f x ∂μ = ∫⁻ x in s, f x ∂μ := by
  have hle1 : μ.restrict (s ∪ t) ≤ μ.restrict s + μ.restrict t := Measure.restrict_union_le s t
  have ht0 : μ.restrict t = 0 := Measure.restrict_eq_zero.mpr ht
  rw [ht0, add_zero] at hle1
  have hle2 : μ.restrict s ≤ μ.restrict (s ∪ t) :=
    Measure.restrict_mono Set.subset_union_left le_rfl
  rw [le_antisymm hle1 hle2]

private lemma injective_fderiv_of_deriv_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {t : ℝ} (hd : DifferentiableAt ℝ γ t) (h0 : deriv γ t ≠ 0) :
    Function.Injective (fderiv ℝ γ t) := by
  intro u v huv
  have h1 : fderiv ℝ γ t u = u • deriv γ t := by
    rw [hd.hasDerivAt.hasFDerivAt.fderiv]
    simp
  have h2 : fderiv ℝ γ t v = v • deriv γ t := by
    rw [hd.hasDerivAt.hasFDerivAt.fderiv]
    simp
  rw [h1, h2] at huv
  exact sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact huv)).resolve_right h0)

private lemma normDet_fderiv_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {t : ℝ} (hd : DifferentiableAt ℝ γ t) :
    (fderiv ℝ γ t).normDet = ‖deriv γ t‖ := by
  rw [LinearMap.normDet_eq_norm_apply_one, hd.hasDerivAt.hasFDerivAt.fderiv]
  simp

private lemma image_Icc_diff_Ioo_subset_pair {α : Type*} (γ : ℝ → α) {a b : ℝ} (hab : a ≤ b) :
    γ '' Set.Icc a b = γ '' Set.Ioo a b ∪ {γ a, γ b} := by
  have hIcc : Set.Icc a b = Set.Ioo a b ∪ {a, b} := by
    ext t
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hta, htb⟩
      rcases eq_or_lt_of_le hta with rfl | hta'
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le htb with rfl | htb'
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨hta', htb'⟩
    · rintro (⟨hta, htb⟩ | rfl | rfl)
      · exact ⟨hta.le, htb.le⟩
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hab, le_rfl⟩
  rw [hIcc, Set.image_union, Set.image_insert_eq, Set.image_singleton]

theorem IsSmoothSourceCurve.isCompact {n : ℕ} {ξ : Set (EuclideanSpace ℝ (Fin n))}
    [hξ : IsSmoothSourceCurve ξ] : IsCompact ξ := by
  obtain ⟨a, b, γ, _, hγ, _, _, rfl⟩ := hξ.exists_param
  exact isCompact_Icc.image hγ.continuous

theorem IsSmoothSourceCurve.isClosed {n : ℕ} {ξ : Set (EuclideanSpace ℝ (Fin n))}
    [IsSmoothSourceCurve ξ] : IsClosed ξ :=
  IsSmoothSourceCurve.isCompact.isClosed

theorem IsSmoothSourceCurve.measurableSet {n : ℕ} {ξ : Set (EuclideanSpace ℝ (Fin n))}
    [IsSmoothSourceCurve ξ] : MeasurableSet ξ :=
  IsSmoothSourceCurve.isClosed.measurableSet

theorem IsSmoothSourceCurve.nonempty {n : ℕ} {ξ : Set (EuclideanSpace ℝ (Fin n))}
    [hξ : IsSmoothSourceCurve ξ] : ξ.Nonempty := by
  obtain ⟨a, b, γ, hab, _, _, _, rfl⟩ := hξ.exists_param
  exact (Set.nonempty_Icc.mpr hab.le).image γ

theorem IsSmoothSourceCurve.measure_pos {n : ℕ} {ξ : Set (EuclideanSpace ℝ (Fin n))}
    [hξ : IsSmoothSourceCurve ξ] : 0 < μHE[1] ξ := by
  obtain ⟨a, b, γ, hab, hγ, hderiv, hinj, rfl⟩ := hξ.exists_param
  have hd : Differentiable ℝ γ := hγ.differentiable (by simp)
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    (s := Set.Ioo a b) measurableSet_Ioo (fun t _ ↦ hd t)
    (fun t ht ↦ injective_fderiv_of_deriv_ne_zero (hd t) (hderiv t (Set.Ioo_subset_Icc_self ht)))
    hinj
  rw [Module.finrank_self] at harea
  have hcont_d : Continuous (fun t ↦ ‖deriv γ t‖) :=
    continuous_norm.comp (hγ.continuous_deriv (by simp))
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
    hcont_d.continuousOn
  have hc_pos : 0 < ‖deriv γ t₀‖ := norm_pos_iff.mpr (hderiv t₀ ht₀)
  calc
    0 < ENNReal.ofReal ‖deriv γ t₀‖ * ENNReal.ofReal (b - a) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    _ = ∫⁻ _ in Set.Ioo a b, ENNReal.ofReal ‖deriv γ t₀‖ := by
      rw [setLIntegral_const, Real.volume_Ioo]
    _ ≤ ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (fderiv ℝ γ t).normDet := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      rw [normDet_fderiv_real (hd t)]
      exact ENNReal.ofReal_le_ofReal (hmin (Set.Ioo_subset_Icc_self ht))
    _ = μHE[1] (γ '' Set.Ioo a b) := harea
    _ ≤ μHE[1] (γ '' Set.Icc a b) :=
      measure_mono (Set.image_mono Set.Ioo_subset_Icc_self)

theorem IsSmoothSourceCurve.measure_lt_top {n : ℕ} {ξ : Set (EuclideanSpace ℝ (Fin n))}
    [hξ : IsSmoothSourceCurve ξ] : μHE[1] ξ < ⊤ := by
  obtain ⟨a, b, γ, hab, hγ, hderiv, hinj, rfl⟩ := hξ.exists_param
  have hd : Differentiable ℝ γ := hγ.differentiable (by simp)
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    (s := Set.Ioo a b) measurableSet_Ioo (fun t _ ↦ hd t)
    (fun t ht ↦ injective_fderiv_of_deriv_ne_zero (hd t) (hderiv t (Set.Ioo_subset_Icc_self ht)))
    hinj
  rw [Module.finrank_self] at harea
  have hpair : (μHE[1] : Measure (EuclideanSpace ℝ (Fin n))) {γ a, γ b} = 0 := by
    rw [Set.insert_eq, measure_union_null_iff]
    exact ⟨euclideanHausdorffMeasure_singleton_eq_zero one_pos _,
      euclideanHausdorffMeasure_singleton_eq_zero one_pos _⟩
  have hunion_eq : μHE[1] (γ '' Set.Icc a b) = μHE[1] (γ '' Set.Ioo a b) := by
    rw [image_Icc_diff_Ioo_subset_pair γ hab.le]
    exact le_antisymm
      ((measure_union_le _ _).trans (by rw [hpair, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [hunion_eq, ← harea]
  have hcont_d : Continuous (fun t ↦ ‖deriv γ t‖) :=
    continuous_norm.comp (hγ.continuous_deriv (by simp))
  obtain ⟨t₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le)
    hcont_d.continuousOn
  calc
    ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (fderiv ℝ γ t).normDet
      ≤ ∫⁻ _ in Set.Ioo a b, ENNReal.ofReal ‖deriv γ t₁‖ := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        rw [normDet_fderiv_real (hd t)]
        exact ENNReal.ofReal_le_ofReal (hmax (Set.Ioo_subset_Icc_self ht))
    _ = ENNReal.ofReal ‖deriv γ t₁‖ * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Ioo]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

instance isFiniteMeasure_restrict_sourceCurve {n : ℕ}
    (ξ : Set (EuclideanSpace ℝ (Fin n))) [IsSmoothSourceCurve ξ] :
    IsFiniteMeasure ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact IsSmoothSourceCurve.measure_lt_top⟩

/-- The canonical circular X-ray source trajectory of radius $R$ in $\mathbb{R}^2$, given by
$\{x \in \mathbb{R}^2 : \|x\| = R\}$. -/
def circularSourceCurve (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 R

theorem circularSourceCurve_def (R : ℝ) :
    circularSourceCurve R = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
  rfl

private def circleParam (R : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![R * Real.cos t, R * Real.sin t]

private lemma hasDerivAt_circleParam (R t : ℝ) :
    HasDerivAt (circleParam R) (WithLp.toLp 2 ![-(R * Real.sin t), R * Real.cos t]) t := by
  let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hc0 := ((Real.hasDerivAt_cos t).const_mul R).smul_const b₀
  have hc1 := ((Real.hasDerivAt_sin t).const_mul R).smul_const b₁
  refine (hc0.add hc1).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · ext i; fin_cases i <;> simp [circleParam, b₀, b₁]
  · ext i; fin_cases i <;> simp [b₀, b₁]

private lemma norm_circleParam (R : ℝ) (hR : 0 ≤ R) (t : ℝ) : ‖circleParam R t‖ = R := by
  have hsq : ‖circleParam R t‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [circleParam, WithLp.ofLp_toLp, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    calc
      (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2
        = R ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) hR).mp hsq

/-- A circle of positive radius $R > 0$ in $\mathbb{R}^2$ is a smooth source curve of finite
length without self-intersections. -/
theorem isSmoothSourceCurve_circularSourceCurve {R : ℝ} (hR : 0 < R) :
    IsSmoothSourceCurve (circularSourceCurve R) where
  exists_param := by
    refine ⟨0, 2 * Real.pi, circleParam R, Real.two_pi_pos, ?_, ?_, ?_, ?_⟩
    · refine ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv :
        (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).contDiff.comp ?_
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.mul Real.contDiff_sin
    · intro t _ h0
      have hd := (hasDerivAt_circleParam R t).deriv
      rw [hd] at h0
      have h0' := congrArg WithLp.ofLp h0
      have hc : R * Real.cos t = 0 := by simpa using congrFun h0' 1
      have hs : -(R * Real.sin t) = 0 := by simpa using congrFun h0' 0
      have hcos : Real.cos t = 0 := (mul_eq_zero.mp hc).resolve_left hR.ne'
      have hsin : Real.sin t = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hs)).resolve_left hR.ne'
      have h1 := Real.cos_sq_add_sin_sq t
      simp [hcos, hsin] at h1
    · intro t₁ ht₁ t₂ ht₂ h12
      have h12' := congrArg WithLp.ofLp h12
      have hcos : Real.cos t₁ = Real.cos t₂ :=
        mul_left_cancel₀ hR.ne' (by simpa [circleParam] using congrFun h12' 0)
      have hsin : Real.sin t₁ = Real.sin t₂ :=
        mul_left_cancel₀ hR.ne' (by simpa [circleParam] using congrFun h12' 1)
      have hexp : Complex.exp (↑t₁ * Complex.I) = Complex.exp (↑t₂ * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have him : t₁ = t₂ + k * (2 * Real.pi) := by
        have h := congrArg Complex.im hk
        simpa [mul_assoc] using h
      have hk0 : k = 0 := by
        have hlt1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht₁.2, ht₂.1]
        have hgt1 : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
          linarith [ht₁.1, ht₂.2]
        have hk_lt : (k : ℝ) < 1 := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp hlt1
        have hk_gt : (-1 : ℝ) < k := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp hgt1
        exact_mod_cast (by omega : (-1 : ℤ) < k ∧ k < 1 → k = 0)
          ⟨by exact_mod_cast hk_gt, by exact_mod_cast hk_lt⟩
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
      exact him
    · ext z
      constructor
      · intro hz
        have hnorm : ‖z‖ = R := by simpa [circularSourceCurve] using hz
        let w : ℂ := ⟨z.ofLp 0, z.ofLp 1⟩
        have hw_norm : ‖w‖ = R := by
          have hsq0 : 0 ≤ z.ofLp 0 * z.ofLp 0 + z.ofLp 1 * z.ofLp 1 :=
            add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
          rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_iff_eq_sq hsq0 hR.le, ← hnorm,
            EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, sq]
        have hw_ne : w ≠ 0 := fun h ↦ by
          rw [h, norm_zero] at hw_norm
          exact hR.ne hw_norm
        have hcos_w : R * Real.cos w.arg = z.ofLp 0 := by
          rw [Complex.cos_arg hw_ne, hw_norm]; exact mul_div_cancel₀ _ hR.ne'
        have hsin_w : R * Real.sin w.arg = z.ofLp 1 := by
          rw [Complex.sin_arg, hw_norm]; exact mul_div_cancel₀ _ hR.ne'
        by_cases harg : 0 ≤ w.arg
        · refine ⟨w.arg, ⟨harg, (Complex.arg_le_pi w).trans (by linarith [Real.pi_pos])⟩, ?_⟩
          ext i; fin_cases i <;> simp [circleParam, hcos_w, hsin_w]
        · push Not at harg
          refine ⟨w.arg + 2 * Real.pi,
            ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_⟩
          ext i
          fin_cases i <;>
            simp [circleParam, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos_w, hsin_w]
      · rintro ⟨t, _, rfl⟩
        simpa [circularSourceCurve] using norm_circleParam R hR.le t

/-- The circular source trajectory of radius $R$ is disjoint from the closure of the imaged disk
$B(0, r)$ whenever $0 < r < R$. -/
theorem disjoint_circularSourceCurve_closure_ball {r R : ℝ} (_hr : 0 < r) (hrR : r < R) :
    Disjoint (circularSourceCurve R) (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
  rw [Set.disjoint_left]
  intro z hz hzb
  have hzR : ‖z‖ = R := by simpa [circularSourceCurve] using hz
  have hzr : ‖z‖ ≤ r := by simpa using closure_ball_subset_closedBall hzb
  linarith

/-! ### 2. Active Sinogram Domain $\Sigma$ and Product Hausdorff Measure -/

/-- Active sinogram domain
$\Sigma = \{(x, \theta) \in \xi \times \mathbb{S}^{n-1} :
  \mathcal{H}^1(L^+_{x,\theta} \cap \Omega) > 0\}$. -/
def rayDomain {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) : Set (RaySpace n) :=
  { p | (WithLp.ofLp p).1 ∈ ξ ∧ (WithLp.ofLp p).2 ∈ Metric.sphere 0 1 ∧
      0 < μHE[1] (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n)))) }

theorem rayDomain_def {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) :
    rayDomain Ω ξ =
      { p | (WithLp.ofLp p).1 ∈ ξ ∧ (WithLp.ofLp p).2 ∈ Metric.sphere 0 1 ∧
          0 < μHE[1] (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n)))) } := by
  rfl

@[simp, grind =]
theorem mem_rayDomain_iff {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} {p : RaySpace n} :
    p ∈ rayDomain Ω ξ ↔
      (WithLp.ofLp p).1 ∈ ξ ∧ (WithLp.ofLp p).2 ∈ Metric.sphere 0 1 ∧
        0 < μHE[1] (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  Iff.rfl

/-- Lebesgue measure restricted to the open imaged domain $\Omega \subset \mathbb{R}^n$. -/
abbrev domainMeasure {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) :=
  MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))

/-- The $n$-dimensional Euclidean Hausdorff measure $\mathcal{H}^n$ restricted to the active
sinogram domain $\Sigma \subset \mathbb{R}^n \times \mathbb{R}^n$. -/
abbrev rayMeasure {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) : MeasureTheory.Measure (RaySpace n) :=
  (μHE[n] : MeasureTheory.Measure (RaySpace n)).restrict (rayDomain Ω ξ)

theorem isFiniteMeasure_domainMeasure {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    MeasureTheory.IsFiniteMeasure (domainMeasure Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩

theorem isometry_rayParam {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    Isometry (fun s : ℝ ↦ x + s • θ) := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hθ, mul_one]

theorem map_rayParam_restrict_Ici {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    (volume.restrict (Set.Ici (0 : ℝ))).map (fun s : ℝ ↦ x + s • θ) =
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (halfLine x θ) := by
  have hiso := isometry_rayParam x hθ
  have hemb := hiso.isClosedEmbedding.measurableEmbedding
  ext A hA
  rw [Measure.map_apply hemb.measurable hA, Measure.restrict_apply (hemb.measurable hA),
    Measure.restrict_apply hA, ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    Module.finrank_self, ← hiso.euclideanHausdorffMeasure_image, halfLine_def]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage]
  aesop

/-- Along a unit direction $\theta$, the $1$-dimensional Hausdorff measure of
$L^+_{x,\theta} \cap A$ coincides with the Lebesgue measure of $\{s \ge 0 : x + s\theta \in A\}$. -/
theorem euclideanHausdorffMeasure_halfLine_inter {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) (A : Set (EuclideanSpace ℝ (Fin n))) :
    μHE[1] (halfLine x θ ∩ A) = volume (Set.Ici (0 : ℝ) ∩ (fun s : ℝ ↦ x + s • θ) ⁻¹' A) := by
  have hiso := isometry_rayParam x hθ
  have himg : halfLine x θ ∩ A =
      (fun s : ℝ ↦ x + s • θ) '' (Set.Ici (0 : ℝ) ∩ (fun s : ℝ ↦ x + s • θ) ⁻¹' A) := by
    rw [halfLine_def, Set.image_inter_preimage]
  rw [himg, hiso.euclideanHausdorffMeasure_image,
    ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Module.finrank_self]

/-- For a unit direction $\theta$ and an open domain $\Omega$, the ray $L^+_{x,\theta}$ meets
$\Omega$ in positive $1$-dimensional Hausdorff measure if and only if $L^+_{x,\theta} \cap \Omega$
is nonempty. -/
theorem halfLine_inter_opens_measure_pos_iff {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    0 < μHE[1] (halfLine x θ ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))) ↔
      (halfLine x θ ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  rw [euclideanHausdorffMeasure_halfLine_inter x hθ]
  constructor
  · intro hpos
    obtain ⟨s, hs⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨x + s • θ, ⟨s, hs.1, rfl⟩, hs.2⟩
  · rintro ⟨z, ⟨s, hs0, rfl⟩, hzs⟩
    have hopen : IsOpen ((fun t : ℝ ↦ x + t • θ) ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      Ω.isOpen.preimage (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen s hzs
    have hsub : Set.Ioo s (s + ε) ⊆
        Set.Ici (0 : ℝ) ∩ (fun t : ℝ ↦ x + t • θ) ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      intro t ht
      refine ⟨hs0.trans ht.1.le, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    calc
      0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
      _ = volume (Set.Ioo s (s + ε)) := by rw [Real.volume_Ioo, add_sub_cancel_left]
      _ ≤ volume (Set.Ici (0 : ℝ) ∩
            (fun t : ℝ ↦ x + t • θ) ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
          measure_mono hsub

/-- When $\xi$ is a smooth source curve, the active sinogram domain $\Sigma$ is Borel measurable
in $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem measurableSet_rayDomain {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) [IsSmoothSourceCurve ξ] :
    MeasurableSet (rayDomain Ω ξ) := by
  have hbase : MeasurableSet
      { p : RaySpace n | (WithLp.ofLp p).1 ∈ ξ ∧ (WithLp.ofLp p).2 ∈ Metric.sphere 0 1 } :=
    (IsSmoothSourceCurve.measurableSet.prod isClosed_sphere.measurableSet).preimage
      (WithLp.prod_continuous_ofLp 2 _ _).measurable
  have hopen : IsOpen
      { p : RaySpace n | (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))).Nonempty } := by
    have heq : { p : RaySpace n |
        (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))).Nonempty } =
        ⋃ s ∈ Set.Ici (0 : ℝ),
          (fun p : RaySpace n ↦ (WithLp.ofLp p).1 + s • (WithLp.ofLp p).2) ⁻¹'
            (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, mem_halfLine_iff,
        Set.mem_iUnion, Set.mem_Ici, Set.mem_preimage]
      aesop
    rw [heq]
    refine isOpen_biUnion fun s _ ↦ Ω.isOpen.preimage ?_
    have hc1 : Continuous fun p : RaySpace n ↦ (WithLp.ofLp p).1 :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
    have hc2 : Continuous fun p : RaySpace n ↦ s • (WithLp.ofLp p).2 :=
      (continuous_const (y := s)).smul (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))
    exact hc1.add hc2
  have heq_dom : rayDomain Ω ξ =
      { p : RaySpace n | (WithLp.ofLp p).1 ∈ ξ ∧ (WithLp.ofLp p).2 ∈ Metric.sphere 0 1 } ∩
      { p : RaySpace n |
        (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))).Nonempty } := by
    ext p
    simp only [mem_rayDomain_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hθ, hpos⟩
      exact ⟨⟨hx, hθ⟩,
        (halfLine_inter_opens_measure_pos_iff Ω _ (mem_sphere_zero_iff_norm.mp hθ)).mp hpos⟩
    · rintro ⟨⟨hx, hθ⟩, hne⟩
      exact ⟨hx, hθ,
        (halfLine_inter_opens_measure_pos_iff Ω _ (mem_sphere_zero_iff_norm.mp hθ)).mpr hne⟩
  rw [heq_dom]
  exact hbase.inter hopen.measurableSet

/-- Along any unit direction $\theta$, the intersection length
$\mathcal{H}^1(L^+_{x,\theta}\cap\Omega)$ with a bounded open set $\Omega$ is at most
$\mathrm{diam}(\Omega)$. -/
theorem euclideanHausdorffMeasure_halfLine_inter_le_diam {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    μHE[1] (halfLine x θ ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [euclideanHausdorffMeasure_halfLine_inter x hθ]
  set S := Set.Ici (0 : ℝ) ∩ (fun s : ℝ ↦ x + s • θ) ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n)))
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  have hbdd : BddBelow S := ⟨0, fun s hs ↦ hs.1⟩
  have hsub : S ⊆ Set.Icc (sInf S) (sInf S + Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro s hs
    refine ⟨csInf_le hbdd hs, ?_⟩
    have hle : s - Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ sInf S := by
      refine le_csInf hS fun t ht ↦ ?_
      have hd : |s - t| ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [← Real.dist_eq, ← (isometry_rayParam x hθ).dist_eq]
        exact Metric.dist_le_diam_of_mem hΩb hs.2 ht.2
      linarith [(le_abs_self (s - t)).trans hd]
    linarith
  calc
    volume S ≤ volume (Set.Icc (sInf S)
          (sInf S + Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))))) := measure_mono hsub
    _ = ENNReal.ofReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
        rw [Real.volume_Icc, add_sub_cancel_left]

private lemma raySpace_slice_left_measure_zero {n : ℕ} [Fact (2 ≤ n)]
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (μHE[n] : Measure (RaySpace n))
      (WithLp.ofLp ⁻¹' ({x₀} ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) = 0 := by
  have hn : 2 ≤ n := Fact.out
  let ι : EuclideanSpace ℝ (Fin n) → RaySpace n := fun θ ↦ WithLp.toLp 2 (x₀, θ)
  have hiso : Isometry ι := Isometry.of_dist_eq fun θ₁ θ₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ι θ₁ - ι θ₂ = WithLp.toLp 2 (0, θ₁ - θ₂) :=
      WithLp.ofLp_injective 2 (by ext <;> simp [ι])
    rw [hsub, WithLp.prod_norm_eq_of_L2]
    simp
  have himg : WithLp.ofLp ⁻¹' ({x₀} ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ι '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_image, ι]
    constructor
    · rintro ⟨hx, hθ⟩
      exact ⟨(WithLp.ofLp p).2, hθ, WithLp.ofLp_injective 2 (Prod.ext hx.symm rfl)⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨rfl, hθ⟩
  rw [himg]
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top
      (show n - 1 < n by omega) (ι '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) with h | h
  · exact h
  · exfalso
    rw [hiso.euclideanHausdorffMeasure_image] at h
    have hfin := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
      (E := EuclideanSpace ℝ (Fin n))
    rw [finrank_euclideanSpace_fin] at hfin
    rw [hfin] at h
    exact ENNReal.ofReal_ne_top h

private lemma raySpace_slice_right_measure_zero {n : ℕ} [Fact (2 ≤ n)]
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (v : EuclideanSpace ℝ (Fin n)) :
    (μHE[n] : Measure (RaySpace n)) (WithLp.ofLp ⁻¹' (ξ ×ˢ {v})) = 0 := by
  have hn : 2 ≤ n := Fact.out
  let ι : EuclideanSpace ℝ (Fin n) → RaySpace n := fun x ↦ WithLp.toLp 2 (x, v)
  have hiso : Isometry ι := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ι x₁ - ι x₂ = WithLp.toLp 2 (x₁ - x₂, 0) :=
      WithLp.ofLp_injective 2 (by ext <;> simp [ι])
    rw [hsub, WithLp.prod_norm_eq_of_L2]
    simp
  have himg : WithLp.ofLp ⁻¹' (ξ ×ˢ {v}) = ι '' ξ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_image, ι]
    constructor
    · rintro ⟨hx, hv⟩
      exact ⟨(WithLp.ofLp p).1, hx, WithLp.ofLp_injective 2 (Prod.ext rfl hv.symm)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
  rw [himg]
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top
      (show 1 < n by omega) (ι '' ξ) with h | h
  · exact h
  · exfalso
    rw [hiso.euclideanHausdorffMeasure_image] at h
    exact IsSmoothSourceCurve.measure_lt_top.ne h

private lemma normDet_comp_linearIsometry {U V W : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ι : V →ₗᵢ[ℝ] W) (f : U →ₗ[ℝ] V) :
    (ι.toLinearMap ∘ₗ f).normDet = f.normDet := by
  rw [LinearMap.normDet_comp]
  have h1 : (ι.toLinearMap.domRestrict f.range).normDet = 1 :=
    (ι.comp f.range.subtypeₗᵢ).normDet_eq_one
  rw [h1, one_mul]

/-- **Product Hausdorff measure decomposition on $\xi \times \mathbb{S}^{n-1}$.**
For $n \ge 2$ and a smooth source curve $\xi \subset \mathbb{R}^n$, integrating a measurable
nonnegative function against $\mathcal{H}^n$ on
$\xi \times \mathbb{S}^{n-1} \subset \mathrm{RaySpace}\,n$ equals the iterated integral against
$\mathcal{H}^1$ on $\xi$ and $\mathcal{H}^{n-1}$ on $\mathbb{S}^{n-1}$. -/
theorem setLIntegral_prod_sphere_raySpace {n : ℕ} [Fact (2 ≤ n)]
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [hξ : IsSmoothSourceCurve ξ]
    {F : RaySpace n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), F p ∂μHE[n] =
      ∫⁻ x in ξ,
        (∫⁻ θ in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          F (WithLp.toLp 2 (x, θ)) ∂μHE[n - 1]) ∂μHE[1] := by
  have hn : 2 ≤ n := Fact.out
  have hfinE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [hfinE]; omega)
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
  have hdimW : finrank ℝ (ℝ ∙ v)ᗮ = n - 1 := by
    have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hv), hfinE] at h
    omega
  set ψ : (ℝ ∙ v)ᗮ → EuclideanSpace ℝ (Fin n) :=
    stereoInvFunAux v ∘ ((↑) : (ℝ ∙ v)ᗮ → EuclideanSpace ℝ (Fin n))
  have hdψ : Differentiable ℝ ψ :=
    (contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
  have hinj_dψ : ∀ w : (ℝ ∙ v)ᗮ, Function.Injective (fderiv ℝ ψ w) :=
    fun w ↦ TauCeti.injective_fderiv_stereoInvFunAux_comp_coe hv w
  have hinj_ψ : Function.Injective ψ := Function.LeftInverse.injective (stereo_right_inv hv)
  have hrange_ψ : ψ '' Set.univ = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \ {v} := by
    ext y
    simp only [Set.image_univ, Set.mem_range, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨stereoInvFunAux_mem hv w.2, fun h ↦ ?_⟩
      exact stereoInvFun_ne_north_pole hv w (Subtype.ext h)
    · rintro ⟨hy, hyv⟩
      let y_sph : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨y, hy⟩
      exact ⟨stereoToFun v y_sph, congrArg Subtype.val (stereo_left_inv hv (x := y_sph) hyv)⟩
  obtain ⟨a, b, γ, hab, hγ, hderiv, hγ_inj, hξ_eq⟩ := hξ.exists_param
  have hdγ : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hdimU : finrank ℝ (WithLp 2 (ℝ × (ℝ ∙ v)ᗮ)) = n := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ v)ᗮ)).finrank_eq, finrank_prod, Module.finrank_self,
      hdimW]
    omega
  let ι₁ : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] RaySpace n :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).symm.toLinearMap ∘ₗ
        LinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      norm_map' x := by simp }
  let ι₂ : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] RaySpace n :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).symm.toLinearMap ∘ₗ
        LinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      norm_map' y := by simp }
  let Φ : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ) → RaySpace n := fun u ↦
    ι₁ (γ (WithLp.fstL 2 ℝ ℝ (ℝ ∙ v)ᗮ u)) + ι₂ (ψ (WithLp.sndL 2 ℝ ℝ (ℝ ∙ v)ᗮ u))
  have hι₁ (x : EuclideanSpace ℝ (Fin n)) : ι₁ x = WithLp.toLp 2 (x, 0) := rfl
  have hι₂ (y : EuclideanSpace ℝ (Fin n)) : ι₂ y = WithLp.toLp 2 (0, y) := rfl
  have hΦ_apply (u : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ)) :
      Φ u = WithLp.toLp 2 (γ (WithLp.ofLp u).1, ψ (WithLp.ofLp u).2) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [Φ, hι₁, hι₂]
  let S : Set (WithLp 2 (ℝ × (ℝ ∙ v)ᗮ)) :=
    WithLp.ofLp ⁻¹' (Set.Ioo a b ×ˢ (Set.univ : Set (ℝ ∙ v)ᗮ))
  have hS : MeasurableSet S :=
    (measurableSet_Ioo.prod MeasurableSet.univ).preimage
      (WithLp.prod_continuous_ofLp 2 ℝ (ℝ ∙ v)ᗮ).measurable
  have hΦ_fderiv (u : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ)) :
      HasFDerivAt Φ
        ((((ι₁.toLinearMap ∘ₗ (fderiv ℝ γ (WithLp.ofLp u).1).toLinearMap).coprod
          (ι₂.toLinearMap ∘ₗ (fderiv ℝ ψ (WithLp.ofLp u).2).toLinearMap)) ∘ₗ
          (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ v)ᗮ)).toLinearMap).toContinuousLinearMap) u := by
    have h1 := ι₁.toContinuousLinearMap.hasFDerivAt.comp u
      ((hdγ (WithLp.ofLp u).1).hasFDerivAt.comp u (WithLp.fstL 2 ℝ ℝ (ℝ ∙ v)ᗮ).hasFDerivAt)
    have h2 := ι₂.toContinuousLinearMap.hasFDerivAt.comp u
      ((hdψ (WithLp.ofLp u).2).hasFDerivAt.comp u (WithLp.sndL 2 ℝ ℝ (ℝ ∙ v)ᗮ).hasFDerivAt)
    refine (h1.add h2).congr_fderiv ?_
    ext h
    apply WithLp.ofLp_injective 2
    change (ι₁ (fderiv ℝ γ (WithLp.ofLp u).1 (WithLp.ofLp h).1) +
        ι₂ (fderiv ℝ ψ (WithLp.ofLp u).2 (WithLp.ofLp h).2)).ofLp =
      (ι₁ (fderiv ℝ γ (WithLp.ofLp u).1 (WithLp.ofLp h).1) +
        ι₂ (fderiv ℝ ψ (WithLp.ofLp u).2 (WithLp.ofLp h).2)).ofLp
    rfl
  have hΦ_normDet (u : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ)) :
      (fderiv ℝ Φ u).normDet =
        (fderiv ℝ γ (WithLp.ofLp u).1).normDet * (fderiv ℝ ψ (WithLp.ofLp u).2).normDet := by
    rw [(hΦ_fderiv u).fderiv, LinearMap.coe_toContinuousLinearMap,
      LinearMap.normDet_coprod_of_orthogonal]
    · rw [normDet_comp_linearIsometry, normDet_comp_linearIsometry]
    · intro r w
      simp [ι₁, ι₂]
  have hΦ_inj_fderiv : ∀ u ∈ S, Function.Injective (fderiv ℝ Φ u) := by
    intro u hu
    have hγ' : (fderiv ℝ γ (WithLp.ofLp u).1).normDet ≠ 0 := fun h0 ↦
      LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0 (LinearMap.ker_eq_bot.mpr
        (injective_fderiv_of_deriv_ne_zero (hdγ _) (hderiv _ (Set.Ioo_subset_Icc_self hu.1))))
    have hψ' : (fderiv ℝ ψ (WithLp.ofLp u).2).normDet ≠ 0 := fun h0 ↦
      LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0 (LinearMap.ker_eq_bot.mpr (hinj_dψ _))
    have hne : (fderiv ℝ Φ u).normDet ≠ 0 := by
      rw [hΦ_normDet u]
      exact mul_ne_zero hγ' hψ'
    exact LinearMap.ker_eq_bot.mp
      (not_not.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hne))
  have hΦ_injOn : Set.InjOn Φ S := by
    intro u₁ hu₁ u₂ hu₂ h12
    rw [hΦ_apply, hΦ_apply] at h12
    have hp := WithLp.toLp_injective 2 h12
    exact WithLp.ofLp_injective 2 (Prod.ext
      (hγ_inj hu₁.1 hu₂.1 (congrArg Prod.fst hp))
      (hinj_ψ (congrArg Prod.snd hp)))
  have hΦ_img : Φ '' S = WithLp.ofLp ⁻¹'
      ((γ '' Set.Ioo a b) ×ˢ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \ {v})) := by
    rw [← hrange_ψ]
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hΦ_apply]
      exact ⟨⟨(WithLp.ofLp u).1, hu.1, rfl⟩, ⟨(WithLp.ofLp u).2, Set.mem_univ _, rfl⟩⟩
    · rintro ⟨⟨t, ht, hxt⟩, ⟨w, _, hψw⟩⟩
      refine ⟨WithLp.toLp 2 (t, w), ⟨ht, Set.mem_univ _⟩, ?_⟩
      rw [hΦ_apply]
      exact WithLp.ofLp_injective 2 (Prod.ext hxt hψw)
  have hdiff_null : (μHE[n] : Measure (RaySpace n))
      (WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) \ (Φ '' S)) = 0 := by
    rw [hΦ_img]
    have hsub : (WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) \
        WithLp.ofLp ⁻¹'
          ((γ '' Set.Ioo a b) ×ˢ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \ {v})) :
            Set (RaySpace n)) ⊆
        WithLp.ofLp ⁻¹' ({γ a} ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∪
        WithLp.ofLp ⁻¹' ({γ b} ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∪
        WithLp.ofLp ⁻¹' (ξ ×ˢ {v}) := by
      intro p hp
      rcases hp with ⟨⟨hxξ, hθs⟩, hnot⟩
      have hx_cases : (WithLp.ofLp p).1 ∈ γ '' Set.Ioo a b ∪ {γ a, γ b} := by
        rwa [← image_Icc_diff_Ioo_subset_pair γ hab.le, ← hξ_eq]
      by_cases hθv : (WithLp.ofLp p).2 = v
      · exact Or.inr ⟨hxξ, hθv⟩
      · rcases hx_cases with hx_in | hx_end
        · exact False.elim (hnot ⟨hx_in, ⟨hθs, hθv⟩⟩)
        · rcases hx_end with hxa | hxb
          · exact Or.inl (Or.inl ⟨hxa, hθs⟩)
          · exact Or.inl (Or.inr ⟨hxb, hθs⟩)
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, measure_union_null_iff]
    exact ⟨⟨raySpace_slice_left_measure_zero (γ a), raySpace_slice_left_measure_zero (γ b)⟩,
      raySpace_slice_right_measure_zero v⟩
  have hsub_img : Φ '' S ⊆
      WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [hΦ_img, hξ_eq]
    exact Set.preimage_mono
      (Set.prod_mono (Set.image_mono Set.Ioo_subset_Icc_self) Set.sdiff_subset)
  have hlhs :
      ∫⁻ p in WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
          F p ∂μHE[n] =
        ∫⁻ p in Φ '' S, F p ∂μHE[n] := by
    have hunion : WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
        (Φ '' S) ∪
          (WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) \ (Φ '' S)) :=
      (Set.union_sdiff_cancel hsub_img).symm
    conv_lhs => rw [hunion]
    exact setLIntegral_union_null_right _ hdiff_null F
  have harea_Φ := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hS
    (fun u _ ↦ (hΦ_fderiv u).differentiableAt) hΦ_inj_fderiv hΦ_injOn F
  rw [hdimU] at harea_Φ
  rw [hlhs, harea_Φ]
  have hcongr : ∫⁻ u in S, ENNReal.ofReal (fderiv ℝ Φ u).normDet * F (Φ u) =
      ∫⁻ u in S, (ENNReal.ofReal (fderiv ℝ γ (WithLp.ofLp u).1).normDet *
        (ENNReal.ofReal (fderiv ℝ ψ (WithLp.ofLp u).2).normDet *
          F (WithLp.toLp 2 (γ (WithLp.ofLp u).1, ψ (WithLp.ofLp u).2)))) := by
    refine setLIntegral_congr_fun hS fun u _ ↦ ?_
    rw [hΦ_normDet u, hΦ_apply u, ENNReal.ofReal_mul (LinearMap.normDet_nonneg _), mul_assoc]
  rw [hcongr]
  have hJγ : Measurable fun t : ℝ ↦ ENNReal.ofReal (fderiv ℝ γ t).normDet :=
    (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ γ)).ennreal_ofReal
  have hJψ : Measurable fun w : (ℝ ∙ v)ᗮ ↦ ENNReal.ofReal (fderiv ℝ ψ w).normDet :=
    (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ ψ)).ennreal_ofReal
  have hF_prod : Measurable fun tw : ℝ × (ℝ ∙ v)ᗮ ↦
      ENNReal.ofReal (fderiv ℝ γ tw.1).normDet *
        (ENNReal.ofReal (fderiv ℝ ψ tw.2).normDet * F (WithLp.toLp 2 (γ tw.1, ψ tw.2))) := by
    refine (hJγ.comp measurable_fst).mul ((hJψ.comp measurable_snd).mul (hF.comp ?_))
    exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp
      ((hdγ.continuous.measurable.comp measurable_fst).prodMk
        (hdψ.continuous.measurable.comp measurable_snd))
  rw [(WithLp.volume_preserving_ofLp ℝ (ℝ ∙ v)ᗮ).setLIntegral_comp_preimage
      (measurableSet_Ioo.prod MeasurableSet.univ) hF_prod,
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hF_prod.aemeasurable]
  have hinner (t : ℝ) :
      ∫⁻ w : (ℝ ∙ v)ᗮ, ENNReal.ofReal (fderiv ℝ γ t).normDet *
          (ENNReal.ofReal (fderiv ℝ ψ w).normDet * F (WithLp.toLp 2 (γ t, ψ w))) =
        ENNReal.ofReal (fderiv ℝ γ t).normDet *
          ∫⁻ θ in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            F (WithLp.toLp 2 (γ t, θ)) ∂μHE[n - 1] := by
    rw [lintegral_const_mul _ (by
      refine hJψ.mul (hF.comp ?_)
      exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp
        (measurable_const.prodMk hdψ.continuous.measurable))]
    congr 1
    have harea_ψ := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul MeasurableSet.univ
      (fun w _ ↦ hdψ w) (fun w _ ↦ hinj_dψ w) hinj_ψ.injOn (fun θ ↦ F (WithLp.toLp 2 (γ t, θ)))
    rw [hdimW, hrange_ψ, Measure.restrict_univ] at harea_ψ
    rw [← harea_ψ]
    have hv0 : (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) {v} = 0 :=
      euclideanHausdorffMeasure_singleton_eq_zero (by omega) v
    have hs_eq : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \ {v}) ∪ {v} :=
      (Set.sdiff_union_of_subset
        (Set.singleton_subset_iff.mpr (mem_sphere_zero_iff_norm.mpr hv))).symm
    conv_rhs => rw [hs_eq]
    exact (setLIntegral_union_null_right _ hv0 _).symm
  simp_rw [hinner]
  have harea_γ := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul measurableSet_Ioo
    (fun t _ ↦ hdγ t)
    (fun t ht ↦ injective_fderiv_of_deriv_ne_zero (hdγ t) (hderiv t (Set.Ioo_subset_Icc_self ht)))
    hγ_inj
    (fun x ↦ ∫⁻ θ in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      F (WithLp.toLp 2 (x, θ)) ∂μHE[n - 1])
  rw [Module.finrank_self] at harea_γ
  rw [← harea_γ]
  have hpair : (μHE[1] : Measure (EuclideanSpace ℝ (Fin n))) {γ a, γ b} = 0 := by
    rw [Set.insert_eq, measure_union_null_iff]
    exact ⟨euclideanHausdorffMeasure_singleton_eq_zero one_pos _,
      euclideanHausdorffMeasure_singleton_eq_zero one_pos _⟩
  conv_rhs => rw [hξ_eq, image_Icc_diff_Ioo_subset_pair γ hab.le]
  exact (setLIntegral_union_null_right _ hpair _).symm

/-- The active sinogram measure `rayMeasure Ω ξ` has finite total mass whenever $n \ge 2$ and
$\xi$ is a smooth source curve. -/
theorem rayMeasure_univ_lt_top {n : ℕ} [Fact (2 ≤ n)]
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) [IsSmoothSourceCurve ξ] :
    rayMeasure Ω ξ Set.univ < ⊤ := by
  have hsub : rayDomain Ω ξ ⊆
      WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    fun p hp ↦ ⟨hp.1, hp.2.1⟩
  calc
    rayMeasure Ω ξ Set.univ = μHE[n] (rayDomain Ω ξ) := Measure.restrict_apply_univ _
    _ ≤ μHE[n] (WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
        measure_mono hsub
    _ = ∫⁻ p in WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
          1 ∂μHE[n] := (setLIntegral_one _).symm
    _ = μHE[1] ξ * μHE[n - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        rw [setLIntegral_prod_sphere_raySpace measurable_const]
        simp [mul_comm]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top IsSmoothSourceCurve.measure_lt_top ?_
        have hs := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
          (E := EuclideanSpace ℝ (Fin n))
        rw [finrank_euclideanSpace_fin] at hs
        rw [hs]
        exact ENNReal.ofReal_lt_top

instance isFiniteMeasure_rayMeasure {n : ℕ} [Fact (2 ≤ n)]
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) [IsSmoothSourceCurve ξ] :
    MeasureTheory.IsFiniteMeasure (rayMeasure Ω ξ) :=
  ⟨rayMeasure_univ_lt_top Ω ξ⟩

/-- For $x \in \xi$ and $z \in \Omega$ with $z \neq x$, the ray from $x$ in the unit direction
$(z - x) / \|z - x\|$ lies in the active sinogram domain $\Sigma$. -/
theorem toLp_normalize_sub_mem_rayDomain {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))}
    {x z : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ξ)
    (hz : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hzx : z ≠ x) :
    WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)) ∈ rayDomain Ω ξ := by
  have hsub : z - x ≠ 0 := sub_ne_zero.mpr hzx
  have hnorm : ‖‖z - x‖⁻¹ • (z - x)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsub)]
  refine ⟨hx, mem_sphere_zero_iff_norm.mpr hnorm, ?_⟩
  rw [halfLine_inter_opens_measure_pos_iff Ω x hnorm]
  refine ⟨z, ⟨‖z - x‖, norm_nonneg _, ?_⟩, hz⟩
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hsub), one_smul, add_sub_cancel]

theorem measurable_ray_eval {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hU : Measurable U) :
    Measurable fun ps : RaySpace n × ℝ ↦
      U ((WithLp.ofLp ps.1).1 + ps.2 • (WithLp.ofLp ps.1).2) := by
  have hc1 : Continuous fun ps : RaySpace n × ℝ ↦ (WithLp.ofLp ps.1).1 :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  have hc2 : Continuous fun ps : RaySpace n × ℝ ↦ ps.2 • (WithLp.ofLp ps.1).2 :=
    continuous_snd.smul
      (continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst))
  exact hU.comp (hc1.add hc2).measurable

theorem measurable_polar_kernel {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {W : RaySpace n → ℝ≥0∞} (hU : Measurable U) (hW : Measurable W) :
    Measurable fun xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      U xz.2 * (ENNReal.ofReal (‖xz.2 - xz.1‖ ^ (1 - (n : ℤ))) *
        W (WithLp.toLp 2 (xz.1, ‖xz.2 - xz.1‖⁻¹ • (xz.2 - xz.1)))) := by
  have hdiff : Measurable fun xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      xz.2 - xz.1 := measurable_snd.sub measurable_fst
  have hnrm : Measurable fun xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖xz.2 - xz.1‖ := continuous_norm.measurable.comp hdiff
  have hdir : Measurable fun xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖xz.2 - xz.1‖⁻¹ • (xz.2 - xz.1) := hnrm.inv.smul hdiff
  have htoLp : Measurable fun xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (xz.1, ‖xz.2 - xz.1‖⁻¹ • (xz.2 - xz.1)) :=
    (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (measurable_fst.prodMk hdir)
  exact (hU.comp measurable_snd).mul
    ((ENNReal.measurable_ofReal.comp (hnrm.pow_const (1 - (n : ℤ)))).mul (hW.comp htoLp))

private lemma lintegral_sphere_ray_eq_polar {n : ℕ} [Fact (2 ≤ n)]
    {UΩ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {W : RaySpace n → ℝ≥0∞}
    (hUΩ : Measurable UΩ) (hW : Measurable W) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ θ in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ s in Set.Ioi (0 : ℝ), UΩ (x + s • θ)) * W (WithLp.toLp 2 (x, θ)) ∂μHE[n - 1] =
      ∫⁻ z, UΩ z * (ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
        W (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))) := by
  have hn : 2 ≤ n := Fact.out
  have hfinE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [hfinE]; omega)
  have : IsFiniteMeasure ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hs := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
      (E := EuclideanSpace ℝ (Fin n))
    rw [hfinE] at hs
    rw [hs]
    exact ENNReal.ofReal_lt_top
  have hmul (θ : EuclideanSpace ℝ (Fin n)) :
      (∫⁻ s in Set.Ioi (0 : ℝ), UΩ (x + s • θ)) * W (WithLp.toLp 2 (x, θ)) =
        ∫⁻ s in Set.Ioi (0 : ℝ), UΩ (x + s • θ) * W (WithLp.toLp 2 (x, θ)) := by
    have hm : Measurable fun s : ℝ ↦ UΩ (x + s • θ) :=
      hUΩ.comp ((continuous_const (y := x)).add
        (continuous_id.smul (continuous_const (y := θ)))).measurable
    exact (lintegral_mul_const _ hm).symm
  simp_rw [hmul]
  have hswap_meas : Measurable fun θs : EuclideanSpace ℝ (Fin n) × ℝ ↦
      UΩ (x + θs.2 • θs.1) * W (WithLp.toLp 2 (x, θs.1)) := by
    have hm1 : Measurable fun θs : EuclideanSpace ℝ (Fin n) × ℝ ↦ UΩ (x + θs.2 • θs.1) :=
      hUΩ.comp ((continuous_const (y := x)).add (continuous_snd.smul continuous_fst)).measurable
    have hm2 : Measurable fun θs : EuclideanSpace ℝ (Fin n) × ℝ ↦ W (WithLp.toLp 2 (x, θs.1)) :=
      hW.comp ((WithLp.prod_continuous_toLp 2 _ _).measurable.comp
        ((measurable_const (a := x)).prodMk measurable_fst))
    exact hm1.mul hm2
  rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
  let fz : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦
    UΩ z * (ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
      W (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))))
  have hfz_meas : Measurable fz :=
    (measurable_polar_kernel hUΩ hW).comp ((measurable_const (a := x)).prodMk measurable_id)
  have hrad :
      ∫⁻ s in Set.Ioi (0 : ℝ),
        ∫⁻ θ in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          UΩ (x + s • θ) * W (WithLp.toLp 2 (x, θ)) ∂μHE[n - 1] =
      ∫⁻ s in Set.Ioi (0 : ℝ),
        ∫⁻ z in Metric.sphere x s, fz z ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1] := by
    rw [hfinE]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := hs
    have hcomp_meas : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦ fz (x + s • u)) :=
      hfz_meas.comp ((continuous_const (y := x)).add
        ((continuous_const (y := s)).smul continuous_id)).measurable
    rw [TauCeti.setLIntegral_sphere_eq_mul_setLIntegral_sphere_zero_one (n - 1) x hs_pos fz,
      ← lintegral_const_mul _ hcomp_meas]
    refine setLIntegral_congr_fun isClosed_sphere.measurableSet fun θ hθ ↦ ?_
    have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ
    have hnorm_sx : ‖x + s • θ - x‖ = s := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, hθ1, mul_one]
    have hdir_sx : ‖x + s • θ - x‖⁻¹ • (x + s • θ - x) = θ := by
      rw [hnorm_sx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
    have hpow : ENNReal.ofReal s ^ (n - 1) * ENNReal.ofReal (s ^ (1 - (n : ℤ))) = 1 := by
      rw [← ENNReal.ofReal_pow hs_pos.le,
        ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le _)]
      have hreal : s ^ (n - 1) * s ^ (1 - (n : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hs_pos.ne']
        have hexp : ((n - 1 : ℕ) : ℤ) + (1 - (n : ℤ)) = 0 := by omega
        rw [hexp, zpow_zero]
      rw [hreal, ENNReal.ofReal_one]
    change UΩ (x + s • θ) * W (WithLp.toLp 2 (x, θ)) =
      ENNReal.ofReal s ^ (n - 1) * fz (x + s • θ)
    dsimp only [fz]
    rw [hdir_sx, hnorm_sx]
    calc
      UΩ (x + s • θ) * W (WithLp.toLp 2 (x, θ))
        = 1 * (UΩ (x + s • θ) * W (WithLp.toLp 2 (x, θ))) := (one_mul _).symm
      _ = (ENNReal.ofReal s ^ (n - 1) * ENNReal.ofReal (s ^ (1 - (n : ℤ)))) *
            (UΩ (x + s • θ) * W (WithLp.toLp 2 (x, θ))) := by rw [hpow]
      _ = ENNReal.ofReal s ^ (n - 1) * (UΩ (x + s • θ) *
            (ENNReal.ofReal (s ^ (1 - (n : ℤ))) * W (WithLp.toLp 2 (x, θ)))) := by ring
  rw [hrad, ← TauCeti.lintegral_eq_lintegral_Ioi_setLIntegral_sphere x hfz_meas]

/-- **Tonelli / Fubini polar-coordinate identity for the divergent X-ray transform.**
Integrating $(\int_{L^+_p \cap \Omega} U(z)\,\mathrm{d}\mathcal{H}^1(z)) W(p)$ over the sinogram
domain $\Sigma$ against $\mathcal{H}^n$ equals integrating
$U(z) \int_\xi \|z - x\|^{1 - n} W(x, (z - x)/\|z - x\|)\,\mathrm{d}\mathcal{H}^1(x)$ over
$\Omega$ against Lebesgue measure. -/
theorem lintegral_rayMeasure_halfLine_eq {n : ℕ} [Fact (2 ≤ n)]
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) [IsSmoothSourceCurve ξ]
    {U : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {W : RaySpace n → ℝ≥0∞}
    (hU : Measurable U) (hW : Measurable W) :
    ∫⁻ p, (∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n))), U z ∂μHE[1]) *
        W p ∂rayMeasure Ω ξ =
      ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), U z *
        (∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
          W (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) ∂μHE[1]) := by
  have hΩ_meas : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) := Ω.isOpen.measurableSet
  let UΩ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator U
  have hUΩ : Measurable UΩ := hU.indicator hΩ_meas
  let G : RaySpace n → ℝ≥0∞ := fun p ↦
    (∫⁻ s in Set.Ioi (0 : ℝ), UΩ ((WithLp.ofLp p).1 + s • (WithLp.ofLp p).2)) * W p
  have hG_meas : Measurable G :=
    (Measurable.lintegral_prod_right' (measurable_ray_eval hUΩ)).mul hW
  have hray_eq (x : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
      ∫⁻ z in halfLine x θ ∩ (Ω : Set (EuclideanSpace ℝ (Fin n))), U z ∂μHE[1] =
        ∫⁻ s in Set.Ioi (0 : ℝ), UΩ (x + s • θ) := by
    have hemb := (isometry_rayParam x hθ).isClosedEmbedding.measurableEmbedding
    have hIci_Ioi : (volume : Measure ℝ).restrict (Set.Ici 0) =
        (volume : Measure ℝ).restrict (Set.Ioi 0) := by
      have h0 : (volume : Measure ℝ) {0} = 0 := Real.volume_singleton
      have hset : Set.Ici (0 : ℝ) = Set.Ioi (0 : ℝ) ∪ {0} := by
        ext s; simp [le_iff_lt_or_eq, eq_comm]
      rw [hset]
      exact le_antisymm
        ((Measure.restrict_union_le _ _).trans (by
          rw [Measure.restrict_eq_zero.mpr h0, add_zero]))
        (Measure.restrict_mono Set.subset_union_left le_rfl)
    rw [Set.inter_comm, ← Measure.restrict_restrict hΩ_meas, ← lintegral_indicator hΩ_meas,
      ← map_rayParam_restrict_Ici x hθ, hemb.lintegral_map, hIci_Ioi]
  have hlhs :
      ∫⁻ p, (∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n))), U z ∂μHE[1]) *
          W p ∂rayMeasure Ω ξ =
        ∫⁻ p in WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
          G p ∂μHE[n] := by
    have hmeas_dom := measurableSet_rayDomain Ω ξ
    have hmeas_prod : MeasurableSet
        (WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      (IsSmoothSourceCurve.measurableSet.prod isClosed_sphere.measurableSet).preimage
        (WithLp.prod_continuous_ofLp 2 _ _).measurable
    rw [← lintegral_indicator hmeas_dom, ← lintegral_indicator hmeas_prod]
    congr 1
    ext p
    by_cases hp : p ∈ WithLp.ofLp ⁻¹' (ξ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    · have hθ : ‖(WithLp.ofLp p).2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
      rw [Set.indicator_of_mem hp]
      by_cases hdom : p ∈ rayDomain Ω ξ
      · rw [Set.indicator_of_mem hdom, hray_eq _ hθ]
      · rw [Set.indicator_of_notMem hdom]
        have hzero : μHE[1] (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
          by_contra hne
          exact hdom ⟨hp.1, hp.2, pos_iff_ne_zero.mpr hne⟩
        have hint0 :
            ∫⁻ s in Set.Ioi (0 : ℝ), UΩ ((WithLp.ofLp p).1 + s • (WithLp.ofLp p).2) = 0 := by
          rw [← hray_eq _ hθ, Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]
        change 0 = (∫⁻ s in Set.Ioi (0 : ℝ), UΩ ((WithLp.ofLp p).1 + s • (WithLp.ofLp p).2)) * W p
        rw [hint0, zero_mul]
    · have hdom : p ∉ rayDomain Ω ξ := fun h ↦ hp ⟨h.1, h.2.1⟩
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hdom]
  rw [hlhs, setLIntegral_prod_sphere_raySpace hG_meas]
  have hpolar (x : EuclideanSpace ℝ (Fin n)) :
      ∫⁻ θ in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          G (WithLp.toLp 2 (x, θ)) ∂μHE[n - 1] =
        ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          U z * (ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
            W (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))) := by
    change ∫⁻ θ in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ s in Set.Ioi (0 : ℝ), UΩ (x + s • θ)) * W (WithLp.toLp 2 (x, θ)) ∂μHE[n - 1] = _
    rw [lintegral_sphere_ray_eq_polar hUΩ hW x, ← lintegral_indicator hΩ_meas]
    congr 1
    ext z
    by_cases hz : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp [UΩ, Set.indicator_of_mem hz]
    · simp [UΩ, Set.indicator_of_notMem hz]
  simp_rw [hpolar]
  rw [lintegral_lintegral_swap (measurable_polar_kernel hU hW).aemeasurable]
  refine setLIntegral_congr_fun hΩ_meas fun z _ ↦ ?_
  have hm_slice : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
        W (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) := by
    have hm0 := (measurable_polar_kernel (U := 1) measurable_const hW).comp
      (measurable_id.prodMk (measurable_const (a := z)))
    simpa [Function.comp_def] using hm0
  exact lintegral_const_mul _ hm_slice

/-- When $\Omega$ is nonempty and $\xi$ is disjoint from $\overline{\Omega}$, the active sinogram
measure `rayMeasure Ω ξ` has strictly positive total mass. -/
theorem rayMeasure_univ_pos {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    0 < rayMeasure Ω ξ Set.univ := by
  obtain ⟨z₀, hz₀⟩ := hΩ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen z₀ hz₀
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball z₀ r, isOpen_ball⟩
  have hsub_dom : rayDomain B ξ ⊆ rayDomain Ω ξ := fun p hp ↦
    ⟨hp.1, hp.2.1, hp.2.2.trans_le (measure_mono (Set.inter_subset_inter_right _ hball))⟩
  have hpol := lintegral_rayMeasure_halfLine_eq B ξ (U := 1) (W := 1)
    measurable_const measurable_const
  simp only [Pi.one_apply, mul_one, one_mul, setLIntegral_one] at hpol
  obtain ⟨x₁, _, hmax⟩ := (IsSmoothSourceCurve.isCompact (ξ := ξ)).exists_isMaxOn
    (IsSmoothSourceCurve.nonempty (ξ := ξ))
    (continuous_norm.comp (continuous_const.sub continuous_id)).continuousOn
  set M := ‖z₀ - x₁‖ + r + 1
  have hM_pos : 0 < M := by positivity
  have hzx_le (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ Metric.ball z₀ r)
      (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ξ) : ‖z - x‖ ≤ M := by
    have h1 : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using hz
    have h2 : ‖z₀ - x‖ ≤ ‖z₀ - x₁‖ := hmax hx
    have h3 : ‖z - x‖ ≤ ‖z - z₀‖ + ‖z₀ - x‖ := norm_sub_le_norm_sub_add_norm_sub z z₀ x
    linarith
  have hzx_pos (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ Metric.ball z₀ r)
      (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ξ) : 0 < ‖z - x‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
    subst h
    exact Set.disjoint_left.mp hdisj hx (subset_closure (hball hz))
  have hn : 2 ≤ n := Fact.out
  have hpow_pos : 0 < (M ^ (n - 1))⁻¹ := inv_pos.mpr (pow_pos hM_pos _)
  have hrhs_pos :
      0 < ∫⁻ z in (B : Set (EuclideanSpace ℝ (Fin n))),
        ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) ∂μHE[1] := by
    calc
      0 < ENNReal.ofReal ((M ^ (n - 1))⁻¹) * μHE[1] ξ * volume (Metric.ball z₀ r) :=
        ENNReal.mul_pos
          (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpow_pos).ne'
            IsSmoothSourceCurve.measure_pos.ne').ne'
          (measure_ball_pos volume z₀ hr).ne'
      _ = ∫⁻ _ in (B : Set (EuclideanSpace ℝ (Fin n))),
            ENNReal.ofReal ((M ^ (n - 1))⁻¹) * μHE[1] ξ := by
        rw [setLIntegral_const]
        rfl
      _ ≤ ∫⁻ z in (B : Set (EuclideanSpace ℝ (Fin n))),
            ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) ∂μHE[1] := by
        refine setLIntegral_mono' B.isOpen.measurableSet fun z hz ↦ ?_
        rw [← setLIntegral_const]
        refine setLIntegral_mono' IsSmoothSourceCurve.measurableSet fun x hx ↦ ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : 1 - (n : ℤ) = -((n - 1 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos (hzx_pos z hz x hx) _)
          (pow_le_pow_left₀ (hzx_pos z hz x hx).le (hzx_le z hz x hx) _)
  rw [← hpol] at hrhs_pos
  have hB_pos : 0 < μHE[n] (rayDomain B ξ) := by
    by_contra h0
    have h0' : rayMeasure B ξ = 0 :=
      Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp (not_lt.mp h0))
    rw [h0', lintegral_zero_measure] at hrhs_pos
    exact lt_irrefl 0 hrhs_pos
  exact hB_pos.trans_le ((measure_mono hsub_dom).trans_eq (Measure.restrict_apply_univ _).symm)

theorem neZero_rayMeasure {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    NeZero (rayMeasure Ω ξ) :=
  ⟨fun h0 ↦ (rayMeasure_univ_pos hΩ hdisj).ne' (by simp [h0])⟩

end Papers.arxiv_2206_02908
