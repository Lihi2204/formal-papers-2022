module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v3), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.HomotopyReduction
public import PaperLib.Topology.Circle.MapDegree
public import TauCeti.Topology.Covering.Convex

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-!
# Rotating-Plane Worldline Classification for `S ∘ Θ_+`

This module establishes the homotopy classification and closed-loop parity characterization for the
composite symmetry `S ∘ Θ_+` (`SymmetryClass.siteThetaPlus`) of Avron and Turner's *Homotopy of
periodic two by two matrices* (`arXiv:2212.07529v3`, Section 4.6):

- Writing `(x_k, y_k) = λ_k (cos(k/2), sin(k/2))`, the normalized `(z_k, λ_k)` world-line on
  `[-π, π]` lifts to a continuous angle `α(k)` satisfying `α(π) + α(-π) = 2π m`.
- The parity `(-1)^m ∈ ℤˣ` (`siteThetaPlusSign`) is homotopy invariant, equals the mod-2
  `circleDegree` of any symmetrically closed loop through `(1, 0)` (`siteThetaPlusClosedLoop`),
  and classifies `HomotopyPhaseClass .siteThetaPlus ≃ ℤˣ` represented by `{±σ_z}`.

## Main declarations

- `siteThetaPlusLambda`, `siteThetaPlusUnitLambda`, `siteThetaPlus_blochXY_eq`,
  `siteThetaPlus_z_sq_add_lambda_sq_eq_one`, `siteThetaPlus_lambda_add_two_pi`,
  `siteThetaPlusCircleCurve`, `siteThetaPlusCircleCurve_neg_pi_eq_inv_pi`.
- `siteThetaPlusSign`, `siteThetaPlusSign_eq_pow_of_lift`,
  `siteThetaPlusSign_eq_of_gappedSymmHomotopic`, `sigmaZGappedLoopSiteThetaPlus`,
  `siteThetaPlusSign_sigmaZGappedLoop`, `gappedSymmHomotopic_siteThetaPlus_signedSigmaZ`,
  `equiv_homotopyPhaseClass_siteThetaPlus`, `homotopyPhaseClass_siteThetaPlus_eq_two_reps`.
- `siteThetaPlusCurvePath`, `siteThetaPlusClosedLoop`,
  `circleDegree_siteThetaPlusClosedLoop_mod_two`,
  `circleDegree_siteThetaPlusClosedLoop_add_two_mul`.

## Source correspondence

- `main.tex`: Section 4.6 (`main.tex:750–825`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex
open scoped ComplexConjugate

private lemma normSq_blochVecL2_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖blochVecL2 A‖ ^ 2 = blochVec A 0 ^ 2 + blochVec A 1 ^ 2 + blochVec A 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs]

private lemma complex_xy_norm_eq_sqrt (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp

private lemma complex_xy_div_sqrt_mem_circle {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    ((x : ℂ) + (y : ℂ) * I) / (Real.sqrt (x ^ 2 + y ^ 2) : ℂ) ∈ Submonoid.unitSphere ℂ := by
  refine mem_sphere_zero_iff_norm.mpr ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    complex_xy_norm_eq_sqrt]
  exact div_self (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hxy.symm)).ne'

private lemma complex_xy_div_sqrt_conj {x₀ y₀ x₁ y₁ : ℝ} (hx : x₀ = x₁) (hy : y₀ = -y₁) :
    ((x₀ : ℂ) + (y₀ : ℂ) * I) / (Real.sqrt (x₀ ^ 2 + y₀ ^ 2) : ℂ) =
      (starRingEnd ℂ) (((x₁ : ℂ) + (y₁ : ℂ) * I) / (Real.sqrt (x₁ ^ 2 + y₁ ^ 2) : ℂ)) := by
  subst hx; rw [hy, show (-y₁) ^ 2 = y₁ ^ 2 by ring]; simp [Complex.conj_ofReal, map_div₀]

private noncomputable def circleProj {X : Type*} [TopologicalSpace X] (x y : X → ℝ)
    (hx : Continuous x) (hy : Continuous y) (hxy : ∀ p, x p ^ 2 + y p ^ 2 ≠ 0) : C(X, Circle) where
  toFun p := ⟨((x p : ℂ) + (y p : ℂ) * I) / (Real.sqrt (x p ^ 2 + y p ^ 2) : ℂ),
    complex_xy_div_sqrt_mem_circle (hxy p)⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.div
    ((Complex.continuous_ofReal.comp hx).add ((Complex.continuous_ofReal.comp hy).mul
      continuous_const))
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((hx.pow 2).add (hy.pow 2))))
    fun p ↦ Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (hxy p).symm)).ne') _

private lemma coe_circleProj_apply {X : Type*} [TopologicalSpace X] (x y : X → ℝ)
    (hx : Continuous x) (hy : Continuous y) (hxy : ∀ p, x p ^ 2 + y p ^ 2 ≠ 0) (p : X) :
    (circleProj x y hx hy hxy p : ℂ) =
      ((x p : ℂ) + (y p : ℂ) * I) / (Real.sqrt (x p ^ 2 + y p ^ 2) : ℂ) := by
  unfold circleProj; rfl

private lemma continuous_blochCoord {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin 2) (Fin 2) ℂ} (hA : Continuous A) (i : Fin 3) :
    Continuous fun p ↦ blochVec (A p) i := (continuous_apply i).comp (continuous_blochVec.comp hA)

private lemma blochVec_smul_unit (s : ℤˣ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec ((s : ℂ) • A) = (s : ℝ) • blochVec A := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

private lemma blochVec_unitBlochLoop_apply {S : SymmetryClass} (H : GappedSymmLoop S)
    (z : Circle) (i : Fin 3) :
    blochVec ((unitBlochLoop H).toContinuousMap z) i =
      ‖blochVecL2 (H.toContinuousMap z)‖⁻¹ * blochVec (H.toContinuousMap z) i := by
  rw [blochVec_unitBlochLoop, coe_unitBlochVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    blochVecL2_apply]

private lemma circle_exp_pi_eq_neg_one : Circle.exp Real.pi = -1 := by
  ext1; rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

private lemma circle_exp_neg_pi_eq_neg_one : Circle.exp (-Real.pi) = -1 := by
  rw [Circle.exp_neg, circle_exp_pi_eq_neg_one, inv_neg, inv_one]

/-! ### Rotating-plane world-line symmetry `S ∘ Θ_+` (Section 4.6) -/

private noncomputable def rawSiteLambda (A : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) : ℝ :=
  (Complex.exp (((-(k / 2) : ℝ) : ℂ) * I) * ((blochVec A 0 : ℂ) + (blochVec A 1 : ℂ) * I)).re

private lemma continuous_rawSiteLambda {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin 2) (Fin 2) ℂ} {k : X → ℝ} (hA : Continuous A) (hk : Continuous k) :
    Continuous fun p ↦ rawSiteLambda (A p) (k p) :=
  Complex.continuous_re.comp <| (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (hk.div_const 2).neg).mul continuous_const)).mul
    ((Complex.continuous_ofReal.comp (continuous_blochCoord hA 0)).add
      ((Complex.continuous_ofReal.comp (continuous_blochCoord hA 1)).mul continuous_const))

private lemma rawSiteLambda_im_eq_zero {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) (hs : SatisfiesSymmetry .siteThetaPlus H) (k : ℝ) :
    (Complex.exp (((-(k / 2) : ℝ) : ℂ) * I) *
      ((blochVec (H (Circle.exp k)) 0 : ℂ) + (blochVec (H (Circle.exp k)) 1 : ℂ) * I)).im = 0 := by
  let w : ℂ := Complex.exp (((-(k / 2) : ℝ) : ℂ) * I) *
    ((blochVec (H (Circle.exp k)) 0 : ℂ) + (blochVec (H (Circle.exp k)) 1 : ℂ) * I)
  have he1 : (starRingEnd ℂ) (Complex.exp (((-(k / 2) : ℝ) : ℂ) * I)) =
      Complex.exp (((k / 2 : ℝ) : ℂ) * I) := by
    rw [← Circle.coe_exp, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.coe_exp]; simp
  have hexp : Complex.exp (((-(k / 2) : ℝ) : ℂ) * I) * (Circle.exp k : ℂ) =
      Complex.exp (((k / 2 : ℝ) : ℂ) * I) := by
    rw [Circle.coe_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hconj : (starRingEnd ℂ) w = w := calc
    (starRingEnd ℂ) w = Complex.exp (((k / 2 : ℝ) : ℂ) * I) *
        ((blochVec (H (Circle.exp k)) 0 : ℂ) - (blochVec (H (Circle.exp k)) 1 : ℂ) * I) := by
        dsimp [w]; rw [map_mul, he1]; simp [Complex.conj_ofReal]; ring
    _ = Complex.exp (((-(k / 2) : ℝ) : ℂ) * I) * ((Circle.exp k : ℂ) *
        ((blochVec (H (Circle.exp k)) 0 : ℂ) - (blochVec (H (Circle.exp k)) 1 : ℂ) * I)) := by
        rw [← hexp, mul_assoc]
    _ = w := by rw [← (satisfiesSymmetry_siteThetaPlus_iff hH).mp hs (Circle.exp k)]
  linarith [show -w.im = w.im by simpa using congrArg Complex.im hconj]

private lemma rawSiteLambda_xy {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) (hs : SatisfiesSymmetry .siteThetaPlus H) (k : ℝ) :
    blochVec (H (Circle.exp k)) 0 = rawSiteLambda (H (Circle.exp k)) k * Real.cos (k / 2) ∧
      blochVec (H (Circle.exp k)) 1 = rawSiteLambda (H (Circle.exp k)) k * Real.sin (k / 2) := by
  have hwre : Complex.exp (((-(k / 2) : ℝ) : ℂ) * I) * ((blochVec (H (Circle.exp k)) 0 : ℂ) +
      (blochVec (H (Circle.exp k)) 1 : ℂ) * I) = (rawSiteLambda (H (Circle.exp k)) k : ℂ) :=
    Complex.ext rfl (rawSiteLambda_im_eq_zero hH hs k)
  have hxy : (blochVec (H (Circle.exp k)) 0 : ℂ) + (blochVec (H (Circle.exp k)) 1 : ℂ) * I =
      (rawSiteLambda (H (Circle.exp k)) k : ℂ) * Complex.exp (((k / 2 : ℝ) : ℂ) * I) := by
    rw [← hwre, mul_comm _ (Complex.exp _), ← mul_assoc, ← Complex.exp_add,
      show (((k / 2 : ℝ) : ℂ) * I + ((-(k / 2) : ℝ) : ℂ) * I) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  have hre := congrArg Complex.re hxy; have him := congrArg Complex.im hxy
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re,
    Complex.add_im, Complex.mul_im, mul_one, zero_add, Complex.exp_ofReal_mul_I_im] at hre him
  exact ⟨by linarith, by linarith⟩

/-- The real world-line amplitude `λ_k` along the rotating `k/2` axis for a `S ∘ Θ_+` loop. -/
noncomputable def siteThetaPlusLambda (H : GappedSymmLoop .siteThetaPlus) (k : ℝ) : ℝ :=
  rawSiteLambda (H.toContinuousMap (Circle.exp k)) k

theorem siteThetaPlusLambda_def (H : GappedSymmLoop .siteThetaPlus) (k : ℝ) :
    siteThetaPlusLambda H k = (Complex.exp (((-(k / 2) : ℝ) : ℂ) * I) *
      ((blochVec (H.toContinuousMap (Circle.exp k)) 0 : ℂ) +
        (blochVec (H.toContinuousMap (Circle.exp k)) 1 : ℂ) * I)).re := by
  unfold siteThetaPlusLambda rawSiteLambda; rfl

/-- The normalized world-line amplitude `λ_k` of `unitBlochLoop H`. -/
noncomputable def siteThetaPlusUnitLambda (H : GappedSymmLoop .siteThetaPlus) (k : ℝ) : ℝ :=
  siteThetaPlusLambda (unitBlochLoop H) k

theorem siteThetaPlusUnitLambda_def (H : GappedSymmLoop .siteThetaPlus) (k : ℝ) :
    siteThetaPlusUnitLambda H k = siteThetaPlusLambda (unitBlochLoop H) k := by
  unfold siteThetaPlusUnitLambda; rfl

theorem continuous_siteThetaPlusLambda (H : GappedSymmLoop .siteThetaPlus) :
    Continuous (siteThetaPlusLambda H) :=
  continuous_rawSiteLambda (H.toContinuousMap.continuous.comp Circle.exp.continuous) continuous_id

theorem continuous_siteThetaPlusUnitLambda (H : GappedSymmLoop .siteThetaPlus) :
    Continuous (siteThetaPlusUnitLambda H) := continuous_siteThetaPlusLambda (unitBlochLoop H)

/-- Bloch coordinates `(x_k, y_k)` equal `λ_k (cos(k/2), sin(k/2))` under `S ∘ Θ_+`. -/
theorem siteThetaPlus_blochXY_eq (H : GappedSymmLoop .siteThetaPlus) (k : ℝ) :
    blochVec (H.toContinuousMap (Circle.exp k)) 0 = siteThetaPlusLambda H k * Real.cos (k / 2) ∧
      blochVec (H.toContinuousMap (Circle.exp k)) 1 =
        siteThetaPlusLambda H k * Real.sin (k / 2) :=
  rawSiteLambda_xy (fun z ↦ (H.gapped z).isHermitian) H.satisfies k

private lemma rawSiteLambda_sq_add_z_sq {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) (hs : SatisfiesSymmetry .siteThetaPlus H) (k : ℝ) :
    blochVec (H (Circle.exp k)) 2 ^ 2 + rawSiteLambda (H (Circle.exp k)) k ^ 2 =
      ‖blochVecL2 (H (Circle.exp k))‖ ^ 2 := by
  obtain ⟨hx, hy⟩ := rawSiteLambda_xy hH hs k; rw [normSq_blochVecL2_eq, hx, hy]
  linear_combination -(rawSiteLambda (H (Circle.exp k)) k ^ 2) * Real.cos_sq_add_sin_sq (k / 2)

/-- On the unit-sphere normalization `unitBlochLoop H`, `z_k² + λ_k² = 1`. -/
theorem siteThetaPlus_z_sq_add_lambda_sq_eq_one (H : GappedSymmLoop .siteThetaPlus) (k : ℝ) :
    blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 2 ^ 2 +
      siteThetaPlusUnitLambda H k ^ 2 = 1 := by
  rw [siteThetaPlusUnitLambda_def, siteThetaPlusLambda,
    rawSiteLambda_sq_add_z_sq (fun z ↦ ((unitBlochLoop H).gapped z).isHermitian)
      (unitBlochLoop H).satisfies k]
  have hnorm : ‖(unitBlochVec (H.toContinuousMap (Circle.exp k))
      (H.gapped (Circle.exp k)) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using
      (unitBlochVec (H.toContinuousMap (Circle.exp k)) (H.gapped (Circle.exp k))).2
  have hbv : blochVecL2 ((unitBlochLoop H).toContinuousMap (Circle.exp k)) =
      (unitBlochVec (H.toContinuousMap (Circle.exp k))
        (H.gapped (Circle.exp k)) : EuclideanSpace ℝ (Fin 3)) := by ext i; simp [blochVecL2_apply]
  rw [hbv, hnorm, one_pow]

/-- At the zone boundary `k = ±π`, `z_{-π} = z_π`. -/
theorem siteThetaPlus_z_neg_pi_eq_pi (H : GappedSymmLoop .siteThetaPlus) :
    blochVec (H.toContinuousMap (Circle.exp (-Real.pi))) 2 =
      blochVec (H.toContinuousMap (Circle.exp Real.pi)) 2 := by
  rw [circle_exp_neg_pi_eq_neg_one, circle_exp_pi_eq_neg_one]

/-- Shifting `k` by `2π` negates `siteThetaPlusLambda H k`. -/
theorem siteThetaPlus_lambda_add_two_pi (H : GappedSymmLoop .siteThetaPlus) (k : ℝ) :
    siteThetaPlusLambda H (k + 2 * Real.pi) = -siteThetaPlusLambda H k := by
  rw [siteThetaPlusLambda_def, siteThetaPlusLambda_def, Circle.exp_add_two_pi]
  have hpi : Complex.exp (((-Real.pi : ℝ) : ℂ) * I) = -1 := by
    rw [← Circle.coe_exp, circle_exp_neg_pi_eq_neg_one, Circle.coe_neg, Circle.coe_one]
  rw [show (((-((k + 2 * Real.pi) / 2) : ℝ) : ℂ) * I) =
      (((-(k / 2) : ℝ) : ℂ) * I) + (((-Real.pi : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.exp_add, hpi, mul_neg_one, neg_mul, Complex.neg_re]

/-- At the zone boundary `k = ±π`, `λ_{-π} = -λ_π`. -/
theorem siteThetaPlus_lambda_neg_pi_eq_neg_pi (H : GappedSymmLoop .siteThetaPlus) :
    siteThetaPlusLambda H (-Real.pi) = -siteThetaPlusLambda H Real.pi := by
  have h := siteThetaPlus_lambda_add_two_pi H (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h; linarith

/-- The normalized `(z_k, λ_k)` world-line curve `u(k) = z_k + i λ_k ∈ Circle` on `[-π, π]`. -/
noncomputable def siteThetaPlusCircleCurve (H : GappedSymmLoop .siteThetaPlus) :
    C(Set.Icc (-Real.pi) Real.pi, Circle) where
  toFun k := ⟨(blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k.1)) 2 : ℂ) +
      (siteThetaPlusUnitLambda H k.1 : ℂ) * I, mem_sphere_zero_iff_norm.mpr (by
      rw [complex_xy_norm_eq_sqrt, siteThetaPlus_z_sq_add_lambda_sq_eq_one H k.1, Real.sqrt_one])⟩
  continuous_toFun := Continuous.subtype_mk ((Complex.continuous_ofReal.comp ((continuous_blochCoord
    ((unitBlochLoop H).toContinuousMap.continuous.comp Circle.exp.continuous) 2).comp
    continuous_subtype_val)).add ((Complex.continuous_ofReal.comp
      ((continuous_siteThetaPlusUnitLambda H).comp continuous_subtype_val)).mul continuous_const)) _

@[simp] theorem coe_siteThetaPlusCircleCurve_apply (H : GappedSymmLoop .siteThetaPlus)
    (k : Set.Icc (-Real.pi) Real.pi) : (siteThetaPlusCircleCurve H k : ℂ) =
      (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k.1)) 2 : ℂ) +
        (siteThetaPlusUnitLambda H k.1 : ℂ) * I := by unfold siteThetaPlusCircleCurve; rfl

/-- The endpoints of `siteThetaPlusCircleCurve H` at `k = ±π` are mirror images
`u(-π) = (u(π))⁻¹`. -/
theorem siteThetaPlusCircleCurve_neg_pi_eq_inv_pi (H : GappedSymmLoop .siteThetaPlus) :
    siteThetaPlusCircleCurve H ⟨-Real.pi, neg_pi_mem_iccPi⟩ =
      (siteThetaPlusCircleCurve H ⟨Real.pi, pi_mem_iccPi⟩)⁻¹ := by
  ext1; rw [coe_siteThetaPlusCircleCurve_apply, Circle.coe_inv_eq_conj,
    coe_siteThetaPlusCircleCurve_apply, siteThetaPlus_z_neg_pi_eq_pi (unitBlochLoop H),
    siteThetaPlusUnitLambda_def, siteThetaPlus_lambda_neg_pi_eq_neg_pi (unitBlochLoop H)]
  simp only [Complex.ofReal_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← siteThetaPlusUnitLambda_def]; ring

private lemma exists_iccPi_lift_of_siteThetaPlus (H : GappedSymmLoop .siteThetaPlus) :
    ∃ α : C(Set.Icc (-Real.pi) Real.pi, ℝ),
      ∀ k : Set.Icc (-Real.pi) Real.pi, Circle.exp (α k) = siteThetaPlusCircleCurve H k := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective
    (siteThetaPlusCircleCurve H ⟨-Real.pi, neg_pi_mem_iccPi⟩)
  obtain ⟨α, ⟨_, hα⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_convex
    (convex_Icc (-Real.pi) Real.pi) (siteThetaPlusCircleCurve H)
    ⟨-Real.pi, neg_pi_mem_iccPi⟩ θ₀ hθ₀
  exact ⟨α, fun k ↦ congrFun hα k⟩

private lemma exists_sum_int_of_iccPi_lift {H : GappedSymmLoop .siteThetaPlus}
    {α : C(Set.Icc (-Real.pi) Real.pi, ℝ)}
    (hα : ∀ k, Circle.exp (α k) = siteThetaPlusCircleCurve H k) :
    ∃ m : ℤ, α ⟨Real.pi, pi_mem_iccPi⟩ + α ⟨-Real.pi, neg_pi_mem_iccPi⟩ = m * (2 * Real.pi) := by
  rw [← Circle.exp_eq_one, Circle.exp_add, hα, hα, siteThetaPlusCircleCurve_neg_pi_eq_inv_pi,
    mul_inv_cancel]

/-- The `ℤˣ` topological invariant `(-1)^m` of a `S ∘ Θ_+` Bloch loop, where
`α(π) + α(-π) = 2π m` for a continuous angle lift `α` of `(z_k, λ_k)` on `[-π, π]`. -/
noncomputable def siteThetaPlusSign (H : GappedSymmLoop .siteThetaPlus) : ℤˣ :=
  (-1 : ℤˣ) ^ (Classical.choose (exists_sum_int_of_iccPi_lift
    (Classical.choose_spec (exists_iccPi_lift_of_siteThetaPlus H))))

private lemma neg_one_zpow_add_two_mul (m c : ℤ) :
    (-1 : ℤˣ) ^ (m + 2 * c) = (-1 : ℤˣ) ^ m := by
  rw [_root_.zpow_add, _root_.zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide,
    _root_.one_zpow, mul_one]

/-- `siteThetaPlusSign H` equals `(-1)^m` for any continuous angle lift `α` of
`siteThetaPlusCircleCurve H` with `α(π) + α(-π) = 2π m`. -/
theorem siteThetaPlusSign_eq_pow_of_lift (H : GappedSymmLoop .siteThetaPlus)
    {α : C(Set.Icc (-Real.pi) Real.pi, ℝ)}
    (hα : ∀ k, Circle.exp (α k) = siteThetaPlusCircleCurve H k)
    {m : ℤ} (hm : α ⟨Real.pi, pi_mem_iccPi⟩ + α ⟨-Real.pi, neg_pi_mem_iccPi⟩ =
      m * (2 * Real.pi)) : siteThetaPlusSign H = (-1 : ℤˣ) ^ m := by
  let α₀ := Classical.choose (exists_iccPi_lift_of_siteThetaPlus H)
  have hα₀ := Classical.choose_spec (exists_iccPi_lift_of_siteThetaPlus H)
  let m₀ := Classical.choose (exists_sum_int_of_iccPi_lift hα₀)
  have hm₀ := Classical.choose_spec (exists_sum_int_of_iccPi_lift hα₀)
  let _ : PreconnectedSpace (Set.Icc (-Real.pi) Real.pi) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc (-Real.pi) Real.pi).isPreconnected
  obtain ⟨c, hc⟩ := Circle.exists_int_forall_eq_add_of_exp_eq α₀.continuous α.continuous
    fun k ↦ (hα₀ k).trans (hα k).symm
  have hm_eq : (m₀ : ℝ) * (2 * Real.pi) = (m + 2 * c : ℤ) * (2 * Real.pi) := by
    have hp := hc ⟨Real.pi, pi_mem_iccPi⟩; have hn := hc ⟨-Real.pi, neg_pi_mem_iccPi⟩
    push_cast; linarith
  have hm_int : m₀ = m + 2 * c :=
    by exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hm_eq
  change (-1 : ℤˣ) ^ m₀ = (-1 : ℤˣ) ^ m; rw [hm_int, neg_one_zpow_add_two_mul]

private lemma siteThetaPlus_unitNormalize (H : GappedSymmLoop .siteThetaPlus)
    (k : Set.Icc (-Real.pi) Real.pi) :
    ((blochVec (H.toContinuousMap (Circle.exp k.1)) 2 : ℂ) +
        (rawSiteLambda (H.toContinuousMap (Circle.exp k.1)) k.1 : ℂ) * I) /
      (Real.sqrt (blochVec (H.toContinuousMap (Circle.exp k.1)) 2 ^ 2 +
        rawSiteLambda (H.toContinuousMap (Circle.exp k.1)) k.1 ^ 2) : ℂ) =
      (siteThetaPlusCircleCurve H k : ℂ) := by
  rw [coe_siteThetaPlusCircleCurve_apply]
  have hnorm : ‖blochVecL2 (H.toContinuousMap (Circle.exp k.1))‖ =
      Real.sqrt (blochVec (H.toContinuousMap (Circle.exp k.1)) 2 ^ 2 +
        rawSiteLambda (H.toContinuousMap (Circle.exp k.1)) k.1 ^ 2) :=
    (Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _)).mpr (by
      rw [← sq, rawSiteLambda_sq_add_z_sq (fun z ↦ (H.gapped z).isHermitian) H.satisfies k.1])
      |>.symm
  have hbv : blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k.1)) 2 =
      blochVec (H.toContinuousMap (Circle.exp k.1)) 2 /
        ‖blochVecL2 (H.toContinuousMap (Circle.exp k.1))‖ := by
    rw [blochVec_unitBlochLoop_apply, div_eq_inv_mul]
  have hlu : siteThetaPlusUnitLambda H k.1 =
      rawSiteLambda (H.toContinuousMap (Circle.exp k.1)) k.1 /
        ‖blochVecL2 (H.toContinuousMap (Circle.exp k.1))‖ := by
    let rinv : ℝ := ‖blochVecL2 (H.toContinuousMap (Circle.exp k.1))‖⁻¹
    have h01 : ((blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k.1)) 0 : ℂ) +
        (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k.1)) 1 : ℂ) * I) =
        (rinv : ℂ) * ((blochVec (H.toContinuousMap (Circle.exp k.1)) 0 : ℂ) +
          (blochVec (H.toContinuousMap (Circle.exp k.1)) 1 : ℂ) * I) := by
      simp only [blochVec_unitBlochLoop_apply, rinv, Complex.ofReal_mul]; ring
    rw [siteThetaPlusUnitLambda_def, siteThetaPlusLambda_def, rawSiteLambda, h01, mul_left_comm,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_mul_inv]
    exact mul_comm _ _
  rw [hbv, hlu, hnorm]; push_cast; ring

/-- The `ℤˣ` sign invariant of `S ∘ Θ_+` loops is invariant under `.siteThetaPlus` homotopy. -/
theorem siteThetaPlusSign_eq_of_gappedSymmHomotopic {H₀ H₁ : GappedSymmLoop .siteThetaPlus}
    (h : GappedSymmHomotopic .siteThetaPlus H₀ H₁) :
    siteThetaPlusSign H₀ = siteThetaPlusSign H₁ := by
  obtain ⟨F⟩ := (gappedSymmHomotopic_iff H₀ H₁).mp h
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi
  let liftF : S → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦ F (⟨p.1.1, p.2.1⟩, Circle.exp p.1.2)
  have hliftF : Continuous liftF := F.continuous.comp <|
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (Circle.exp.continuous.comp (continuous_snd.comp continuous_subtype_val))
  have hnz : ∀ p : S, blochVec (liftF p) 2 ^ 2 + rawSiteLambda (liftF p) p.1.2 ^ 2 ≠ 0 := by
    intro p; obtain ⟨hg, hs⟩ := F.prop' ⟨p.1.1, p.2.1⟩
    have hsq := rawSiteLambda_sq_add_z_sq
      (fun z ↦ ((isGappedBlochLoop_def _).mp hg z).isHermitian) hs p.1.2
    change blochVec (liftF p) 2 ^ 2 + rawSiteLambda (liftF p) p.1.2 ^ 2 =
      ‖blochVecL2 (liftF p)‖ ^ 2 at hsq
    rw [hsq]; exact (sq_pos_of_pos ((isGappedBlochLoop_def _).mp hg _).norm_blochVecL2_pos).ne'
  let U : C(S, Circle) := circleProj (fun p ↦ blochVec (liftF p) 2)
    (fun p ↦ rawSiteLambda (liftF p) p.1.2) (continuous_blochCoord hliftF 2)
    (continuous_rawSiteLambda hliftF (continuous_snd.comp continuous_subtype_val)) hnz
  let p₀ : S := ⟨(0, -Real.pi), ⟨le_rfl, zero_le_one⟩, neg_pi_mem_iccPi⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (U p₀)
  obtain ⟨A, ⟨_, hA⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_convex
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-Real.pi) Real.pi)) U p₀ θ₀ hθ₀
  have hA_exp : ∀ p : S, Circle.exp (A p) = U p := fun p ↦ congrFun hA p
  let sumEnd : unitInterval → ℝ := fun s ↦
    A ⟨(s.1, Real.pi), s.2, pi_mem_iccPi⟩ + A ⟨(s.1, -Real.pi), s.2, neg_pi_mem_iccPi⟩
  have hsum_cont : Continuous sumEnd :=
    (A.continuous.comp <| Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _)
      |>.add (A.continuous.comp <| Continuous.subtype_mk
        (continuous_subtype_val.prodMk continuous_const) _)
  have hsum_exp : ∀ s : unitInterval, Circle.exp (sumEnd s) = Circle.exp (0 : ℝ) := fun s ↦ by
    rw [Circle.exp_zero, Circle.exp_add, hA_exp, hA_exp]; ext1; obtain ⟨hg, hs⟩ := F.prop' s
    have hzeq : blochVec (liftF ⟨(s.1, -Real.pi), s.2, neg_pi_mem_iccPi⟩) 2 =
        blochVec (liftF ⟨(s.1, Real.pi), s.2, pi_mem_iccPi⟩) 2 := by
      dsimp [liftF]; rw [circle_exp_neg_pi_eq_neg_one, circle_exp_pi_eq_neg_one]
    have hUneg : (U ⟨(s.1, -Real.pi), s.2, neg_pi_mem_iccPi⟩ : ℂ) =
        (starRingEnd ℂ) (U ⟨(s.1, Real.pi), s.2, pi_mem_iccPi⟩ : ℂ) :=
      complex_xy_div_sqrt_conj hzeq (siteThetaPlus_lambda_neg_pi_eq_neg_pi ⟨F.curry s, hg, hs⟩)
    rw [Circle.coe_mul, hUneg, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel]
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq hsum_cont continuous_const hsum_exp
  have hslice (s : unitInterval) (H : GappedSymmLoop .siteThetaPlus)
      (hFs : ∀ z, F (s, z) = H.toContinuousMap z) : siteThetaPlusSign H = (-1 : ℤˣ) ^ m := by
    let α : C(Set.Icc (-Real.pi) Real.pi, ℝ) :=
      { toFun := fun k ↦ A ⟨(s.1, k.1), s.2, k.2⟩
        continuous_toFun := A.continuous.comp
          (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _) }
    refine siteThetaPlusSign_eq_pow_of_lift H (α := α) (fun k ↦ ?_)
      (by simpa [sumEnd, α] using hm s)
    change Circle.exp (A ⟨(s.1, k.1), s.2, k.2⟩) = siteThetaPlusCircleCurve H k
    rw [hA_exp]; ext1; rw [coe_circleProj_apply]
    dsimp only [liftF]; rw [hFs _]; exact siteThetaPlus_unitNormalize H k
  rw [hslice 0 H₀ (fun z ↦ F.apply_zero z), hslice 1 H₁ (fun z ↦ F.apply_one z)]

/-- The constant Bloch loop `(s : ℂ) • σ_z` bundled as a `GappedSymmLoop .siteThetaPlus`. -/
noncomputable def sigmaZGappedLoopSiteThetaPlus (s : ℤˣ) : GappedSymmLoop .siteThetaPlus where
  toContinuousMap := constBlochLoop ((s : ℂ) • sigmaZ)
  isGapped := isGappedBlochLoop_constBlochLoop.mpr (by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp)
  satisfies := by
    rw [satisfiesSymmetry_siteThetaPlus_iff fun z ↦ by
      rw [constBlochLoop_apply]; rcases Int.units_eq_one_or s with rfl | rfl <;> simp]
    intro z; rw [constBlochLoop_apply, blochVec_smul_unit, sigmaZ_def, blochVec_pauli]; simp

theorem sigmaZGappedLoopSiteThetaPlus_def (s : ℤˣ) :
    (sigmaZGappedLoopSiteThetaPlus s).toContinuousMap = constBlochLoop ((s : ℂ) • sigmaZ) := by
  unfold sigmaZGappedLoopSiteThetaPlus; rfl
@[simp] theorem sigmaZGappedLoopSiteThetaPlus_one :
    (sigmaZGappedLoopSiteThetaPlus 1).toContinuousMap = constBlochLoop sigmaZ := by
  simp [sigmaZGappedLoopSiteThetaPlus_def]
@[simp] theorem sigmaZGappedLoopSiteThetaPlus_neg_one :
    (sigmaZGappedLoopSiteThetaPlus (-1)).toContinuousMap = constBlochLoop (-sigmaZ) := by
  simp [sigmaZGappedLoopSiteThetaPlus_def]

/-- `siteThetaPlusSign` evaluates to `s` on `(s : ℂ) • σ_z`. -/
@[simp] theorem siteThetaPlusSign_sigmaZGappedLoop (s : ℤˣ) :
    siteThetaPlusSign (sigmaZGappedLoopSiteThetaPlus s) = s := by
  have hcurve (k : Set.Icc (-Real.pi) Real.pi) :
      siteThetaPlusCircleCurve (sigmaZGappedLoopSiteThetaPlus s) k =
        if s = 1 then 1 else -1 := by
    ext1; rw [coe_siteThetaPlusCircleCurve_apply]
    have hnorm : ‖blochVecL2 ((s : ℂ) • sigmaZ)‖ = 1 := by
      have hsq : ‖blochVecL2 ((s : ℂ) • sigmaZ)‖ ^ 2 = 1 := by
        rw [normSq_blochVecL2_eq, blochVec_smul_unit, sigmaZ_def, blochVec_pauli]
        rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
      nlinarith [norm_nonneg (blochVecL2 ((s : ℂ) • sigmaZ))]
    have hbv (i : Fin 3) :
        blochVec ((unitBlochLoop (sigmaZGappedLoopSiteThetaPlus s)).toContinuousMap
          (Circle.exp k.1)) i = (s : ℝ) * (![0, 0, 1] i) := by
      rw [blochVec_unitBlochLoop_apply, sigmaZGappedLoopSiteThetaPlus_def, constBlochLoop_apply,
        hnorm, inv_one, one_mul, blochVec_smul_unit, sigmaZ_def, blochVec_pauli, Pi.smul_apply,
        smul_eq_mul]
    have hl : siteThetaPlusUnitLambda (sigmaZGappedLoopSiteThetaPlus s) k.1 = 0 := by
      rw [siteThetaPlusUnitLambda_def, siteThetaPlusLambda_def, hbv 0, hbv 1]; simp
    rw [hbv 2, hl]; rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact siteThetaPlusSign_eq_pow_of_lift _ (α := ContinuousMap.const _ 0)
      (fun k ↦ by simp [hcurve]) (by simp : (0 : ℝ) + 0 = (0 : ℤ) * (2 * Real.pi))
  · exact siteThetaPlusSign_eq_pow_of_lift _ (α := ContinuousMap.const _ Real.pi) (m := 1)
      (fun k ↦ by simp [hcurve, circle_exp_pi_eq_neg_one]) (by simp; ring)

/-- `siteThetaPlusSign (sigmaZ) = 1`. -/
theorem siteThetaPlusSign_sigmaZ : siteThetaPlusSign (sigmaZGappedLoopSiteThetaPlus 1) = 1 :=
  siteThetaPlusSign_sigmaZGappedLoop 1

/-- `siteThetaPlusSign (-sigmaZ) = -1`. -/
theorem siteThetaPlusSign_neg_sigmaZ :
    siteThetaPlusSign (sigmaZGappedLoopSiteThetaPlus (-1)) = -1 :=
  siteThetaPlusSign_sigmaZGappedLoop (-1)

/-- Every `S ∘ Θ_+` loop is `.siteThetaPlus`-homotopic to `(siteThetaPlusSign H : ℂ) • σ_z`. -/
theorem gappedSymmHomotopic_siteThetaPlus_signedSigmaZ (H : GappedSymmLoop .siteThetaPlus) :
    GappedSymmHomotopic .siteThetaPlus H
      (sigmaZGappedLoopSiteThetaPlus (siteThetaPlusSign H)) := by
  obtain ⟨α₀, hα₀⟩ := exists_iccPi_lift_of_siteThetaPlus H
  obtain ⟨m, hm⟩ := exists_sum_int_of_iccPi_lift hα₀
  have hsgn : siteThetaPlusSign H = (-1 : ℤˣ) ^ m := siteThetaPlusSign_eq_pow_of_lift H hα₀ hm
  let q : ℤ := m / 2; let r : ℤ := m % 2
  have hqr : m = 2 * q + r := (Int.mul_ediv_add_emod m 2).symm
  have hsgn_r : siteThetaPlusSign H = (-1 : ℤˣ) ^ r := by
    rw [hsgn, hqr, add_comm, neg_one_zpow_add_two_mul]
  let α : Set.Icc (-Real.pi) Real.pi → ℝ := fun k ↦ α₀ k - (q : ℝ) * (2 * Real.pi)
  have hα_exp : ∀ k, Circle.exp (α k) = siteThetaPlusCircleCurve H k := fun k ↦ by
    rw [show α k = α₀ k + (-q : ℤ) * (2 * Real.pi) by dsimp [α]; push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hα₀ k]
  have hα_sum : α ⟨Real.pi, pi_mem_iccPi⟩ + α ⟨-Real.pi, neg_pi_mem_iccPi⟩ =
      r * (2 * Real.pi) := by
    have hqr' : (m : ℝ) = 2 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr
    dsimp [α]; linear_combination hm + (2 * Real.pi) * hqr'
  let θ : unitInterval × Set.Icc (-Real.pi) Real.pi → ℝ := fun p ↦
    (1 - (p.1 : ℝ)) * α p.2 + (p.1 : ℝ) * (r * Real.pi)
  have hθ_cont : Continuous θ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((α₀.continuous.sub continuous_const).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  let F : C(unitInterval × Set.Icc (-Real.pi) Real.pi, Matrix (Fin 2) (Fin 2) ℂ) :=
    { toFun := fun p ↦ TauCeti.pauli ![Real.sin (θ p) * Real.cos (p.2.1 / 2),
        Real.sin (θ p) * Real.sin (p.2.1 / 2), Real.cos (θ p)]
      continuous_toFun := continuous_pauli_comp <| continuous_pi fun i ↦ by
        fin_cases i
        · exact (Real.continuous_sin.comp hθ_cont).mul
            (Real.continuous_cos.comp ((continuous_subtype_val.comp continuous_snd).div_const 2))
        · exact (Real.continuous_sin.comp hθ_cont).mul
            (Real.continuous_sin.comp ((continuous_subtype_val.comp continuous_snd).div_const 2))
        · exact Real.continuous_cos.comp hθ_cont }
  have hFbdy (s : unitInterval) :
      F (s, ⟨-Real.pi, neg_pi_mem_iccPi⟩) = F (s, ⟨Real.pi, pi_mem_iccPi⟩) := by
    have hexp : Circle.exp (θ (s, ⟨-Real.pi, neg_pi_mem_iccPi⟩)) =
        Circle.exp (-θ (s, ⟨Real.pi, pi_mem_iccPi⟩)) := by
      rw [show θ (s, ⟨-Real.pi, neg_pi_mem_iccPi⟩) = r * (2 * Real.pi) -
          θ (s, ⟨Real.pi, pi_mem_iccPi⟩) by dsimp [θ]; linear_combination (1 - (s : ℝ)) * hα_sum,
        Circle.exp_sub, Circle.exp_int_mul_two_pi, one_div, ← Circle.exp_neg]
    have hcos := congrArg (fun z : Circle ↦ (z : ℂ).re) hexp
    have hsin := congrArg (fun z : Circle ↦ (z : ℂ).im) hexp
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg] at hcos hsin
    dsimp [F]; refine congrArg TauCeti.pauli ?_; ext i; fin_cases i
    · simp [neg_div, Real.cos_pi_div_two]
    · simp [neg_div, Real.sin_pi_div_two, hsin]
    · exact hcos
  have hF0 (k : Set.Icc (-Real.pi) Real.pi) :
      F (0, k) = (unitBlochLoop H).toContinuousMap (iccPiToCircle k) := by
    have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) (hα_exp k)
    have him := congrArg (fun z : Circle ↦ (z : ℂ).im) (hα_exp k)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      coe_siteThetaPlusCircleCurve_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add] at hre him
    have hxy := siteThetaPlus_blochXY_eq (unitBlochLoop H) k.1
    rw [unitBlochLoop_apply, iccPiToCircle_apply, ← blochVec_unitBlochLoop H (Circle.exp k.1)]
    dsimp [F]; refine congrArg TauCeti.pauli ?_; ext i; fin_cases i <;>
      simp [θ, hre, him, siteThetaPlusUnitLambda_def, ← hxy.1, ← hxy.2]
  have hF1 (k : Set.Icc (-Real.pi) Real.pi) :
      F (1, k) = (sigmaZGappedLoopSiteThetaPlus (siteThetaPlusSign H)).toContinuousMap
        (iccPiToCircle k) := by
    dsimp [F]; rw [show θ (1, k) = r * Real.pi by simp [θ], sigmaZGappedLoopSiteThetaPlus_def,
      constBlochLoop_apply, hsgn_r]
    rcases Int.emod_two_eq_zero_or_one m with hr0 | hr1
    · rw [show r = 0 from hr0]; simp [sigmaZ_def]
    · rw [show r = 1 from hr1]; simp only [Int.cast_one, one_mul, Real.sin_pi, zero_mul,
        Real.cos_pi, zpow_one, Units.val_neg, Units.val_one, Int.cast_neg, neg_smul, one_smul,
        sigmaZ_def]
      ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply]
  refine gappedSymmHomotopic_trans (gappedSymmHomotopic_unitBlochLoop H) ?_
  rw [gappedSymmHomotopic_iff]; refine descendHomotopyWithFromIccPi F hFbdy hF0 hF1 fun s ↦ ⟨?_, ?_⟩
  · rw [isGappedBlochLoop_def]; intro w; obtain ⟨k, rfl⟩ := iccPiToCircle_surjective w
    rw [descendFromIccPi_apply]; dsimp [F]; rw [isGappedHermitian_pauli]; intro h0
    have h00 := congrFun h0 0; have h01 := congrFun h0 1; have h02 := congrFun h0 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
      at h00 h01 h02
    have hsin : Real.sin (θ (s, k)) ^ 2 = 0 := by
      have hcs := Real.cos_sq_add_sin_sq (k.1 / 2)
      linear_combination -(Real.sin (θ (s, k)) ^ 2) * hcs +
        (Real.sin (θ (s, k)) * Real.cos (k.1 / 2)) * h00 +
        (Real.sin (θ (s, k)) * Real.sin (k.1 / 2)) * h01
    have h2 := Real.cos_sq_add_sin_sq (θ (s, k)); rw [h02, hsin] at h2; norm_num at h2
  · rw [satisfiesSymmetry_siteThetaPlus_iff fun w ↦ by
      obtain ⟨k, rfl⟩ := iccPiToCircle_surjective w
      rw [descendFromIccPi_apply]; exact TauCeti.isHermitian_pauli _]
    intro w; obtain ⟨k, rfl⟩ := iccPiToCircle_surjective w
    rw [descendFromIccPi_apply]; dsimp [F]; rw [blochVec_pauli, iccPiToCircle_apply, Circle.coe_exp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
    have hL : (Real.sin (θ (s, k)) : ℂ) * Real.cos (k.1 / 2) +
        (Real.sin (θ (s, k)) : ℂ) * Real.sin (k.1 / 2) * I =
        (Real.sin (θ (s, k)) : ℂ) * Complex.exp (((k.1 / 2 : ℝ) : ℂ) * I) := by
      rw [Complex.exp_ofReal_mul_I]; ring
    have hR : (Real.sin (θ (s, k)) : ℂ) * Real.cos (k.1 / 2) -
        (Real.sin (θ (s, k)) : ℂ) * Real.sin (k.1 / 2) * I =
        (Real.sin (θ (s, k)) : ℂ) * Complex.exp (((-(k.1 / 2) : ℝ) : ℂ) * I) := by
      rw [Complex.exp_ofReal_mul_I]
      simp only [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg]; ring
    rw [hL, hR, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Equivalence classifying `.siteThetaPlus` homotopy phase classes by `ℤˣ`. -/
noncomputable def equiv_homotopyPhaseClass_siteThetaPlus :
    HomotopyPhaseClass .siteThetaPlus ≃ ℤˣ where
  toFun := HomotopyPhaseClass.lift siteThetaPlusSign fun _ _ ↦
    siteThetaPlusSign_eq_of_gappedSymmHomotopic
  invFun s := HomotopyPhaseClass.mk (sigmaZGappedLoopSiteThetaPlus s)
  left_inv q := by
    induction q using HomotopyPhaseClass.ind with
    | h H => simp [gappedSymmHomotopic_symm (gappedSymmHomotopic_siteThetaPlus_signedSigmaZ H)]
  right_inv s := by simp

@[simp] theorem equiv_homotopyPhaseClass_siteThetaPlus_apply (H : GappedSymmLoop .siteThetaPlus) :
    equiv_homotopyPhaseClass_siteThetaPlus (HomotopyPhaseClass.mk H) = siteThetaPlusSign H := by
  unfold equiv_homotopyPhaseClass_siteThetaPlus; simp

@[simp] theorem equiv_homotopyPhaseClass_siteThetaPlus_symm_apply (s : ℤˣ) :
    equiv_homotopyPhaseClass_siteThetaPlus.symm s =
      HomotopyPhaseClass.mk (sigmaZGappedLoopSiteThetaPlus s) := by
  unfold equiv_homotopyPhaseClass_siteThetaPlus; rfl

/-- Every `.siteThetaPlus` homotopy phase class is uniquely represented by `+σ_z` or `-σ_z`. -/
theorem homotopyPhaseClass_siteThetaPlus_eq_two_reps :
    (∀ q : HomotopyPhaseClass .siteThetaPlus,
      q = HomotopyPhaseClass.mk (sigmaZGappedLoopSiteThetaPlus 1) ∨
        q = HomotopyPhaseClass.mk (sigmaZGappedLoopSiteThetaPlus (-1))) ∧
      HomotopyPhaseClass.mk (sigmaZGappedLoopSiteThetaPlus 1) ≠
        HomotopyPhaseClass.mk (sigmaZGappedLoopSiteThetaPlus (-1)) := by
  refine ⟨fun q ↦ ?_, fun h ↦ absurd (equiv_homotopyPhaseClass_siteThetaPlus.symm.injective h)
    (by decide)⟩
  obtain ⟨s, rfl⟩ := equiv_homotopyPhaseClass_siteThetaPlus.symm.surjective q
  rcases Int.units_eq_one_or s with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### Symmetrically closed `S ∘ Θ_+` world-lines and winding parity -/

private noncomputable def iccPiParam : C(unitInterval, Set.Icc (-Real.pi) Real.pi) where
  toFun t := ⟨(2 * (t : ℝ) - 1) * Real.pi,
    ⟨by nlinarith [t.2.1, Real.pi_pos], by nlinarith [t.2.2, Real.pi_pos]⟩⟩
  continuous_toFun := Continuous.subtype_mk
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const) _

private lemma iccPiParam_zero : iccPiParam 0 = ⟨-Real.pi, neg_pi_mem_iccPi⟩ := by
  ext; simp [iccPiParam]
private lemma iccPiParam_one : iccPiParam 1 = ⟨Real.pi, pi_mem_iccPi⟩ := by
  ext; dsimp [iccPiParam]; norm_num

/-- The open world-line path `(z_k, λ_k)` on `Circle` as `k` runs from `-π` to `π`. -/
noncomputable def siteThetaPlusCurvePath (H : GappedSymmLoop .siteThetaPlus) :
    Path (siteThetaPlusCircleCurve H ⟨-Real.pi, neg_pi_mem_iccPi⟩)
      (siteThetaPlusCircleCurve H ⟨Real.pi, pi_mem_iccPi⟩) where
  toContinuousMap := (siteThetaPlusCircleCurve H).comp iccPiParam
  source' := by simp [iccPiParam_zero]
  target' := by simp [iccPiParam_one]

/-- Close a `S ∘ Θ_+` world-line curve symmetrically to `(1, 0) ∈ Circle` (the `+z` axis) using
a path `p` from `1` to `u(-π)` and its mirror `p⁻¹` from `u(π)` to `1`. -/
noncomputable def siteThetaPlusClosedLoop (H : GappedSymmLoop .siteThetaPlus)
    (p : Path (1 : Circle) (siteThetaPlusCircleCurve H ⟨-Real.pi, neg_pi_mem_iccPi⟩)) :
    C(Circle, Circle) :=
  ((p.trans (siteThetaPlusCurvePath H)).trans
    (p.symm.inv.cast (by rw [siteThetaPlusCircleCurve_neg_pi_eq_inv_pi, inv_inv])
      inv_one.symm)).toCircle

theorem siteThetaPlusClosedLoop_def (H : GappedSymmLoop .siteThetaPlus)
    (p : Path (1 : Circle) (siteThetaPlusCircleCurve H ⟨-Real.pi, neg_pi_mem_iccPi⟩)) :
    siteThetaPlusClosedLoop H p = ((p.trans (siteThetaPlusCurvePath H)).trans (p.symm.inv.cast
      (by rw [siteThetaPlusCircleCurve_neg_pi_eq_inv_pi, inv_inv]) inv_one.symm)).toCircle := by
  unfold siteThetaPlusClosedLoop; rfl

private lemma angleChange_mirror {u v : Circle} (p : Path (1 : Circle) u) (h : v = u⁻¹) :
    Circle.angleChange (p.symm.inv.cast h inv_one.symm) = Circle.angleChange p := by
  rw [Circle.angleChange_congr (p.symm.inv.cast h inv_one.symm) p.symm.inv (fun _ ↦ rfl),
    Circle.angleChange_inv, Circle.angleChange_symm, neg_neg]

/-- Symmetrically closing a `S ∘ Θ_+` world-line yields a closed circle map whose `circleDegree`
is congruent mod `2` to `(α(π) + α(-π)) / (2π)`, and determines `siteThetaPlusSign H`. -/
theorem circleDegree_siteThetaPlusClosedLoop_mod_two (H : GappedSymmLoop .siteThetaPlus)
    (p : Path (1 : Circle) (siteThetaPlusCircleCurve H ⟨-Real.pi, neg_pi_mem_iccPi⟩))
    {α : C(Set.Icc (-Real.pi) Real.pi, ℝ)}
    (hα : ∀ k, Circle.exp (α k) = siteThetaPlusCircleCurve H k)
    {m : ℤ} (hm : α ⟨Real.pi, pi_mem_iccPi⟩ + α ⟨-Real.pi, neg_pi_mem_iccPi⟩ =
      m * (2 * Real.pi)) :
    (siteThetaPlusClosedLoop H p).circleDegree % 2 = m % 2 ∧
      (-1 : ℤˣ) ^ (siteThetaPlusClosedLoop H p).circleDegree = siteThetaPlusSign H := by
  let uPath := siteThetaPlusCurvePath H
  let pM : Path (siteThetaPlusCircleCurve H ⟨Real.pi, pi_mem_iccPi⟩) 1 :=
    p.symm.inv.cast (by rw [siteThetaPlusCircleCurve_neg_pi_eq_inv_pi, inv_inv]) inv_one.symm
  have hu : Circle.angleChange uPath =
      α ⟨Real.pi, pi_mem_iccPi⟩ - α ⟨-Real.pi, neg_pi_mem_iccPi⟩ := by
    refine (Circle.angleChange_eq_sub uPath (α.continuous.comp iccPiParam.continuous) fun t ↦
      by simpa [uPath, siteThetaPlusCurvePath] using hα (iccPiParam t)).trans ?_
    simp [iccPiParam_zero, iccPiParam_one]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (show Circle.exp (Circle.angleChange p) =
      Circle.exp (α ⟨-Real.pi, neg_pi_mem_iccPi⟩) by rw [Circle.exp_angleChange, div_one, hα])
  have htot : Circle.angleChange ((p.trans uPath).trans pM) =
      ((m + 2 * k : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Circle.angleChange_trans, Circle.angleChange_trans, hu, angleChange_mirror, hk]
    push_cast; linarith [hm]
  have hdeg_eq : (siteThetaPlusClosedLoop H p).circleDegree = m + 2 * k := by
    have hmul : ((siteThetaPlusClosedLoop H p).circleDegree : ℝ) * (2 * Real.pi) =
        ((m + 2 * k : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [siteThetaPlusClosedLoop_def, ContinuousMap.circleDegree_toCircle,
        ← Circle.angleChange_eq_degree_mul]; exact htot
    exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
  rw [hdeg_eq, siteThetaPlusSign_eq_pow_of_lift H hα hm, neg_one_zpow_add_two_mul]
  exact ⟨by omega, rfl⟩

/-- Changing the closing path `p` by a loop of winding `n` shifts the closed loop's degree by
`2 * n` (leaving its parity invariant). -/
theorem circleDegree_siteThetaPlusClosedLoop_add_two_mul (H : GappedSymmLoop .siteThetaPlus)
    (p q : Path (1 : Circle) (siteThetaPlusCircleCurve H ⟨-Real.pi, neg_pi_mem_iccPi⟩)) :
    (siteThetaPlusClosedLoop H q).circleDegree =
      (siteThetaPlusClosedLoop H p).circleDegree + 2 * Circle.degree (q.trans p.symm) := by
  have hmul : ((siteThetaPlusClosedLoop H q).circleDegree : ℝ) * (2 * Real.pi) =
      (((siteThetaPlusClosedLoop H p).circleDegree +
        2 * Circle.degree (q.trans p.symm) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [siteThetaPlusClosedLoop_def, siteThetaPlusClosedLoop_def,
      ContinuousMap.circleDegree_toCircle, ContinuousMap.circleDegree_toCircle]
    push_cast; rw [add_mul, mul_assoc, ← Circle.angleChange_eq_degree_mul,
      ← Circle.angleChange_eq_degree_mul, ← Circle.angleChange_eq_degree_mul,
      Circle.angleChange_trans, Circle.angleChange_trans, Circle.angleChange_trans,
      Circle.angleChange_trans, Circle.angleChange_trans, Circle.angleChange_symm,
      angleChange_mirror, angleChange_mirror]; ring
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul

end Papers.arxiv_2212_07529
