module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02589.Circuit
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QMC Bloch Frames, Overlap Phase, and Fixed-Axis Circuit Identity (`arXiv:2209.02589`, Section 4.2)

This module constructs the canonical right-handed orthonormal Bloch frames
`(blochBasis1 v, blochBasis2 v, v)`, the `AddCircle (2 * π)`-parameterized random orthogonal Pauli
axes and product Haar measure `qmcAngleMeasure`, the exact complex overlap formula `qmcOverlap_eq`
and `SO(3)` coupling identities, the sign rule `qmcEdgeSign` (`main.tex:318`), the QMC circuit
state `qmcCircuitState`, and the exact fixed-axis edge energy formula `qmc_circuit_energy_fixed`.
-/

public section

open Matrix Complex Finset MeasureTheory
open scoped ComplexConjugate

namespace Papers.arxiv_2209_02589
/-! ### Trigonometric functions on `AddCircle (2 * Real.pi)` and product Haar measure -/

/-- `Real.cos` lifted to `AddCircle (2 * Real.pi)`. -/
noncomputable def cosCircle (x : AddCircle (2 * Real.pi)) : ℝ :=
  Real.cos_periodic.lift x

/-- `Real.sin` lifted to `AddCircle (2 * Real.pi)`. -/
noncomputable def sinCircle (x : AddCircle (2 * Real.pi)) : ℝ :=
  Real.sin_periodic.lift x

theorem cosCircle_coe (x : ℝ) : cosCircle (x : AddCircle (2 * Real.pi)) = Real.cos x := by
  unfold cosCircle
  exact Real.cos_periodic.lift_coe x

theorem sinCircle_coe (x : ℝ) : sinCircle (x : AddCircle (2 * Real.pi)) = Real.sin x := by
  unfold sinCircle
  exact Real.sin_periodic.lift_coe x

theorem continuous_cosCircle : Continuous cosCircle :=
  Real.continuous_cos.quotient_lift _

theorem continuous_sinCircle : Continuous sinCircle :=
  Real.continuous_sin.quotient_lift _

theorem cosCircle_sq_add_sinCircle_sq (x : AddCircle (2 * Real.pi)) :
    cosCircle x ^ 2 + sinCircle x ^ 2 = 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [cosCircle_coe, sinCircle_coe]
    exact Real.cos_sq_add_sin_sq t

theorem cosCircle_add (x y : AddCircle (2 * Real.pi)) :
    cosCircle (x + y) = cosCircle x * cosCircle y - sinCircle x * sinCircle y := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      change cosCircle ((a + b : ℝ) : AddCircle (2 * Real.pi)) = _
      rw [cosCircle_coe, cosCircle_coe, cosCircle_coe, sinCircle_coe, sinCircle_coe]
      exact Real.cos_add a b

theorem sinCircle_add (x y : AddCircle (2 * Real.pi)) :
    sinCircle (x + y) = sinCircle x * cosCircle y + cosCircle x * sinCircle y := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      change sinCircle ((a + b : ℝ) : AddCircle (2 * Real.pi)) = _
      rw [sinCircle_coe, sinCircle_coe, sinCircle_coe, cosCircle_coe, cosCircle_coe]
      exact Real.sin_add a b

theorem cosCircle_sub (x y : AddCircle (2 * Real.pi)) :
    cosCircle (x - y) = cosCircle x * cosCircle y + sinCircle x * sinCircle y := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      change cosCircle ((a - b : ℝ) : AddCircle (2 * Real.pi)) = _
      rw [cosCircle_coe, cosCircle_coe, cosCircle_coe, sinCircle_coe, sinCircle_coe]
      exact Real.cos_sub a b

theorem sinCircle_sub (x y : AddCircle (2 * Real.pi)) :
    sinCircle (x - y) = sinCircle x * cosCircle y - cosCircle x * sinCircle y := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      change sinCircle ((a - b : ℝ) : AddCircle (2 * Real.pi)) = _
      rw [sinCircle_coe, sinCircle_coe, sinCircle_coe, cosCircle_coe, cosCircle_coe]
      exact Real.sin_sub a b

theorem cosCircle_add_pi (x : AddCircle (2 * Real.pi)) :
    cosCircle (x + (Real.pi : AddCircle (2 * Real.pi))) = -cosCircle x := by
  rw [cosCircle_add, cosCircle_coe, sinCircle_coe, Real.cos_pi, Real.sin_pi]
  ring

theorem sinCircle_add_pi (x : AddCircle (2 * Real.pi)) :
    sinCircle (x + (Real.pi : AddCircle (2 * Real.pi))) = -sinCircle x := by
  rw [sinCircle_add, cosCircle_coe, sinCircle_coe, Real.cos_pi, Real.sin_pi]
  ring

/-- The product uniform probability measure on `V → AddCircle (2 * Real.pi)`, representing
independent uniformly random transverse axes `\vec{n}_k ⊥ \vec{v}_k` at every vertex `k ∈ V`. -/
noncomputable def qmcAngleMeasure (V : Type*) [Fintype V] :
    Measure (V → AddCircle (2 * Real.pi)) :=
  Measure.pi fun _ : V ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩

theorem qmcAngleMeasure_eq_pi (V : Type*) [Fintype V] :
    qmcAngleMeasure V =
      Measure.pi fun _ : V ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ := by rfl

instance instIsProbabilityMeasureQmcAngleMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (qmcAngleMeasure V) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  change IsProbabilityMeasure (Measure.pi fun _ : V ↦ AddCircle.haarAddCircle)
  infer_instance

theorem measurePreserving_add_right_qmcAngleMeasure {V : Type*} [Fintype V]
    (c : V → AddCircle (2 * Real.pi)) :
    MeasurePreserving (fun φ : V → AddCircle (2 * Real.pi) ↦ φ + c)
      (qmcAngleMeasure V) (qmcAngleMeasure V) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmeas : Measurable (fun φ : V → AddCircle (2 * Real.pi) ↦ φ + c) :=
    continuous_id.add continuous_const |>.measurable
  refine ⟨hmeas, ?_⟩
  have hpi := Measure.pi_map_pi (μ := fun _ : V ↦ (AddCircle.haarAddCircle :
      Measure (AddCircle (2 * Real.pi))))
    (f := fun k y ↦ y + c k)
    (fun k ↦ (continuous_id.add continuous_const).measurable.aemeasurable)
  change (Measure.pi fun _ : V ↦ (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))).map
      (fun φ k ↦ φ k + c k) = _
  rw [hpi]
  congr 1
  funext k
  exact (measurePreserving_add_right AddCircle.haarAddCircle (c k)).map_eq

theorem integral_add_right_qmcAngleMeasure {V : Type*} [Fintype V]
    (c : V → AddCircle (2 * Real.pi)) (f : (V → AddCircle (2 * Real.pi)) → ℝ) :
    ∫ φ, f (φ + c) ∂qmcAngleMeasure V = ∫ φ, f φ ∂qmcAngleMeasure V := by
  have hmp := measurePreserving_add_right_qmcAngleMeasure c
  simpa using hmp.integral_comp (MeasurableEquiv.addRight c).measurableEmbedding f

theorem integral_eq_zero_of_shift_neg_qmcAngleMeasure {V : Type*} [Fintype V]
    (c : V → AddCircle (2 * Real.pi)) {f : (V → AddCircle (2 * Real.pi)) → ℝ}
    (hf : ∀ φ, f (φ + c) = -f φ) :
    ∫ φ, f φ ∂qmcAngleMeasure V = 0 := by
  have h1 : ∫ φ, f (φ + c) ∂qmcAngleMeasure V = ∫ φ, f φ ∂qmcAngleMeasure V :=
    integral_add_right_qmcAngleMeasure c f
  have h2 : ∫ φ, f (φ + c) ∂qmcAngleMeasure V = -(∫ φ, f φ ∂qmcAngleMeasure V) := by
    simp_rw [hf]
    exact integral_neg f
  linarith

/-- Average of `|sin x|` over the uniform circle `AddCircle (2 * Real.pi)` equals `2 / π`. -/
theorem integral_abs_sinCircle_haar :
    ∫ x : AddCircle (2 * Real.pi), |sinCircle x|
      ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) = 2 / Real.pi := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul]
  have hpre := AddCircle.integral_preimage (T := 2 * Real.pi) (t := 0) (fun x ↦ |sinCircle x|)
  rw [← hpre, zero_add]
  have hint_eq : ∫ a in Set.Ioc (0 : ℝ) (2 * Real.pi), |sinCircle (a : AddCircle (2 * Real.pi))| =
      ∫ a in (0 : ℝ)..(2 * Real.pi), |Real.sin a| := by
    rw [intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun a _ ↦ ?_
    rw [sinCircle_coe]
  rw [hint_eq]
  have hsplit : ∫ a in (0 : ℝ)..(2 * Real.pi), |Real.sin a| =
      (∫ a in (0 : ℝ)..Real.pi, |Real.sin a|) +
        (∫ a in Real.pi..(2 * Real.pi), |Real.sin a|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sin.abs.intervalIntegrable 0 Real.pi)
      (Real.continuous_sin.abs.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have h1 : ∫ a in (0 : ℝ)..Real.pi, |Real.sin a| = 2 := by
    have hcongr : ∫ a in (0 : ℝ)..Real.pi, |Real.sin a| = ∫ a in (0 : ℝ)..Real.pi, Real.sin a := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt Real.pi_pos)] at hx
      exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx)
    rw [hcongr, integral_sin]
    norm_num
  have h2 : ∫ a in Real.pi..(2 * Real.pi), |Real.sin a| = 2 := by
    have hcongr : ∫ a in Real.pi..(2 * Real.pi), |Real.sin a| =
        ∫ a in Real.pi..(2 * Real.pi), (-Real.sin a) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      have hle : Real.sin x ≤ 0 := by
        have hsub : x - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hs := Real.sin_nonneg_of_mem_Icc hsub
        rw [Real.sin_sub_pi] at hs
        linarith
      exact abs_of_nonpos hle
    rw [hcongr, intervalIntegral.integral_neg, integral_sin]
    norm_num
  rw [hsplit, h1, h2]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

/-- For distinct vertices `i ≠ j` and any phase offset `δ`, the uniform expectation of
`|sin(φ_i + φ_j + δ)|` equals `2 / π`. -/
theorem integral_abs_sinCircle_add_qmcAngleMeasure {V : Type*} [Fintype V]
    {i j : V} (hij : i ≠ j) (δ : AddCircle (2 * Real.pi)) :
    ∫ φ, |sinCircle (φ i + φ j + δ)| ∂qmcAngleMeasure V = 2 / Real.pi := by
  classical
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let μ0 : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let p : V → Prop := fun k ↦ k = i
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (μ := fun _ : V ↦ μ0) p
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ AddCircle (2 * Real.pi)) p
  let g : (Subtype p → AddCircle (2 * Real.pi)) ×
      ({k // ¬ p k} → AddCircle (2 * Real.pi)) → ℝ :=
    fun q ↦ |sinCircle (q.1 ⟨i, rfl⟩ + q.2 ⟨j, hij.symm⟩ + δ)|
  have hcomp : ∀ φ : V → AddCircle (2 * Real.pi),
      |sinCircle (φ i + φ j + δ)| = g (e φ) := fun _ ↦ rfl
  simp_rw [hcomp]
  change ∫ φ, g (e φ) ∂(Measure.pi fun _ : V ↦ μ0) = 2 / Real.pi
  rw [hmp.integral_comp e.measurableEmbedding g]
  have hg_int : Integrable g ((Measure.pi fun _ : Subtype p ↦ μ0).prod
      (Measure.pi fun _ : {k // ¬ p k} ↦ μ0)) := by
    have hcont : Continuous g := by
      unfold g
      exact continuous_abs.comp (continuous_sinCircle.comp
        (((continuous_apply (⟨i, rfl⟩ : Subtype p)).comp continuous_fst).add
          ((continuous_apply (⟨j, hij.symm⟩ : {k // ¬ p k})).comp continuous_snd) |>.add
          continuous_const))
    exact Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
      simp only [g, Real.norm_eq_abs, abs_abs]
      induction (q.1 ⟨i, rfl⟩ + q.2 ⟨j, hij.symm⟩ + δ) using QuotientAddGroup.induction_on with
      | H t => rw [sinCircle_coe]; exact Real.abs_sin_le_one t)
  have hFub :
      ∫ q, g q ∂((Measure.pi fun _ : Subtype p ↦ μ0).prod (Measure.pi fun _ : {k // ¬ p k} ↦ μ0)) =
      ∫ y, ∫ x, g (x, y) ∂(Measure.pi fun _ : Subtype p ↦ μ0)
        ∂(Measure.pi fun _ : {k // ¬ p k} ↦ μ0) :=
    MeasureTheory.integral_prod_symm g hg_int
  trans (∫ y, ∫ x, g (x, y) ∂(Measure.pi fun _ : Subtype p ↦ μ0)
      ∂(Measure.pi fun _ : {k // ¬ p k} ↦ μ0))
  · convert hFub
  have hinner (y : {k // ¬ p k} → AddCircle (2 * Real.pi)) :
      ∫ x, g (x, y) ∂(Measure.pi fun _ : Subtype p ↦ μ0) = 2 / Real.pi := by
    let u : (Subtype p → AddCircle (2 * Real.pi)) ≃ᵐ AddCircle (2 * Real.pi) :=
      MeasurableEquiv.piUnique (fun _ : Subtype p ↦ AddCircle (2 * Real.pi))
    have hmpu : MeasurePreserving u (Measure.pi fun _ : Subtype p ↦ μ0) μ0 := by
      refine ⟨u.measurable, ?_⟩
      simp [u, MeasurableEquiv.piUnique, Measure.pi_map_eval]
    let hfun : AddCircle (2 * Real.pi) → ℝ := fun z ↦ |sinCircle (z + (y ⟨j, hij.symm⟩ + δ))|
    have hpt : ∀ x, g (x, y) = hfun (u x) := fun x ↦ by
      simp only [g, hfun, u, MeasurableEquiv.piUnique, add_assoc]
      rfl
    simp_rw [hpt]
    rw [hmpu.integral_comp u.measurableEmbedding hfun]
    have hshift := (measurePreserving_add_right μ0 (y ⟨j, hij.symm⟩ + δ)).integral_comp
      (MeasurableEquiv.addRight (y ⟨j, hij.symm⟩ + δ)).measurableEmbedding
      (fun z ↦ |sinCircle z|)
    simpa [hfun, μ0] using hshift.trans integral_abs_sinCircle_haar
  simp_rw [hinner]
  simp

/-! ### Canonical Bloch frames and random orthogonal axes -/

/-- First canonical unit vector orthogonal to a unit Bloch vector `v ∈ S²`. -/
noncomputable def blochBasis1 (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if |v 0| ≤ 1 / 2 then
    let r := Real.sqrt (v 1 ^ 2 + v 2 ^ 2)
    ![0, -v 2 / r, v 1 / r]
  else
    let r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
    ![-v 1 / r, v 0 / r, 0]

/-- Second canonical unit vector orthogonal to `v` and `blochBasis1 v`, making
`(blochBasis1 v, blochBasis2 v, v)` right-handed. -/
noncomputable def blochBasis2 (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 v (blochBasis1 v)

theorem blochBasis1_of_abs_le {v : Fin 3 → ℝ} (h : |v 0| ≤ 1 / 2) :
    blochBasis1 v = ![0, -v 2 / Real.sqrt (v 1 ^ 2 + v 2 ^ 2),
      v 1 / Real.sqrt (v 1 ^ 2 + v 2 ^ 2)] := by
  unfold blochBasis1
  exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

theorem blochBasis1_of_abs_gt {v : Fin 3 → ℝ} (h : 1 / 2 < |v 0|) :
    blochBasis1 v = ![-v 1 / Real.sqrt (v 0 ^ 2 + v 1 ^ 2),
      v 0 / Real.sqrt (v 0 ^ 2 + v 1 ^ 2), 0] := by
  unfold blochBasis1
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le.mpr h)

theorem blochBasis2_eq_cross3 (v : Fin 3 → ℝ) :
    blochBasis2 v = cross3 v (blochBasis1 v) := by rfl

theorem blochBasis1_dot_self {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    blochBasis1 v ⬝ᵥ blochBasis1 v = 1 := by
  have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hv
  unfold blochBasis1
  split_ifs with h
  · have hpos : 0 < v 1 ^ 2 + v 2 ^ 2 := by
      have h0 : v 0 ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp h
        nlinarith
      linarith
    have hsq : Real.sqrt (v 1 ^ 2 + v 2 ^ 2) ^ 2 = v 1 ^ 2 + v 2 ^ 2 :=
      Real.sq_sqrt (le_of_lt hpos)
    have hrne : Real.sqrt (v 1 ^ 2 + v 2 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hrne]
    nlinarith [hsq]
  · push Not at h
    have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      have h0 : 1 / 4 < v 0 ^ 2 := by
        rcases lt_abs.mp h with h1 | h1 <;> nlinarith
      nlinarith [sq_nonneg (v 1)]
    have hsq : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
      Real.sq_sqrt (le_of_lt hpos)
    have hrne : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hrne]
    nlinarith [hsq]

theorem blochBasis1_dot_v {v : Fin 3 → ℝ} : blochBasis1 v ⬝ᵥ v = 0 := by
  unfold blochBasis1
  split_ifs
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · simp [dotProduct, Fin.sum_univ_three]; ring

theorem blochBasis2_dot_self {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    blochBasis2 v ⬝ᵥ blochBasis2 v = 1 := by
  unfold blochBasis2
  exact cross3_dotProduct_self hv (blochBasis1_dot_self hv)
    (by rw [dotProduct_comm]; exact blochBasis1_dot_v)

theorem blochBasis2_dot_v {v : Fin 3 → ℝ} : blochBasis2 v ⬝ᵥ v = 0 :=
  cross3_dotProduct_left v (blochBasis1 v)

theorem blochBasis2_dot_blochBasis1 {v : Fin 3 → ℝ} :
    blochBasis2 v ⬝ᵥ blochBasis1 v = 0 :=
  cross3_dotProduct_right v (blochBasis1 v)

/-- Random orthogonal unit axis `\vec{n}(v, φ) = cos φ · e_1(v) + sin φ · e_2(v)`. -/
noncomputable def qmcAxisN (v : Fin 3 → ℝ) (φ : AddCircle (2 * Real.pi)) : Fin 3 → ℝ :=
  fun a ↦ cosCircle φ * blochBasis1 v a + sinCircle φ * blochBasis2 v a

/-- Coordinate formula for `qmcAxisN`. -/
theorem qmcAxisN_apply (v : Fin 3 → ℝ) (φ : AddCircle (2 * Real.pi)) (a : Fin 3) :
    qmcAxisN v φ a = cosCircle φ * blochBasis1 v a + sinCircle φ * blochBasis2 v a := by
  rfl

/-- Transverse unit axis `\vec{m}(v, φ) = -sin φ · e_1(v) + cos φ · e_2(v) = v × \vec{n}(v, φ)`. -/
noncomputable def qmcAxisM (v : Fin 3 → ℝ) (φ : AddCircle (2 * Real.pi)) : Fin 3 → ℝ :=
  fun a ↦ -sinCircle φ * blochBasis1 v a + cosCircle φ * blochBasis2 v a

/-- Coordinate formula for `qmcAxisM`. -/
theorem qmcAxisM_apply (v : Fin 3 → ℝ) (φ : AddCircle (2 * Real.pi)) (a : Fin 3) :
    qmcAxisM v φ a = -sinCircle φ * blochBasis1 v a + cosCircle φ * blochBasis2 v a := by
  rfl

theorem qmcAxisN_dot_self {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (φ : AddCircle (2 * Real.pi)) :
    qmcAxisN v φ ⬝ᵥ qmcAxisN v φ = 1 := by
  have h1 := blochBasis1_dot_self hv
  have h2 := blochBasis2_dot_self hv
  have h12 : blochBasis1 v ⬝ᵥ blochBasis2 v = 0 := by
    rw [dotProduct_comm]; exact blochBasis2_dot_blochBasis1
  have hcs := cosCircle_sq_add_sinCircle_sq φ
  simp only [qmcAxisN, dotProduct, Fin.sum_univ_three] at h1 h2 h12 ⊢
  linear_combination cosCircle φ ^ 2 * h1 + sinCircle φ ^ 2 * h2 +
    2 * cosCircle φ * sinCircle φ * h12 + hcs

theorem qmcAxisN_dot_v {v : Fin 3 → ℝ} (φ : AddCircle (2 * Real.pi)) :
    qmcAxisN v φ ⬝ᵥ v = 0 := by
  have h1 : blochBasis1 v ⬝ᵥ v = 0 := blochBasis1_dot_v
  have h2 : blochBasis2 v ⬝ᵥ v = 0 := blochBasis2_dot_v
  simp only [qmcAxisN, dotProduct, Fin.sum_univ_three] at h1 h2 ⊢
  linear_combination cosCircle φ * h1 + sinCircle φ * h2

theorem cross3_v_qmcAxisN {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (φ : AddCircle (2 * Real.pi)) :
    cross3 v (qmcAxisN v φ) = qmcAxisM v φ := by
  have hve1 : cross3 v (blochBasis1 v) = blochBasis2 v := rfl
  have hve2 : cross3 v (blochBasis2 v) = fun a ↦ -blochBasis1 v a := by
    have h1 := cross3_cross3_left hv (by rw [dotProduct_comm]; exact blochBasis1_dot_v)
    ext a
    have ha := congrFun h1 a
    fin_cases a <;> simp [blochBasis2, cross3_eq] at ha ⊢ <;> linarith
  ext a
  have h1a := congrFun hve1 a
  have h2a := congrFun hve2 a
  fin_cases a <;> simp [qmcAxisN, qmcAxisM, cross3_eq] at h1a h2a ⊢ <;>
    linear_combination cosCircle φ * h1a + sinCircle φ * h2a

theorem qmcAxisM_dot_self {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (φ : AddCircle (2 * Real.pi)) :
    qmcAxisM v φ ⬝ᵥ qmcAxisM v φ = 1 := by
  rw [← cross3_v_qmcAxisN hv φ]
  exact cross3_dotProduct_self hv (qmcAxisN_dot_self hv φ)
    (by rw [dotProduct_comm]; exact qmcAxisN_dot_v φ)

theorem qmcAxisM_dot_v {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (φ : AddCircle (2 * Real.pi)) :
    qmcAxisM v φ ⬝ᵥ v = 0 := by
  rw [← cross3_v_qmcAxisN hv φ]
  exact cross3_dotProduct_left v (qmcAxisN v φ)

theorem qmcAxisM_dot_qmcAxisN {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (φ : AddCircle (2 * Real.pi)) :
    qmcAxisM v φ ⬝ᵥ qmcAxisN v φ = 0 := by
  rw [← cross3_v_qmcAxisN hv φ]
  exact cross3_dotProduct_right v (qmcAxisN v φ)

/-- The right-handed Pauli triple `(n·σ, m·σ, v·σ)` for unit Bloch vector `v` and circle angle
`φ`. -/
noncomputable def qmcPauliTriple {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (φ : AddCircle (2 * Real.pi)) : PauliTriple :=
  pauliTripleOfBloch hv (qmcAxisN_dot_self hv φ) (qmcAxisN_dot_v φ)

theorem qmcPauliTriple_P {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (φ : AddCircle (2 * Real.pi)) :
    (qmcPauliTriple hv φ).P = TauCeti.pauli (qmcAxisN v φ) :=
  pauliTripleOfBloch_P hv (qmcAxisN_dot_self hv φ) (qmcAxisN_dot_v φ)

theorem qmcPauliTriple_Q {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (φ : AddCircle (2 * Real.pi)) :
    (qmcPauliTriple hv φ).Q = TauCeti.pauli (qmcAxisM v φ) := by
  rw [qmcPauliTriple, pauliTripleOfBloch_Q, cross3_v_qmcAxisN hv φ]

theorem qmcPauliTriple_V {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (φ : AddCircle (2 * Real.pi)) :
    (qmcPauliTriple hv φ).V = TauCeti.pauli v :=
  pauliTripleOfBloch_V hv (qmcAxisN_dot_self hv φ) (qmcAxisN_dot_v φ)

/-- Single-qubit Pauli expectation `⟨v| (a · σ) |v⟩ = a · v` on `ketOfBloch v`. -/
theorem ketOfBloch_pauli_expect {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (a : Fin 3 → ℝ) :
    star (ketOfBloch v).ofLp ⬝ᵥ (TauCeti.pauli a *ᵥ (ketOfBloch v).ofLp) =
      ((a ⬝ᵥ v : ℝ) : ℂ) := by
  have hreal (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.IsHermitian) :
      star (ketOfBloch v).ofLp ⬝ᵥ (P *ᵥ (ketOfBloch v).ofLp) =
        (stateEnergy P (ketOfBloch v) : ℂ) := by
    have hstar : star (star (ketOfBloch v).ofLp ⬝ᵥ (P *ᵥ (ketOfBloch v).ofLp)) =
        star (ketOfBloch v).ofLp ⬝ᵥ (P *ᵥ (ketOfBloch v).ofLp) := by
      calc
        star (star (ketOfBloch v).ofLp ⬝ᵥ (P *ᵥ (ketOfBloch v).ofLp)) =
            star (P *ᵥ (ketOfBloch v).ofLp) ⬝ᵥ (ketOfBloch v).ofLp := (star_dotProduct _ _).symm
        _ = (star (ketOfBloch v).ofLp ᵥ* Pᴴ) ⬝ᵥ (ketOfBloch v).ofLp := by rw [star_mulVec]
        _ = (star (ketOfBloch v).ofLp ᵥ* P) ⬝ᵥ (ketOfBloch v).ofLp := by rw [hP.eq]
        _ = star (ketOfBloch v).ofLp ⬝ᵥ (P *ᵥ (ketOfBloch v).ofLp) := (dotProduct_mulVec _ _ _).symm
    have him : (star (ketOfBloch v).ofLp ⬝ᵥ (P *ᵥ (ketOfBloch v).ofLp)).im = 0 := by
      have := congrArg Complex.im hstar
      simp only [Complex.star_def, conj_im] at this
      linarith
    exact Complex.ext (stateEnergy_eq_re P (ketOfBloch v)).symm him
  have hb := blochVec_ketOfBloch hv
  have hb0 : stateEnergy pauliX (ketOfBloch v) = v 0 := by
    simpa [blochVec_zero] using congrFun hb 0
  have hb1 : stateEnergy pauliY (ketOfBloch v) = v 1 := by
    simpa [blochVec_one] using congrFun hb 1
  have hb2 : stateEnergy pauliZ (ketOfBloch v) = v 2 := by
    simpa [blochVec_two] using congrFun hb 2
  rw [pauli_eq_linear_comb a]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    hreal pauliX pauliX_isHermitian, hreal pauliY pauliY_isHermitian,
    hreal pauliZ pauliZ_isHermitian, hb0, hb1, hb2]
  simp only [dotProduct, Fin.sum_univ_three]
  push_cast
  ring

/-! ### Overlap identity and `SO(3)` phase parameterization -/

/-- Complex phase overlap `⟨v_i|P_j|v_j⟩⟨v_j|P_i|v_i⟩` (`main.tex:298, 318`). -/
noncomputable def qmcOverlap (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)
    (φ : AddCircle (2 * Real.pi)) (ψ : AddCircle (2 * Real.pi)) : ℂ :=
  (star (ketOfBloch v).ofLp ⬝ᵥ (TauCeti.pauli (qmcAxisN w ψ) *ᵥ (ketOfBloch w).ofLp)) *
  (star (ketOfBloch w).ofLp ⬝ᵥ (TauCeti.pauli (qmcAxisN v φ) *ᵥ (ketOfBloch v).ofLp))

theorem qmcOverlap_symm (v w : Fin 3 → ℝ) (φ ψ : AddCircle (2 * Real.pi)) :
    qmcOverlap v w φ ψ = qmcOverlap w v ψ φ :=
  mul_comm _ _

/-- Density-matrix identity `|v⟩⟨v| = (I + v·σ) / 2` for `ketOfBloch v`. -/
private theorem pureState_ketOfBloch_eq {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    Matrix.vecMulVec (ketOfBloch v).ofLp (star (ketOfBloch v).ofLp) =
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli v) := by
  let ρ := Matrix.vecMulVec (ketOfBloch v).ofLp (star (ketOfBloch v).ofLp)
  have htr (A : Matrix (Fin 2) (Fin 2) ℂ) :
      Matrix.trace (ρ * A) = star (ketOfBloch v).ofLp ⬝ᵥ (A *ᵥ (ketOfBloch v).ofLp) := by
    simp only [ρ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have h1 : Matrix.trace ρ = 1 := by
    have := htr 1
    rw [mul_one, one_mulVec, star_dotProduct_self_eq_norm_sq, norm_ketOfBloch hv] at this
    simpa using this
  have hx : Matrix.trace (ρ * pauliX) = (v 0 : ℂ) := by
    have hpx : pauliX = TauCeti.pauli ![1, 0, 0] := by rw [pauli_eq_linear_comb]; simp
    rw [htr, hpx, ketOfBloch_pauli_expect hv]
    simp [dotProduct, Fin.sum_univ_three]
  have hy : Matrix.trace (ρ * pauliY) = (v 1 : ℂ) := by
    have hpy : pauliY = TauCeti.pauli ![0, 1, 0] := by rw [pauli_eq_linear_comb]; simp
    rw [htr, hpy, ketOfBloch_pauli_expect hv]
    simp [dotProduct, Fin.sum_univ_three]
  have hz : Matrix.trace (ρ * pauliZ) = (v 2 : ℂ) := by
    have hpz : pauliZ = TauCeti.pauli ![0, 0, 1] := by rw [pauli_eq_linear_comb]; simp
    rw [htr, hpz, ketOfBloch_pauli_expect hv]
    simp [dotProduct, Fin.sum_univ_three]
  have hρ_eq : ρ = (1 / 2 : ℂ) • (1 + (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY +
      (v 2 : ℂ) • pauliZ) := by
    have h1' : ρ 0 0 + ρ 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h1
    have hx' : ρ 0 1 + ρ 1 0 = (v 0 : ℂ) := by
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliX_apply] using hx
    have hy' : ρ 0 1 * I + ρ 1 0 * (-I) = (v 1 : ℂ) := by
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliY_apply] using hy
    have hz' : ρ 0 0 + -(ρ 1 1) = (v 2 : ℂ) := by
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliZ_apply] using hz
    have hI2 : I * I = -1 := I_mul_I
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
        pauliX_apply, pauliY_apply, pauliZ_apply, Fin.isValue, ↓reduceIte, Fin.zero_eta,
        Fin.mk_one, zero_ne_one, one_ne_zero]
    · linear_combination (1 / 2 : ℂ) * h1' + (1 / 2 : ℂ) * hz'
    · linear_combination (1 / 2 : ℂ) * hx' - (1 / 2 : ℂ) * I * hy' +
        ((1 / 2 : ℂ) * (ρ 0 1 - ρ 1 0)) * hI2
    · linear_combination (1 / 2 : ℂ) * hx' + (1 / 2 : ℂ) * I * hy' +
        ((1 / 2 : ℂ) * (ρ 1 0 - ρ 0 1)) * hI2
    · linear_combination (1 / 2 : ℂ) * h1' - (1 / 2 : ℂ) * hz'
  change ρ = _
  rw [hρ_eq, pauli_eq_linear_comb v]
  congr 1
  simp only [add_assoc]

/-- Exact algebraic formula for the complex overlap `⟨v|P_w|w⟩⟨w|P_v|v⟩`:
`qmcOverlap v w φ ψ = (1/2) ((n_v · n_w - m_v · m_w) - I * (m_v · n_w + n_v · m_w))`. -/
theorem qmcOverlap_eq {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (φ ψ : AddCircle (2 * Real.pi)) :
    let n1 := qmcAxisN v φ
    let m1 := qmcAxisM v φ
    let n2 := qmcAxisN w ψ
    let m2 := qmcAxisM w ψ
    qmcOverlap v w φ ψ =
      (((n1 ⬝ᵥ n2 - m1 ⬝ᵥ m2) / 2 : ℝ) : ℂ) +
        (((-(m1 ⬝ᵥ n2 + n1 ⬝ᵥ m2) / 2 : ℝ) : ℂ) * I) := by
  intro n1 m1 n2 m2
  let ρ1 := Matrix.vecMulVec (ketOfBloch v).ofLp (star (ketOfBloch v).ofLp)
  let ρ2 := Matrix.vecMulVec (ketOfBloch w).ofLp (star (ketOfBloch w).ofLp)
  have htr : qmcOverlap v w φ ψ =
      Matrix.trace (TauCeti.pauli n1 * ρ1 * (TauCeti.pauli n2 * ρ2)) := by
    simp only [qmcOverlap, ρ1, ρ2, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMulVec_apply, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hprod1 : TauCeti.pauli n1 * ρ1 =
      (1 / 2 : ℂ) • (TauCeti.pauli n1 - I • TauCeti.pauli m1) := by
    rw [show ρ1 = (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli v) from
      pureState_ketOfBloch_eq hv, Matrix.mul_smul, mul_add, mul_one, pauli_mul_pauli_eq n1 v,
      qmcAxisN_dot_v φ, Complex.ofReal_zero, zero_smul, zero_add]
    have hcn : cross3 n1 v = -m1 := by
      dsimp only [n1, m1]
      rw [← cross3_v_qmcAxisN hv φ]
      ext a
      fin_cases a <;> simp [cross3_eq] <;> ring
    rw [hcn, map_neg, smul_neg, sub_eq_add_neg]
  have hprod2 : TauCeti.pauli n2 * ρ2 =
      (1 / 2 : ℂ) • (TauCeti.pauli n2 - I • TauCeti.pauli m2) := by
    rw [show ρ2 = (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli w) from
      pureState_ketOfBloch_eq hw, Matrix.mul_smul, mul_add, mul_one, pauli_mul_pauli_eq n2 w,
      qmcAxisN_dot_v ψ, Complex.ofReal_zero, zero_smul, zero_add]
    have hcn : cross3 n2 w = -m2 := by
      dsimp only [n2, m2]
      rw [← cross3_v_qmcAxisN hw ψ]
      ext a
      fin_cases a <;> simp [cross3_eq] <;> ring
    rw [hcn, map_neg, smul_neg, sub_eq_add_neg]
  have htr_pauli (a b : Fin 3 → ℝ) :
      Matrix.trace (TauCeti.pauli a * TauCeti.pauli b) = (2 * (a ⬝ᵥ b : ℝ) : ℂ) := by
    rw [pauli_mul_pauli_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, TauCeti.trace_pauli]
    simp [smul_eq_mul]
    ring
  rw [htr, hprod1, hprod2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    htr_pauli n1 n2, htr_pauli n1 m2, htr_pauli m1 n2, htr_pauli m1 m2]
  simp only [smul_eq_mul]
  push_cast
  have hI2 : I * I = -1 := I_mul_I
  linear_combination ((↑(m1 ⬝ᵥ m2) : ℂ) / 2) * hI2

/-- Reference complex coupling `z_+(v, w) = (e1_v - i e2_v) · (e1_w - i e2_w)`. -/
noncomputable def qmcCouplingPlus (v w : Fin 3 → ℝ) : ℂ :=
  ((blochBasis1 v ⬝ᵥ blochBasis1 w - blochBasis2 v ⬝ᵥ blochBasis2 w : ℝ) : ℂ) -
    ((blochBasis1 v ⬝ᵥ blochBasis2 w + blochBasis2 v ⬝ᵥ blochBasis1 w : ℝ) : ℂ) * I

theorem qmcCouplingPlus_re (v w : Fin 3 → ℝ) :
    (qmcCouplingPlus v w).re =
      blochBasis1 v ⬝ᵥ blochBasis1 w - blochBasis2 v ⬝ᵥ blochBasis2 w := by
  simp [qmcCouplingPlus]

theorem qmcCouplingPlus_im (v w : Fin 3 → ℝ) :
    (qmcCouplingPlus v w).im =
      -(blochBasis1 v ⬝ᵥ blochBasis2 w + blochBasis2 v ⬝ᵥ blochBasis1 w) := by
  simp [qmcCouplingPlus]

/-- Reference complex coupling `z_-(v, w) = (e1_v - i e2_v) · (e1_w + i e2_w)`. -/
noncomputable def qmcCouplingMinus (v w : Fin 3 → ℝ) : ℂ :=
  ((blochBasis1 v ⬝ᵥ blochBasis1 w + blochBasis2 v ⬝ᵥ blochBasis2 w : ℝ) : ℂ) +
    ((blochBasis1 v ⬝ᵥ blochBasis2 w - blochBasis2 v ⬝ᵥ blochBasis1 w : ℝ) : ℂ) * I

/-- `SO(3)` norm identities: `‖z_+(v, w)‖ = 1 - v · w` and `‖z_-(v, w)‖ = 1 + v · w`. -/
theorem norm_qmcCoupling {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) :
    ‖qmcCouplingPlus v w‖ = 1 - v ⬝ᵥ w ∧ ‖qmcCouplingMinus v w‖ = 1 + v ⬝ᵥ w := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![blochBasis1 v, blochBasis2 v, v]
  let B : Matrix (Fin 3) (Fin 3) ℝ := ![blochBasis1 w, blochBasis2 w, w]
  let R : Matrix (Fin 3) (Fin 3) ℝ := A * Bᵀ
  have hA_orth : A * Aᵀ = 1 := by
    have hdot (a b : Fin 3) : (A * Aᵀ) a b = A a ⬝ᵥ A b := by
      simp [Matrix.mul_apply, dotProduct]
    have hv1 : v ⬝ᵥ blochBasis1 v = 0 := by rw [dotProduct_comm]; exact blochBasis1_dot_v
    have hv2 : v ⬝ᵥ blochBasis2 v = 0 := by rw [dotProduct_comm]; exact blochBasis2_dot_v
    have h12 : blochBasis1 v ⬝ᵥ blochBasis2 v = 0 := by
      rw [dotProduct_comm]; exact blochBasis2_dot_blochBasis1
    ext a b
    rw [hdot]
    fin_cases a <;> fin_cases b <;>
      simp [A, blochBasis1_dot_self hv, blochBasis2_dot_self hv, hv,
        blochBasis1_dot_v, blochBasis2_dot_v, blochBasis2_dot_blochBasis1, hv1, hv2, h12]
  have hB_orth : B * Bᵀ = 1 := by
    have hdot (a b : Fin 3) : (B * Bᵀ) a b = B a ⬝ᵥ B b := by
      simp [Matrix.mul_apply, dotProduct]
    have hw1 : w ⬝ᵥ blochBasis1 w = 0 := by rw [dotProduct_comm]; exact blochBasis1_dot_v
    have hw2 : w ⬝ᵥ blochBasis2 w = 0 := by rw [dotProduct_comm]; exact blochBasis2_dot_v
    have h12 : blochBasis1 w ⬝ᵥ blochBasis2 w = 0 := by
      rw [dotProduct_comm]; exact blochBasis2_dot_blochBasis1
    ext a b
    rw [hdot]
    fin_cases a <;> fin_cases b <;>
      simp [B, blochBasis1_dot_self hw, blochBasis2_dot_self hw, hw,
        blochBasis1_dot_v, blochBasis2_dot_v, blochBasis2_dot_blochBasis1, hw1, hw2, h12]
  have hAtA : Aᵀ * A = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hA_orth
  have hBtB : Bᵀ * B = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hB_orth
  have hR_orth : R * Rᵀ = 1 := by
    calc
      R * Rᵀ = A * (Bᵀ * B) * Aᵀ := by simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A * Aᵀ := by rw [hBtB, Matrix.mul_one]
      _ = 1 := hA_orth
  have hRtR : Rᵀ * R = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hR_orth
  have hdetA : A.det = 1 := by
    have hcross : cross3 (blochBasis1 v) (blochBasis2 v) = v :=
      cross3_cross3_right (blochBasis1_dot_self hv)
        (by rw [dotProduct_comm]; exact blochBasis1_dot_v)
    have h0 := congrFun hcross 0
    have h1 := congrFun hcross 1
    have h2 := congrFun hcross 2
    simp only [cross3_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hvsq : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hv
    linear_combination v 0 * h0 + v 1 * h1 + v 2 * h2 + hvsq
  have hdetB : B.det = 1 := by
    have hcross : cross3 (blochBasis1 w) (blochBasis2 w) = w :=
      cross3_cross3_right (blochBasis1_dot_self hw)
        (by rw [dotProduct_comm]; exact blochBasis1_dot_v)
    have h0 := congrFun hcross 0
    have h1 := congrFun hcross 1
    have h2 := congrFun hcross 2
    simp only [cross3_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    rw [Matrix.det_fin_three]
    simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hwsq : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hw
    linear_combination w 0 * h0 + w 1 * h1 + w 2 * h2 + hwsq
  have hdetR : R.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, hdetA, hdetB, mul_one]
  -- Extract row/column norm identities and cofactor R 0 0 * R 1 1 - R 0 1 * R 1 0 = R 2 2
  have hRR00 : R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2 = 1 := by
    have := congrFun (congrFun hR_orth 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using this
  have hRR11 : R 1 0 ^ 2 + R 1 1 ^ 2 + R 1 2 ^ 2 = 1 := by
    have := congrFun (congrFun hR_orth 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using this
  have hRtR22 : R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 = 1 := by
    have := congrFun (congrFun hRtR 2) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using this
  have hRR02 : R 0 0 * R 2 0 + R 0 1 * R 2 1 + R 0 2 * R 2 2 = 0 := by
    have := congrFun (congrFun hR_orth 0) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have hRR12 : R 1 0 * R 2 0 + R 1 1 * R 2 1 + R 1 2 * R 2 2 = 0 := by
    have := congrFun (congrFun hR_orth 1) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have hRR22 : R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 := by
    have := congrFun (congrFun hR_orth 2) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using this
  -- Cofactor identity: for R ∈ SO(3), R 0 0 * R 1 1 - R 0 1 * R 1 0 = R 2 2
  have hcof : R 0 0 * R 1 1 - R 0 1 * R 1 0 = R 2 2 := by
    -- adjugate R = Rᵀ since R * Rᵀ = 1 and det R = 1
    have hadj : R.adjugate = Rᵀ := by
      have h1 : R * R.adjugate = R * Rᵀ := by
        rw [Matrix.mul_adjugate, hdetR, one_smul, hR_orth]
      calc
        R.adjugate = (Rᵀ * R) * R.adjugate := by rw [hRtR, one_mul]
        _ = Rᵀ * (R * R.adjugate) := by rw [Matrix.mul_assoc]
        _ = Rᵀ * (R * Rᵀ) := by rw [h1]
        _ = (Rᵀ * R) * Rᵀ := by rw [← Matrix.mul_assoc]
        _ = Rᵀ := by rw [hRtR, one_mul]
    have h22 := congrFun (congrFun hadj 2) 2
    rw [Matrix.adjugate_fin_three] at h22
    simpa using h22
  have hR_entry (a b : Fin 3) : R a b = A a ⬝ᵥ B b := by
    simp [R, Matrix.mul_apply, dotProduct]
  have hR22 : R 2 2 = v ⬝ᵥ w := by simpa [A, B] using hR_entry 2 2
  have hR00 : R 0 0 = blochBasis1 v ⬝ᵥ blochBasis1 w := by simpa [A, B] using hR_entry 0 0
  have hR11 : R 1 1 = blochBasis2 v ⬝ᵥ blochBasis2 w := by simpa [A, B] using hR_entry 1 1
  have hR01 : R 0 1 = blochBasis1 v ⬝ᵥ blochBasis2 w := by simpa [A, B] using hR_entry 0 1
  have hR10 : R 1 0 = blochBasis2 v ⬝ᵥ blochBasis1 w := by simpa [A, B] using hR_entry 1 0
  have hvw_le : v ⬝ᵥ w ≤ 1 := by
    have : R 2 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1), hRR22]
    rw [← hR22]; nlinarith
  have hvw_ge : -1 ≤ v ⬝ᵥ w := by
    have : R 2 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1), hRR22]
    rw [← hR22]; nlinarith
  have hsq_plus : ‖qmcCouplingPlus v w‖ ^ 2 = (1 - v ⬝ᵥ w) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [qmcCouplingPlus, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero]
    rw [← hR00, ← hR11, ← hR01, ← hR10, ← hR22]
    linear_combination hRR00 + hRR11 - hRtR22 - 2 * hcof
  have hsq_minus : ‖qmcCouplingMinus v w‖ ^ 2 = (1 + v ⬝ᵥ w) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [qmcCouplingMinus, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, zero_add, add_zero]
    rw [← hR00, ← hR11, ← hR01, ← hR10, ← hR22]
    linear_combination hRR00 + hRR11 - hRtR22 + 2 * hcof
  constructor
  · nlinarith only [norm_nonneg (qmcCouplingPlus v w), hvw_le, hsq_plus]
  · nlinarith only [norm_nonneg (qmcCouplingMinus v w), hvw_ge, hsq_minus]

/-- Exact trigonometric expansion of the four transverse dot products and the overlap in terms of
`φ + ψ + δ_+` and `φ - ψ + δ_-`. -/
theorem qmcAxis_dot_trig {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (φ ψ : AddCircle (2 * Real.pi)) :
    let E := (1 - v ⬝ᵥ w) / 2
    let δp : AddCircle (2 * Real.pi) := ((qmcCouplingPlus v w).arg : AddCircle (2 * Real.pi))
    let δm : AddCircle (2 * Real.pi) := ((qmcCouplingMinus v w).arg : AddCircle (2 * Real.pi))
    qmcOverlap v w φ ψ = (E : ℂ) * ((cosCircle (φ + ψ + δp) : ℂ) +
        (sinCircle (φ + ψ + δp) : ℂ) * I) ∧
    qmcAxisM v φ ⬝ᵥ qmcAxisM w ψ =
      (1 - E) * cosCircle (φ - ψ + δm) - E * cosCircle (φ + ψ + δp) ∧
    -(qmcAxisM v φ ⬝ᵥ qmcAxisN w ψ) =
      E * sinCircle (φ + ψ + δp) + (1 - E) * sinCircle (φ - ψ + δm) ∧
    -(qmcAxisN v φ ⬝ᵥ qmcAxisM w ψ) =
      E * sinCircle (φ + ψ + δp) - (1 - E) * sinCircle (φ - ψ + δm) := by
  intro E δp δm
  obtain ⟨hn_p, hn_m⟩ := norm_qmcCoupling hv hw
  have hzp : qmcCouplingPlus v w =
      ((2 * E : ℝ) : ℂ) * ((cosCircle δp : ℂ) + (sinCircle δp : ℂ) * I) := by
    have h1 := (Complex.norm_mul_exp_arg_mul_I (qmcCouplingPlus v w)).symm
    rw [hn_p, show (1 - v ⬝ᵥ w) = 2 * E by dsimp only [E]; ring, Complex.exp_mul_I] at h1
    simpa [δp, cosCircle_coe, sinCircle_coe, Complex.ofReal_cos, Complex.ofReal_sin] using h1
  have hzm : qmcCouplingMinus v w =
      ((2 * (1 - E) : ℝ) : ℂ) * ((cosCircle δm : ℂ) + (sinCircle δm : ℂ) * I) := by
    have h1 := (Complex.norm_mul_exp_arg_mul_I (qmcCouplingMinus v w)).symm
    rw [hn_m, show (1 + v ⬝ᵥ w) = 2 * (1 - E) by dsimp only [E]; ring, Complex.exp_mul_I] at h1
    simpa [δm, cosCircle_coe, sinCircle_coe, Complex.ofReal_cos, Complex.ofReal_sin] using h1
  -- Bilinear expansions in terms of reference dot products
  let a00 := blochBasis1 v ⬝ᵥ blochBasis1 w
  let a01 := blochBasis1 v ⬝ᵥ blochBasis2 w
  let a10 := blochBasis2 v ⬝ᵥ blochBasis1 w
  let a11 := blochBasis2 v ⬝ᵥ blochBasis2 w
  have hzp_re : a00 - a11 = 2 * E * cosCircle δp := by
    have := congrArg Complex.re hzp
    simpa [qmcCouplingPlus, a00, a11] using this
  have hzp_im : -(a01 + a10) = 2 * E * sinCircle δp := by
    have := congrArg Complex.im hzp
    simpa [qmcCouplingPlus, a01, a10] using this
  have hzm_re : a00 + a11 = 2 * (1 - E) * cosCircle δm := by
    have := congrArg Complex.re hzm
    simpa [qmcCouplingMinus, a00, a11] using this
  have hzm_im : a01 - a10 = 2 * (1 - E) * sinCircle δm := by
    have := congrArg Complex.im hzm
    simpa [qmcCouplingMinus, a01, a10] using this
  have hnn : qmcAxisN v φ ⬝ᵥ qmcAxisN w ψ =
      cosCircle φ * cosCircle ψ * a00 + cosCircle φ * sinCircle ψ * a01 +
      sinCircle φ * cosCircle ψ * a10 + sinCircle φ * sinCircle ψ * a11 := by
    simp only [qmcAxisN, a00, a01, a10, a11, dotProduct, Fin.sum_univ_three]; ring
  have hmm : qmcAxisM v φ ⬝ᵥ qmcAxisM w ψ =
      sinCircle φ * sinCircle ψ * a00 - sinCircle φ * cosCircle ψ * a01 -
      cosCircle φ * sinCircle ψ * a10 + cosCircle φ * cosCircle ψ * a11 := by
    simp only [qmcAxisM, a00, a01, a10, a11, dotProduct, Fin.sum_univ_three]; ring
  have hmn : qmcAxisM v φ ⬝ᵥ qmcAxisN w ψ =
      -sinCircle φ * cosCircle ψ * a00 - sinCircle φ * sinCircle ψ * a01 +
      cosCircle φ * cosCircle ψ * a10 + cosCircle φ * sinCircle ψ * a11 := by
    simp only [qmcAxisM, qmcAxisN, a00, a01, a10, a11, dotProduct, Fin.sum_univ_three]; ring
  have hnm : qmcAxisN v φ ⬝ᵥ qmcAxisM w ψ =
      -cosCircle φ * sinCircle ψ * a00 + cosCircle φ * cosCircle ψ * a01 -
      sinCircle φ * sinCircle ψ * a10 + sinCircle φ * cosCircle ψ * a11 := by
    simp only [qmcAxisM, qmcAxisN, a00, a01, a10, a11, dotProduct, Fin.sum_univ_three]; ring
  have hcp : cosCircle (φ + ψ + δp) =
      (cosCircle φ * cosCircle ψ - sinCircle φ * sinCircle ψ) * cosCircle δp -
      (sinCircle φ * cosCircle ψ + cosCircle φ * sinCircle ψ) * sinCircle δp := by
    rw [cosCircle_add, cosCircle_add, sinCircle_add]
  have hsp : sinCircle (φ + ψ + δp) =
      (sinCircle φ * cosCircle ψ + cosCircle φ * sinCircle ψ) * cosCircle δp +
      (cosCircle φ * cosCircle ψ - sinCircle φ * sinCircle ψ) * sinCircle δp := by
    rw [sinCircle_add, sinCircle_add, cosCircle_add]
  have hcm : cosCircle (φ - ψ + δm) =
      (cosCircle φ * cosCircle ψ + sinCircle φ * sinCircle ψ) * cosCircle δm -
      (sinCircle φ * cosCircle ψ - cosCircle φ * sinCircle ψ) * sinCircle δm := by
    rw [cosCircle_add, cosCircle_sub, sinCircle_sub]
  have hsm : sinCircle (φ - ψ + δm) =
      (sinCircle φ * cosCircle ψ - cosCircle φ * sinCircle ψ) * cosCircle δm +
      (cosCircle φ * cosCircle ψ + sinCircle φ * sinCircle ψ) * sinCircle δm := by
    rw [sinCircle_add, sinCircle_sub, cosCircle_sub]
  have hre_ov : (qmcAxisN v φ ⬝ᵥ qmcAxisN w ψ - qmcAxisM v φ ⬝ᵥ qmcAxisM w ψ) / 2 =
      E * cosCircle (φ + ψ + δp) := by
    rw [hnn, hmm, hcp]
    linear_combination
      ((cosCircle φ * cosCircle ψ - sinCircle φ * sinCircle ψ) / 2) * hzp_re -
      ((sinCircle φ * cosCircle ψ + cosCircle φ * sinCircle ψ) / 2) * hzp_im
  have him_ov : -(qmcAxisM v φ ⬝ᵥ qmcAxisN w ψ + qmcAxisN v φ ⬝ᵥ qmcAxisM w ψ) / 2 =
      E * sinCircle (φ + ψ + δp) := by
    rw [hmn, hnm, hsp]
    linear_combination
      ((sinCircle φ * cosCircle ψ + cosCircle φ * sinCircle ψ) / 2) * hzp_re +
      ((cosCircle φ * cosCircle ψ - sinCircle φ * sinCircle ψ) / 2) * hzp_im
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [qmcOverlap_eq hv hw φ ψ, hre_ov, him_ov]
    push_cast
    ring
  · rw [hmm, hcm, hcp]
    linear_combination
      ((cosCircle φ * cosCircle ψ + sinCircle φ * sinCircle ψ) / 2) * hzm_re -
      ((sinCircle φ * cosCircle ψ - cosCircle φ * sinCircle ψ) / 2) * hzm_im -
      ((cosCircle φ * cosCircle ψ - sinCircle φ * sinCircle ψ) / 2) * hzp_re +
      ((sinCircle φ * cosCircle ψ + cosCircle φ * sinCircle ψ) / 2) * hzp_im
  · rw [hmn, hsp, hsm]
    linear_combination
      ((sinCircle φ * cosCircle ψ + cosCircle φ * sinCircle ψ) / 2) * hzp_re +
      ((cosCircle φ * cosCircle ψ - sinCircle φ * sinCircle ψ) / 2) * hzp_im +
      ((sinCircle φ * cosCircle ψ - cosCircle φ * sinCircle ψ) / 2) * hzm_re +
      ((cosCircle φ * cosCircle ψ + sinCircle φ * sinCircle ψ) / 2) * hzm_im
  · rw [hnm, hsp, hsm]
    linear_combination
      ((sinCircle φ * cosCircle ψ + cosCircle φ * sinCircle ψ) / 2) * hzp_re +
      ((cosCircle φ * cosCircle ψ - sinCircle φ * sinCircle ψ) / 2) * hzp_im -
      ((sinCircle φ * cosCircle ψ - cosCircle φ * sinCircle ψ) / 2) * hzm_re -
      ((cosCircle φ * cosCircle ψ + sinCircle φ * sinCircle ψ) / 2) * hzm_im

/-! ### Edge sign assignment (`main.tex:318`) and QMC circuit state -/

/-- The sign rule (`main.tex:318`, `main.tex:726-732`): `+1` when
`arg ⟨v_i|P_j|v_j⟩⟨v_j|P_i|v_i⟩ ∈ [0, π)`, and `-1` otherwise (`[-π, 0)`). -/
noncomputable def qmcEdgeSignPair (v w : Fin 3 → ℝ)
    (φ ψ : AddCircle (2 * Real.pi)) : ℝ :=
  if 0 ≤ (qmcOverlap v w φ ψ).arg ∧ (qmcOverlap v w φ ψ).arg < Real.pi then 1 else -1

theorem qmcEdgeSignPair_symm (v w : Fin 3 → ℝ) (φ ψ : AddCircle (2 * Real.pi)) :
    qmcEdgeSignPair v w φ ψ = qmcEdgeSignPair w v ψ φ := by
  simp only [qmcEdgeSignPair, qmcOverlap_symm]

theorem qmcEdgeSignPair_eq_one_or_neg_one (v w : Fin 3 → ℝ) (φ ψ : AddCircle (2 * Real.pi)) :
    qmcEdgeSignPair v w φ ψ = 1 ∨ qmcEdgeSignPair v w φ ψ = -1 := by
  unfold qmcEdgeSignPair
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem qmcEdgeSignPair_depends_on_sum {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    {φ1 ψ1 φ2 ψ2 : AddCircle (2 * Real.pi)} (hsum : φ1 + ψ1 = φ2 + ψ2) :
    qmcEdgeSignPair v w φ1 ψ1 = qmcEdgeSignPair v w φ2 ψ2 := by
  have h1 := (qmcAxis_dot_trig hv hw φ1 ψ1).1
  have h2 := (qmcAxis_dot_trig hv hw φ2 ψ2).1
  have hov : qmcOverlap v w φ1 ψ1 = qmcOverlap v w φ2 ψ2 := by
    rw [h1, h2, hsum]
  simp only [qmcEdgeSignPair, hov]

theorem qmcEdgeSignPair_mul_E_sin {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (φ ψ : AddCircle (2 * Real.pi)) :
    let E := (1 - v ⬝ᵥ w) / 2
    let δp : AddCircle (2 * Real.pi) := ((qmcCouplingPlus v w).arg : AddCircle (2 * Real.pi))
    qmcEdgeSignPair v w φ ψ * (E * sinCircle (φ + ψ + δp)) =
      E * |sinCircle (φ + ψ + δp)| := by
  intro E δp
  have hov := (qmcAxis_dot_trig hv hw φ ψ).1
  have hE0 : 0 ≤ E := by
    have hnorm := (norm_qmcCoupling hv hw).1
    have hnn : 0 ≤ ‖qmcCouplingPlus v w‖ := norm_nonneg _
    dsimp only [E]; linarith
  rcases eq_or_lt_of_le hE0 with hEzero | hEpos
  · rw [← hEzero]; simp
  · have him : (qmcOverlap v w φ ψ).im = E * sinCircle (φ + ψ + δp) := by
      rw [hov]; dsimp only [E, δp]; simp
    rcases lt_trichotomy (sinCircle (φ + ψ + δp)) 0 with hs_neg | hs_zero | hs_pos
    · have him_neg : (qmcOverlap v w φ ψ).im < 0 := by
        rw [him]; exact mul_neg_of_pos_of_neg hEpos hs_neg
      have harg_neg : (qmcOverlap v w φ ψ).arg < 0 := Complex.arg_neg_iff.mpr him_neg
      have hsgn : qmcEdgeSignPair v w φ ψ = -1 := by
        unfold qmcEdgeSignPair
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr harg_neg))]
      rw [hsgn, abs_of_neg hs_neg]
      ring
    · rw [hs_zero, abs_zero, mul_zero, mul_zero]
    · have him_pos : 0 < (qmcOverlap v w φ ψ).im := by
        rw [him]; exact mul_pos hEpos hs_pos
      have harg_nn : 0 ≤ (qmcOverlap v w φ ψ).arg :=
        Complex.arg_nonneg_iff.mpr (le_of_lt him_pos)
      have harg_lt : (qmcOverlap v w φ ψ).arg < Real.pi :=
        Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt him_pos))
      have hsgn : qmcEdgeSignPair v w φ ψ = 1 := by
        unfold qmcEdgeSignPair
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨harg_nn, harg_lt⟩ h)]
      rw [hsgn, abs_of_pos hs_pos, one_mul]

/-- Unordered-pair lift of `qmcEdgeSignPair` to `Sym2 V`. -/
noncomputable def qmcEdgeSign {V : Type*} (v : V → Fin 3 → ℝ)
    (φ : V → AddCircle (2 * Real.pi)) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ qmcEdgeSignPair (v i) (v j) (φ i) (φ j),
    fun i j ↦ qmcEdgeSignPair_symm (v i) (v j) (φ i) (φ j)⟩

theorem qmcEdgeSign_mk {V : Type*} (v : V → Fin 3 → ℝ)
    (φ : V → AddCircle (2 * Real.pi)) (i j : V) :
    qmcEdgeSign v φ s(i, j) = qmcEdgeSignPair (v i) (v j) (φ i) (φ j) := by rfl

theorem qmcEdgeSign_eq_one_or_neg_one {V : Type*} (v : V → Fin 3 → ℝ)
    (φ : V → AddCircle (2 * Real.pi)) (e : Sym2 V) :
    qmcEdgeSign v φ e = 1 ∨ qmcEdgeSign v φ e = -1 := by
  induction e using Sym2.ind with
  | _ i j => exact qmcEdgeSignPair_eq_one_or_neg_one (v i) (v j) (φ i) (φ j)

/-- The signed edge angle `± θ_e` used in the QMC commuting circuit (`main.tex:312, 318`). -/
noncomputable def qmcSignedAngle {V : Type*} (v : V → Fin 3 → ℝ)
    (θ : Sym2 V → ℝ) (φ : V → AddCircle (2 * Real.pi)) (e : Sym2 V) : ℝ :=
  qmcEdgeSign v φ e * θ e

/-- Evaluation formula for `qmcSignedAngle`. -/
theorem qmcSignedAngle_apply {V : Type*} (v : V → Fin 3 → ℝ)
    (θ : Sym2 V → ℝ) (φ : V → AddCircle (2 * Real.pi)) (e : Sym2 V) :
    qmcSignedAngle v θ φ e = qmcEdgeSign v φ e * θ e := by
  rfl

theorem qmcEdgeSignPair_eq_ite_arg (v w : Fin 3 → ℝ) (φ ψ : AddCircle (2 * Real.pi)) :
    qmcEdgeSignPair v w φ ψ =
      if 0 ≤ (qmcOverlap v w φ ψ).arg ∧ (qmcOverlap v w φ ψ).arg < Real.pi
      then 1 else -1 := by rfl

theorem cos_two_mul_qmcSignedAngle {V : Type*} (v : V → Fin 3 → ℝ)
    (θ : Sym2 V → ℝ) (φ : V → AddCircle (2 * Real.pi)) (e : Sym2 V) :
    Real.cos (2 * qmcSignedAngle v θ φ e) = Real.cos (2 * θ e) := by
  unfold qmcSignedAngle
  rcases qmcEdgeSign_eq_one_or_neg_one v φ e with h | h <;> rw [h]
  · simp
  · simp [Real.cos_neg]

theorem sin_two_mul_qmcSignedAngle {V : Type*} (v : V → Fin 3 → ℝ)
    (θ : Sym2 V → ℝ) (φ : V → AddCircle (2 * Real.pi)) (e : Sym2 V) :
    Real.sin (2 * qmcSignedAngle v θ φ e) = qmcEdgeSign v φ e * Real.sin (2 * θ e) := by
  unfold qmcSignedAngle
  rcases qmcEdgeSign_eq_one_or_neg_one v φ e with h | h <;> rw [h]
  · simp
  · simp [Real.sin_neg]

private theorem measurable_qmcEdgeSignPair (v w : Fin 3 → ℝ) :
    Measurable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      qmcEdgeSignPair v w p.1 p.2) := by
  have hcont_ov : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      qmcOverlap v w p.1 p.2) := by
    unfold qmcOverlap
    have h1 (u : Fin 3 → ℝ) (a b : Fin 2) : Continuous (fun x : AddCircle (2 * Real.pi) ↦
        TauCeti.pauli (qmcAxisN u x) a b) := by
      have heq : (fun x : AddCircle (2 * Real.pi) ↦ TauCeti.pauli (qmcAxisN u x) a b) =
          fun x ↦ (cosCircle x : ℂ) * TauCeti.pauli (blochBasis1 u) a b +
            (sinCircle x : ℂ) * TauCeti.pauli (blochBasis2 u) a b := by
        funext x
        rw [pauli_eq_linear_comb, pauli_eq_linear_comb, pauli_eq_linear_comb]
        simp only [qmcAxisN, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_add, Complex.ofReal_mul]
        ring
      rw [heq]
      exact ((Complex.continuous_ofReal.comp continuous_cosCircle).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_sinCircle).mul continuous_const)
    have hmul1 : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        star (ketOfBloch v).ofLp ⬝ᵥ (TauCeti.pauli (qmcAxisN w p.2) *ᵥ (ketOfBloch w).ofLp)) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two]
      exact (continuous_const.mul ((((h1 w 0 0).comp continuous_snd).mul continuous_const).add
          (((h1 w 0 1).comp continuous_snd).mul continuous_const))).add
        (continuous_const.mul ((((h1 w 1 0).comp continuous_snd).mul continuous_const).add
          (((h1 w 1 1).comp continuous_snd).mul continuous_const)))
    have hmul2 : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        star (ketOfBloch w).ofLp ⬝ᵥ (TauCeti.pauli (qmcAxisN v p.1) *ᵥ (ketOfBloch v).ofLp)) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two]
      exact (continuous_const.mul ((((h1 v 0 0).comp continuous_fst).mul continuous_const).add
          (((h1 v 0 1).comp continuous_fst).mul continuous_const))).add
        (continuous_const.mul ((((h1 v 1 0).comp continuous_fst).mul continuous_const).add
          (((h1 v 1 1).comp continuous_fst).mul continuous_const)))
    exact hmul1.mul hmul2
  have hmeas_arg : Measurable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      (qmcOverlap v w p.1 p.2).arg) := Complex.measurable_arg.comp hcont_ov.measurable
  have hset : MeasurableSet {p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) |
      0 ≤ (qmcOverlap v w p.1 p.2).arg ∧ (qmcOverlap v w p.1 p.2).arg < Real.pi} :=
    hmeas_arg measurableSet_Ico
  unfold qmcEdgeSignPair
  exact measurable_const.ite hset measurable_const

theorem measurable_qmcEdgeSign {V : Type*} (v : V → Fin 3 → ℝ) (e : Sym2 V) :
    Measurable (fun φ : V → AddCircle (2 * Real.pi) ↦ qmcEdgeSign v φ e) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hmk : (fun φ : V → AddCircle (2 * Real.pi) ↦ qmcEdgeSign v φ s(a, b)) =
        (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
          qmcEdgeSignPair (v a) (v b) p.1 p.2) ∘
        (fun φ : V → AddCircle (2 * Real.pi) ↦ (φ a, φ b)) :=
      funext fun φ ↦ qmcEdgeSign_mk v φ a b
    rw [hmk]
    exact Measurable.comp (measurable_qmcEdgeSignPair (v a) (v b))
      (Measurable.prodMk (measurable_pi_apply a) (measurable_pi_apply b))

/-- The QMC commuting circuit state `∏_{e} exp(± i θ_e P_i P_j) ⨂_k |v_k⟩` (`main.tex:312`). -/
noncomputable def qmcCircuitState {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V → Fin 3 → ℝ) (θ : Sym2 V → ℝ) (φ : V → AddCircle (2 * Real.pi)) :
    EuclideanSpace ℂ (V → Fin 2) :=
  WithLp.toLp 2 (circuitUnitary G (fun k ↦ TauCeti.pauli (qmcAxisN (v k) (φ k)))
    (qmcSignedAngle v θ φ) *ᵥ (productKet fun k ↦ ketOfBloch (v k)).ofLp)

theorem norm_qmcCircuitState {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V → Fin 3 → ℝ} (hv : ∀ k, v k ⬝ᵥ v k = 1)
    (θ : Sym2 V → ℝ) (φ : V → AddCircle (2 * Real.pi)) :
    ‖qmcCircuitState G v θ φ‖ = 1 := by
  let U := circuitUnitary G (fun k ↦ TauCeti.pauli (qmcAxisN (v k) (φ k)))
    (qmcSignedAngle v θ φ)
  have hU_mem : U ∈ unitaryGroup (V → Fin 2) ℂ :=
    circuitUnitary_mem_unitaryGroup G (fun k ↦ TauCeti.isHermitian_pauli _) _
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hnorm_prod : ‖productKet fun k ↦ ketOfBloch (v k)‖ = 1 := by
    rw [norm_productKet]
    simp [fun k ↦ norm_ketOfBloch (hv k)]
  have hsq : ‖qmcCircuitState G v θ φ‖ ^ 2 = 1 := by
    have h1 : ((‖qmcCircuitState G v θ φ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← star_dotProduct_self_eq_norm_sq]
      change star (U *ᵥ (productKet fun k ↦ ketOfBloch (v k)).ofLp) ⬝ᵥ
        (U *ᵥ (productKet fun k ↦ ketOfBloch (v k)).ofLp) = 1
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one,
        star_dotProduct_self_eq_norm_sq, hnorm_prod]
      norm_num
    exact_mod_cast h1
  nlinarith [norm_nonneg (qmcCircuitState G v θ φ)]

/-! ### Exact fixed-axis QMC edge energy identity -/

section FixedAxisQmc

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decomposition of the standard Pauli `X_a` into a local orthonormal Bloch frame `(n, m, v)`. -/
private theorem pauli_coord_decomp {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (φ : AddCircle (2 * Real.pi)) (a : Fin 3) :
    TauCeti.pauli (Pi.single a (1 : ℝ)) =
      ((qmcAxisN v φ a : ℝ) : ℂ) • TauCeti.pauli (qmcAxisN v φ) +
      ((qmcAxisM v φ a : ℝ) : ℂ) • TauCeti.pauli (qmcAxisM v φ) +
      ((v a : ℝ) : ℂ) • TauCeti.pauli v := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![qmcAxisN v φ, qmcAxisM v φ, v]
  have hA : A * Aᵀ = 1 := by
    have hdot (r s : Fin 3) : (A * Aᵀ) r s = A r ⬝ᵥ A s := by
      simp [Matrix.mul_apply, dotProduct]
    have hvn : v ⬝ᵥ qmcAxisN v φ = 0 := by rw [dotProduct_comm]; exact qmcAxisN_dot_v φ
    have hvm : v ⬝ᵥ qmcAxisM v φ = 0 := by rw [dotProduct_comm]; exact qmcAxisM_dot_v hv φ
    have hnm : qmcAxisN v φ ⬝ᵥ qmcAxisM v φ = 0 := by
      rw [dotProduct_comm]; exact qmcAxisM_dot_qmcAxisN hv φ
    ext r s
    rw [hdot]
    fin_cases r <;> fin_cases s <;>
      simp [A, qmcAxisN_dot_self hv φ, qmcAxisM_dot_self hv φ, hv,
        qmcAxisN_dot_v φ, qmcAxisM_dot_v hv φ, qmcAxisM_dot_qmcAxisN hv φ, hvn, hvm, hnm]
  have hAtA : Aᵀ * A = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hA
  have hvec : Pi.single a (1 : ℝ) =
      qmcAxisN v φ a • qmcAxisN v φ + qmcAxisM v φ a • qmcAxisM v φ + v a • v := by
    ext b
    have hba := congrFun (congrFun hAtA b) a
    rw [Matrix.mul_apply] at hba
    simp only [Matrix.transpose_apply] at hba
    simp only [A, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.one_apply] at hba
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h : b = a
    · subst h; simp only [ite_true] at hba ⊢; linarith
    · simp only [h, ite_false] at hba ⊢; linarith
  conv_lhs => rw [hvec]
  rw [pauli_eq_linear_comb, pauli_eq_linear_comb, pauli_eq_linear_comb, pauli_eq_linear_comb]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    add_smul, smul_add, smul_smul]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Expansion of `X_i X_j + Y_i Y_j + Z_i Z_j` in the local frames `(T i)` and `(T j)`. -/
private theorem pauli_heisenberg_in_local_frames {v : V → Fin 3 → ℝ} (hv : ∀ k, v k ⬝ᵥ v k = 1)
    (φ : V → AddCircle (2 * Real.pi)) (i j : V) :
    let Ti := qmcPauliTriple (hv i) (φ i)
    let Tj := qmcPauliTriple (hv j) (φ j)
    let ni := qmcAxisN (v i) (φ i)
    let mi := qmcAxisM (v i) (φ i)
    let nj := qmcAxisN (v j) (φ j)
    let mj := qmcAxisM (v j) (φ j)
    twoQubitOp i j pauliX pauliX + twoQubitOp i j pauliY pauliY + twoQubitOp i j pauliZ pauliZ =
      ((ni ⬝ᵥ nj : ℝ) : ℂ) • twoQubitOp i j Ti.P Tj.P +
      ((ni ⬝ᵥ mj : ℝ) : ℂ) • twoQubitOp i j Ti.P Tj.Q +
      ((ni ⬝ᵥ v j : ℝ) : ℂ) • twoQubitOp i j Ti.P Tj.V +
      ((mi ⬝ᵥ nj : ℝ) : ℂ) • twoQubitOp i j Ti.Q Tj.P +
      ((mi ⬝ᵥ mj : ℝ) : ℂ) • twoQubitOp i j Ti.Q Tj.Q +
      ((mi ⬝ᵥ v j : ℝ) : ℂ) • twoQubitOp i j Ti.Q Tj.V +
      ((v i ⬝ᵥ nj : ℝ) : ℂ) • twoQubitOp i j Ti.V Tj.P +
      ((v i ⬝ᵥ mj : ℝ) : ℂ) • twoQubitOp i j Ti.V Tj.Q +
      ((v i ⬝ᵥ v j : ℝ) : ℂ) • twoQubitOp i j Ti.V Tj.V := by
  intro Ti Tj ni mi nj mj
  have hX (k : V) : pauliX =
      ((qmcAxisN (v k) (φ k) 0 : ℝ) : ℂ) • (qmcPauliTriple (hv k) (φ k)).P +
      ((qmcAxisM (v k) (φ k) 0 : ℝ) : ℂ) • (qmcPauliTriple (hv k) (φ k)).Q +
      ((v k 0 : ℝ) : ℂ) • (qmcPauliTriple (hv k) (φ k)).V := by
    rw [qmcPauliTriple_P, qmcPauliTriple_Q, qmcPauliTriple_V, ← pauli_coord_decomp (hv k) (φ k) 0,
      pauli_eq_linear_comb]
    simp
  have hY (k : V) : pauliY =
      ((qmcAxisN (v k) (φ k) 1 : ℝ) : ℂ) • (qmcPauliTriple (hv k) (φ k)).P +
      ((qmcAxisM (v k) (φ k) 1 : ℝ) : ℂ) • (qmcPauliTriple (hv k) (φ k)).Q +
      ((v k 1 : ℝ) : ℂ) • (qmcPauliTriple (hv k) (φ k)).V := by
    rw [qmcPauliTriple_P, qmcPauliTriple_Q, qmcPauliTriple_V, ← pauli_coord_decomp (hv k) (φ k) 1,
      pauli_eq_linear_comb]
    simp
  have hZ (k : V) : pauliZ =
      ((qmcAxisN (v k) (φ k) 2 : ℝ) : ℂ) • (qmcPauliTriple (hv k) (φ k)).P +
      ((qmcAxisM (v k) (φ k) 2 : ℝ) : ℂ) • (qmcPauliTriple (hv k) (φ k)).Q +
      ((v k 2 : ℝ) : ℂ) • (qmcPauliTriple (hv k) (φ k)).V := by
    rw [qmcPauliTriple_P, qmcPauliTriple_Q, qmcPauliTriple_V, ← pauli_coord_decomp (hv k) (φ k) 2,
      pauli_eq_linear_comb]
    simp
  have hterm (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
      (hMi : M = ((ni a : ℝ) : ℂ) • Ti.P + ((mi a : ℝ) : ℂ) • Ti.Q + ((v i a : ℝ) : ℂ) • Ti.V)
      (hMj : M = ((nj a : ℝ) : ℂ) • Tj.P + ((mj a : ℝ) : ℂ) • Tj.Q + ((v j a : ℝ) : ℂ) • Tj.V) :
      twoQubitOp i j M M =
        ((ni a * nj a : ℝ) : ℂ) • twoQubitOp i j Ti.P Tj.P +
        ((ni a * mj a : ℝ) : ℂ) • twoQubitOp i j Ti.P Tj.Q +
        ((ni a * v j a : ℝ) : ℂ) • twoQubitOp i j Ti.P Tj.V +
        ((mi a * nj a : ℝ) : ℂ) • twoQubitOp i j Ti.Q Tj.P +
        ((mi a * mj a : ℝ) : ℂ) • twoQubitOp i j Ti.Q Tj.Q +
        ((mi a * v j a : ℝ) : ℂ) • twoQubitOp i j Ti.Q Tj.V +
        ((v i a * nj a : ℝ) : ℂ) • twoQubitOp i j Ti.V Tj.P +
        ((v i a * mj a : ℝ) : ℂ) • twoQubitOp i j Ti.V Tj.Q +
        ((v i a * v j a : ℝ) : ℂ) • twoQubitOp i j Ti.V Tj.V := by
    rw [twoQubitOp_eq_mul]
    conv_lhs => arg 1; rw [hMi]
    conv_lhs => arg 2; rw [hMj]
    simp only [singleQubitOp_add, singleQubitOp_smul, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← twoQubitOp_eq_mul, Complex.ofReal_mul]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hterm 0 pauliX (hX i) (hX j), hterm 1 pauliY (hY i) (hY j), hterm 2 pauliZ (hZ i) (hZ j)]
  simp only [dotProduct, Fin.sum_univ_three, Complex.ofReal_add, add_smul]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Exact fixed-axis QMC circuit energy on any edge `(i, j)` of any simple graph `G`**:
for every fixed angle profile `φ`, letting `K = N(i) \ {j}`, `L = N(j) \ {i}`, `C = K ∩ L`, and
`α_e = qmcSignedAngle v θ φ e`,
```
⟨h_{ij}⟩(φ) = (1 / 2) * (1 - (v_i · v_j) ⟨V_i V_j⟩_rem - (m_i · m_j) ⟨Q_i Q_j⟩_rem
  - sin(2 α_{ij}) ((m_i · n_j) ⟨V_i⟩_rem + (n_i · m_j) ⟨V_j⟩_rem))
```
with exact closed forms for `⟨V_i⟩_rem`, `⟨V_j⟩_rem`, `⟨V_i V_j⟩_rem`, and `⟨Q_i Q_j⟩_rem`. -/
theorem qmc_circuit_energy_fixed (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V → Fin 3 → ℝ} (hv : ∀ k, v k ⬝ᵥ v k = 1)
    (θ : Sym2 V → ℝ) (φ : V → AddCircle (2 * Real.pi))
    {i j : V} (hadj : G.Adj i j) :
    let K := (G.neighborFinset i).erase j
    let L := (G.neighborFinset j).erase i
    let α := qmcSignedAngle v θ φ
    let PK := ∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))
    let PL := ∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))
    let Ppos := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) + 2 * α s(w, j))
    let Pneg := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) - 2 * α s(w, j))
    let VV := PK * PL * ((Pneg + Ppos) / 2)
    let QQ := PK * PL * ((Pneg - Ppos) / 2)
    let Vi := ∏ k ∈ K, Real.cos (2 * θ s(i, k))
    let Vj := ∏ l ∈ L, Real.cos (2 * θ s(l, j))
    stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ) =
      (1 / 2 : ℝ) * (1 - (v i ⬝ᵥ v j) * VV -
        (qmcAxisM (v i) (φ i) ⬝ᵥ qmcAxisM (v j) (φ j)) * QQ -
        Real.sin (2 * α s(i, j)) *
          ((qmcAxisM (v i) (φ i) ⬝ᵥ qmcAxisN (v j) (φ j)) * Vi +
           (qmcAxisN (v i) (φ i) ⬝ᵥ qmcAxisM (v j) (φ j)) * Vj)) := by
  intro K L α PK PL Ppos Pneg VV QQ Vi Vj
  have hij : i ≠ j := G.ne_of_adj hadj
  have hmem : s(i, j) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  let S := G.edgeFinset.erase s(i, j)
  have hS_nd : ∀ e ∈ S, ¬ e.IsDiag := fun e he ↦
    G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (Finset.mem_of_mem_erase he))
  have hijS : s(i, j) ∉ S := Finset.notMem_erase _ _
  let T : V → PauliTriple := fun k ↦ qmcPauliTriple (hv k) (φ k)
  let ψ : V → EuclideanSpace ℂ (Fin 2) := fun k ↦ ketOfBloch (v k)
  have hnorm : ∀ k, ‖ψ k‖ = 1 := fun k ↦ norm_ketOfBloch (hv k)
  have hP0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).P *ᵥ (ψ k).ofLp) = 0 := fun k ↦ by
    dsimp only [ψ, T]
    rw [qmcPauliTriple_P, ketOfBloch_pauli_expect (hv k), qmcAxisN_dot_v]
    simp
  have hQ0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).Q *ᵥ (ψ k).ofLp) = 0 := fun k ↦ by
    dsimp only [ψ, T]
    rw [qmcPauliTriple_Q, ketOfBloch_pauli_expect (hv k), qmcAxisM_dot_v (hv k)]
    simp
  have hV1 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).V *ᵥ (ψ k).ofLp) = 1 := fun k ↦ by
    dsimp only [ψ, T]
    rw [qmcPauliTriple_V, ketOfBloch_pauli_expect (hv k), hv k]
    simp
  let U := circuitUnitary G (fun k ↦ (T k).P) α
  let Urem := circuitUnitaryOfSet S (fun k ↦ (T k).P) α
  let Uij := edgeGate (fun k ↦ (T k).P) α s(i, j)
  have hU_eq : U = Uij * Urem := by
    rw [show U = circuitUnitary G (fun k ↦ (T k).P) α from rfl, circuitUnitary_eq_ofSet,
      ← Finset.insert_erase hmem, circuitUnitaryOfSet_insert hijS]
  have hstate_eq : qmcCircuitState G v θ φ = WithLp.toLp 2 (U *ᵥ (productKet ψ).ofLp) := by
    unfold qmcCircuitState
    have hfun : (fun k ↦ TauCeti.pauli (qmcAxisN (v k) (φ k))) = (fun k ↦ (T k).P) :=
      funext fun k ↦ (qmcPauliTriple_P (hv k) (φ k)).symm
    rw [hfun]
  have hKeq : (Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S) = K := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, S, K,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨_, hne, hadj'⟩
      refine ⟨fun h ↦ hne (by rw [h]), hadj'⟩
    · rintro ⟨hwj, hadj'⟩
      refine ⟨(G.ne_of_adj hadj').symm, ?_, hadj'⟩
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hwj rfl
      · exact hij h1
  have hLeq : (Finset.univ.erase j).filter (fun w ↦ s(j, w) ∈ S) = L := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, S, L,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨_, hne, hadj'⟩
      refine ⟨fun h ↦ hne (by rw [h, Sym2.eq_swap]), hadj'⟩
    · rintro ⟨hwi, hadj'⟩
      refine ⟨(G.ne_of_adj hadj').symm, ?_, hadj'⟩
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact hij h1.symm
      · exact hwi rfl
  have hcos_abs (e : Sym2 V) : Real.cos (2 * α e) = Real.cos (2 * θ e) := by
    dsimp only [α, qmcSignedAngle]
    rcases qmcEdgeSign_eq_one_or_neg_one v φ e with h | h <;> rw [h]
    · simp
    · simp [Real.cos_neg]
  have hall := circuitUnitaryOfSet_expect_all_ops S hS_nd hij hijS T α ψ hnorm hP0 hQ0 hV1
  have hall_j := circuitUnitaryOfSet_expect_all_ops S hS_nd hij.symm
    (by simpa [Sym2.eq_swap] using hijS) T α ψ hnorm hP0 hQ0 hV1
  have hPP0 := circuitUnitaryOfSet_expect_P_mul_P S hS_nd hij T α ψ hP0
  have hPP_energy : stateEnergy (Uremᴴ * twoQubitOp i j (T i).P (T j).P * Urem)
      (productKet ψ) = 0 := by
    rw [stateEnergy_eq_re, hPP0]; simp
  have hVi_eq : stateEnergy (Uremᴴ * singleQubitOp i (T i).V * Urem) (productKet ψ) = Vi := by
    have h1 := hall.1
    rw [hKeq] at h1
    rw [h1]
    exact Finset.prod_congr rfl fun k _ ↦ hcos_abs s(i, k)
  have hVj_eq : stateEnergy (Uremᴴ * singleQubitOp j (T j).V * Urem) (productKet ψ) = Vj := by
    have h1 := hall_j.1
    rw [hLeq] at h1
    rw [h1]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [Sym2.eq_swap]; exact hcos_abs s(l, j)
  have hQi_eq : stateEnergy (Uremᴴ * singleQubitOp i (T i).Q * Urem) (productKet ψ) = 0 := hall.2.1
  have hQj_eq : stateEnergy (Uremᴴ * singleQubitOp j (T j).Q * Urem) (productKet ψ) = 0 :=
    hall_j.2.1
  have hVV_eq :
      stateEnergy (Uremᴴ * twoQubitOp i j (T i).V (T j).V * Urem) (productKet ψ) = VV := by
    have h1 := hall.2.2.1
    rw [hKeq, hLeq] at h1
    rw [h1]
    have hPK_eq : ∏ k ∈ K \ L, Real.cos (2 * α s(i, k)) = PK :=
      Finset.prod_congr rfl fun k _ ↦ hcos_abs s(i, k)
    have hPL_eq : ∏ l ∈ L \ K, Real.cos (2 * α s(l, j)) = PL :=
      Finset.prod_congr rfl fun l _ ↦ hcos_abs s(l, j)
    rw [hPK_eq, hPL_eq]
  have hQQ_eq :
      stateEnergy (Uremᴴ * twoQubitOp i j (T i).Q (T j).Q * Urem) (productKet ψ) = QQ := by
    have h1 := hall.2.2.2.1
    rw [hKeq, hLeq] at h1
    rw [h1]
    have hPK_eq : ∏ k ∈ K \ L, Real.cos (2 * α s(i, k)) = PK :=
      Finset.prod_congr rfl fun k _ ↦ hcos_abs s(i, k)
    have hPL_eq : ∏ l ∈ L \ K, Real.cos (2 * α s(l, j)) = PL :=
      Finset.prod_congr rfl fun l _ ↦ hcos_abs s(l, j)
    rw [hPK_eq, hPL_eq]
  have hVQ_eq : stateEnergy (Uremᴴ * twoQubitOp i j (T i).V (T j).Q * Urem) (productKet ψ) = 0 :=
    hall.2.2.2.2.1
  have hQV_eq : stateEnergy (Uremᴴ * twoQubitOp i j (T i).Q (T j).V * Urem) (productKet ψ) = 0 :=
    hall.2.2.2.2.2.1
  have hPQ_eq : stateEnergy (Uremᴴ * twoQubitOp i j (T i).P (T j).Q * Urem) (productKet ψ) = 0 :=
    hall.2.2.2.2.2.2.1
  have hQP_eq : stateEnergy (Uremᴴ * twoQubitOp i j (T i).Q (T j).P * Urem) (productKet ψ) = 0 :=
    hall.2.2.2.2.2.2.2.1
  have hPV_eq : stateEnergy (Uremᴴ * twoQubitOp i j (T i).P (T j).V * Urem) (productKet ψ) = 0 :=
    hall.2.2.2.2.2.2.2.2.1
  have hVP_eq : stateEnergy (Uremᴴ * twoQubitOp i j (T i).V (T j).P * Urem) (productKet ψ) = 0 :=
    hall.2.2.2.2.2.2.2.2.2
  -- Step 1: rewrite energy as Uremᴴ * (Uijᴴ * qmcTerm i j * Uij) * Urem
  have hUij_eq : Uij =
      NormedSpace.exp (((α s(i, j) : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) := by
    simp [Uij, edgeGate_eq, edgePauli_mk _ hij]
  have hAH : (twoQubitOp i j (T i).P (T j).P).IsHermitian := by
    rw [Matrix.IsHermitian, twoQubitOp_conjTranspose hij, (T i).P_herm.eq, (T j).P_herm.eq]
  have hUij_unit : Uijᴴ * Uij = 1 := by
    rw [hUij_eq]
    exact Matrix.mem_unitaryGroup_iff'.mp (matrix_exp_I_smul_mem_unitaryGroup _ hAH _)
  have hUrem_unit : Uremᴴ * Urem = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (circuitUnitaryOfSet_mem_unitaryGroup S (fun k ↦ (T k).P_herm) α)
  have h1_energy : stateEnergy (Uremᴴ * (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * Urem)
      (productKet ψ) = 1 := by
    rw [mul_one, hUrem_unit, stateEnergy_eq_re, one_mulVec, star_dotProduct_self_eq_norm_sq,
      norm_productKet]
    simp [hnorm]
  have hrewrite : stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ) =
      stateEnergy (Uremᴴ * (Uijᴴ * qmcTerm i j * Uij) * Urem) (productKet ψ) := by
    rw [hstate_eq, stateEnergy_eq_re, stateEnergy_eq_re]
    congr 1
    rw [hU_eq, WithLp.ofLp_toLp, star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hrewrite, qmcTerm_eq_pauli_comb]
  -- Replace X_i X_j + Y_i Y_j + Z_i Z_j with local frame expansion
  have hsub_eq : (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      twoQubitOp i j pauliX pauliX - twoQubitOp i j pauliY pauliY -
      twoQubitOp i j pauliZ pauliZ =
      1 - (twoQubitOp i j pauliX pauliX + twoQubitOp i j pauliY pauliY +
        twoQubitOp i j pauliZ pauliZ) := by
    ext x y; simp; ring
  rw [hsub_eq, pauli_heisenberg_in_local_frames hv φ i j]
  -- Distribute Uijᴴ * _ * Uij across the linear combination
  have hconj_lin (c : ℝ) (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
      Uijᴴ * ((c : ℂ) • M) * Uij = (c : ℂ) • (Uijᴴ * M * Uij) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hconj_add (A B : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
      Uijᴴ * (A + B) * Uij = Uijᴴ * A * Uij + Uijᴴ * B * Uij := by
    simp only [mul_add, add_mul]
  have hconj_sub (A B : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
      Uijᴴ * (A - B) * Uij = Uijᴴ * A * Uij - Uijᴴ * B * Uij := by
    simp only [mul_sub, sub_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    hconj_sub, mul_one, hUij_unit]
  simp only [hconj_add, hconj_lin]
  rw [hUij_eq]
  rw [edgeGate_conj_P_mul_P (T := T) hij, edgeGate_conj_P_mul_Q (T := T) hij,
    edgeGate_conj_P_mul_V (T := T) hij, edgeGate_conj_Q_mul_P (T := T) hij,
    edgeGate_conj_Q_mul_Q (T := T) hij, edgeGate_conj_Q_mul_V (T := T) hij,
    edgeGate_conj_V_mul_P (T := T) hij, edgeGate_conj_V_mul_Q (T := T) hij,
    edgeGate_conj_V_mul_V (T := T) hij]
  -- Now distribute Uremᴴ * _ * Urem and take stateEnergy
  have hrem_add (A B : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
      Uremᴴ * (A + B) * Urem = Uremᴴ * A * Urem + Uremᴴ * B * Urem := by
    simp only [mul_add, add_mul]
  have hrem_sub (A B : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
      Uremᴴ * (A - B) * Urem = Uremᴴ * A * Urem - Uremᴴ * B * Urem := by
    simp only [mul_sub, sub_mul]
  have hrem_smul (c : ℝ) (A : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
      Uremᴴ * ((c : ℂ) • A) * Urem = (c : ℂ) • (Uremᴴ * A * Urem) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hhalf_smul (A : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
      stateEnergy ((1 / 2 : ℂ) • A) (productKet ψ) =
        (1 / 2 : ℝ) * stateEnergy A (productKet ψ) := by
    simpa using stateEnergy_real_smul (1 / 2 : ℝ) A (productKet ψ)
  have hse_sub (A B : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
      stateEnergy (A - B) (productKet ψ) =
        stateEnergy A (productKet ψ) - stateEnergy B (productKet ψ) := by
    rw [sub_eq_add_neg, stateEnergy_add, show -B = ((-1 : ℝ) : ℂ) • B by simp,
      stateEnergy_real_smul]
    ring
  simp only [hhalf_smul, hrem_sub, hrem_add, hrem_smul, hse_sub, stateEnergy_add,
    stateEnergy_real_smul, h1_energy, hPP_energy, hPQ_eq, hQP_eq, hPV_eq, hVP_eq,
    hVQ_eq, hQV_eq, hQi_eq, hQj_eq, hVi_eq, hVj_eq, hVV_eq, hQQ_eq]
  ring

end FixedAxisQmc


end Papers.arxiv_2209_02589
