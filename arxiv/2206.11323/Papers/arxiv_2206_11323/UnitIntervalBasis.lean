module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Dirichlet Sine and Neumann Cosine Hilbert Bases on `L²(0, 1)`

This module constructs the canonical real `L²(0, 1)` Hilbert bases
`{√2 sin((j + 1) π y)}_{j ∈ ℕ}` (`dirichletSineBasis`) and
`{1} ∪ {√2 cos(n π y)}_{n ≥ 1}` (`unitCosineBasis`) directly on Mathlib's
`Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))` and TauCeti's Fourier uniqueness theorems.

## Main definitions

* `UnitIntervalL2`: `Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))`.
* `dirichletEigenvalue`, `dirichletSineFun`, `dirichletSineL2`, `dirichletSineBasis`:
  Dirichlet Laplacian eigenvalues `((j + 1) π)²` and orthonormal sine Hilbert basis of `L²(0, 1)`.
* `unitCosineMode`, `unitCosineModeLp`, `unitCosineBasis`: orthonormal cosine Hilbert basis
  of `L²(0, 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

/-- Canonical real Hilbert space `L²(0, 1)`. -/
abbrev UnitIntervalL2 : Type :=
  Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

private lemma isFiniteMeasure_unitIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma isFiniteMeasure_unitIoc :
    IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)

/-- Continuous functions on `[0, 1]` belong to `L²(0, 1)`. -/
theorem memLp_unitInterval_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hIcc : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Inner product in `L²(0, 1)` as an interval integral over `[0, 1]`. -/
theorem inner_unitIntervalL2_eq_integral (f g : UnitIntervalL2) :
    ⟪f, g⟫ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  have hswap : (∫ x, g x * f x ∂volume.restrict (Ioo (0 : ℝ) 1)) =
      ∫ x, f x * g x ∂volume.restrict (Ioo (0 : ℝ) 1) :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm (g x) (f x))
  rw [hswap, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

/-! ### Trigonometric Orthogonality Helpers -/

private lemma integral_cos_int_mul_pi (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hm' : (m : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
    have hder : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
          (Real.cos ((m : ℝ) * Real.pi * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t ↦ (m : ℝ) * Real.pi * t) ((m : ℝ) * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
      have h2 := h1.sin.div_const ((m : ℝ) * Real.pi)
      refine h2.congr_deriv ?_
      field_simp [hm']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun t ↦ Real.cos ((m : ℝ) * Real.pi * t)).intervalIntegrable 0 1)]
    simp [mul_one, mul_zero, Real.sin_int_mul_pi]

/-! ### Dirichlet Eigenvalues and Sine Hilbert Basis on `(0, 1)` -/

/-- `k`-th Dirichlet eigenvalue `((k + 1) π)²` of `-d²/dy²` on `(0, 1)`. -/
def dirichletEigenvalue (k : ℕ) : ℝ := (((k : ℝ) + 1) * Real.pi) ^ 2

/-- Definitional unfolding of `dirichletEigenvalue`. -/
theorem dirichletEigenvalue_def (k : ℕ) :
    dirichletEigenvalue k = (((k : ℝ) + 1) * Real.pi) ^ 2 := by rfl

/-- Every Dirichlet eigenvalue is strictly positive. -/
theorem dirichletEigenvalue_pos (k : ℕ) : 0 < dirichletEigenvalue k := by
  rw [dirichletEigenvalue_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Normalized Dirichlet sine eigenfunction `φ_k(x) = √2 sin((k + 1) π x)`. -/
def dirichletSineFun (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x)

/-- Definitional unfolding of `dirichletSineFun`. -/
theorem dirichletSineFun_def (k : ℕ) (x : ℝ) :
    dirichletSineFun k x = Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x) := by rfl

/-- Boundary vanishing of `dirichletSineFun` at `0`. -/
theorem dirichletSineFun_zero (k : ℕ) : dirichletSineFun k 0 = 0 := by
  simp [dirichletSineFun_def]

/-- Boundary vanishing of `dirichletSineFun` at `1`. -/
theorem dirichletSineFun_one (k : ℕ) : dirichletSineFun k 1 = 0 := by
  rw [dirichletSineFun_def, mul_one]
  have h : (((k : ℝ) + 1) * Real.pi) = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.sin_nat_mul_pi, mul_zero]

/-- Membership of `dirichletSineFun k` in `L²(0, 1)`. -/
theorem memLp_dirichletSineFun (k : ℕ) :
    MemLp (dirichletSineFun k) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_unitInterval_of_continuousOn
    (by unfold dirichletSineFun; fun_prop : Continuous (dirichletSineFun k)).continuousOn

/-- Normalized Dirichlet sine eigenfunction in `L²(0, 1)`. -/
def dirichletSineL2 (k : ℕ) : UnitIntervalL2 :=
  (memLp_dirichletSineFun k).toLp (dirichletSineFun k)

/-- Definitional unfolding of `dirichletSineL2`. -/
theorem dirichletSineL2_def (k : ℕ) :
    dirichletSineL2 k = (memLp_dirichletSineFun k).toLp (dirichletSineFun k) := by rfl

/-- Inner product of two Dirichlet sine modes in `L²(0, 1)`. -/
theorem inner_dirichletSineL2 (j k : ℕ) :
    ⟪dirichletSineL2 j, dirichletSineL2 k⟫ = if j = k then 1 else 0 := by
  rw [inner_unitIntervalL2_eq_integral]
  have hae : (fun x ↦ dirichletSineL2 j x * dirichletSineL2 k x) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ dirichletSineFun j x * dirichletSineFun k x := by
    filter_upwards [(memLp_dirichletSineFun j).coeFn_toLp,
      (memLp_dirichletSineFun k).coeFn_toLp] with x hxj hxk
    rw [dirichletSineL2_def, dirichletSineL2_def, hxj, hxk]
  rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_congr_ae hae, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hprod : ∀ x : ℝ, dirichletSineFun j x * dirichletSineFun k x =
      Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x) -
        Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x) := fun x ↦ by
    rw [dirichletSineFun_def, dirichletSineFun_def]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have htrig := Real.cos_sub (((j : ℝ) + 1) * Real.pi * x) (((k : ℝ) + 1) * Real.pi * x)
    have htrig2 := Real.cos_add (((j : ℝ) + 1) * Real.pi * x) (((k : ℝ) + 1) * Real.pi * x)
    have h1 : (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x =
        ((j : ℝ) + 1) * Real.pi * x - ((k : ℝ) + 1) * Real.pi * x := by push_cast; ring
    have h2 : (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x =
        ((j : ℝ) + 1) * Real.pi * x + ((k : ℝ) + 1) * Real.pi * x := by push_cast; ring
    rw [h1, h2, htrig, htrig2]
    linear_combination Real.sin (((j : ℝ) + 1) * Real.pi * x) *
      Real.sin (((k : ℝ) + 1) * Real.pi * x) * hsq
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x ↦
      Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * x)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x ↦
      Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x)).intervalIntegrable 0 1),
    integral_cos_int_mul_pi, integral_cos_int_mul_pi]
  have hne : (j : ℤ) + (k : ℤ) + 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, sub_zero]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hsub : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    simp [hjk, hsub]

/-- Orthonormality of `{dirichletSineL2 k}` in `L²(0, 1)`. -/
theorem orthonormal_dirichletSineL2 : Orthonormal ℝ dirichletSineL2 := by
  rw [orthonormal_iff_ite]
  intro j k
  exact inner_dirichletSineL2 j k

private lemma orthogonal_span_dirichletSineL2_eq_bot :
    (Submodule.span ℝ (Set.range dirichletSineL2))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have := isFiniteMeasure_unitIoc
  have hg_mem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Lp.memLp g
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioc (0 : ℝ) 1) volume :=
    hg_mem.integrable one_le_two
  have hzero : ∀ k : ℕ, 0 < k →
      ∫ x in (0 : ℝ)..1, (g : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (1 - 0)) = 0 := by
    intro k hk
    have horth : ⟪dirichletSineL2 (k - 1), g⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (k - 1))) hg
    rw [inner_unitIntervalL2_eq_integral] at horth
    have hae : (fun x ↦ dirichletSineL2 (k - 1) x * g x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ Real.sqrt 2 * (g x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (1 - 0))) := by
      filter_upwards [(memLp_dirichletSineFun (k - 1)).coeFn_toLp] with x hx
      rw [dirichletSineL2_def, hx, dirichletSineFun_def]
      have hk1 : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
        have : k - 1 + 1 = k := Nat.sub_add_cancel hk
        exact_mod_cast this
      rw [hk1, sub_zero, sub_zero, div_one]
      ring
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul] at horth
    exact (mul_eq_zero.mp horth).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hae0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hg_int hzero
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae0
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- Orthonormal Hilbert basis `{dirichletSineL2 k}` of `L²(0, 1)`. -/
def dirichletSineBasis : HilbertBasis ℕ ℝ UnitIntervalL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletSineL2
    orthogonal_span_dirichletSineL2_eq_bot

/-- Evaluation of `dirichletSineBasis`. -/
@[simp]
theorem dirichletSineBasis_apply (k : ℕ) : dirichletSineBasis k = dirichletSineL2 k := by
  simp [dirichletSineBasis]

/-- Coordinate representation in `dirichletSineBasis`. -/
theorem dirichletSineBasis_repr_apply (f : UnitIntervalL2) (k : ℕ) :
    dirichletSineBasis.repr f k = ⟪dirichletSineL2 k, f⟫ := by
  rw [HilbertBasis.repr_apply_apply, dirichletSineBasis_apply]

/-! ### Neumann Cosine Hilbert Basis on `(0, 1)` -/

/-- Normalized cosine mode on `(0, 1)`: `1` for `n = 0` and `√2 cos(n π x)` for `n ≥ 1`. -/
def unitCosineMode (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 else Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x)

/-- Constant mode `unitCosineMode 0`. -/
theorem unitCosineMode_zero (x : ℝ) : unitCosineMode 0 x = 1 := by
  simp [unitCosineMode]

/-- Higher cosine modes `unitCosineMode (n + 1)`. -/
theorem unitCosineMode_succ (n : ℕ) (x : ℝ) :
    unitCosineMode (n + 1) x = Real.sqrt 2 * Real.cos (((n : ℝ) + 1) * Real.pi * x) := by
  simp [unitCosineMode]

/-- Membership of `unitCosineMode n` in `L²(0, 1)`. -/
theorem memLp_unitCosineMode (n : ℕ) :
    MemLp (unitCosineMode n) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine memLp_unitInterval_of_continuousOn ?_
  unfold unitCosineMode
  split_ifs <;> fun_prop

/-- Normalized cosine mode in `L²(0, 1)`. -/
def unitCosineModeLp (n : ℕ) : UnitIntervalL2 :=
  (memLp_unitCosineMode n).toLp (unitCosineMode n)

/-- Almost-everywhere representative of `unitCosineModeLp n`. -/
theorem coeFn_unitCosineModeLp (n : ℕ) :
    (unitCosineModeLp n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] unitCosineMode n :=
  (memLp_unitCosineMode n).coeFn_toLp

/-- Inner product of two cosine modes in `L²(0, 1)`. -/
theorem inner_unitCosineModeLp (m n : ℕ) :
    ⟪unitCosineModeLp m, unitCosineModeLp n⟫ = if m = n then 1 else 0 := by
  rw [inner_unitIntervalL2_eq_integral]
  have hae : (fun x ↦ unitCosineModeLp m x * unitCosineModeLp n x) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ unitCosineMode m x * unitCosineMode n x := by
    filter_upwards [coeFn_unitCosineModeLp m, coeFn_unitCosineModeLp n] with x hxm hxn
    rw [hxm, hxn]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  rcases m with _ | m <;> rcases n with _ | n
  · simp [unitCosineMode_zero]
  · simp only [unitCosineMode_zero, unitCosineMode_succ, one_mul,
      intervalIntegral.integral_const_mul]
    have hcast : ∀ x : ℝ, Real.cos (((n : ℝ) + 1) * Real.pi * x) =
        Real.cos ((((n + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) := fun x ↦ by push_cast; ring
    simp_rw [hcast]
    rw [integral_cos_int_mul_pi]
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hne, ↓reduceIte, mul_zero]
    simp
  · simp only [unitCosineMode_zero, unitCosineMode_succ, mul_one,
      intervalIntegral.integral_const_mul]
    have hcast : ∀ x : ℝ, Real.cos (((m : ℝ) + 1) * Real.pi * x) =
        Real.cos ((((m + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) := fun x ↦ by push_cast; ring
    simp_rw [hcast]
    rw [integral_cos_int_mul_pi]
    have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hne, ↓reduceIte, mul_zero]
    simp
  · have hprod : ∀ x : ℝ, unitCosineMode (m + 1) x * unitCosineMode (n + 1) x =
        Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) +
          Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x) := fun x ↦ by
      rw [unitCosineMode_succ, unitCosineMode_succ]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have htrig := Real.cos_sub (((m : ℝ) + 1) * Real.pi * x) (((n : ℝ) + 1) * Real.pi * x)
      have htrig2 := Real.cos_add (((m : ℝ) + 1) * Real.pi * x) (((n : ℝ) + 1) * Real.pi * x)
      have h1 : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x =
          ((m : ℝ) + 1) * Real.pi * x - ((n : ℝ) + 1) * Real.pi * x := by push_cast; ring
      have h2 : (((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x =
          ((m : ℝ) + 1) * Real.pi * x + ((n : ℝ) + 1) * Real.pi * x := by push_cast; ring
      rw [h1, h2, htrig, htrig2]
      linear_combination Real.cos (((m : ℝ) + 1) * Real.pi * x) *
        Real.cos (((n : ℝ) + 1) * Real.pi * x) * hsq
    simp_rw [hprod]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦
        Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x ↦
        Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x)).intervalIntegrable 0 1),
      integral_cos_int_mul_pi, integral_cos_int_mul_pi]
    have hne : (m : ℤ) + (n : ℤ) + 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, add_zero]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hmn, hsub]

/-- Orthonormality of `{unitCosineModeLp n}` in `L²(0, 1)`. -/
theorem orthonormal_unitCosineModeLp : Orthonormal ℝ unitCosineModeLp := by
  rw [orthonormal_iff_ite]
  exact inner_unitCosineModeLp

private lemma continuous_fourier_addCircle (k : ℤ) :
    Continuous (fun x : ℝ ↦ (fourier k (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) : ℂ)) := by
  have hfun : (fun x : ℝ ↦ (fourier k (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) : ℂ)) =
      fun x : ℝ ↦ Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑((1 : ℝ) - (-1 : ℝ))) := by
    ext x; exact fourier_coe_apply
  rw [hfun]
  fun_prop

private lemma orthogonal_span_unitCosineModeLp_eq_bot :
    (Submodule.span ℝ (Set.range unitCosineModeLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have := isFiniteMeasure_unitIoc
  have hg_mem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Lp.memLp g
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioc (0 : ℝ) 1) volume :=
    hg_mem.integrable one_le_two
  have hcos_zero : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, (g : ℝ → ℝ) x * Real.cos ((n : ℝ) * Real.pi * x) = 0 := by
    intro n
    have horth : ⟪unitCosineModeLp n, g⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self n)) hg
    rw [inner_unitIntervalL2_eq_integral] at horth
    rcases n with _ | n
    · have hae : (fun x ↦ unitCosineModeLp 0 x * g x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ g x * Real.cos ((0 : ℕ) * Real.pi * x) := by
        filter_upwards [coeFn_unitCosineModeLp 0] with x hx
        rw [hx, unitCosineMode_zero]
        simp
      rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one] at horth
    · have hae : (fun x ↦ unitCosineModeLp (n + 1) x * g x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ Real.sqrt 2 * (g x * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) := by
        filter_upwards [coeFn_unitCosineModeLp (n + 1)] with x hx
        rw [hx, unitCosineMode_succ]
        push_cast
        ring
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul] at horth
      exact (mul_eq_zero.mp horth).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
  -- Extend `g` evenly to `(-1, 1]` and apply TauCeti Fourier uniqueness.
  let G : ℝ → ℂ := fun x ↦ ((if 0 ≤ x then (g : ℝ → ℝ) x else (g : ℝ → ℝ) (-x) : ℝ) : ℂ)
  have hG_int_pos : IntegrableOn G (Ioc (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun x ↦ ((g : ℝ → ℝ) x : ℂ)) (Ioc (0 : ℝ) 1) volume :=
      hg_int.ofReal
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    simp [G, hx.1.le]
  have hG_int_neg : IntegrableOn G (Ioc (-1 : ℝ) 0) volume := by
    have hInt01 : IntervalIntegrable (g : ℝ → ℝ) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg_int
    have hIntNeg : IntervalIntegrable (fun x ↦ (g : ℝ → ℝ) (-x)) volume (-1) 0 := by
      simpa using (IntervalIntegrable.comp_sub_left hInt01 (c := (0 : ℝ))).symm
    have hIoc : IntegrableOn (fun x ↦ ((g : ℝ → ℝ) (-x) : ℂ)) (Ioc (-1 : ℝ) 0) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hIntNeg).ofReal
    have hae : (fun x ↦ ((g : ℝ → ℝ) (-x) : ℂ)) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 0)] G := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [G, not_le.mpr hx.2]
    exact hIoc.congr hae
  have hG_int : IntegrableOn G (Ioc (-1 : ℝ) 1) volume := by
    have hunion : Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 = Ioc (-1 : ℝ) 1 :=
      Ioc_union_Ioc_eq_Ioc (by norm_num) zero_le_one
    rw [← hunion]
    exact hG_int_neg.union hG_int_pos
  have hfc : ∀ m : ℤ, fourierCoeffOn (show (-1 : ℝ) < 1 by norm_num) G m = 0 := by
    intro m
    rw [fourierCoeffOn_eq_integral]
    have hint_all : IntervalIntegrable
        (fun x : ℝ ↦ fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x) volume (-1) 1 := by
      have hIoc_int : IntegrableOn
          (fun x : ℝ ↦ fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x)
          (Ioc (-1 : ℝ) 1) volume := by
        refine Integrable.bdd_mul (c := 1) hG_int
          ((continuous_fourier_addCircle (-m)).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self) ?_
        filter_upwards with x
        simp [Complex.norm_exp, div_eq_mul_inv]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hIoc_int
    have hsplit : ∫ x in (-1 : ℝ)..1,
        fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x =
        (∫ x in (-1 : ℝ)..0, fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x) +
        (∫ x in (0 : ℝ)..1, fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x) := by
      have h1 : IntervalIntegrable
          (fun x : ℝ ↦ fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x) volume (-1) 0 :=
        hint_all.mono_set (uIcc_subset_uIcc (left_mem_uIcc)
          (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)))
      have h2 : IntervalIntegrable
          (fun x : ℝ ↦ fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x) volume 0 1 :=
        hint_all.mono_set (uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)) right_mem_uIcc)
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hneg_part : ∫ x in (-1 : ℝ)..0,
        fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x =
        ∫ x in (0 : ℝ)..1,
          fourier m (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • ((g : ℝ → ℝ) x : ℂ) := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ ↦ fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [neg_zero] at hsub
      rw [← hsub, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hGneg : G (-x) = ((g : ℝ → ℝ) x : ℂ) := by
        simp [G, not_le.mpr (neg_lt_zero.mpr hx.1)]
      have hfour : (fourier (-m) ((-x : ℝ) : AddCircle ((1 : ℝ) - (-1 : ℝ))) : ℂ) =
          (fourier m (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) : ℂ) := by
        simp only [fourier_coe_apply, Int.cast_neg]
        congr 1; push_cast; ring
      simp only [smul_eq_mul, hGneg, hfour]
    have hpos_part : ∫ x in (0 : ℝ)..1,
        fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • G x =
        ∫ x in (0 : ℝ)..1,
          fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • ((g : ℝ → ℝ) x : ℂ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp [G, hx.1.le]
    have hInt_m : ∀ k : ℤ, IntervalIntegrable
        (fun x : ℝ ↦ fourier k (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • ((g : ℝ → ℝ) x : ℂ))
        volume 0 1 := fun k ↦ by
      have hIoc_int : IntegrableOn
          (fun x : ℝ ↦ fourier k (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • ((g : ℝ → ℝ) x : ℂ))
          (Ioc (0 : ℝ) 1) volume := by
        refine Integrable.bdd_mul (c := 1) hg_int.ofReal
          ((continuous_fourier_addCircle k).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self) ?_
        filter_upwards with x
        simp [Complex.norm_exp, div_eq_mul_inv]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hIoc_int
    rw [hsplit, hneg_part, hpos_part, ← intervalIntegral.integral_add (hInt_m m) (hInt_m (-m))]
    have hsum_eq : ∀ x : ℝ,
        fourier m (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • ((g : ℝ → ℝ) x : ℂ) +
        fourier (-m) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • ((g : ℝ → ℝ) x : ℂ) =
        ((2 * ((g : ℝ → ℝ) x * Real.cos ((m.natAbs : ℝ) * Real.pi * x)) : ℝ) : ℂ) := fun x ↦ by
      simp only [smul_eq_mul, fourier_coe_apply, Int.cast_neg]
      have hT : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
      rw [hT]
      have hexp1 : 2 * ↑Real.pi * Complex.I * ↑m * ↑x / ↑(2 : ℝ) =
          (((m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hexp2 : 2 * ↑Real.pi * Complex.I * -↑m * ↑x / ↑(2 : ℝ) =
          ((-((m : ℝ) * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp1, hexp2, ← add_mul]
      have hcos_id : Complex.exp ((((m : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((-((m : ℝ) * Real.pi * x) : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.cos ((m : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [hcos_id]
      have habs : Real.cos ((m : ℝ) * Real.pi * x) = Real.cos ((m.natAbs : ℝ) * Real.pi * x) := by
        rcases Int.natAbs_eq m with hm | hm
        · have hmR : (m : ℝ) = (m.natAbs : ℝ) := by
            rw [← Int.cast_natCast]; exact congrArg (Int.cast (R := ℝ)) hm
          rw [hmR]
        · have hmR : (m : ℝ) = -(m.natAbs : ℝ) := by
            rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg (Int.cast (R := ℝ)) hm
          rw [hmR, show -(m.natAbs : ℝ) * Real.pi * x = -((m.natAbs : ℝ) * Real.pi * x) by ring,
            Real.cos_neg]
      rw [habs]
      push_cast; ring
    simp_rw [hsum_eq]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, hcos_zero m.natAbs,
      mul_zero, Complex.ofReal_zero, smul_zero]
  have haeG := hG_int.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero
    (show (-1 : ℝ) < 1 by norm_num) hfc
  have hae_sub : G =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left (by norm_num))) haeG
  have hae0 : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    have hx' : ((g : ℝ → ℝ) x : ℂ) = 0 := by simpa [G, hxIoo.1.le] using hx
    exact Complex.ofReal_eq_zero.mp hx'
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- Orthonormal cosine Hilbert basis `{1} ∪ {√2 cos(n π x)}_{n ≥ 1}` of `L²(0, 1)`. -/
def unitCosineBasis : HilbertBasis ℕ ℝ UnitIntervalL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_unitCosineModeLp
    orthogonal_span_unitCosineModeLp_eq_bot

/-- Evaluation of `unitCosineBasis`. -/
@[simp]
theorem unitCosineBasis_apply (n : ℕ) : unitCosineBasis n = unitCosineModeLp n := by
  simp [unitCosineBasis]

/-- Coordinate representation in `unitCosineBasis`. -/
theorem unitCosineBasis_repr_apply (f : UnitIntervalL2) (n : ℕ) :
    unitCosineBasis.repr f n = ⟪unitCosineModeLp n, f⟫ := by
  rw [HilbertBasis.repr_apply_apply, unitCosineBasis_apply]

/-- Parseval identity for `unitCosineBasis`. -/
theorem hasSum_unitCosineBasis_repr_sq (f : UnitIntervalL2) :
    HasSum (fun n : ℕ ↦ (unitCosineBasis.repr f n) ^ 2) (‖f‖ ^ 2) := by
  have h := unitCosineBasis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [unitCosineBasis_repr_apply, unitCosineBasis_apply, real_inner_comm f (unitCosineModeLp n),
    sq]

/-- Cosine Fourier coefficients of a constant function on `(0, 1)`. -/
theorem unitCosineBasis_repr_const (c : ℝ)
    (hc : MemLp (fun _ : ℝ ↦ c) 2 (volume.restrict (Ioo (0 : ℝ) 1))) (n : ℕ) :
    unitCosineBasis.repr (hc.toLp (fun _ : ℝ ↦ c)) n = if n = 0 then c else 0 := by
  have hce : hc.toLp (fun _ : ℝ ↦ c) = c • unitCosineModeLp 0 := by
    refine Lp.ext ?_
    filter_upwards [hc.coeFn_toLp, Lp.coeFn_smul c (unitCosineModeLp 0),
      coeFn_unitCosineModeLp 0] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, unitCosineMode_zero, mul_one]
  rw [hce, unitCosineBasis_repr_apply, inner_smul_right, inner_unitCosineModeLp]
  split_ifs <;> simp

end Papers.arxiv_2206_11323
