module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier Integral Formulas for Perfect Partition Counts and Moments

This module establishes under standard Lean axioms the deterministic and expectation Fourier
integral representations for the number `Z_n = perfectPartitionCount ν n X` of perfect ordered
partitions of `Fin n` into `ν` nonempty parts, together with their first and second moments under
the independent discrete uniform law `uniformIccPiMeasure n M` on `{1, …, M}^n`
(`arXiv:2210.00656`).

On the canonical integration cube `fourierCube ν = [-π, π]^ν`, Fourier orthogonality converts the
equal-part-sum condition `ν Y_a - ∑_b Y_b = 0` into a product of single-variable character
integrals. Because a nonzero total sum `∑_j X_j ≠ 0` forces every part with `ν Y_a = ∑_j X_j` to
be nonempty, the sum over ordered partitions extends to all functions `Fin n → Fin ν` and factors
over `j : Fin n` into the character kernel `perfectCharKernel ν x (X j)`. Taking expectations under
`uniformIccPiMeasure n M` yields exact integral formulas for `𝔼[Z_n]` and `𝔼[Z_n^2]`, together with
set-splitting remainder bounds for asymptotic localization.

## Main declarations

* **Canonical integration cube**:
  `fourierCube`, `fourierCube_def`, `mem_fourierCube_iff`, `zero_mem_fourierCube`,
  `measurableSet_fourierCube`, `volume_fourierCube`, `volume_real_fourierCube`,
  `isCompact_fourierCube`, `integrableOn_fourierCube_of_continuous`,
  `setIntegral_fourierCube_prod`.
* **Fourier orthogonality**:
  `integral_exp_I_mul_int_Icc_neg_pi_pi`, `integral_exp_I_mul_sum_fourierCube`.
* **Deterministic integral identity**:
  `perfectPartitionCount_eq_integral_of_sum_ne_zero`, `perfectPartitionCount_eq_integral_of_pos`,
  `perfectPartitionCount_real_eq_integral_of_sum_ne_zero`,
  `perfectPartitionCount_real_eq_integral_of_pos`.
* **Finite-sum integration and first-moment integral formula**:
  `uniformIccPiMeasure_eq_uniformOn`, `integrable_uniformIccPiMeasure`,
  `integral_uniformIccPiMeasure`, `integral_prod_uniformIccPiMeasure`,
  `memLp_perfectPartitionCount`, `integrable_perfectPartitionCount`,
  `integrable_sq_perfectPartitionCount`, `continuous_integral_perfectCharKernel`,
  `integral_perfectPartitionCount_eq_complex`, `integral_perfectPartitionCount_eq_sum_charFun`,
  `integral_perfectPartitionCount_eq_re`,
  `abs_integral_perfectPartitionCount_sub_setIntegral_le`.
* **Second-moment integral formula and kernel covariance expansion**:
  `perfectCharKernel_mul_conj`, `integral_perfectCharKernel_mul_conj_uniformIccMeasure`,
  `continuous_integral_perfectCharKernel_mul_conj`,
  `sq_perfectPartitionCount_eq_integral_of_sum_ne_zero`,
  `sq_perfectPartitionCount_eq_integral_of_pos`,
  `integral_sq_perfectPartitionCount_eq_complex`,
  `integral_sq_perfectPartitionCount_eq_sum_charFun`,
  `integral_sq_perfectPartitionCount_eq_re`,
  `abs_integral_sq_perfectPartitionCount_sub_setIntegral_le`,
  `integral_sq_perfectPartitionCount_le_add`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.00656`):
* Section 2, lines 122–236 (, `\eqref{new1}`, `\eqref{new1.5}`, `\eqref{new1.51}`):
  `perfectPartitionCount_eq_integral_of_sum_ne_zero`,
  `perfectPartitionCount_eq_integral_of_pos`,
  `integral_perfectPartitionCount_eq_complex`,
  `sq_perfectPartitionCount_eq_integral_of_sum_ne_zero`,
  `integral_sq_perfectPartitionCount_eq_complex`.
* Section 4, lines 1062–1067 (`\eqref{Eg=}`):
  `integral_perfectCharKernel_mul_conj_uniformIccMeasure`,
  `integral_sq_perfectPartitionCount_eq_sum_charFun`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2210_00656

/-! ### Canonical Fourier integration cube -/

/-- The canonical `ν`-dimensional Fourier integration cube `[-π, π]^ν ⊆ (Fin ν → ℝ)`. -/
noncomputable def fourierCube (ν : ℕ) : Set (Fin ν → ℝ) :=
  Set.pi Set.univ fun _ : Fin ν ↦ Set.Icc (-Real.pi) Real.pi

/-- Unfolding lemma for `fourierCube`. -/
lemma fourierCube_def (ν : ℕ) :
    fourierCube ν = Set.pi Set.univ fun _ : Fin ν ↦ Set.Icc (-Real.pi) Real.pi :=
  rfl

@[simp, grind =]
theorem mem_fourierCube_iff {ν : ℕ} {x : Fin ν → ℝ} :
    x ∈ fourierCube ν ↔ ∀ a : Fin ν, x a ∈ Set.Icc (-Real.pi) Real.pi := by
  simp only [fourierCube, Set.mem_pi, Set.mem_univ, true_implies]

/-- The origin lies in `fourierCube ν` for every `ν`. -/
theorem zero_mem_fourierCube (ν : ℕ) : (0 : Fin ν → ℝ) ∈ fourierCube ν := by
  rw [mem_fourierCube_iff]
  intro _
  exact ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩

/-- `fourierCube ν` is a measurable subset of `Fin ν → ℝ`. -/
theorem measurableSet_fourierCube (ν : ℕ) : MeasurableSet (fourierCube ν) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The Lebesgue measure of `fourierCube ν` is `(2π)^ν`. -/
theorem volume_fourierCube (ν : ℕ) :
    volume (fourierCube ν) = ENNReal.ofReal ((2 * Real.pi) ^ ν) := by
  rw [fourierCube_def]
  change (Measure.pi fun _ : Fin ν ↦ (volume : Measure ℝ))
      (Set.pi Set.univ fun _ : Fin ν ↦ Set.Icc (-Real.pi) Real.pi) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- The real-valued Lebesgue measure of `fourierCube ν` is `(2π)^ν`. -/
theorem volume_real_fourierCube (ν : ℕ) : volume.real (fourierCube ν) = (2 * Real.pi) ^ ν := by
  rw [measureReal_def, volume_fourierCube, ENNReal.toReal_ofReal (by positivity)]

/-- `fourierCube ν` is compact. -/
theorem isCompact_fourierCube (ν : ℕ) : IsCompact (fourierCube ν) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every continuous function on `Fin ν → ℝ` is integrable on `fourierCube ν`. -/
theorem integrableOn_fourierCube_of_continuous {E : Type*} [NormedAddCommGroup E] {ν : ℕ}
    {f : (Fin ν → ℝ) → E} (hf : Continuous f) :
    IntegrableOn f (fourierCube ν) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_fourierCube ν)

/-- Factoring the set integral over `fourierCube ν` of a coordinatewise product. -/
theorem setIntegral_fourierCube_prod {𝕜 : Type*} [RCLike 𝕜] (ν : ℕ) (f : Fin ν → ℝ → 𝕜) :
    ∫ x in fourierCube ν, ∏ a : Fin ν, f a (x a) =
      ∏ a : Fin ν, ∫ t in Set.Icc (-Real.pi) Real.pi, f a t := by
  rw [fourierCube_def]
  change ∫ x, (∏ a : Fin ν, f a (x a)) ∂((Measure.pi fun _ : Fin ν ↦ (volume : Measure ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin ν ↦ Set.Icc (-Real.pi) Real.pi)) = _
  rw [Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

/-! ### Fourier orthogonality on `[-π, π]` and `[-π, π]^ν` -/

/-- One-dimensional Fourier orthogonality on `[-π, π]`: the integral of `exp(i m x)` equals `2π`
when `m = 0` and `0` for every nonzero integer `m`. -/
theorem integral_exp_I_mul_int_Icc_neg_pi_pi (m : ℤ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (x : ℂ) * (m : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hfun : (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (m : ℂ))) =
        fun x : ℝ ↦ Complex.exp ((Complex.I * (m : ℂ)) * (x : ℂ)) := by
      funext x
      congr 1
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have hperiod : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
        Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hperiod, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- Multi-dimensional Fourier orthogonality on `fourierCube ν`: the normalized integral of
`exp(i ∑_a x_a m_a)` equals `1` if `m = 0` identically and `0` otherwise. -/
theorem integral_exp_I_mul_sum_fourierCube (ν : ℕ) (m : Fin ν → ℤ) :
    ((2 * Real.pi : ℂ) ^ ν)⁻¹ *
        ∫ x in fourierCube ν, Complex.exp (Complex.I * ∑ a : Fin ν, (x a : ℂ) * (m a : ℂ)) =
      if ∀ a : Fin ν, m a = 0 then 1 else 0 := by
  have hfun :
      (fun x : Fin ν → ℝ ↦ Complex.exp (Complex.I * ∑ a : Fin ν, (x a : ℂ) * (m a : ℂ))) =
        fun x : Fin ν → ℝ ↦ ∏ a : Fin ν, Complex.exp (Complex.I * (x a : ℂ) * (m a : ℂ)) := by
    funext x
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun a _ ↦ congrArg Complex.exp ?_
    ring
  rw [hfun, setIntegral_fourierCube_prod ν
    (fun a t ↦ Complex.exp (Complex.I * (t : ℂ) * (m a : ℂ)))]
  simp_rw [integral_exp_I_mul_int_Icc_neg_pi_pi]
  split_ifs with hm
  · have hprod : (∏ a : Fin ν, if m a = 0 then (2 * Real.pi : ℂ) else 0) =
        (2 * Real.pi : ℂ) ^ ν := by
      rw [Finset.prod_congr rfl fun a _ ↦ ite_eq_left (hm a), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hprod]
    have h2pi : (2 * Real.pi : ℂ) ^ ν ≠ 0 := by
      exact pow_ne_zero ν (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact inv_mul_cancel₀ h2pi
  · push Not at hm
    obtain ⟨a₀, ha₀⟩ := hm
    have hprod : (∏ a : Fin ν, if m a = 0 then (2 * Real.pi : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a₀) (ite_eq_right ha₀)
    rw [hprod, mul_zero]

/-! ### Deterministic Fourier integral representation of `perfectPartitionCount` -/

private def relaxedPartDiff {ν n : ℕ} (X : Fin n → ℤ) (f : Fin n → Fin ν) (a : Fin ν) : ℤ :=
  (ν : ℤ) * (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ f j = a, X j) - ∑ j : Fin n, X j

private lemma sum_mul_relaxedPartDiff_eq {ν n : ℕ} (X : Fin n → ℤ) (f : Fin n → Fin ν)
    (x : Fin ν → ℝ) :
    ∑ a : Fin ν, (x a : ℂ) * (relaxedPartDiff X f a : ℂ) =
      ∑ j : Fin n, (partDiffCoord ν x (f j) : ℂ) * (X j : ℂ) := by
  have hfiber :
      ∑ a : Fin ν, ((ν : ℂ) * (x a : ℂ)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = a), (X j : ℂ) =
        ∑ j : Fin n, ((ν : ℂ) * (x (f j) : ℂ)) * (X j : ℂ) := by
    calc
      ∑ a : Fin ν, ((ν : ℂ) * (x a : ℂ)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = a), (X j : ℂ)
          = ∑ a : Fin ν, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = a),
              ((ν : ℂ) * (x (f j) : ℂ)) * (X j : ℂ) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ j : Fin n, ((ν : ℂ) * (x (f j) : ℂ)) * (X j : ℂ) := by
            exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hsum_sub :
      ∑ a : Fin ν, (x a : ℂ) * (relaxedPartDiff X f a : ℂ) =
        (∑ a : Fin ν, ((ν : ℂ) * (x a : ℂ)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ f j = a), (X j : ℂ)) -
          (∑ a : Fin ν, (x a : ℂ)) * (∑ j : Fin n, (X j : ℂ)) := by
    simp only [relaxedPartDiff, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
      mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsum_sub, hfiber, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partDiffCoord_def]
  push_cast
  ring

private lemma prod_perfectCharKernel_eq_sum_exp {ν n : ℕ} (X : Fin n → ℤ) (x : Fin ν → ℝ) :
    ∏ j : Fin n, perfectCharKernel ν x (X j) =
      ∑ f : Fin n → Fin ν,
        Complex.exp (Complex.I * ∑ a : Fin ν, (x a : ℂ) * (relaxedPartDiff X f a : ℂ)) := by
  simp_rw [perfectCharKernel_def]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [sum_mul_relaxedPartDiff_eq, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ congrArg Complex.exp ?_
  ring

private lemma card_filter_relaxedPartDiff_eq_zero {ν n : ℕ} {X : Fin n → ℤ}
    (hsum : ∑ j : Fin n, X j ≠ 0) :
    (Finset.univ.filter fun f : Fin n → Fin ν ↦ ∀ a : Fin ν, relaxedPartDiff X f a = 0).card =
      perfectPartitionCount ν n X := by
  rw [perfectPartitionCount_def]
  refine Finset.card_bij
    (fun (f : Fin n → Fin ν)
      (hf : f ∈ Finset.univ.filter fun f ↦ ∀ a : Fin ν, relaxedPartDiff X f a = 0) ↦
      (OrderedSetPartition.equivSurjection n ν).symm ⟨f, fun a ↦ by
        by_contra hnone
        push Not at hnone
        have hempty : (Finset.univ.filter fun j : Fin n ↦ f j = a) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ ↦ hnone j
        have ha := (Finset.mem_filter.mp hf).2 a
        simp only [relaxedPartDiff, hempty, Finset.sum_empty, mul_zero, zero_sub, neg_eq_zero] at ha
        exact hsum ha⟩)
    ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (isPerfectPartition_iff_mul_sum_eq X _).mpr fun a ↦ ?_⟩
    rw [OrderedSetPartition.equivSurjection_symm_apply_parts]
    have ha := (Finset.mem_filter.mp hf).2 a
    exact sub_eq_zero.mp ha
  · intro f₁ hf₁ f₂ hf₂ heq
    have hval := congrArg (fun S ↦ (OrderedSetPartition.equivSurjection n ν S).1) heq
    simpa only [Equiv.apply_symm_apply] using hval
  · intro S hS
    have hperf : IsPerfectPartition X S := (Finset.mem_filter.mp hS).2
    refine ⟨S.partOf, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun a ↦ ?_⟩
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ S.partOf j = a) = S.parts a := by
        ext j
        simp [OrderedSetPartition.partOf_eq_iff]
      rw [relaxedPartDiff, hfilt]
      exact sub_eq_zero.mpr ((isPerfectPartition_iff_mul_sum_eq X S).mp hperf a)
    · apply (OrderedSetPartition.equivSurjection n ν).injective
      ext j
      simp

/-- Deterministic Fourier integral representation of `perfectPartitionCount ν n X` whenever the
total weight sum `∑ j, X j` is nonzero. -/
theorem perfectPartitionCount_eq_integral_of_sum_ne_zero (ν : ℕ) {n : ℕ} {X : Fin n → ℤ}
    (hsum : ∑ j : Fin n, X j ≠ 0) :
    (perfectPartitionCount ν n X : ℂ) =
      ((2 * Real.pi : ℂ) ^ ν)⁻¹ *
        ∫ x in fourierCube ν, ∏ j : Fin n, perfectCharKernel ν x (X j) := by
  have hfun : (fun x : Fin ν → ℝ ↦ ∏ j : Fin n, perfectCharKernel ν x (X j)) =
      fun x : Fin ν → ℝ ↦
        ∑ f : Fin n → Fin ν,
          Complex.exp (Complex.I * ∑ a : Fin ν, (x a : ℂ) * (relaxedPartDiff X f a : ℂ)) :=
    funext (prod_perfectCharKernel_eq_sum_exp X)
  rw [hfun, integral_finsetSum]
  · rw [Finset.mul_sum]
    simp_rw [integral_exp_I_mul_sum_fourierCube]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_relaxedPartDiff_eq_zero hsum]
  · intro f _
    exact integrableOn_fourierCube_of_continuous (by fun_prop)

/-- Deterministic Fourier integral representation of `perfectPartitionCount ν n X` for `1 ≤ n`
strictly positive integer weights `X`. -/
theorem perfectPartitionCount_eq_integral_of_pos (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) {X : Fin n → ℤ}
    (hX : ∀ j : Fin n, 0 < X j) :
    (perfectPartitionCount ν n X : ℂ) =
      ((2 * Real.pi : ℂ) ^ ν)⁻¹ *
        ∫ x in fourierCube ν, ∏ j : Fin n, perfectCharKernel ν x (X j) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : 0 < ∑ j : Fin n, X j := Finset.sum_pos (fun j _ ↦ hX j) hne
  exact perfectPartitionCount_eq_integral_of_sum_ne_zero ν hpos.ne'

/-- Real-part form of `perfectPartitionCount_eq_integral_of_sum_ne_zero`. -/
theorem perfectPartitionCount_real_eq_integral_of_sum_ne_zero (ν : ℕ) {n : ℕ} {X : Fin n → ℤ}
    (hsum : ∑ j : Fin n, X j ≠ 0) :
    (perfectPartitionCount ν n X : ℝ) =
      ((2 * Real.pi) ^ ν)⁻¹ *
        (∫ x in fourierCube ν, ∏ j : Fin n, perfectCharKernel ν x (X j)).re := by
  have h := congrArg Complex.re (perfectPartitionCount_eq_integral_of_sum_ne_zero ν hsum)
  have hcast : ((2 * Real.pi : ℂ) ^ ν)⁻¹ = ((((2 * Real.pi) ^ ν)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.natCast_re] at h
  exact h

/-- Real-part form of `perfectPartitionCount_eq_integral_of_pos`. -/
theorem perfectPartitionCount_real_eq_integral_of_pos (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) {X : Fin n → ℤ}
    (hX : ∀ j : Fin n, 0 < X j) :
    (perfectPartitionCount ν n X : ℝ) =
      ((2 * Real.pi) ^ ν)⁻¹ *
        (∫ x in fourierCube ν, ∏ j : Fin n, perfectCharKernel ν x (X j)).re := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : 0 < ∑ j : Fin n, X j := Finset.sum_pos (fun j _ ↦ hX j) hne
  exact perfectPartitionCount_real_eq_integral_of_sum_ne_zero ν hpos.ne'

/-! ### Finite-sum integration under `uniformIccPiMeasure` and first-moment formula -/

/-- `uniformIccMeasure M` is a finite measure for every `M : ℕ`. -/
instance instIsFiniteMeasureUniformIccMeasure (M : ℕ) :
    IsFiniteMeasure (uniformIccMeasure M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [uniformIccMeasure_zero]
    infer_instance
  · have := isProbabilityMeasure_uniformIccMeasure hM
    infer_instance

/-- `uniformIccPiMeasure n M` is a finite measure for every `n M : ℕ`. -/
instance instIsFiniteMeasureUniformIccPiMeasure (n M : ℕ) :
    IsFiniteMeasure (uniformIccPiMeasure n M) := by
  rw [uniformIccPiMeasure_def]
  infer_instance

private lemma card_piFinset_Icc_one (n M : ℕ) :
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℤ) M).card = M ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  simp

/-- The product measure `uniformIccPiMeasure n M` equals the discrete uniform measure on the finite
box `{1, …, M}^n`. -/
theorem uniformIccPiMeasure_eq_uniformOn (n M : ℕ) :
    uniformIccPiMeasure n M =
      uniformOn ((Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℤ) M) : Set (Fin n → ℤ)) := by
  refine Measure.ext_of_singleton fun X ↦ ?_
  rw [uniformIccPiMeasure_def, Measure.pi_singleton, Finset.uniformOn_coe_finset_apply_singleton,
    card_piFinset_Icc_one]
  simp_rw [uniformIccMeasure_apply_singleton, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_Icc]
  by_cases hX : ∀ j : Fin n, 1 ≤ X j ∧ X j ≤ (M : ℤ)
  · rw [ite_eq_left hX, Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hX j), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  · rw [ite_eq_right hX]
    push Not at hX
    obtain ⟨j₀, hj₀⟩ := hX
    exact Finset.prod_eq_zero (Finset.mem_univ j₀)
      (ite_eq_right fun h ↦ not_le_of_gt (hj₀ h.1) h.2)

/-- Every function on `Fin n → ℤ` is integrable against `uniformIccPiMeasure n M`. -/
@[simp]
theorem integrable_uniformIccPiMeasure {E : Type*} [SeminormedAddGroup E] (n M : ℕ)
    (g : (Fin n → ℤ) → E) :
    Integrable g (uniformIccPiMeasure n M) := by
  rw [uniformIccPiMeasure_eq_uniformOn]
  exact Finset.integrable_uniformOn_finset _ g

/-- Integration against `uniformIccPiMeasure n M` is the normalized finite sum over
`Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (1 : ℤ) M)`. -/
theorem integral_uniformIccPiMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n M : ℕ) (g : (Fin n → ℤ) → E) :
    ∫ X, g X ∂uniformIccPiMeasure n M =
      ((M : ℝ)⁻¹ ^ n) •
        ∑ X ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (1 : ℤ) M), g X := by
  rw [uniformIccPiMeasure_eq_uniformOn, Finset.integral_uniformOn_finset, card_piFinset_Icc_one,
    Nat.cast_pow, inv_pow]

/-- Expectation of a coordinatewise product under `uniformIccPiMeasure n M` factors into the
product of marginal expectations under `uniformIccMeasure M`. -/
theorem integral_prod_uniformIccPiMeasure (n M : ℕ) (h : Fin n → ℤ → ℂ) :
    ∫ X, (∏ j : Fin n, h j (X j)) ∂uniformIccPiMeasure n M =
      ∏ j : Fin n, ∫ η, h j η ∂uniformIccMeasure M := by
  rw [uniformIccPiMeasure_def]
  exact integral_fintype_prod_eq_prod h

/-- `perfectPartitionCount ν n` lies in `L^2` of `uniformIccPiMeasure n M`. -/
theorem memLp_perfectPartitionCount (ν n M : ℕ) :
    MemLp (fun X ↦ (perfectPartitionCount ν n X : ℝ)) 2 (uniformIccPiMeasure n M) := by
  have hm : Measurable (fun X ↦ (perfectPartitionCount ν n X : ℝ)) := .of_discrete
  refine MemLp.of_bound hm.aestronglyMeasurable
    (Fintype.card (OrderedSetPartition n ν) : ℝ) (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast perfectPartitionCount_le_card ν n X

/-- `perfectPartitionCount ν n` is integrable against `uniformIccPiMeasure n M`. -/
theorem integrable_perfectPartitionCount (ν n M : ℕ) :
    Integrable (fun X ↦ (perfectPartitionCount ν n X : ℝ)) (uniformIccPiMeasure n M) :=
  integrable_uniformIccPiMeasure n M _

/-- `(perfectPartitionCount ν n)^2` is integrable against `uniformIccPiMeasure n M`. -/
theorem integrable_sq_perfectPartitionCount (ν n M : ℕ) :
    Integrable (fun X ↦ (perfectPartitionCount ν n X : ℝ) ^ 2) (uniformIccPiMeasure n M) :=
  integrable_uniformIccPiMeasure n M _

/-- Continuity of `x ↦ 𝔼[perfectCharKernel ν x X]` under `uniformIccMeasure M`. -/
theorem continuous_integral_perfectCharKernel (ν M : ℕ) :
    Continuous (fun x : Fin ν → ℝ ↦ ∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M) := by
  have hfun : (fun x : Fin ν → ℝ ↦ ∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M) =
      fun x : Fin ν → ℝ ↦ ∑ a : Fin ν, uniformIccCharFun M (partDiffCoord ν x a) :=
    funext (integral_perfectCharKernel_uniformIccMeasure ν M)
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun a _ ↦
    (continuous_uniformIccCharFun M).comp (continuous_partDiffCoord ν a)

/-- First-moment Fourier integral formula for `𝔼[perfectPartitionCount ν n]` when `1 ≤ n`. -/
theorem integral_perfectPartitionCount_eq_complex (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ((∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n M : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ ν)⁻¹ *
        ∫ x in fourierCube ν, (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M) ^ n := by
  let s : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℤ) M
  rw [integral_uniformIccPiMeasure, smul_eq_mul]
  push_cast
  have hterm : ∀ X ∈ s,
      (perfectPartitionCount ν n X : ℂ) =
        ((2 * Real.pi : ℂ) ^ ν)⁻¹ *
          ∫ x in fourierCube ν, ∏ j : Fin n, perfectCharKernel ν x (X j) := by
    intro X hX
    refine perfectPartitionCount_eq_integral_of_pos ν hn fun j ↦ ?_
    have hj := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hX j)).1
    omega
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, mul_comm ((M : ℂ)⁻¹ ^ n),
    mul_assoc]
  congr 1
  rw [← integral_finsetSum]
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_fourierCube ν) fun x _ ↦ ?_
    have hinner := integral_uniformIccPiMeasure n M
      (fun X : Fin n → ℤ ↦ ∏ j : Fin n, perfectCharKernel ν x (X j))
    rw [Complex.real_smul] at hinner
    have hscale : (((M : ℝ)⁻¹ ^ n : ℝ) : ℂ) = (M : ℂ)⁻¹ ^ n := by
      push_cast
      rfl
    rw [hscale] at hinner
    rw [← hinner, integral_prod_uniformIccPiMeasure, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · intro X _
    refine integrableOn_fourierCube_of_continuous ?_
    exact continuous_finsetProd Finset.univ fun j _ ↦ continuous_perfectCharKernel ν (X j)

/-- Expanded first-moment Fourier integral formula in terms of `uniformIccCharFun M` and
`partDiffCoord`. -/
theorem integral_perfectPartitionCount_eq_sum_charFun (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ((∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n M : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ ν)⁻¹ *
        ∫ x in fourierCube ν,
          (∑ a : Fin ν, uniformIccCharFun M (partDiffCoord ν x a)) ^ n := by
  rw [integral_perfectPartitionCount_eq_complex ν hn M]
  simp_rw [integral_perfectCharKernel_uniformIccMeasure]

/-- Real-part form of the first-moment Fourier integral formula
`integral_perfectPartitionCount_eq_complex`. -/
theorem integral_perfectPartitionCount_eq_re (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n M =
      ((2 * Real.pi) ^ ν)⁻¹ *
        (∫ x in fourierCube ν, (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M) ^ n).re := by
  have h := congrArg Complex.re (integral_perfectPartitionCount_eq_complex ν hn M)
  have hcast : ((2 * Real.pi : ℂ) ^ ν)⁻¹ = ((((2 * Real.pi) ^ ν)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.ofReal_re] at h
  exact h

private lemma abs_re_setIntegral_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K C : Set α} {c : ℝ} (hc : 0 ≤ c) (hK : MeasurableSet K) (hC_meas : MeasurableSet C)
    (hC_sub : C ⊆ K) {F : α → ℂ} (hF : IntegrableOn F K μ) :
    |c * (∫ x in K, F x ∂μ).re - c * (∫ x in C, F x ∂μ).re| ≤
      c * ∫ x in K \ C, ‖F x‖ ∂μ := by
  have hsplit : ∫ x in K, F x ∂μ = (∫ x in C, F x ∂μ) + ∫ x in K \ C, F x ∂μ := by
    conv_lhs => rw [← Set.union_sdiff_cancel hC_sub]
    exact setIntegral_union disjoint_sdiff_self_right (hK.diff hC_meas)
      (hF.mono_set hC_sub) (hF.mono_set Set.sdiff_subset)
  rw [hsplit, Complex.add_re, mul_add, add_sub_cancel_left, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)) hc

/-- Set-splitting error bound for the first-moment Fourier integral over any measurable subset
`C ⊆ fourierCube ν`. -/
theorem abs_integral_perfectPartitionCount_sub_setIntegral_le (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    {C : Set (Fin ν → ℝ)} (hC_meas : MeasurableSet C) (hC_sub : C ⊆ fourierCube ν) :
    |∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n M -
        ((2 * Real.pi) ^ ν)⁻¹ *
          (∫ x in C, (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M) ^ n).re| ≤
      ((2 * Real.pi) ^ ν)⁻¹ *
        ∫ x in fourierCube ν \ C, ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ^ n := by
  rw [integral_perfectPartitionCount_eq_re ν hn M]
  have hF : IntegrableOn
      (fun x : Fin ν → ℝ ↦ (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure M) ^ n)
      (fourierCube ν) volume :=
    integrableOn_fourierCube_of_continuous ((continuous_integral_perfectCharKernel ν M).pow n)
  simpa only [norm_pow] using abs_re_setIntegral_sub_le (by positivity)
    (measurableSet_fourierCube ν) hC_meas hC_sub hF

/-! ### Second-moment integral formula and kernel covariance expansion -/

/-- Pointwise expansion of `f(x, η) * conj(f(x', η))` as a double sum of characters with
frequencies `partDiffCoord ν x a - partDiffCoord ν x' b`. -/
theorem perfectCharKernel_mul_conj (ν : ℕ) (x x' : Fin ν → ℝ) (η : ℤ) :
    perfectCharKernel ν x η * starRingEnd ℂ (perfectCharKernel ν x' η) =
      ∑ a : Fin ν, ∑ b : Fin ν,
        Complex.exp
          (Complex.I * ((partDiffCoord ν x a - partDiffCoord ν x' b : ℝ) : ℂ) * (η : ℂ)) := by
  rw [star_perfectCharKernel, perfectCharKernel_def, perfectCharKernel_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Complex.exp_add, partDiffCoord_neg]
  congr 1
  push_cast
  ring

/-- Expectation of `f(x, X) * conj(f(x', X))` under `uniformIccMeasure M`, expanded as a double
sum of `uniformIccCharFun M` evaluated at `partDiffCoord ν x a - partDiffCoord ν x' b`. -/
theorem integral_perfectCharKernel_mul_conj_uniformIccMeasure (ν M : ℕ) (x x' : Fin ν → ℝ) :
    ∫ η, perfectCharKernel ν x η * starRingEnd ℂ (perfectCharKernel ν x' η)
        ∂uniformIccMeasure M =
      ∑ a : Fin ν, ∑ b : Fin ν,
        uniformIccCharFun M (partDiffCoord ν x a - partDiffCoord ν x' b) := by
  simp_rw [perfectCharKernel_mul_conj]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_uniformIccMeasure M _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ integrable_uniformIccMeasure M _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [uniformIccCharFun_def]

/-- Continuity of `(x, x') ↦ 𝔼[f(x, X) * conj(f(x', X))]` under `uniformIccMeasure M`. -/
theorem continuous_integral_perfectCharKernel_mul_conj (ν M : ℕ) :
    Continuous (fun p : (Fin ν → ℝ) × (Fin ν → ℝ) ↦
      ∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
        ∂uniformIccMeasure M) := by
  have hfun : (fun p : (Fin ν → ℝ) × (Fin ν → ℝ) ↦
      ∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
        ∂uniformIccMeasure M) =
      fun p : (Fin ν → ℝ) × (Fin ν → ℝ) ↦
        ∑ a : Fin ν, ∑ b : Fin ν,
          uniformIccCharFun M (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b) :=
    funext fun p ↦ integral_perfectCharKernel_mul_conj_uniformIccMeasure ν M p.1 p.2
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun a _ ↦
    continuous_finsetSum Finset.univ fun b _ ↦ ?_
  exact (continuous_uniformIccCharFun M).comp
    (((continuous_partDiffCoord ν a).comp continuous_fst).sub
      ((continuous_partDiffCoord ν b).comp continuous_snd))

/-- Deterministic Fourier integral representation of `(perfectPartitionCount ν n X)^2` whenever the
total weight sum `∑ j, X j` is nonzero. -/
theorem sq_perfectPartitionCount_eq_integral_of_sum_ne_zero (ν : ℕ) {n : ℕ} {X : Fin n → ℤ}
    (hsum : ∑ j : Fin n, X j ≠ 0) :
    (perfectPartitionCount ν n X : ℂ) ^ 2 =
      ((2 * Real.pi : ℂ) ^ (2 * ν))⁻¹ *
        ∫ p in fourierCube ν ×ˢ fourierCube ν,
          ∏ j : Fin n,
            (perfectCharKernel ν p.1 (X j) * starRingEnd ℂ (perfectCharKernel ν p.2 (X j))) := by
  have h1 := perfectPartitionCount_eq_integral_of_sum_ne_zero ν hsum
  have h2 : (perfectPartitionCount ν n X : ℂ) =
      ((2 * Real.pi : ℂ) ^ ν)⁻¹ *
        ∫ x' in fourierCube ν, ∏ j : Fin n, starRingEnd ℂ (perfectCharKernel ν x' (X j)) := by
    have hconj := congrArg (starRingEnd ℂ) h1
    simp only [map_natCast, map_mul, map_inv₀, map_pow, map_ofNat, Complex.conj_ofReal,
      ← integral_conj, map_prod] at hconj
    exact hconj
  calc
    (perfectPartitionCount ν n X : ℂ) ^ 2
        = (perfectPartitionCount ν n X : ℂ) * (perfectPartitionCount ν n X : ℂ) := sq _
    _ = (((2 * Real.pi : ℂ) ^ ν)⁻¹ *
          ∫ x in fourierCube ν, ∏ j : Fin n, perfectCharKernel ν x (X j)) *
        (((2 * Real.pi : ℂ) ^ ν)⁻¹ *
          ∫ x' in fourierCube ν, ∏ j : Fin n, starRingEnd ℂ (perfectCharKernel ν x' (X j))) := by
          conv_lhs => rw [h1]; arg 2; rw [← h1, h2]
    _ = (((2 * Real.pi : ℂ) ^ ν)⁻¹ * ((2 * Real.pi : ℂ) ^ ν)⁻¹) *
        ((∫ x in fourierCube ν, ∏ j : Fin n, perfectCharKernel ν x (X j)) *
          (∫ x' in fourierCube ν, ∏ j : Fin n, starRingEnd ℂ (perfectCharKernel ν x' (X j)))) := by
          ring
    _ = ((2 * Real.pi : ℂ) ^ (2 * ν))⁻¹ *
        ∫ p in fourierCube ν ×ˢ fourierCube ν,
          ∏ j : Fin n,
            (perfectCharKernel ν p.1 (X j) * starRingEnd ℂ (perfectCharKernel ν p.2 (X j))) := by
          congr 1
          · rw [← mul_inv, ← pow_add, ← two_mul ν]
          · rw [← MeasureTheory.setIntegral_prod_mul]
            refine setIntegral_congr_fun
              ((measurableSet_fourierCube ν).prod (measurableSet_fourierCube ν)) fun p _ ↦ ?_
            rw [Finset.prod_mul_distrib]

/-- Deterministic Fourier integral representation of `(perfectPartitionCount ν n X)^2` for `1 ≤ n`
strictly positive integer weights `X`. -/
theorem sq_perfectPartitionCount_eq_integral_of_pos (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) {X : Fin n → ℤ}
    (hX : ∀ j : Fin n, 0 < X j) :
    (perfectPartitionCount ν n X : ℂ) ^ 2 =
      ((2 * Real.pi : ℂ) ^ (2 * ν))⁻¹ *
        ∫ p in fourierCube ν ×ˢ fourierCube ν,
          ∏ j : Fin n,
            (perfectCharKernel ν p.1 (X j) * starRingEnd ℂ (perfectCharKernel ν p.2 (X j))) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : 0 < ∑ j : Fin n, X j := Finset.sum_pos (fun j _ ↦ hX j) hne
  exact sq_perfectPartitionCount_eq_integral_of_sum_ne_zero ν hpos.ne'

/-- Second-moment Fourier integral formula for `𝔼[(perfectPartitionCount ν n)^2]` when `1 ≤ n`. -/
theorem integral_sq_perfectPartitionCount_eq_complex (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ((∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n M : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ (2 * ν))⁻¹ *
        ∫ p in fourierCube ν ×ˢ fourierCube ν,
          (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure M) ^ n := by
  let s : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℤ) M
  rw [integral_uniformIccPiMeasure, smul_eq_mul]
  push_cast
  have hterm : ∀ X ∈ s,
      (perfectPartitionCount ν n X : ℂ) ^ 2 =
        ((2 * Real.pi : ℂ) ^ (2 * ν))⁻¹ *
          ∫ p in fourierCube ν ×ˢ fourierCube ν,
            ∏ j : Fin n,
              (perfectCharKernel ν p.1 (X j) * starRingEnd ℂ (perfectCharKernel ν p.2 (X j))) := by
    intro X hX
    refine sq_perfectPartitionCount_eq_integral_of_pos ν hn fun j ↦ ?_
    have hj := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hX j)).1
    omega
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, mul_comm ((M : ℂ)⁻¹ ^ n),
    mul_assoc]
  congr 1
  rw [← integral_finsetSum]
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun
      ((measurableSet_fourierCube ν).prod (measurableSet_fourierCube ν)) fun p _ ↦ ?_
    have hinner := integral_uniformIccPiMeasure n M
      (fun X : Fin n → ℤ ↦
        ∏ j : Fin n,
          (perfectCharKernel ν p.1 (X j) * starRingEnd ℂ (perfectCharKernel ν p.2 (X j))))
    rw [Complex.real_smul] at hinner
    have hscale : (((M : ℝ)⁻¹ ^ n : ℝ) : ℂ) = (M : ℂ)⁻¹ ^ n := by
      push_cast
      rfl
    rw [hscale] at hinner
    rw [← hinner,
      integral_prod_uniformIccPiMeasure n M
        (fun _ η ↦ perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro X _
    refine ContinuousOn.integrableOn_compact
      ((isCompact_fourierCube ν).prod (isCompact_fourierCube ν)) ?_
    refine Continuous.continuousOn ?_
    refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
    exact ((continuous_perfectCharKernel ν (X j)).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((continuous_perfectCharKernel ν (X j)).comp continuous_snd))

/-- Expanded second-moment Fourier integral formula in terms of `uniformIccCharFun M` and
`partDiffCoord`. -/
theorem integral_sq_perfectPartitionCount_eq_sum_charFun (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ((∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n M : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ (2 * ν))⁻¹ *
        ∫ p in fourierCube ν ×ˢ fourierCube ν,
          (∑ a : Fin ν, ∑ b : Fin ν,
            uniformIccCharFun M (partDiffCoord ν p.1 a - partDiffCoord ν p.2 b)) ^ n := by
  rw [integral_sq_perfectPartitionCount_eq_complex ν hn M]
  simp_rw [integral_perfectCharKernel_mul_conj_uniformIccMeasure]

/-- Real-part form of the second-moment Fourier integral formula
`integral_sq_perfectPartitionCount_eq_complex`. -/
theorem integral_sq_perfectPartitionCount_eq_re (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n M =
      ((2 * Real.pi) ^ (2 * ν))⁻¹ *
        (∫ p in fourierCube ν ×ˢ fourierCube ν,
          (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure M) ^ n).re := by
  have h := congrArg Complex.re (integral_sq_perfectPartitionCount_eq_complex ν hn M)
  have hcast : ((2 * Real.pi : ℂ) ^ (2 * ν))⁻¹ = ((((2 * Real.pi) ^ (2 * ν))⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.ofReal_re] at h
  exact h

/-- Set-splitting error bound for the second-moment Fourier integral over any measurable subset
`C ⊆ fourierCube ν ×ˢ fourierCube ν`. -/
theorem abs_integral_sq_perfectPartitionCount_sub_setIntegral_le (ν : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (M : ℕ) {C : Set ((Fin ν → ℝ) × (Fin ν → ℝ))} (hC_meas : MeasurableSet C)
    (hC_sub : C ⊆ fourierCube ν ×ˢ fourierCube ν) :
    |∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n M -
        ((2 * Real.pi) ^ (2 * ν))⁻¹ *
          (∫ p in C,
            (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
              ∂uniformIccMeasure M) ^ n).re| ≤
      ((2 * Real.pi) ^ (2 * ν))⁻¹ *
        ∫ p in (fourierCube ν ×ˢ fourierCube ν) \ C,
          ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure M‖ ^ n := by
  rw [integral_sq_perfectPartitionCount_eq_re ν hn M]
  have hF : IntegrableOn
      (fun p : (Fin ν → ℝ) × (Fin ν → ℝ) ↦
        (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
          ∂uniformIccMeasure M) ^ n)
      (fourierCube ν ×ˢ fourierCube ν) volume :=
    ((continuous_integral_perfectCharKernel_mul_conj ν M).pow n).continuousOn.integrableOn_compact
      ((isCompact_fourierCube ν).prod (isCompact_fourierCube ν))
  simpa only [norm_pow] using abs_re_setIntegral_sub_le (by positivity)
    ((measurableSet_fourierCube ν).prod (measurableSet_fourierCube ν)) hC_meas hC_sub hF

/-- Set-splitting upper bound for `𝔼[(perfectPartitionCount ν n)^2]` over any measurable subset
`C ⊆ fourierCube ν ×ˢ fourierCube ν`. -/
theorem integral_sq_perfectPartitionCount_le_add (ν : ℕ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    {C : Set ((Fin ν → ℝ) × (Fin ν → ℝ))} (hC_meas : MeasurableSet C)
    (hC_sub : C ⊆ fourierCube ν ×ˢ fourierCube ν) :
    ∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n M ≤
      ((2 * Real.pi) ^ (2 * ν))⁻¹ *
        (∫ p in C,
          (∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure M) ^ n).re +
      ((2 * Real.pi) ^ (2 * ν))⁻¹ *
        ∫ p in (fourierCube ν ×ˢ fourierCube ν) \ C,
          ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure M‖ ^ n := by
  have habs := abs_integral_sq_perfectPartitionCount_sub_setIntegral_le ν hn M hC_meas hC_sub
  linarith [(abs_sub_le_iff.mp habs).1]

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Positive membership witness: the nonzero vector `(π/2, π/2, π/2)` lies in `fourierCube 3`. -/
theorem mem_fourierCube_three_witness : (fun _ : Fin 3 ↦ Real.pi / 2) ∈ fourierCube 3 := by
  rw [mem_fourierCube_iff]
  intro _
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Negative membership witness: the vector `(2π, 2π, 2π)` does not lie in `fourierCube 3`. -/
theorem not_mem_fourierCube_three_witness : (fun _ : Fin 3 ↦ 2 * Real.pi) ∉ fourierCube 3 := by
  rw [mem_fourierCube_iff]
  intro h
  have h0 := (h 0).2
  linarith [Real.pi_pos]

/-- Concrete volume evaluation for `fourierCube 3`. -/
theorem volume_real_fourierCube_three : volume.real (fourierCube 3) = (2 * Real.pi) ^ 3 :=
  volume_real_fourierCube 3

/-- Positive Fourier-integral witness: applying the deterministic integral formula to
`![1, 2, 1, 2]` with `ν = 3, n = 4` produces a strictly positive Fourier integral. -/
theorem fourier_integral_perfectPartitionCount_witness_pos :
    0 < ((2 * Real.pi) ^ 3)⁻¹ *
      (∫ x in fourierCube 3, ∏ j : Fin 4, perfectCharKernel 3 x (![1, 2, 1, 2] j)).re := by
  have hpos : ∀ j : Fin 4, 0 < (![1, 2, 1, 2] : Fin 4 → ℤ) j := by
    intro j
    fin_cases j <;> decide
  rw [← perfectPartitionCount_real_eq_integral_of_pos 3 (by decide) hpos]
  exact_mod_cast perfectPartitionCount_witness_pos

/-- Zero Fourier-integral witness: applying the deterministic integral formula to `![1, 1, 1, 2]`
with `ν = 3, n = 4` yields `0`. -/
theorem fourier_integral_perfectPartitionCount_witness_zero :
    ((2 * Real.pi : ℂ) ^ 3)⁻¹ *
      ∫ x in fourierCube 3, ∏ j : Fin 4, perfectCharKernel 3 x (![1, 1, 1, 2] j) = 0 := by
  have hpos : ∀ j : Fin 4, 0 < (![1, 1, 1, 2] : Fin 4 → ℤ) j := by
    intro j
    fin_cases j <;> decide
  rw [← perfectPartitionCount_eq_integral_of_pos 3 (by decide) hpos,
    perfectPartitionCount_witness_zero, Nat.cast_zero]

/-- Positive first-moment witness: for `ν = 3, n = 4, M = 2`, the expected number of perfect
partitions — and hence its first-moment Fourier integral — is strictly positive. -/
theorem integral_perfectPartitionCount_witness_pos :
    0 < ((2 * Real.pi) ^ 3)⁻¹ *
      (∫ x in fourierCube 3, (∫ η, perfectCharKernel 3 x η ∂uniformIccMeasure 2) ^ 4).re := by
  rw [← integral_perfectPartitionCount_eq_re 3 (by decide) 2, integral_uniformIccPiMeasure,
    smul_eq_mul]
  refine mul_pos (by positivity) ?_
  have hmem : (![1, 2, 1, 2] : Fin 4 → ℤ) ∈
      Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (1 : ℤ) 2) := by
    rw [Fintype.mem_piFinset]
    intro j
    fin_cases j <;> decide
  refine Finset.sum_pos' (fun X _ ↦ Nat.cast_nonneg _) ⟨![1, 2, 1, 2], hmem, ?_⟩
  exact_mod_cast perfectPartitionCount_witness_pos

end Papers.arxiv_2210_00656
