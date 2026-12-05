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

public import Papers.arxiv_2206_11323.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Dirichlet Sine/Cosine Bases, Parseval Identity `\eqref{normuy}`, and Smooth Realizations

This module connects the Dirichlet sine Hilbert basis `dirichletSineBasis` and
cosine basis `unitCosineBasis` on `(0, 1)` with the canonical Sobolev spaces
`H1Unit`, `H01Unit`, and `H2Unit`.

## Main declarations

* `orthonormal_dirichletCosineL2`, `not_orthogonal_span_eq_bot_dirichletCosineL2`: orthonormality
  of `{φ_j' / √μ_j}_{j ∈ ℕ*}` and proof that omitting the constant mode leaves an incomplete
  system in `L²(0, 1)` (correcting the wording at L215).
* `inner_h01Grad_dirichletCosineL2`, `hasSum_norm_h01Grad_sq`,
  `norm_h01Grad_sq_eq_tsum`, `summable_eigenvalue_mul_sq_of_h01`: Parseval identity
  `\eqref{normuy}` for `u ∈ H¹₀(0, 1)`.
* `inner_h2SecondDeriv_dirichletSineL2`, `hasSum_norm_h2SecondDeriv_sq`,
  `norm_h2SecondDeriv_sq_eq_tsum`, `summable_eigenvalue_sq_mul_sq_of_h2_dirichlet`: second-order
  spectral Parseval identity on `H²(0, 1) ∩ H¹₀(0, 1)`.
* `norm_h1Unit_sq_eq`, `norm_h01Unit_sq_eq`, `norm_h2Unit_sq_eq`: Hilbert norm decompositions.
* `exists_h01Unit_of_contDiffOn`, `exists_h2Unit_of_contDiffOn`, `dirichletSineH01`,
  `dirichletSineH2`, `constOneH1`: smooth Sobolev realizations and explicit eigenmode constructors.

## Source correspondence

`elsarticle-template.tex` (`arXiv:2206.11323v2`):
* Section 2 (L193--218), `\eqref{normuy}`: `orthonormal_dirichletCosineL2`,
  `not_orthogonal_span_eq_bot_dirichletCosineL2`, `inner_h01Grad_dirichletCosineL2`,
  `norm_h01Grad_sq_eq_tsum`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private instance instIsFiniteMeasureUnitInterval :
    IsFiniteMeasure (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) :=
  ⟨by simp⟩

private lemma norm_sq_unitIntervalL2 (f : UnitIntervalL2) :
    ‖f‖ ^ 2 = ∫ y in (0 : ℝ)..1, (f : ℝ → ℝ) y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_unitIntervalL2_eq_integral]
  simp_rw [sq]

/-! ### Orthonormality and Incompleteness of the Positive-Index Cosine System -/

/-- Almost-everywhere equality for `dirichletCosineL2 j` on `(0, 1)`. -/
theorem coeFn_dirichletCosineL2 (j : ℕ) :
    (dirichletCosineL2 j : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      dirichletCosineFun j := by
  rw [dirichletCosineL2_def]
  filter_upwards [coeFn_unitCosineModeLp (j + 1)] with y hy
  rw [hy, dirichletCosineFun_eq_unitCosineMode]

/-- Orthonormality of the derivative cosine modes `{φ_{j+1}' / √μ_{j+1}}_{j : ℕ}` in
`L²(0, 1)`. -/
theorem orthonormal_dirichletCosineL2 : Orthonormal ℝ dirichletCosineL2 := by
  have horth := orthonormal_unitCosineModeLp
  have hfun : dirichletCosineL2 = unitCosineModeLp ∘ Nat.succ :=
    funext dirichletCosineL2_def
  rw [hfun]
  exact horth.comp _ Nat.succ_injective

/-- Constant `1` function in `L²(0, 1)`. -/
def constOneL2 : UnitIntervalL2 :=
  (memLp_unitInterval_of_continuousOn continuousOn_const).toLp (fun _ ↦ 1)

/-- Constant `1` in `L²(0, 1)` is nonzero. -/
theorem constOneL2_ne_zero : constOneL2 ≠ 0 := by
  intro hzero
  have hnorm : ‖constOneL2‖ ^ 2 = 1 := by
    rw [norm_sq_unitIntervalL2]
    have hmem := memLp_unitInterval_of_continuousOn
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1))
    have hcoe : (constOneL2 : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun _ ↦ (1 : ℝ) := hmem.coeFn_toLp
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hc : ∫ x in Set.Ioo (0 : ℝ) 1, (constOneL2 : ℝ → ℝ) x ^ 2 =
        ∫ _x in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      simp [hx]
    rw [hc]
    simp
  rw [hzero, norm_zero, sq, mul_zero] at hnorm
  norm_num at hnorm

/-- Constant `1` in `L²(0, 1)` is orthogonal to every positive-index cosine mode
`dirichletCosineL2 j`. -/
theorem inner_dirichletCosineL2_constOneL2 (j : ℕ) :
    ⟪dirichletCosineL2 j, constOneL2⟫ = 0 := by
  rw [dirichletCosineL2_def, ← unitCosineBasis_apply (j + 1),
    ← HilbertBasis.repr_apply_apply]
  have hmem := memLp_unitInterval_of_continuousOn
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1))
  change unitCosineBasis.repr (hmem.toLp (fun _ : ℝ ↦ 1)) (j + 1) =
    0
  rw [unitCosineBasis_repr_const 1 hmem (j + 1)]
  simp

/-- `{φ_j' / √μ_j}_{j ≥ 1}` alone is NOT an orthonormal basis of all of `L²(0, 1)`: constant `1`
lies in the orthogonal complement of its span (contrary to L215 prose). -/
theorem not_orthogonal_span_eq_bot_dirichletCosineL2 :
    (Submodule.span ℝ (Set.range dirichletCosineL2))ᗮ ≠ ⊥ := by
  intro hbot
  have hmem : constOneL2 ∈ (Submodule.span ℝ (Set.range dirichletCosineL2))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨j, rfl⟩
      exact inner_dirichletCosineL2_constOneL2 j
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a _ _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [hbot, Submodule.mem_bot] at hmem
  exact constOneL2_ne_zero hmem

/-! ### Integration by Parts and Parseval Identities -/

private lemma hasDerivAt_dirichletSineFun (j : ℕ) (y : ℝ) :
    HasDerivAt (dirichletSineFun j)
      (Real.sqrt (dirichletEigenvalue j) * dirichletCosineFun j y) y := by
  have hfun : dirichletSineFun j =
      fun t : ℝ ↦ Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * t) := by
    ext t
    exact dirichletSineFun_def j t
  rw [hfun]
  have harg : HasDerivAt (fun t : ℝ ↦ ((j : ℝ) + 1) * Real.pi * t) (((j : ℝ) + 1) * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (((j : ℝ) + 1) * Real.pi)
  have hd := (harg.sin).const_mul (Real.sqrt 2)
  have hsq : Real.sqrt (dirichletEigenvalue j) = ((j : ℝ) + 1) * Real.pi := by
    rw [dirichletEigenvalue_def]
    exact Real.sqrt_sq (by positivity)
  rw [hsq, dirichletCosineFun_def]
  convert hd using 1
  ring

private lemma hasDerivAt_dirichletCosineFun (j : ℕ) (y : ℝ) :
    HasDerivAt (dirichletCosineFun j)
      (-(Real.sqrt (dirichletEigenvalue j) *
        dirichletSineFun j y)) y := by
  have hfun : dirichletCosineFun j =
      fun t : ℝ ↦ Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * Real.pi * t) := by
    ext t
    exact dirichletCosineFun_def j t
  rw [hfun]
  have harg : HasDerivAt (fun t : ℝ ↦ ((j : ℝ) + 1) * Real.pi * t) (((j : ℝ) + 1) * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (((j : ℝ) + 1) * Real.pi)
  have hd := (harg.cos).const_mul (Real.sqrt 2)
  have hsq : Real.sqrt (dirichletEigenvalue j) = ((j : ℝ) + 1) * Real.pi := by
    rw [dirichletEigenvalue_def]
    exact Real.sqrt_sq (by positivity)
  rw [hsq, dirichletSineFun_def]
  convert hd using 1
  ring

private lemma contDiff_dirichletSineFun (j : ℕ) :
    ContDiff ℝ 2 (dirichletSineFun j) := by
  have hfun : dirichletSineFun j =
      fun t : ℝ ↦ Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * t) := by
    ext t
    exact dirichletSineFun_def j t
  rw [hfun]
  fun_prop

private lemma contDiff_dirichletCosineFun (j : ℕ) :
    ContDiff ℝ 2 (dirichletCosineFun j) := by
  have hfun : dirichletCosineFun j =
      fun t : ℝ ↦ Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * Real.pi * t) := by
    ext t
    exact dirichletCosineFun_def j t
  rw [hfun]
  fun_prop

private lemma integral_h1_value_mul_deriv_eq (u : H1Unit) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value u : ℝ → ℝ) y * deriv φ y =
      φ 1 * h1EvalOne u - φ 0 * h1EvalZero u -
        ∫ y in (0 : ℝ)..1, (TauCeti.W1p.gradient u : ℝ → ℝ) y * φ y := by
  have hw : TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
      (TauCeti.W1p.value u) (TauCeti.W1p.gradient u) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  have hgrad_int : IntegrableOn (TauCeti.W1p.gradient u : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume :=
    (Lp.memLp (TauCeti.W1p.gradient u)).integrable one_le_two
  have hv_cont : ContinuousOn
      (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u (proj01 t)) (Set.Icc 0 1) :=
    ((TauCeti.W1p.intervalRepresentativeL zero_lt_one u).continuous.comp
      continuous_projIcc).continuousOn
  have hibp := hw.integral_deriv_smul_eq_sub hgrad_int hv_cont
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u) zero_le_one hφ
  simp only [smul_eq_mul, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one),
    projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)] at hibp
  have hL : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value u : ℝ → ℝ) y * deriv φ y =
      ∫ y in (0 : ℝ)..1,
        deriv φ y * TauCeti.W1p.intervalRepresentativeL zero_lt_one u (proj01 y) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u] with y hy
    rw [hy, mul_comm]
  have hR : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.gradient u : ℝ → ℝ) y * φ y =
      ∫ y in (0 : ℝ)..1, φ y * (TauCeti.W1p.gradient u : ℝ → ℝ) y :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hL, hibp, hR, h1EvalOne_apply, h1EvalZero_apply]

/-- Inner product of `u_y` against `φ_{j+1}' / √μ_{j+1}` for `u ∈ H¹₀(0, 1)`:
`⟪u_y, dirichletCosineL2 j⟫ = √μ_{j+1} * ⟪u, φ_{j+1}⟫`. -/
theorem inner_h01Grad_dirichletCosineL2 (u : H01Unit) (j : ℕ) :
    ⟪h01GradL u, dirichletCosineL2 j⟫ =
      Real.sqrt (dirichletEigenvalue j) *
        ⟪h01ValL u, dirichletSineL2 j⟫ := by
  have hibp := integral_h1_value_mul_deriv_eq (h01InclL u)
    ((contDiff_dirichletCosineFun j).of_le one_le_two)
  rw [h1EvalOne_h01InclL, h1EvalZero_h01InclL, mul_zero, mul_zero, sub_self, zero_sub,
    h01InclL_apply] at hibp
  have hLHS : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value (u : H1Unit) : ℝ → ℝ) y *
        deriv (dirichletCosineFun j) y =
      -(Real.sqrt (dirichletEigenvalue j) *
        ⟪h01ValL u, dirichletSineL2 j⟫) := by
    have hderiv : ∀ y, deriv (dirichletCosineFun j) y =
        -(Real.sqrt (dirichletEigenvalue j) *
          dirichletSineFun j y) :=
      fun y ↦ (hasDerivAt_dirichletCosineFun j y).deriv
    simp_rw [hderiv]
    have hpull : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value (u : H1Unit) : ℝ → ℝ) y *
          -(Real.sqrt (dirichletEigenvalue j) *
            dirichletSineFun j y) =
        -(Real.sqrt (dirichletEigenvalue j)) *
          ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value (u : H1Unit) : ℝ → ℝ) y *
            dirichletSineFun j y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hpull]
    have hsin : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value (u : H1Unit) : ℝ → ℝ) y *
          dirichletSineFun j y =
        ⟪h01ValL u, dirichletSineL2 j⟫ := by
      rw [h01ValL_apply, inner_unitIntervalL2_eq_integral,
        dirichletSineL2_def, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_dirichletSineFun j).coeFn_toLp] with y hy
      rw [hy]
    rw [hsin]
    ring
  have hRHS : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.gradient (u : H1Unit) : ℝ → ℝ) y *
        dirichletCosineFun j y =
      ⟪h01GradL u, dirichletCosineL2 j⟫ := by
    rw [h01GradL_apply, inner_unitIntervalL2_eq_integral,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dirichletCosineL2 j] with y hy
    rw [hy]
  rw [hLHS, hRHS] at hibp
  linarith

/-- Parseval identity `\eqref{normuy}` (`HasSum` form) for `u ∈ H¹₀(0, 1)`:
`‖u_y‖² = ∑' j, μ_{j+1} * ⟪u, φ_{j+1}⟫²`. -/
theorem hasSum_norm_h01Grad_sq (u : H01Unit) :
    HasSum (fun j : ℕ ↦
        dirichletEigenvalue j * ⟪h01ValL u, dirichletSineL2 j⟫ ^ 2)
      (‖h01GradL u‖ ^ 2) := by
  have hcos := hasSum_unitCosineBasis_repr_sq (h01GradL u)
  have hzero : unitCosineBasis.repr (h01GradL u) 0 = 0 := by
    rw [unitCosineBasis_repr_apply, inner_unitIntervalL2_eq_integral]
    have hae : (fun y ↦ unitCosineModeLp 0 y * h01GradL u y) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun y ↦ (TauCeti.W1p.gradient (u : H1Unit) : ℝ → ℝ) y * 1 := by
      filter_upwards [coeFn_unitCosineModeLp 0] with y hy
      rw [hy, unitCosineMode_zero, one_mul, mul_one, h01GradL_apply]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hibp := integral_h1_value_mul_deriv_eq (u : H1Unit)
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)))
    have h0 : h1EvalZero (u : H1Unit) = 0 := by
      simpa [h01InclL_apply] using h1EvalZero_h01InclL u
    have h1 : h1EvalOne (u : H1Unit) = 0 := by
      simpa [h01InclL_apply] using h1EvalOne_h01InclL u
    simp only [deriv_const', mul_zero, intervalIntegral.integral_zero, h0, h1, sub_self,
      zero_sub] at hibp
    linarith
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      (unitCosineBasis.repr (h01GradL u) n) ^ 2) 1).mpr hcos
  rw [Finset.sum_range_one, hzero] at hshift
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hshift
  refine hshift.congr_fun fun j ↦ ?_
  rw [HilbertBasis.repr_apply_apply, unitCosineBasis_apply (j + 1),
    ← dirichletCosineL2_def, real_inner_comm (h01GradL u) (dirichletCosineL2 j),
    inner_h01Grad_dirichletCosineL2, mul_pow,
    Real.sq_sqrt (dirichletEigenvalue_pos j).le]

/-- Summability of `μ_{j+1} * ⟪u, φ_{j+1}⟫²` for `u ∈ H¹₀(0, 1)`. -/
theorem summable_eigenvalue_mul_sq_of_h01 (u : H01Unit) :
    Summable fun j : ℕ ↦
      dirichletEigenvalue j * ⟪h01ValL u, dirichletSineL2 j⟫ ^ 2 :=
  (hasSum_norm_h01Grad_sq u).summable

/-- Parseval identity `\eqref{normuy}` (`tsum` form) for `u ∈ H¹₀(0, 1)`:
`‖u_y‖² = ∑' j, μ_{j+1} * ⟪u, φ_{j+1}⟫²`. -/
theorem norm_h01Grad_sq_eq_tsum (u : H01Unit) :
    ‖h01GradL u‖ ^ 2 =
      ∑' j : ℕ,
        dirichletEigenvalue j * ⟪h01ValL u, dirichletSineL2 j⟫ ^ 2 :=
  (hasSum_norm_h01Grad_sq u).tsum_eq.symm

private lemma value_h2DerivH1L (u : H2Unit) :
    TauCeti.W1p.value (h2DerivH1L u) = TauCeti.W1p.gradient (h2ToH1L u) := by
  have h1 := TauCeti.Wkp.hasWeakLineDerivOn_lineDerivL (1 : ℝ) 1 u
  rw [TauCeti.Wkp.value_one, ← h2DerivH1L_def] at h1
  have h2 : TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
      (TauCeti.Wkp.value 2 u) (TauCeti.W1p.gradient (h2ToH1L u)) 1 := by
    have h0 := (TauCeti.W1p.hasWeakFDerivOn (h2ToH1L u)).hasWeakLineDerivOn (1 : ℝ)
    have h0' : TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
        (TauCeti.W1p.value (h2ToH1L u)) (TauCeti.W1p.gradient (h2ToH1L u)) 1 := by
      simpa [innerSL_apply_apply] using h0
    have hveq : TauCeti.W1p.value (h2ToH1L u) = TauCeti.Wkp.value 2 u := by
      rw [h2ToH1L_apply, TauCeti.Wkp.value_lowerOrder_one]
    rwa [hveq] at h0'
  exact Lp.ext (h1.ae_eq h2)

private lemma gradient_h2DerivH1L_ae (u : H2Unit) :
    (TauCeti.W1p.gradient (h2DerivH1L u) : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 := by
  obtain ⟨d, hd_deriv, hd_grad⟩ :=
    TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u (1 : ℝ)
  let d' : TauCeti.Wkp MeasureTheory.volume unitIntervalOpen 2 1 := d
  have hd_eq : h2DerivH1L u = d := by
    rw [h2DerivH1L_def]
    have hd_deriv' : TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
        (TauCeti.Wkp.value 2 u) (TauCeti.Wkp.value 1 d') 1 := by
      rwa [TauCeti.Wkp.value_one]
    exact TauCeti.Wkp.lineDerivL_eq_of_hasWeakLineDerivOn hd_deriv'
  rw [hd_eq]
  filter_upwards [hd_grad 1] with x hx
  simpa using hx

/-- Inner product of `u_{yy}` with `φ_{j+1}` for `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`:
`⟪u_{yy}, φ_{j+1}⟫ = -μ_{j+1} * ⟪u, φ_{j+1}⟫`. -/
theorem inner_h2SecondDeriv_dirichletSineL2 {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) (j : ℕ) :
    ⟪h2SecondDerivL u, dirichletSineL2 j⟫ =
      -(dirichletEigenvalue j) * ⟪h2ValL u, dirichletSineL2 j⟫ := by
  have hibp := integral_h1_value_mul_deriv_eq (h2DerivH1L u)
    ((contDiff_dirichletSineFun j).of_le one_le_two)
  rw [dirichletSineFun_zero, dirichletSineFun_one, zero_mul,
    zero_mul, sub_self, zero_sub] at hibp
  have hval : TauCeti.W1p.value (h2DerivH1L u) = TauCeti.W1p.gradient (h2ToH1L u) :=
    value_h2DerivH1L u
  have hgrad : TauCeti.W1p.gradient (h2DerivH1L u) = h2SecondDerivL u :=
    (h2SecondDerivL_def u).symm
  rw [hval, hgrad] at hibp
  have hderiv : ∀ y, deriv (dirichletSineFun j) y =
      Real.sqrt (dirichletEigenvalue j) * dirichletCosineFun j y :=
    fun y ↦ (hasDerivAt_dirichletSineFun j y).deriv
  have hLHS : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.gradient (h2ToH1L u) : ℝ → ℝ) y *
        deriv (dirichletSineFun j) y =
      Real.sqrt (dirichletEigenvalue j) *
        ⟪h01GradL ⟨h2ToH1L u, hu⟩, dirichletCosineL2 j⟫ := by
    simp_rw [hderiv]
    have hpull : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.gradient (h2ToH1L u) : ℝ → ℝ) y *
          (Real.sqrt (dirichletEigenvalue j) * dirichletCosineFun j y) =
        Real.sqrt (dirichletEigenvalue j) *
          ∫ y in (0 : ℝ)..1, (TauCeti.W1p.gradient (h2ToH1L u) : ℝ → ℝ) y *
            dirichletCosineFun j y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hpull]
    congr 1
    rw [h01GradL_apply, inner_unitIntervalL2_eq_integral,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dirichletCosineL2 j] with y hy
    rw [hy]
  have hRHS : ∫ y in (0 : ℝ)..1, (h2SecondDerivL u : ℝ → ℝ) y *
        dirichletSineFun j y =
      ⟪h2SecondDerivL u, dirichletSineL2 j⟫ := by
    rw [inner_unitIntervalL2_eq_integral, dirichletSineL2_def,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_dirichletSineFun j).coeFn_toLp] with y hy
    rw [hy]
  rw [hLHS, hRHS, inner_h01Grad_dirichletCosineL2] at hibp
  have hval_u : h01ValL ⟨h2ToH1L u, hu⟩ = h2ValL u := by
    rw [h01ValL_apply, h2ValL_apply]
    change TauCeti.W1p.value (h2ToH1L u) = TauCeti.Wkp.value 2 u
    rw [h2ToH1L_apply, TauCeti.Wkp.value_lowerOrder_one]
  rw [hval_u, ← mul_assoc, Real.mul_self_sqrt (dirichletEigenvalue_pos j).le] at hibp
  linarith

/-- Parseval identity for `u_{yy}` when `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`:
`‖u_{yy}‖² = ∑' j, μ_{j+1}² * ⟪u, φ_{j+1}⟫²`. -/
theorem hasSum_norm_h2SecondDeriv_sq {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    HasSum (fun j : ℕ ↦
        (dirichletEigenvalue j) ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2)
      (‖h2SecondDerivL u‖ ^ 2) := by
  have hpars := dirichletSineBasis.hasSum_inner_mul_inner
    (h2SecondDerivL u) (h2SecondDerivL u)
  rw [real_inner_self_eq_norm_sq] at hpars
  refine hpars.congr_fun fun j ↦ ?_
  rw [dirichletSineBasis_apply, real_inner_comm (h2SecondDerivL u),
    inner_h2SecondDeriv_dirichletSineL2 hu j]
  ring

/-- Summability of `μ_{j+1}² * ⟪u, φ_{j+1}⟫²` for `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem summable_eigenvalue_sq_mul_sq_of_h2_dirichlet {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    Summable fun j : ℕ ↦
      (dirichletEigenvalue j) ^ 2 * ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2 :=
  (hasSum_norm_h2SecondDeriv_sq hu).summable

/-- Parseval identity (`tsum` form) for `u_{yy}` when `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem norm_h2SecondDeriv_sq_eq_tsum {u : H2Unit}
    (hu : h2ToH1L u ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2) :
    ‖h2SecondDerivL u‖ ^ 2 =
      ∑' j : ℕ, (dirichletEigenvalue j) ^ 2 *
        ⟪h2ValL u, dirichletSineL2 j⟫ ^ 2 :=
  (hasSum_norm_h2SecondDeriv_sq hu).tsum_eq.symm

/-! ### Hilbert Norm Decompositions on `H¹`, `H¹₀`, and `H²` -/

/-- Graph norm identity on `H¹(0, 1)`: `‖u‖² = ‖u‖²_{L²} + ‖u_y‖²_{L²}`. -/
theorem norm_h1Unit_sq_eq (u : H1Unit) :
    ‖u‖ ^ 2 = ‖h1ValL u‖ ^ 2 + ‖h1GradL u‖ ^ 2 := by
  rw [h1ValL_apply, h1GradL_apply]
  exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u

/-- Graph norm identity on `H¹₀(0, 1)`: `‖u‖² = ‖u‖²_{L²} + ‖u_y‖²_{L²}`. -/
theorem norm_h01Unit_sq_eq (u : H01Unit) :
    ‖u‖ ^ 2 = ‖h01ValL u‖ ^ 2 + ‖h01GradL u‖ ^ 2 := by
  rw [← Submodule.norm_coe u, norm_h1Unit_sq_eq (u : H1Unit), h1ValL_apply, h1GradL_apply,
    h01ValL_apply, h01GradL_apply]

/-- Norm equality `‖h2SecondDerivL u‖ = ‖TauCeti.Wkp.iteratedGradient 1 u‖` in 1D. -/
theorem norm_h2SecondDerivL_eq_norm_iteratedGradient (u : H2Unit) :
    ‖h2SecondDerivL u‖ = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  have h1 : ∀ y : ℝ, ‖TauCeti.Wkp.iteratedGradient 1 u y‖ =
      |TauCeti.Wkp.iteratedGradient 1 u y 1| := fun y ↦ by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
      have hv : TauCeti.Wkp.iteratedGradient 1 u y v =
          v • TauCeti.Wkp.iteratedGradient 1 u y 1 := by
        simpa only [smul_eq_mul, mul_one] using map_smul (TauCeti.Wkp.iteratedGradient 1 u y) v 1
      rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_mul, mul_comm]
    · simpa [Real.norm_eq_abs] using
        (TauCeti.Wkp.iteratedGradient 1 u y).le_opNorm (1 : ℝ)
  have hae : (fun y ↦ ‖(h2SecondDerivL u : ℝ → ℝ) y‖) =ᵐ[MeasureTheory.volume.restrict
      (Set.Ioo (0 : ℝ) 1)] fun y ↦ ‖TauCeti.Wkp.iteratedGradient 1 u y‖ := by
    have hgd := gradient_h2DerivH1L_ae u
    filter_upwards [hgd] with y hy
    rw [h2SecondDerivL_def, hy, Real.norm_eq_abs, h1 y]
  have hae' : (fun y ↦ ‖(h2SecondDerivL u : ℝ → ℝ) y‖) =ᵐ[MeasureTheory.volume.restrict
      (Set.Ioo (0 : ℝ) 1)] fun y ↦ ‖(TauCeti.Wkp.iteratedGradient 1 u :
        ℝ → TauCeti.IteratedGradient ℝ 1) y‖ := hae
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  exact MeasureTheory.eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae'

/-- Graph norm identity on `H²(0, 1)`: `‖u‖² = ‖u‖²_{L²} + ‖u_y‖²_{L²} + ‖u_{yy}‖²_{L²}`. -/
theorem norm_h2Unit_sq_eq (u : H2Unit) :
    ‖u‖ ^ 2 = ‖h2ValL u‖ ^ 2 + ‖h1GradL (h2ToH1L u)‖ ^ 2 + ‖h2SecondDerivL u‖ ^ 2 := by
  have h2 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
  have h1 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
    (TauCeti.Wkp.lowerOrder 1 u)
  have hg : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ =
      ‖h1GradL (h2ToH1L u)‖ := by
    rw [TauCeti.Wkp.iteratedGradient_zero, h1GradL_apply]
    exact congrArg (fun x : H1Unit ↦ ‖TauCeti.W1p.gradient x‖) (h2ToH1L_apply u).symm
  rw [TauCeti.Wkp.lowerOrder_zero, TauCeti.Wkp.value_lowerOrder_one, ← h2ValL_apply] at h1
  rw [h2, h1, hg, norm_h2SecondDerivL_eq_norm_iteratedGradient]

/-! ### Smooth Sobolev Realizations and Explicit Eigenmode Elements -/

/-- Construct an `H01Unit` element from a `C¹` function on `(0, 1)` continuous on `[0, 1]`
vanishing at `0` and `1` with `L²` derivative. -/
theorem exists_h01Unit_of_contDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ioo (0 : ℝ) 1))
    (hfc : ContinuousOn f (Set.Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hm0 : MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hm1 : MemLp (deriv f) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∃ u : H01Unit,
      (h01ValL u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] f ∧
      (h01GradL u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] deriv f := by
  have hgrad_eq : gradient f = deriv f := funext fun x ↦ by simp [gradient_eq_deriv]
  have hgrad : MemLp (gradient f) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [hgrad_eq]; exact hm1
  obtain ⟨v, hv_val, hv_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := MeasureTheory.volume) (Omega := unitIntervalOpen) (p := 2) hf hm0 hgrad
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one v =
      ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ f t.1,
        hfc.comp_continuous continuous_subtype_val fun t ↦ t.2⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    refine hv_val.trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    simp [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)]
  have hv_mem : v ∈ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply, hrep]
    exact Prod.ext hf0 hf1
  refine ⟨⟨v, hv_mem⟩, ?_, ?_⟩
  · simpa [h01ValL_apply] using hv_val
  · rw [h01GradL_apply]
    rw [hgrad_eq] at hv_grad
    exact hv_grad

/-- Construct an `H2Unit` element from a `C²` function on `(0, 1)` with `L²` derivatives. -/
theorem exists_h2Unit_of_contDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioo (0 : ℝ) 1))
    (hm0 : MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hm1 : MemLp (deriv f) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hm2 : MemLp (iteratedDeriv 2 f) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∃ u : H2Unit,
      (h2ValL u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] f ∧
      (h1GradL (h2ToH1L u) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        deriv f ∧
      (h2SecondDerivL u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        iteratedDeriv 2 f := by
  have hgrad_f : gradient f = deriv f := funext fun x ↦ by simp [gradient_eq_deriv]
  obtain ⟨u1, hu1_val, hu1_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := MeasureTheory.volume) (Omega := unitIntervalOpen) (p := 2)
    (hf.of_le one_le_two) hm0 (by rwa [hgrad_f])
  have hf1 : ContDiffOn ℝ 1 (deriv f) (Set.Ioo (0 : ℝ) 1) :=
    hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hgrad_df : gradient (deriv f) = iteratedDeriv 2 f := funext fun x ↦ by
    simp [gradient_eq_deriv, iteratedDeriv_succ]
  obtain ⟨d, hd_val, hd_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := MeasureTheory.volume) (Omega := unitIntervalOpen) (p := 2)
    hf1 hm1 (by rwa [hgrad_df])
  let d' : TauCeti.Wkp MeasureTheory.volume unitIntervalOpen 2 1 := d
  have hline : ∀ v : ℝ, TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
      f (TauCeti.Wkp.value 1 (v • d')) v := fun v ↦ by
    have hw := (TauCeti.W1p.hasWeakFDerivOn u1).hasWeakLineDerivOn v
    have hvd : TauCeti.Wkp.value 1 (v • d') = v • TauCeti.W1p.value d := by
      rw [TauCeti.Wkp.value_one]
      exact TauCeti.W1p.value_smul v d
    have hderiv_ae : (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient u1 x) v) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (TauCeti.Wkp.value 1 (v • d') : ℝ → ℝ) := by
      rw [hvd]
      filter_upwards [hu1_grad, hd_val, Lp.coeFn_smul v (TauCeti.W1p.value d)] with x h1 h2 h3
      rw [hgrad_f] at h1
      rw [h3, Pi.smul_apply, smul_eq_mul, h2]
      simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, h1]
    exact (hw.congr_ae hu1_val).congr_ae_deriv hderiv_ae
  obtain ⟨w, hw0⟩ := TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn 1 hm0
    (fun v : ℝ ↦ v • d') hline
  have hwd : h2DerivH1L w = d := by
    rw [h2DerivH1L_def]
    have h1 := (hline (1 : ℝ)).congr_ae hw0.symm
    rw [one_smul] at h1
    exact TauCeti.Wkp.lineDerivL_eq_of_hasWeakLineDerivOn h1
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [h2ValL_apply]; exact hw0
  · rw [h1GradL_apply, ← value_h2DerivH1L, hwd]; exact hd_val
  · rw [h2SecondDerivL_def, hwd]
    rw [hgrad_df] at hd_grad
    exact hd_grad

private lemma exists_dirichletSineH01 (j : ℕ) :
    ∃ u : H01Unit,
      (h01ValL u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        dirichletSineFun j ∧
      (h01GradL u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        deriv (dirichletSineFun j) :=
  exists_h01Unit_of_contDiffOn
    ((contDiff_dirichletSineFun j).of_le one_le_two).contDiffOn
    ((contDiff_dirichletSineFun j).continuous.continuousOn)
    (dirichletSineFun_zero j)
    (dirichletSineFun_one j)
    (memLp_dirichletSineFun j)
    (memLp_unitInterval_of_continuousOn
      ((contDiff_dirichletSineFun j).continuous_deriv (by norm_num)).continuousOn)

/-- Explicit `H¹₀(0, 1)` element corresponding to `φ_{j+1}(y) = √2 sin((j + 1) π y)`. -/
def dirichletSineH01 (j : ℕ) : H01Unit :=
  (exists_dirichletSineH01 j).choose

/-- Value map evaluation `h01ValL (dirichletSineH01 j) = dirichletSineL2 j`. -/
theorem h01ValL_dirichletSineH01 (j : ℕ) :
    h01ValL (dirichletSineH01 j) = dirichletSineL2 j := by
  have hspec := (exists_dirichletSineH01 j).choose_spec.1
  rw [dirichletSineL2_def]
  exact Lp.ext (hspec.trans (memLp_dirichletSineFun j).coeFn_toLp.symm)

/-- Derivative map evaluation `h01GradL (dirichletSineH01 j) = √μ_{j+1} • dirichletCosineL2 j`. -/
theorem h01GradL_dirichletSineH01 (j : ℕ) :
    h01GradL (dirichletSineH01 j) =
      Real.sqrt (dirichletEigenvalue j) • dirichletCosineL2 j := by
  have hspec := (exists_dirichletSineH01 j).choose_spec.2
  apply Lp.ext
  filter_upwards [hspec, Lp.coeFn_smul (Real.sqrt (dirichletEigenvalue j))
    (dirichletCosineL2 j), coeFn_dirichletCosineL2 j] with y hy1 hy2 hy3
  change (h01GradL (exists_dirichletSineH01 j).choose : ℝ → ℝ) y = _
  rw [hy1, (hasDerivAt_dirichletSineFun j y).deriv, hy2, Pi.smul_apply, smul_eq_mul, hy3]

/-- Squared `H¹(0, 1)` norm of `dirichletSineH01 j` equals `1 + μ_{j+1}`. -/
theorem norm_dirichletSineH01_sq (j : ℕ) :
    ‖dirichletSineH01 j‖ ^ 2 = 1 + dirichletEigenvalue j := by
  rw [norm_h01Unit_sq_eq, h01ValL_dirichletSineH01, h01GradL_dirichletSineH01]
  have hsin : ‖dirichletSineL2 j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_dirichletSineL2 j j]
    simp
  have hcos : ‖dirichletCosineL2 j‖ = 1 :=
    orthonormal_dirichletCosineL2.norm_eq_one j
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hcos, mul_one,
    Real.sq_sqrt (dirichletEigenvalue_pos j).le, hsin]

private lemma exists_dirichletSineH2 (j : ℕ) :
    ∃ u : H2Unit,
      (h2ValL u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        dirichletSineFun j ∧
      (h1GradL (h2ToH1L u) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        deriv (dirichletSineFun j) ∧
      (h2SecondDerivL u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        iteratedDeriv 2 (dirichletSineFun j) :=
  exists_h2Unit_of_contDiffOn
    (contDiff_dirichletSineFun j).contDiffOn
    (memLp_dirichletSineFun j)
    (memLp_unitInterval_of_continuousOn
      ((contDiff_dirichletSineFun j).continuous_deriv (by norm_num)).continuousOn)
    (memLp_unitInterval_of_continuousOn
      ((contDiff_dirichletSineFun j).continuous_iteratedDeriv 2 le_rfl).continuousOn)

/-- Explicit `H²(0, 1)` element corresponding to `φ_{j+1}(y) = √2 sin((j + 1) π y)`. -/
def dirichletSineH2 (j : ℕ) : H2Unit :=
  (exists_dirichletSineH2 j).choose

/-- Value map evaluation `h2ValL (dirichletSineH2 j) = dirichletSineL2 j`. -/
theorem h2ValL_dirichletSineH2 (j : ℕ) :
    h2ValL (dirichletSineH2 j) = dirichletSineL2 j := by
  have hspec := (exists_dirichletSineH2 j).choose_spec.1
  rw [dirichletSineL2_def]
  exact Lp.ext (hspec.trans (memLp_dirichletSineFun j).coeFn_toLp.symm)

/-- The `H¹` coercion of `dirichletSineH2 j` equals `(dirichletSineH01 j : H1Unit)`, hence lies
in `H¹₀(0, 1)`. -/
theorem h2ToH1L_dirichletSineH2 (j : ℕ) :
    h2ToH1L (dirichletSineH2 j) = h01InclL (dirichletSineH01 j) := by
  apply TauCeti.W1p.ext_value
  rw [← h1ValL_apply, ← h1ValL_apply]
  have hv1 : h1ValL (h2ToH1L (dirichletSineH2 j)) = h2ValL (dirichletSineH2 j) := by
    rw [h1ValL_apply, h2ToH1L_apply, h2ValL_apply, TauCeti.Wkp.value_lowerOrder_one]
  have hv2 : h1ValL (h01InclL (dirichletSineH01 j)) = h01ValL (dirichletSineH01 j) := by
    rw [h1ValL_apply, h01InclL_apply, h01ValL_apply]
  rw [hv1, hv2, h2ValL_dirichletSineH2, h01ValL_dirichletSineH01]

/-- `dirichletSineH2 j` satisfies the homogeneous Dirichlet boundary condition on `(0, 1)`. -/
theorem dirichletSineH2_mem_w1p0Submodule (j : ℕ) :
    h2ToH1L (dirichletSineH2 j) ∈
      TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 := by
  rw [h2ToH1L_dirichletSineH2, h01InclL_apply]
  exact (dirichletSineH01 j).2

/-- Second-derivative evaluation
`h2SecondDerivL (dirichletSineH2 j) = -μ_{j+1} • dirichletSineL2 j`. -/
theorem h2SecondDerivL_dirichletSineH2 (j : ℕ) :
    h2SecondDerivL (dirichletSineH2 j) =
      -(dirichletEigenvalue j) • dirichletSineL2 j := by
  apply dirichletSineBasis.repr.injective
  refine lp.ext (funext fun m ↦ ?_)
  rw [dirichletSineBasis_repr_apply,
    real_inner_comm (h2SecondDerivL (dirichletSineH2 j)) (dirichletSineL2 m),
    inner_h2SecondDeriv_dirichletSineL2 (dirichletSineH2_mem_w1p0Submodule j) m,
    h2ValL_dirichletSineH2, dirichletSineBasis_repr_apply, inner_smul_right,
    inner_dirichletSineL2 m j, inner_dirichletSineL2 j m]
  by_cases hjm : j = m
  · subst hjm; simp
  · simp [hjm, Ne.symm hjm]

/-- Squared `H²(0, 1)` norm of `dirichletSineH2 j` equals `1 + μ_{j+1} + μ_{j+1}²`. -/
theorem norm_dirichletSineH2_sq (j : ℕ) :
    ‖dirichletSineH2 j‖ ^ 2 =
      1 + dirichletEigenvalue j + dirichletEigenvalue j ^ 2 := by
  have hg : h1GradL (h01InclL (dirichletSineH01 j)) = h01GradL (dirichletSineH01 j) := by
    rw [h1GradL_apply, h01InclL_apply, h01GradL_apply]
  rw [norm_h2Unit_sq_eq, h2ToH1L_dirichletSineH2, h2ValL_dirichletSineH2, hg,
    h01GradL_dirichletSineH01, h2SecondDerivL_dirichletSineH2]
  have hsin : ‖dirichletSineL2 j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_dirichletSineL2 j j]
    simp
  have hcos : ‖dirichletCosineL2 j‖ = 1 :=
    orthonormal_dirichletCosineL2.norm_eq_one j
  have hsin1 : ‖dirichletSineL2 j‖ = 1 := by
    nlinarith [norm_nonneg (dirichletSineL2 j)]
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hcos, mul_one,
    Real.sq_sqrt (dirichletEigenvalue_pos j).le,
    norm_smul, norm_neg, Real.norm_of_nonneg (dirichletEigenvalue_pos j).le,
    hsin1, mul_one]
  ring

/-- Constant `1` element in `H¹(0, 1)`, witnessing `H¹₀(0, 1) ⊊ H¹(0, 1)`. -/
def constOneH1 : H1Unit :=
  TauCeti.W1p.const 1

/-- Constant `1` in `H¹(0, 1)` has `h1EvalZero = 1` and hence is not in `H¹₀(0, 1)`. -/
theorem constOneH1_not_mem_w1p0Submodule :
    constOneH1 ∉ TauCeti.w1p0Submodule MeasureTheory.volume unitIntervalOpen 2 := by
  intro hmem
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hmem
  have hz : (TauCeti.W1p.intervalTraceL (p := 2) zero_lt_one constOneH1).1 = 1 := by
    rw [TauCeti.W1p.intervalTraceL_apply, constOneH1, TauCeti.W1p.intervalRepresentativeL_const]
    simp
  rw [htr] at hz
  norm_num at hz

end Papers.arxiv_2206_11323
