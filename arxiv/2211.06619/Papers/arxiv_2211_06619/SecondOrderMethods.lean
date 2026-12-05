module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2211_06619.MetricsAndProximal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Second-Order Algorithms for Blind Phase Retrieval

Formalization of Section 3.6 (*Second order algorithm using Hessian*) of Chang, Yang, and
Marchesini (`arXiv:2211.06619v1`, `main_arxiv.tex`, lines 944–1065)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Nonlinear conjugate
gradient, overlapping two-subdomain domain decomposition, and multigrid feasible-form equivalence
from Section 3.7 are formalized in `Papers.arxiv_2211_06619.SubspaceAndDomainDecomp`.

## Main declarations

- **Exact gradients and residual Fréchet derivatives**: `gradAGM`, `gradIPM`, `gradIGM`,
  `real_inner_euclideanSpace_eq_re_inner`, `hasFDerivAt_agmObj_comp`, `hasFDerivAt_ipmObj_comp`,
  `hasFDerivAt_igmObj_comp`, `hasFDerivAt_resAGM_coord`, `hasFDerivAt_resIGM_coord`.
- **Residuals, Jacobians, Gauss–Newton, Levenberg–Marquardt, and GGN**: `diagMulCLM`, `resAGM`,
  `resIGM`, `agmObj_eq_half_norm_resAGM_sq`, `igmObj_eq_half_norm_resIGM_sq`, `jacAGM`, `jacIGM`,
  `jacAGM_adjoint_resAGM`, `jacIGM_adjoint_resIGM`,
  `erratum_igm_gauss_newton_grad_factor_counterexample`, `gnOp`, `lmOp`, `marquardtDiag`,
  `marquardtOp`, `ggnOp`, `gnOp_re_inner_nonneg`, `lmOp_re_inner_ge`, `lmOp_bijective`, `lmEquiv`,
  `marquardtOp_re_inner_nonneg`, `marquardtOp_bijective_of_col_ne_zero`,
  `hasDerivAt_ipmScalar_first`, `hasDerivAt_ipmScalar_second`, `ggnOp_ipm_re_inner_nonneg`.
- **Second-order step, adaptive damping, and concrete witness**: `repairedSecondOrderStep`,
  `repairedSecondOrderStep_spec`, `repairedSecondOrderStep_fixed_of_zero`, `paperSecondOrderStep`,
  `erratum_newton_step_counterexample`, `fanYuanMu`, `maLiuWenThresh`, `maLiuWenMu`,
  `fanYuanMu_pos_of_pos`, `maLiuWenMu_pos_of_pos`, `maLiuWenMu_ge_fanYuanMu`,
  `secondOrder_witness`.

## Source correspondence

- `\label{eq:nonblindLS}`, `\label{eq:gradient}` (lines 944–980): `gradAGM`,
  `gradIPM`, `gradIGM`, `hasFDerivAt_agmObj_comp`, `hasFDerivAt_ipmObj_comp`,
  `hasFDerivAt_igmObj_comp`, `repairedSecondOrderStep`, `paperSecondOrderStep`.
- Residuals, complex Jacobians, Gauss–Newton, Levenberg–Marquardt, Marquardt diagonal damping,
  and generalized Gauss–Newton (lines 982–1065): `resAGM`, `resIGM`,
  `hasFDerivAt_resAGM_coord`, `hasFDerivAt_resIGM_coord`, `jacAGM`, `jacIGM`,
  `jacAGM_adjoint_resAGM`, `jacIGM_adjoint_resIGM`, `gnOp`, `lmOp`, `marquardtDiag`,
  `marquardtOp`, `ggnOp`, `hasDerivAt_ipmScalar_second`, `fanYuanMu`, `maLiuWenThresh`,
  `maLiuWenMu`.

## Formalization notes

Two discrepancies in Section 3.6 of `main_arxiv.tex` (Notes 11–12 in
`Papers/arxiv_2211_06619/README.md`):
1. **Newton / Gauss–Newton / LM step (lines 963, 1011–1012, 1020)**: solving the linearized Newton
   system `H (u^{k+1} - u^k) = -∇Q(u^k)` (line 959) is written as `u^{k+1} = H^{-1}(u^k - ∇Q(u^k))`
   instead of `u^{k+1} = u^k - H^{-1} ∇Q(u^k)`. Whenever `H ≠ I` at a stationary global
   minimizer `u_0` with `∇Q(u_0) = 0`, `H^{-1}(u_0 - 0) = H^{-1} u_0` moves off the minimizer and
   violates line 959 (`erratum_newton_step_counterexample`); the repaired update
   `repairedSecondOrderStep` satisfies line 959 and fixes every stationary point
   (`repairedSecondOrderStep_spec`, `repairedSecondOrderStep_fixed_of_zero`).
2. **IGM Gauss–Newton gradient identity (lines 973, 1000, 1011–1012)**: with the IGM gradient
   `gradIGM` (line 973) and Jacobian `jacIGM A u = diag(conj(A u)) A` (line 1000), the real
   Fréchet derivative of `resIGM A f · t` is `2 * Re((jacIGM A u ·) t)`
   (`hasFDerivAt_resIGM_coord`), so `2 • (jacIGM A u)† (resIGM A f u) = gradIGM A f u`
   (`jacIGM_adjoint_resIGM`), and equating `∇_u Q(u^k) = J^*(u^k) r(u^k)` in line 1012 (and in line
   1020) differs by a factor of `2` (`erratum_igm_gauss_newton_grad_factor_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06619

open scoped RealInnerProductSpace

/-! ### Section 1: Exact Gradients of AGM, IPM, and IGM -/

section Gradients

variable {β ι : Type*}

private theorem hasFDerivAt_coord_eval (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (t : ι) (u : EuclideanSpace ℂ β) :
    HasFDerivAt (fun x ↦ A x t)
      (((EuclideanSpace.proj (𝕜 := ℂ) t).comp A).restrictScalars ℝ) u :=
  (((EuclideanSpace.proj (𝕜 := ℂ) t).comp A).restrictScalars ℝ).hasFDerivAt

private theorem hasFDerivAt_norm_coord {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnz.ne')).comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  rw [show (Real.sqrt ∘ fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ ‖w‖ from
    funext fun w ↦ Real.sqrt_sq (norm_nonneg w)] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_sq (norm_nonneg z)]
  field_simp [hnz.ne']

/-- On `EuclideanSpace ℂ β`, the real inner product `inner ℝ x y` equals `(inner ℂ x y).re`. -/
theorem real_inner_euclideanSpace_eq_re_inner [Fintype β] (x y : EuclideanSpace ℂ β) :
    inner ℝ x y = (inner ℂ x y).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]; rfl

/-- Gradient of `u ↦ agmObj f (A u)` on `EuclideanSpace ℂ β`. -/
def gradAGM [Fintype β] [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ)
    (u : EuclideanSpace ℂ β) : EuclideanSpace ℂ β :=
  A.adjoint (WithLp.toLp 2 fun t ↦ A u t - ((Real.sqrt (f t) / ‖A u t‖ : ℝ) : ℂ) * A u t)

/-- Defining formula for `gradAGM`. -/
theorem gradAGM_def [Fintype β] [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) (u : EuclideanSpace ℂ β) :
    gradAGM A f u =
      A.adjoint (WithLp.toLp 2 fun t ↦ A u t - ((Real.sqrt (f t) / ‖A u t‖ : ℝ) : ℂ) * A u t) :=
  (rfl)

/-- Gradient of `u ↦ ipmObj f (A u)` on `EuclideanSpace ℂ β`. -/
def gradIPM [Fintype β] [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ)
    (u : EuclideanSpace ℂ β) : EuclideanSpace ℂ β :=
  A.adjoint (WithLp.toLp 2 fun t ↦ A u t - ((f t / ‖A u t‖ ^ 2 : ℝ) : ℂ) * A u t)

/-- Defining formula for `gradIPM`. -/
theorem gradIPM_def [Fintype β] [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) (u : EuclideanSpace ℂ β) :
    gradIPM A f u =
      A.adjoint (WithLp.toLp 2 fun t ↦ A u t - ((f t / ‖A u t‖ ^ 2 : ℝ) : ℂ) * A u t) := (rfl)

/-- Gradient of `u ↦ igmObj f (A u)` on `EuclideanSpace ℂ β`. -/
def gradIGM [Fintype β] [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ)
    (u : EuclideanSpace ℂ β) : EuclideanSpace ℂ β :=
  (2 : ℂ) • A.adjoint (WithLp.toLp 2 fun t ↦ ((‖A u t‖ ^ 2 - f t : ℝ) : ℂ) * A u t)

/-- Defining formula for `gradIGM`. -/
theorem gradIGM_def [Fintype β] [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) (u : EuclideanSpace ℂ β) :
    gradIGM A f u =
      (2 : ℂ) • A.adjoint (WithLp.toLp 2 fun t ↦ ((‖A u t‖ ^ 2 - f t : ℝ) : ℂ) * A u t) :=
  (rfl)

private theorem inner_adjoint_re_eq [Fintype β] [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (c : ι → ℝ) (u h : EuclideanSpace ℂ β) :
    inner ℝ (A.adjoint (WithLp.toLp 2 fun t ↦ (c t : ℂ) * A u t)) h =
      ∑ t, c t * inner ℝ (A u t) (A h t) := by
  rw [real_inner_euclideanSpace_eq_re_inner, ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  change (A h t * starRingEnd ℂ ((c t : ℂ) * A u t)).re = c t * inner ℝ (A u t) (A h t)
  simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inner]
  ring

/-- Exact real Fréchet derivative of the composed AGM objective `x ↦ agmObj f (A x)` whenever
`A u` is coordinatewise nonzero. -/
theorem hasFDerivAt_agmObj_comp [Fintype β] [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) {u : EuclideanSpace ℂ β} (hu : ∀ t, A u t ≠ 0) :
    HasFDerivAt (fun x ↦ agmObj f (A x)) (innerSL ℝ (gradAGM A f u)) u := by
  have hfn : (fun x ↦ agmObj f (A x)) =
      fun x ↦ (1 / 2 : ℝ) * ∑ t, (‖A x t‖ - Real.sqrt (f t)) ^ 2 :=
    funext fun x ↦ agmObj_eq_sum f (A x)
  rw [hfn]
  have hterm : ∀ t ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun x ↦ (‖A x t‖ - Real.sqrt (f t)) ^ 2)
        ((2 * (1 - Real.sqrt (f t) / ‖A u t‖)) •
          (innerSL ℝ (A u t)).comp
            (((EuclideanSpace.proj (𝕜 := ℂ) t).comp A).restrictScalars ℝ)) u := by
    intro t _
    have hnz : 0 < ‖A u t‖ := norm_pos_iff.mpr (hu t)
    have hnorm := (hasFDerivAt_norm_coord (hu t)).comp u (hasFDerivAt_coord_eval A t u)
    have hsub : HasFDerivAt (fun x ↦ ‖A x t‖ - Real.sqrt (f t))
        ((‖A u t‖⁻¹ • innerSL ℝ (A u t)).comp
          (((EuclideanSpace.proj (𝕜 := ℂ) t).comp A).restrictScalars ℝ)) u :=
      hnorm.sub_const (Real.sqrt (f t))
    convert hsub.pow 2 using 1
    ext h
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      ContinuousLinearMap.coe_restrictScalars', EuclideanSpace.coe_proj]
    field_simp [hnz.ne']
  have hsum := (HasFDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  ext h
  have hvec : (WithLp.toLp 2 fun t ↦ A u t - ((Real.sqrt (f t) / ‖A u t‖ : ℝ) : ℂ) * A u t) =
      WithLp.toLp 2 fun t ↦ ((1 - Real.sqrt (f t) / ‖A u t‖ : ℝ) : ℂ) * A u t := by
    ext t; push_cast; ring
  rw [innerSL_apply_apply, gradAGM_def, hvec, inner_adjoint_re_eq]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, Finset.mul_sum, ContinuousLinearMap.coe_restrictScalars', EuclideanSpace.coe_proj]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Exact real Fréchet derivative of the composed IPM objective `x ↦ ipmObj f (A x)` whenever
`A u` is coordinatewise nonzero. -/
theorem hasFDerivAt_ipmObj_comp [Fintype β] [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) {u : EuclideanSpace ℂ β} (hu : ∀ t, A u t ≠ 0) :
    HasFDerivAt (fun x ↦ ipmObj f (A x)) (innerSL ℝ (gradIPM A f u)) u := by
  have hfn : (fun x ↦ ipmObj f (A x)) =
      fun x ↦ (1 / 2 : ℝ) * ∑ t, (‖A x t‖ ^ 2 - f t * Real.log (‖A x t‖ ^ 2)) :=
    funext fun x ↦ ipmObj_eq_sum f (A x)
  rw [hfn]
  have hterm : ∀ t ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun x ↦ ‖A x t‖ ^ 2 - f t * Real.log (‖A x t‖ ^ 2))
        ((2 * (1 - f t / ‖A u t‖ ^ 2)) •
          (innerSL ℝ (A u t)).comp
            (((EuclideanSpace.proj (𝕜 := ℂ) t).comp A).restrictScalars ℝ)) u := by
    intro t _
    have hnz2 : ‖A u t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu t))
    have hsq : HasFDerivAt (fun x ↦ ‖A x t‖ ^ 2)
        ((2 • innerSL ℝ (A u t)).comp
          (((EuclideanSpace.proj (𝕜 := ℂ) t).comp A).restrictScalars ℝ)) u :=
      (hasFDerivAt_coord_eval A t u).norm_sq
    convert hsq.sub ((hsq.log hnz2).const_mul (f t)) using 1
    ext h
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hnz2]
  have hsum := (HasFDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  ext h
  have hvec : (WithLp.toLp 2 fun t ↦ A u t - ((f t / ‖A u t‖ ^ 2 : ℝ) : ℂ) * A u t) =
      WithLp.toLp 2 fun t ↦ ((1 - f t / ‖A u t‖ ^ 2 : ℝ) : ℂ) * A u t := by ext t; push_cast; ring
  rw [innerSL_apply_apply, gradIPM_def, hvec, inner_adjoint_re_eq]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, Finset.mul_sum, ContinuousLinearMap.coe_restrictScalars', EuclideanSpace.coe_proj]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Exact unconditional real Fréchet derivative of the composed IGM objective
`x ↦ igmObj f (A x)` at every `u : EuclideanSpace ℂ β`. -/
theorem hasFDerivAt_igmObj_comp [Fintype β] [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) (u : EuclideanSpace ℂ β) :
    HasFDerivAt (fun x ↦ igmObj f (A x)) (innerSL ℝ (gradIGM A f u)) u := by
  have hfn : (fun x ↦ igmObj f (A x)) =
      fun x ↦ (1 / 2 : ℝ) * ∑ t, (‖A x t‖ ^ 2 - f t) ^ 2 :=
    funext fun x ↦ igmObj_eq_sum f (A x)
  rw [hfn]
  have hterm : ∀ t ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun x ↦ (‖A x t‖ ^ 2 - f t) ^ 2)
        ((4 * (‖A u t‖ ^ 2 - f t)) •
          (innerSL ℝ (A u t)).comp
            (((EuclideanSpace.proj (𝕜 := ℂ) t).comp A).restrictScalars ℝ)) u := by
    intro t _
    have hsq := (hasFDerivAt_coord_eval A t u).norm_sq
    convert (hsq.sub_const (f t)).pow 2 using 1
    ext h
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      ContinuousLinearMap.coe_restrictScalars', EuclideanSpace.coe_proj]
    ring
  have hsum := (HasFDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  ext h
  have hvec : gradIGM A f u =
      A.adjoint (WithLp.toLp 2 fun t ↦ ((2 * (‖A u t‖ ^ 2 - f t) : ℝ) : ℂ) * A u t) := by
    rw [gradIGM_def, ← map_smul]
    congr 1; ext t; simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  rw [innerSL_apply_apply, hvec, inner_adjoint_re_eq]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, Finset.mul_sum, ContinuousLinearMap.coe_restrictScalars', EuclideanSpace.coe_proj]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

end Gradients

/-! ### Section 2: Newton, Gauss–Newton, Levenberg–Marquardt, Adaptive Damping, and GGN -/

section SecondOrder

variable {β ι : Type*}

/-- Continuous `ℂ`-linear diagonal multiplication operator `x ↦ (t ↦ d t * x t)` on
`EuclideanSpace ℂ ι`. -/
def diagMulCLM [Fintype ι] (d : ι → ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun t ↦ d t * x t
      map_add' := fun x y ↦ by ext t; simp [mul_add]
      map_smul' := fun c x ↦ by ext t; simp [mul_left_comm] }

/-- Defining coordinatewise evaluation of `diagMulCLM`. -/
@[simp, grind =]
theorem diagMulCLM_apply [Fintype ι] (d : ι → ℂ) (x : EuclideanSpace ℂ ι) (t : ι) :
    diagMulCLM d x t = d t * x t := by
  simp [diagMulCLM]

/-- Adjoint of `diagMulCLM d` is `diagMulCLM (star d)`. -/
@[simp, grind =]
theorem diagMulCLM_adjoint [Fintype ι] (d : ι → ℂ) :
    (diagMulCLM d).adjoint = diagMulCLM (fun t ↦ starRingEnd ℂ (d t)) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, diagMulCLM_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  change d t * x t * starRingEnd ℂ (y t) = x t * starRingEnd ℂ (starRingEnd ℂ (d t) * y t)
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Nonlinear least-squares AGM residual `r(u)(t) = ‖A u t‖ - √(f t)`. -/
def resAGM (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ)
    (u : EuclideanSpace ℂ β) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun t ↦ ‖A u t‖ - Real.sqrt (f t)

/-- Defining formula for `resAGM`. -/
theorem resAGM_def (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ)
    (u : EuclideanSpace ℂ β) :
    resAGM A f u = WithLp.toLp 2 fun t ↦ ‖A u t‖ - Real.sqrt (f t) := (rfl)

/-- Coordinatewise evaluation of `resAGM`. -/
@[simp, grind =]
theorem resAGM_apply (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ)
    (u : EuclideanSpace ℂ β) (t : ι) :
    resAGM A f u t = ‖A u t‖ - Real.sqrt (f t) := (rfl)

/-- Nonlinear least-squares IGM residual `r(u)(t) = ‖A u t‖ ^ 2 - f t`. -/
def resIGM (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ)
    (u : EuclideanSpace ℂ β) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun t ↦ ‖A u t‖ ^ 2 - f t

/-- Defining formula for `resIGM`. -/
theorem resIGM_def (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ)
    (u : EuclideanSpace ℂ β) :
    resIGM A f u = WithLp.toLp 2 fun t ↦ ‖A u t‖ ^ 2 - f t := (rfl)

/-- Coordinatewise evaluation of `resIGM`. -/
@[simp, grind =]
theorem resIGM_apply (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ)
    (u : EuclideanSpace ℂ β) (t : ι) :
    resIGM A f u t = ‖A u t‖ ^ 2 - f t := (rfl)

/-- Nonlinear least-squares representation of AGM:
`agmObj f (A u) = (1 / 2) * ‖resAGM A f u‖ ^ 2`. -/
theorem agmObj_eq_half_norm_resAGM_sq [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ) (u : EuclideanSpace ℂ β) :
    agmObj f (A u) = (1 / 2 : ℝ) * ‖resAGM A f u‖ ^ 2 := by
  rw [agmObj_eq_sum, EuclideanSpace.real_norm_sq_eq]; rfl

/-- Nonlinear least-squares representation of IGM:
`igmObj f (A u) = (1 / 2) * ‖resIGM A f u‖ ^ 2`. -/
theorem igmObj_eq_half_norm_resIGM_sq [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (f : ι → ℝ) (u : EuclideanSpace ℂ β) :
    igmObj f (A u) = (1 / 2 : ℝ) * ‖resIGM A f u‖ ^ 2 := by
  rw [igmObj_eq_sum, EuclideanSpace.real_norm_sq_eq]; rfl

/-- Complex Jacobian operator `J(u) = diag(conj(unitPhase c (A u))) ∘ A` for the AGM residual. -/
def jacAGM [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (c : ℂ)
    (u : EuclideanSpace ℂ β) : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι :=
  (diagMulCLM fun t ↦ starRingEnd ℂ (unitPhase c (A u t))).comp A

/-- Defining formula for `jacAGM`. -/
theorem jacAGM_def [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (c : ℂ)
    (u : EuclideanSpace ℂ β) :
    jacAGM A c u = (diagMulCLM fun t ↦ starRingEnd ℂ (unitPhase c (A u t))).comp A := (rfl)

/-- Coordinatewise evaluation of `jacAGM`. -/
@[simp, grind =]
theorem jacAGM_apply [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (c : ℂ)
    (u v : EuclideanSpace ℂ β) (t : ι) :
    jacAGM A c u v t = starRingEnd ℂ (unitPhase c (A u t)) * A v t := by
  simp [jacAGM_def]

/-- Complex Jacobian operator `J(u) = diag(conj(A u)) ∘ A` for the IGM residual. -/
def jacIGM [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (u : EuclideanSpace ℂ β) : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι :=
  (diagMulCLM fun t ↦ starRingEnd ℂ (A u t)).comp A

/-- Defining formula for `jacIGM`. -/
theorem jacIGM_def [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (u : EuclideanSpace ℂ β) :
    jacIGM A u = (diagMulCLM fun t ↦ starRingEnd ℂ (A u t)).comp A := (rfl)

/-- Coordinatewise evaluation of `jacIGM`. -/
@[simp, grind =]
theorem jacIGM_apply [Fintype ι] (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (u v : EuclideanSpace ℂ β) (t : ι) :
    jacIGM A u v t = starRingEnd ℂ (A u t) * A v t := by
  simp [jacIGM_def]

/-- Exact real Fréchet derivative of the `t`-th AGM residual coordinate `x ↦ resAGM A f x t`
whenever `A u t ≠ 0`: its directional derivative in direction `v` equals
`Re((jacAGM A c u v) t)`. -/
theorem hasFDerivAt_resAGM_coord [Finite β] [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) (c : ℂ) {u : EuclideanSpace ℂ β} (t : ι) (hu : A u t ≠ 0) :
    HasFDerivAt (fun x ↦ resAGM A f x t)
      (Complex.reCLM.comp
        (((EuclideanSpace.proj (𝕜 := ℂ) t).comp (jacAGM A c u)).restrictScalars ℝ)) u := by
  have := Fintype.ofFinite β
  have hdiff : HasFDerivAt (fun x ↦ resAGM A f x t)
      ((‖A u t‖⁻¹ • innerSL ℝ (A u t)).comp
        (((EuclideanSpace.proj (𝕜 := ℂ) t).comp A).restrictScalars ℝ)) u :=
    ((hasFDerivAt_norm_coord hu).comp u (hasFDerivAt_coord_eval A t u)).sub_const
      (Real.sqrt (f t))
  convert hdiff using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    EuclideanSpace.coe_proj, Complex.reCLM_apply, jacAGM_apply, unitPhase_of_ne_zero c hu,
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  change (starRingEnd ℂ (A u t / (‖A u t‖ : ℂ)) * A v t).re =
    ‖A u t‖⁻¹ * (A v t * starRingEnd ℂ (A u t)).re
  rw [map_div₀, Complex.conj_ofReal, div_eq_mul_inv, mul_right_comm, mul_comm _ (A v t),
    Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_ofReal]
  have hnz : ‖A u t‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  field_simp [hnz]; ring

/-- Exact unconditional real Fréchet derivative of the `t`-th IGM residual coordinate
`x ↦ resIGM A f x t`: its directional derivative in direction `v` equals
`2 * Re((jacIGM A u v) t)`, explaining from first principles why the complex Wirtinger Jacobian
`jacIGM` omits the factor of `2` present in `gradIGM` (`jacIGM_adjoint_resIGM`). -/
theorem hasFDerivAt_resIGM_coord [Finite β] [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) (u : EuclideanSpace ℂ β) (t : ι) :
    HasFDerivAt (fun x ↦ resIGM A f x t)
      ((2 : ℝ) • Complex.reCLM.comp
        (((EuclideanSpace.proj (𝕜 := ℂ) t).comp (jacIGM A u)).restrictScalars ℝ)) u := by
  have := Fintype.ofFinite β
  have hdiff : HasFDerivAt (fun x ↦ resIGM A f x t)
      ((2 • innerSL ℝ (A u t)).comp
        (((EuclideanSpace.proj (𝕜 := ℂ) t).comp A).restrictScalars ℝ)) u :=
    ((hasFDerivAt_coord_eval A t u).norm_sq).sub_const (f t)
  convert hdiff using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    EuclideanSpace.coe_proj, Complex.reCLM_apply, jacIGM_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  change 2 * (starRingEnd ℂ (A u t) * A v t).re = 2 * (A v t * starRingEnd ℂ (A u t)).re
  rw [mul_comm (starRingEnd ℂ (A u t))]

/-- Whenever `A u` is coordinatewise nonzero, `J(u)† r(u) = gradAGM A f u`. -/
theorem jacAGM_adjoint_resAGM [Fintype β] [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) (c : ℂ) {u : EuclideanSpace ℂ β} (hu : ∀ t, A u t ≠ 0) :
    (jacAGM A c u).adjoint (WithLp.toLp 2 fun t ↦ (resAGM A f u t : ℂ)) = gradAGM A f u := by
  rw [jacAGM_def, ContinuousLinearMap.adjoint_comp, diagMulCLM_adjoint,
    ContinuousLinearMap.comp_apply, gradAGM_def]
  congr 1; ext t
  rw [diagMulCLM_apply]
  change starRingEnd ℂ (starRingEnd ℂ (unitPhase c (A u t))) * (resAGM A f u t : ℂ) =
    A u t - ((Real.sqrt (f t) / ‖A u t‖ : ℝ) : ℂ) * A u t
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply, resAGM_apply,
    unitPhase_of_ne_zero c (hu t)]
  have hnz : (‖A u t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu t))
  push_cast; field_simp [hnz]

/-- Unconditionally, `2 • J(u)† r(u) = gradIGM A f u` for the IGM residual and Jacobian. -/
theorem jacIGM_adjoint_resIGM [Fintype β] [Fintype ι]
    (A : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (f : ι → ℝ) (u : EuclideanSpace ℂ β) :
    (2 : ℂ) • (jacIGM A u).adjoint (WithLp.toLp 2 fun t ↦ (resIGM A f u t : ℂ)) =
      gradIGM A f u := by
  rw [jacIGM_def, ContinuousLinearMap.adjoint_comp, diagMulCLM_adjoint,
    ContinuousLinearMap.comp_apply, gradIGM_def]
  congr 2; ext t
  rw [diagMulCLM_apply]
  change starRingEnd ℂ (starRingEnd ℂ (A u t)) * (resIGM A f u t : ℂ) =
    ((‖A u t‖ ^ 2 - f t : ℝ) : ℂ) * A u t
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply, resIGM_apply]; ring

/-- Gauss–Newton Hessian approximation `GN(J) = J† ∘ J`. -/
def gnOp [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β :=
  J.adjoint.comp J

/-- Defining formula for `gnOp`. -/
theorem gnOp_def [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) :
    gnOp J = J.adjoint.comp J := (rfl)

/-- Evaluation of `gnOp`. -/
@[simp, grind =]
theorem gnOp_apply [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (u : EuclideanSpace ℂ β) :
    gnOp J u = J.adjoint (J u) := (rfl)

/-- Levenberg–Marquardt damped operator `LM(J, μ) = J† ∘ J + μ • id`. -/
def lmOp [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (μ : ℝ) :
    EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β :=
  gnOp J + (μ : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ β)

/-- Defining formula for `lmOp`. -/
theorem lmOp_def [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (μ : ℝ) :
    lmOp J μ = gnOp J + (μ : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ β) := (rfl)

/-- Evaluation of `lmOp`. -/
@[simp, grind =]
theorem lmOp_apply [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (μ : ℝ) (u : EuclideanSpace ℂ β) :
    lmOp J μ u = J.adjoint (J u) + (μ : ℂ) • u := (rfl)

/-- Generalized Gauss–Newton operator `GGN(J, W) = J† ∘ diag(W) ∘ J` for weights `W : ι → ℝ`. -/
def ggnOp [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (W : ι → ℝ) :
    EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β :=
  J.adjoint.comp ((diagMulCLM fun t ↦ (W t : ℂ)).comp J)

/-- Defining formula for `ggnOp`. -/
theorem ggnOp_def [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (W : ι → ℝ) :
    ggnOp J W = J.adjoint.comp ((diagMulCLM fun t ↦ (W t : ℂ)).comp J) := (rfl)

/-- Evaluation of `ggnOp`. -/
@[simp, grind =]
theorem ggnOp_apply [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (W : ι → ℝ) (u : EuclideanSpace ℂ β) :
    ggnOp J W u = J.adjoint (diagMulCLM (fun t ↦ (W t : ℂ)) (J u)) := (rfl)

/-- Exact quadratic-form identity for `gnOp`: `(inner ℂ u (gnOp J u)).re = ‖J u‖ ^ 2`. -/
theorem gnOp_re_inner_eq [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (u : EuclideanSpace ℂ β) :
    (inner ℂ u (gnOp J u)).re = ‖J u‖ ^ 2 := by
  rw [gnOp_apply, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The Gauss–Newton operator `gnOp J` is positive semidefinite. -/
theorem gnOp_re_inner_nonneg [Fintype β] [Fintype ι]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (u : EuclideanSpace ℂ β) :
    0 ≤ (inner ℂ u (gnOp J u)).re := by
  rw [gnOp_re_inner_eq]; positivity

/-- Coercivity of the Levenberg–Marquardt operator:
`μ * ‖u‖ ^ 2 ≤ (inner ℂ u (lmOp J μ u)).re`. -/
theorem lmOp_re_inner_ge [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    (μ : ℝ) (u : EuclideanSpace ℂ β) :
    μ * ‖u‖ ^ 2 ≤ (inner ℂ u (lmOp J μ u)).re := by
  rw [lmOp_def, add_apply, inner_add_right, Complex.add_re, gnOp_re_inner_eq, smul_apply,
    ContinuousLinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have hre : ((μ : ℂ) * ((RCLike.ofReal ‖u‖ : ℂ) ^ 2)).re = μ * ‖u‖ ^ 2 := by
    change ((μ : ℂ) * ((‖u‖ : ℂ) ^ 2)).re = μ * ‖u‖ ^ 2
    norm_cast
  linarith [sq_nonneg ‖J u‖, hre]

/-- For `0 < μ`, the Levenberg–Marquardt operator `lmOp J μ` is bijective (even when `gnOp J` is
singular). -/
theorem lmOp_bijective [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    {μ : ℝ} (hμ : 0 < μ) :
    Function.Bijective (lmOp J μ) := by
  have hinj : Function.Injective (lmOp J μ).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : lmOp J μ u = 0 := hu
    have hge := lmOp_re_inner_ge J μ u
    rw [h0, inner_zero_right, Complex.zero_re] at hge
    have hsq : ‖u‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Bundled continuous linear equivalence `(J† J + μ I)` for `0 < μ`. -/
def lmEquiv [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) {μ : ℝ}
    (hμ : 0 < μ) : EuclideanSpace ℂ β ≃L[ℂ] EuclideanSpace ℂ β :=
  (LinearEquiv.ofBijective (lmOp J μ).toLinearMap (lmOp_bijective J hμ)).toContinuousLinearEquiv

/-- Forward evaluation of `lmEquiv`. -/
@[simp, grind =]
theorem lmEquiv_apply [Fintype β] [Fintype ι] (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι)
    {μ : ℝ} (hμ : 0 < μ) (u : EuclideanSpace ℂ β) :
    lmEquiv J hμ u = lmOp J μ u := (rfl)

/-- Positive semidefiniteness of `ggnOp J W` for nonnegative weights `W`. -/
theorem ggnOp_re_inner_nonneg [Fintype β] [Fintype ι]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) {W : ι → ℝ} (hW : ∀ t, 0 ≤ W t)
    (u : EuclideanSpace ℂ β) :
    0 ≤ (inner ℂ u (ggnOp J W u)).re := by
  rw [ggnOp_apply, ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, diagMulCLM_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have heq : (inner ℂ (J u t) ((W t : ℂ) * J u t)).re = W t * ‖J u t‖ ^ 2 := by
    change ((W t : ℂ) * J u t * starRingEnd ℂ (J u t)).re = W t * ‖J u t‖ ^ 2
    have hmul : (W t : ℂ) * J u t * starRingEnd ℂ (J u t) =
        ((W t * ‖J u t‖ ^ 2 : ℝ) : ℂ) := by
      calc (W t : ℂ) * J u t * starRingEnd ℂ (J u t)
          = (W t : ℂ) * (J u t * starRingEnd ℂ (J u t)) := by ring
        _ = (W t : ℂ) * ((‖J u t‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.sq_norm]
        _ = ((W t * ‖J u t‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hmul, Complex.ofReal_re]
  rw [heq]
  exact mul_nonneg (hW t) (sq_nonneg _)

/-- Positive semidefiniteness of the IPM generalized Gauss–Newton operator with second-derivative
weights `W t = f t / (2 * (g t) ^ 2)` for nonnegative data `f` and coordinatewise nonzero `g`. -/
theorem ggnOp_ipm_re_inner_nonneg [Fintype β] [Fintype ι]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) {f : ι → ℝ} (hf : ∀ t, 0 ≤ f t)
    {g : ι → ℝ} (hg : ∀ t, g t ≠ 0) (u : EuclideanSpace ℂ β) :
    0 ≤ (inner ℂ u (ggnOp J (fun t ↦ f t / (2 * (g t) ^ 2)) u)).re :=
  ggnOp_re_inner_nonneg J
    (fun t ↦ div_nonneg (hf t) (mul_pos two_pos (sq_pos_of_ne_zero (hg t))).le) u

/-- Main diagonal vector of the Gauss–Newton operator `gnOp J = J† J`:
`marquardtDiag J j = ‖J (EuclideanSpace.single j 1)‖ ^ 2`. -/
def marquardtDiag [Fintype ι]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (j : β) : ℝ := by
  classical exact ‖J (EuclideanSpace.single j 1)‖ ^ 2

/-- Defining coordinate formula for `marquardtDiag` with `[DecidableEq β]`. -/
theorem marquardtDiag_apply [Fintype ι] [DecidableEq β]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (j : β) :
    marquardtDiag J j = ‖J (EuclideanSpace.single j 1)‖ ^ 2 := by
  classical
  unfold marquardtDiag
  congr!

/-- `marquardtDiag J j` equals the `(j, j)` diagonal quadratic form `(inner ℂ e_j (gnOp J e_j)).re`.
-/
theorem marquardtDiag_eq_re_inner_gnOp [Fintype β] [Fintype ι] [DecidableEq β]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (j : β) :
    marquardtDiag J j =
      (inner ℂ (EuclideanSpace.single j (1 : ℂ)) (gnOp J (EuclideanSpace.single j 1))).re := by
  rw [marquardtDiag_apply, gnOp_re_inner_eq]

/-- Marquardt diagonally damped Gauss–Newton operator `J† J + μ₀ D_g(J† J)` (line 1026 of
`main_arxiv.tex`). -/
def marquardtOp [Fintype β] [Fintype ι]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (μ₀ : ℝ) :
    EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β :=
  gnOp J + diagMulCLM fun j ↦ ((μ₀ * marquardtDiag J j : ℝ) : ℂ)

/-- Defining formula for `marquardtOp`. -/
theorem marquardtOp_def [Fintype β] [Fintype ι]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (μ₀ : ℝ) :
    marquardtOp J μ₀ = gnOp J + diagMulCLM fun j ↦ ((μ₀ * marquardtDiag J j : ℝ) : ℂ) := (rfl)

/-- Evaluation of `marquardtOp`. -/
@[simp, grind =]
theorem marquardtOp_apply [Fintype β] [Fintype ι]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (μ₀ : ℝ) (u : EuclideanSpace ℂ β) :
    marquardtOp J μ₀ u =
      J.adjoint (J u) + diagMulCLM (fun j ↦ ((μ₀ * marquardtDiag J j : ℝ) : ℂ)) u := (rfl)

/-- Exact quadratic-form formula for `marquardtOp`. -/
theorem marquardtOp_re_inner_eq [Fintype β] [Fintype ι]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) (μ₀ : ℝ) (u : EuclideanSpace ℂ β) :
    (inner ℂ u (marquardtOp J μ₀ u)).re =
      ‖J u‖ ^ 2 + μ₀ * ∑ j : β, marquardtDiag J j * ‖u j‖ ^ 2 := by
  rw [marquardtOp_def, add_apply, inner_add_right, Complex.add_re,
    gnOp_re_inner_eq]
  congr 1
  simp only [PiLp.inner_apply, diagMulCLM_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : ((μ₀ * marquardtDiag J j : ℝ) : ℂ) * u j * starRingEnd ℂ (u j) =
      ((μ₀ * (marquardtDiag J j * ‖u j‖ ^ 2) : ℝ) : ℂ) := by
    calc ((μ₀ * marquardtDiag J j : ℝ) : ℂ) * u j * starRingEnd ℂ (u j)
        = ((μ₀ * marquardtDiag J j : ℝ) : ℂ) * (u j * starRingEnd ℂ (u j)) := by ring
      _ = ((μ₀ * marquardtDiag J j : ℝ) : ℂ) * ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.sq_norm]
      _ = ((μ₀ * (marquardtDiag J j * ‖u j‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  change (((μ₀ * marquardtDiag J j : ℝ) : ℂ) * u j * starRingEnd ℂ (u j)).re = _
  rw [hmul, Complex.ofReal_re]

/-- Positive semidefiniteness of `marquardtOp J μ₀` whenever `0 ≤ μ₀`. -/
theorem marquardtOp_re_inner_nonneg [Fintype β] [Fintype ι]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) {μ₀ : ℝ} (hμ : 0 ≤ μ₀)
    (u : EuclideanSpace ℂ β) :
    0 ≤ (inner ℂ u (marquardtOp J μ₀ u)).re := by
  rw [marquardtOp_re_inner_eq]
  have hdiag : ∀ j : β, 0 ≤ marquardtDiag J j := fun j ↦ by
    unfold marquardtDiag; positivity
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg hμ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hdiag j) (sq_nonneg _)))

/-- Bijectivity of `marquardtOp J μ₀` whenever `0 < μ₀` and every Jacobian column
`J (EuclideanSpace.single j 1)` is nonzero. -/
theorem marquardtOp_bijective_of_col_ne_zero [Fintype β] [Fintype ι] [DecidableEq β]
    (J : EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ ι) {μ₀ : ℝ} (hμ : 0 < μ₀)
    (hcol : ∀ j : β, J (EuclideanSpace.single j 1) ≠ 0) :
    Function.Bijective (marquardtOp J μ₀) := by
  have hinj : Function.Injective (marquardtOp J μ₀).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : marquardtOp J μ₀ u = 0 := hu
    have hre := marquardtOp_re_inner_eq J μ₀ u
    rw [h0, inner_zero_right, Complex.zero_re] at hre
    have hnn : ∀ j ∈ (Finset.univ : Finset β), 0 ≤ marquardtDiag J j * ‖u j‖ ^ 2 := fun j _ ↦ by
      rw [marquardtDiag_apply]; positivity
    have hsum_le : ∑ j : β, marquardtDiag J j * ‖u j‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg ‖J u‖]
    have hsum0 : ∑ j : β, marquardtDiag J j * ‖u j‖ ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg hnn)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
    ext j
    have hj := hall j (Finset.mem_univ j)
    rw [marquardtDiag_apply] at hj
    have hpos : 0 < ‖J (EuclideanSpace.single j 1)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (hcol j)) 2
    have hnu : ‖u j‖ ^ 2 = 0 := (mul_eq_zero.mp hj).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnu)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Exact first derivative of the 1D IPM metric term `s ↦ (1 / 2) * (s - b * log s)` for
`s ≠ 0` (positive `s > 0` in applications). -/
theorem hasDerivAt_ipmScalar_first (b : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - b * Real.log x))
      ((1 / 2 : ℝ) * (1 - b / s)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - b * Real.log x) (1 - b * s⁻¹) s :=
    (hasDerivAt_id s).sub ((Real.hasDerivAt_log hs).const_mul b)
  convert h1.const_mul (1 / 2 : ℝ) using 1
  rw [div_eq_mul_inv b s]

/-- Exact second derivative of the 1D IPM metric term, justifying the generalized Gauss–Newton
diagonal weight `b / (2 * s ^ 2)` in `ggnOp_ipm_re_inner_nonneg` (line 1055 of `main_arxiv.tex`).
-/
theorem hasDerivAt_ipmScalar_second (b : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (1 - b / x)) (b / (2 * s ^ 2)) s := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ b / x) (b * -(s ^ 2)⁻¹) s := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hs).const_mul b
  convert ((hasDerivAt_const s (1 : ℝ)).sub hdiv).const_mul (1 / 2 : ℝ) using 1
  ring

end SecondOrder

section SecondOrderStepAndDamping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Repaired second-order (Newton / Gauss–Newton / Levenberg–Marquardt) step `u - H⁻¹ g`, solving
the linearized stationary equation `H (u⁺ - u) = -g` (line 959). -/
def repairedSecondOrderStep (H : E ≃L[ℂ] E) (g u : E) : E :=
  u - H.symm g

/-- Defining formula for `repairedSecondOrderStep`. -/
theorem repairedSecondOrderStep_def (H : E ≃L[ℂ] E) (g u : E) :
    repairedSecondOrderStep H g u = u - H.symm g := (rfl)

/-- `repairedSecondOrderStep H g u` solves the linearized Newton system `H (u⁺ - u) = -g`. -/
@[simp, grind =]
theorem repairedSecondOrderStep_spec (H : E ≃L[ℂ] E) (g u : E) :
    H (repairedSecondOrderStep H g u - u) = -g := by
  rw [repairedSecondOrderStep_def, sub_sub_cancel_left, map_neg, H.apply_symm_apply]

/-- Every stationary point (`g = 0`) is a fixed point of `repairedSecondOrderStep`. -/
@[simp, grind =]
theorem repairedSecondOrderStep_fixed_of_zero (H : E ≃L[ℂ] E) {g : E} (hg : g = 0) (u : E) :
    repairedSecondOrderStep H g u = u := by
  rw [repairedSecondOrderStep_def, hg, map_zero, sub_zero]

/-- Literal paper second-order step `H⁻¹ (u - g)` written in lines 963, 1011–1012, and 1020. -/
def paperSecondOrderStep (H : E ≃L[ℂ] E) (g u : E) : E :=
  H.symm (u - g)

/-- Defining formula for `paperSecondOrderStep`. -/
theorem paperSecondOrderStep_def (H : E ≃L[ℂ] E) (g u : E) :
    paperSecondOrderStep H g u = H.symm (u - g) := (rfl)

/-- Counterexample to the literal step formula `H⁻¹ (u - g)` in lines 963, 1011–1012, and 1020:
for `A = 2 • id` on `EuclideanSpace ℂ (Fin 1)`, `f = 4`, and exact global minimizer `u₀ = 1`
(where `agmObj = igmObj = 0` and `gradAGM = gradIGM = 0`), the Gauss–Newton operator is `H = 4 • id`
(nonsingular). The repaired step fixes `u₀` and satisfies line 959, whereas `paperSecondOrderStep`
maps `u₀` to `(1 / 4) • u₀ ≠ u₀`, strictly increasing both `agmObj` and `igmObj` from `0` and
violating line 959. -/
theorem erratum_newton_step_counterexample :
    let A : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
      (2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
    let f : Fin 1 → ℝ := fun _ ↦ 4
    let u₀ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let H : EuclideanSpace ℂ (Fin 1) ≃L[ℂ] EuclideanSpace ℂ (Fin 1) :=
      { toLinearEquiv :=
          LinearEquiv.smulOfNeZero ℂ (EuclideanSpace ℂ (Fin 1)) (4 : ℂ) (by norm_num)
        continuous_toFun := continuous_const_smul _
        continuous_invFun := continuous_const_smul _ }
    (∀ v, H v = gnOp (jacAGM A 1 u₀) v) ∧
      agmObj f (A u₀) = 0 ∧
      igmObj f (A u₀) = 0 ∧
      gradAGM A f u₀ = 0 ∧
      gradIGM A f u₀ = 0 ∧
      repairedSecondOrderStep H (gradAGM A f u₀) u₀ = u₀ ∧
      H (repairedSecondOrderStep H (gradAGM A f u₀) u₀ - u₀) = -gradAGM A f u₀ ∧
      paperSecondOrderStep H (gradAGM A f u₀) u₀ = ((1 / 4 : ℝ) : ℂ) • u₀ ∧
      paperSecondOrderStep H (gradAGM A f u₀) u₀ ≠ u₀ ∧
      H (paperSecondOrderStep H (gradAGM A f u₀) u₀ - u₀) ≠ -gradAGM A f u₀ ∧
      0 < agmObj f (A (paperSecondOrderStep H (gradAGM A f u₀) u₀)) ∧
      0 < igmObj f (A (paperSecondOrderStep H (gradAGM A f u₀) u₀)) := by
  intro A f u₀ H
  have hH_apply : ∀ v : EuclideanSpace ℂ (Fin 1), H v = (4 : ℂ) • v := fun _ ↦ rfl
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAu₀ : ∀ t : Fin 1, A u₀ t = 2 := fun _ ↦ by simp [A, u₀]
  have hnAu₀ : ∀ t : Fin 1, ‖A u₀ t‖ = 2 := fun t ↦ by rw [hAu₀ t]; norm_num
  have hunit : ∀ t : Fin 1, unitPhase 1 (A u₀ t) = 1 := fun t ↦ by
    rw [hAu₀ t, unitPhase_of_ne_zero 1 (by norm_num)]; norm_num
  have hjac : jacAGM A 1 u₀ = A := by ext v t; simp [jacAGM_apply, hunit t]
  have hAadj : A.adjoint = A := by
    apply ContinuousLinearMap.ext; intro y; apply ext_inner_right ℂ; intro x
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
      map_ofNat]
  have hH_gn : ∀ v, H v = gnOp (jacAGM A 1 u₀) v := fun v ↦ by
    rw [hH_apply, gnOp_apply, hjac, hAadj]; ext t
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hagm0 : agmObj f (A u₀) = 0 := by
    rw [agmObj_eq_sum, Fin.sum_univ_one, hnAu₀ 0, show f 0 = 4 from rfl, hsqrt4]; norm_num
  have higm0 : igmObj f (A u₀) = 0 := by
    rw [igmObj_eq_sum, Fin.sum_univ_one, hnAu₀ 0, show f 0 = 4 from rfl]; norm_num
  have hgAGM0 : gradAGM A f u₀ = 0 := by
    rw [gradAGM_def]
    have hv : (WithLp.toLp 2 fun t ↦ A u₀ t - ((Real.sqrt (f t) / ‖A u₀ t‖ : ℝ) : ℂ) * A u₀ t) =
        0 := by
      ext t; change A u₀ t - ((Real.sqrt (f t) / ‖A u₀ t‖ : ℝ) : ℂ) * A u₀ t = 0
      rw [hnAu₀ t, hAu₀ t, show f t = 4 from rfl, hsqrt4]; norm_num
    rw [hv, map_zero]
  have hgIGM0 : gradIGM A f u₀ = 0 := by
    rw [gradIGM_def]
    have hv : (WithLp.toLp 2 fun t ↦ ((‖A u₀ t‖ ^ 2 - f t : ℝ) : ℂ) * A u₀ t) = 0 := by
      ext t; change ((‖A u₀ t‖ ^ 2 - f t : ℝ) : ℂ) * A u₀ t = 0
      rw [hnAu₀ t, hAu₀ t, show f t = 4 from rfl]; norm_num
    rw [hv, map_zero, smul_zero]
  have hpap : paperSecondOrderStep H (gradAGM A f u₀) u₀ = ((1 / 4 : ℝ) : ℂ) • u₀ := by
    rw [paperSecondOrderStep_def, hgAGM0, sub_zero]; apply H.injective
    rw [H.apply_symm_apply, hH_apply]
    ext t; change (1 : ℂ) = 4 * (((1 / 4 : ℝ) : ℂ) * 1); push_cast; norm_num
  have hpap_ne : paperSecondOrderStep H (gradAGM A f u₀) u₀ ≠ u₀ := by
    rw [hpap]; intro heq
    have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0) heq
    simp only [u₀, PiLp.smul_apply, smul_eq_mul, mul_one] at h0
    exact (by norm_num : ((1 / 4 : ℝ) : ℂ) ≠ 1) h0
  have hpap_nospec : H (paperSecondOrderStep H (gradAGM A f u₀) u₀ - u₀) ≠ -gradAGM A f u₀ := by
    intro h0
    have h0' : H (paperSecondOrderStep H (gradAGM A f u₀) u₀ - u₀) = 0 := by
      simpa [hgAGM0] using h0
    exact hpap_ne (sub_eq_zero.mp (H.injective (h0'.trans (map_zero H).symm)))
  have hnApap : ‖A (paperSecondOrderStep H (gradAGM A f u₀) u₀) 0‖ = 1 / 2 := by
    have hApap : A (paperSecondOrderStep H (gradAGM A f u₀) u₀) 0 = ((1 / 2 : ℝ) : ℂ) := by
      rw [hpap]; simp only [A, u₀, smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
        smul_eq_mul]; push_cast; norm_num
    rw [hApap, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨hH_gn, hagm0, higm0, hgAGM0, hgIGM0,
    repairedSecondOrderStep_fixed_of_zero H hgAGM0 u₀,
    repairedSecondOrderStep_spec H (gradAGM A f u₀) u₀, hpap, hpap_ne, hpap_nospec, ?_, ?_⟩
  · rw [agmObj_eq_sum, Fin.sum_univ_one, hnApap, show f 0 = 4 from rfl, hsqrt4]; norm_num
  · rw [igmObj_eq_sum, Fin.sum_univ_one, hnApap, show f 0 = 4 from rfl]; norm_num

/-- **Erratum counterexample for the IGM Gauss–Newton gradient identity (`main_arxiv.tex`,
lines 973, 1000, and 1011–1012)**: on `EuclideanSpace ℂ (Fin 1)` with `A = id`, `f = 0`, `u = 1`,
and nonsingular Gauss–Newton operator `H = gnOp (jacIGM A u) = id`, the printed Jacobian residual
product `(jacIGM A u)† (resIGM A f u) = 1` differs by a factor of `2` from `gradIGM A f u = 2`
(`jacIGM_adjoint_resIGM`), so substituting `J† r` for `∇Q` in line 1012 yields `0` instead of
`-u`. -/
theorem erratum_igm_gauss_newton_grad_factor_counterexample :
    let A : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
    let f : Fin 1 → ℝ := fun _ ↦ 0
    let u : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let gGN : EuclideanSpace ℂ (Fin 1) :=
      (jacIGM A u).adjoint (WithLp.toLp 2 fun t ↦ (resIGM A f u t : ℂ))
    let H : EuclideanSpace ℂ (Fin 1) ≃L[ℂ] EuclideanSpace ℂ (Fin 1) :=
      ContinuousLinearEquiv.refl ℂ (EuclideanSpace ℂ (Fin 1))
    (∀ v, H v = gnOp (jacIGM A u) v) ∧
      gGN ≠ gradIGM A f u ∧
      (2 : ℂ) • gGN = gradIGM A f u ∧
      repairedSecondOrderStep H (gradIGM A f u) u ≠ repairedSecondOrderStep H gGN u := by
  intro A f u gGN H
  have hjac : jacIGM A u = A := by ext v t; simp [jacIGM_apply, A, u]
  have hadj : A.adjoint = A := by
    apply ContinuousLinearMap.ext; intro y; apply ext_inner_right ℂ; intro x
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  have hgn : ∀ v, H v = gnOp (jacIGM A u) v := fun v ↦ by rw [gnOp_apply, hjac, hadj]; rfl
  have hgGN0 : gGN 0 = 1 := by simp [gGN, hjac, hadj, A, resIGM_apply, u, f]
  have hgrad0 : gradIGM A f u 0 = 2 := by simp [gradIGM_def, hadj, A, u, f]
  have hne : gGN ≠ gradIGM A f u := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0) h
    rw [hgGN0, hgrad0] at h0; norm_num at h0
  refine ⟨hgn, hne, jacIGM_adjoint_resIGM A f u, fun h ↦ hne ?_⟩
  rw [repairedSecondOrderStep_def, repairedSecondOrderStep_def] at h
  exact (H.symm.injective (sub_right_injective h)).symm

/-- Fan–Yuan adaptive Levenberg–Marquardt parameter `μ = q ^ (ν / 2)`. -/
def fanYuanMu (q ν : ℝ) : ℝ := q ^ (ν / 2)

/-- Defining formula for `fanYuanMu`. -/
theorem fanYuanMu_def (q ν : ℝ) : fanYuanMu q ν = q ^ (ν / 2) := (rfl)

/-- Ma–Liu–Wen adaptive threshold factor: `τ` if `c₀ * ‖u‖ ^ 2 ≤ q`, and `1` otherwise. -/
def maLiuWenThresh {F : Type*} [SeminormedAddCommGroup F] (τ c₀ q : ℝ) (u : F) : ℝ :=
  if c₀ * ‖u‖ ^ 2 ≤ q then τ else 1

/-- Defining formula for `maLiuWenThresh`. -/
theorem maLiuWenThresh_def {F : Type*} [SeminormedAddCommGroup F] (τ c₀ q : ℝ) (u : F) :
    maLiuWenThresh τ c₀ q u = if c₀ * ‖u‖ ^ 2 ≤ q then τ else 1 := (rfl)

/-- Ma–Liu–Wen adaptive Levenberg–Marquardt parameter `Thresh(u) * q ^ (ν / 2)`. -/
def maLiuWenMu {F : Type*} [SeminormedAddCommGroup F] (τ c₀ ν q : ℝ) (u : F) : ℝ :=
  maLiuWenThresh τ c₀ q u * fanYuanMu q ν

/-- Defining formula for `maLiuWenMu`. -/
theorem maLiuWenMu_def {F : Type*} [SeminormedAddCommGroup F] (τ c₀ ν q : ℝ) (u : F) :
    maLiuWenMu τ c₀ ν q u = maLiuWenThresh τ c₀ q u * fanYuanMu q ν := (rfl)

/-- Strict positivity of `fanYuanMu q ν` when `0 < q`. -/
theorem fanYuanMu_pos_of_pos {q : ℝ} (hq : 0 < q) (ν : ℝ) : 0 < fanYuanMu q ν :=
  Real.rpow_pos_of_pos hq (ν / 2)

/-- Strict positivity of `maLiuWenMu τ c₀ ν q u` when `0 < τ` and `0 < q`. -/
theorem maLiuWenMu_pos_of_pos {F : Type*} [SeminormedAddCommGroup F] {τ q : ℝ}
    (hτ : 0 < τ) (hq : 0 < q) (c₀ ν : ℝ) (u : F) :
    0 < maLiuWenMu τ c₀ ν q u := by
  rw [maLiuWenMu_def, maLiuWenThresh_def]
  have hfy := fanYuanMu_pos_of_pos hq ν
  split_ifs <;> positivity

/-- For `1 ≤ τ` and `0 ≤ q`, the Ma–Liu–Wen parameter dominates the Fan–Yuan parameter. -/
theorem maLiuWenMu_ge_fanYuanMu {F : Type*} [SeminormedAddCommGroup F] {τ q : ℝ}
    (hτ : 1 ≤ τ) (hq : 0 ≤ q) (c₀ ν : ℝ) (u : F) :
    fanYuanMu q ν ≤ maLiuWenMu τ c₀ ν q u := by
  rw [maLiuWenMu_def, maLiuWenThresh_def]
  have hnn : 0 ≤ fanYuanMu q ν := Real.rpow_nonneg hq (ν / 2)
  split_ifs
  · nlinarith
  · simp

/-- Non-degenerate `Fin 2` complex witness verifying `hasFDerivAt_agmObj_comp`,
`hasFDerivAt_ipmObj_comp`, `hasFDerivAt_igmObj_comp`, `lmOp_bijective`,
`marquardtOp_bijective_of_col_ne_zero`, and `repairedSecondOrderStep_spec`. -/
theorem secondOrder_witness :
    let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      diagMulCLM ![2, 3]
    let f : Fin 2 → ℝ := ![4, 9]
    let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    let J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := jacIGM A u
    let H : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      lmEquiv J (by norm_num : (0 : ℝ) < 1 / 2)
    (∀ t : Fin 2, A u t ≠ 0) ∧
      HasFDerivAt (fun x ↦ agmObj f (A x)) (innerSL ℝ (gradAGM A f u)) u ∧
      HasFDerivAt (fun x ↦ ipmObj f (A x)) (innerSL ℝ (gradIPM A f u)) u ∧
      HasFDerivAt (fun x ↦ igmObj f (A x)) (innerSL ℝ (gradIGM A f u)) u ∧
      Function.Bijective (lmOp J (1 / 2 : ℝ)) ∧
      Function.Bijective (marquardtOp J 1) ∧
      H (repairedSecondOrderStep H (gradIGM A f u) u - u) = -gradIGM A f u := by
  intro A f u J H
  have hu : ∀ t : Fin 2, A u t ≠ 0 := by
    intro t
    fin_cases t
    · simp [A, u]
    · simp [A, u, Complex.I_ne_zero]
  have hcol : ∀ j : Fin 2, J (EuclideanSpace.single j 1) ≠ 0 := by
    intro j hzero
    have hcoord := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x j) hzero
    fin_cases j
    · simp [J, A, u, jacIGM_apply] at hcoord
    · simp [J, A, u, jacIGM_apply, Complex.I_ne_zero] at hcoord
  exact ⟨hu,
    hasFDerivAt_agmObj_comp A f hu,
    hasFDerivAt_ipmObj_comp A f hu,
    hasFDerivAt_igmObj_comp A f u,
    lmOp_bijective J (by norm_num),
    marquardtOp_bijective_of_col_ne_zero J (by norm_num) hcol,
    repairedSecondOrderStep_spec H (gradIGM A f u) u⟩

end SecondOrderStepAndDamping

end Papers.arxiv_2211_06619
