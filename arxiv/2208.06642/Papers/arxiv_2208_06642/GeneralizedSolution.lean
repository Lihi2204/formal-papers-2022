module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Deniz, Adnan Rashid, Osman Hasan,
   Sofiène Tahar, "On the Formalization of the Heat Conduction Problem in HOL",
   arXiv:2208.06642, https://arxiv.org/abs/2208.06642. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_06642.HeatEquation
public import Papers.arxiv_2208_06642.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Generalized Fourier Sine Series Solution and Convergence

Second part of Section 5 (`main.tex:406-506`) of Deniz, Rashid, Hasan, and Tahar,
*On the Formalization of the Heat Conduction Problem in HOL* (`arXiv:2208.06642`).

This module defines the Fourier sine coefficients (`fourierSineCoefficient`, Definition 13, `d13`),
the generalized heat-equation series solution (`heatSolution`, Definition 14, `d14`), and the
dominating sequence `M_w` (`heatSolutionBound`, `main.tex:453`). It proves Lemma 1
(`summable_heatSolutionBound`, `THM:sum_bound`), Lemma 2 (`summable_heatSolution`, `THM:sum_gen`),
and Theorem 10 (`convergence_heatSolution`, `THM:conv_gen`), together with unconditional termwise
differentiation, homogeneous Dirichlet boundary conditions, and PDE satisfaction for arbitrary
integrable initial data `f` on `[0, L]` with `0 < L`, `0 < c`, `0 < t`.
-/

public section

namespace Papers.arxiv_2208_06642

open MeasureTheory

/-- Definition 13 (`d13`, `main.tex:421-427`): `w`-th Fourier sine coefficient
`(2 / L) * ∫ x in 0..L, f x * sin (w * π * x / L)` of `f` on `[0, L]`. -/
noncomputable def fourierSineCoefficient (f : ℝ → ℝ) (w : ℕ) (L : ℝ) : ℝ :=
  2 / L * ∫ x in (0 : ℝ)..L, f x * Real.sin ((w : ℝ) * Real.pi * x / L)

/-- Formula for `fourierSineCoefficient`. -/
theorem fourierSineCoefficient_eq (f : ℝ → ℝ) (w : ℕ) (L : ℝ) :
    fourierSineCoefficient f w L =
      2 / L * ∫ x in (0 : ℝ)..L, f x * Real.sin ((w : ℝ) * Real.pi * x / L) := by
  rw [fourierSineCoefficient]

/-- The `w`-th summand of the generalized Fourier sine series solution (Equation (17),
`main.tex:432`). -/
noncomputable def heatSolutionTerm (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) : ℝ :=
  fourierSineCoefficient f w L *
    Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
    Real.sin ((w : ℝ) * Real.pi * x / L)

/-- Formula for `heatSolutionTerm`. -/
theorem heatSolutionTerm_eq (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) :
    heatSolutionTerm f x t c L w =
      fourierSineCoefficient f w L *
        Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
        Real.sin ((w : ℝ) * Real.pi * x / L) := by
  rw [heatSolutionTerm]

/-- Definition 14 (`d14`, `main.tex:437-444`): generalized infinite-series solution of the
one-dimensional heat equation on `[0, L]`. -/
noncomputable def heatSolution (f : ℝ → ℝ) (x t c L : ℝ) : ℝ :=
  realInfsum (Set.Ici 1) (heatSolutionTerm f x t c L)

/-- Formula for `heatSolution`. -/
theorem heatSolution_eq (f : ℝ → ℝ) (x t c L : ℝ) :
    heatSolution f x t c L = realInfsum (Set.Ici 1) (heatSolutionTerm f x t c L) := by
  rw [heatSolution]

/-- Dominating sequence `M_w = (2 / L) * (∫ x in 0..L, |f x|) * exp (-c * (w * π / L)^2 * t)`
from `main.tex:453`. -/
noncomputable def heatSolutionBound (f : ℝ → ℝ) (c L t : ℝ) (w : ℕ) : ℝ :=
  2 / L * (∫ x in (0 : ℝ)..L, |f x|) *
    Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t)

/-- Formula for `heatSolutionBound`. -/
theorem heatSolutionBound_eq (f : ℝ → ℝ) (c L t : ℝ) (w : ℕ) :
    heatSolutionBound f c L t w =
      2 / L * (∫ x in (0 : ℝ)..L, |f x|) *
        Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) := by
  rw [heatSolutionBound]

/-- Termwise time derivative of `heatSolutionTerm` (summand of Theorem 11, `main.tex:517-519`). -/
noncomputable def heatSolutionTimeDerivTerm (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) : ℝ :=
  -c * ((w : ℝ) * Real.pi / L) ^ 2 * fourierSineCoefficient f w L *
    Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
    Real.sin ((w : ℝ) * Real.pi * x / L)

/-- Formula for `heatSolutionTimeDerivTerm`. -/
theorem heatSolutionTimeDerivTerm_eq (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) :
    heatSolutionTimeDerivTerm f x t c L w =
      -c * ((w : ℝ) * Real.pi / L) ^ 2 * fourierSineCoefficient f w L *
        Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
        Real.sin ((w : ℝ) * Real.pi * x / L) := by
  rw [heatSolutionTimeDerivTerm]

/-- Termwise first spatial derivative of `heatSolutionTerm` (summand of Theorem 12,
`main.tex:539-541`). -/
noncomputable def heatSolutionSpaceDerivTerm (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) : ℝ :=
  fourierSineCoefficient f w L *
    Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
    ((w : ℝ) * Real.pi / L) *
    Real.cos ((w : ℝ) * Real.pi * x / L)

/-- Formula for `heatSolutionSpaceDerivTerm`. -/
theorem heatSolutionSpaceDerivTerm_eq (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) :
    heatSolutionSpaceDerivTerm f x t c L w =
      fourierSineCoefficient f w L *
        Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
        ((w : ℝ) * Real.pi / L) *
        Real.cos ((w : ℝ) * Real.pi * x / L) := by
  rw [heatSolutionSpaceDerivTerm]

/-- Termwise second spatial derivative of `heatSolutionTerm` (summand of Theorem 13,
`main.tex:563-565`). -/
noncomputable def heatSolutionSpaceSecondDerivTerm (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) : ℝ :=
  fourierSineCoefficient f w L *
    Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
    ((w : ℝ) * Real.pi / L) ^ 2 *
    (-Real.sin ((w : ℝ) * Real.pi * x / L))

/-- Formula for `heatSolutionSpaceSecondDerivTerm`. -/
theorem heatSolutionSpaceSecondDerivTerm_eq (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) :
    heatSolutionSpaceSecondDerivTerm f x t c L w =
      fourierSineCoefficient f w L *
        Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
        ((w : ℝ) * Real.pi / L) ^ 2 *
        (-Real.sin ((w : ℝ) * Real.pi * x / L)) := by
  rw [heatSolutionSpaceSecondDerivTerm]

/-- Summability of `w^k * exp (-α * w^2)` over `w : ℕ` for any `k : ℕ` and `α > 0`. -/
theorem summable_pow_mul_exp_neg_mul_sq (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun w : ℕ ↦ (w : ℝ) ^ k * Real.exp (-α * (w : ℝ) ^ 2)) := by
  set β : ℝ := α / 2
  have hβ : 0 < β := half_pos hα
  have hr_nonneg : 0 ≤ Real.exp (-β) := (Real.exp_pos (-β)).le
  have hr_lt_one : Real.exp (-β) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hgeom : Summable (fun w : ℕ ↦ ((k.factorial : ℝ) / β ^ k) * (Real.exp (-β)) ^ w) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left ((k.factorial : ℝ) / β ^ k)
  refine Summable.of_nonneg_of_le (fun w ↦ by positivity) (fun w ↦ ?_) hgeom
  have hpow : (β * (w : ℝ)) ^ k / (k.factorial : ℝ) ≤ Real.exp (β * (w : ℝ)) :=
    Real.pow_div_factorial_le_exp (β * (w : ℝ)) (by positivity) k
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hβk_pos : 0 < β ^ k := pow_pos hβ k
  have hwk : (w : ℝ) ^ k ≤ ((k.factorial : ℝ) / β ^ k) * Real.exp (β * (w : ℝ)) := by
    have h1 : β ^ k * (w : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp (β * (w : ℝ)) := by
      have hmul := (div_le_iff₀ hfact_pos).mp hpow
      rw [mul_pow] at hmul
      linarith
    calc
      (w : ℝ) ^ k = (β ^ k * (w : ℝ) ^ k) / β ^ k := by
        field_simp [hβk_pos.ne']
      _ ≤ ((k.factorial : ℝ) * Real.exp (β * (w : ℝ))) / β ^ k := by
        exact div_le_div_of_nonneg_right h1 hβk_pos.le
      _ = ((k.factorial : ℝ) / β ^ k) * Real.exp (β * (w : ℝ)) := by ring
  have hw_le_sq : (w : ℝ) ≤ (w : ℝ) ^ 2 := by
    have hnat : w ≤ w ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) w
    exact_mod_cast hnat
  have hexp_le :
      Real.exp (β * (w : ℝ)) * Real.exp (-α * (w : ℝ) ^ 2) ≤ (Real.exp (-β)) ^ w := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : β * (w : ℝ) + -α * (w : ℝ) ^ 2 ≤ -β * (w : ℝ) ^ 2 := by
      have hsub : β * (w : ℝ) ≤ β * (w : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hw_le_sq hβ.le
      have hαw : α * (w : ℝ) ^ 2 = 2 * (β * (w : ℝ) ^ 2) := by
        simp only [β]
        ring
      linarith
    have h2 : -β * (w : ℝ) ^ 2 ≤ -β * (w : ℝ) := by
      nlinarith
    linarith
  calc
    (w : ℝ) ^ k * Real.exp (-α * (w : ℝ) ^ 2)
      ≤ (((k.factorial : ℝ) / β ^ k) * Real.exp (β * (w : ℝ))) *
          Real.exp (-α * (w : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hwk (Real.exp_pos _).le
    _ = ((k.factorial : ℝ) / β ^ k) *
          (Real.exp (β * (w : ℝ)) * Real.exp (-α * (w : ℝ) ^ 2)) := by ring
    _ ≤ ((k.factorial : ℝ) / β ^ k) * (Real.exp (-β)) ^ w :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- Uniform bound on Fourier sine coefficients (Equations (18)–(20), `main.tex:455-458`):
`|fourierSineCoefficient f w L| ≤ (2 / L) * ∫ x in 0..L, |f x|`. -/
theorem abs_fourierSineCoefficient_le (f : ℝ → ℝ) (w : ℕ) {L : ℝ} (hL : 0 < L)
    (hf : IntervalIntegrable f volume 0 L) :
    |fourierSineCoefficient f w L| ≤ 2 / L * ∫ x in (0 : ℝ)..L, |f x| := by
  rw [fourierSineCoefficient_eq, abs_mul, abs_of_pos (div_pos two_pos hL)]
  apply mul_le_mul_of_nonneg_left _ (div_pos two_pos hL).le
  have hcont : Continuous (fun x : ℝ ↦ Real.sin ((w : ℝ) * Real.pi * x / L)) := by
    fun_prop
  have hprod : IntervalIntegrable (fun x ↦ f x * Real.sin ((w : ℝ) * Real.pi * x / L)) volume 0 L :=
    hf.mul_continuousOn hcont.continuousOn
  calc
    |∫ x in (0 : ℝ)..L, f x * Real.sin ((w : ℝ) * Real.pi * x / L)|
      ≤ ∫ x in (0 : ℝ)..L, |f x * Real.sin ((w : ℝ) * Real.pi * x / L)| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ x in (0 : ℝ)..L, |f x| := by
        refine intervalIntegral.integral_mono_on hL.le hprod.abs hf.abs fun x _ ↦ ?_
        rw [abs_mul]
        calc
          |f x| * |Real.sin ((w : ℝ) * Real.pi * x / L)| ≤ |f x| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |f x| := mul_one _

/-- Termwise bound `|u_w(x, t)| ≤ M_w` (Equation (18), `main.tex:449`). -/
theorem abs_heatSolutionTerm_le_bound (f : ℝ → ℝ) (x t c : ℝ) {L : ℝ} (w : ℕ)
    (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L) :
    |heatSolutionTerm f x t c L w| ≤ heatSolutionBound f c L t w := by
  rw [heatSolutionTerm_eq, heatSolutionBound_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcoeff := abs_fourierSineCoefficient_le f w hL hf
  calc
    |fourierSineCoefficient f w L| * Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
        |Real.sin ((w : ℝ) * Real.pi * x / L)|
      ≤ (2 / L * ∫ y in (0 : ℝ)..L, |f y|) *
          Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) * 1 := by
        apply mul_le_mul _ (Real.abs_sin_le_one _) (abs_nonneg _)
        · exact mul_nonneg (le_trans (abs_nonneg _) hcoeff) (Real.exp_pos _).le
        · exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = 2 / L * (∫ y in (0 : ℝ)..L, |f y|) *
          Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) := by ring

/-- Unconditional Mathlib `Summable` for `heatSolutionBound` over `ℕ`. -/
theorem summable_heatSolutionBound_nat (f : ℝ → ℝ) {c L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) :
    Summable (heatSolutionBound f c L t) := by
  set α : ℝ := c * (Real.pi / L) ^ 2 * t
  have hα : 0 < α := by
    have : 0 < Real.pi / L := div_pos Real.pi_pos hL
    positivity
  have hbase : Summable (fun w : ℕ ↦ Real.exp (-α * (w : ℝ) ^ 2)) := by
    simpa only [pow_zero, one_mul] using summable_pow_mul_exp_neg_mul_sq 0 hα
  have heq :
      heatSolutionBound f c L t =
        fun w : ℕ ↦ (2 / L * ∫ x in (0 : ℝ)..L, |f x|) * Real.exp (-α * (w : ℝ) ^ 2) := by
    ext w
    rw [heatSolutionBound_eq]
    congr 1
    congr 1
    simp only [α]
    ring
  rw [heq]
  exact hbase.mul_left _

/-- Lemma 1 (`THM:sum_bound` / `l1`, `main.tex:476-489`): summability of the upper bound `M_w`
over `w ≥ 1` whenever `0 < L`, `0 < t`, and `0 < c`. -/
theorem summable_heatSolutionBound (f : ℝ → ℝ) (c L t : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) :
    RealSummable (Set.Ici 1) (heatSolutionBound f c L t) :=
  RealSummable.of_summable ((summable_heatSolutionBound_nat f hL ht hc).indicator (Set.Ici 1))

/-- Unconditional Mathlib `Summable` for `heatSolutionTerm` over `ℕ`. -/
theorem summable_heatSolutionTerm_nat (f : ℝ → ℝ) (x : ℝ) {c L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    Summable (heatSolutionTerm f x t c L) :=
  Summable.of_norm_bounded (summable_heatSolutionBound_nat f hL ht hc) fun w ↦ by
    simpa only [Real.norm_eq_abs] using abs_heatSolutionTerm_le_bound f x t c w hL hf

/-- Lemma 2 (`THM:sum_gen` / `l2`, `main.tex:492-504`): summability of the generalized solution
series over `w ≥ 1` for integrable initial data `f` and `0 < L`, `0 < t`, `0 < c`. -/
theorem summable_heatSolution (f : ℝ → ℝ) (x c L t : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    RealSummable (Set.Ici 1) (heatSolutionTerm f x t c L) :=
  RealSummable.of_summable ((summable_heatSolutionTerm_nat f x hL ht hc hf).indicator (Set.Ici 1))

/-- Theorem 10 (`THM:conv_gen` / `t10`, `main.tex:461-474`): convergence of the generalized
Fourier sine series to `heatSolution f x t c L`. -/
theorem convergence_heatSolution (f : ℝ → ℝ) (x c L t : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    RealSums (Set.Ici 1) (heatSolutionTerm f x t c L) (heatSolution f x t c L) := by
  rw [heatSolution_eq]
  exact (summable_heatSolution f x c L t hL ht hc hf).realSums_realInfsum

/-- Left homogeneous Dirichlet boundary condition `u(0, t) = 0` (Equation (3), `main.tex:189`). -/
theorem heatSolution_left_boundary (f : ℝ → ℝ) (t c L : ℝ) :
    heatSolution f 0 t c L = 0 := by
  rw [heatSolution_eq]
  have hzero : heatSolutionTerm f 0 t c L = fun _ ↦ 0 := by
    ext w
    simp [heatSolutionTerm_eq]
  rw [hzero, realInfsum_zero]

/-- Right homogeneous Dirichlet boundary condition `u(L, t) = 0` for `L ≠ 0` (Equation (4),
`main.tex:193`). -/
theorem heatSolution_right_boundary (f : ℝ → ℝ) (t c L : ℝ) (hL : L ≠ 0) :
    heatSolution f L t c L = 0 := by
  rw [heatSolution_eq]
  have hzero : heatSolutionTerm f L t c L = fun _ ↦ 0 := by
    ext w
    rw [heatSolutionTerm_eq]
    have harg : (w : ℝ) * Real.pi * L / L = (w : ℝ) * Real.pi := by
      field_simp [hL]
    rw [harg, Real.sin_nat_mul_pi, mul_zero]
  rw [hzero, realInfsum_zero]

/-- Termwise time derivative of `heatSolutionTerm`. -/
private theorem hasDerivAt_heatSolutionTerm_time (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) :
    HasDerivAt (fun τ ↦ heatSolutionTerm f x τ c L w)
      (heatSolutionTimeDerivTerm f x t c L w) t := by
  have hmul : HasDerivAt (fun τ ↦ -c * ((w : ℝ) * Real.pi / L) ^ 2 * τ)
      (-c * ((w : ℝ) * Real.pi / L) ^ 2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-c * ((w : ℝ) * Real.pi / L) ^ 2)
  have hexp :
      HasDerivAt (fun τ ↦ fourierSineCoefficient f w L *
          Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * τ) *
          Real.sin ((w : ℝ) * Real.pi * x / L))
        (fourierSineCoefficient f w L *
          (Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
            (-c * ((w : ℝ) * Real.pi / L) ^ 2)) *
          Real.sin ((w : ℝ) * Real.pi * x / L)) t :=
    ((hmul.exp).const_mul (fourierSineCoefficient f w L)).mul_const _
  have hfn : (fun τ ↦ heatSolutionTerm f x τ c L w) =
      fun τ ↦ fourierSineCoefficient f w L *
        Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * τ) *
        Real.sin ((w : ℝ) * Real.pi * x / L) := by
    ext τ
    exact heatSolutionTerm_eq f x τ c L w
  rw [hfn, heatSolutionTimeDerivTerm_eq]
  convert hexp using 1
  ring

/-- Termwise first spatial derivative of `heatSolutionTerm`. -/
private theorem hasDerivAt_heatSolutionTerm_space (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) :
    HasDerivAt (fun y ↦ heatSolutionTerm f y t c L w)
      (heatSolutionSpaceDerivTerm f x t c L w) x := by
  have hmul : HasDerivAt (fun y ↦ (w : ℝ) * Real.pi / L * y) ((w : ℝ) * Real.pi / L) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((w : ℝ) * Real.pi / L)
  have hsin :
      HasDerivAt (fun y ↦ fourierSineCoefficient f w L *
          Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
          Real.sin ((w : ℝ) * Real.pi / L * y))
        (fourierSineCoefficient f w L *
          Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
          (Real.cos ((w : ℝ) * Real.pi / L * x) * ((w : ℝ) * Real.pi / L))) x :=
    (hmul.sin).const_mul _
  have hfn : (fun y ↦ heatSolutionTerm f y t c L w) =
      fun y ↦ fourierSineCoefficient f w L *
        Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
        Real.sin ((w : ℝ) * Real.pi / L * y) := by
    ext y
    rw [heatSolutionTerm_eq]
    have harg : (w : ℝ) * Real.pi * y / L = (w : ℝ) * Real.pi / L * y := by ring
    rw [harg]
  rw [hfn, heatSolutionSpaceDerivTerm_eq]
  have hargx : (w : ℝ) * Real.pi * x / L = (w : ℝ) * Real.pi / L * x := by ring
  rw [hargx]
  convert hsin using 1
  ring

/-- Termwise spatial derivative of `heatSolutionSpaceDerivTerm`. -/
private theorem hasDerivAt_heatSolutionSpaceDerivTerm_space (f : ℝ → ℝ) (x t c L : ℝ) (w : ℕ) :
    HasDerivAt (fun y ↦ heatSolutionSpaceDerivTerm f y t c L w)
      (heatSolutionSpaceSecondDerivTerm f x t c L w) x := by
  have hmul : HasDerivAt (fun y ↦ (w : ℝ) * Real.pi / L * y) ((w : ℝ) * Real.pi / L) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((w : ℝ) * Real.pi / L)
  have hcos :
      HasDerivAt (fun y ↦ fourierSineCoefficient f w L *
          Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
          ((w : ℝ) * Real.pi / L) *
          Real.cos ((w : ℝ) * Real.pi / L * y))
        (fourierSineCoefficient f w L *
          Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
          ((w : ℝ) * Real.pi / L) *
          (-Real.sin ((w : ℝ) * Real.pi / L * x) * ((w : ℝ) * Real.pi / L))) x :=
    (hmul.cos).const_mul _
  have hfn : (fun y ↦ heatSolutionSpaceDerivTerm f y t c L w) =
      fun y ↦ fourierSineCoefficient f w L *
        Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * t) *
        ((w : ℝ) * Real.pi / L) *
        Real.cos ((w : ℝ) * Real.pi / L * y) := by
    ext y
    rw [heatSolutionSpaceDerivTerm_eq]
    have harg : (w : ℝ) * Real.pi * y / L = (w : ℝ) * Real.pi / L * y := by ring
    rw [harg]
  rw [hfn, heatSolutionSpaceSecondDerivTerm_eq]
  have hargx : (w : ℝ) * Real.pi * x / L = (w : ℝ) * Real.pi / L * x := by ring
  rw [hargx]
  convert hcos using 1
  ring

/-- Unconditional summability of the termwise time-derivative series for `0 < L`, `0 < t`, `0 < c`,
and integrable initial data `f`. -/
theorem summable_heatSolutionTimeDerivTerm_nat (f : ℝ → ℝ) (x : ℝ) {c L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    Summable (heatSolutionTimeDerivTerm f x t c L) := by
  set M : ℝ := 2 / L * ∫ y in (0 : ℝ)..L, |f y|
  set α : ℝ := c * (Real.pi / L) ^ 2 * t
  have hα : 0 < α := by
    have : 0 < Real.pi / L := div_pos Real.pi_pos hL
    positivity
  have hdom : Summable (fun w : ℕ ↦ (c * (Real.pi / L) ^ 2 * M) *
      ((w : ℝ) ^ 2 * Real.exp (-α * (w : ℝ) ^ 2))) :=
    (summable_pow_mul_exp_neg_mul_sq 2 hα).mul_left _
  refine Summable.of_norm_bounded hdom fun w ↦ ?_
  rw [Real.norm_eq_abs, heatSolutionTimeDerivTerm_eq]
  have hcoeff := abs_fourierSineCoefficient_le f w hL hf
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) hcoeff
  have hrewrite :
      -c * ((w : ℝ) * Real.pi / L) ^ 2 * t = -α * (w : ℝ) ^ 2 := by
    simp only [α]
    ring
  rw [hrewrite, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hc,
    abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
  calc
    c * ((w : ℝ) * Real.pi / L) ^ 2 * |fourierSineCoefficient f w L| *
        Real.exp (-α * (w : ℝ) ^ 2) * |Real.sin ((w : ℝ) * Real.pi * x / L)|
      ≤ c * ((w : ℝ) * Real.pi / L) ^ 2 * M * Real.exp (-α * (w : ℝ) ^ 2) * 1 := by
        apply mul_le_mul _ (Real.abs_sin_le_one _) (abs_nonneg _)
        · positivity
        · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = (c * (Real.pi / L) ^ 2 * M) * ((w : ℝ) ^ 2 * Real.exp (-α * (w : ℝ) ^ 2)) := by ring

/-- Unconditional summability of the termwise first spatial derivative series. -/
theorem summable_heatSolutionSpaceDerivTerm_nat (f : ℝ → ℝ) (x : ℝ) {c L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    Summable (heatSolutionSpaceDerivTerm f x t c L) := by
  set M : ℝ := 2 / L * ∫ y in (0 : ℝ)..L, |f y|
  set α : ℝ := c * (Real.pi / L) ^ 2 * t
  have hα : 0 < α := by
    have : 0 < Real.pi / L := div_pos Real.pi_pos hL
    positivity
  have hdom : Summable (fun w : ℕ ↦ (M * (Real.pi / L)) *
      ((w : ℝ) ^ 1 * Real.exp (-α * (w : ℝ) ^ 2))) :=
    (summable_pow_mul_exp_neg_mul_sq 1 hα).mul_left _
  refine Summable.of_norm_bounded hdom fun w ↦ ?_
  rw [Real.norm_eq_abs, heatSolutionSpaceDerivTerm_eq]
  have hcoeff := abs_fourierSineCoefficient_le f w hL hf
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) hcoeff
  have hpi : 0 ≤ (w : ℝ) * Real.pi / L := by
    have := div_pos Real.pi_pos hL
    positivity
  have hrewrite :
      -c * ((w : ℝ) * Real.pi / L) ^ 2 * t = -α * (w : ℝ) ^ 2 := by
    simp only [α]
    ring
  rw [hrewrite, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hpi]
  calc
    |fourierSineCoefficient f w L| * Real.exp (-α * (w : ℝ) ^ 2) *
        ((w : ℝ) * Real.pi / L) * |Real.cos ((w : ℝ) * Real.pi * x / L)|
      ≤ M * Real.exp (-α * (w : ℝ) ^ 2) * ((w : ℝ) * Real.pi / L) * 1 := by
        apply mul_le_mul _ (Real.abs_cos_le_one _) (abs_nonneg _)
        · positivity
        · apply mul_le_mul_of_nonneg_right _ hpi
          exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = (M * (Real.pi / L)) * ((w : ℝ) ^ 1 * Real.exp (-α * (w : ℝ) ^ 2)) := by ring

/-- Unconditional summability of the termwise second spatial derivative series. -/
theorem summable_heatSolutionSpaceSecondDerivTerm_nat (f : ℝ → ℝ) (x : ℝ) {c L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    Summable (heatSolutionSpaceSecondDerivTerm f x t c L) := by
  set M : ℝ := 2 / L * ∫ y in (0 : ℝ)..L, |f y|
  set α : ℝ := c * (Real.pi / L) ^ 2 * t
  have hα : 0 < α := by
    have : 0 < Real.pi / L := div_pos Real.pi_pos hL
    positivity
  have hdom : Summable (fun w : ℕ ↦ (M * (Real.pi / L) ^ 2) *
      ((w : ℝ) ^ 2 * Real.exp (-α * (w : ℝ) ^ 2))) :=
    (summable_pow_mul_exp_neg_mul_sq 2 hα).mul_left _
  refine Summable.of_norm_bounded hdom fun w ↦ ?_
  rw [Real.norm_eq_abs, heatSolutionSpaceSecondDerivTerm_eq]
  have hcoeff := abs_fourierSineCoefficient_le f w hL hf
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) hcoeff
  have hrewrite :
      -c * ((w : ℝ) * Real.pi / L) ^ 2 * t = -α * (w : ℝ) ^ 2 := by
    simp only [α]
    ring
  rw [hrewrite, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sq_nonneg ((w : ℝ) * Real.pi / L)), abs_neg]
  calc
    |fourierSineCoefficient f w L| * Real.exp (-α * (w : ℝ) ^ 2) *
        ((w : ℝ) * Real.pi / L) ^ 2 * |Real.sin ((w : ℝ) * Real.pi * x / L)|
      ≤ M * Real.exp (-α * (w : ℝ) ^ 2) * ((w : ℝ) * Real.pi / L) ^ 2 * 1 := by
        apply mul_le_mul _ (Real.abs_sin_le_one _) (abs_nonneg _)
        · positivity
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = (M * (Real.pi / L) ^ 2) * ((w : ℝ) ^ 2 * Real.exp (-α * (w : ℝ) ^ 2)) := by ring

/-- Analytic time differentiation of `heatSolution` for arbitrary integrable initial data `f` on
`[0, L]` and `0 < L`, `0 < c`, `0 < t`. -/
theorem hasDerivAt_heatSolution_time (f : ℝ → ℝ) (x : ℝ) {c L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    HasDerivAt (fun τ ↦ heatSolution f x τ c L)
      (realInfsum (Set.Ici 1) (heatSolutionTimeDerivTerm f x t c L)) t := by
  set M : ℝ := 2 / L * ∫ y in (0 : ℝ)..L, |f y|
  set α : ℝ := c * (Real.pi / L) ^ 2 * (t / 2)
  have hα : 0 < α := by
    have : 0 < Real.pi / L := div_pos Real.pi_pos hL
    positivity
  let u : ℕ → ℝ := fun w ↦
    (c * (Real.pi / L) ^ 2 * M) * ((w : ℝ) ^ 2 * Real.exp (-α * (w : ℝ) ^ 2))
  have hu : Summable u := (summable_pow_mul_exp_neg_mul_sq 2 hα).mul_left _
  let g : ℕ → ℝ → ℝ := fun w τ ↦ (Set.Ici 1).indicator (heatSolutionTerm f x τ c L) w
  let g' : ℕ → ℝ → ℝ := fun w τ ↦ (Set.Ici 1).indicator (heatSolutionTimeDerivTerm f x τ c L) w
  have hg : ∀ w τ, τ ∈ Set.Ioi (t / 2) → HasDerivAt (g w) (g' w τ) τ := by
    intro w τ _
    by_cases hw : w ∈ Set.Ici 1
    · have hge : g w = fun s ↦ heatSolutionTerm f x s c L w := by
        ext s
        simp [g, hw]
      rw [hge]
      simpa [g', hw] using hasDerivAt_heatSolutionTerm_time f x τ c L w
    · have hge : g w = fun _ ↦ 0 := by
        ext s
        simp [g, hw]
      rw [hge]
      simpa [g', hw] using hasDerivAt_const τ (0 : ℝ)
  have hg' : ∀ w τ, τ ∈ Set.Ioi (t / 2) → ‖g' w τ‖ ≤ u w := by
    intro w τ hτ
    have hcoeff := abs_fourierSineCoefficient_le f w hL hf
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) hcoeff
    by_cases hw : w ∈ Set.Ici 1
    · simp only [g', hw, Set.indicator_of_mem, Real.norm_eq_abs, heatSolutionTimeDerivTerm_eq]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hc,
        abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      have hexp :
          Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * τ) ≤ Real.exp (-α * (w : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hτ' : t / 2 < τ := hτ
        have hsq : 0 ≤ ((w : ℝ) * Real.pi / L) ^ 2 := sq_nonneg _
        have hmul_le :
            c * ((w : ℝ) * Real.pi / L) ^ 2 * (t / 2) ≤
              c * ((w : ℝ) * Real.pi / L) ^ 2 * τ :=
          mul_le_mul_of_nonneg_left hτ'.le (mul_nonneg hc.le hsq)
        have hlhs : c * ((w : ℝ) * Real.pi / L) ^ 2 * (t / 2) = α * (w : ℝ) ^ 2 := by
          simp only [α]
          ring
        linarith
      calc
        c * ((w : ℝ) * Real.pi / L) ^ 2 * |fourierSineCoefficient f w L| *
            Real.exp (-c * ((w : ℝ) * Real.pi / L) ^ 2 * τ) *
            |Real.sin ((w : ℝ) * Real.pi * x / L)|
          ≤ c * ((w : ℝ) * Real.pi / L) ^ 2 * M * Real.exp (-α * (w : ℝ) ^ 2) * 1 := by
            apply mul_le_mul _ (Real.abs_sin_le_one _) (abs_nonneg _)
            · positivity
            · apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
              exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
        _ = u w := by
            simp only [u]
            ring
    · simp only [g', Set.indicator_of_notMem hw, norm_zero, u]
      positivity
  have ht_mem : t ∈ Set.Ioi (t / 2) := Set.mem_Ioi.mpr (by linarith)
  have htsum_deriv : HasDerivAt (fun τ ↦ ∑' w : ℕ, g w τ) (∑' w : ℕ, g' w t) t :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' ht_mem
      ((summable_heatSolutionTerm_nat f x hL ht hc hf).indicator (Set.Ici 1)) ht_mem
  have hval :
      (fun τ ↦ heatSolution f x τ c L) =ᶠ[nhds t] (fun τ ↦ ∑' w : ℕ, g w τ) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) < t from ht)] with τ hτ
    rw [heatSolution_eq, realInfsum_eq_tsum
      ((summable_heatSolutionTerm_nat f x hL hτ hc hf).indicator (Set.Ici 1))]
  have hderiv_val :
      realInfsum (Set.Ici 1) (heatSolutionTimeDerivTerm f x t c L) = ∑' w : ℕ, g' w t :=
    realInfsum_eq_tsum ((summable_heatSolutionTimeDerivTerm_nat f x hL ht hc hf).indicator _)
  rw [hderiv_val]
  exact htsum_deriv.congr_of_eventuallyEq hval

/-- Analytic first spatial differentiation of `heatSolution` for arbitrary integrable initial data
`f` on `[0, L]` and `0 < L`, `0 < c`, `0 < t`. -/
theorem hasDerivAt_heatSolution_space (f : ℝ → ℝ) (x : ℝ) {c L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    HasDerivAt (fun y ↦ heatSolution f y t c L)
      (realInfsum (Set.Ici 1) (heatSolutionSpaceDerivTerm f x t c L)) x := by
  set M : ℝ := 2 / L * ∫ y in (0 : ℝ)..L, |f y|
  set α : ℝ := c * (Real.pi / L) ^ 2 * t
  have hα : 0 < α := by
    have : 0 < Real.pi / L := div_pos Real.pi_pos hL
    positivity
  let u : ℕ → ℝ := fun w ↦ (M * (Real.pi / L)) * ((w : ℝ) ^ 1 * Real.exp (-α * (w : ℝ) ^ 2))
  have hu : Summable u := (summable_pow_mul_exp_neg_mul_sq 1 hα).mul_left _
  let g : ℕ → ℝ → ℝ := fun w y ↦ (Set.Ici 1).indicator (heatSolutionTerm f y t c L) w
  let g' : ℕ → ℝ → ℝ := fun w y ↦ (Set.Ici 1).indicator (heatSolutionSpaceDerivTerm f y t c L) w
  have hg : ∀ w y, HasDerivAt (g w) (g' w y) y := by
    intro w y
    by_cases hw : w ∈ Set.Ici 1
    · have hge : g w = fun z ↦ heatSolutionTerm f z t c L w := by
        ext z
        simp [g, hw]
      rw [hge]
      simpa [g', hw] using hasDerivAt_heatSolutionTerm_space f y t c L w
    · have hge : g w = fun _ ↦ 0 := by
        ext z
        simp [g, hw]
      rw [hge]
      simpa [g', hw] using hasDerivAt_const y (0 : ℝ)
  have hg' : ∀ w y, ‖g' w y‖ ≤ u w := by
    intro w y
    have hcoeff := abs_fourierSineCoefficient_le f w hL hf
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) hcoeff
    have hpi : 0 ≤ (w : ℝ) * Real.pi / L := by
      have := div_pos Real.pi_pos hL
      positivity
    by_cases hw : w ∈ Set.Ici 1
    · simp only [g', hw, Set.indicator_of_mem, Real.norm_eq_abs, heatSolutionSpaceDerivTerm_eq]
      have hrewrite : -c * ((w : ℝ) * Real.pi / L) ^ 2 * t = -α * (w : ℝ) ^ 2 := by
        simp only [α]
        ring
      rw [hrewrite, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hpi]
      calc
        |fourierSineCoefficient f w L| * Real.exp (-α * (w : ℝ) ^ 2) *
            ((w : ℝ) * Real.pi / L) * |Real.cos ((w : ℝ) * Real.pi * y / L)|
          ≤ M * Real.exp (-α * (w : ℝ) ^ 2) * ((w : ℝ) * Real.pi / L) * 1 := by
            apply mul_le_mul _ (Real.abs_cos_le_one _) (abs_nonneg _)
            · positivity
            · apply mul_le_mul_of_nonneg_right _ hpi
              exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
        _ = u w := by
            simp only [u]
            ring
    · simp only [g', Set.indicator_of_notMem hw, norm_zero, u]
      have := div_pos Real.pi_pos hL
      positivity
  have htsum_deriv : HasDerivAt (fun y ↦ ∑' w : ℕ, g w y) (∑' w : ℕ, g' w x) x :=
    hasDerivAt_tsum hu hg hg'
      ((summable_heatSolutionTerm_nat f x hL ht hc hf).indicator (Set.Ici 1)) x
  have hfn : (fun y ↦ heatSolution f y t c L) = fun y ↦ ∑' w : ℕ, g w y := by
    ext y
    rw [heatSolution_eq, realInfsum_eq_tsum
      ((summable_heatSolutionTerm_nat f y hL ht hc hf).indicator (Set.Ici 1))]
  have hderiv_val :
      realInfsum (Set.Ici 1) (heatSolutionSpaceDerivTerm f x t c L) = ∑' w : ℕ, g' w x :=
    realInfsum_eq_tsum ((summable_heatSolutionSpaceDerivTerm_nat f x hL ht hc hf).indicator _)
  rw [hfn, hderiv_val]
  exact htsum_deriv

/-- Analytic second spatial differentiation of `heatSolution` for arbitrary integrable initial data
`f` on `[0, L]` and `0 < L`, `0 < c`, `0 < t`. -/
theorem hasDerivAt_deriv_heatSolution_space (f : ℝ → ℝ) (x : ℝ) {c L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ heatSolution f z t c L) y)
      (realInfsum (Set.Ici 1) (heatSolutionSpaceSecondDerivTerm f x t c L)) x := by
  set M : ℝ := 2 / L * ∫ y in (0 : ℝ)..L, |f y|
  set α : ℝ := c * (Real.pi / L) ^ 2 * t
  have hα : 0 < α := by
    have : 0 < Real.pi / L := div_pos Real.pi_pos hL
    positivity
  let u : ℕ → ℝ := fun w ↦ (M * (Real.pi / L) ^ 2) * ((w : ℝ) ^ 2 * Real.exp (-α * (w : ℝ) ^ 2))
  have hu : Summable u := (summable_pow_mul_exp_neg_mul_sq 2 hα).mul_left _
  let g : ℕ → ℝ → ℝ := fun w y ↦ (Set.Ici 1).indicator (heatSolutionSpaceDerivTerm f y t c L) w
  let g' : ℕ → ℝ → ℝ :=
    fun w y ↦ (Set.Ici 1).indicator (heatSolutionSpaceSecondDerivTerm f y t c L) w
  have hg : ∀ w y, HasDerivAt (g w) (g' w y) y := by
    intro w y
    by_cases hw : w ∈ Set.Ici 1
    · have hge : g w = fun z ↦ heatSolutionSpaceDerivTerm f z t c L w := by
        ext z
        simp [g, hw]
      rw [hge]
      simpa [g', hw] using hasDerivAt_heatSolutionSpaceDerivTerm_space f y t c L w
    · have hge : g w = fun _ ↦ 0 := by
        ext z
        simp [g, hw]
      rw [hge]
      simpa [g', hw] using hasDerivAt_const y (0 : ℝ)
  have hg' : ∀ w y, ‖g' w y‖ ≤ u w := by
    intro w y
    have hcoeff := abs_fourierSineCoefficient_le f w hL hf
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) hcoeff
    by_cases hw : w ∈ Set.Ici 1
    · simp only [g', hw, Set.indicator_of_mem, Real.norm_eq_abs,
        heatSolutionSpaceSecondDerivTerm_eq]
      have hrewrite : -c * ((w : ℝ) * Real.pi / L) ^ 2 * t = -α * (w : ℝ) ^ 2 := by
        simp only [α]
        ring
      rw [hrewrite, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sq_nonneg ((w : ℝ) * Real.pi / L)), abs_neg]
      calc
        |fourierSineCoefficient f w L| * Real.exp (-α * (w : ℝ) ^ 2) *
            ((w : ℝ) * Real.pi / L) ^ 2 * |Real.sin ((w : ℝ) * Real.pi * y / L)|
          ≤ M * Real.exp (-α * (w : ℝ) ^ 2) * ((w : ℝ) * Real.pi / L) ^ 2 * 1 := by
            apply mul_le_mul _ (Real.abs_sin_le_one _) (abs_nonneg _)
            · positivity
            · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
        _ = u w := by
            simp only [u]
            ring
    · simp only [g', Set.indicator_of_notMem hw, norm_zero, u]
      positivity
  have htsum_deriv : HasDerivAt (fun y ↦ ∑' w : ℕ, g w y) (∑' w : ℕ, g' w x) x :=
    hasDerivAt_tsum hu hg hg'
      ((summable_heatSolutionSpaceDerivTerm_nat f x hL ht hc hf).indicator (Set.Ici 1)) x
  have hfn :
      (fun y ↦ deriv (fun z ↦ heatSolution f z t c L) y) = fun y ↦ ∑' w : ℕ, g w y := by
    ext y
    rw [(hasDerivAt_heatSolution_space f y hL ht hc hf).deriv, realInfsum_eq_tsum
      ((summable_heatSolutionSpaceDerivTerm_nat f y hL ht hc hf).indicator (Set.Ici 1))]
  have hderiv_val :
      realInfsum (Set.Ici 1) (heatSolutionSpaceSecondDerivTerm f x t c L) = ∑' w : ℕ, g' w x :=
    realInfsum_eq_tsum
      ((summable_heatSolutionSpaceSecondDerivTerm_nat f x hL ht hc hf).indicator _)
  rw [hfn, hderiv_val]
  exact htsum_deriv

/-- The generalized Fourier sine series `heatSolution` satisfies the one-dimensional homogeneous
heat equation (Equation (1)) for arbitrary integrable initial data `f` on `[0, L]` whenever
`0 < L`, `0 < c`, and `0 < t`. -/
theorem heatEquation_heatSolution (f : ℝ → ℝ) (x : ℝ) {c L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hc : 0 < c) (hf : IntervalIntegrable f volume 0 L) :
    HeatEquation (fun p ↦ heatSolution f p.1 p.2 c L) (x, t) c := by
  rw [heatEquation_iff, heatOperator_eq, iteratedDeriv_succ, iteratedDeriv_one]
  rw [(hasDerivAt_heatSolution_time f x hL ht hc hf).deriv,
    (hasDerivAt_deriv_heatSolution_space f x hL ht hc hf).deriv]
  have hsum_xx : RealSummable (Set.Ici 1) (heatSolutionSpaceSecondDerivTerm f x t c L) :=
    RealSummable.of_summable
      ((summable_heatSolutionSpaceSecondDerivTerm_nat f x hL ht hc hf).indicator (Set.Ici 1))
  rw [← hsum_xx.realInfsum_const_mul c]
  have heq :
      heatSolutionTimeDerivTerm f x t c L =
        fun w ↦ c * heatSolutionSpaceSecondDerivTerm f x t c L w := by
    ext w
    rw [heatSolutionTimeDerivTerm_eq, heatSolutionSpaceSecondDerivTerm_eq]
    ring
  rw [heq, sub_self]

end Papers.arxiv_2208_06642

end
