module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Calamai, Gennaro Infante, "On
   fourth order retarded equations with functional boundary conditions: a unified approach",
   arXiv:2209.04619, https://arxiv.org/abs/2209.04619, DOI:
   https://doi.org/10.3934/dcdss.2023006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2209_04619.Setting

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Green's Functions, Boundary Polynomials, Prolongations, and Fourth-Order BVPs

This module formalizes the Green's functions $k_j(t, s)$ ($j \in \{0, 1, 2, 3\}$), boundary basis
polynomials $\gamma_{j, i}(t)$ ($i \in \{0, 1, 2, 3\}$), $C^2([-r, 1], \mathbb{R})$ Heaviside lifts,
the $C^2$-prolongation $\widehat\psi_j$ of $\psi \in C^2([-r, 0], \mathbb{R})$, and the
$L^1([0, 1])$ Green integral operator solving $-u^{(4)} = y$ on $[0, 1]$ with
$u(0) = u'(0) = u''(0) = u^{(j)}(1) = 0$ from A. Calamai and G. Infante (`arXiv:2209.04619`).

## Main declarations

* `heaviside`, `heaviside_of_nonneg`, `heaviside_of_neg`, `heaviside_nonneg`:
  the right-continuous Heaviside step function $H(\tau) = \mathbf{1}_{\tau \ge 0}$.
* `boundaryCoeff`, `greenKernel`, `greenKernel_eq_sub_max_pow`,
  `continuous_greenKernel`, `greenKernel_nonneg`, `greenKernel_zero_left`,
  `greenKernel_zero_right`: the four Green's kernels $k_j(t, s)$ and unified formula.
* `boundaryPoly`, `contDiff_boundaryPoly`, `boundaryPoly_nonneg`,
  `boundaryPoly_three_one_pos`, `eqOn_zero_of_ae_hasDerivAt_iteratedDerivWithin_three_zero`,
  `eqOn_zero_of_iteratedDerivWithin_four_zero`, `eqOn_boundaryPoly_castSucc_of_solves`,
  `eqOn_boundaryPoly_three_of_solves`: boundary basis polynomials and BVP uniqueness.
* `greenKernelContDiff`, `boundaryKernelContDiff`, `prolongInitialDatum`,
  `greenKernelContDiff_mem_delayZeroCone`, `boundaryKernelContDiff_mem_delayZeroCone`,
  `prolongInitialDatum_nonneg`: $C^2([-r, 1], \mathbb{R})$ Heaviside lifts and $\widehat\psi_j$.
* `greenIntegral`, `contDiffOn_three_greenIntegral`, `contDiffOn_four_greenIntegral`,
  `neg_iteratedDerivWithin_four_greenIntegral`, `eqOn_greenIntegral_of_solves_ae_homogBVP`,
  `eqOn_greenIntegral_of_solves_homogBVP`: $L^1([0, 1])$ Green integral operator and BVP theory.
* `bc1Gamma3SourceTypo`, `not_solves_bc1_gamma3_source_typo`,
  `bc2GreenKernelSourceTypo`, `not_continuousOn_bc2GreenKernelSourceTypo`,
  `not_solves_homogBVP_bc2GreenKernelSourceTypo`: compiling disproofs of source discrepancies.

## Source correspondence

Corresponds to `main.tex`:
* **Section 3** (lines 205–285, ): realized by `j = 3`.
* **Section 3.1** (lines 362–553): unified approach for `j = 0, 1, 2`.

## Formalization Notes

* **Erratum 1** (`main.tex` line 490): for $j = 1$, the source prints
  $\gamma_3(t) = \frac{1}{2}t^3$, failing $u'(1) = 1$ (disproved in
  `not_solves_bc1_gamma3_source_typo`). Repaired to $\frac{1}{3}t^3$ in `boundaryPoly 1 3`.
* **Erratum 2** (`main.tex` line 513): for $j = 2$, the source prints upper branch
  $\frac{1}{6}t^3(1 - s)^2$, which is discontinuous and fails the BVP (disproved in
  `not_continuousOn_bc2GreenKernelSourceTypo`,
  `not_solves_homogBVP_bc2GreenKernelSourceTypo`). Repaired to $\frac{1}{6}t^3(1 - s)$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2209_04619

/-! ### Heaviside step function -/

section Heaviside

/-- The right-continuous Heaviside step function $H(\tau) = \mathbf{1}_{\tau \ge 0}$. -/
noncomputable def heaviside (τ : ℝ) : ℝ := if 0 ≤ τ then 1 else 0

/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def (τ : ℝ) : heaviside τ = if 0 ≤ τ then 1 else 0 := by rfl

@[simp, grind =]
theorem heaviside_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) : heaviside τ = 1 := by simp [heaviside, hτ]

@[simp, grind =]
theorem heaviside_of_neg {τ : ℝ} (hτ : τ < 0) : heaviside τ = 0 := by
  simp [heaviside, not_le.mpr hτ]

/-- Nonnegativity of `heaviside` on $\mathbb{R}$. -/
theorem heaviside_nonneg (τ : ℝ) : 0 ≤ heaviside τ := by
  rw [heaviside_def]; split_ifs <;> norm_num

end Heaviside

/-! ### Boundary coefficients and Green's kernels -/

section GreenKernel

/-- The boundary coefficient $c_j(s) = (1 - s)^{3 - j}$ for $j \in \{0, 1, 2, 3\}$. -/
def boundaryCoeff (j : Fin 4) (s : ℝ) : ℝ :=
  match j with | 0 => (1 - s) ^ 3 | 1 => (1 - s) ^ 2 | 2 => 1 - s | 3 => 1

/-- Definitional unfolding of `boundaryCoeff`. -/
theorem boundaryCoeff_def (j : Fin 4) (s : ℝ) :
    boundaryCoeff j s =
      match j with | 0 => (1 - s) ^ 3 | 1 => (1 - s) ^ 2 | 2 => 1 - s | 3 => 1 := by rfl

@[simp, grind =] theorem boundaryCoeff_zero (s : ℝ) : boundaryCoeff 0 s = (1 - s) ^ 3 := by rfl
@[simp, grind =] theorem boundaryCoeff_one (s : ℝ) : boundaryCoeff 1 s = (1 - s) ^ 2 := by rfl
@[simp, grind =] theorem boundaryCoeff_two (s : ℝ) : boundaryCoeff 2 s = 1 - s := by rfl
@[simp, grind =] theorem boundaryCoeff_three (s : ℝ) : boundaryCoeff 3 s = 1 := by rfl

/-- Nonnegativity of `boundaryCoeff j` on $[0, 1]$. -/
theorem boundaryCoeff_nonneg (j : Fin 4) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ boundaryCoeff j s := by
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  fin_cases j <;> [exact pow_nonneg hs1 3; exact pow_nonneg hs1 2; exact hs1; exact zero_le_one]

/-- Continuity of `boundaryCoeff j` on $\mathbb{R}$. -/
theorem continuous_boundaryCoeff (j : Fin 4) : Continuous (boundaryCoeff j) := by
  fin_cases j <;> (change Continuous (fun s ↦ boundaryCoeff _ s); dsimp [boundaryCoeff]; fun_prop)

/-- The Green's kernel $k_j(t, s)$ ($j \in \{0, 1, 2, 3\}$) for $-u^{(4)} = y$ on $[0, 1]$ with
$u(0) = u'(0) = u''(0) = u^{(j)}(1) = 0$ (with repaired upper branch $t^3(1 - s)/6$ for $j = 2$).
-/
noncomputable def greenKernel (j : Fin 4) (t s : ℝ) : ℝ :=
  match j with
  | 0 => if t ≤ s then t ^ 3 * (1 - s) ^ 3 / 6 else
      s * (1 - t) * (s ^ 2 * t ^ 2 - 3 * s * t ^ 2 + 3 * t ^ 2 + s ^ 2 * t - 3 * s * t + s ^ 2) / 6
  | 1 => if t ≤ s then t ^ 3 * (1 - s) ^ 2 / 6 else
      s * (s * t ^ 3 - 2 * t ^ 3 + 3 * t ^ 2 - 3 * s * t + s ^ 2) / 6
  | 2 => if t ≤ s then t ^ 3 * (1 - s) / 6 else
      s * (-t ^ 3 + 3 * t ^ 2 - 3 * s * t + s ^ 2) / 6
  | 3 => if t ≤ s then t ^ 3 / 6 else s * (3 * t ^ 2 - 3 * t * s + s ^ 2) / 6

/-- Definitional unfolding of `greenKernel`. -/
theorem greenKernel_def (j : Fin 4) (t s : ℝ) :
    greenKernel j t s = match j with
      | 0 => if t ≤ s then t ^ 3 * (1 - s) ^ 3 / 6 else s * (1 - t) *
          (s ^ 2 * t ^ 2 - 3 * s * t ^ 2 + 3 * t ^ 2 + s ^ 2 * t - 3 * s * t + s ^ 2) / 6
      | 1 => if t ≤ s then t ^ 3 * (1 - s) ^ 2 / 6 else
          s * (s * t ^ 3 - 2 * t ^ 3 + 3 * t ^ 2 - 3 * s * t + s ^ 2) / 6
      | 2 => if t ≤ s then t ^ 3 * (1 - s) / 6 else
          s * (-t ^ 3 + 3 * t ^ 2 - 3 * s * t + s ^ 2) / 6
      | 3 => if t ≤ s then t ^ 3 / 6 else s * (3 * t ^ 2 - 3 * t * s + s ^ 2) / 6 := by rfl

/-- Explicit piecewise formula for `greenKernel 0`. -/
theorem greenKernel_zero (t s : ℝ) :
    greenKernel 0 t s = if t ≤ s then t ^ 3 * (1 - s) ^ 3 / 6 else s * (1 - t) *
      (s ^ 2 * t ^ 2 - 3 * s * t ^ 2 + 3 * t ^ 2 + s ^ 2 * t - 3 * s * t + s ^ 2) / 6 := by rfl

/-- Explicit piecewise formula for `greenKernel 1`. -/
theorem greenKernel_one (t s : ℝ) :
    greenKernel 1 t s = if t ≤ s then t ^ 3 * (1 - s) ^ 2 / 6 else
      s * (s * t ^ 3 - 2 * t ^ 3 + 3 * t ^ 2 - 3 * s * t + s ^ 2) / 6 := by rfl

/-- Explicit piecewise formula for `greenKernel 2`. -/
theorem greenKernel_two (t s : ℝ) :
    greenKernel 2 t s = if t ≤ s then t ^ 3 * (1 - s) / 6 else
      s * (-t ^ 3 + 3 * t ^ 2 - 3 * s * t + s ^ 2) / 6 := by rfl

/-- Explicit piecewise formula for `greenKernel 3`. -/
theorem greenKernel_three (t s : ℝ) :
    greenKernel 3 t s =
      if t ≤ s then t ^ 3 / 6 else s * (3 * t ^ 2 - 3 * t * s + s ^ 2) / 6 := by rfl

/-- Unified algebraic identity $k_j(t, s) = (t^3 c_j(s) - \max(t - s, 0)^3) / 6$. -/
theorem greenKernel_eq_sub_max_pow (j : Fin 4) (t s : ℝ) :
    greenKernel j t s = (t ^ 3 * boundaryCoeff j s - max (t - s) 0 ^ 3) / 6 := by
  by_cases hts : t ≤ s
  · rw [max_eq_right (sub_nonpos.mpr hts)]; fin_cases j <;> simp [greenKernel, hts]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hts))]
    fin_cases j <;> simp [greenKernel, hts] <;> ring

/-- Joint continuity of `Function.uncurry (ODE.greenKernel j)` on $\mathbb{R} \times \mathbb{R}$.
-/
theorem continuous_greenKernel (j : Fin 4) : Continuous (Function.uncurry (greenKernel j)) := by
  rw [show Function.uncurry (greenKernel j) =
      fun p : ℝ × ℝ ↦ (p.1 ^ 3 * boundaryCoeff j p.2 - max (p.1 - p.2) 0 ^ 3) / 6 from
    funext fun ⟨t, s⟩ ↦ greenKernel_eq_sub_max_pow j t s]
  exact (((continuous_fst.pow 3).mul ((continuous_boundaryCoeff j).comp continuous_snd)).sub
    (((continuous_fst.sub continuous_snd).max continuous_const).pow 3)).div_const 6

/-- Nonnegativity of `greenKernel j t s` on $[0, 1] \times [0, 1]$. -/
theorem greenKernel_nonneg (j : Fin 4) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ greenKernel j t s := by
  rw [greenKernel_eq_sub_max_pow]
  have hmax : max (t - s) 0 ≤ t * (1 - s) :=
    max_le (by nlinarith [hs.1, ht.2]) (mul_nonneg ht.1 (sub_nonneg.mpr hs.2))
  have hpow : max (t - s) 0 ^ 3 ≤ t ^ 3 * (1 - s) ^ 3 := by
    simpa [mul_pow] using pow_le_pow_left₀ (le_max_right (t - s) 0) hmax 3
  have h01 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h11 : 1 - s ≤ 1 := sub_le_self 1 hs.1
  have hcoeff : (1 - s) ^ 3 ≤ boundaryCoeff j s := by
    fin_cases j
    · exact le_rfl
    · calc (1 - s) ^ 3 = (1 - s) * (1 - s) ^ 2 := by ring
        _ ≤ 1 * (1 - s) ^ 2 := mul_le_mul_of_nonneg_right h11 (pow_nonneg h01 2)
        _ = boundaryCoeff 1 s := by simp
    · calc (1 - s) ^ 3 = (1 - s) ^ 2 * (1 - s) := by ring
        _ ≤ 1 * (1 - s) := mul_le_mul_of_nonneg_right (pow_le_one₀ h01 h11 : (1 - s) ^ 2 ≤ 1) h01
        _ = boundaryCoeff 2 s := by simp
    · exact (pow_le_one₀ h01 h11).trans (by simp)
  linarith [mul_le_mul_of_nonneg_left hcoeff (pow_nonneg ht.1 3)]

@[simp]
theorem greenKernel_zero_left (j : Fin 4) {s : ℝ} (hs : 0 ≤ s) : greenKernel j 0 s = 0 := by
  rw [greenKernel_eq_sub_max_pow, zero_sub, max_eq_right (neg_nonpos.mpr hs)]; ring

@[simp]
theorem greenKernel_zero_right (j : Fin 4) {t : ℝ} (ht : 0 ≤ t) : greenKernel j t 0 = 0 := by
  have hbc : boundaryCoeff j 0 = 1 := by fin_cases j <;> simp
  rw [greenKernel_eq_sub_max_pow, hbc, sub_zero, max_eq_left ht]; ring

end GreenKernel

/-! ### Boundary polynomials and uniqueness for fourth-order homogeneous BVPs -/

section BoundaryPoly

private def cubicEval (a₀ a₁ a₂ a₃ t : ℝ) : ℝ := a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3
private lemma contDiff_cubicEval (a₀ a₁ a₂ a₃ : ℝ) : ContDiff ℝ ∞ (cubicEval a₀ a₁ a₂ a₃) := by
  unfold cubicEval; fun_prop

private lemma iteratedDeriv_cubicEval (a₀ a₁ a₂ a₃ : ℝ) :
    (∀ t, iteratedDeriv 1 (cubicEval a₀ a₁ a₂ a₃) t = a₁ + 2 * a₂ * t + 3 * a₃ * t ^ 2) ∧
    (∀ t, iteratedDeriv 2 (cubicEval a₀ a₁ a₂ a₃) t = 2 * a₂ + 6 * a₃ * t) ∧
    (∀ t, iteratedDeriv 3 (cubicEval a₀ a₁ a₂ a₃) t = 6 * a₃) ∧
    (∀ t, iteratedDeriv 4 (cubicEval a₀ a₁ a₂ a₃) t = 0) := by
  have hd (n : ℕ) (t : ℝ) : iteratedDeriv n (cubicEval a₀ a₁ a₂ a₃) t =
      iteratedDeriv n (fun _ : ℝ ↦ a₀) t + (a₁ * iteratedDeriv n id t +
        (a₂ * iteratedDeriv n (· ^ 2) t + a₃ * iteratedDeriv n (· ^ 3) t)) := by
    have heq : cubicEval a₀ a₁ a₂ a₃ = fun x ↦ a₀ + (a₁ * id x + (a₂ * x ^ 2 + a₃ * x ^ 3)) := by
      ext x; simp [cubicEval]; ring
    rw [heq, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  exact ⟨fun t ↦ by
      rw [hd 1 t, iteratedDeriv_const, iteratedDeriv_id, iteratedDeriv_pow, iteratedDeriv_pow]
      norm_num; ring,
    fun t ↦ by
      rw [hd 2 t, iteratedDeriv_const, iteratedDeriv_id, iteratedDeriv_pow, iteratedDeriv_pow]
      norm_num; ring,
    fun t ↦ by
      rw [hd 3 t, iteratedDeriv_const, iteratedDeriv_id, iteratedDeriv_pow, iteratedDeriv_pow]
      norm_num; ring,
    fun t ↦ by
      rw [hd 4 t, iteratedDeriv_const, iteratedDeriv_id, iteratedDeriv_pow, iteratedDeriv_pow]
      norm_num⟩

/-- The boundary basis polynomials $\gamma_{j, i}(t)$ ($j, i \in \{0, 1, 2, 3\}$), with
$\gamma_{1, 3}(t) = t^3 / 3$ repaired from the source typo $t^3 / 2$. -/
noncomputable def boundaryPoly (j i : Fin 4) (t : ℝ) : ℝ := match j, i with
  | 0, 0 => 1 - t ^ 3 | 0, 1 => t - t ^ 3 | 0, 2 => t ^ 2 * (1 - t) / 2 | 0, 3 => t ^ 3
  | 1, 0 => 1 | 1, 1 => t - t ^ 3 / 3 | 1, 2 => t ^ 2 * (1 / 2 - t / 3) | 1, 3 => t ^ 3 / 3
  | 2, 0 => 1 | 2, 1 => t | 2, 2 => t ^ 2 * (1 - t / 3) / 2 | 2, 3 => t ^ 3 / 6
  | 3, 0 => 1 | 3, 1 => t | 3, 2 => t ^ 2 / 2 | 3, 3 => t ^ 3 / 6

/-- Definitional unfolding of `boundaryPoly`. -/
theorem boundaryPoly_def (j i : Fin 4) (t : ℝ) : boundaryPoly j i t = match j, i with
  | 0, 0 => 1 - t ^ 3 | 0, 1 => t - t ^ 3 | 0, 2 => t ^ 2 * (1 - t) / 2 | 0, 3 => t ^ 3
  | 1, 0 => 1 | 1, 1 => t - t ^ 3 / 3 | 1, 2 => t ^ 2 * (1 / 2 - t / 3) | 1, 3 => t ^ 3 / 3
  | 2, 0 => 1 | 2, 1 => t | 2, 2 => t ^ 2 * (1 - t / 3) / 2 | 2, 3 => t ^ 3 / 6
  | 3, 0 => 1 | 3, 1 => t | 3, 2 => t ^ 2 / 2 | 3, 3 => t ^ 3 / 6 := by rfl

@[simp] theorem boundaryPoly_zero_zero (t : ℝ) : boundaryPoly 0 0 t = 1 - t ^ 3 := by rfl
@[simp] theorem boundaryPoly_zero_one (t : ℝ) : boundaryPoly 0 1 t = t - t ^ 3 := by rfl
@[simp] theorem boundaryPoly_zero_two (t : ℝ) : boundaryPoly 0 2 t = t ^ 2 * (1 - t) / 2 := by rfl
@[simp] theorem boundaryPoly_zero_three (t : ℝ) : boundaryPoly 0 3 t = t ^ 3 := by rfl
@[simp] theorem boundaryPoly_one_zero (t : ℝ) : boundaryPoly 1 0 t = 1 := by rfl
@[simp] theorem boundaryPoly_one_one (t : ℝ) : boundaryPoly 1 1 t = t - t ^ 3 / 3 := by rfl
@[simp] theorem boundaryPoly_one_two (t : ℝ) :
    boundaryPoly 1 2 t = t ^ 2 * (1 / 2 - t / 3) := by rfl
@[simp] theorem boundaryPoly_one_three (t : ℝ) : boundaryPoly 1 3 t = t ^ 3 / 3 := by rfl
@[simp] theorem boundaryPoly_two_zero (t : ℝ) : boundaryPoly 2 0 t = 1 := by rfl
@[simp] theorem boundaryPoly_two_one (t : ℝ) : boundaryPoly 2 1 t = t := by rfl
@[simp] theorem boundaryPoly_two_two (t : ℝ) :
    boundaryPoly 2 2 t = t ^ 2 * (1 - t / 3) / 2 := by rfl
@[simp] theorem boundaryPoly_two_three (t : ℝ) : boundaryPoly 2 3 t = t ^ 3 / 6 := by rfl
@[simp] theorem boundaryPoly_three_zero (t : ℝ) : boundaryPoly 3 0 t = 1 := by rfl
@[simp] theorem boundaryPoly_three_one (t : ℝ) : boundaryPoly 3 1 t = t := by rfl
@[simp] theorem boundaryPoly_three_two (t : ℝ) : boundaryPoly 3 2 t = t ^ 2 / 2 := by rfl
@[simp] theorem boundaryPoly_three_three (t : ℝ) : boundaryPoly 3 3 t = t ^ 3 / 6 := by rfl

private noncomputable def bpCoeffs (j i : Fin 4) : ℝ × ℝ × ℝ × ℝ :=
  match j, i with
  | 0, 0 => (1, 0, 0, -1) | 0, 1 => (0, 1, 0, -1) | 0, 2 => (0, 0, 1 / 2, -1 / 2)
  | 0, 3 => (0, 0, 0, 1) | 1, 0 => (1, 0, 0, 0) | 1, 1 => (0, 1, 0, -1 / 3)
  | 1, 2 => (0, 0, 1 / 2, -1 / 3) | 1, 3 => (0, 0, 0, 1 / 3) | 2, 0 => (1, 0, 0, 0)
  | 2, 1 => (0, 1, 0, 0) | 2, 2 => (0, 0, 1 / 2, -1 / 6) | 2, 3 => (0, 0, 0, 1 / 6)
  | 3, 0 => (1, 0, 0, 0) | 3, 1 => (0, 1, 0, 0) | 3, 2 => (0, 0, 1 / 2, 0)
  | 3, 3 => (0, 0, 0, 1 / 6)

private lemma boundaryPoly_eq_cubicEval (j i : Fin 4) :
    boundaryPoly j i = let c := bpCoeffs j i; cubicEval c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  fin_cases j <;> fin_cases i <;> ext t <;> simp [boundaryPoly, bpCoeffs, cubicEval] <;> ring

private lemma iteratedDeriv_boundaryPoly_eq (j i m : Fin 4) (t : ℝ) :
    iteratedDeriv m (boundaryPoly j i) t =
      let c := bpCoeffs j i
      match m with
      | 0 => c.1 + c.2.1 * t + c.2.2.1 * t ^ 2 + c.2.2.2 * t ^ 3
      | 1 => c.2.1 + 2 * c.2.2.1 * t + 3 * c.2.2.2 * t ^ 2
      | 2 => 2 * c.2.2.1 + 6 * c.2.2.2 * t
      | 3 => 6 * c.2.2.2 := by
  rw [boundaryPoly_eq_cubicEval j i]
  have hc := iteratedDeriv_cubicEval (bpCoeffs j i).1 (bpCoeffs j i).2.1
    (bpCoeffs j i).2.2.1 (bpCoeffs j i).2.2.2
  fin_cases m <;> simp [cubicEval, hc.1 t, hc.2.1 t, hc.2.2.1 t]

/-- Every boundary basis polynomial `boundaryPoly j i` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_boundaryPoly (j i : Fin 4) : ContDiff ℝ ∞ (boundaryPoly j i) := by
  rw [boundaryPoly_eq_cubicEval]; exact contDiff_cubicEval _ _ _ _

/-- Within-interval iterated derivatives of `boundaryPoly j i` on $[0, 1]$ agree with
`iteratedDeriv`. -/
theorem iteratedDerivWithin_boundaryPoly_eq (j i : Fin 4) (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (boundaryPoly j i) (Set.Icc 0 1) t =
      iteratedDeriv m (boundaryPoly j i) t :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((contDiff_boundaryPoly j i).contDiffAt.of_le (by simp)) ht

/-- The fourth derivative of `boundaryPoly j i` vanishes identically on $\mathbb{R}$. -/
theorem iteratedDeriv_four_boundaryPoly (j i : Fin 4) (t : ℝ) :
    iteratedDeriv 4 (boundaryPoly j i) t = 0 := by
  rw [boundaryPoly_eq_cubicEval]; exact (iteratedDeriv_cubicEval _ _ _ _).2.2.2 t

/-- The fourth within-interval derivative of `boundaryPoly j i` on $[0, 1]$ vanishes. -/
theorem iteratedDerivWithin_four_boundaryPoly (j i : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 4 (boundaryPoly j i) (Set.Icc 0 1) t = 0 := by
  rw [iteratedDerivWithin_boundaryPoly_eq j i 4 ht, iteratedDeriv_four_boundaryPoly]

/-- Exact initial-jet Kronecker identity $\gamma_{j, i}^{(m)}(0) = \delta_{i, m}$ for
$j \in \{0, 1, 2, 3\}$ and $i, m \in \{0, 1, 2\}$. -/
theorem iteratedDeriv_boundaryPoly_castSucc_zero (j : Fin 4) (i m : Fin 3) :
    iteratedDeriv m (boundaryPoly j i.castSucc) 0 = if m = i then 1 else 0 := by
  have h := iteratedDeriv_boundaryPoly_eq j i.castSucc m.castSucc 0
  simp only [Fin.val_castSucc] at h; rw [h]
  fin_cases j <;> fin_cases i <;> fin_cases m <;> norm_num [bpCoeffs]

/-- Within-interval version of `iteratedDeriv_boundaryPoly_castSucc_zero` on $[0, 1]$. -/
theorem iteratedDerivWithin_boundaryPoly_castSucc_zero (j : Fin 4) (i m : Fin 3) :
    iteratedDerivWithin m (boundaryPoly j i.castSucc) (Set.Icc 0 1) 0 =
      if m = i then 1 else 0 := by
  rw [iteratedDerivWithin_boundaryPoly_eq j i.castSucc m (Set.left_mem_Icc.mpr zero_le_one),
    iteratedDeriv_boundaryPoly_castSucc_zero]

/-- Vanishing of $\gamma_{j, i}^{(j)}(1) = 0$ for $j \in \{0, 1, 2, 3\}$ and $i \in \{0, 1, 2\}$. -/
theorem iteratedDeriv_boundaryPoly_castSucc_one (j : Fin 4) (i : Fin 3) :
    iteratedDeriv j (boundaryPoly j i.castSucc) 1 = 0 := by
  rw [iteratedDeriv_boundaryPoly_eq j i.castSucc j 1]
  fin_cases j <;> fin_cases i <;> norm_num [bpCoeffs]

/-- Within-interval version of `iteratedDeriv_boundaryPoly_castSucc_one` on $[0, 1]$. -/
theorem iteratedDerivWithin_boundaryPoly_castSucc_one (j : Fin 4) (i : Fin 3) :
    iteratedDerivWithin j (boundaryPoly j i.castSucc) (Set.Icc 0 1) 1 = 0 := by
  rw [iteratedDerivWithin_boundaryPoly_eq j i.castSucc j (Set.right_mem_Icc.mpr zero_le_one),
    iteratedDeriv_boundaryPoly_castSucc_one]

/-- Vanishing of the initial jet $\gamma_{j, 3}^{(m)}(0) = 0$ for $m \in \{0, 1, 2\}$. -/
theorem iteratedDeriv_boundaryPoly_three_zero (j : Fin 4) (m : Fin 3) :
    iteratedDeriv m (boundaryPoly j 3) 0 = 0 := by
  have h := iteratedDeriv_boundaryPoly_eq j 3 m.castSucc 0
  simp only [Fin.val_castSucc] at h; rw [h]
  fin_cases j <;> fin_cases m <;> norm_num [bpCoeffs]

/-- Within-interval version of `iteratedDeriv_boundaryPoly_three_zero` on $[0, 1]$. -/
theorem iteratedDerivWithin_boundaryPoly_three_zero (j : Fin 4) (m : Fin 3) :
    iteratedDerivWithin m (boundaryPoly j 3) (Set.Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_boundaryPoly_eq j 3 m (Set.left_mem_Icc.mpr zero_le_one),
    iteratedDeriv_boundaryPoly_three_zero]

/-- Normalization $\gamma_{j, 3}^{(j)}(1) = 1$ for all $j \in \{0, 1, 2, 3\}$. -/
theorem iteratedDeriv_boundaryPoly_three_one (j : Fin 4) :
    iteratedDeriv j (boundaryPoly j 3) 1 = 1 := by
  rw [iteratedDeriv_boundaryPoly_eq j 3 j 1]
  fin_cases j <;> norm_num [bpCoeffs]

/-- Within-interval version of `iteratedDeriv_boundaryPoly_three_one` on $[0, 1]$. -/
theorem iteratedDerivWithin_boundaryPoly_three_one (j : Fin 4) :
    iteratedDerivWithin j (boundaryPoly j 3) (Set.Icc 0 1) 1 = 1 := by
  rw [iteratedDerivWithin_boundaryPoly_eq j 3 j (Set.right_mem_Icc.mpr zero_le_one),
    iteratedDeriv_boundaryPoly_three_one]

/-- Nonnegativity of `boundaryPoly j i t` for all $j, i \in \{0, 1, 2, 3\}$ and $t \in [0, 1]$.
-/
theorem boundaryPoly_nonneg (j i : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ boundaryPoly j i t := by
  have hp3 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t, ht.1, ht.2]
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht.1 3
  fin_cases j <;> fin_cases i <;> dsimp [boundaryPoly] <;> nlinarith [ht.1, ht.2, sq_nonneg t]

/-- Strict positivity $\gamma_{j, 3}(1) > 0$ for all $j \in \{0, 1, 2, 3\}$. -/
theorem boundaryPoly_three_one_pos (j : Fin 4) : 0 < boundaryPoly j 3 1 := by
  fin_cases j <;> simp [boundaryPoly]

/-- Uniqueness for the fourth-order homogeneous BVP at Carathéodory regularity: if $u$ is $C^3$ on
$[0, 1]$, $u'''_{[0, 1]}$ is absolutely continuous on $[0, 1]$ with derivative $0$ a.e. on
$(0, 1)$, and $u(0) = u'(0) = u''(0) = u^{(j)}(1) = 0$, then $u = 0$ on $[0, 1]$. -/
theorem eqOn_zero_of_ae_hasDerivAt_iteratedDerivWithin_three_zero (j : Fin 4) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 u (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 u (Set.Icc 0 1)) 0 1)
    (hderiv3 : ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 1 →
      HasDerivAt (iteratedDerivWithin 3 u (Set.Icc 0 1)) 0 t)
    (hu0 : u 0 = 0) (hu1 : iteratedDerivWithin 1 u (Set.Icc 0 1) 0 = 0)
    (hu2 : iteratedDerivWithin 2 u (Set.Icc 0 1) 0 = 0)
    (huj : iteratedDerivWithin j u (Set.Icc 0 1) 1 = 0) : Set.EqOn u 0 (Set.Icc 0 1) := by
  obtain ⟨c, hc⟩ := hac.const_of_ae_hasDerivAt_zero (by
    have hne0 : ∀ᵐ t : ℝ, t ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ t : ℝ, t ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [hderiv3, hne0, hne1] with t ht h0 h1 hmem
    rw [uIcc_of_le zero_le_one] at hmem
    exact ht ⟨lt_of_le_of_ne hmem.1 h0.symm, lt_of_le_of_ne hmem.2 h1⟩)
  let p : ℝ → ℝ := fun t ↦ c * (t ^ 3 / 6)
  have hp_cd : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have hp_c3 : ContDiffOn ℝ 3 p (Set.Icc 0 1) := hp_cd.contDiffOn.of_le (by simp)
  have hp_eq (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin m p (Set.Icc 0 1) t = iteratedDeriv m p t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hp_cd.contDiffAt.of_le (by simp)) ht
  have hp_ce : p = cubicEval 0 0 0 (c / 6) := by ext t; simp [p, cubicEval]; ring
  have hce := iteratedDeriv_cubicEval 0 0 0 (c / 6)
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have heq2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 u (Set.Icc 0 1) t = iteratedDerivWithin 2 p (Set.Icc 0 1) t :=
    eq_of_derivWithin_eq (hu.differentiableOn_iteratedDerivWithin (by norm_num) huniq)
      (hp_c3.differentiableOn_iteratedDerivWithin (by norm_num) huniq) (fun t ht ↦ by
        rw [← iteratedDerivWithin_succ, ← iteratedDerivWithin_succ,
          hc t (by simpa [uIcc_of_le zero_le_one] using Set.Ico_subset_Icc_self ht),
          hp_eq 3 (Set.Ico_subset_Icc_self ht), hp_ce, hce.2.2.1 t]; ring)
      (by rw [hu2, hp_eq 2 (Set.left_mem_Icc.mpr zero_le_one), hp_ce, hce.2.1 0]; ring)
  have heq1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 u (Set.Icc 0 1) t = iteratedDerivWithin 1 p (Set.Icc 0 1) t :=
    eq_of_derivWithin_eq (hu.differentiableOn_iteratedDerivWithin (by norm_num) huniq)
      (hp_c3.differentiableOn_iteratedDerivWithin (by norm_num) huniq) (fun t ht ↦ by
        rw [← iteratedDerivWithin_succ, ← iteratedDerivWithin_succ]
        exact heq2 t (Set.Ico_subset_Icc_self ht))
      (by rw [hu1, hp_eq 1 (Set.left_mem_Icc.mpr zero_le_one), hp_ce, hce.1 0]; ring)
  have heq0 : Set.EqOn u p (Set.Icc 0 1) :=
    eq_of_derivWithin_eq (hu.differentiableOn (by norm_num))
      (hp_c3.differentiableOn (by norm_num)) (fun t ht ↦ by
        rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one]
        exact heq1 t (Set.Ico_subset_Icc_self ht)) (by simp [hu0, p])
  have hc0 : c = 0 := by
    have h1m : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
    have hj_eq : iteratedDerivWithin j u (Set.Icc 0 1) 1 =
        iteratedDerivWithin j p (Set.Icc 0 1) 1 := iteratedDerivWithin_congr heq0 h1m
    rw [huj] at hj_eq
    fin_cases j <;> [simp [p] at hj_eq; rw [hp_eq 1 h1m, hp_ce, hce.1 1] at hj_eq;
      rw [hp_eq 2 h1m, hp_ce, hce.2.1 1] at hj_eq;
      rw [hp_eq 3 h1m, hp_ce, hce.2.2.1 1] at hj_eq] <;> linarith
  intro t ht; rw [heq0 ht]; dsimp only [p]; rw [hc0]; simp

/-- Uniqueness for the fourth-order homogeneous BVP in the $C^4([0, 1])$ setting. -/
theorem eqOn_zero_of_iteratedDerivWithin_four_zero (j : Fin 4) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 u (Set.Icc 0 1))
    (hu4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 4 u (Set.Icc 0 1) t = 0)
    (hu0 : u 0 = 0) (hu1 : iteratedDerivWithin 1 u (Set.Icc 0 1) 0 = 0)
    (hu2 : iteratedDerivWithin 2 u (Set.Icc 0 1) 0 = 0)
    (huj : iteratedDerivWithin j u (Set.Icc 0 1) 1 = 0) : Set.EqOn u 0 (Set.Icc 0 1) := by
  have hd3 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDerivWithin 3 u (Set.Icc 0 1)) 0 t := fun t ht ↦ by
    have h := hu.hasDerivAt_iteratedDerivWithin (by norm_num : (3 : ℕ∞ω) < 4)
      (Icc_mem_nhds ht.1 ht.2)
    rwa [hu4 t (Set.Ioo_subset_Icc_self ht)] at h
  have hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 u (Set.Icc 0 1)) 0 1 := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (f' := 0) ?_ countable_empty
      (fun t ht ↦ by rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht; exact hd3 t ht.1)
      intervalIntegrable_const
    rw [uIcc_of_le zero_le_one]
    exact hu.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  exact eqOn_zero_of_ae_hasDerivAt_iteratedDerivWithin_three_zero j (hu.of_le (by norm_num))
    hac (Eventually.of_forall hd3) hu0 hu1 hu2 huj

/-- Subtraction rule for `iteratedDerivWithin` on $[0, 1]$. -/
theorem iteratedDerivWithin_sub_Icc {f g : ℝ → ℝ} {n : ℕ∞ω} {m : ℕ}
    (hm : (m : ℕ∞ω) ≤ n) (hf : ContDiffOn ℝ n f (Set.Icc 0 1))
    (hg : ContDiffOn ℝ n g (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (f - g) (Set.Icc 0 1) t =
      iteratedDerivWithin m f (Set.Icc 0 1) t - iteratedDerivWithin m g (Set.Icc 0 1) t :=
  iteratedDerivWithin_sub ht (uniqueDiffOn_Icc zero_lt_one)
    ((hf t ht).of_le hm) ((hg t ht).of_le hm)

/-- Pointwise subtraction rule for `iteratedDerivWithin` on $[0, 1]$. -/
theorem iteratedDerivWithin_fun_sub_Icc {f g : ℝ → ℝ} {n : ℕ∞ω} {m : ℕ}
    (hm : (m : ℕ∞ω) ≤ n) (hf : ContDiffOn ℝ n f (Set.Icc 0 1))
    (hg : ContDiffOn ℝ n g (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (fun τ ↦ f τ - g τ) (Set.Icc 0 1) t =
      iteratedDerivWithin m f (Set.Icc 0 1) t - iteratedDerivWithin m g (Set.Icc 0 1) t :=
  iteratedDerivWithin_sub_Icc hm hf hg ht

/-- Pointwise addition rule for `iteratedDerivWithin` on $[0, 1]$. -/
theorem iteratedDerivWithin_fun_add_Icc {f g : ℝ → ℝ} {n : ℕ∞ω} {m : ℕ}
    (hm : (m : ℕ∞ω) ≤ n) (hf : ContDiffOn ℝ n f (Set.Icc 0 1))
    (hg : ContDiffOn ℝ n g (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (fun τ ↦ f τ + g τ) (Set.Icc 0 1) t =
      iteratedDerivWithin m f (Set.Icc 0 1) t + iteratedDerivWithin m g (Set.Icc 0 1) t :=
  iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc zero_lt_one)
    ((hf t ht).of_le hm) ((hg t ht).of_le hm)

/-- Scalar multiplication rule for `iteratedDerivWithin` on $[0, 1]$. -/
theorem iteratedDerivWithin_const_mul_Icc {f : ℝ → ℝ} {n : ℕ∞ω} {m : ℕ}
    (hm : (m : ℕ∞ω) ≤ n) (c : ℝ) (hf : ContDiffOn ℝ n f (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (fun τ ↦ c * f τ) (Set.Icc 0 1) t =
      c * iteratedDerivWithin m f (Set.Icc 0 1) t :=
  iteratedDerivWithin_const_mul ht (uniqueDiffOn_Icc zero_lt_one) c ((hf t ht).of_le hm)

/-- Uniqueness of `boundaryPoly j i.castSucc` ($i \in \{0, 1, 2\}$) as the solution of its
homogeneous fourth-order BVP on $[0, 1]$. -/
theorem eqOn_boundaryPoly_castSucc_of_solves (j : Fin 4) (i : Fin 3) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 u (Set.Icc 0 1))
    (hu4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 4 u (Set.Icc 0 1) t = 0)
    (hu0 : ∀ m : Fin 3, iteratedDerivWithin m u (Set.Icc 0 1) 0 = if m = i then 1 else 0)
    (huj : iteratedDerivWithin j u (Set.Icc 0 1) 1 = 0) :
    Set.EqOn u (boundaryPoly j i.castSucc) (Set.Icc 0 1) := by
  have h0m : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1m : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hp_cd : ContDiffOn ℝ 4 (boundaryPoly j i.castSucc) (Set.Icc 0 1) :=
    (contDiff_boundaryPoly j i.castSucc).contDiffOn.of_le (by simp)
  have hm_eq (m : Fin 3) :
      iteratedDerivWithin m (u - boundaryPoly j i.castSucc) (Set.Icc 0 1) 0 = 0 := by
    rw [iteratedDerivWithin_sub_Icc (by exact_mod_cast (Fin.is_le m).trans (by decide : 2 ≤ 4))
      hu hp_cd h0m, hu0 m, iteratedDerivWithin_boundaryPoly_castSucc_zero j i m, sub_self]
  have hj_le : ((j : ℕ) : ℕ∞ω) ≤ 4 := by exact_mod_cast (Fin.is_le j).trans (by decide : 3 ≤ 4)
  have hzero : Set.EqOn (u - boundaryPoly j i.castSucc) 0 (Set.Icc 0 1) :=
    eqOn_zero_of_iteratedDerivWithin_four_zero j (hu.sub hp_cd) (fun t ht ↦ by
        rw [iteratedDerivWithin_sub_Icc le_rfl hu hp_cd ht, hu4 t ht,
          iteratedDerivWithin_four_boundaryPoly j i.castSucc ht, sub_self])
      (by simpa using hm_eq 0) (by simpa using hm_eq 1) (by simpa using hm_eq 2) (by
        rw [iteratedDerivWithin_sub_Icc hj_le hu hp_cd h1m, huj,
          iteratedDerivWithin_boundaryPoly_castSucc_one j i, sub_self])
  exact fun t ht ↦ sub_eq_zero.mp (hzero ht)

/-- Uniqueness of `boundaryPoly j 3` as the solution of its homogeneous fourth-order BVP on
$[0, 1]$. -/
theorem eqOn_boundaryPoly_three_of_solves (j : Fin 4) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 u (Set.Icc 0 1))
    (hu4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 4 u (Set.Icc 0 1) t = 0)
    (hu0 : u 0 = 0) (hu1 : iteratedDerivWithin 1 u (Set.Icc 0 1) 0 = 0)
    (hu2 : iteratedDerivWithin 2 u (Set.Icc 0 1) 0 = 0)
    (huj : iteratedDerivWithin j u (Set.Icc 0 1) 1 = 1) :
    Set.EqOn u (boundaryPoly j 3) (Set.Icc 0 1) := by
  have h0m : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1m : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hp_cd : ContDiffOn ℝ 4 (boundaryPoly j 3) (Set.Icc 0 1) :=
    (contDiff_boundaryPoly j 3).contDiffOn.of_le (by simp)
  have hj_le : ((j : ℕ) : ℕ∞ω) ≤ 4 := by exact_mod_cast (Fin.is_le j).trans (by decide : 3 ≤ 4)
  have hzero : Set.EqOn (u - boundaryPoly j 3) 0 (Set.Icc 0 1) :=
    eqOn_zero_of_iteratedDerivWithin_four_zero j (hu.sub hp_cd) (fun t ht ↦ by
        rw [iteratedDerivWithin_sub_Icc le_rfl hu hp_cd ht, hu4 t ht,
          iteratedDerivWithin_four_boundaryPoly j 3 ht, sub_self])
      (by simpa [hu0] using iteratedDerivWithin_boundaryPoly_three_zero j 0)
      (by rw [iteratedDerivWithin_sub_Icc (by norm_num) hu hp_cd h0m, hu1,
          show iteratedDerivWithin 1 (boundaryPoly j 3) (Set.Icc 0 1) 0 = 0 from
            iteratedDerivWithin_boundaryPoly_three_zero j 1, sub_self])
      (by rw [iteratedDerivWithin_sub_Icc (by norm_num) hu hp_cd h0m, hu2,
          show iteratedDerivWithin 2 (boundaryPoly j 3) (Set.Icc 0 1) 0 = 0 from
            iteratedDerivWithin_boundaryPoly_three_zero j 2, sub_self])
      (by rw [iteratedDerivWithin_sub_Icc hj_le hu hp_cd h1m, huj,
          iteratedDerivWithin_boundaryPoly_three_one j, sub_self])
  exact fun t ht ↦ sub_eq_zero.mp (hzero ht)

end BoundaryPoly

end Papers.arxiv_2209_04619
