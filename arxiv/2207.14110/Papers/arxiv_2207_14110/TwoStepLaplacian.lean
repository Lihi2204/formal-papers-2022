module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.DiscreteConvolution

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# The Two-Step Discrete Laplacian $\Delta_{dd}$, Fractional Kernel $K_{dd}^\alpha$, and Semigroup

This module formalizes Section 2.2.3 of Jorge González-Camus, *Well-posedness for Cauchy fractional
problems involving discrete convolution operators* (`arXiv:2207.14110v2`), in Lean with standard
Lean axioms. It defines the two-step discrete Laplacian kernel $\delta_{-2} - 2 \delta_0 +
\delta_2$, establishes the closed-form Bessel representation of $e^{t \Delta_{dd}}$, and proves the
cosine-Gamma formula, $\ell^1(\mathbb{Z})$ summability, zero total mass, and Fourier integral
representation of the fractional kernel $K_{dd}^\alpha$ for $\alpha \in (0, 1)$.

## Main declarations

* `deltaTwoStepKernel`, `convOp_deltaTwoStepKernel_apply`, `ofConv_exp_smul_deltaTwoStepKernel`,
  `exp_convOp_deltaTwoStepKernel_apply`.
* `fracTwoStepCoeff`, `fracTwoStepCoeff_eq_cos`, `memLp_fracTwoStepCoeff`, `fracTwoStepKernel`,
  `convOp_fracTwoStepKernel_apply`, `tsum_fracTwoStepCoeff_eq_zero`,
  `fracTwoStepCoeff_eq_fourier_integral`.

## Source correspondence

* Section 2.2.3 (`main.tex`, lines 280–306): $\Delta_{dd}$,
  $K_{dd}^\alpha$, $(-\Delta_{dd})^\alpha$, and $e^{t \Delta_{dd}}$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat Real

namespace Papers.arxiv_2207_14110

private theorem mul_two_int_injective : Function.Injective (fun k : ℤ ↦ 2 * k) := by
  intro x y hxy; dsimp only at hxy; omega

private theorem memℓp_stretchTwo (a : ConvL1) :
    Memℓp (fun m : Multiplicative ℤ ↦ if Even (Multiplicative.toAdd m) then
      a.ofConv (Multiplicative.ofAdd (Multiplicative.toAdd m / 2)) else 0) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]; rw [← Multiplicative.ofAdd.summable_iff]
  refine (mul_two_int_injective.summable_iff ?_).1 ?_
  · intro n hn; have hnot : ¬ Even n := fun ⟨k, hk⟩ ↦ hn ⟨k, by dsimp only; omega⟩; simp [hnot]
  · refine (summable_norm_ofConv_int a).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, toAdd_ofAdd]
    rw [ite_eq_left (even_two_mul k), show 2 * k / 2 = k by omega]

private def stretchTwoCLM : ConvL1 →L[ℝ] ConvL1 :=
  LinearMap.mkContinuous
    { toFun a := DiscreteConvolution.MonoidLpOneAlgebra.toConv
        ⟨fun m ↦ if Even (Multiplicative.toAdd m) then
          a.ofConv (Multiplicative.ofAdd (Multiplicative.toAdd m / 2)) else 0, memℓp_stretchTwo a⟩
      map_add' a b := by
        ext m
        change (if Even (Multiplicative.toAdd m) then (a + b).ofConv _ else 0) =
          (if Even (Multiplicative.toAdd m) then a.ofConv _ else 0) +
          (if Even (Multiplicative.toAdd m) then b.ofConv _ else 0)
        split_ifs <;> simp
      map_smul' c a := by
        ext m
        change (if Even (Multiplicative.toAdd m) then (c • a).ofConv _ else 0) =
          c * (if Even (Multiplicative.toAdd m) then a.ofConv _ else 0)
        split_ifs <;> simp }
    1 (fun a ↦ by
      rw [one_mul, ← tsum_norm_ofConv_int]
      have hsupp : Function.support
          (fun n : ℤ ↦ ‖if Even n then a.ofConv (Multiplicative.ofAdd (n / 2)) else 0‖) ⊆
          Set.range (fun k : ℤ ↦ 2 * k) := by
        intro n hn; rw [Function.mem_support] at hn; by_contra hnr
        have hnot : ¬ Even n := fun ⟨k, hk⟩ ↦ hnr ⟨k, by dsimp only; omega⟩
        exact hn (by simp [hnot])
      refine le_of_eq ((mul_two_int_injective.tsum_eq hsupp).symm.trans ?_)
      refine (tsum_congr fun k ↦ ?_).trans (tsum_norm_ofConv_int a)
      dsimp only [Function.comp_apply]
      rw [ite_eq_left (even_two_mul k), show 2 * k / 2 = k by omega])

private theorem ofConv_stretchTwoCLM (a : ConvL1) (n : ℤ) :
    (stretchTwoCLM a).ofConv (Multiplicative.ofAdd n) =
      if Even n then a.ofConv (Multiplicative.ofAdd (n / 2)) else 0 := (rfl)

private theorem stretchTwoCLM_deltaMass (k : ℤ) :
    stretchTwoCLM (deltaMass k) = deltaMass (2 * k) := by
  ext m; obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective m
  rw [ofConv_stretchTwoCLM, ofConv_deltaMass_apply, ofConv_deltaMass_apply]
  by_cases hev : Even n
  · obtain ⟨q, rfl⟩ := hev; rw [ite_eq_left ⟨q, rfl⟩, show (q + q) / 2 = q by omega]
    by_cases hqk : q = k
    · subst hqk; simp [two_mul]
    · rw [ite_eq_right hqk, ite_eq_right (by omega)]
  · rw [ite_eq_right hev, ite_eq_right fun h ↦ hev ⟨k, by omega⟩]

private def stretchTwo : ConvL1 →ₐ[ℝ] ConvL1 where
  toFun := stretchTwoCLM
  map_one' := by
    rw [← deltaMass_zero_eq_one, stretchTwoCLM_deltaMass, mul_zero, deltaMass_zero_eq_one]
  map_mul' := clm_map_mul_of_deltaMass stretchTwoCLM fun j k ↦ by
    rw [stretchTwoCLM_deltaMass, stretchTwoCLM_deltaMass, stretchTwoCLM_deltaMass, mul_add,
      deltaMass_mul_deltaMass]
  map_zero' := map_zero stretchTwoCLM
  map_add' := map_add stretchTwoCLM
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ← deltaMass_zero_eq_one,
      stretchTwoCLM_deltaMass, mul_zero, deltaMass_zero_eq_one]

/-- Convolution kernel $\delta_{-2} - 2 \delta_0 + \delta_2 \in \ell^1(\mathbb{Z})$ of
$\Delta_{dd}$. -/
def deltaTwoStepKernel : ConvL1 := deltaMass (-2) - 2 • deltaMass 0 + deltaMass 2

/-- Definitional unfolding of `deltaTwoStepKernel`. -/
theorem deltaTwoStepKernel_def :
    deltaTwoStepKernel = deltaMass (-2) - 2 • deltaMass 0 + deltaMass 2 := (rfl)

/-- Action of $\Delta_{dd}$ on $\ell^p(\mathbb{Z})$:
$(\Delta_{dd} f)(n) = f(n + 2) - 2 f(n) + f(n - 2)$. -/
@[grind =] theorem convOp_deltaTwoStepKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lpSeq p)
    (n : ℤ) : (convOp p deltaTwoStepKernel f) n = f (n + 2) - 2 * f n + f (n - 2) := by
  rw [deltaTwoStepKernel_def, map_add, map_sub, map_nsmul, convOp_deltaMass, convOp_deltaMass,
    convOp_deltaMass]; simp [sub_neg_eq_add, two_mul]

private theorem stretchTwo_deltaDiscKernel : stretchTwo deltaDiscKernel = deltaTwoStepKernel := by
  change stretchTwoCLM deltaDiscKernel = deltaTwoStepKernel
  rw [deltaDiscKernel_def, deltaTwoStepKernel_def, map_add, map_sub, map_nsmul,
    stretchTwoCLM_deltaMass, stretchTwoCLM_deltaMass, stretchTwoCLM_deltaMass]; norm_num

/-- Modified Bessel representation of the exponential semigroup kernel of $\Delta_{dd}$. -/
theorem ofConv_exp_smul_deltaTwoStepKernel (t : ℝ) (n : ℤ) :
    (NormedSpace.exp (t • deltaTwoStepKernel)).ofConv (Multiplicative.ofAdd n) =
      if Even n then Real.exp (-2 * t) * Real.besselI ((n / 2 : ℤ) : ℝ) (2 * t) else 0 := by
  let +nondep : NormedAlgebra ℚ ConvL1 := .restrictScalars ℚ ℝ ConvL1
  have hexp : NormedSpace.exp (t • deltaTwoStepKernel) =
      stretchTwo (NormedSpace.exp (t • deltaDiscKernel)) := by
    rw [← stretchTwo_deltaDiscKernel, ← map_smul stretchTwo t deltaDiscKernel]
    exact (NormedSpace.map_exp stretchTwo stretchTwoCLM.continuous (t • deltaDiscKernel)).symm
  rw [hexp, show stretchTwo (NormedSpace.exp (t • deltaDiscKernel)) =
      stretchTwoCLM (NormedSpace.exp (t • deltaDiscKernel)) from rfl,
    ofConv_stretchTwoCLM, ofConv_exp_smul_deltaDiscKernel]

/-- Semigroup action of $e^{t \Delta_{dd}}$ on $\ell^p(\mathbb{Z})$. -/
theorem exp_convOp_deltaTwoStepKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) (f : lpSeq p)
    (n : ℤ) :
    (NormedSpace.exp (t • convOp p deltaTwoStepKernel) f) n =
      ∑' m : ℤ, (if Even (n - m) then
        Real.exp (-2 * t) * Real.besselI (((n - m) / 2 : ℤ) : ℝ) (2 * t) else 0) * f m := by
  rw [← convOp_exp, convOp_apply_eval]
  exact tsum_congr fun m ↦ by rw [ofConv_exp_smul_deltaTwoStepKernel]

/-- Coefficient $K_{dd}^\alpha(n)$ of $(-\Delta_{dd})^\alpha$ for $\alpha \in (0, 1)$. -/
def fracTwoStepCoeff (α : ℝ) (n : ℤ) : ℝ := if Even n then fracLapCoeff α (n / 2) else 0

/-- Definitional unfolding of `fracTwoStepCoeff`. -/
theorem fracTwoStepCoeff_def (α : ℝ) (n : ℤ) :
    fracTwoStepCoeff α n = if Even n then fracLapCoeff α (n / 2) else 0 := (rfl)

/-- Closed-form cosine-Gamma formula for $K_{dd}^\alpha(n)$. -/
theorem fracTwoStepCoeff_eq_cos (α : ℝ) (n : ℤ) :
    fracTwoStepCoeff α n =
      Real.cos ((n : ℝ) * Real.pi / 2) * Real.Gamma (2 * α + 1) /
        (Real.Gamma (1 + α + (n : ℝ) / 2) * Real.Gamma (1 + α - (n : ℝ) / 2)) := by
  rw [fracTwoStepCoeff_def]; rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hcos : Real.cos (((k + k : ℤ) : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ k := by
      rw [show ((k + k : ℤ) : ℝ) * Real.pi / 2 = (k : ℝ) * Real.pi by push_cast; ring]
      exact Real.cos_int_mul_pi k
    rw [ite_eq_left ⟨k, rfl⟩, show (k + k) / 2 = k by omega, hcos,
      show ((k + k : ℤ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, fracLapCoeff_def]
  · have hcos : Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi / 2) = 0 := by
      rw [show ((2 * k + 1 : ℤ) : ℝ) * Real.pi / 2 = Real.pi / 2 + (k : ℝ) * Real.pi by
        push_cast; ring, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
    rw [ite_eq_right (Int.not_even_iff_odd.mpr ⟨k, rfl⟩), hcos, zero_mul, zero_div]

/-- Summability in $\ell^1(\mathbb{Z})$ of $K_{dd}^\alpha$ for $\alpha \in (0, 1)$. -/
theorem memLp_fracTwoStepCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Memℓp (fun m : Multiplicative ℤ ↦ fracTwoStepCoeff α (Multiplicative.toAdd m)) 1 := by
  have heq : (fun m : Multiplicative ℤ ↦ if Even (Multiplicative.toAdd m) then
      (fracLapKernel α hα0 hα1).ofConv (Multiplicative.ofAdd (Multiplicative.toAdd m / 2))
      else 0) = fun m ↦ fracTwoStepCoeff α (Multiplicative.toAdd m) := by
    ext m; simp only [ofConv_fracLapKernel, fracTwoStepCoeff_def]
  exact heq ▸ memℓp_stretchTwo (fracLapKernel α hα0 hα1)

/-- The two-step fractional discrete Laplacian kernel $K_{dd}^\alpha \in \ell^1(\mathbb{Z})$ for
$\alpha \in (0, 1)$. -/
def fracTwoStepKernel (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : ConvL1 :=
  DiscreteConvolution.MonoidLpOneAlgebra.toConv
    ⟨fun m ↦ fracTwoStepCoeff α (Multiplicative.toAdd m), memLp_fracTwoStepCoeff hα0 hα1⟩

/-- Coordinate evaluation of `fracTwoStepKernel`. -/
@[simp, grind =] theorem ofConv_fracTwoStepKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℤ) :
    (fracTwoStepKernel α hα0 hα1).ofConv (Multiplicative.ofAdd n) = fracTwoStepCoeff α n := by rfl

/-- Action of $(-\Delta_{dd})^\alpha$ on $\ell^p(\mathbb{Z})$ for $\alpha \in (0, 1)$. -/
theorem convOp_fracTwoStepKernel_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (f : lpSeq p) (n : ℤ) :
    (convOp p (fracTwoStepKernel α hα0 hα1) f) n =
      ∑' k : ℤ, fracTwoStepCoeff α (n - k) * f k := by
  rw [convOp_apply_eval]; exact tsum_congr fun k ↦ by rw [ofConv_fracTwoStepKernel]

/-- Zero total mass of $K_{dd}^\alpha$: `∑' n : ℤ, fracTwoStepCoeff α n = 0`. -/
theorem tsum_fracTwoStepCoeff_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' n : ℤ, fracTwoStepCoeff α n) = 0 := by
  have hsupp : Function.support (fracTwoStepCoeff α) ⊆ Set.range (fun k : ℤ ↦ 2 * k) := by
    intro n hn; rw [Function.mem_support] at hn; by_contra hnr
    have hnot : ¬ Even n := fun ⟨k, hk⟩ ↦ hnr ⟨k, by dsimp only; omega⟩
    exact hn (by rw [fracTwoStepCoeff_def, ite_eq_right hnot])
  rw [← mul_two_int_injective.tsum_eq hsupp]
  refine (tsum_congr fun k ↦ ?_).trans (tsum_fracLapCoeff_eq_zero hα0 hα1)
  rw [fracTwoStepCoeff_def, ite_eq_left (even_two_mul k), show 2 * k / 2 = k by omega]

/-- Exact Fourier integral representation of $K_{dd}^\alpha(n)$ for $\alpha \in (0, 1)$:
`fracTwoStepCoeff α n = (2π)⁻¹ * Re ∫_{-π}^π (4 sin² θ)^α e^{-i n θ} dθ`. -/
theorem fracTwoStepCoeff_eq_fourier_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℤ) :
    fracTwoStepCoeff α n =
      (2 * Real.pi)⁻¹ *
        (∫ θ in -Real.pi..Real.pi,
          ((4 * (Real.sin θ) ^ 2 : ℝ) : ℂ) ^ (α : ℂ) *
            Complex.exp (-((n : ℂ) * θ * Complex.I))).re := by
  rw [re_fourier_integral_nonneg_cpow hα0 (by fun_prop) (fun _ ↦ by positivity) n]
  let f : ℝ → ℝ := fun θ ↦ (4 * (Real.sin θ) ^ 2) ^ α * Real.cos ((n : ℝ) * θ)
  have hf_cont : Continuous f :=
    ((Real.continuous_rpow_const hα0.le).comp (by fun_prop)).mul (by fun_prop)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hf_cont.intervalIntegrable (μ := volume) 0 Real.pi)
  have hshift := intervalIntegral.integral_comp_sub_right f Real.pi (a := 0) (b := Real.pi)
  simp only [zero_sub, sub_self] at hshift
  change _ = (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, f θ
  rw [← hsplit, ← hshift, fracTwoStepCoeff_def]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hnat : fracLapCoeff α k = fracLapCoeff α (k.natAbs : ℤ) := by
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k <;> simp
    rw [ite_eq_left ⟨k, rfl⟩, show (k + k) / 2 = k by omega, hnat,
      ← integral_sin_rpow_mul_cos_two_nat hα0 hα1 k.natAbs]
    have hf_shift : (∫ θ in (0 : ℝ)..Real.pi, f (θ - Real.pi)) = ∫ θ in (0 : ℝ)..Real.pi, f θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only [f]
        have hcos_per : Real.cos (((k + k : ℤ) : ℝ) * (θ - Real.pi)) =
            Real.cos (((k + k : ℤ) : ℝ) * θ) := by
          rw [show ((k + k : ℤ) : ℝ) * (θ - Real.pi) =
            ((k + k : ℤ) : ℝ) * θ + (-k : ℤ) * (2 * Real.pi) by push_cast; ring]
          exact Real.cos_add_int_mul_two_pi _ (-k)
        rw [Real.sin_sub_pi, neg_sq, hcos_per]
    have hf_eval : (∫ θ in (0 : ℝ)..Real.pi, f θ) =
        (2 : ℝ) ^ (2 * α) * ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) ^ (2 * α) * Real.cos (2 * (k.natAbs : ℝ) * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      dsimp only [f]
      have hcos_abs : Real.cos (((k + k : ℤ) : ℝ) * θ) =
          Real.cos (2 * (k.natAbs : ℝ) * θ) := by
        obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
        · simp [two_mul, add_mul]
        · simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_add, Int.cast_neg,
            Int.cast_natCast]
          rw [show (-(m : ℝ) + -(m : ℝ)) * θ = -(2 * (m : ℝ) * θ) by ring, Real.cos_neg]
      rw [show 4 * (Real.sin θ) ^ 2 = (2 * Real.sin θ) ^ 2 by ring,
        ← Real.rpow_natCast (2 * Real.sin θ) 2, ← Real.rpow_mul (by positivity),
        Real.mul_rpow two_pos.le hsin, hcos_abs]
      push_cast; ring
    rw [hf_shift, hf_eval]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp; ring
  · rw [ite_eq_right (Int.not_even_iff_odd.mpr ⟨k, rfl⟩)]
    have hf_neg : (∫ θ in (0 : ℝ)..Real.pi, f (θ - Real.pi)) = -∫ θ in (0 : ℝ)..Real.pi, f θ := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [f]
      have hcos_anti : Real.cos (((2 * k + 1 : ℤ) : ℝ) * (θ - Real.pi)) =
          -Real.cos (((2 * k + 1 : ℤ) : ℝ) * θ) := by
        rw [show ((2 * k + 1 : ℤ) : ℝ) * (θ - Real.pi) =
          (((2 * k + 1 : ℤ) : ℝ) * θ - Real.pi) + (-k : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_sub_pi]
      rw [Real.sin_sub_pi, neg_sq, hcos_anti, mul_neg]
    rw [hf_neg, neg_add_cancel, mul_zero]

end Papers.arxiv_2207_14110
