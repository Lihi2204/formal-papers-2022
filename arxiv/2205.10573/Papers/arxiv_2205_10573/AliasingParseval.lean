module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v2), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Continuous Fourier and Chebyshev Relative Aliasing Errors and Parseval Identities

Continuous Fourier and Chebyshev-`T` spectral mode coefficients, relative $L^2$ aliasing error
functionals on `[-1, 1]`, Parseval energy identities, and orthogonal-projection residual
characterizations from V. Fanaskov and I. Oseledets, *Spectral Neural Operators*
(`arXiv:2205.10573v2`):

1. **Relative aliasing error functionals**: `realFourierModeCoeff`, `fourierAliasingError`, and
   refined-grid `fourierAliasingErrorRefined` on `[-1, 1]` with respect to `x ↦ exp(i π k x)`,
   together with `chebyshevModeCoeff`, `chebyshevAliasingError`, and
   `chebyshevAliasingErrorRefined` on `[-1, 1]` with respect to `measureT`.
2. **Parseval and orthogonal-projection residual identities**:
   `realFourierModeCoeff_eq_fourierCoeffOn`, `hasSum_two_mul_norm_realFourierModeCoeff_sq`,
   `tsum_fourierAliasing_tail_eq_sub`, `tsum_fourierAliasing_tail_eq_integral_norm_sq`, and their
   weighted Chebyshev counterparts `hasSum_chebyshevModeCoeff_sq_mul_weight`,
   `tsum_chebyshevAliasing_tail_eq_sub`, and
   `tsum_chebyshevAliasing_tail_eq_integral_sub_sq_measureT`, plus reusable harmonic and
   cosine-transform integration lemmas (`integral_exp_pi_int_mul`,
   `even_intervalIntegral_neg_one_one`, `realFourierModeCoeff_comp_cos_pi`,
   `intervalIntegral_tsum_of_norm_le`).

## Main declarations

* `realFourierModeCoeff`, `realFourierModeCoeff_def`, `fourierAliasingError`,
  `fourierAliasingError_def`, `fourierAliasingErrorRefined`, `fourierAliasingErrorRefined_def`,
  `fourierAliasingErrorRefined_one`.
* `chebyshevModeCoeff`, `chebyshevModeCoeff_def`, `chebyshevAliasingError`,
  `chebyshevAliasingError_def`, `chebyshevAliasingErrorRefined`,
  `chebyshevAliasingErrorRefined_def`, `chebyshevAliasingErrorRefined_one`.
* `realFourierModeCoeff_eq_fourierCoeffOn`, `hasSum_two_mul_norm_realFourierModeCoeff_sq`,
  `integral_exp_pi_int_mul`, `tsum_fourierAliasing_tail_eq_sub`,
  `tsum_fourierAliasing_tail_eq_integral_norm_sq`.
* `even_intervalIntegral_neg_one_one`, `realFourierModeCoeff_comp_cos_pi`,
  `intervalIntegral_tsum_of_norm_le`, `hasSum_chebyshevModeCoeff_sq_mul_weight`,
  `tsum_chebyshevAliasing_tail_eq_sub`, `tsum_chebyshevAliasing_tail_eq_integral_sub_sq_measureT`.

## Source correspondence

* V. Fanaskov and I. Oseledets, *Spectral Neural Operators*, `arXiv:2205.10573v2`
  (`https://arxiv.org/abs/2205.10573`, CC0 1.0): Section 3.1 (Eq. (1)) and
  Appendix A (Eqs. (14)–(16), including the refined-grid aliasing functional `E_a(f, σ, k)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10573

open MeasureTheory Set Complex intervalIntegral Polynomial.Chebyshev
open scoped Real Topology ComplexConjugate

/-! ### 1. Continuous Fourier and Chebyshev Relative Aliasing Errors on `[-1, 1]` -/

section AliasingDefinitions

/-- Continuous Fourier mode coefficient of `g : ℝ → ℝ` on `[-1, 1]` with respect to
`φ_i(x) = exp(i π i x)` (`‖φ_i‖_{L^2([-1,1])}^2 = 2`). -/
@[nolint defsWithUnderscore]
noncomputable def realFourierModeCoeff (g : ℝ → ℝ) (i : ℤ) : ℂ :=
  (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
    (g x : ℂ) * Complex.exp (-Complex.I * Real.pi * (i : ℂ) * (x : ℂ))

/-- Definitional unfolding of `realFourierModeCoeff`. -/
theorem realFourierModeCoeff_def (g : ℝ → ℝ) (i : ℤ) :
    realFourierModeCoeff g i = (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
      (g x : ℂ) * Complex.exp (-Complex.I * Real.pi * (i : ℂ) * (x : ℂ)) := by rfl

/-- Relative $L^2([-1, 1])$ Fourier aliasing error `‖∑_{|i| > N} c_i φ_i‖_2 / ‖σ(f)‖_2` of `σ ∘ f`
at frequency cutoff `N`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierAliasingError (N : ℕ) (f σ : ℝ → ℝ) : ℝ :=
  Real.sqrt (∑' i : {i : ℤ // N < i.natAbs}, 2 * ‖realFourierModeCoeff (σ ∘ f) i.1‖ ^ 2) /
    Real.sqrt (∫ x in (-1 : ℝ)..1, (σ (f x)) ^ 2)

/-- Definitional unfolding of `fourierAliasingError`. -/
theorem fourierAliasingError_def (N : ℕ) (f σ : ℝ → ℝ) :
    fourierAliasingError N f σ =
      Real.sqrt (∑' i : {i : ℤ // N < i.natAbs}, 2 * ‖realFourierModeCoeff (σ ∘ f) i.1‖ ^ 2) /
        Real.sqrt (∫ x in (-1 : ℝ)..1, (σ (f x)) ^ 2) := by rfl

/-- Refined-grid relative $L^2([-1, 1])$ Fourier aliasing error `E_a(f, σ, k)` at cutoff `k * N`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierAliasingErrorRefined (N k : ℕ) (f σ : ℝ → ℝ) : ℝ :=
  fourierAliasingError (k * N) f σ

/-- Definitional unfolding of `fourierAliasingErrorRefined`. -/
theorem fourierAliasingErrorRefined_def (N k : ℕ) (f σ : ℝ → ℝ) :
    fourierAliasingErrorRefined N k f σ = fourierAliasingError (k * N) f σ := by rfl

/-- At grid refinement factor `k = 1`, `fourierAliasingErrorRefined` reduces to
`fourierAliasingError`. -/
@[simp, grind =]
theorem fourierAliasingErrorRefined_one (N : ℕ) (f σ : ℝ → ℝ) :
    fourierAliasingErrorRefined N 1 f σ = fourierAliasingError N f σ := by
  simp [fourierAliasingErrorRefined]

/-- Continuous Chebyshev-`T` expansion coefficient of `g : ℝ → ℝ` on `[-1, 1]` with respect to
`measureT`, normalized so that `g = ∑_{i=0}^∞ a_i T_i`. -/
@[nolint defsWithUnderscore]
noncomputable def chebyshevModeCoeff (g : ℝ → ℝ) (i : ℕ) : ℝ :=
  (if i = 0 then 1 / Real.pi else 2 / Real.pi) * ∫ x, g x * (T ℝ i).eval x ∂measureT

/-- Definitional unfolding of `chebyshevModeCoeff`. -/
theorem chebyshevModeCoeff_def (g : ℝ → ℝ) (i : ℕ) :
    chebyshevModeCoeff g i =
      (if i = 0 then 1 / Real.pi else 2 / Real.pi) * ∫ x, g x * (T ℝ i).eval x ∂measureT := by rfl

/-- Relative Chebyshev-weighted $L^2(\mu_T)$ aliasing error of `σ ∘ f` at degree cutoff `N`. -/
@[nolint defsWithUnderscore]
noncomputable def chebyshevAliasingError (N : ℕ) (f σ : ℝ → ℝ) : ℝ :=
  Real.sqrt (∑' i : {i : ℕ // N < i},
      chebyshevModeCoeff (σ ∘ f) i.1 ^ 2 * (if i.1 = 0 then Real.pi else Real.pi / 2)) /
    Real.sqrt (∫ x, (σ (f x)) ^ 2 ∂measureT)

/-- Definitional unfolding of `chebyshevAliasingError`. -/
theorem chebyshevAliasingError_def (N : ℕ) (f σ : ℝ → ℝ) :
    chebyshevAliasingError N f σ =
      Real.sqrt (∑' i : {i : ℕ // N < i},
          chebyshevModeCoeff (σ ∘ f) i.1 ^ 2 * (if i.1 = 0 then Real.pi else Real.pi / 2)) /
        Real.sqrt (∫ x, (σ (f x)) ^ 2 ∂measureT) := by rfl

/-- Refined-grid relative Chebyshev-weighted aliasing error `E_a(f, σ, k)` at cutoff `k * N`. -/
@[nolint defsWithUnderscore]
noncomputable def chebyshevAliasingErrorRefined (N k : ℕ) (f σ : ℝ → ℝ) : ℝ :=
  chebyshevAliasingError (k * N) f σ

/-- Definitional unfolding of `chebyshevAliasingErrorRefined`. -/
theorem chebyshevAliasingErrorRefined_def (N k : ℕ) (f σ : ℝ → ℝ) :
    chebyshevAliasingErrorRefined N k f σ = chebyshevAliasingError (k * N) f σ := by rfl

/-- At grid refinement factor `k = 1`, `chebyshevAliasingErrorRefined` reduces to
`chebyshevAliasingError`. -/
@[simp, grind =]
theorem chebyshevAliasingErrorRefined_one (N : ℕ) (f σ : ℝ → ℝ) :
    chebyshevAliasingErrorRefined N 1 f σ = chebyshevAliasingError N f σ := by
  simp [chebyshevAliasingErrorRefined]

end AliasingDefinitions

/-! ### 2. Parseval Identities and Orthogonal-Projection Residuals -/

section ParsevalAndResiduals

/-- `realFourierModeCoeff g i` agrees with `fourierCoeffOn` on `(-1, 1]` (`AddCircle 2`). -/
theorem realFourierModeCoeff_eq_fourierCoeffOn (g : ℝ → ℝ) (i : ℤ) :
    realFourierModeCoeff g i =
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x ↦ (g x : ℂ)) i := by
  rw [fourierCoeffOn_eq_integral, realFourierModeCoeff_def]
  have hlen : (1 : ℝ) - (-1) = 2 := by norm_num
  simp only [hlen, one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, hlen, Complex.ofReal_ofNat]
  rw [show 2 * ↑π * I * ↑(-i) * ↑x / 2 = -I * ↑π * ↑i * ↑x by push_cast; ring, mul_comm]

/-- **Fourier Parseval identity on `[-1, 1]`.** For `g ∈ L^2((-1, 1])`, the mode energies
`2 * ‖realFourierModeCoeff g i‖^2` sum over `i : ℤ` to `∫_{-1}^1 g(x)^2 dx`. -/
theorem hasSum_two_mul_norm_realFourierModeCoeff_sq {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-1 : ℝ) 1))) :
    HasSum (fun i : ℤ ↦ 2 * ‖realFourierModeCoeff g i‖ ^ 2) (∫ x in (-1 : ℝ)..1, (g x) ^ 2) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hp : HasSum (fun i : ℤ ↦ 2 * ‖realFourierModeCoeff g i‖ ^ 2)
      (2 * ((1 - (-1 : ℝ))⁻¹ • ∫ x in (-1 : ℝ)..1, ‖(g x : ℂ)‖ ^ 2)) :=
    ((hasSum_sq_fourierCoeffOn hab hg.ofReal).mul_left (2 : ℝ)).congr_fun fun i ↦ by
      rw [realFourierModeCoeff_eq_fourierCoeffOn]; rfl
  have hnorm : ∫ x in (-1 : ℝ)..1, ‖(g x : ℂ)‖ ^ 2 = ∫ x in (-1 : ℝ)..1, (g x) ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [show 2 * ((1 - (-1 : ℝ))⁻¹ • ∫ x in (-1 : ℝ)..1, ‖(g x : ℂ)‖ ^ 2) =
    ∫ x in (-1 : ℝ)..1, (g x) ^ 2 by rw [smul_eq_mul, hnorm]; ring] at hp

private lemma memLp_two_Ioc_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    MemLp g 2 (volume.restrict (Ioc (-1 : ℝ) 1)) :=
  hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2

/-- Orthogonality integral of complex trigonometric harmonics on `[-1, 1]`:
`∫_{-1}^1 exp(i π m x) dx` equals `2` when `m = 0` and `0` for `m ≠ 0`. -/
theorem integral_exp_pi_int_mul (m : ℤ) :
    ∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * Real.pi * (m : ℂ) * (x : ℂ)) =
      if m = 0 then 2 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp; norm_num
  · simp only [hm, ↓reduceIte]
    set c : ℂ := Complex.I * Real.pi * (m : ℂ)
    have hc : c ≠ 0 := by
      simp [c, mul_eq_zero, Complex.I_ne_zero, Real.pi_ne_zero, hm]
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x :=
      fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
          simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
    have heq : ∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * Real.pi * (m : ℂ) * (x : ℂ)) =
        ∫ x in (-1 : ℝ)..1, Complex.exp (c * (x : ℂ)) :=
      intervalIntegral.integral_congr fun x _ ↦ by simp only [c, mul_assoc]
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Continuous.comp Complex.continuous_exp (by fun_prop)).intervalIntegrable _ _),
      show c * ((1 : ℝ) : ℂ) = c * ((-1 : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by
        simp only [c]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

private lemma conj_exp_pi_int_mul (k : ℤ) (x : ℝ) :
    conj (Complex.exp (Complex.I * Real.pi * (k : ℂ) * (x : ℂ))) =
      Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]

/-- **Fourier tail-energy identity.** For `g` continuous on `[-1, 1]` and cutoff `N : ℕ`, the
unresolved harmonic energy `∑'_{|i| > N} 2 ‖c_i‖^2` equals `∫_{-1}^1 g(x)^2 dx` minus the finite
resolved mode sum `∑_{i = -N}^N 2 ‖c_i‖^2`. -/
theorem tsum_fourierAliasing_tail_eq_sub {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (N : ℕ) :
    (∑' i : {i : ℤ // N < i.natAbs}, 2 * ‖realFourierModeCoeff g i.1‖ ^ 2) =
      (∫ x in (-1 : ℝ)..1, (g x) ^ 2) -
        ∑ i ∈ Finset.Icc (-(N : ℤ)) N, 2 * ‖realFourierModeCoeff g i‖ ^ 2 := by
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hcompl := s.hasSum_iff_compl.mp
    (hasSum_two_mul_norm_realFourierModeCoeff_sq (memLp_two_Ioc_of_continuousOn hg))
  let hequiv : {i : ℤ // N < i.natAbs} ≃ {i : ℤ // i ∉ s} :=
    { toFun := fun i ↦ ⟨i.1, by simp only [s, Finset.mem_Icc, not_and_or, not_le]; omega⟩
      invFun := fun i ↦ ⟨i.1, by
        have hi := i.2; simp only [s, Finset.mem_Icc, not_and_or, not_le] at hi; omega⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (hequiv.hasSum_iff.mpr hcompl).tsum_eq

/-- **Orthogonal-projection residual characterization of Fourier aliasing.** For `g` continuous on
`[-1, 1]`, the unresolved harmonic energy `∑'_{|i| > N} 2 ‖c_i‖^2` equals the squared $L^2([-1, 1])$
norm of `g(x) - ∑_{i = -N}^N c_i exp(i π i x)`. -/
theorem tsum_fourierAliasing_tail_eq_integral_norm_sq {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (N : ℕ) :
    (∑' i : {i : ℤ // N < i.natAbs}, 2 * ‖realFourierModeCoeff g i.1‖ ^ 2) =
      ∫ x in (-1 : ℝ)..1,
        ‖(g x : ℂ) - ∑ i ∈ Finset.Icc (-(N : ℤ)) N,
          realFourierModeCoeff g i *
            Complex.exp (Complex.I * Real.pi * (i : ℂ) * (x : ℂ))‖ ^ 2 := by
  rw [tsum_fourierAliasing_tail_eq_sub hg N]
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let c : ℤ → ℂ := realFourierModeCoeff g
  let e : ℤ → ℝ → ℂ := fun i x ↦ Complex.exp (Complex.I * Real.pi * (i : ℂ) * (x : ℂ))
  have hgu : ContinuousOn g (uIcc (-1 : ℝ) 1) := by rwa [uIcc_of_le (by norm_num)]
  have hg_int : IntervalIntegrable (fun x ↦ (g x : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp_continuousOn hgu).intervalIntegrable
  have hgsq_int : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume (-1) 1 :=
    (hgu.pow 2).intervalIntegrable
  have he_cont : ∀ i : ℤ, Continuous (e i) := fun i ↦ Complex.continuous_exp.comp (by fun_prop)
  have hS_cont : Continuous (fun x : ℝ ↦ ∑ i ∈ s, c i * e i x) := by fun_prop
  have hpt : ∀ x : ℝ, ‖(g x : ℂ) - ∑ i ∈ s, c i * e i x‖ ^ 2 =
      (g x) ^ 2 - 2 * ((g x : ℂ) * conj (∑ i ∈ s, c i * e i x)).re +
        ((∑ i ∈ s, c i * e i x) * conj (∑ j ∈ s, c j * e j x)).re := fun x ↦ by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal,
      ← Complex.ofReal_re (Complex.normSq (∑ i ∈ s, c i * e i x)), ← Complex.mul_conj]; ring
  rw [intervalIntegral.integral_congr fun x _ ↦ hpt x]
  have hprod_int : IntervalIntegrable (fun x ↦ (g x : ℂ) * conj (∑ i ∈ s, c i * e i x))
      volume (-1) 1 := hg_int.mul_continuousOn (Complex.continuous_conj.comp hS_cont).continuousOn
  have hi_cross : IntervalIntegrable
      (fun x ↦ 2 * ((g x : ℂ) * conj (∑ i ∈ s, c i * e i x)).re) volume (-1) 1 :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hgu).mul
        (Complex.continuous_conj.comp hS_cont).continuousOn))).intervalIntegrable
  have hSS_cont : Continuous (fun x : ℝ ↦ (∑ i ∈ s, c i * e i x) * conj (∑ j ∈ s, c j * e j x)) :=
    hS_cont.mul (Complex.continuous_conj.comp hS_cont)
  have hi_quad : IntervalIntegrable
      (fun x ↦ ((∑ i ∈ s, c i * e i x) * conj (∑ j ∈ s, c j * e j x)).re) volume (-1) 1 :=
    (Complex.continuous_re.comp hSS_cont).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (by exact hgsq_int.sub hi_cross) hi_quad,
    intervalIntegral.integral_sub hgsq_int hi_cross, intervalIntegral.integral_const_mul]
  have hcross_eval : ∫ x in (-1 : ℝ)..1, ((g x : ℂ) * conj (∑ i ∈ s, c i * e i x)).re =
      ∑ i ∈ s, 2 * ‖c i‖ ^ 2 := by
    change ∫ x in (-1 : ℝ)..1, Complex.reCLM ((g x : ℂ) * conj (∑ i ∈ s, c i * e i x)) = _
    rw [Complex.reCLM.intervalIntegral_comp_comm hprod_int]
    simp_rw [map_sum, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (hg_int.mul_continuousOn (Complex.continuous_conj.comp
        (continuous_const.mul (he_cont i))).continuousOn :
        IntervalIntegrable (fun x ↦ (g x : ℂ) * conj (c i * e i x)) volume (-1) 1),
      Complex.reCLM_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [map_mul, e, conj_exp_pi_int_mul, show ∀ x, (g x : ℂ) * (conj (c i) *
      Complex.exp (-Complex.I * Real.pi * (i : ℂ) * (x : ℂ))) = conj (c i) *
      ((g x : ℂ) * Complex.exp (-Complex.I * Real.pi * (i : ℂ) * (x : ℂ))) from fun _ ↦ by ring]
    rw [intervalIntegral.integral_const_mul, show ∫ x in (-1 : ℝ)..1,
      (g x : ℂ) * Complex.exp (-Complex.I * Real.pi * (i : ℂ) * (x : ℂ)) = 2 * c i by
      simp only [c, realFourierModeCoeff_def]; ring,
      show conj (c i) * (2 * c i) = (2 : ℂ) * (c i * conj (c i)) by ring,
      Complex.mul_conj, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.sq_norm]
  have hquad_eval :
      ∫ x in (-1 : ℝ)..1, ((∑ i ∈ s, c i * e i x) * conj (∑ j ∈ s, c j * e j x)).re =
        ∑ i ∈ s, 2 * ‖c i‖ ^ 2 := by
    change ∫ x in (-1 : ℝ)..1,
      Complex.reCLM ((∑ i ∈ s, c i * e i x) * conj (∑ j ∈ s, c j * e j x)) = _
    rw [Complex.reCLM.intervalIntegral_comp_comm (hSS_cont.intervalIntegrable _ _)]
    simp_rw [map_sum, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      ((Continuous.intervalIntegrable (by fun_prop) _ _) :
        IntervalIntegrable (fun x ↦ c i * e i x * ∑ j ∈ s, conj (c j * e j x)) volume (-1) 1),
      Complex.reCLM_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      ((Continuous.intervalIntegrable (by fun_prop) _ _) :
        IntervalIntegrable (fun x ↦ c i * e i x * conj (c j * e j x)) volume (-1) 1)]
    have hortho : ∀ j ∈ s, (∫ x in (-1 : ℝ)..1, c i * e i x * conj (c j * e j x)) =
        if j = i then ((2 * ‖c i‖ ^ 2 : ℝ) : ℂ) else 0 := fun j _ ↦ by
      have heij : ∀ x : ℝ, c i * e i x * conj (c j * e j x) = (c i * conj (c j)) *
          Complex.exp (Complex.I * Real.pi * ((i - j : ℤ) : ℂ) * (x : ℂ)) := fun x ↦ by
        simp only [e, map_mul, conj_exp_pi_int_mul]
        have hexp : Complex.exp (I * ↑π * ↑i * ↑x) * Complex.exp (-I * ↑π * ↑j * ↑x) =
            Complex.exp (I * ↑π * ↑(i - j) * ↑x) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination (c i * conj (c j)) * hexp
      simp_rw [heij, intervalIntegral.integral_const_mul, integral_exp_pi_int_mul]
      by_cases hji : j = i
      · subst hji; simp [Complex.mul_conj, Complex.sq_norm, mul_comm]
      · simp [hji, sub_ne_zero.mpr (Ne.symm hji)]
    rw [Finset.sum_congr rfl hortho, Finset.sum_ite_eq' s i,
      ite_eq_left_iff.mpr fun h ↦ (h hi).elim, Complex.ofReal_re]
  rw [hcross_eval, hquad_eval]; ring

/-- For a continuous even function `F : ℝ → E` into a real normed space, the integral over
`[-1, 1]` is twice the integral over `[0, 1]`. -/
theorem even_intervalIntegral_neg_one_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} (hF : Continuous F) (heven : ∀ t : ℝ, F (-t) = F t) :
    ∫ t in (-1 : ℝ)..1, F t = (2 : ℝ) • ∫ t in (0 : ℝ)..1, F t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (-1) 0) (hF.intervalIntegrable (μ := volume) 0 1)]
  have hneg : ∫ t in (-1 : ℝ)..0, F t = ∫ t in (0 : ℝ)..1, F t := by
    have hcomp := intervalIntegral.integral_comp_neg F (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ heven t
  rw [hneg, two_smul]

/-- The `k`-th continuous Fourier mode coefficient of `t ↦ g(cos(π t))` on `[-1, 1]` equals the
cosine transform `(1 / π) ∫_0^π g(cos θ) cos(k θ) dθ`. -/
theorem realFourierModeCoeff_comp_cos_pi (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (k : ℤ) :
    realFourierModeCoeff (fun t ↦ g (Real.cos (Real.pi * t))) k =
      ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.cos ((k : ℝ) * θ) : ℝ) := by
  have hcont : Continuous (fun t : ℝ ↦ g (Real.cos (Real.pi * t))) :=
    hg.comp_continuous (Real.continuous_cos.comp (by fun_prop)) fun _ ↦ Real.cos_mem_Icc _
  rw [realFourierModeCoeff_def]
  let F : ℝ → ℂ := fun t ↦
    (g (Real.cos (Real.pi * t)) : ℂ) * Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (t : ℂ))
  have hFp_cont : Continuous (fun t : ℝ ↦
      (g (Real.cos (Real.pi * t)) : ℂ) * Complex.exp (Complex.I * Real.pi * (k : ℂ) * (t : ℂ))) :=
    (Complex.continuous_ofReal.comp hcont).mul (Complex.continuous_exp.comp (by fun_prop))
  have hF_cont : Continuous F :=
    (Complex.continuous_ofReal.comp hcont).mul (Complex.continuous_exp.comp (by fun_prop))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (-1) 0) (hF_cont.intervalIntegrable 0 1)]
  have hneg : ∫ t in (-1 : ℝ)..0, F t = ∫ t in (0 : ℝ)..1,
      (g (Real.cos (Real.pi * t)) : ℂ) *
        Complex.exp (Complex.I * Real.pi * (k : ℂ) * (t : ℂ)) := by
    have hcomp := intervalIntegral.integral_comp_neg F (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [F, mul_neg, Real.cos_neg, Complex.ofReal_neg]; congr 2; ring
  rw [hneg, ← intervalIntegral.integral_add
    (hFp_cont.intervalIntegrable 0 1) (hF_cont.intervalIntegrable 0 1)]
  have hcos : ∀ t : ℝ,
      (g (Real.cos (Real.pi * t)) : ℂ) * Complex.exp (Complex.I * Real.pi * (k : ℂ) * (t : ℂ)) +
        F t = 2 * ((g (Real.cos (Real.pi * t)) * Real.cos (Real.pi * (k : ℝ) * t) : ℝ) : ℂ) :=
    fun t ↦ by
      dsimp only [F]; rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      rw [show ((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * I = I * ↑π * ↑k * ↑t by push_cast; ring,
        show -((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * I = -I * ↑π * ↑k * ↑t by push_cast; ring]
      ring
  simp_rw [hcos, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [show (1 / 2 : ℂ) * (2 * ↑(∫ x in (0 : ℝ)..1,
      g (Real.cos (Real.pi * x)) * Real.cos (Real.pi * (k : ℝ) * x))) =
      ↑(∫ x in (0 : ℝ)..1, g (Real.cos (Real.pi * x)) * Real.cos (Real.pi * (k : ℝ) * x)) by ring]
  congr 1
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ g (Real.cos θ) * Real.cos ((k : ℝ) * θ)) Real.pi_ne_zero (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hscale
  have hrew : ∫ t in (0 : ℝ)..1, g (Real.cos (Real.pi * t)) * Real.cos (Real.pi * (k : ℝ) * t) =
      ∫ t in (0 : ℝ)..1, g (Real.cos (Real.pi * t)) * Real.cos ((k : ℝ) * (Real.pi * t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by congr 2; ring
  rw [hrew, hscale, one_div]

/-- Dominated termwise interval integration on `[a, b]` for a series of continuous functions
`F i : ℝ → E` uniformly bounded in norm by a summable sequence `u : ℕ → ℝ`. -/
theorem intervalIntegral_tsum_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {u : ℕ → ℝ} (hu : Summable u)
    (F : ℕ → ℝ → E) (hF_cont : ∀ i, Continuous (F i)) (hF_le : ∀ i x, ‖F i x‖ ≤ u i) :
    ∫ x in a..b, (∑' i : ℕ, F i x) = ∑' i : ℕ, ∫ x in a..b, F i x := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine (MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun i ↦ (hF_cont i).integrableOn_Ioc) ?_).symm
  refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun i ↦ ?_) (hu.mul_left (b - a))
  calc ∫ x in Ioc a b, ‖F i x‖ ≤ ∫ _ in Ioc a b, u i :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrableOn_const (by simp)) (Filter.Eventually.of_forall fun x ↦ hF_le i x)
    _ = (b - a) * u i := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]

/-- **Weighted Chebyshev Parseval identity on `[-1, 1]`.** For `g` continuous on `[-1, 1]`, the
weighted Chebyshev mode energies `a_i^2 * ‖T_i‖_{\mu_T}^2` sum to `∫ g(x)^2 d\mu_T(x)`. -/
theorem hasSum_chebyshevModeCoeff_sq_mul_weight {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    HasSum (fun i : ℕ ↦
        chebyshevModeCoeff g i ^ 2 * (if i = 0 then Real.pi else Real.pi / 2))
      (∫ x, (g x) ^ 2 ∂measureT) := by
  let G : ℝ → ℝ := fun t ↦ g (Real.cos (Real.pi * t))
  have hG_cont : Continuous G :=
    hg.comp_continuous (Real.continuous_cos.comp (by fun_prop)) fun _ ↦ Real.cos_mem_Icc _
  have hF := hasSum_two_mul_norm_realFourierModeCoeff_sq
    (memLp_two_Ioc_of_continuousOn hG_cont.continuousOn)
  have hfold := (hF.nat_add_neg.sub
    (hasSum_ite_eq (0 : ℕ) (2 * ‖realFourierModeCoeff G 0‖ ^ 2))).mul_left (Real.pi / 2)
  have hInorm : ∀ k : ℤ, ‖realFourierModeCoeff G k‖ ^ 2 =
      ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.cos ((k : ℝ) * θ)) ^ 2 :=
    fun k ↦ by
      rw [realFourierModeCoeff_comp_cos_pi g hg k, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : ℕ,
      (Real.pi / 2) * (2 * ‖realFourierModeCoeff G (i : ℤ)‖ ^ 2 +
        2 * ‖realFourierModeCoeff G (-(i : ℤ))‖ ^ 2 -
        if i = 0 then 2 * ‖realFourierModeCoeff G 0‖ ^ 2 else 0) =
      chebyshevModeCoeff g i ^ 2 * (if i = 0 then Real.pi else Real.pi / 2) := fun i ↦ by
    have hneg_eq : ‖realFourierModeCoeff G (-(i : ℤ))‖ ^ 2 =
        ‖realFourierModeCoeff G (i : ℤ)‖ ^ 2 := by
      rw [hInorm, hInorm]; congr 2
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Int.cast_neg, neg_mul, Real.cos_neg]
    have hcheb : ∫ x, g x * (T ℝ i).eval x ∂measureT =
        ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.cos ((i : ℝ) * θ) := by
      rw [integral_measureT_eq_integral_cos]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [T_real_cos, Int.cast_natCast]
    rw [hneg_eq, chebyshevModeCoeff_def, hcheb]
    by_cases hi : i = 0
    · subst hi; simp only [Nat.cast_zero, ↓reduceIte]
      rw [hInorm 0]; simp only [Int.cast_zero]; ring
    · rw [hInorm i]; simp only [Int.cast_natCast, hi, ↓reduceIte]; ring
  have hG_int : (Real.pi / 2) * (∫ t in (-1 : ℝ)..1, (G t) ^ 2) = ∫ x, (g x) ^ 2 ∂measureT := by
    rw [integral_measureT_eq_integral_cos,
      even_intervalIntegral_neg_one_one (F := fun t ↦ (G t) ^ 2) (Continuous.pow hG_cont 2)
        (fun t ↦ by simp [G, mul_neg, Real.cos_neg]), smul_eq_mul]
    have hscale := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ (g (Real.cos θ)) ^ 2) Real.pi_ne_zero (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hscale
    change (Real.pi / 2) * (2 * ∫ t in (0 : ℝ)..1, (g (Real.cos (Real.pi * t))) ^ 2) = _
    rw [← mul_assoc, div_mul_cancel₀ _ two_ne_zero, hscale, ← mul_assoc,
      mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  simpa only [hterm, add_sub_cancel_right, hG_int] using hfold

/-- **Chebyshev tail-energy identity.** For `g` continuous on `[-1, 1]`, the unresolved Chebyshev
energy above degree `N` equals `∫ g^2 d\mu_T` minus the partial sum up to `N`. -/
theorem tsum_chebyshevAliasing_tail_eq_sub {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (N : ℕ) :
    (∑' i : {i : ℕ // N < i},
        chebyshevModeCoeff g i.1 ^ 2 * (if i.1 = 0 then Real.pi else Real.pi / 2)) =
      (∫ x, (g x) ^ 2 ∂measureT) -
        ∑ i ∈ Finset.range (N + 1),
          chebyshevModeCoeff g i ^ 2 * (if i = 0 then Real.pi else Real.pi / 2) := by
  let s : Finset ℕ := Finset.range (N + 1)
  have hcompl := s.hasSum_iff_compl.mp (hasSum_chebyshevModeCoeff_sq_mul_weight hg)
  let hequiv : {i : ℕ // N < i} ≃ {i : ℕ // i ∉ s} :=
    { toFun := fun i ↦ ⟨i.1, by simp only [s, Finset.mem_range, not_lt]; omega⟩
      invFun := fun i ↦ ⟨i.1, by
        have hi := i.2; simp only [s, Finset.mem_range, not_lt] at hi; omega⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (hequiv.hasSum_iff.mpr hcompl).tsum_eq

/-- **Weighted $L^2(\mu_T)$ projection-residual characterization of Chebyshev aliasing.** For `g`
continuous on `[-1, 1]`, the unresolved Chebyshev energy above degree `N` equals the weighted
squared residual `∫ (g(x) - ∑_{i=0}^N a_i T_i(x))^2 d\mu_T(x)`. -/
theorem tsum_chebyshevAliasing_tail_eq_integral_sub_sq_measureT {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (N : ℕ) :
    (∑' i : {i : ℕ // N < i},
        chebyshevModeCoeff g i.1 ^ 2 * (if i.1 = 0 then Real.pi else Real.pi / 2)) =
      ∫ x, (g x - ∑ i ∈ Finset.range (N + 1), chebyshevModeCoeff g i * (T ℝ i).eval x) ^ 2
        ∂measureT := by
  rw [tsum_chebyshevAliasing_tail_eq_sub hg N]
  let s : Finset ℕ := Finset.range (N + 1)
  let a : ℕ → ℝ := chebyshevModeCoeff g
  have hT_cont : ∀ i : ℕ, Continuous (fun x : ℝ ↦ (T ℝ i).eval x) := fun i ↦ (T ℝ i).continuous
  have hS_cont : Continuous (fun x : ℝ ↦ ∑ i ∈ s, a i * (T ℝ i).eval x) := by fun_prop
  have hg2 : Integrable (fun x ↦ (g x) ^ 2) measureT := integrable_measureT (hg.pow 2)
  have hcross_int : Integrable (fun x ↦ 2 * (g x * ∑ i ∈ s, a i * (T ℝ i).eval x)) measureT :=
    integrable_measureT (continuousOn_const.mul (hg.mul hS_cont.continuousOn))
  have hquad_int : Integrable (fun x ↦ (∑ i ∈ s, a i * (T ℝ i).eval x) ^ 2) measureT :=
    integrable_measureT (hS_cont.pow 2).continuousOn
  have hdiff_int : Integrable (fun x ↦ (g x) ^ 2 - 2 * (g x * ∑ i ∈ s, a i * (T ℝ i).eval x))
      measureT := hg2.sub hcross_int
  have hpt : ∀ x : ℝ, (g x - ∑ i ∈ s, a i * (T ℝ i).eval x) ^ 2 =
      ((g x) ^ 2 - 2 * (g x * ∑ i ∈ s, a i * (T ℝ i).eval x)) +
        (∑ i ∈ s, a i * (T ℝ i).eval x) ^ 2 := fun _ ↦ by ring
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
    MeasureTheory.integral_add hdiff_int hquad_int,
    MeasureTheory.integral_sub hg2 hcross_int, MeasureTheory.integral_const_mul]
  have hcross_eval : ∫ x, g x * (∑ i ∈ s, a i * (T ℝ i).eval x) ∂measureT =
      ∑ i ∈ s, a i ^ 2 * (if i = 0 then Real.pi else Real.pi / 2) := by
    simp_rw [Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum (f := fun i x ↦ g x * (a i * (T ℝ i).eval x)) s fun i _ ↦
      integrable_measureT (hg.mul (continuous_const.mul (hT_cont i)).continuousOn)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [show ∀ x, g x * (a i * (T ℝ i).eval x) = a i * (g x * (T ℝ i).eval x) from
      fun _ ↦ by ring]
    rw [MeasureTheory.integral_const_mul]
    have hai : ∫ x, g x * (T ℝ i).eval x ∂measureT =
        a i * (if i = 0 then Real.pi else Real.pi / 2) := by
      simp only [a, chebyshevModeCoeff_def]
      by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> field_simp [Real.pi_ne_zero]
    rw [hai]; ring
  have hquad_eval : ∫ x, (∑ i ∈ s, a i * (T ℝ i).eval x) ^ 2 ∂measureT =
      ∑ i ∈ s, a i ^ 2 * (if i = 0 then Real.pi else Real.pi / 2) := by
    simp_rw [show ∀ x : ℝ, (∑ i ∈ s, a i * (T ℝ i).eval x) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * ((T ℝ i).eval x * (T ℝ j).eval x) from fun x ↦ by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [MeasureTheory.integral_finsetSum
      (f := fun i x ↦ ∑ j ∈ s, a i * a j * ((T ℝ i).eval x * (T ℝ j).eval x)) s fun i _ ↦
      integrable_measureT (Continuous.continuousOn (by fun_prop))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [MeasureTheory.integral_finsetSum
      (f := fun j x ↦ a i * a j * ((T ℝ i).eval x * (T ℝ j).eval x)) s fun j _ ↦
      integrable_measureT (Continuous.continuousOn (by fun_prop))]
    have hortho : ∀ j ∈ s, ∫ x, a i * a j * ((T ℝ i).eval x * (T ℝ j).eval x) ∂measureT =
        if j = i then a i ^ 2 * (if i = 0 then Real.pi else Real.pi / 2) else 0 := fun j _ ↦ by
      rw [MeasureTheory.integral_const_mul]
      rcases eq_or_ne j i with rfl | hji
      · simp only [↓reduceIte, sq]
        by_cases hi0 : j = 0
        · subst hi0; rw [Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]; simp
        · rw [integral_T_real_mul_self_measureT_of_ne_zero hi0]; simp [hi0]
      · rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Ne.symm hji)]; simp [hji]
    rw [Finset.sum_congr rfl hortho, Finset.sum_ite_eq' s i,
      ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
  rw [hcross_eval, hquad_eval]; ring

end ParsevalAndResiduals

end Papers.arxiv_2205_10573
