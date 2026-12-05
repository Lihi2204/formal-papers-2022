module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.ContourIntegration
public import Papers.arxiv_2208_09534.ConvolvedCharFun

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Saddle-Point Density Representation and Refined Uniform Local Limit Theorem (Theorem 1.4)

Formalizes Section 6 (Lemma 6.1, Equations (6.2)–(6.4) and (6.7)–(6.11)) and Section 7 (Theorem
1.4, Equations (1.9) and (7.1)–(7.7)) of S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's
local limit theorem, its refinement, and related results* (`arXiv:2208.09534v2`), under standard
Lean axioms.

## Main declarations

- `abs_normalizedSumDensity_sub_central_charFun_integral_le`,
  `abs_normalizedSumDensity_sub_saddle_contour_le`,
  `normalizedSumDensity_eq_saddle_contour_add_rem`: Fourier-tail truncation (6.4) and Lemma 6.1
  shifted saddle-point representation (6.2)–(6.3).
- `normalizedSumDensity_div_gaussianPDFReal_sub_saddleQuadratic_le`,
  `normalizedSumDensity_div_gaussianPDFReal_cutoff_eq`: normal-ratio decompositions (6.7)–(6.11)
  with vertical Taylor series truncation to $[-t_n', t_n']$ under tightened $|\tau|$.
- `normalizedSumDensity_div_gaussianPDFReal_eq_exp_mul_rem`, `richter_local_limit_refined_uniform`:
  quantitative and existential-constant forms of **Theorem 1.4** (`Equation (1.9)`), plus the
  joint `stdUniformLaw` non-vacuity check `stdUniformLaw_richter_local_limit_refined`.

## Source correspondence

- `main.tex`, Section 6 (`Lemma 6.1`, lines 1345–1540):
  - Equation (6.4): `abs_normalizedSumDensity_sub_central_charFun_integral_le`.
  - Lemma 6.1, Equations (6.2)–(6.3): `abs_normalizedSumDensity_sub_saddle_contour_le`,
    `normalizedSumDensity_eq_saddle_contour_add_rem`.
  - Equations (6.7)–(6.11): `normalizedSumDensity_div_gaussianPDFReal_sub_saddleQuadratic_le`,
    `normalizedSumDensity_div_gaussianPDFReal_cutoff_eq`.
- `main.tex`, Section 1 (`Theorem 1.4`, lines 353–366) & Section 7
  (lines 1549–1730): `normalizedSumDensity_div_gaussianPDFReal_eq_exp_mul_rem`,
  `richter_local_limit_refined_uniform`, `stdUniformLaw_richter_local_limit_refined`.

## Formalization Notes

In `arXiv:2208.09534v2`, Section 6 (lines 1452–1495), Equation (6.6) uses denominator `80` instead
of a sufficiently large constant such as `1000`, and line 1472 omits the factor $\sqrt{2\pi}$ when
dividing the remainder term $R_n$ by $\varphi(x)$ in (6.7). Using the tightened condition
$|\tau| \le \varepsilon / (1000 M^2 n_0)$ and retaining the $\sqrt{2\pi}$ prefactor in (6.7)–(6.11)
produces an exponential remainder absorbed by `(3 + 14 * 10^14)` into `C = 2 * 10^17` in
Theorem 1.4. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_09534

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

/-! ### Private bridge helpers for moments, Fourier inversion, and Gaussian normalizations -/

section Helpers

private lemma memLp_two_and_variance_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α : ℝ} (hX : AEMeasurable X P) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) :
    MemLp X 2 P ∧ variance X P = 1 := by
  have hmem : MemLp X 2 P := memLp_of_integrable_exp_abs hX hα hint 2
  refine ⟨hmem, ?_⟩
  rw [variance_eq_sub hmem, hmean]
  simp [hsq]

private lemma integrable_central_charFun_integrand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {n₀ n : ℕ} {M : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 2 * n₀ ≤ n) (x : ℝ) :
    Integrable (fun t : ℝ ↦
      Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
        charFun (P.map X) t ^ n) volume := by
  have := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hint_norm := (integrable_norm_charFun_pow_of_normalizedSumLaw hX hM hn).1
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
        charFun (P.map X) t ^ n) := by
    refine (Complex.continuous_exp.comp ?_).mul ((continuous_charFun (μ := P.map X)).pow n)
    fun_prop
  refine hint_norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  have hnorm_exp : ‖Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)).re = 0 := by
      rw [show -(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n) =
        Complex.I * (-(t * x * Real.sqrt n : ℝ) : ℂ) by push_cast; ring]
      simp
    rw [hre, Real.exp_zero]
  rw [norm_mul, hnorm_exp, one_mul, norm_pow]

private lemma fourier_prefactor_div_gaussianPDFReal {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    let τ : ℝ := x / Real.sqrt n
    (Real.sqrt n / (2 * Real.pi)) * Real.exp (-((n : ℝ) * τ ^ 2 / 2)) /
        gaussianPDFReal 0 1 x =
      Real.sqrt n / Real.sqrt (2 * Real.pi) := by
  intro τ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hτ_sq : (n : ℝ) * τ ^ 2 / 2 = x ^ 2 / 2 := by
    dsimp only [τ]
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [show -x ^ 2 / (2 : ℝ) = -(x ^ 2 / 2) by ring, hτ_sq]
  have hexp_ne : Real.exp (-(x ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  calc (Real.sqrt n / (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2)) /
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (Real.sqrt n / (2 * Real.pi)) / (Real.sqrt (2 * Real.pi))⁻¹ := by
          field_simp [hexp_ne]
    _ = Real.sqrt n * Real.sqrt (2 * Real.pi) / (2 * Real.pi) := by
          rw [div_inv_eq_mul, div_mul_eq_mul_div]
    _ = Real.sqrt n * Real.sqrt (2 * Real.pi) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by
          rw [Real.mul_self_sqrt (by positivity)]
    _ = Real.sqrt n / Real.sqrt (2 * Real.pi) := by
          field_simp [hsq_pos.ne']

private lemma one_div_gaussianPDFReal_eq (x : ℝ) :
    (gaussianPDFReal 0 1 x)⁻¹ = Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [mul_inv, inv_inv, show -x ^ 2 / (2 : ℝ) = -(x ^ 2 / 2) by ring, Real.exp_neg, inv_inv]

private lemma re_cexp_saddle_prefactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α : ℝ} (hX : AEMeasurable X P) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32))
    (n : ℕ) :
    Complex.exp ((n : ℂ) * (-(τ : ℂ) ^ 2 / 2 +
        (τ : ℂ) ^ 3 * cramerSeries X P (τ : ℂ))) =
      ((Real.exp (-((n : ℝ) * τ ^ 2 / 2)) *
        Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) : ℝ) : ℂ) := by
  have him := im_cramerSeries_ofReal hX hα hint hbound hmean hsq hτ
  have hc_eq : cramerSeries X P (τ : ℂ) = ((cramerSeries X P (τ : ℂ)).re : ℂ) :=
    Complex.ext rfl him
  conv_lhs => rw [hc_eq]
  rw [show (n : ℂ) * (-(τ : ℂ) ^ 2 / 2 +
      (τ : ℂ) ^ 3 * ((cramerSeries X P (τ : ℂ)).re : ℂ)) =
      ((-((n : ℝ) * τ ^ 2 / 2) +
        (n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.exp_add, Complex.ofReal_mul]

private lemma exp_richterMu_ofReal_le_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α : ℝ} (hX : AEMeasurable X P) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    Real.exp (richterMu X P (τ : ℂ)).re ≤ 2 := by
  obtain ⟨_, _, hρ_hi⟩ := im_saddleDerivCoeff_two_ofReal_and_re_mem_Icc hX hα hint hbound hmean
    hsq hτ
  have hid := one_div_sqrt_re_iteratedDeriv_two_eq_exp_neg_re_richterMu hX hα hint hbound hmean
    hsq hτ
  rw [← saddleDerivCoeff_def, Real.exp_neg, one_div] at hid
  rw [inv_inj.mp hid.symm]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith⟩

end Helpers

/-! ### Section 6: Fourier-tail truncation and Lemma 6.1 contour shift -/

section Lemma61

/-- **Equation (6.4)** (Fourier-inversion tail truncation via Corollary 3.3): under unit variance,
$(Z_{n_0})$ bounded by $M$, $n \ge 4 n_0$, and $0 < \varepsilon \le 1$, truncating the inversion
integral (6.1) to $[-\varepsilon, \varepsilon]$ incurs error at most
$\sqrt{2}\,M \exp(-n \varepsilon^2 / (5200 n_0 M^2))$ (and hence at most $4 M \exp(\dots)$). -/
theorem abs_normalizedSumDensity_sub_central_charFun_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hvar : variance X P = 1) {n₀ n : ℕ} {M ε : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hε₀ : 0 < ε)
    (hε1 : ε ≤ 1) (hn : 4 * n₀ ≤ n) (x : ℝ) :
    |normalizedSumDensity X P n x - Real.sqrt n / (2 * Real.pi) *
        (∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
          charFun (P.map X) t ^ n).re| ≤
      Real.sqrt 2 * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) ∧
    |normalizedSumDensity X P n x - Real.sqrt n / (2 * Real.pi) *
        (∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
          charFun (P.map X) t ^ n).re| ≤
      4 * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hX hvar hM)
  have hint_full :=
    integrable_central_charFun_integrand hX.aemeasurable hM (n := n) (by omega) x
  have hcor := setIntegral_norm_charFun_pow_le hX hvar hM hε₀ hε1 hn
  rw [normalizedSumDensity_eq_re_integral hX.aemeasurable (by omega) x]
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) * charFun (P.map X) t ^ n
  have hsplit : (∫ t : ℝ, g t) - ∫ t in -ε..ε, g t = ∫ t in (Set.Ioc (-ε) ε)ᶜ, g t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_add_compl measurableSet_Ioc
      hint_full]
    ring
  have hsub_ext : (Set.Ioc (-ε) ε)ᶜ ⊆ {t : ℝ | ε ≤ |t|} := fun t ht ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rw [Set.mem_ofPred_eq]
    rcases ht with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · exact hgt.le.trans (le_abs_self t)
  have hint_norm := (integrable_norm_charFun_pow_of_normalizedSumLaw hX.aemeasurable hM
    (n := n) (by omega)).1
  have hdiff_le : |(∫ t : ℝ, g t).re - (∫ t in -ε..ε, g t).re| ≤
      4 * Real.pi * M / Real.sqrt (2 * n) *
        Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hsplit]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hnorm_eq : (fun t : ℝ ↦ ‖g t‖) = fun t : ℝ ↦ ‖charFun (P.map X) t‖ ^ n := by
      ext t
      dsimp only [g]
      have hexp1 : ‖Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)).re = 0 := by
          rw [show -(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n) =
            Complex.I * (-(t * x * Real.sqrt n : ℝ) : ℂ) by push_cast; ring]
          simp
        rw [hre, Real.exp_zero]
      rw [norm_mul, hexp1, one_mul, norm_pow]
    have hset : ∫ t in (Set.Ioc (-ε) ε)ᶜ, ‖g t‖ ≤
        ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n := by
      simp_rw [hnorm_eq]
      exact setIntegral_mono_set hint_norm.integrableOn (ae_of_all _ fun _ ↦ by positivity)
        (Eventually.of_forall hsub_ext)
    exact hset.trans hcor
  have hpre_eq : Real.sqrt n / (2 * Real.pi) * (4 * Real.pi * M / Real.sqrt (2 * n)) =
      Real.sqrt 2 * M := by
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    rw [Real.sqrt_mul zero_le_two]
    calc Real.sqrt n / (2 * Real.pi) * (4 * Real.pi * M / (Real.sqrt 2 * Real.sqrt n))
        = (2 * M) / Real.sqrt 2 := by field_simp [Real.pi_ne_zero, hsq2.ne', hsqn.ne']; ring
      _ = (Real.sqrt 2 * Real.sqrt 2 * M) / Real.sqrt 2 := by
          rw [Real.mul_self_sqrt zero_le_two]
      _ = Real.sqrt 2 * M := by field_simp [hsq2.ne']
  have hsharp : |Real.sqrt n / (2 * Real.pi) * (∫ t : ℝ, g t).re -
        Real.sqrt n / (2 * Real.pi) * (∫ t in -ε..ε, g t).re| ≤
      Real.sqrt 2 * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans_eq
      (by rw [← mul_assoc, hpre_eq])
  have hg_eq : ∀ t : ℝ, Complex.exp (-(Complex.I * t * x * Real.sqrt n)) *
      charFun (P.map X) t ^ n = g t := fun _ ↦ rfl
  simp_rw [hg_eq] at hsharp ⊢
  refine ⟨hsharp, hsharp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) hM_pos.le)
    (Real.exp_pos _).le)⟩

/-- **Lemma 6.1** (`main.tex` (6.2)–(6.3)): under zero mean, unit second moment,
$\int \exp(\alpha |X|)\,dP \le 2$ ($\alpha > 0$), and $(Z_{n_0})$ density bound $M$, whenever
$n \ge 4 n_0$, $0 < \varepsilon \le \alpha^3 / 16$, and $|\tau| \le \varepsilon / 2$ with
$\tau = x / \sqrt{n}$ and $z_0 = z_0(\tau)$, the normalized partial-sum density differs from the
shifted saddle-point integral by at most $5 M \exp(-n \varepsilon^2 / (5200 n_0 M^2))$. -/
theorem abs_normalizedSumDensity_sub_saddle_contour_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α M : ℝ} {n₀ n : ℕ}
    (hX : AEMeasurable X P) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 4 * n₀ ≤ n) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ α ^ 3 / 16) {x : ℝ}
    (hx : |x / Real.sqrt n| ≤ ε / 2) :
    let τ : ℝ := x / Real.sqrt n
    let z₀ : ℂ := saddlePoint X P (τ : ℂ)
    |normalizedSumDensity X P n x -
        Real.sqrt n / (2 * Real.pi) *
          (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
            (complexCGF X P (z₀ + Complex.I * (t : ℂ)) -
              (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))).re| ≤
      5 * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by
  intro τ z₀
  have hα1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hε1 : ε ≤ 1 := hε.trans (by nlinarith [sq_nonneg α, show α ^ 2 ≤ 1 by nlinarith])
  obtain ⟨hmem, hvar⟩ := memLp_two_and_variance_eq_one hX hα hint hmean hsq
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hM_lo := one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hmem hvar hM
  have htrunc := (abs_normalizedSumDensity_sub_central_charFun_integral_le hmem hvar hM hε₀ hε1 hn
    x).1
  have hshift := abs_central_charFun_integral_sub_saddle_contour_le_remainder hX hα hint hbound
    hmean hsq hM_lo hn₀ (by omega) hε₀ hε hx
  dsimp only at hshift
  have hconst : Real.sqrt 2 * M + (5 - 2 * Real.sqrt 2) * M ≤ 5 * M := by
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_lo
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hcomb : |normalizedSumDensity X P n x - Real.sqrt n / (2 * Real.pi) *
      (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
        (complexCGF X P (z₀ + Complex.I * (t : ℂ)) -
          (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))).re| ≤
      (Real.sqrt 2 * M + (5 - 2 * Real.sqrt 2) * M) *
        Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by
    have htri := abs_sub_le (normalizedSumDensity X P n x)
      (Real.sqrt n / (2 * Real.pi) *
        (∫ t in -ε..ε, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ) * Real.sqrt n)) *
          charFun (P.map X) t ^ n).re)
      (Real.sqrt n / (2 * Real.pi) *
        (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
          (complexCGF X P (z₀ + Complex.I * (t : ℂ)) -
            (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))).re)
    linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le)

/-- Multiplicative remainder representation `(6.2)–(6.3)` of Lemma 6.1 with `|θ| ≤ 1`. -/
theorem normalizedSumDensity_eq_saddle_contour_add_rem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α M : ℝ} {n₀ n : ℕ}
    (hX : AEMeasurable X P) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 4 * n₀ ≤ n) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ α ^ 3 / 16) {x : ℝ}
    (hx : |x / Real.sqrt n| ≤ ε / 2) :
    let τ : ℝ := x / Real.sqrt n
    let z₀ : ℂ := saddlePoint X P (τ : ℂ)
    let R_n : ℝ := 5 * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2)))
    ∃ θ : ℝ, |θ| ≤ 1 ∧ normalizedSumDensity X P n x =
      Real.sqrt n / (2 * Real.pi) *
        (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
          (complexCGF X P (z₀ + Complex.I * (t : ℂ)) -
            (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))).re +
        θ * R_n := by
  intro τ z₀ R_n
  obtain ⟨hmem, hvar⟩ := memLp_two_and_variance_eq_one hX hα hint hmean hsq
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hmem hvar hM)
  have hR_pos : 0 < R_n := by dsimp only [R_n]; positivity
  have hlem := abs_normalizedSumDensity_sub_saddle_contour_le hX hα hint hbound hmean hsq hM hn hε₀
    hε hx
  dsimp only at hlem
  set I_s := Real.sqrt n / (2 * Real.pi) *
    (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
      (complexCGF X P (z₀ + Complex.I * (t : ℂ)) -
        (τ : ℂ) * (z₀ + Complex.I * (t : ℂ))))).re
  refine ⟨(normalizedSumDensity X P n x - I_s) / R_n, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]; exact hlem
  · field_simp [hR_pos.ne']; ring

end Lemma61

/-! ### Section 6: Gaussian-ratio decomposition and $t_n'$ cutoff (Equations (6.7)–(6.11)) -/

section ContourQuadraticDecomposition

/-- **Equations (6.7)–(6.9)** under the tightened condition
$|\tau| \le \varepsilon / (1000 M^2 n_0)$ and $0 < \varepsilon \le \alpha^3 / 80$:
dividing Lemma 6.1 by $\varphi(x)$ factors out $\exp(n \tau^3 \lambda(\tau))$ and leaves an
exponentially decaying remainder. -/
theorem normalizedSumDensity_div_gaussianPDFReal_sub_saddleQuadratic_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α M : ℝ}
    {n₀ n : ℕ} (hX : AEMeasurable X P) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 4 * n₀ ≤ n) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ α ^ 3 / 80) {x : ℝ}
    (hx : |x / Real.sqrt n| ≤ ε / (1000 * M ^ 2 * (n₀ : ℝ))) :
    let τ : ℝ := x / Real.sqrt n
    |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x -
        Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) *
          (Real.sqrt n / Real.sqrt (2 * Real.pi) *
            (∫ t in -ε..ε,
              Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re)| ≤
      5 * Real.sqrt (2 * Real.pi) * M *
        Real.exp (-((1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ)))) := by
  intro τ
  obtain ⟨hmem, hvar⟩ := memLp_two_and_variance_eq_one hX hα hint hmean hsq
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hM_lo := one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hmem hvar hM
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_lo
  have hM12 : 1 / 12 ≤ M := (by
    have hs3 : Real.sqrt 3 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have : 1 / 12 ≤ 1 / (2 * Real.sqrt 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact this.trans hM_lo)
  have hMn_ge : 1 / 144 ≤ M ^ 2 * (n₀ : ℝ) := by
    have hn01 : (1 : ℝ) ≤ n₀ := Nat.one_le_cast.mpr hn₀
    have hM2 : 1 / 144 ≤ M ^ 2 := by nlinarith
    nlinarith
  have hx_half : |τ| ≤ ε / 2 := by
    dsimp only [τ]
    refine hx.trans (div_le_div_of_nonneg_left hε₀.le (by positivity) ?_)
    nlinarith
  have hτ_32 : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32) := by
    refine abs_le.mp (hx_half.trans ?_)
    have : 0 < α ^ 3 := pow_pos hα 3
    linarith
  have hτ_norm : ‖(τ : ℂ)‖ ≤ α ^ 3 / 32 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hτ_32
  have hlem := abs_normalizedSumDensity_sub_saddle_contour_le hX hα hint hbound hmean hsq hM hn hε₀
    (hε.trans (by have : 0 < α ^ 3 := pow_pos hα 3; linarith)) hx_half
  dsimp only at hlem
  have hfact_eq :
      (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
        (complexCGF X P (saddlePoint X P (τ : ℂ) + Complex.I * (t : ℂ)) -
          (τ : ℂ) * (saddlePoint X P (τ : ℂ) + Complex.I * (t : ℂ))))).re =
        (Real.exp (-((n : ℝ) * τ ^ 2 / 2)) *
          Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re)) *
          (∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re := by
    have hcongr : ∫ t in -ε..ε, Complex.exp ((n : ℂ) *
        (complexCGF X P (saddlePoint X P (τ : ℂ) + Complex.I * (t : ℂ)) -
          (τ : ℂ) * (saddlePoint X P (τ : ℂ) + Complex.I * (t : ℂ)))) =
        ((Real.exp (-((n : ℝ) * τ ^ 2 / 2)) *
          Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) : ℝ) : ℂ) *
          ∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht16 : |t| ≤ α ^ 3 / 16 :=
        (abs_le.mpr ht).trans (hε.trans (by have : 0 < α ^ 3 := pow_pos hα 3; linarith))
      rw [exp_mul_complexCGF_saddlePoint_add_I_mul_sub_eq hX hα hint hbound hmean hsq hτ_norm ht16,
        re_cexp_saddle_prefactor hX hα hint hbound hmean hsq hτ_32 n]
    rw [hcongr, Complex.re_ofReal_mul]
  have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hpre_eq : Real.sqrt n / (2 * Real.pi) *
      (Real.exp (-((n : ℝ) * τ ^ 2 / 2)) *
        Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re)) / gaussianPDFReal 0 1 x =
      Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) *
        (Real.sqrt n / Real.sqrt (2 * Real.pi)) := by
    have hfp := fourier_prefactor_div_gaussianPDFReal (by omega : 1 ≤ n) x
    dsimp only at hfp
    calc Real.sqrt n / (2 * Real.pi) *
          (Real.exp (-((n : ℝ) * τ ^ 2 / 2)) *
            Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re)) / gaussianPDFReal 0 1 x
        = (Real.sqrt n / (2 * Real.pi) * Real.exp (-((n : ℝ) * τ ^ 2 / 2)) /
            gaussianPDFReal 0 1 x) *
            Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) := by ring
      _ = (Real.sqrt n / Real.sqrt (2 * Real.pi)) *
            Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) := by rw [hfp]
      _ = _ := by ring
  have hdiv : |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x -
      Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) *
        (Real.sqrt n / Real.sqrt (2 * Real.pi) *
          (∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re)| ≤
      5 * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) /
        gaussianPDFReal 0 1 x := by
    have hlhs_eq : normalizedSumDensity X P n x / gaussianPDFReal 0 1 x -
        Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) *
          (Real.sqrt n / Real.sqrt (2 * Real.pi) *
            (∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re) =
        (normalizedSumDensity X P n x - Real.sqrt n / (2 * Real.pi) *
          (∫ t in -ε..ε, Complex.exp ((n : ℂ) *
            (complexCGF X P (saddlePoint X P (τ : ℂ) + Complex.I * (t : ℂ)) -
              (τ : ℂ) * (saddlePoint X P (τ : ℂ) + Complex.I * (t : ℂ))))).re) /
          gaussianPDFReal 0 1 x := by
      rw [hfact_eq, sub_div, show Real.sqrt n / (2 * Real.pi) *
        (Real.exp (-((n : ℝ) * τ ^ 2 / 2)) *
          Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) *
          (∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re) /
          gaussianPDFReal 0 1 x =
        (Real.sqrt n / (2 * Real.pi) *
          (Real.exp (-((n : ℝ) * τ ^ 2 / 2)) *
            Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re)) /
            gaussianPDFReal 0 1 x) *
          (∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re by ring,
        hpre_eq]
      ring
    rw [hlhs_eq, abs_div, abs_of_pos hφ_pos]
    exact div_le_div_of_nonneg_right hlem hφ_pos.le
  have hrep := repaired_remainder_exponent_le (M := M) (ε := ε) (τ := τ) (n₀ := n₀) hM12 hn₀ hx n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx2_eq : x ^ 2 / 2 = τ ^ 2 * (n : ℝ) / 2 := by
    dsimp only [τ]
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hexp_bound : Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) *
      Real.exp (x ^ 2 / 2) ≤
      Real.exp (-((1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ)))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hτ2_nn : 0 ≤ τ ^ 2 * (n : ℝ) / 2 := by positivity
    calc -((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2)) + x ^ 2 / 2
        = -((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * (n₀ : ℝ))) + τ ^ 2 * (n : ℝ) / 2 := by
          rw [hx2_eq]; ring
      _ ≤ -((ε ^ 2 * (n : ℝ)) / (5200 * M ^ 2 * (n₀ : ℝ))) + τ ^ 2 * (n : ℝ) := by linarith
      _ ≤ -((1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) := hrep
  refine hdiv.trans ?_
  rw [div_eq_mul_inv, one_div_gaussianPDFReal_eq]
  calc 5 * M * Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) *
        (Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2))
      = (5 * Real.sqrt (2 * Real.pi) * M) *
          (Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) * Real.exp (x ^ 2 / 2)) := by
          ring
    _ ≤ (5 * Real.sqrt (2 * Real.pi) * M) *
          Real.exp (-((1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)

/-- **Equation (6.11)** (cutoff to $|t| \le t_n' = \min(t_n, \varepsilon)$): under the hypotheses of
(6.7)–(6.9), truncating the Gaussian-ratio integral to $[-t_n', t_n']$ contributes error
$2 \theta_1 n^{-1} e^{n \tau^3 \lambda(\tau)}$ ($|\theta_1| \le 1$). -/
theorem normalizedSumDensity_div_gaussianPDFReal_cutoff_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α M : ℝ} {n₀ n : ℕ}
    (hX : AEMeasurable X P) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 4 * n₀ ≤ n) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ α ^ 3 / 80) {x : ℝ}
    (hx : |x / Real.sqrt n| ≤ ε / (1000 * M ^ 2 * (n₀ : ℝ))) :
    let τ : ℝ := x / Real.sqrt n
    let t_n' : ℝ := min (saddleCutoff n) ε
    let R_n' : ℝ := 5 * Real.sqrt (2 * Real.pi) * M *
      Real.exp (-((1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))))
    ∃ θ₁ θ₂ : ℝ, |θ₁| ≤ 1 ∧ |θ₂| ≤ 1 ∧
      normalizedSumDensity X P n x / gaussianPDFReal 0 1 x =
        Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) *
          (Real.sqrt n / Real.sqrt (2 * Real.pi) *
            (∫ t in (-t_n')..t_n',
              Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re) +
          2 * θ₁ * (n : ℝ)⁻¹ * Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re) +
          θ₂ * R_n' := by
  intro τ t_n' R_n'
  obtain ⟨hmem, hvar⟩ := memLp_two_and_variance_eq_one hX hα hint hmean hsq
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hmem hvar hM)
  have hM12 : 1 / 12 ≤ M := by
    have hs3 : Real.sqrt 3 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans
      (one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hmem hvar hM)
  have hτ_32 : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32) := by
    refine abs_le.mp (hx.trans ?_)
    have hn01 : (1 : ℝ) ≤ n₀ := Nat.one_le_cast.mpr hn₀
    have hD : (1 / 144 : ℝ) ≤ M ^ 2 * (n₀ : ℝ) := by
      have : 1 / 144 ≤ M ^ 2 := by nlinarith
      nlinarith
    have h1 : ε / (1000 * M ^ 2 * (n₀ : ℝ)) ≤ ε / 2 :=
      div_le_div_of_nonneg_left hε₀.le (by positivity) (by nlinarith)
    have : 0 < α ^ 3 := pow_pos hα 3
    linarith [h1, hε]
  have hsub1 := normalizedSumDensity_div_gaussianPDFReal_sub_saddleQuadratic_le hX hα hint hbound
    hmean hsq hM hn hε₀ hε hx
  dsimp only at hsub1
  have hsub2 := norm_intervalIntegral_exp_saddleQuadraticSeries_sub_min_le hX hα hint hbound hmean
    hsq (show 2 ≤ n by omega) hτ_32 hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hn_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  set E_full : ℝ := Real.sqrt n / Real.sqrt (2 * Real.pi) *
    (∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re
  set E_cut : ℝ := Real.sqrt n / Real.sqrt (2 * Real.pi) *
    (∫ t in (-t_n')..t_n', Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re
  set A_exp : ℝ := Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re)
  have hdiff_E : |E_full - E_cut| ≤ 2 * (n : ℝ)⁻¹ := by
    dsimp only [E_full, E_cut, t_n']
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Complex.sub_re]
    have h1 : Real.sqrt n / Real.sqrt (2 * Real.pi) *
        |((∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)) -
          (∫ t in -(min (saddleCutoff n) ε)..(min (saddleCutoff n) ε),
            Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t))).re| ≤
        Real.sqrt n / Real.sqrt (2 * Real.pi) *
          (2 * Real.sqrt (2 * Real.pi) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hsub2) (by positivity)
    refine h1.trans_eq ?_
    rw [hrpow]
    have hs2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hs2pi.ne', hn_pos.ne', hsqrt_pos.ne']
  have hR_pos : 0 < R_n' := by dsimp only [R_n']; positivity
  have hA_pos : 0 < A_exp := Real.exp_pos _
  refine ⟨(E_full - E_cut) / (2 * (n : ℝ)⁻¹),
    (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x - A_exp * E_full) / R_n', ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ)⁻¹), div_le_one (by positivity)]
    exact hdiff_E
  · rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
    exact hsub1
  · field_simp [hR_pos.ne', hn_pos.ne']
    ring

end ContourQuadraticDecomposition

/-! ### Section 7: Proof of Theorem 1.4 -/

section Theorem14

/-- **Theorem 1.4 (`main.tex` lines 353–366, Equation (1.9)) — quantitative form** with explicit
absolute constants `C := 2 * 10^17` and `c := 10^{-6}`: whenever
$n \ge C M^4 n_0^2 \alpha^{-12}$ and $|\tau| \le c \alpha^3 / (M^2 n_0)$ ($\tau = x / \sqrt{n}$),
one has
`|(p_n(x) / φ(x)) / exp(n τ^3 λ(τ) - μ(τ)) - 1| ≤ C * α⁻¹^6 * (log n)^3 / n`. -/
theorem normalizedSumDensity_div_gaussianPDFReal_eq_exp_mul_rem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α M : ℝ} {n₀ : ℕ}
    (hX : AEMeasurable X P) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    {n : ℕ} (hn : (2 * 10 ^ 17 : ℝ) * M ^ 4 * (n₀ : ℝ) ^ 2 * α⁻¹ ^ 12 ≤ (n : ℝ))
    {x : ℝ} (hx : |x / Real.sqrt n| ≤ (1 / 1000000 : ℝ) * α ^ 3 / (M ^ 2 * (n₀ : ℝ))) :
    let τ : ℝ := x / Real.sqrt n
    let F : ℝ := Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re -
      (richterMu X P (τ : ℂ)).re)
    |(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1| ≤
        (2 * 10 ^ 17 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) ∧
      ∃ B : ℝ, |B| ≤ (2 * 10 ^ 17 : ℝ) ∧
        normalizedSumDensity X P n x / gaussianPDFReal 0 1 x =
          F * (1 + B * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)) := by
  intro τ F
  obtain ⟨hmem, hvar⟩ := memLp_two_and_variance_eq_one hX hα hint hmean hsq
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hM_lo := one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hmem hvar hM
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_lo
  have hM12 : 1 / 12 ≤ M := by
    have hs3 : Real.sqrt 3 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hM_lo
  have hn_c : (320000000 : ℝ) ^ 2 * M ^ 4 * (n₀ : ℝ) ^ 2 * α⁻¹ ^ 12 ≤ (n : ℝ) := by
    have hnum : (320000000 : ℝ) ^ 2 ≤ 2 * 10 ^ 17 := by norm_num
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hM_pos.le 4) (sq_nonneg (n₀ : ℝ)))
      (pow_nonneg (inv_nonneg.mpr hα.le) 12)]
  obtain ⟨⟨hτ_half, hn_4n0, hn_pow4⟩, _, hrem_abs⟩ :=
    contour_remainder_absorption_le hX hα hint hbound hmean hsq hM12 hn₀ hx hn_c
  set ε : ℝ := α ^ 3 / 80
  have hε₀ : 0 < ε := by positivity
  have hx_1000 : |τ| ≤ ε / (1000 * M ^ 2 * (n₀ : ℝ)) := by
    refine hx.trans ?_
    have hnum : (1 / 1000000 : ℝ) ≤ (1 / 80) / 1000 := by norm_num
    calc (1 / 1000000 : ℝ) * α ^ 3 / (M ^ 2 * (n₀ : ℝ))
        = (1 / 1000000 : ℝ) * (α ^ 3 / (M ^ 2 * (n₀ : ℝ))) := by ring
      _ ≤ ((1 / 80) / 1000 : ℝ) * (α ^ 3 / (M ^ 2 * (n₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = ε / (1000 * M ^ 2 * (n₀ : ℝ)) := by dsimp only [ε]; ring
  have hτ_32 : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32) := by
    refine abs_le.mp (hτ_half.trans ?_)
    have : 0 < α ^ 3 := pow_pos hα 3
    dsimp only [ε]; linarith
  have hquad := normalizedSumDensity_div_gaussianPDFReal_sub_saddleQuadratic_le hX hα hint hbound
    hmean hsq hM hn_4n0 hε₀ le_rfl hx_1000
  dsimp only at hquad
  have hgauss := abs_re_integral_exp_saddleQuadraticSeries_sub_le hX hα hint hbound hmean hsq
    hn_pow4 hτ_32
  set E_i : ℝ := Real.sqrt n / Real.sqrt (2 * Real.pi) *
    (∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X P (τ : ℂ) t)).re
  set c₃ : ℝ := (cramerSeries X P (τ : ℂ)).re
  set μ₀ : ℝ := (richterMu X P (τ : ℂ)).re
  have hF_pos : 0 < F := Real.exp_pos _
  have hF_split : F = Real.exp ((n : ℝ) * τ ^ 3 * c₃) * Real.exp (-μ₀) := by
    dsimp only [F, c₃, μ₀]; rw [← Real.exp_add]; ring_nf
  have hsplit_err : (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1 =
      (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x -
        Real.exp ((n : ℝ) * τ ^ 3 * c₃) * E_i) / F +
      Real.exp μ₀ * (E_i - Real.exp (-μ₀)) := by
    have he1 : Real.exp ((n : ℝ) * τ ^ 3 * c₃) ≠ 0 := (Real.exp_pos _).ne'
    have he2 : Real.exp μ₀ ≠ 0 := (Real.exp_pos _).ne'
    rw [hF_split, Real.exp_neg]
    field_simp [he1, he2]
    ring
  have hterm1 : |(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x -
      Real.exp ((n : ℝ) * τ ^ 3 * c₃) * E_i) / F| ≤
      Real.sqrt (2 * Real.pi) * (α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)) := by
    rw [abs_div, abs_of_pos hF_pos, div_eq_mul_inv, show F⁻¹ = Real.exp (-(n : ℝ) * τ ^ 3 * c₃ +
      μ₀) by dsimp only [F, c₃, μ₀]; rw [← Real.exp_neg]; congr 1; ring]
    calc |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x -
            Real.exp ((n : ℝ) * τ ^ 3 * c₃) * E_i| *
          Real.exp (-(n : ℝ) * τ ^ 3 * c₃ + μ₀)
        ≤ (5 * Real.sqrt (2 * Real.pi) * M *
            Real.exp (-((1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))))) *
            Real.exp (-(n : ℝ) * τ ^ 3 * c₃ + μ₀) :=
          mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le
      _ = Real.sqrt (2 * Real.pi) * (5 * M *
            Real.exp (-(1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) *
            Real.exp (-(n : ℝ) * (x / Real.sqrt n) ^ 3 * c₃ + μ₀)) := by
          dsimp only [τ]
          rw [show -((1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) =
            -(1 / 25000 : ℝ) * ε ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ)) by ring]
          ring
      _ ≤ Real.sqrt (2 * Real.pi) * (α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrem_abs (by positivity)
  have hsqrt2pi_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have hterm2 : |Real.exp μ₀ * (E_i - Real.exp (-μ₀))| ≤
      (14 * 10 ^ 14 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp μ₀ * |E_i - Real.exp (-μ₀)|
        ≤ 2 * ((7 * 10 ^ 14 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)) :=
          mul_le_mul (exp_richterMu_ofReal_le_two hX hα hint hbound hmean hsq hτ_32) hgauss
            (abs_nonneg _) zero_le_two
      _ = (14 * 10 ^ 14 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) := by ring
  have hU_nn : 0 ≤ α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by
      have : 0 < 4 * n₀ := by omega
      exact_mod_cast lt_of_lt_of_le this hn_4n0
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ 4 * n₀ := by omega
      exact_mod_cast le_trans this hn_4n0
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
    positivity
  have htotal : |(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1| ≤
      (2 * 10 ^ 17 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) := by
    have h1 : |(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1| ≤
        (3 + 14 * 10 ^ 14 : ℝ) * (α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)) := by
      rw [hsplit_err]
      refine (abs_add_le _ _).trans ?_
      have ht1 := hterm1.trans (mul_le_mul_of_nonneg_right hsqrt2pi_le hU_nn)
      linarith [show (14 * 10 ^ 14 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) =
        (14 * 10 ^ 14 : ℝ) * (α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)) by ring]
    refine h1.trans ?_
    have hnum : (3 + 14 * 10 ^ 14 : ℝ) ≤ 2 * 10 ^ 17 := by norm_num
    exact (mul_le_mul_of_nonneg_right hnum hU_nn).trans_eq (by ring)
  refine ⟨htotal, ?_⟩
  have hn_ge4 : 4 ≤ n := le_trans (by omega) hn_4n0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set U : ℝ := α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)
  have hU_pos : 0 < U := by positivity
  refine ⟨((normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1) / U, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hU_pos, div_le_iff₀ hU_pos]
    exact htotal.trans_eq (by dsimp only [U]; ring)
  · rw [show ((normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1) / U *
      α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) =
      ((normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1) by
        dsimp only [U]; field_simp [hU_pos.ne', hn_pos.ne']]
    field_simp [hF_pos.ne']
    ring

/-- **Theorem 1.4 (`main.tex` lines 353–366, Equation (1.9)) — universal existential form**:
there exist absolute positive constants $C$ and $c$ such that for every centered unit-variance
random variable $X$ satisfying $\mathbb{E}[e^{\alpha |X|}] \le 2$ ($\alpha > 0$) and $(Z_{n_0})$
bounded by $M$, whenever $n \ge C M^4 n_0^2 \alpha^{-12}$ and $|\tau| \le \tau_0 = c \alpha^3 /
(M^2 n_0)$ ($\tau = x / \sqrt{n}$), one has
$p_n(x) / \varphi(x) = \exp(n \tau^3 \lambda(\tau) - \mu(\tau)) (1 + B \alpha^{-6} (\log n)^3 / n)$
with $|B| \le C$. -/
theorem richter_local_limit_refined_uniform :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → ℝ) {α M : ℝ} {n₀ : ℕ},
        AEMeasurable X P → 0 < α → Integrable (fun ω ↦ Real.exp (α * |X ω|)) P →
        ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2 → ∫ ω, X ω ∂P = 0 → ∫ ω, X ω ^ 2 ∂P = 1 →
        (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M →
        ∀ {n : ℕ}, C * M ^ 4 * (n₀ : ℝ) ^ 2 * α⁻¹ ^ 12 ≤ (n : ℝ) →
        ∀ {x : ℝ}, |x / Real.sqrt n| ≤ c * α ^ 3 / (M ^ 2 * (n₀ : ℝ)) →
        ∃ B : ℝ, |B| ≤ C ∧
          normalizedSumDensity X P n x / gaussianPDFReal 0 1 x =
            Real.exp ((n : ℝ) * (x / Real.sqrt n) ^ 3 *
                (cramerSeries X P ((x / Real.sqrt n : ℝ) : ℂ)).re -
              (richterMu X P ((x / Real.sqrt n : ℝ) : ℂ)).re) *
              (1 + B * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)) := by
  refine ⟨2 * 10 ^ 17, by positivity, 1 / 1000000, by positivity, ?_⟩
  intro Ω _ P _ X α M n₀ hX hα hint hbound hmean hsq hM n hn x hx
  exact (normalizedSumDensity_div_gaussianPDFReal_eq_exp_mul_rem hX hα hint hbound hmean hsq hM hn
    hx).2

/-- Concrete non-vacuity instantiation of Theorem 1.4 on the centered unit-variance uniform law
`stdUniformLaw` ($n_0 = 1$, $M = 1 / (2\sqrt{3})$, $\alpha = \log 2 / \sqrt{3}$). -/
theorem stdUniformLaw_richter_local_limit_refined :
    let α : ℝ := Real.log 2 / Real.sqrt 3
    let M : ℝ := 1 / (2 * Real.sqrt 3)
    (normalizedSumLaw (id : ℝ → ℝ) stdUniformLaw 1).maxDensity ≤ ENNReal.ofReal M ∧
      ∀ {n : ℕ}, (2 * 10 ^ 17 : ℝ) * M ^ 4 * (1 : ℝ) ^ 2 * α⁻¹ ^ 12 ≤ (n : ℝ) →
      ∀ {x : ℝ}, |x / Real.sqrt n| ≤ (1 / 1000000 : ℝ) * α ^ 3 / (M ^ 2 * 1) →
      ∃ B : ℝ, |B| ≤ (2 * 10 ^ 17 : ℝ) ∧
        normalizedSumDensity id stdUniformLaw n x / gaussianPDFReal 0 1 x =
          Real.exp ((n : ℝ) * (x / Real.sqrt n) ^ 3 *
              (cramerSeries id stdUniformLaw ((x / Real.sqrt n : ℝ) : ℂ)).re -
            (richterMu id stdUniformLaw ((x / Real.sqrt n : ℝ) : ℂ)).re) *
            (1 + B * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)) := by
  intro α M
  have hlaw1 : normalizedSumLaw (id : ℝ → ℝ) stdUniformLaw 1 = stdUniformLaw := by
    rw [normalizedSumLaw_def, Measure.map_id, Measure.convolutionPower_one, Nat.cast_one,
      Real.sqrt_one, inv_one]
    simp
  have hmax1 : (normalizedSumLaw (id : ℝ → ℝ) stdUniformLaw 1).maxDensity ≤ ENNReal.ofReal M := by
    rw [hlaw1]
    refine (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mpr
      ⟨by rw [stdUniformLaw_def]; exact withDensity_absolutelyContinuous volume _, ?_⟩
    have hrn : stdUniformLaw.rnDeriv volume =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (stdUniformDensity x) := by
      rw [stdUniformLaw_def]
      exact Measure.rnDeriv_withDensity volume measurable_stdUniformDensity.ennreal_ofReal
    exact hrn.mono fun y hy ↦ hy ▸ ENNReal.ofReal_le_ofReal (stdUniformDensity_le y)
  refine ⟨hmax1, fun {n} hn {x} hx ↦ ?_⟩
  exact (normalizedSumDensity_div_gaussianPDFReal_eq_exp_mul_rem (n := n) aemeasurable_id
    log_two_div_sqrt_three_pos integrable_exp_log_two_div_sqrt_three_abs_stdUniformLaw
    integral_exp_log_two_div_sqrt_three_abs_stdUniformLaw_le_two
    integral_id_stdUniformLaw integral_sq_stdUniformLaw hmax1
    (by simpa [α] using hn) (by simpa [α] using hx)).2

end Theorem14

end Papers.arxiv_2208_09534
