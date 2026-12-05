module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Penson, K. Górska, A. Horzela, G. H.
   E. Duchamp, "Hausdorff moment problem for combinatorial numbers of Brown and Tutte: exact
   solution", arXiv:2209.06574, https://arxiv.org/abs/2209.06574, DOI:
   https://doi.org/10.54550/ECA2023V3S2R15. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06574.GammaMellin

import PaperLib.Analysis.MellinTransform.Convolution
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Exact Hausdorff Moment Solution, Uniqueness, Positivity, and Sign Change

Main analytic theorems of Section 3 of Penson, Górska, Horzela, and Duchamp (`arXiv:2209.06574`,
*Enumerative Combinatorics and Applications* 3:2 (2023) #S2R15):

1. **Exact Hausdorff moment representation** (Eqs. `\label{22/06-6}`):
   - `integrableOn_pow_mul_tutteWeight`: $x \mapsto x^n W_M(x)$ is integrable on $(0, R)$ for all
     $M, n \in \mathbb{N}$.
   - `integral_pow_mul_tutteWeight_eq_brownTutte`:
     $\int_0^R x^n W_M(x)\,dx = A(M, n)$ for all $M, n \in \mathbb{N}$.
   - `integral_tutteNormWeight_eq_one`: $\int_0^R \tilde{W}_M(x)\,dx = 1$.
2. **Compact moment uniqueness on `(0, R)`** (Section 3, line 207):
   - `eqOn_Ioo_of_forall_integral_pow_eq_tutteWeight`: any continuous integrable function on
     $(0, R)$ with moments $A(M, n)$ agrees pointwise with $W_M$ on $(0, R)$, proved via compact
     moment determinacy on $[0, R]$.
3. **Euler Beta Mellin transform and inversion** (Eq. `\label{26/06-1}`):
   - `eulerBetaKernel` $E_{a, b}(x) = (1 - x)^{b - a - 1} x^a / \Gamma(b - a)$ on $(0, 1)$ and $0$
     otherwise, with $\mathcal{M}[E_{a, b}; s] = \Gamma(s + a) / \Gamma(s + b)$ for $b > a$ and
     $\mathrm{Re}(s) > -a$.
4. **Threefold Mellin convolution positivity for $M = 0, 1$ and sign-indefiniteness for $M \ge 2$**
   (Eqs. `\label{26/06-2}`--`\label{26/06-7}`):
   - `tutteWeight_zero_nonneg`, `tutteWeight_one_nonneg`: $W_0(x) \ge 0$ and $W_1(x) \ge 0$ on
     $\mathbb{R}$ via the fourfold Gamma-ratio factorizations into positive Euler Beta kernels.
   - `not_forall_nonneg_tutteWeight_of_two_le`, `exists_pos_and_neg_tutteWeight_of_two_le`: for
     every $M \ge 2$, $W_M$ cannot be nonnegative on $(0, R)$ because $s = 0 > \frac{1}{2} -
     \frac{M}{2}$ gives $\int_0^R x^{-1} W_M(x)\,dx = 0$ while $\int_0^R W_M(x)\,dx = A(M, 0) > 0$,
     so $W_M$ takes both strictly positive and strictly negative values on $(0, R)$.
5. **Endpoint vanishing at $x \to 0^+$ ($M \ge 1$) and $x \to R^-$ ($M \ge 0$)**
   (Abstract line 70, Fig. 1 caption line 282, Fig. 2 caption line 289):
   - `tendsto_tutteWeight_nhdsRight_zero`, `tendsto_tutteNormWeight_nhdsRight_zero`:
     $W_M(x) \to 0$ and $\tilde{W}_M(x) \to 0$ as $x \to 0^+$ for all $M \ge 1$.
   - `tendsto_tutteWeight_nhdsLeft_radius`, `tendsto_tutteNormWeight_nhdsLeft_radius`:
     $W_M(x) \to 0$ and $\tilde{W}_M(x) \to 0$ as $x \to R^-$ for all $M \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2209_06574.integrableOn_pow_mul_tutteWeight`,
  `Papers.arxiv_2209_06574.integral_pow_mul_tutteWeight_eq_brownTutte`,
  `Papers.arxiv_2209_06574.integral_tutteNormWeight_eq_one`.
* `Papers.arxiv_2209_06574.eqOn_Ioo_of_forall_integral_pow_eq_tutteWeight`.
* `Papers.arxiv_2209_06574.eulerBetaKernel`,
  `Papers.arxiv_2209_06574.eulerBetaKernel_nonneg`,
  `Papers.arxiv_2209_06574.hasMellin_eulerBetaKernel`.
* `Papers.arxiv_2209_06574.tutteWeight_zero_nonneg`,
  `Papers.arxiv_2209_06574.tutteWeight_one_nonneg`,
  `Papers.arxiv_2209_06574.not_forall_nonneg_tutteWeight_of_two_le`,
  `Papers.arxiv_2209_06574.exists_pos_and_neg_tutteWeight_of_two_le`.
* `Papers.arxiv_2209_06574.tendsto_tutteWeight_nhdsRight_zero`,
  `Papers.arxiv_2209_06574.tendsto_tutteNormWeight_nhdsRight_zero`,
  `Papers.arxiv_2209_06574.tendsto_tutteWeight_nhdsLeft_radius`,
  `Papers.arxiv_2209_06574.tendsto_tutteNormWeight_nhdsLeft_radius`.

## Source correspondence

* `Tutte-arXiv-cor.tex`:
  - Eqs. `\label{22/06-6}`, `\label{28/06-1a}`:
    `integrableOn_pow_mul_tutteWeight`, `integral_pow_mul_tutteWeight_eq_brownTutte`,
    `integral_tutteNormWeight_eq_one`.
  - Section 3 uniqueness remark (line 207): `eqOn_Ioo_of_forall_integral_pow_eq_tutteWeight`.
  - Eq. `\label{26/06-1}`: `eulerBetaKernel`, `hasMellin_eulerBetaKernel`.
  - Eqs. `\label{26/06-2}`--`\label{26/06-5}`: `tutteWeight_zero_nonneg`, `tutteWeight_one_nonneg`.
  - Eqs. `\label{26/06-6}`--`\label{26/06-7}` (line 248):
    `not_forall_nonneg_tutteWeight_of_two_le`, `exists_pos_and_neg_tutteWeight_of_two_le`.
  - Abstract (line 70) and Figs. 1--2 captions (lines 282, 289):
    `tendsto_tutteWeight_nhdsRight_zero`, `tendsto_tutteNormWeight_nhdsRight_zero`,
    `tendsto_tutteWeight_nhdsLeft_radius`, `tendsto_tutteNormWeight_nhdsLeft_radius`.

## Formalization Notes

* Eq. `\label{26/06-1}` in `Tutte-arXiv-cor.tex` writes $(1 - x)^{1 - a + b}$ instead of
  $(1 - x)^{b - a - 1}$ in the numerator of $\mathcal{M}^{-1}[\Gamma(s + a) / \Gamma(s + b); x]$.
  `eulerBetaKernel` and `hasMellin_eulerBetaKernel` use the exact exponent $b - a - 1$.
-/

@[expose] public section

namespace Papers.arxiv_2209_06574

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology Nat

/-! ### 1. Exact Hausdorff Moment Theorem on `(0, R)` -/

private lemma mellin_integrand_nat_eq_ofReal (M n : ℕ) (x : ℝ) :
    ((x : ℂ) ^ (((n + 1 : ℕ) : ℂ) - 1) • (tutteWeight M x : ℂ)) =
      (((x ^ n * tutteWeight M x : ℝ) : ℂ)) := by
  have hexp : (((n + 1 : ℕ) : ℂ) - 1) = (n : ℂ) := by push_cast; ring
  rw [hexp, Complex.cpow_natCast, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Integrability of $x \mapsto x^n W_M(x)$ on $(0, R)$ for all $M, n \in \mathbb{N}$. -/
theorem integrableOn_pow_mul_tutteWeight (M n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * tutteWeight M x) (Set.Ioo 0 tutteRadius) := by
  have hs : (1 : ℝ) / 2 - (M : ℝ) / 2 < (((n + 1 : ℕ) : ℂ)).re := by
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Complex.natCast_re, Nat.cast_add, Nat.cast_one]
    linarith
  have hm := (hasMellin_tutteWeight M hs).1
  have hioi : IntegrableOn (fun x : ℝ ↦ x ^ n * tutteWeight M x) (Set.Ioi 0) := by
    have hre := Complex.reCLM.integrable_comp hm
    refine hre.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mellin_integrand_nat_eq_ofReal, Complex.reCLM_apply, Complex.ofReal_re]
  exact hioi.mono_set fun _ hx ↦ hx.1

private lemma setIntegral_Ioo_eq_setIntegral_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} {f : ℝ → E}
    (hsupp : ∀ x ∈ Set.Ioi (0 : ℝ) \ Set.Ioo (0 : ℝ) b, f x = 0) :
    (∫ x : ℝ in Set.Ioo 0 b, f x) = ∫ x : ℝ in Set.Ioi 0, f x := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) b
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1]
  · rw [Set.indicator_of_notMem hx]
    by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx0, hsupp x ⟨hx0, hx⟩]
    · rw [Set.indicator_of_notMem hx0]

/-- **Exact Hausdorff moment theorem for Brown--Tutte numbers** (Eq. `\label{22/06-6}`):
$$\int_0^R x^n \, W_M(x) \, dx = A(M, n)$$
for all $M, n \in \mathbb{N}$, where $R = 4^4 / 3^3$. -/
theorem integral_pow_mul_tutteWeight_eq_brownTutte (M n : ℕ) :
    (∫ x : ℝ in Set.Ioo 0 tutteRadius, x ^ n * tutteWeight M x) = (brownTutte M n : ℝ) := by
  have hs : (1 : ℝ) / 2 - (M : ℝ) / 2 < (((n + 1 : ℕ) : ℂ)).re := by
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Complex.natCast_re, Nat.cast_add, Nat.cast_one]
    linarith
  have hm_val := mellin_tutteWeight_eq M hs
  have hint_eq :
      (∫ x : ℝ in Set.Ioo 0 tutteRadius, x ^ n * tutteWeight M x) =
      ∫ x : ℝ in Set.Ioi 0, x ^ n * tutteWeight M x :=
    setIntegral_Ioo_eq_setIntegral_Ioi fun x hx ↦ by
      rw [tutteWeight_eq_zero_of_not_mem_Ioo hx.2, mul_zero]
  have hre_mellin :
      (mellin (fun x : ℝ ↦ (tutteWeight M x : ℂ)) ((n + 1 : ℕ) : ℂ)).re =
      ∫ x : ℝ in Set.Ioi 0, x ^ n * tutteWeight M x := by
    unfold mellin
    have hcongr :
        (∫ x : ℝ in Set.Ioi 0,
          (x : ℂ) ^ (((n + 1 : ℕ) : ℂ) - 1) • (tutteWeight M x : ℂ)) =
        ∫ x : ℝ in Set.Ioi 0, RCLike.ofReal (x ^ n * tutteWeight M x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
        mellin_integrand_nat_eq_ofReal M n x
    change (∫ x : ℝ in Set.Ioi 0,
      (x : ℂ) ^ (((n + 1 : ℕ) : ℂ) - 1) • (tutteWeight M x : ℂ)).re = _
    rw [hcongr, integral_ofReal]
    rfl
  rw [hint_eq, ← hre_mellin, hm_val]
  have harg4 : 4 * ((n + 1 : ℕ) : ℂ) + 2 * (M : ℂ) - 2 =
      ((4 * n + 2 * M + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  have harg3 : 3 * ((n + 1 : ℕ) : ℂ) + 2 * (M : ℂ) + 1 =
      ((3 * n + 2 * M + 3 : ℕ) : ℂ) + 1 := by push_cast; ring
  have hargn : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
  rw [harg4, harg3, hargn, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, brownTutte_def]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.ofReal_re, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]

/-- Unit zeroth moment of the normalized weight function $\tilde{W}_M(x) = W_M(x) / A(M, 0)$:
$$\int_0^R \tilde{W}_M(x) \, dx = 1.$$ -/
theorem integral_tutteNormWeight_eq_one (M : ℕ) :
    (∫ x : ℝ in Set.Ioo 0 tutteRadius, tutteNormWeight M x) = 1 := by
  have h0 : (brownTutte M 0 : ℝ) ≠ 0 := by exact_mod_cast (brownTutte_pos M 0).ne'
  simp only [tutteNormWeight_def, div_eq_mul_inv, integral_mul_const]
  have hm0 := integral_pow_mul_tutteWeight_eq_brownTutte M 0
  simp only [pow_zero, one_mul] at hm0
  rw [hm0, mul_inv_cancel₀ h0]

/-! ### 2. Uniqueness of the Moment Solution on `(0, R)` -/

/-- **Uniqueness of the Hausdorff moment solution on `(0, R)`** (Section 3, line 207):
any continuous integrable function $f : (0, R) \to \mathbb{R}$ having moments
$\int_0^R x^n f(x)\,dx = A(M, n)$ for all $n \in \mathbb{N}$ coincides with $W_M(x)$ on $(0, R)$. -/
theorem eqOn_Ioo_of_forall_integral_pow_eq_tutteWeight {M : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo 0 tutteRadius))
    (hf_int : IntegrableOn f (Set.Ioo 0 tutteRadius))
    (hmom : ∀ n : ℕ, (∫ x : ℝ in Set.Ioo 0 tutteRadius, x ^ n * f x) = (brownTutte M n : ℝ)) :
    Set.EqOn f (tutteWeight M) (Set.Ioo 0 tutteRadius) := by
  have hW_int : IntegrableOn (tutteWeight M) (Set.Ioo 0 tutteRadius) := by
    simpa using integrableOn_pow_mul_tutteWeight M 0
  let d : ℝ → ℝ := Set.indicator (Set.Ioo 0 tutteRadius) (fun x ↦ f x - tutteWeight M x)
  let dPlus : ℝ → ℝ := fun x ↦ max (d x) 0
  let dMinus : ℝ → ℝ := fun x ↦ max (-d x) 0
  have hd_int : Integrable d volume := (hf_int.sub hW_int).integrable_indicator measurableSet_Ioo
  have hdPlus_int : Integrable dPlus volume := hd_int.pos_part
  have hdMinus_int : Integrable dMinus volume := hd_int.neg_part
  have hdPlus_nonneg : ∀ x : ℝ, 0 ≤ dPlus x := fun x ↦ le_max_right _ _
  have hdMinus_nonneg : ∀ x : ℝ, 0 ≤ dMinus x := fun x ↦ le_max_right _ _
  let g : ℝ → ℝ := Set.indicator (Set.Ioo 0 tutteRadius) (hd_int.aestronglyMeasurable.mk d)
  have hg_ae : g =ᵐ[volume] d := by
    have hd_idem : Set.indicator (Set.Ioo 0 tutteRadius) d = d := by
      ext x; by_cases hx : x ∈ Set.Ioo 0 tutteRadius <;> simp [d, hx]
    calc g = Set.indicator (Set.Ioo 0 tutteRadius) (hd_int.aestronglyMeasurable.mk d) := rfl
      _ =ᵐ[volume] Set.indicator (Set.Ioo 0 tutteRadius) d :=
        hd_int.aestronglyMeasurable.ae_eq_mk.indicator.symm
      _ = d := hd_idem
  have hg_meas : Measurable g :=
    hd_int.aestronglyMeasurable.measurable_mk.indicator measurableSet_Ioo
  let gPlus : ℝ → ℝ := fun x ↦ max (g x) 0
  let gMinus : ℝ → ℝ := fun x ↦ max (-g x) 0
  have hgPlus_meas : Measurable gPlus := hg_meas.sup measurable_const
  have hgMinus_meas : Measurable gMinus := hg_meas.neg.sup measurable_const
  have hgPlus_ae : gPlus =ᵐ[volume] dPlus := hg_ae.mono fun x hx ↦ by simp [gPlus, dPlus, hx]
  have hgMinus_ae : gMinus =ᵐ[volume] dMinus := hg_ae.mono fun x hx ↦ by simp [gMinus, dMinus, hx]
  have hgPlus_int : Integrable gPlus volume := hdPlus_int.congr hgPlus_ae.symm
  have hgMinus_int : Integrable gMinus volume := hdMinus_int.congr hgMinus_ae.symm
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (gPlus x))
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (gMinus x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hgPlus_int.hasFiniteIntegral
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hgMinus_int.hasFiniteIntegral
  have hμ_supp : μ (Set.Icc 0 tutteRadius)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl, ← lintegral_indicator measurableSet_Icc.compl]
    have hind : (Set.Icc 0 tutteRadius)ᶜ.indicator (fun x ↦ ENNReal.ofReal (gPlus x)) = 0 := by
      ext x
      by_cases hx : x ∈ (Set.Icc 0 tutteRadius)ᶜ
      · have hnot : x ∉ Set.Ioo 0 tutteRadius := fun h ↦ hx ⟨h.1.le, h.2.le⟩
        simp [Set.indicator_of_mem hx, gPlus, g, hnot]
      · simp [Set.indicator_of_notMem hx]
    simp [hind]
  have hν_supp : ν (Set.Icc 0 tutteRadius)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl, ← lintegral_indicator measurableSet_Icc.compl]
    have hind : (Set.Icc 0 tutteRadius)ᶜ.indicator (fun x ↦ ENNReal.ofReal (gMinus x)) = 0 := by
      ext x
      by_cases hx : x ∈ (Set.Icc 0 tutteRadius)ᶜ
      · have hnot : x ∉ Set.Ioo 0 tutteRadius := fun h ↦ hx ⟨h.1.le, h.2.le⟩
        simp [Set.indicator_of_mem hx, gMinus, g, hnot]
      · simp [Set.indicator_of_notMem hx]
    simp [hind]
  have hmom_eq : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ = ∫ x : ℝ, x ^ n ∂ν := by
    intro n
    have h1 : (∫ x : ℝ, x ^ n ∂μ) = ∫ x : ℝ, x ^ n * dPlus x := by
      rw [integral_withDensity_eq_integral_toReal_smul hgPlus_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (hgPlus_ae.mono fun x hx ↦ ?_)
      dsimp only
      have h0 : 0 ≤ gPlus x := le_max_right _ _
      rw [ENNReal.toReal_ofReal h0, smul_eq_mul, hx, mul_comm]
    have h2 : (∫ x : ℝ, x ^ n ∂ν) = ∫ x : ℝ, x ^ n * dMinus x := by
      rw [integral_withDensity_eq_integral_toReal_smul hgMinus_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (hgMinus_ae.mono fun x hx ↦ ?_)
      dsimp only
      have h0 : 0 ≤ gMinus x := le_max_right _ _
      rw [ENNReal.toReal_ofReal h0, smul_eq_mul, hx, mul_comm]
    have hint_plus : Integrable (fun x : ℝ ↦ x ^ n * dPlus x) volume := by
      refine (hdPlus_int.const_mul (tutteRadius ^ n)).mono'
        ((continuous_pow n).aestronglyMeasurable.mul hdPlus_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdPlus_nonneg x)]
      by_cases hx : x ∈ Set.Ioo 0 tutteRadius
      · rw [abs_of_nonneg (pow_nonneg hx.1.le n)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le n) (hdPlus_nonneg x)
      · have hd0 : dPlus x = 0 := by simp [dPlus, d, hx]
        simp [hd0]
    have hint_minus : Integrable (fun x : ℝ ↦ x ^ n * dMinus x) volume := by
      refine (hdMinus_int.const_mul (tutteRadius ^ n)).mono'
        ((continuous_pow n).aestronglyMeasurable.mul hdMinus_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdMinus_nonneg x)]
      by_cases hx : x ∈ Set.Ioo 0 tutteRadius
      · rw [abs_of_nonneg (pow_nonneg hx.1.le n)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le n) (hdMinus_nonneg x)
      · have hd0 : dMinus x = 0 := by simp [dMinus, d, hx]
        simp [hd0]
    have hdiff_zero : (∫ x : ℝ, x ^ n * dPlus x) - (∫ x : ℝ, x ^ n * dMinus x) = 0 := by
      rw [← integral_sub hint_plus hint_minus]
      have hsub_eq : (fun x : ℝ ↦ x ^ n * dPlus x - x ^ n * dMinus x) =
          Set.indicator (Set.Ioo 0 tutteRadius)
            (fun x ↦ x ^ n * f x - x ^ n * tutteWeight M x) := by
        ext x
        by_cases hx : x ∈ Set.Ioo 0 tutteRadius
        · have hd_part : dPlus x - dMinus x = f x - tutteWeight M x := by
            simp only [dPlus, dMinus, d, Set.indicator_of_mem hx]
            by_cases hsign : 0 ≤ f x - tutteWeight M x
            · rw [max_eq_left hsign, max_eq_right (neg_nonpos.mpr hsign), sub_zero]
            · push Not at hsign
              rw [max_eq_right hsign.le, max_eq_left (neg_nonneg.mpr hsign.le), zero_sub, neg_neg]
          rw [Set.indicator_of_mem hx, ← mul_sub, hd_part, mul_sub]
        · simp [dPlus, dMinus, d, hx]
      rw [hsub_eq, integral_indicator measurableSet_Ioo,
        integral_sub (hf_int.bdd_mul (continuous_pow n).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le n)]
            exact pow_le_pow_left₀ hx.1.le hx.2.le n))
          (integrableOn_pow_mul_tutteWeight M n),
        hmom n, integral_pow_mul_tutteWeight_eq_brownTutte M n, sub_self]
    rw [h1, h2]
    exact sub_eq_zero.mp hdiff_zero
  have hμν : μ = ν :=
    TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc hμ_supp hν_supp hmom_eq
  let A : Set ℝ := Set.Ioo 0 tutteRadius ∩ {x : ℝ | 0 ≤ g x}
  let B : Set ℝ := Set.Ioo 0 tutteRadius ∩ {x : ℝ | g x < 0}
  have hA_meas : MeasurableSet A := measurableSet_Ioo.inter (hg_meas measurableSet_Ici)
  have hB_meas : MeasurableSet B := measurableSet_Ioo.inter (hg_meas measurableSet_Iio)
  have hg_A_ae : g =ᵐ[volume.restrict A] 0 := by
    have hμA : (μ A).toReal = (ν A).toReal := by rw [hμν]
    rw [withDensity_apply _ hA_meas, withDensity_apply _ hA_meas] at hμA
    change (∫⁻ a in A, ENNReal.ofReal (gPlus a)).toReal =
      (∫⁻ a in A, ENNReal.ofReal (gMinus a)).toReal at hμA
    rw [← integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem hA_meas fun a _ ↦ le_max_right (g a) (0 : ℝ))
        hgPlus_meas.aestronglyMeasurable.restrict,
      ← integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem hA_meas fun a _ ↦ le_max_right (-g a) (0 : ℝ))
        hgMinus_meas.aestronglyMeasurable.restrict] at hμA
    have hplus_eq : (∫ x in A, gPlus x) = ∫ x in A, g x :=
      setIntegral_congr_fun hA_meas fun x hx ↦ max_eq_left hx.2
    have hminus_eq : (∫ x in A, gMinus x) = 0 := by
      rw [setIntegral_congr_fun hA_meas fun x hx ↦ max_eq_right (neg_nonpos.mpr hx.2)]
      simp
    have hint_gA : ∫ x in A, g x = 0 := by linarith
    exact (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hA_meas fun x hx ↦ hx.2) (hgPlus_int.integrableOn.congr_fun
        (fun x hx ↦ max_eq_left hx.2) hA_meas)).mp hint_gA
  have hg_B_ae : g =ᵐ[volume.restrict B] 0 := by
    have hμB : (μ B).toReal = (ν B).toReal := by rw [hμν]
    rw [withDensity_apply _ hB_meas, withDensity_apply _ hB_meas] at hμB
    change (∫⁻ a in B, ENNReal.ofReal (gPlus a)).toReal =
      (∫⁻ a in B, ENNReal.ofReal (gMinus a)).toReal at hμB
    rw [← integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem hB_meas fun a _ ↦ le_max_right (g a) (0 : ℝ))
        hgPlus_meas.aestronglyMeasurable.restrict,
      ← integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem hB_meas fun a _ ↦ le_max_right (-g a) (0 : ℝ))
        hgMinus_meas.aestronglyMeasurable.restrict] at hμB
    have hplus_eq : (∫ x in B, gPlus x) = 0 := by
      rw [setIntegral_congr_fun hB_meas fun x hx ↦ max_eq_right hx.2.le]
      simp
    have hminus_eq : (∫ x in B, gMinus x) = ∫ x in B, (-g x) :=
      setIntegral_congr_fun hB_meas fun x hx ↦ max_eq_left (neg_nonneg.mpr hx.2.le)
    have hint_negB : ∫ x in B, (-g x) = 0 := by linarith
    have hneg_ae : (fun x ↦ -g x) =ᵐ[volume.restrict B] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem hB_meas fun x hx ↦ neg_nonneg.mpr hx.2.le)
        (hgMinus_int.integrableOn.congr_fun
          (fun x hx ↦ max_eq_left (neg_nonneg.mpr hx.2.le)) hB_meas)).mp hint_negB
    exact hneg_ae.mono fun x hx ↦ neg_eq_zero.mp hx
  have hIoo_union : Set.Ioo 0 tutteRadius = A ∪ B := by
    ext x
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      by_cases hg0 : 0 ≤ g x
      · exact Or.inl ⟨hx, hg0⟩
      · push Not at hg0; exact Or.inr ⟨hx, hg0⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hg_Ioo_ae : g =ᵐ[volume.restrict (Set.Ioo 0 tutteRadius)] 0 := by
    rw [hIoo_union]
    change ∀ᵐ x ∂volume.restrict (A ∪ B), g x = 0
    rw [ae_restrict_union_iff]
    exact ⟨hg_A_ae, hg_B_ae⟩
  have hd_Ioo_ae : f =ᵐ[volume.restrict (Set.Ioo 0 tutteRadius)] tutteWeight M := by
    have hd0 : d =ᵐ[volume.restrict (Set.Ioo 0 tutteRadius)] 0 :=
      (hg_ae.restrict).symm.trans hg_Ioo_ae
    filter_upwards [hd0, ae_restrict_mem measurableSet_Ioo] with x hx0 hxmem
    have hsub0 : f x - tutteWeight M x = 0 := by
      simpa [d, Set.indicator_of_mem hxmem] using hx0
    exact sub_eq_zero.mp hsub0
  intro x hx
  by_contra hne
  have hopen : IsOpen ((Set.Ioo 0 tutteRadius) ∩ {u : ℝ | f u - tutteWeight M u ≠ 0}) :=
    (hf_cont.sub (continuousOn_tutteWeight_Ioo M)).isOpen_inter_preimage
      isOpen_Ioo isOpen_compl_singleton
  have hmem : x ∈ (Set.Ioo 0 tutteRadius) ∩ {u : ℝ | f u - tutteWeight M u ≠ 0} :=
    ⟨hx, sub_ne_zero.mpr hne⟩
  have hpos_meas : 0 < volume ((Set.Ioo 0 tutteRadius) ∩ {u : ℝ | f u - tutteWeight M u ≠ 0}) :=
    hopen.measure_pos volume ⟨x, hmem⟩
  have hzero_meas : volume ((Set.Ioo 0 tutteRadius) ∩ {u : ℝ | f u - tutteWeight M u ≠ 0}) = 0 := by
    have hcompl :
        {u : ℝ | ¬ f u = tutteWeight M u} = {u : ℝ | f u - tutteWeight M u ≠ 0} := by
      ext u; simp [sub_eq_zero]
    have hae_zero :
        volume.restrict (Set.Ioo 0 tutteRadius) {u : ℝ | f u - tutteWeight M u ≠ 0} = 0 := by
      rw [← hcompl]; exact ae_iff.mp hd_Ioo_ae
    rwa [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hae_zero
  exact hpos_meas.ne' hzero_meas

/-! ### 3. Euler Beta Mellin Kernel and Inversion (Eq. `\label{26/06-1}`) -/

/-- Euler Beta Mellin kernel on $(0, 1)$ (Eq. `\label{26/06-1}`):
$$E_{a, b}(x) = \frac{(1 - x)^{b - a - 1} x^a}{\Gamma(b - a)} \mathbf{1}_{(0, 1)}(x).$$ -/
noncomputable def eulerBetaKernel (a b x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (0 : ℝ) 1 then
    (1 - x) ^ (b - a - 1) * x ^ a / Real.Gamma (b - a)
  else 0

/-- Nonnegativity of `eulerBetaKernel a b x` everywhere on $\mathbb{R}$ whenever $a < b$. -/
theorem eulerBetaKernel_nonneg {a b : ℝ} (hab : a < b) (x : ℝ) :
    0 ≤ eulerBetaKernel a b x := by
  unfold eulerBetaKernel
  split_ifs with hx
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
      (Real.rpow_nonneg hx.1.le _)) (Real.Gamma_pos_of_pos (sub_pos.mpr hab)).le
  · exact le_rfl

/-- **Euler Beta Mellin transform formula** (Eq. `\label{26/06-1}`): for $b > a$ and
$\mathrm{Re}(s) > -a$,
$$\mathcal{M}[E_{a, b}; s] = \frac{\Gamma(s + a)}{\Gamma(s + b)}.$$ -/
theorem hasMellin_eulerBetaKernel {a b : ℝ} (hab : a < b) {s : ℂ} (hs : -a < s.re) :
    HasMellin (fun x : ℝ ↦ (eulerBetaKernel a b x : ℂ)) s
      (Complex.Gamma (s + a) / Complex.Gamma (s + b)) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hu : 0 < (s + (a : ℂ)).re := by rw [add_re, ofReal_re]; linarith
  have hv : 0 < (((b - a : ℝ) : ℂ)).re := by rw [ofReal_re]; exact hba_pos
  have hgam_ba_ne : ((Real.Gamma (b - a) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hba_pos).ne'
  have hintegrand_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ((x : ℂ) ^ (s - 1) • (eulerBetaKernel a b x : ℂ)) =
      ((x : ℂ) ^ ((s + (a : ℂ)) - 1) * (1 - (x : ℂ)) ^ ((((b - a : ℝ) : ℂ)) - 1)) /
        ((Real.Gamma (b - a) : ℝ) : ℂ) := by
    intro x hx
    unfold eulerBetaKernel
    split_ifs
    rw [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_cpow (sub_pos.mpr hx.2).le, Complex.ofReal_cpow hx.1.le,
      Complex.ofReal_sub, Complex.ofReal_one]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hpow : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ (a : ℂ) = (x : ℂ) ^ ((s + (a : ℂ)) - 1) := by
      rw [← Complex.cpow_add _ _ hx_ne]
      congr 1; ring
    have hexp_b : ((((b - a : ℝ) : ℂ)) - 1) = (((b - a - 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [hexp_b]
    calc (x : ℂ) ^ (s - 1) *
          (((1 - (x : ℂ)) ^ (((b - a - 1 : ℝ) : ℂ)) * (x : ℂ) ^ (a : ℂ)) /
            ((Real.Gamma (b - a) : ℝ) : ℂ))
        = (((x : ℂ) ^ (s - 1) * (x : ℂ) ^ (a : ℂ)) *
            (1 - (x : ℂ)) ^ (((b - a - 1 : ℝ) : ℂ))) /
            ((Real.Gamma (b - a) : ℝ) : ℂ) := by ring
      _ = ((x : ℂ) ^ ((s + (a : ℂ)) - 1) *
            (1 - (x : ℂ)) ^ (((b - a - 1 : ℝ) : ℂ))) /
            ((Real.Gamma (b - a) : ℝ) : ℂ) := by rw [hpow]
  have hbeta_int : IntegrableOn
      (fun x : ℝ ↦ ((x : ℂ) ^ ((s + (a : ℂ)) - 1) *
        (1 - (x : ℂ)) ^ ((((b - a : ℝ) : ℂ)) - 1)) / ((Real.Gamma (b - a) : ℝ) : ℂ))
      (Set.Ioo 0 1) := by
    have hconv := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hu hv)
    exact hconv.div_const _
  have hconv_Ioo : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (eulerBetaKernel a b x : ℂ)) (Set.Ioo 0 1) :=
    hbeta_int.congr_fun (fun x hx ↦ (hintegrand_Ioo x hx).symm) measurableSet_Ioo
  have hconv : MellinConvergent (fun x : ℝ ↦ (eulerBetaKernel a b x : ℂ)) s := by
    have hind : (Set.Ioo (0 : ℝ) 1).indicator
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (eulerBetaKernel a b x : ℂ)) =
        fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (eulerBetaKernel a b x : ℂ) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx]
        simp [eulerBetaKernel, hx]
    have hint_all : Integrable
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (eulerBetaKernel a b x : ℂ)) volume := by
      rw [← hind]
      exact hconv_Ioo.integrable_indicator measurableSet_Ioo
    exact hint_all.integrableOn
  refine ⟨hconv, ?_⟩
  unfold mellin
  have hint_eq :
      (∫ x : ℝ in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) • (eulerBetaKernel a b x : ℂ)) =
      ∫ x : ℝ in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • (eulerBetaKernel a b x : ℂ) :=
    setIntegral_Ioo_eq_setIntegral_Ioi fun x hx ↦ by
      simp [eulerBetaKernel, hx.2]
  rw [← hint_eq, setIntegral_congr_fun measurableSet_Ioo hintegrand_Ioo, integral_div,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  change Complex.betaIntegral (s + (a : ℂ)) ((b - a : ℝ) : ℂ) /
    ((Real.Gamma (b - a) : ℝ) : ℂ) = Complex.Gamma (s + (a : ℂ)) / Complex.Gamma (s + (b : ℂ))
  have hgam_rel := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
  have hsum : (s + (a : ℂ)) + ((b - a : ℝ) : ℂ) = s + (b : ℂ) := by push_cast; ring
  rw [hsum, Complex.Gamma_ofReal] at hgam_rel
  have hsb_pos : 0 < (s + (b : ℂ)).re := by rw [add_re, ofReal_re]; linarith
  have hgam_sb_ne : Complex.Gamma (s + (b : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hsb_pos
  rw [div_eq_iff hgam_ba_ne, div_mul_eq_mul_div, eq_div_iff hgam_sb_ne]
  calc Complex.betaIntegral (s + (a : ℂ)) ((b - a : ℝ) : ℂ) * Complex.Gamma (s + (b : ℂ))
      = Complex.Gamma (s + (b : ℂ)) * Complex.betaIntegral (s + (a : ℂ)) ((b - a : ℝ) : ℂ) :=
        mul_comm _ _
    _ = Complex.Gamma (s + (a : ℂ)) * ((Real.Gamma (b - a) : ℝ) : ℂ) := hgam_rel.symm

/-! ### 4. Threefold Mellin Convolution Positivity ($M = 0, 1$) and Sign Change ($M \ge 2$) -/

private lemma mellinMulConv_ofReal_nonneg {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ f x) (hg : ∀ x : ℝ, 0 ≤ g x) (x : ℝ) :
    ∃ y : ℝ, 0 ≤ y ∧
      mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x = (y : ℂ) := by
  refine ⟨∫ t : ℝ in Set.Ioi 0, t⁻¹ * (f (x / t) * g t), ?_, ?_⟩
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg (hf _) (hg _))
  · rw [mellinMulConv_eq_integral]
    have hcongr :
        (fun t : ℝ ↦ t⁻¹ • ((f (x / t) : ℂ) * (g t : ℂ))) =
        fun t : ℝ ↦ RCLike.ofReal (t⁻¹ * (f (x / t) * g t)) := by
      ext t
      rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      rfl
    change (∫ t : ℝ in Set.Ioi 0, t⁻¹ • ((f (x / t) : ℂ) * (g t : ℂ))) =
      RCLike.ofReal (∫ t : ℝ in Set.Ioi 0, t⁻¹ * (f (x / t) * g t))
    rw [hcongr, integral_ofReal]

private noncomputable def threefoldBetaConv (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ → ℂ :=
  mellinMulConv
    (mellinMulConv
      (fun x : ℝ ↦ (eulerBetaKernel a₁ b₁ x : ℂ))
      (fun x : ℝ ↦ (eulerBetaKernel a₂ b₂ x : ℂ)))
    (fun x : ℝ ↦ (eulerBetaKernel a₃ b₃ x : ℂ))

private noncomputable def fourfoldBetaConv (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : ℝ → ℂ :=
  mellinMulConv (threefoldBetaConv a₁ b₁ a₂ b₂ a₃ b₃)
    (fun x : ℝ ↦ (eulerBetaKernel a₄ b₄ x : ℂ))

private lemma threefoldBetaConv_ofReal_nonneg
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃) (x : ℝ) :
    ∃ y : ℝ, 0 ≤ y ∧ threefoldBetaConv a₁ b₁ a₂ b₂ a₃ b₃ x = (y : ℂ) := by
  have hc12 : ∀ u : ℝ, ∃ y : ℝ, 0 ≤ y ∧
      mellinMulConv (fun t : ℝ ↦ (eulerBetaKernel a₁ b₁ t : ℂ))
        (fun t : ℝ ↦ (eulerBetaKernel a₂ b₂ t : ℂ)) u = (y : ℂ) :=
    fun u ↦ mellinMulConv_ofReal_nonneg (eulerBetaKernel_nonneg h₁) (eulerBetaKernel_nonneg h₂) u
  let h12 : ℝ → ℝ := fun t ↦ (hc12 t).choose
  have hh12_eq : (fun t : ℝ ↦ (h12 t : ℂ)) =
      mellinMulConv (fun t : ℝ ↦ (eulerBetaKernel a₁ b₁ t : ℂ))
        (fun t : ℝ ↦ (eulerBetaKernel a₂ b₂ t : ℂ)) :=
    funext fun t ↦ (hc12 t).choose_spec.2.symm
  unfold threefoldBetaConv
  rw [← hh12_eq]
  exact mellinMulConv_ofReal_nonneg (fun t ↦ (hc12 t).choose_spec.1)
    (eulerBetaKernel_nonneg h₃) x

private lemma fourfoldBetaConv_ofReal_nonneg
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃) (h₄ : a₄ < b₄) (x : ℝ) :
    ∃ y : ℝ, 0 ≤ y ∧ fourfoldBetaConv a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ x = (y : ℂ) := by
  let h123 : ℝ → ℝ := fun t ↦ (threefoldBetaConv_ofReal_nonneg h₁ h₂ h₃ t).choose
  have hh123_eq : (fun t : ℝ ↦ (h123 t : ℂ)) = threefoldBetaConv a₁ b₁ a₂ b₂ a₃ b₃ :=
    funext fun t ↦ (threefoldBetaConv_ofReal_nonneg h₁ h₂ h₃ t).choose_spec.2.symm
  unfold fourfoldBetaConv
  rw [← hh123_eq]
  exact mellinMulConv_ofReal_nonneg
    (fun t ↦ (threefoldBetaConv_ofReal_nonneg h₁ h₂ h₃ t).choose_spec.1)
    (eulerBetaKernel_nonneg h₄) x

private lemma hasMellin_threefoldBetaConv
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃)
    {s : ℂ} (hs₁ : -a₁ < s.re) (hs₂ : -a₂ < s.re) (hs₃ : -a₃ < s.re) :
    HasMellin (threefoldBetaConv a₁ b₁ a₂ b₂ a₃ b₃) s
      ((Complex.Gamma (s + a₁) / Complex.Gamma (s + b₁)) *
        (Complex.Gamma (s + a₂) / Complex.Gamma (s + b₂)) *
        (Complex.Gamma (s + a₃) / Complex.Gamma (s + b₃))) := by
  have hm₁ := hasMellin_eulerBetaKernel h₁ hs₁
  have hm₂ := hasMellin_eulerBetaKernel h₂ hs₂
  have hm₃ := hasMellin_eulerBetaKernel h₃ hs₃
  have hm₁₂ := hasMellin_mellinMulConv hm₁.1 hm₂.1
  rw [hm₁.2, hm₂.2] at hm₁₂
  have hm₁₂₃ := hasMellin_mellinMulConv hm₁₂.1 hm₃.1
  rw [hm₁₂.2, hm₃.2] at hm₁₂₃
  exact hm₁₂₃

private lemma hasMellin_fourfoldBetaConv
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃) (h₄ : a₄ < b₄)
    {s : ℂ} (hs₁ : -a₁ < s.re) (hs₂ : -a₂ < s.re) (hs₃ : -a₃ < s.re) (hs₄ : -a₄ < s.re) :
    HasMellin (fourfoldBetaConv a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) s
      ((Complex.Gamma (s + a₁) / Complex.Gamma (s + b₁)) *
        (Complex.Gamma (s + a₂) / Complex.Gamma (s + b₂)) *
        (Complex.Gamma (s + a₃) / Complex.Gamma (s + b₃)) *
        (Complex.Gamma (s + a₄) / Complex.Gamma (s + b₄))) := by
  have hm₁₂₃ := hasMellin_threefoldBetaConv h₁ h₂ h₃ hs₁ hs₂ hs₃
  have hm₄ := hasMellin_eulerBetaKernel h₄ hs₄
  have hm₁₂₃₄ := hasMellin_mellinMulConv hm₁₂₃.1 hm₄.1
  rw [hm₁₂₃.2, hm₄.2] at hm₁₂₃₄
  exact hm₁₂₃₄

private lemma tutteWeight_nonneg_of_real_mellin_kernel
    {M : ℕ} (F : ℝ → ℂ) (K : ℂ → ℂ)
    (hc : (1 : ℝ) / 2 - (M : ℝ) / 2 < 1)
    (hF_nonneg : ∀ x : ℝ, ∃ y : ℝ, 0 ≤ y ∧ F x = (y : ℂ))
    (hF_mellin : ∀ s : ℂ, s.re = 1 → HasMellin F s (K s))
    (hfac : ∀ t : ℝ,
      let s : ℂ := ((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      K s =
      (Complex.Gamma (s - 1 / 2 + (M : ℂ) / 2) * Complex.Gamma (s - 1 / 4 + (M : ℂ) / 2) *
        Complex.Gamma (s + (M : ℂ) / 2) * Complex.Gamma (s + 1 / 4 + (M : ℂ) / 2)) /
      (Complex.Gamma (s + 1 / 3 + 2 * (M : ℂ) / 3) *
        Complex.Gamma (s + 2 / 3 + 2 * (M : ℂ) / 3) *
        Complex.Gamma (s + 1 + 2 * (M : ℂ) / 3) * Complex.Gamma s)) :
    ∀ x : ℝ, 0 ≤ tutteWeight M x := by
  let G : ℝ → ℂ := fun x ↦ ((weightConst M : ℝ) : ℂ) * F (tutteRadius⁻¹ * x)
  have hR_pos : 0 < tutteRadius := tutteRadius_pos
  have hR_inv_pos : 0 < tutteRadius⁻¹ := inv_pos.mpr hR_pos
  have hR_ne : (tutteRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hRinv_ne : ((tutteRadius⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hR_inv_pos.ne'
  have h_vert : ∀ t : ℝ,
      HasMellin (fun x : ℝ ↦ (tutteWeight M x : ℂ)) (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        (mellin G (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    intro t
    set s : ℂ := ((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = 1 := by simp [s]
    have hmW := hasMellin_tutteWeight M (by rw [hs_re]; exact hc)
    have hmF := hF_mellin s hs_re
    have hmG_val : mellin G s =
        ((weightConst M : ℝ) : ℂ) * ((tutteRadius : ℝ) : ℂ) ^ s * K s := by
      have hsmul : G = fun x ↦ ((weightConst M : ℝ) : ℂ) • F (tutteRadius⁻¹ * x) := by
        ext x; simp [G, smul_eq_mul]
      rw [hsmul, mellin_const_smul, mellin_comp_mul_left _ _ hR_inv_pos, hmF.2, smul_eq_mul,
        smul_eq_mul, ← mul_assoc]
      congr 1; congr 1
      have hlog_inv : Complex.log (((tutteRadius⁻¹ : ℝ) : ℂ)) = -Complex.log (tutteRadius : ℂ) := by
        rw [Complex.ofReal_inv]
        refine Complex.log_inv (tutteRadius : ℂ) ?_
        rw [ne_eq, Complex.arg_eq_pi_iff]
        intro ⟨hre, _⟩
        have hpos : 0 < ((tutteRadius : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hR_pos
        linarith
      rw [Complex.cpow_def_of_ne_zero hRinv_ne, Complex.cpow_def_of_ne_zero hR_ne, hlog_inv]
      congr 1; ring
    rw [hmG_val, hfac t]
    have hW_eq :
        ((tuttePrefactor M : ℝ) : ℂ) *
          (Complex.Gamma (4 * s + 2 * (M : ℂ) - 2) /
            (Complex.Gamma s * Complex.Gamma (3 * s + 2 * (M : ℂ) + 1))) =
        ((weightConst M : ℝ) : ℂ) * ((tutteRadius : ℝ) : ℂ) ^ s *
          ((Complex.Gamma (s - 1 / 2 + (M : ℂ) / 2) * Complex.Gamma (s - 1 / 4 + (M : ℂ) / 2) *
            Complex.Gamma (s + (M : ℂ) / 2) * Complex.Gamma (s + 1 / 4 + (M : ℂ) / 2)) /
          (Complex.Gamma (s + 1 / 3 + 2 * (M : ℂ) / 3) *
            Complex.Gamma (s + 2 / 3 + 2 * (M : ℂ) / 3) *
            Complex.Gamma (s + 1 + 2 * (M : ℂ) / 3) * Complex.Gamma s)) := by
      rw [tildeA_eq_weightConst_mul_meijerGKernel M s, meijerGKernel_four_zero,
        Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [tutteLowerParam_def, tutteUpperParam_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have hl0 : ((M : ℂ) - 1) / 2 + s = s - 1 / 2 + (M : ℂ) / 2 := by ring
      have hl1 : (2 * (M : ℂ) - 1) / 4 + s = s - 1 / 4 + (M : ℂ) / 2 := by ring
      have hl2 : (M : ℂ) / 2 + s = s + (M : ℂ) / 2 := by ring
      have hl3 : (2 * (M : ℂ) + 1) / 4 + s = s + 1 / 4 + (M : ℂ) / 2 := by ring
      have hu0 : (0 : ℂ) + s = s := by ring
      have hu1 : (2 * (M : ℂ) + 1) / 3 + s = s + 1 / 3 + 2 * (M : ℂ) / 3 := by ring
      have hu2 : (2 * (M : ℂ) + 2) / 3 + s = s + 2 / 3 + 2 * (M : ℂ) / 3 := by ring
      have hu3 : (2 * (M : ℂ) + 3) / 3 + s = s + 1 + 2 * (M : ℂ) / 3 := by ring
      rw [hl0, hl1, hl2, hl3, hu0, hu1, hu2, hu3]
      ring
    rwa [hW_eq] at hmW
  have hG_conv : MellinConvergent G 1 := by
    have hmF1 := hF_mellin 1 Complex.one_re
    have hsmul : G = fun x ↦ ((weightConst M : ℝ) : ℂ) • F (tutteRadius⁻¹ * x) := by
      ext x; simp [G, smul_eq_mul]
    rw [hsmul]
    exact ((MellinConvergent.comp_mul_left hR_inv_pos).mpr hmF1.1).const_smul _
  have hae : (fun x : ℝ ↦ (tutteWeight M x : ℂ)) =ᵐ[volume.restrict (Set.Ioi 0)] G :=
    MeasureTheory.ae_eq_of_mellin_vertical_eq (σ := 1)
      (hasMellin_tutteWeight M (by rw [Complex.ofReal_one, Complex.one_re]; exact hc)).1
      hG_conv (fun t ↦ (h_vert t).2)
  have hae_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 tutteRadius), 0 ≤ tutteWeight M x := by
    have hae_ioo :
        (fun x : ℝ ↦ (tutteWeight M x : ℂ)) =ᵐ[volume.restrict (Set.Ioo 0 tutteRadius)] G :=
      ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hae
    filter_upwards [hae_ioo] with x hx
    obtain ⟨y, hy0, hy_eq⟩ := hF_nonneg (tutteRadius⁻¹ * x)
    have hGx : G x = (((weightConst M * y : ℝ) : ℂ)) := by
      simp [G, hy_eq, Complex.ofReal_mul]
    rw [hGx] at hx
    have hW_eq : tutteWeight M x = weightConst M * y := Complex.ofReal_injective hx
    rw [hW_eq]
    exact mul_nonneg (weightConst_pos M).le hy0
  intro x
  by_cases hx : x ∈ Set.Ioo 0 tutteRadius
  · by_contra hneg
    push Not at hneg
    have hopen : IsOpen ((Set.Ioo 0 tutteRadius) ∩ {u : ℝ | tutteWeight M u < 0}) :=
      (continuousOn_tutteWeight_Ioo M).isOpen_inter_preimage isOpen_Ioo isOpen_Iio
    have hmem : x ∈ (Set.Ioo 0 tutteRadius) ∩ {u : ℝ | tutteWeight M u < 0} := ⟨hx, hneg⟩
    have hpos_meas : 0 < volume ((Set.Ioo 0 tutteRadius) ∩ {u : ℝ | tutteWeight M u < 0}) :=
      hopen.measure_pos volume ⟨x, hmem⟩
    have hzero_meas : volume ((Set.Ioo 0 tutteRadius) ∩ {u : ℝ | tutteWeight M u < 0}) = 0 := by
      have hcompl :
          {u : ℝ | ¬ 0 ≤ tutteWeight M u} = {u : ℝ | tutteWeight M u < 0} := by
        ext u; simp
      have hae_zero :
          volume.restrict (Set.Ioo 0 tutteRadius) {u : ℝ | tutteWeight M u < 0} = 0 := by
        rw [← hcompl]; exact ae_iff.mp hae_nonneg
      rwa [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hae_zero
    exact hpos_meas.ne' hzero_meas
  · rw [tutteWeight_eq_zero_of_not_mem_Ioo hx]

/-- **Positivity of the weight function $W_0(x)$ for $M = 0$**
(Eqs. `\label{26/06-2}`--`\label{26/06-3}`):
$W_0(x) \ge 0$ for all $x \in \mathbb{R}$, proved via the fourfold Beta-kernel Mellin convolution
factorization
$$\frac{\Gamma(s - \tfrac{1}{4})}{\Gamma(s)}
  \frac{\Gamma(s - \tfrac{1}{2})}{\Gamma(s + \tfrac{1}{3})}
  \frac{\Gamma(s)}{\Gamma(s + \tfrac{2}{3})}
  \frac{\Gamma(s + \tfrac{1}{4})}{\Gamma(s + 1)}.$$ -/
theorem tutteWeight_zero_nonneg (x : ℝ) : 0 ≤ tutteWeight 0 x := by
  refine tutteWeight_nonneg_of_real_mellin_kernel
    (fourfoldBetaConv (-1 / 4) 0 (-1 / 2) (1 / 3) 0 (2 / 3) (1 / 4) 1) _
    (by norm_num)
    (fourfoldBetaConv_ofReal_nonneg
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun s hs ↦ hasMellin_fourfoldBetaConv
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith)) ?_ x
  intro t
  set s : ℂ := ((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  push_cast
  have h1 : s + (-1 : ℂ) / 4 = s - 1 / 4 := by ring
  have h2 : s + (-1 : ℂ) / 2 = s - 1 / 2 := by ring
  have h3 : s + 0 = s := by ring
  have hm1 : s - 1 / 2 + 0 / 2 = s - 1 / 2 := by ring
  have hm2 : s - 1 / 4 + 0 / 2 = s - 1 / 4 := by ring
  have hm3 : s + 0 / 2 = s := by ring
  have hm4 : s + 1 / 4 + 0 / 2 = s + 1 / 4 := by ring
  have hd1 : s + 1 / 3 + 2 * 0 / 3 = s + 1 / 3 := by ring
  have hd2 : s + 2 / 3 + 2 * 0 / 3 = s + 2 / 3 := by ring
  have hd3 : s + 1 + 2 * 0 / 3 = s + 1 := by ring
  rw [h1, h2, h3, hm1, hm2, hm3, hm4, hd1, hd2, hd3]
  ring

/-- **Positivity of the weight function $W_1(x)$ for $M = 1$**
(Eqs. `\label{26/06-4}`--`\label{26/06-5}`):
$W_1(x) \ge 0$ for all $x \in \mathbb{R}$, proved via the threefold Beta-kernel Mellin convolution
factorization
$$\frac{\Gamma(s + \tfrac{1}{4})}{\Gamma(s + 1)}
  \frac{\Gamma(s + \tfrac{1}{2})}{\Gamma(s + \tfrac{4}{3})}
  \frac{\Gamma(s + \tfrac{3}{4})}{\Gamma(s + \tfrac{5}{3})}$$
after cancelling the common $\Gamma(s)$ factor. -/
theorem tutteWeight_one_nonneg (x : ℝ) : 0 ≤ tutteWeight 1 x := by
  refine tutteWeight_nonneg_of_real_mellin_kernel
    (threefoldBetaConv (1 / 4) 1 (1 / 2) (4 / 3) (3 / 4) (5 / 3)) _
    (by norm_num)
    (threefoldBetaConv_ofReal_nonneg (by norm_num) (by norm_num) (by norm_num))
    (fun s hs ↦ hasMellin_threefoldBetaConv (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)) ?_ x
  intro t
  set s : ℂ := ((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  push_cast
  have hm1 : s - 1 / 2 + 1 / 2 = s := by ring
  have hm2 : s - 1 / 4 + 1 / 2 = s + 1 / 4 := by ring
  have hm4 : s + 1 / 4 + 1 / 2 = s + 3 / 4 := by ring
  have hd1 : s + 1 / 3 + 2 * 1 / 3 = s + 1 := by ring
  have hd2 : s + 2 / 3 + 2 * 1 / 3 = s + 4 / 3 := by ring
  have hd3 : s + 1 + 2 * 1 / 3 = s + 5 / 3 := by ring
  rw [hm1, hm2, hm4, hd1, hd2, hd3]
  have hs_ne : Complex.Gamma s ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp [s]
  calc Complex.Gamma (s + 1 / 4) / Complex.Gamma (s + 1) *
        (Complex.Gamma (s + 1 / 2) / Complex.Gamma (s + 4 / 3)) *
        (Complex.Gamma (s + 3 / 4) / Complex.Gamma (s + 5 / 3))
      = (Complex.Gamma s / Complex.Gamma s) *
        (Complex.Gamma (s + 1 / 4) / Complex.Gamma (s + 1) *
          (Complex.Gamma (s + 1 / 2) / Complex.Gamma (s + 4 / 3)) *
          (Complex.Gamma (s + 3 / 4) / Complex.Gamma (s + 5 / 3))) := by
        rw [div_self hs_ne, one_mul]
    _ = Complex.Gamma s * Complex.Gamma (s + 1 / 4) *
          Complex.Gamma (s + 1 / 2) * Complex.Gamma (s + 3 / 4) /
        (Complex.Gamma (s + 1) * Complex.Gamma (s + 4 / 3) *
          Complex.Gamma (s + 5 / 3) * Complex.Gamma s) := by ring

/-- **Sign-indefiniteness of $W_M(x)$ for every $M \ge 2$**
(Eqs. `\label{26/06-6}`--`\label{26/06-7}`, line 248):
for all $M \ge 2$, $W_M$ cannot be nonnegative on $(0, R)$.
Indeed, $\frac{1}{2} - \frac{M}{2} < 0$, so $s = 0$ lies inside the Mellin convergence strip and
$\int_0^R x^{-1} W_M(x)\,dx = \tilde{A}(M, 0) = 0$ (via the pole of $\Gamma(s)$ at $s = 0$),
whereas $W_M \ge 0$ on $(0, R)$ would imply
$\int_0^R x^{-1} W_M(x)\,dx \ge R^{-1} \int_0^R W_M(x)\,dx = R^{-1} A(M, 0) > 0$. -/
theorem not_forall_nonneg_tutteWeight_of_two_le {M : ℕ} (hM : 2 ≤ M) :
    ¬ ∀ x : ℝ, x ∈ Set.Ioo 0 tutteRadius → 0 ≤ tutteWeight M x := by
  intro hnonneg
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hs0 : (1 : ℝ) / 2 - (M : ℝ) / 2 < (0 : ℂ).re := by simp; linarith
  have hm0 := hasMellin_tutteWeight M hs0
  have hval0 : mellin (fun x : ℝ ↦ (tutteWeight M x : ℂ)) 0 = 0 := by
    rw [mellin_tutteWeight_eq M hs0]
    simp [Complex.Gamma_zero]
  have hint_inv_zero : (∫ x : ℝ in Set.Ioo 0 tutteRadius, x⁻¹ * tutteWeight M x) = 0 := by
    have hcongr :
        (∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ ((0 : ℂ) - 1) • (tutteWeight M x : ℂ)) =
        ∫ x : ℝ in Set.Ioi 0, RCLike.ofReal (x⁻¹ * tutteWeight M x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv, smul_eq_mul, ← Complex.ofReal_mul]
      rfl
    have hre_zero : (∫ x : ℝ in Set.Ioi 0, x⁻¹ * tutteWeight M x) = 0 := by
      have h := congrArg Complex.re hval0
      unfold mellin at h
      change (∫ x : ℝ in Set.Ioi 0,
        (x : ℂ) ^ ((0 : ℂ) - 1) • (tutteWeight M x : ℂ)).re = (0 : ℂ).re at h
      rw [hcongr, integral_ofReal] at h
      simp only [Complex.zero_re] at h
      exact h
    have hint_eq :
        (∫ x : ℝ in Set.Ioo 0 tutteRadius, x⁻¹ * tutteWeight M x) =
        ∫ x : ℝ in Set.Ioi 0, x⁻¹ * tutteWeight M x :=
      setIntegral_Ioo_eq_setIntegral_Ioi fun x hx ↦ by
        rw [tutteWeight_eq_zero_of_not_mem_Ioo hx.2, mul_zero]
    rw [hint_eq, hre_zero]
  have hint_inv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹ * tutteWeight M x) (Set.Ioo 0 tutteRadius) := by
    have hre := Complex.reCLM.integrable_comp hm0.1
    have hioi : IntegrableOn (fun x : ℝ ↦ x⁻¹ * tutteWeight M x) (Set.Ioi 0) := by
      refine hre.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv, smul_eq_mul, ← Complex.ofReal_mul,
        Complex.reCLM_apply, Complex.ofReal_re]
    exact hioi.mono_set fun _ hx ↦ hx.1
  have hint_R_int :
      IntegrableOn (fun x : ℝ ↦ tutteRadius⁻¹ * tutteWeight M x) (Set.Ioo 0 tutteRadius) := by
    have h0 : IntegrableOn
        (fun x : ℝ ↦ tutteRadius⁻¹ * (x ^ 0 * tutteWeight M x)) (Set.Ioo 0 tutteRadius) :=
      (integrableOn_pow_mul_tutteWeight M 0).const_mul tutteRadius⁻¹
    simpa only [pow_zero, one_mul] using h0
  have hle :
      (∫ x : ℝ in Set.Ioo 0 tutteRadius, tutteRadius⁻¹ * tutteWeight M x) ≤
      ∫ x : ℝ in Set.Ioo 0 tutteRadius, x⁻¹ * tutteWeight M x := by
    refine setIntegral_mono_on hint_R_int hint_inv_int measurableSet_Ioo fun x hx ↦ ?_
    have hinv_le : tutteRadius⁻¹ ≤ x⁻¹ := (inv_le_inv₀ tutteRadius_pos hx.1).mpr hx.2.le
    exact mul_le_mul_of_nonneg_right hinv_le (hnonneg x hx)
  have hpos_lhs :
      0 < ∫ x : ℝ in Set.Ioo 0 tutteRadius, tutteRadius⁻¹ * tutteWeight M x := by
    rw [integral_const_mul]
    have hm0_real := integral_pow_mul_tutteWeight_eq_brownTutte M 0
    simp only [pow_zero, one_mul] at hm0_real
    rw [hm0_real]
    exact mul_pos (inv_pos.mpr tutteRadius_pos) (by exact_mod_cast brownTutte_pos M 0)
  linarith

/-- **Strict sign change of $W_M(x)$ on $(0, R)$ for every $M \ge 2$**
(Eqs. `\label{26/06-6}`--`\label{26/06-7}`, Fig. 2 caption):
for every $M \ge 2$, $W_M(x)$ takes both strictly positive and strictly negative values on
$(0, R)$. -/
theorem exists_pos_and_neg_tutteWeight_of_two_le {M : ℕ} (hM : 2 ≤ M) :
    (∃ x ∈ Set.Ioo 0 tutteRadius, 0 < tutteWeight M x) ∧
      (∃ x ∈ Set.Ioo 0 tutteRadius, tutteWeight M x < 0) := by
  refine ⟨?_, ?_⟩
  · by_contra hnonpos
    push Not at hnonpos
    have hint_le : (∫ x : ℝ in Set.Ioo 0 tutteRadius, tutteWeight M x) ≤ 0 :=
      setIntegral_nonpos measurableSet_Ioo fun x hx ↦ hnonpos x hx
    have hm0 := integral_pow_mul_tutteWeight_eq_brownTutte M 0
    simp only [pow_zero, one_mul] at hm0
    have hpos : (0 : ℝ) < (brownTutte M 0 : ℝ) := by exact_mod_cast brownTutte_pos M 0
    linarith
  · have hneg := not_forall_nonneg_tutteWeight_of_two_le hM
    push Not at hneg
    exact hneg

/-! ### 5. Endpoint Vanishing at $x \to 0^+$ ($M \ge 1$) and $x \to R^-$ ($M \ge 0$) -/

private lemma tendsto_tutteWeight_nhdsRight_zero_of_mellinInv
    (M : ℕ) {c : ℝ} (hc_neg : c < 0) (psi : ℂ → ℂ)
    (hrep : ∀ x ∈ Set.Ioo 0 tutteRadius,
      (tutteWeight M x : ℂ) = ((weightConst M : ℝ) : ℂ) * mellinInv c psi (x / tutteRadius)) :
    Tendsto (tutteWeight M) (𝓝[>] 0) (𝓝 0) := by
  set I : ℝ := ∫ t : ℝ, ‖psi ((c : ℂ) + (t : ℂ) * Complex.I)‖
  set C : ℝ := weightConst M * ((2 * Real.pi)⁻¹ * I / tutteRadius ^ (-c))
  have hR_pos : 0 < tutteRadius := tutteRadius_pos
  have hbound : ∀ x ∈ Set.Ioo 0 tutteRadius, ‖tutteWeight M x‖ ≤ C * x ^ (-c) := by
    intro x hx
    have hu : 0 < x / tutteRadius := div_pos hx.1 hR_pos
    have hnorm_eq : ‖tutteWeight M x‖ = ‖(tutteWeight M x : ℂ)‖ := by
      rw [Complex.norm_real]
    rw [hnorm_eq, hrep x hx, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (weightConst_pos M).le]
    have hinv := norm_mellinInv_le c psi hu
    have hrpow : (x / tutteRadius) ^ (-c) = x ^ (-c) / tutteRadius ^ (-c) :=
      Real.div_rpow hx.1.le hR_pos.le (-c)
    calc weightConst M * ‖mellinInv c psi (x / tutteRadius)‖
        ≤ weightConst M * ((2 * Real.pi)⁻¹ * (x / tutteRadius) ^ (-c) * I) :=
          mul_le_mul_of_nonneg_left hinv (weightConst_pos M).le
      _ = C * x ^ (-c) := by
          dsimp only [C]
          rw [hrpow]
          ring
  have hmem : Set.Ioo (0 : ℝ) tutteRadius ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hR_pos))
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-c)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ C * x ^ (-c)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (-c) (Or.inr (by linarith)))
    have hval : C * (0 : ℝ) ^ (-c) = 0 := by
      rw [Real.zero_rpow (by linarith), mul_zero]
    simpa only [hval] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) hcont.tendsto
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_of_mem hmem hbound) hlim)

private lemma tendsto_tutteWeight_nhdsRight_zero_of_two_le {M : ℕ} (hM : 2 ≤ M) :
    Tendsto (tutteWeight M) (𝓝[>] 0) (𝓝 0) := by
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hc : (1 : ℝ) / 2 - (M : ℝ) / 2 < -(1 : ℝ) / 4 := by linarith
  refine tendsto_tutteWeight_nhdsRight_zero_of_mellinInv M (c := -(1 : ℝ) / 4) (by norm_num)
    (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) fun x hx ↦ ?_
  rw [tutteWeight_eq_holomorphicMellinInv M hc hx,
    holomorphicMellinInv_ofReal_eq_mellinInv _ _ (div_pos hx.1 tutteRadius_pos)]

private noncomputable def tutteOneReducedKernel (s : ℂ) : ℂ :=
  (Complex.Gamma (s + 1 / 4) * Complex.Gamma (s + 1 / 2) * Complex.Gamma (s + 3 / 4)) /
    (Complex.Gamma (s + 1) * Complex.Gamma (s + 4 / 3) * Complex.Gamma (s + 5 / 3))

private lemma meijerGKernel_tutte_one_eq_reduced {s : ℂ} (hs : -(1 : ℝ) / 4 < s.re) (hs0 : s ≠ 0) :
    Complex.meijerGKernel 4 0 (tutteUpperParam 1) (tutteLowerParam 1) s =
      tutteOneReducedKernel s := by
  have hgam_s_ne : Complex.Gamma s ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.cast_zero, neg_zero] at hm; exact hs0 hm
    · have hre := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at hre
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith
  rw [meijerGKernel_four_zero, Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [tutteLowerParam_def, tutteUpperParam_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Nat.cast_one]
  have hl0 : ((1 : ℂ) - 1) / 2 + s = s := by ring
  have hl1 : (2 * (1 : ℂ) - 1) / 4 + s = s + 1 / 4 := by ring
  have hl2 : (1 : ℂ) / 2 + s = s + 1 / 2 := by ring
  have hl3 : (2 * (1 : ℂ) + 1) / 4 + s = s + 3 / 4 := by ring
  have hu0 : (0 : ℂ) + s = s := by ring
  have hu1 : (2 * (1 : ℂ) + 1) / 3 + s = s + 1 := by ring
  have hu2 : (2 * (1 : ℂ) + 2) / 3 + s = s + 4 / 3 := by ring
  have hu3 : (2 * (1 : ℂ) + 3) / 3 + s = s + 5 / 3 := by ring
  rw [hl0, hl1, hl2, hl3, hu0, hu1, hu2, hu3, tutteOneReducedKernel]
  calc Complex.Gamma s * Complex.Gamma (s + 1 / 4) *
        Complex.Gamma (s + 1 / 2) * Complex.Gamma (s + 3 / 4) /
        (Complex.Gamma s * Complex.Gamma (s + 1) *
          Complex.Gamma (s + 4 / 3) * Complex.Gamma (s + 5 / 3))
      = (Complex.Gamma s *
          (Complex.Gamma (s + 1 / 4) * Complex.Gamma (s + 1 / 2) * Complex.Gamma (s + 3 / 4))) /
        (Complex.Gamma s *
          (Complex.Gamma (s + 1) * Complex.Gamma (s + 4 / 3) * Complex.Gamma (s + 5 / 3))) := by
        ring
    _ = (Complex.Gamma (s + 1 / 4) * Complex.Gamma (s + 1 / 2) * Complex.Gamma (s + 3 / 4)) /
          (Complex.Gamma (s + 1) * Complex.Gamma (s + 4 / 3) * Complex.Gamma (s + 5 / 3)) :=
        mul_div_mul_left _ _ hgam_s_ne

private lemma differentiableOn_tutteOneReducedKernel :
    DifferentiableOn ℂ tutteOneReducedKernel {s : ℂ | -(1 : ℝ) / 4 < s.re} := by
  have heq : tutteOneReducedKernel = fun w : ℂ ↦
      (Complex.Gamma (w + 1 / 4) * Complex.Gamma (w + 1 / 2) * Complex.Gamma (w + 3 / 4)) *
        ((Complex.Gamma (w + 1))⁻¹ * (Complex.Gamma (w + 4 / 3))⁻¹ *
          (Complex.Gamma (w + 5 / 3))⁻¹) := by
    ext w
    simp only [tutteOneReducedKernel, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq]
  intro s hs
  have hs_re : -(1 : ℝ) / 4 < s.re := hs
  have hgam_diff : ∀ c : ℝ, (1 : ℝ) / 4 ≤ c →
      DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + (c : ℂ))) s := by
    intro c hc
    refine (Complex.differentiableAt_Gamma _ ?_).comp s (differentiableAt_id.add_const (c : ℂ))
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [add_re, ofReal_re, neg_re, natCast_re] at hre
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 1 / 4)) s := by
    simpa using hgam_diff (1 / 4) (by norm_num)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 1 / 2)) s := by
    simpa using hgam_diff (1 / 2) (by norm_num)
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 3 / 4)) s := by
    simpa using hgam_diff (3 / 4) (by norm_num)
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (w + 1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const (1 : ℂ))).differentiableAt
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (w + 4 / 3))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const (4 / 3 : ℂ))).differentiableAt
  have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma (w + 5 / 3))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const (5 / 3 : ℂ))).differentiableAt
  exact (((h1.mul h2).mul h3).mul ((hd1.mul hd2).mul hd3)).differentiableWithinAt

private lemma exists_strip_rpow_bound_tutteOneReducedKernel (σ₁ σ₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖tutteOneReducedKernel ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (-(5 / 2 : ℝ)) := by
  have hratio : ∀ (a b : ℝ), ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
        ‖Complex.Gamma (((σ : ℂ) + (t : ℂ) * Complex.I) + (a : ℂ)) /
          Complex.Gamma (((σ : ℂ) + (t : ℂ) * Complex.I) + (b : ℂ))‖ ≤
          C₀ * |t| ^ (a - b) := by
    intro a b
    obtain ⟨_, u₁, _, hu₁, hb₁⟩ := Complex.exists_vertical_strip_Gamma_bounds (σ₁ + a) (σ₂ + a)
    obtain ⟨l₂, _, hl₂, _, hb₂⟩ := Complex.exists_vertical_strip_Gamma_bounds (σ₁ + b) (σ₂ + b)
    refine ⟨u₁ / l₂, div_pos hu₁ hl₂, fun σ hσ_mem t ht ↦ ?_⟩
    have htabs : 0 < |t| := by linarith
    have ha_eq : ((σ : ℂ) + (t : ℂ) * Complex.I) + (a : ℂ) =
        (((σ + a : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
    have hb_eq : ((σ : ℂ) + (t : ℂ) * Complex.I) + (b : ℂ) =
        (((σ + b : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
    rw [ha_eq, hb_eq, norm_div]
    have h1 := (hb₁ (σ + a) ⟨by linarith [hσ_mem.1], by linarith [hσ_mem.2]⟩ t ht).2
    have h2 := (hb₂ (σ + b) ⟨by linarith [hσ_mem.1], by linarith [hσ_mem.2]⟩ t ht).1
    have hexp_pos : 0 < Real.exp (-Real.pi * |t| / 2) := Real.exp_pos _
    have hrpow_pos : 0 < |t| ^ (σ + b - 1 / 2) := Real.rpow_pos_of_pos htabs _
    have hden_pos : 0 < l₂ * |t| ^ (σ + b - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := by
      positivity
    calc ‖Complex.Gamma ((((σ + a : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ /
          ‖Complex.Gamma ((((σ + b : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ (u₁ * |t| ^ (σ + a - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) /
            (l₂ * |t| ^ (σ + b - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) :=
          div_le_div₀ (by positivity) h1 hden_pos h2
      _ = (u₁ / l₂) * |t| ^ (a - b) := by
          have hrsub : |t| ^ (σ + a - 1 / 2) / |t| ^ (σ + b - 1 / 2) = |t| ^ (a - b) := by
            rw [← Real.rpow_sub htabs]; congr 1; ring
          calc (u₁ * |t| ^ (σ + a - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) /
                (l₂ * |t| ^ (σ + b - 1 / 2) * Real.exp (-Real.pi * |t| / 2))
              = (u₁ / l₂) * (|t| ^ (σ + a - 1 / 2) / |t| ^ (σ + b - 1 / 2)) *
                  (Real.exp (-Real.pi * |t| / 2) / Real.exp (-Real.pi * |t| / 2)) := by ring
            _ = (u₁ / l₂) * |t| ^ (a - b) := by
                rw [hrsub, div_self hexp_pos.ne', mul_one]
  obtain ⟨C₁, hC₁, h₁⟩ := hratio (1 / 4) 1
  obtain ⟨C₂, hC₂, h₂⟩ := hratio (1 / 2) (4 / 3)
  obtain ⟨C₃, hC₃, h₃⟩ := hratio (3 / 4) (5 / 3)
  refine ⟨C₁ * C₂ * C₃, by positivity, fun σ hσ_mem t ht ↦ ?_⟩
  have htabs : 0 < |t| := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hsplit : tutteOneReducedKernel s =
      (Complex.Gamma (s + ((1 / 4 : ℝ) : ℂ)) / Complex.Gamma (s + ((1 : ℝ) : ℂ))) *
        (Complex.Gamma (s + ((1 / 2 : ℝ) : ℂ)) / Complex.Gamma (s + ((4 / 3 : ℝ) : ℂ))) *
        (Complex.Gamma (s + ((3 / 4 : ℝ) : ℂ)) / Complex.Gamma (s + ((5 / 3 : ℝ) : ℂ))) := by
    simp only [tutteOneReducedKernel, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  rw [hsplit, norm_mul, norm_mul]
  have hb1 := h₁ σ hσ_mem t ht
  have hb2 := h₂ σ hσ_mem t ht
  have hb3 := h₃ σ hσ_mem t ht
  calc ‖Complex.Gamma (s + ((1 / 4 : ℝ) : ℂ)) / Complex.Gamma (s + ((1 : ℝ) : ℂ))‖ *
        ‖Complex.Gamma (s + ((1 / 2 : ℝ) : ℂ)) / Complex.Gamma (s + ((4 / 3 : ℝ) : ℂ))‖ *
        ‖Complex.Gamma (s + ((3 / 4 : ℝ) : ℂ)) / Complex.Gamma (s + ((5 / 3 : ℝ) : ℂ))‖
      ≤ (C₁ * |t| ^ ((1 : ℝ) / 4 - 1)) * (C₂ * |t| ^ ((1 : ℝ) / 2 - 4 / 3)) *
          (C₃ * |t| ^ ((3 : ℝ) / 4 - 5 / 3)) := by
        gcongr
    _ = (C₁ * C₂ * C₃) *
          (|t| ^ ((1 : ℝ) / 4 - 1) * |t| ^ ((1 : ℝ) / 2 - 4 / 3) *
            |t| ^ ((3 : ℝ) / 4 - 5 / 3)) := by ring
    _ = (C₁ * C₂ * C₃) * |t| ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_add htabs, ← Real.rpow_add htabs]
        congr 2; norm_num

private lemma verticalIntegrable_tutteOneReducedKernel {c : ℝ} (hc : -(1 : ℝ) / 4 < c) :
    Complex.VerticalIntegrable tutteOneReducedKernel c := by
  obtain ⟨C, _, hC⟩ := exists_strip_rpow_bound_tutteOneReducedKernel c c
  have hcont : Continuous (fun t : ℝ ↦ tutteOneReducedKernel ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    refine ContinuousOn.comp_continuous differentiableOn_tutteOneReducedKernel.continuousOn
      (by fun_prop) fun t ↦ ?_
    simpa using hc
  have htail : IntegrableOn (fun t : ℝ ↦ C * |t| ^ (-(5 / 2 : ℝ))) (Set.Iic (-1) ∪ Set.Ici 1) := by
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntegrableOn (fun t : ℝ ↦ C * t ^ (-(5 / 2 : ℝ))) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) zero_lt_one).const_mul C
      have h2 : IntegrableOn (fun t : ℝ ↦ C * (-t) ^ (-(5 / 2 : ℝ))) (Set.Iio (-1)) := by
        simpa [Function.comp] using h1.comp_neg
      exact (h2.congr_fun (fun t ht ↦ by rw [abs_of_neg (lt_trans ht (by norm_num))])
        measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
    · have h1 : IntegrableOn (fun t : ℝ ↦ C * t ^ (-(5 / 2 : ℝ))) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) zero_lt_one).const_mul C
      exact (h1.congr_fun (fun t ht ↦ by rw [abs_of_pos (lt_trans zero_lt_one ht)])
        measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm
  unfold Complex.VerticalIntegrable
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  refine hcont.integrableOn_Icc.union ?_
  have hsub : (Set.Icc (-1 : ℝ) 1)ᶜ ⊆ Set.Iic (-1) ∪ Set.Ici 1 := by
    intro t ht; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
    rcases ht with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr h2.le
  refine (htail.mono_set hsub).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
  have habs : 1 ≤ |t| := by
    rcases ht with h1 | h2
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl h2.le)
  exact hC c (Set.left_mem_Icc.mpr le_rfl) t habs

private lemma uniform_decay_tutteOneReducedKernel (σ₁ σ₂ : ℝ) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Set.Icc σ₁ σ₂,
      ‖tutteOneReducedKernel ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
  obtain ⟨C, hC_pos, hC⟩ := exists_strip_rpow_bound_tutteOneReducedKernel σ₁ σ₂
  intro ε hε
  refine ⟨max 1 ((C / ε) ^ (2 / 5 : ℝ) + 1), fun t ht σ hσ_mem ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have ht_pos : 0 < |t| := by linarith
  have hgt : (C / ε) ^ (2 / 5 : ℝ) < |t| := by
    linarith [(le_max_right (1 : ℝ) ((C / ε) ^ (2 / 5 : ℝ) + 1)).trans ht]
  have hpow_gt : C / ε < |t| ^ (5 / 2 : ℝ) := by
    calc C / ε = ((C / ε) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ < |t| ^ (5 / 2 : ℝ) := Real.rpow_lt_rpow (by positivity) hgt (by norm_num)
  have hinv_lt : |t| ^ (-(5 / 2 : ℝ)) ≤ ε / C := by
    rw [Real.rpow_neg ht_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos ht_pos _) (div_pos hε hC_pos),
      inv_div]
    exact hpow_gt.le
  calc ‖tutteOneReducedKernel ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ C * |t| ^ (-(5 / 2 : ℝ)) := hC σ hσ_mem t ht1
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hinv_lt hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma tendsto_tutteWeight_one_nhdsRight_zero :
    Tendsto (tutteWeight 1) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_tutteWeight_nhdsRight_zero_of_mellinInv 1 (c := -(1 : ℝ) / 8) (by norm_num)
    tutteOneReducedKernel fun x hx ↦ ?_
  have hu : 0 < x / tutteRadius := div_pos hx.1 tutteRadius_pos
  rw [tutteWeight_eq_holomorphicMellinInv 1 (c := 1 / 2) (by norm_num) hx,
    holomorphicMellinInv_ofReal_eq_mellinInv _ _ hu]
  have hline :
      mellinInv (1 / 2)
          (Complex.meijerGKernel 4 0 (tutteUpperParam 1) (tutteLowerParam 1))
          (x / tutteRadius) =
        mellinInv (1 / 2) tutteOneReducedKernel (x / tutteRadius) := by
    unfold mellinInv
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hs_ne : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    dsimp only
    rw [meijerGKernel_tutte_one_eq_reduced (by simp; norm_num) hs_ne]
  rw [hline, mellinInv_eq_of_differentiableOn_strip (a := -(1 : ℝ) / 4) (b := 1)
    (c₁ := 1 / 2) (c₂ := -(1 : ℝ) / 8)
    (by constructor <;> norm_num) (by constructor <;> norm_num) hu
    (differentiableOn_tutteOneReducedKernel.mono fun s hs ↦ hs.1)
    (verticalIntegrable_tutteOneReducedKernel (by norm_num))
    (verticalIntegrable_tutteOneReducedKernel (by norm_num))
    (uniform_decay_tutteOneReducedKernel _ _)]

/-- **Right-hand endpoint vanishing of $W_M(x)$ at $x = 0$ for every $M \ge 1$**
(Fig. 1 caption line 282, Fig. 2 caption line 289):
$$\lim_{x \to 0^+} W_M(x) = 0$$
for all $M \ge 1$. -/
theorem tendsto_tutteWeight_nhdsRight_zero {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (tutteWeight M) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · exact tendsto_tutteWeight_one_nhdsRight_zero
  · exact tendsto_tutteWeight_nhdsRight_zero_of_two_le hM2

/-- **Right-hand endpoint vanishing of $\tilde{W}_M(x)$ at $x = 0$ for every $M \ge 1$**
(Fig. 1 caption line 282, Fig. 2 caption line 289):
$$\lim_{x \to 0^+} \tilde{W}_M(x) = 0$$
for all $M \ge 1$. -/
theorem tendsto_tutteNormWeight_nhdsRight_zero {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (tutteNormWeight M) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ tutteWeight M x / (brownTutte M 0 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_tutteWeight_nhdsRight_zero hM).div_const (brownTutte M 0 : ℝ)
  refine h.congr' (Eventually.of_forall fun x ↦ ?_)
  rw [tutteNormWeight_def]

private lemma continuousAt_meijerG_tutte_one (M : ℕ) :
    ContinuousAt (Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M)) 1 := by
  set σ₀ : ℝ := Real.meijerGAbscissa 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M)
  have hσ₀ : σ₀ = (3 : ℝ) / 2 - (M : ℝ) / 2 := meijerGAbscissa_tutte M
  have hlow_re : ∀ j : Fin 4, 1 ≤ (tutteLowerParam M j).re + σ₀ := by
    intro j
    have h1 : ((M : ℝ) - 1) / 2 ≤ (tutteLowerParam M j).re := by
      fin_cases j <;> simp [tutteLowerParam_def] <;> linarith
    linarith
  have hlow_im : ∀ j : Fin 4, (tutteLowerParam M j).im = 0 := by
    intro j; fin_cases j <;> simp [tutteLowerParam_def]
  have hup_im : ∀ j : Fin 4, (tutteUpperParam M j).im = 0 := by
    intro j; fin_cases j <;> simp [tutteUpperParam_def]
  have hsum_re :
      (∑ j : Fin 4, ((tutteLowerParam M j).re - (tutteUpperParam M j).re)) = -(5 / 2 : ℝ) := by
    rw [Fin.sum_univ_four]
    simp only [tutteLowerParam_def, tutteUpperParam_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Complex.zero_re, Complex.div_ofNat_re, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im,
      mul_zero, sub_zero, Complex.one_re]
    ring
  have hcont_ker : Continuous
      (fun t : ℝ ↦ Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) := by
    have heq :
        (fun t : ℝ ↦ Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          (∏ j : Fin 4, Complex.Gamma (tutteLowerParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I))) *
            (∏ j : Fin 4,
              (Complex.Gamma (tutteUpperParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I)))⁻¹) := by
      ext t; rw [meijerGKernel_four_zero, div_eq_mul_inv, Finset.prod_inv_distrib]
    rw [heq]
    refine Continuous.mul ?_ ?_
    · simp only [Fin.prod_univ_four]
      have hterm : ∀ j : Fin 4, Continuous
          (fun t : ℝ ↦
            Complex.Gamma (tutteLowerParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I))) := by
        intro j
        refine continuous_iff_continuousAt.mpr fun t ↦
          (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
        have hre := congrArg Complex.re hm
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_re,
          Complex.natCast_re] at hre
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith [hlow_re j]
      exact (((hterm 0).mul (hterm 1)).mul (hterm 2)).mul (hterm 3)
    · simp only [Fin.prod_univ_four]
      have hterm : ∀ j : Fin 4, Continuous
          (fun t : ℝ ↦
            (Complex.Gamma (tutteUpperParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I)))⁻¹) := by
        intro j
        exact Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
      exact (((hterm 0).mul (hterm 1)).mul (hterm 2)).mul (hterm 3)
  have hbound_j : ∀ j : Fin 4, ∃ Cj : ℝ, 0 < Cj ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma (tutteLowerParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) /
        Complex.Gamma (tutteUpperParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        Cj * |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re) := by
    intro j
    obtain ⟨_, u₁, _, hu₁, hb₁⟩ := Complex.exists_vertical_strip_Gamma_bounds
      ((tutteLowerParam M j).re + σ₀) ((tutteLowerParam M j).re + σ₀)
    obtain ⟨l₂, _, hl₂, _, hb₂⟩ := Complex.exists_vertical_strip_Gamma_bounds
      ((tutteUpperParam M j).re + σ₀) ((tutteUpperParam M j).re + σ₀)
    refine ⟨u₁ / l₂, div_pos hu₁ hl₂, fun t ht ↦ ?_⟩
    have htabs : 0 < |t| := by linarith
    have hlow_c : tutteLowerParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I) =
        (((tutteLowerParam M j).re + σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hlow_im j]
    have hup_c : tutteUpperParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I) =
        (((tutteUpperParam M j).re + σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hup_im j]
    rw [hlow_c, hup_c, norm_div]
    have h1 := (hb₁ ((tutteLowerParam M j).re + σ₀) (Set.left_mem_Icc.mpr le_rfl) t ht).2
    have h2 := (hb₂ ((tutteUpperParam M j).re + σ₀) (Set.left_mem_Icc.mpr le_rfl) t ht).1
    have hexp_pos : 0 < Real.exp (-Real.pi * |t| / 2) := Real.exp_pos _
    have hrpow_pos : 0 < |t| ^ ((tutteUpperParam M j).re + σ₀ - 1 / 2) :=
      Real.rpow_pos_of_pos htabs _
    have hden_pos : 0 < l₂ * |t| ^ ((tutteUpperParam M j).re + σ₀ - 1 / 2) *
        Real.exp (-Real.pi * |t| / 2) := by positivity
    calc ‖Complex.Gamma ((((tutteLowerParam M j).re + σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
          ‖Complex.Gamma ((((tutteUpperParam M j).re + σ₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (u₁ * |t| ^ ((tutteLowerParam M j).re + σ₀ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) /
            (l₂ * |t| ^ ((tutteUpperParam M j).re + σ₀ - 1 / 2) *
              Real.exp (-Real.pi * |t| / 2)) :=
          div_le_div₀ (by positivity) h1 hden_pos h2
      _ = (u₁ / l₂) * |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re) := by
          have hrsub : |t| ^ ((tutteLowerParam M j).re + σ₀ - 1 / 2) /
              |t| ^ ((tutteUpperParam M j).re + σ₀ - 1 / 2) =
              |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re) := by
            rw [← Real.rpow_sub htabs]; congr 1; ring
          calc (u₁ * |t| ^ ((tutteLowerParam M j).re + σ₀ - 1 / 2) *
                Real.exp (-Real.pi * |t| / 2)) /
                (l₂ * |t| ^ ((tutteUpperParam M j).re + σ₀ - 1 / 2) *
                  Real.exp (-Real.pi * |t| / 2))
              = (u₁ / l₂) * (|t| ^ ((tutteLowerParam M j).re + σ₀ - 1 / 2) /
                  |t| ^ ((tutteUpperParam M j).re + σ₀ - 1 / 2)) *
                  (Real.exp (-Real.pi * |t| / 2) / Real.exp (-Real.pi * |t| / 2)) := by ring
            _ = (u₁ / l₂) * |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re) := by
                rw [hrsub, div_self hexp_pos.ne', mul_one]
  choose Cj hCj_pos hCj using hbound_j
  set C : ℝ := ∏ j : Fin 4, Cj j
  have hbound : ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (-(5 / 2 : ℝ)) := by
    intro t ht
    have htabs : 0 < |t| := by linarith
    rw [meijerGKernel_four_zero, ← Finset.prod_div_distrib, norm_prod]
    calc ∏ j : Fin 4, ‖Complex.Gamma (tutteLowerParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) /
          Complex.Gamma (tutteUpperParam M j + ((σ₀ : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∏ j : Fin 4, (Cj j * |t| ^ ((tutteLowerParam M j).re - (tutteUpperParam M j).re)) := by
          simp only [Fin.prod_univ_four]
          have h0 := hCj 0 t ht
          have h1 := hCj 1 t ht
          have h2 := hCj 2 t ht
          have h3 := hCj 3 t ht
          have hp0 := hCj_pos 0
          have hp1 := hCj_pos 1
          have hp2 := hCj_pos 2
          gcongr
      _ = C * |t| ^ (∑ j : Fin 4, ((tutteLowerParam M j).re - (tutteUpperParam M j).re)) := by
          rw [Finset.prod_mul_distrib]
          congr 1
          simp only [Fin.prod_univ_four, Fin.sum_univ_four, ← Real.rpow_add htabs]
      _ = C * |t| ^ (-(5 / 2 : ℝ)) := by rw [hsum_re]
  have hvint : Complex.VerticalIntegrable
      (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) σ₀ := by
    have htail : IntegrableOn (fun t : ℝ ↦ C * |t| ^ (-(5 / 2 : ℝ))) (Set.Iic (-1) ∪ Set.Ici 1)
      := by
      refine IntegrableOn.union ?_ ?_
      · have h1 : IntegrableOn (fun t : ℝ ↦ C * t ^ (-(5 / 2 : ℝ))) (Set.Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) zero_lt_one).const_mul C
        have h2 : IntegrableOn (fun t : ℝ ↦ C * (-t) ^ (-(5 / 2 : ℝ))) (Set.Iio (-1)) := by
          simpa [Function.comp] using h1.comp_neg
        exact (h2.congr_fun (fun t ht ↦ by rw [abs_of_neg (lt_trans ht (by norm_num))])
          measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
      · have h1 : IntegrableOn (fun t : ℝ ↦ C * t ^ (-(5 / 2 : ℝ))) (Set.Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) zero_lt_one).const_mul C
        exact (h1.congr_fun (fun t ht ↦ by rw [abs_of_pos (lt_trans zero_lt_one ht)])
          measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm
    unfold Complex.VerticalIntegrable
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
    refine hcont_ker.integrableOn_Icc.union ?_
    have hsub : (Set.Icc (-1 : ℝ) 1)ᶜ ⊆ Set.Iic (-1) ∪ Set.Ici 1 := by
      intro t ht; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with h1 | h2
      · exact Or.inl h1.le
      · exact Or.inr h2.le
    refine (htail.mono_set hsub).mono' hcont_ker.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
    have habs : 1 ≤ |t| := by
      rcases ht with h1 | h2
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl h2.le)
    exact hbound t habs
  have hre : ContinuousAt
      (fun u : ℝ ↦
        (mellinInv σ₀
          (Complex.meijerGKernel 4 0 (tutteUpperParam M) (tutteLowerParam M)) u).re) 1 :=
    Complex.continuous_re.continuousAt.comp (continuousAt_mellinInv hvint zero_lt_one)
  refine hre.congr ?_
  filter_upwards [Ioi_mem_nhds zero_lt_one] with u hu
  rw [Real.meijerG_of_pos hu (meijerGSeparated_tutte M)]
  rfl

private lemma meijerG_tutte_one_eq_zero (M : ℕ) :
    Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) 1 = 0 := by
  have htend1 : Tendsto
      (Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M)) (𝓝[>] 1)
      (𝓝 (Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) 1)) :=
    (continuousAt_meijerG_tutte_one M).continuousWithinAt
  have htend0 : Tendsto
      (Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M)) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun u hu ↦
        (meijerG_tutte_eq_zero_of_one_lt M hu).symm)
  exact tendsto_nhds_unique htend1 htend0

/-- **Left-hand endpoint vanishing of $W_M(x)$ at $x = R$ for every $M \in \mathbb{N}$**
(Abstract line 70: "vanishing on the extremities of the support"):
$$\lim_{x \to R^-} W_M(x) = 0.$$ -/
theorem tendsto_tutteWeight_nhdsLeft_radius (M : ℕ) :
    Tendsto (tutteWeight M) (𝓝[<] tutteRadius) (𝓝 0) := by
  have hcont_div : ContinuousAt (fun x : ℝ ↦ x / tutteRadius) tutteRadius :=
    (continuous_id.div_const tutteRadius).continuousAt
  have hdiv_one : tutteRadius / tutteRadius = 1 := div_self tutteRadius_ne_zero
  have hcomp : Tendsto
      (fun x : ℝ ↦
        weightConst M *
          Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) (x / tutteRadius))
      (𝓝 tutteRadius) (𝓝 0) := by
    have hcont_meijer : ContinuousAt
        (fun x : ℝ ↦
          Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) (x / tutteRadius))
        tutteRadius := by
      have hc : ContinuousAt
          (Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M))
          ((fun x : ℝ ↦ x / tutteRadius) tutteRadius) := by
        dsimp only
        rw [hdiv_one]
        exact continuousAt_meijerG_tutte_one M
      exact ContinuousAt.comp (f := fun x : ℝ ↦ x / tutteRadius) hc hcont_div
    have ht := hcont_meijer.tendsto.const_mul (weightConst M)
    rw [hdiv_one, meijerG_tutte_one_eq_zero M, mul_zero] at ht
    exact ht
  refine (tendsto_nhdsWithin_of_tendsto_nhds hcomp).congr' ?_
  exact eventuallyEq_of_mem (Ioo_mem_nhdsLT tutteRadius_pos) fun x hx ↦
    (tutteWeight_eq_of_mem_Ioo hx).symm

/-- **Left-hand endpoint vanishing of $\tilde{W}_M(x)$ at $x = R$ for every $M \in \mathbb{N}$**
(Abstract line 70: "vanishing on the extremities of the support"):
$$\lim_{x \to R^-} \tilde{W}_M(x) = 0.$$ -/
theorem tendsto_tutteNormWeight_nhdsLeft_radius (M : ℕ) :
    Tendsto (tutteNormWeight M) (𝓝[<] tutteRadius) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ tutteWeight M x / (brownTutte M 0 : ℝ))
      (𝓝[<] tutteRadius) (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_tutteWeight_nhdsLeft_radius M).div_const (brownTutte M 0 : ℝ)
  refine h.congr' (Eventually.of_forall fun x ↦ ?_)
  rw [tutteNormWeight_def]

end Papers.arxiv_2209_06574
