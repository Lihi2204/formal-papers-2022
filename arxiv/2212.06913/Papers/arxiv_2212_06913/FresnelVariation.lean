module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manfred Marvin Marchione and Enzo Orsingher, "Pseudoprocesses related to higher-order equations
of vibrations of rods", arXiv:2212.06913 (v1), https://arxiv.org/abs/2212.06913. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_06913.FresnelCauchyProblem

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Fresnel Scaling, Infinite Total Variation, and Asymmetric Spatial Pairing

Formalizes the classical fourth-order Fresnel density identities, the higher-order rod operator
symbol factorization, the non-integrability and infinite total variation of the Fresnel cylinder
premeasure on $\mathcal{F}$, and the asymmetric spatial Abel pairing limit from Marchione and
Orsingher (`arXiv:2212.06913v1`).

## Main declarations

- `Papers.arxiv_2212_06913.fresnelImaginaryBrownianIdentity`,
  `Papers.arxiv_2212_06913.symmetricFractionalAiryKernel_two_half_eq`,
  `Papers.arxiv_2212_06913.rodOperatorSymbol_factorization`: classical fourth-order Fresnel
  kernel scaling, complex Gaussian identity (Section 1 Eq. (3)), and higher-order rod symbol
  factorization (Section 1 Eq. (6) and Section 2 Eq. (15)).
- `Papers.arxiv_2212_06913.not_integrable_symmetricFractionalAiryKernel_two`,
  `Papers.arxiv_2212_06913.fresnelCylinderBoxIntegral_two_unbounded_variation`: non-integrability
  of $u_4(\cdot, t)$ and unbounded total variation on the cylinder algebra $\mathcal{F}$
  (Section 1 line 89, citing Krylov).
- `Papers.arxiv_2212_06913.tendsto_integral_abelAsymmetricFresnelKernel_mul`: spatial Abel
  pairing limit for the asymmetric kernel $u_{2\alpha, p}^{(\varepsilon)}$.

## Source correspondence

* `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`,
  compiled text before `\end{document}`):
  - Section 1, Eq. (2)–(3) and Section 2,
    Eq. (23): `fresnelImaginaryBrownianIdentity`,
    `symmetricFractionalAiryKernel_two_half_eq`.
  - Section 1, Eq. (6) and Section 2, Eq. (15):
    `rodOperatorSymbol_factorization`.
  - Section 1, line 89 (infinite total variation on $\mathcal{F}$):
    `not_integrable_symmetricFractionalAiryKernel_two`,
    `fresnelCylinderBoxIntegral_two_unbounded_variation`.
-/

open MeasureTheory Set Filter
open scoped Topology FourierTransform SchwartzMap

namespace Papers.arxiv_2212_06913

public section

/-! ### 1. Classical Fresnel Scaling and Higher-Order Rod Symbol Factorization -/

/-- Imaginary-time Brownian motion representation of the classical fourth-order Fresnel density
for $x \in \mathbb{R}$ and $t > 0$:
$$\frac{1}{2}\left[\frac{e^{-\frac{x^2}{2\mathrm{i}t} - \mathrm{i}\frac{\pi}{4}}}{\sqrt{2\pi t}} +
  \frac{e^{\frac{x^2}{2\mathrm{i}t} + \mathrm{i}\frac{\pi}{4}}}{\sqrt{2\pi t}}\right] =
  \frac{1}{\sqrt{2\pi t}} \cos\!\left(\frac{x^2}{2t} - \frac{\pi}{4}\right).$$ -/
theorem fresnelImaginaryBrownianIdentity (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (1 / 2 : ℂ) *
      (Complex.exp (-((x : ℂ) ^ 2 / (2 * Complex.I * (t : ℂ))) -
          Complex.I * ((Real.pi : ℂ) / 4)) /
        ((Real.sqrt (2 * Real.pi * t) : ℝ) : ℂ) +
       Complex.exp ((x : ℂ) ^ 2 / (2 * Complex.I * (t : ℂ)) +
          Complex.I * ((Real.pi : ℂ) / 4)) /
        ((Real.sqrt (2 * Real.pi * t) : ℝ) : ℂ)) =
      (((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.cos (x ^ 2 / (2 * t) - Real.pi / 4) : ℝ) : ℂ) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have harg1 :
      -((x : ℂ) ^ 2 / (2 * Complex.I * (t : ℂ))) - Complex.I * ((Real.pi : ℂ) / 4) =
        (((x ^ 2 / (2 * t) - Real.pi / 4 : ℝ) : ℂ)) * Complex.I := by
    push_cast
    field_simp [Complex.I_ne_zero, ht_ne]
    rw [Complex.I_sq]
    ring
  have harg2 :
      (x : ℂ) ^ 2 / (2 * Complex.I * (t : ℂ)) + Complex.I * ((Real.pi : ℂ) / 4) =
        (((-(x ^ 2 / (2 * t) - Real.pi / 4) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    field_simp [Complex.I_ne_zero, ht_ne]
    rw [Complex.I_sq]
    ring
  rw [harg1, harg2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Time-scaling correspondence between the classical Fresnel density and the normalized
fourth-order kernel `symmetricFractionalAiryKernel 2` for $x \in \mathbb{R}$ and $t > 0$:
$$u_4\!\left(x, \frac{t}{2}\right) = \frac{1}{\sqrt{2\pi t}}
  \cos\!\left(\frac{x^2}{2t} - \frac{\pi}{4}\right).$$ -/
theorem symmetricFractionalAiryKernel_two_half_eq (x : ℝ) {t : ℝ} (ht : 0 < t) :
    symmetricFractionalAiryKernel 2 x (t / 2) =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.cos (x ^ 2 / (2 * t) - Real.pi / 4) := by
  rw [symmetricFractionalAiryKernel_two_eq (half_pos ht) x]
  have hpi_t : 4 * (Real.pi * (t / 2)) = 2 * Real.pi * t := by ring
  have hdiv : x ^ 2 / (4 * (t / 2)) = x ^ 2 / (2 * t) := by ring
  rw [hdiv]
  congr 2
  calc 2 * Real.sqrt (Real.pi * (t / 2))
      = Real.sqrt 4 * Real.sqrt (Real.pi * (t / 2)) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt (4 * (Real.pi * (t / 2))) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (2 * Real.pi * t) := by rw [hpi_t]

/-- Differential operator symbol factorization for the higher-order rod equation
$\partial_t^2 u = (-1)^{n+1} \partial_x^{2n} u$:
$$(\mathrm{i}\omega)^2 - (-1)^{n+1}(\mathrm{i}\gamma)^{2n} =
  \left(\mathrm{i}\omega - e^{-\mathrm{i}\frac{\pi}{2}(n+1)}(\mathrm{i}\gamma)^n\right)
  \left(\mathrm{i}\omega + e^{-\mathrm{i}\frac{\pi}{2}(n+1)}(\mathrm{i}\gamma)^n\right).$$ -/
theorem rodOperatorSymbol_factorization (n : ℕ) (ω γ : ℂ) :
    (Complex.I * ω) ^ 2 - (-1 : ℂ) ^ (n + 1) * (Complex.I * γ) ^ (2 * n) =
      (Complex.I * ω -
        Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * ((n + 1 : ℕ) : ℂ)) *
          (Complex.I * γ) ^ n) *
      (Complex.I * ω +
        Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * ((n + 1 : ℕ) : ℂ)) *
          (Complex.I * γ) ^ n) := by
  have hexp_sq :
      (Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * ((n + 1 : ℕ) : ℂ))) ^ 2 =
        (-1 : ℂ) ^ (n + 1) := by
    rw [← Complex.exp_nat_mul]
    have harg :
        ((2 : ℕ) : ℂ) * (-Complex.I * ((Real.pi : ℂ) / 2) * ((n + 1 : ℕ) : ℂ)) =
          ((n + 1 : ℕ) : ℂ) * (-((Real.pi : ℂ) * Complex.I)) := by
      push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_neg_pi_mul_I]
  have hpow :
      (Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2) * ((n + 1 : ℕ) : ℂ)) *
        (Complex.I * γ) ^ n) ^ 2 =
      (-1 : ℂ) ^ (n + 1) * (Complex.I * γ) ^ (2 * n) := by
    rw [mul_pow, hexp_sq, ← pow_mul, mul_comm n 2]
  rw [← hpow]
  ring

/-! ### 2. Non-Integrability and Infinite Total Variation on the Cylinder Algebra -/

private noncomputable def fresnelPosLeft (t : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (4 * t * (2 * Real.pi * (k : ℝ)))

private noncomputable def fresnelPosRight (t : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (4 * t * (2 * Real.pi * (k : ℝ) + Real.pi / 2))

private lemma fresnelPos_chain {t : ℝ} (ht : 0 < t) (k : ℕ) :
    0 ≤ fresnelPosLeft t k ∧ fresnelPosLeft t k ≤ fresnelPosRight t k ∧
      fresnelPosRight t k ≤ fresnelPosLeft t (k + 1) := by
  dsimp only [fresnelPosLeft, fresnelPosRight]
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · nlinarith [Real.pi_pos]
  · push_cast; nlinarith [Real.pi_pos]

private lemma fresnelPos_cos_ge {t x : ℝ} (ht : 0 < t) (k : ℕ)
    (hx_lo : fresnelPosLeft t k ≤ x) (hx_hi : x ≤ fresnelPosRight t k) :
    Real.sqrt 2 / 2 ≤ Real.cos (x ^ 2 / (4 * t) - Real.pi / 4) := by
  have hx_nn : 0 ≤ x := le_trans (fresnelPos_chain ht k).1 hx_lo
  have hsq_lo : 4 * t * (2 * Real.pi * (k : ℝ)) ≤ x ^ 2 := by
    have h0 := mul_self_le_mul_self (Real.sqrt_nonneg _) hx_lo
    rwa [Real.mul_self_sqrt (by positivity), ← sq] at h0
  have hsq_hi : x ^ 2 ≤ 4 * t * (2 * Real.pi * (k : ℝ) + Real.pi / 2) := by
    have h0 := mul_self_le_mul_self hx_nn hx_hi
    dsimp only [fresnelPosRight] at h0
    rwa [Real.mul_self_sqrt (by positivity), ← sq] at h0
  have hdiv_lo : 2 * Real.pi * (k : ℝ) ≤ x ^ 2 / (4 * t) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hdiv_hi : x ^ 2 / (4 * t) ≤ 2 * Real.pi * (k : ℝ) + Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  let θ : ℝ := x ^ 2 / (4 * t) - Real.pi / 4 - (k : ℝ) * (2 * Real.pi)
  have hper : Real.cos (x ^ 2 / (4 * t) - Real.pi / 4) = Real.cos |θ| := by
    rw [Real.cos_abs]
    exact (Real.cos_sub_nat_mul_two_pi _ k).symm
  have habs_le : |θ| ≤ Real.pi / 4 := by
    rw [abs_le]
    dsimp [θ]
    constructor <;> linarith
  rw [hper, ← Real.cos_pi_div_four]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs_le

private lemma fresnelPos_lower_bound {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (2 * Real.sqrt (Real.pi * t))⁻¹ * (Real.sqrt 2 / 2) *
        (fresnelPosRight t k - fresnelPosLeft t k) ≤
      ∫ x in fresnelPosLeft t k..fresnelPosRight t k,
        symmetricFractionalAiryKernel 2 x t := by
  have hle : fresnelPosLeft t k ≤ fresnelPosRight t k := (fresnelPos_chain ht k).2.1
  have hconst :
      (∫ _x in fresnelPosLeft t k..fresnelPosRight t k,
          (2 * Real.sqrt (Real.pi * t))⁻¹ * (Real.sqrt 2 / 2)) =
        (2 * Real.sqrt (Real.pi * t))⁻¹ * (Real.sqrt 2 / 2) *
          (fresnelPosRight t k - fresnelPosLeft t k) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← hconst]
  refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ fun x hx ↦ ?_
  · exact ((continuous_const.mul
      (Real.continuous_cos.comp
        (((continuous_pow 2).div_const _).sub continuous_const))).congr
      fun y ↦ (symmetricFractionalAiryKernel_two_eq ht y).symm).intervalIntegrable _ _
  · rw [symmetricFractionalAiryKernel_two_eq ht x]
    exact mul_le_mul_of_nonneg_left (fresnelPos_cos_ge ht k hx.1 hx.2) (by positivity)

private lemma fresnelPos_interval_length_ge {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (Real.pi * Real.sqrt t) / (2 * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1))) ≤
      fresnelPosRight t k - fresnelPosLeft t k := by
  set A : ℝ := 4 * t * (2 * Real.pi * (k : ℝ))
  set B : ℝ := 4 * t * (2 * Real.pi * (k : ℝ) + Real.pi / 2)
  have hA_nn : 0 ≤ A := by positivity
  have hB_pos : 0 < B := by positivity
  have hsum_pos : 0 < Real.sqrt B + Real.sqrt A := by positivity
  have hdiff : Real.sqrt B - Real.sqrt A = (B - A) / (Real.sqrt B + Real.sqrt A) := by
    rw [eq_div_iff hsum_pos.ne']
    calc (Real.sqrt B - Real.sqrt A) * (Real.sqrt B + Real.sqrt A)
        = Real.sqrt B ^ 2 - Real.sqrt A ^ 2 := by ring
      _ = B - A := by rw [Real.sq_sqrt hB_pos.le, Real.sq_sqrt hA_nn]
  have hBA : B - A = 2 * Real.pi * t := by dsimp [A, B]; ring
  have hsum_le :
      Real.sqrt B + Real.sqrt A ≤ 4 * Real.sqrt t * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1)) := by
    have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hB_le : B ≤ 4 * t * (2 * Real.pi * ((k : ℝ) + 1)) := by
      dsimp [B]; nlinarith [Real.pi_pos]
    have hA_le : A ≤ 4 * t * (2 * Real.pi * ((k : ℝ) + 1)) := by
      dsimp [A]; nlinarith [Real.pi_pos]
    have hsq : Real.sqrt (4 * t * (2 * Real.pi * ((k : ℝ) + 1))) =
        2 * Real.sqrt t * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1)) := by
      rw [show 4 * t * (2 * Real.pi * ((k : ℝ) + 1)) =
            2 ^ 2 * (t * (2 * Real.pi * ((k : ℝ) + 1))) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_mul ht.le]
      ring
    linarith [Real.sqrt_le_sqrt hB_le, Real.sqrt_le_sqrt hA_le]
  dsimp only [fresnelPosRight, fresnelPosLeft]
  change Real.pi * Real.sqrt t / (2 * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1))) ≤
    Real.sqrt B - Real.sqrt A
  rw [hdiff, hBA]
  have hden1_pos : 0 < 2 * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1)) := by positivity
  rw [div_le_div_iff₀ hden1_pos hsum_pos]
  have ht_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  calc Real.pi * Real.sqrt t * (Real.sqrt B + Real.sqrt A)
      ≤ Real.pi * Real.sqrt t * (4 * Real.sqrt t * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * Real.pi * (Real.sqrt t * Real.sqrt t) * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1)) := by
        ring
    _ = 2 * Real.pi * t * (2 * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1))) := by
        rw [ht_sq]; ring

private lemma tendsto_sum_fresnelPos_integral_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ∫ x in fresnelPosLeft t k..fresnelPosRight t k,
        symmetricFractionalAiryKernel 2 x t) atTop atTop := by
  let c : ℝ := (2 * Real.sqrt (Real.pi * t))⁻¹ * (Real.sqrt 2 / 2) *
    (Real.pi * Real.sqrt t / (2 * Real.sqrt (2 * Real.pi)))
  have hc_pos : 0 < c := by positivity
  have hterm_ge : ∀ k : ℕ, c * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
      ∫ x in fresnelPosLeft t k..fresnelPosRight t k,
        symmetricFractionalAiryKernel 2 x t := by
    intro k
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have hsplit : Real.sqrt (2 * Real.pi * ((k : ℝ) + 1)) =
        Real.sqrt (2 * Real.pi) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (2 * Real.pi),
        Real.sqrt_eq_rpow ((k : ℝ) + 1)]
    have hlen :
        (Real.pi * Real.sqrt t / (2 * Real.sqrt (2 * Real.pi))) *
          ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) =
          (Real.pi * Real.sqrt t) / (2 * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1))) := by
      rw [hsplit, Real.rpow_neg hk_pos.le]
      field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi),
        (Real.rpow_pos_of_pos hk_pos _).ne']
    calc c * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))
        = (2 * Real.sqrt (Real.pi * t))⁻¹ * (Real.sqrt 2 / 2) *
            ((Real.pi * Real.sqrt t / (2 * Real.sqrt (2 * Real.pi))) *
              ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by dsimp [c]; ring
      _ = (2 * Real.sqrt (Real.pi * t))⁻¹ * (Real.sqrt 2 / 2) *
            ((Real.pi * Real.sqrt t) / (2 * Real.sqrt (2 * Real.pi * ((k : ℝ) + 1)))) := by
          rw [hlen]
      _ ≤ (2 * Real.sqrt (Real.pi * t))⁻¹ * (Real.sqrt 2 / 2) *
            (fresnelPosRight t k - fresnelPosLeft t k) :=
          mul_le_mul_of_nonneg_left (fresnelPos_interval_length_ge ht k) (by positivity)
      _ ≤ _ := fresnelPos_lower_bound ht k
  have hsum_div :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
        atTop atTop := by
    have hnot : ¬ Summable (fun k : ℕ ↦ c * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
      intro hsum
      have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
        refine (hsum.mul_left c⁻¹).congr fun k ↦ ?_
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      let S : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))
      have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
      let M : ℕ := 2 * ⌈S⌉₊ + 2
      let N : ℕ := M ^ 2
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.zero_le ⌈S⌉₊]
      have hN1_le : (N : ℝ) + 1 ≤ (2 * (M : ℝ)) ^ 2 := by
        dsimp [N]
        push_cast
        nlinarith
      have hsqrt_le : ((N : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 * (M : ℝ) := by
        calc ((N : ℝ) + 1) ^ (1 / 2 : ℝ)
            ≤ ((2 * (M : ℝ)) ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hN1_le (by norm_num)
          _ = 2 * (M : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
      have hsum_ge :
          (N : ℝ) * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
            ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        have hterm : ∀ k ∈ Finset.range N,
            ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          intro k hk
          have hk_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      have hsum_le_S : ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ S :=
        h1.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
      have hhalf_le : (M : ℝ) / 2 ≤ (N : ℝ) * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          div_le_div_iff₀ (by norm_num) (by positivity)]
        calc (M : ℝ) * ((N : ℝ) + 1) ^ (1 / 2 : ℝ)
            ≤ (M : ℝ) * (2 * (M : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le hM_pos.le
          _ = (N : ℝ) * 2 := by dsimp [N]; push_cast; ring
      have hS_lt : S < (M : ℝ) / 2 := by
        have hceil : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
        dsimp [M]
        push_cast
        linarith
      linarith
    have hnn : ∀ k : ℕ, 0 ≤ c * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := fun k ↦ by positivity
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hnot
  refine tendsto_atTop_mono (fun N ↦ Finset.sum_le_sum fun k _ ↦ hterm_ge k) hsum_div

/-- Non-integrability of the fourth-order Fresnel kernel $u_4(\cdot, t)$ on $\mathbb{R}$ for
every $t > 0$: $\int_{-\infty}^{+\infty} |u_4(x, t)|\,\mathrm{d}x = +\infty$. -/
theorem not_integrable_symmetricFractionalAiryKernel_two {t : ℝ} (ht : 0 < t) :
    ¬ Integrable (fun x : ℝ ↦ symmetricFractionalAiryKernel 2 x t) volume := by
  intro hint
  have hle : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        ∫ x in fresnelPosLeft t k..fresnelPosRight t k,
          symmetricFractionalAiryKernel 2 x t) ≤
        ∫ x : ℝ, ‖symmetricFractionalAiryKernel 2 x t‖ := by
    intro N
    have hstep : ∀ k : ℕ,
        (∫ x in fresnelPosLeft t k..fresnelPosRight t k,
          symmetricFractionalAiryKernel 2 x t) ≤
          ∫ x in Ioc (fresnelPosLeft t k) (fresnelPosRight t k),
            ‖symmetricFractionalAiryKernel 2 x t‖ := by
      intro k
      rw [intervalIntegral.integral_of_le (fresnelPos_chain ht k).2.1]
      exact setIntegral_mono_on (hint.integrableOn) (hint.norm.integrableOn) measurableSet_Ioc
        fun x _ ↦ Real.le_norm_self _
    have hdisj_lt : ∀ i j : ℕ, i < j →
        Disjoint (Ioc (fresnelPosLeft t i) (fresnelPosRight t i))
          (Ioc (fresnelPosLeft t j) (fresnelPosRight t j)) := by
      intro i j hlt
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hchain : fresnelPosRight t i ≤ fresnelPosLeft t j := by
        have hstep1 : fresnelPosRight t i ≤ fresnelPosLeft t (i + 1) :=
          (fresnelPos_chain ht i).2.2
        have hmono : fresnelPosLeft t (i + 1) ≤ fresnelPosLeft t j := by
          dsimp only [fresnelPosLeft]
          refine Real.sqrt_le_sqrt ?_
          have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          push_cast
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hij1 (by positivity)) (by positivity)
        linarith
      linarith [hxi.2, hxj.1]
    have hdisj : PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun k ↦ Ioc (fresnelPosLeft t k) (fresnelPosRight t k)) := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hdisj_lt i j hlt
      · exact (hdisj_lt j i hlt).symm
    have hunion :
        (∑ k ∈ Finset.range N,
          ∫ x in Ioc (fresnelPosLeft t k) (fresnelPosRight t k),
            ‖symmetricFractionalAiryKernel 2 x t‖) =
          ∫ x in ⋃ k ∈ Finset.range N, Ioc (fresnelPosLeft t k) (fresnelPosRight t k),
            ‖symmetricFractionalAiryKernel 2 x t‖ := by
      rw [← integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc) hdisj
        (fun _ _ ↦ hint.norm.integrableOn)]
    calc ∑ k ∈ Finset.range N,
          ∫ x in fresnelPosLeft t k..fresnelPosRight t k,
            symmetricFractionalAiryKernel 2 x t
        ≤ ∑ k ∈ Finset.range N,
            ∫ x in Ioc (fresnelPosLeft t k) (fresnelPosRight t k),
              ‖symmetricFractionalAiryKernel 2 x t‖ :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ∫ x in ⋃ k ∈ Finset.range N, Ioc (fresnelPosLeft t k) (fresnelPosRight t k),
            ‖symmetricFractionalAiryKernel 2 x t‖ := hunion
      _ ≤ ∫ x : ℝ, ‖symmetricFractionalAiryKernel 2 x t‖ :=
          setIntegral_le_integral hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have htend := tendsto_sum_fresnelPos_integral_atTop ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.eventually_gt_atTop (∫ x : ℝ, ‖symmetricFractionalAiryKernel 2 x t‖))
  linarith [hN N le_rfl, hle N]

private noncomputable def fresnelPartitionPoint (t : ℝ) (m : ℕ) : ℝ :=
  if Even m then fresnelPosLeft t (m / 2) else fresnelPosRight t (m / 2)

private lemma fresnelPartitionPoint_strictMono {t : ℝ} (ht : 0 < t) :
    StrictMono (fresnelPartitionPoint t) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : Even (k + k) := ⟨k, rfl⟩
    have h2k1 : ¬ Even (k + k + 1) := by rintro ⟨r, hr⟩; omega
    have hd1 : (k + k) / 2 = k := by omega
    have hd2 : (k + k + 1) / 2 = k := by omega
    simp only [fresnelPartitionPoint, h2k, h2k1, ↓reduceIte, hd1, hd2]
    dsimp only [fresnelPosLeft, fresnelPosRight]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith [Real.pi_pos]
  · have h2k1 : ¬ Even (2 * k + 1) := by rintro ⟨r, hr⟩; omega
    have h2k2 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have hd1 : (2 * k + 1) / 2 = k := by omega
    have hd2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    simp only [fresnelPartitionPoint, h2k1, h2k2, ↓reduceIte, hd1, hd2]
    dsimp only [fresnelPosRight, fresnelPosLeft]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    push_cast; nlinarith [Real.pi_pos]

/-- Infinite total variation of the fourth-order Fresnel cylinder premeasure on the algebra
$\mathcal{F}$ (Marchione and Orsingher, Section 1 line 89, citing Krylov): for every $t > 0$
and every $M \in \mathbb{R}$, there exists a finite ordered partition $a_0 < a_1 < \dots < a_m$
such that the cylinder-set variation sum
$\sum_{j=0}^{m-1} |\mathbb{P}(a_j \le x(t) \le a_{j+1})|$ exceeds $M$. -/
theorem fresnelCylinderBoxIntegral_two_unbounded_variation {t : ℝ} (ht : 0 < t) (M : ℝ) :
    ∃ (m : ℕ) (a : ℕ → ℝ),
      StrictMono a ∧
      M < ∑ j ∈ Finset.range m,
        |fresnelCylinderBoxIntegral (symmetricFractionalAiryKernel 2) [t] [(a j, a (j + 1))]| := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_sum_fresnelPos_integral_atTop ht).eventually_gt_atTop M)
  refine ⟨2 * N, fresnelPartitionPoint t, fresnelPartitionPoint_strictMono ht, ?_⟩
  have hNN := hN N le_rfl
  have hsum_ge :
      (∑ k ∈ Finset.range N,
        ∫ x in fresnelPosLeft t k..fresnelPosRight t k,
          symmetricFractionalAiryKernel 2 x t) ≤
        ∑ j ∈ Finset.range (2 * N),
          |fresnelCylinderBoxIntegral (symmetricFractionalAiryKernel 2) [t]
            [(fresnelPartitionPoint t j, fresnelPartitionPoint t (j + 1))]| := by
    have hpair_sum : ∀ L : ℕ,
        (∑ j ∈ Finset.range (2 * L),
          |fresnelCylinderBoxIntegral (symmetricFractionalAiryKernel 2) [t]
            [(fresnelPartitionPoint t j, fresnelPartitionPoint t (j + 1))]|) =
          ∑ k ∈ Finset.range L,
            (|fresnelCylinderBoxIntegral (symmetricFractionalAiryKernel 2) [t]
              [(fresnelPartitionPoint t (2 * k), fresnelPartitionPoint t (2 * k + 1))]| +
             |fresnelCylinderBoxIntegral (symmetricFractionalAiryKernel 2) [t]
              [(fresnelPartitionPoint t (2 * k + 1), fresnelPartitionPoint t (2 * k + 2))]|) := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
        rw [show 2 * (L + 1) = (2 * L + 1) + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
    rw [hpair_sum N]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h2k : Even (2 * k) := ⟨k, two_mul k⟩
    have h2k1 : ¬ Even (2 * k + 1) := by rintro ⟨r, hr⟩; omega
    have hd1 : (2 * k) / 2 = k := by omega
    have hd2 : (2 * k + 1) / 2 = k := by omega
    have hpt0 : fresnelPartitionPoint t (2 * k) = fresnelPosLeft t k := by
      simp [fresnelPartitionPoint, h2k, hd1]
    have hpt1 : fresnelPartitionPoint t (2 * k + 1) = fresnelPosRight t k := by
      simp [fresnelPartitionPoint, h2k1, hd2]
    rw [fresnelCylinderBoxIntegral_singleton, hpt0, hpt1]
    have h0_le := le_abs_self (∫ x in fresnelPosLeft t k..fresnelPosRight t k,
      symmetricFractionalAiryKernel 2 x t)
    have h1_nn := abs_nonneg
      (fresnelCylinderBoxIntegral (symmetricFractionalAiryKernel 2) [t]
        [(fresnelPosRight t k, fresnelPartitionPoint t (2 * k + 2))])
    linarith
  linarith

/-! ### 3. Asymmetric Spatial Abel Pairing Limit -/

private lemma abelAsymmetric_trig_ident (p θ y : ℝ) :
    ((p * Real.cos (y - θ) + (1 - p) * Real.cos (y + θ) : ℝ) : ℂ) =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * (y : ℂ)) *
          ((p : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) +
            ((1 - p : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
         Complex.exp (-Complex.I * (y : ℂ)) *
          ((p : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
            ((1 - p : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) := by
  have hc1 : ((Real.cos (y - θ) : ℝ) : ℂ) =
      (Complex.exp (((y - θ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-((y - θ : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  have hc2 : ((Real.cos (y + θ) : ℝ) : ℂ) =
      (Complex.exp (((y + θ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-((y + θ : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  have he1 : ((y - θ : ℝ) : ℂ) * Complex.I = Complex.I * (y : ℂ) + -Complex.I * (θ : ℂ) := by
    push_cast; ring
  have he2 : -((y - θ : ℝ) : ℂ) * Complex.I = -Complex.I * (y : ℂ) + Complex.I * (θ : ℂ) := by
    push_cast; ring
  have he3 : ((y + θ : ℝ) : ℂ) * Complex.I = Complex.I * (y : ℂ) + Complex.I * (θ : ℂ) := by
    push_cast; ring
  have he4 : -((y + θ : ℝ) : ℂ) * Complex.I = -Complex.I * (y : ℂ) + -Complex.I * (θ : ℂ) := by
    push_cast; ring
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, hc1, hc2,
    he1, he2, he3, he4, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  ring

private lemma measurable_real_sign_local : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma norm_asymmetricFresnelCharFun_le_abs_local (p α γ t : ℝ) :
    ‖asymmetricFresnelCharFun α p γ t‖ ≤ |p| + |1 - p| := by
  rw [asymmetricFresnelCharFun_def]
  have he1 : Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ) =
      ((Real.sign γ * (|γ| ^ α * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  calc ‖(p : ℂ) * Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)) +
        ((1 - p : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)))‖
      ≤ ‖(p : ℂ) * Complex.exp (Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ))‖ +
          ‖((1 - p : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ)))‖ :=
        norm_add_le _ _
    _ = |p| + |1 - p| := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          he1, ← neg_mul, ← Complex.ofReal_neg,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        simp

private lemma integrable_exp_neg_mul_rpow_abs_local {c α : ℝ} (hc : 0 < c) (hα : 1 < α) :
    Integrable (fun γ : ℝ ↦ Real.exp (-c * |γ| ^ α)) volume := by
  have hα_pos : 0 < α := by linarith
  let c0 : ℝ := min 1 c
  have hc0 : 0 < c0 := lt_min zero_lt_one hc
  have hpow : Integrable (fun γ : ℝ ↦ (1 + ‖γ‖) ^ (-α)) volume :=
    integrable_one_add_norm (by simp [hα])
  refine (hpow.const_mul (c0⁻¹ * 2 ^ α)).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le))).aestronglyMeasurable
    (Eventually.of_forall fun γ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
    Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) α)]
  have h1g : (1 + |γ|) ^ α ≤ 2 ^ α * (1 + |γ| ^ α) := by
    have hmax : 1 + |γ| ≤ 2 * max 1 |γ| := by
      rcases le_total 1 |γ| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    calc (1 + |γ|) ^ α ≤ (2 * max 1 |γ|) ^ α :=
          Real.rpow_le_rpow (by positivity) hmax hα_pos.le
      _ = 2 ^ α * (max 1 |γ|) ^ α := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ 2 ^ α * (1 + |γ| ^ α) := by
          gcongr
          rcases le_total 1 |γ| with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg γ) α]
          · rw [max_eq_left h, Real.one_rpow]; linarith [Real.rpow_nonneg (abs_nonneg γ) α]
  have h1g2 : c0 * (1 + |γ| ^ α) ≤ 1 + c * |γ| ^ α := by
    calc c0 * (1 + |γ| ^ α) = c0 * 1 + c0 * |γ| ^ α := by ring
      _ ≤ 1 * 1 + c * |γ| ^ α := by gcongr; exacts [min_le_left _ _, min_le_right _ _]
      _ = 1 + c * |γ| ^ α := by ring
  have hexp_ge : 1 + c * |γ| ^ α ≤ Real.exp (c * |γ| ^ α) := by
    linarith [Real.add_one_le_exp (c * |γ| ^ α)]
  calc Real.exp (-c * |γ| ^ α) * (1 + |γ|) ^ α
      = (Real.exp (c * |γ| ^ α))⁻¹ * (1 + |γ|) ^ α := by rw [← Real.exp_neg]; ring_nf
    _ ≤ (1 + c * |γ| ^ α)⁻¹ * (2 ^ α * (1 + |γ| ^ α)) :=
        mul_le_mul (inv_anti₀ (by positivity) hexp_ge) h1g (by positivity) (by positivity)
    _ = 2 ^ α * ((1 + |γ| ^ α) * (1 + c * |γ| ^ α)⁻¹) := by ring
    _ ≤ 2 ^ α * c0⁻¹ := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hc0]
        linarith
    _ = c0⁻¹ * 2 ^ α := by ring

private lemma integrable_angularFourier_schwartz_local (φ : 𝓢(ℝ, ℂ)) :
    Integrable (angularFourier (φ : ℝ → ℂ)) volume := by
  let ψhat : 𝓢(ℝ, ℂ) := 𝓕 φ
  let S : ℝ := 2 ^ 2 * ((Finset.Iic (2, 0)).sup fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψhat
  have hS_nn : 0 ≤ S := by positivity
  have hf_int : Integrable (fun ξ : ℝ ↦ 𝓕 (φ : ℝ → ℂ) ξ) volume := by
    have hdom : Integrable (fun ξ : ℝ ↦ S * (1 + ‖ξ‖) ^ (-2 : ℝ)) volume :=
      (integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul S
    have hm : AEStronglyMeasurable (fun ξ : ℝ ↦ 𝓕 (φ : ℝ → ℂ) ξ) volume :=
      (ψhat.continuous.congr (fun ξ ↦ by rw [SchwartzMap.fourier_coe])).aestronglyMeasurable
    refine hdom.mono' hm (Eventually.of_forall fun ξ ↦ ?_)
    have hpos : 0 < 1 + ‖ξ‖ := by positivity
    have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0))
      le_rfl le_rfl ψhat ξ
    simp only [norm_iteratedFDeriv_zero] at hdec
    rw [SchwartzMap.fourier_coe] at hdec
    rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2), mul_comm]
    exact hdec
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine (hf_int.comp_mul_left' (inv_ne_zero hpi)).congr (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [angularFourier_eq_fourier, ← div_eq_inv_mul]

/-- Spatial pairing bridge (asymmetric case): for every $\alpha > 1$, $p \in \mathbb{R}$, $t > 0$,
and Schwartz test function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, the spatial integral
of $\varphi$ against the Abel-damped asymmetric kernel $u_{2\alpha, p}^{(\varepsilon)}(\cdot, t)$
converges as $\varepsilon \to 0^+$ to `fresnelSchwartzPairing α p t φ`:
$$\lim_{\varepsilon \to 0^+} \int_{-\infty}^{+\infty}
  u_{2\alpha, p}^{(\varepsilon)}(x, t)\,\varphi(x)\,\mathrm{d}x =
  \langle u_{2\alpha, p}(\cdot, t), \varphi \rangle.$$ -/
theorem tendsto_integral_abelAsymmetricFresnelKernel_mul
    {α : ℝ} (hα : 1 < α) (p : ℝ) {t : ℝ} (ht : 0 < t) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (abelAsymmetricFresnelKernel ε α p x t : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 (fresnelSchwartzPairing α p t φ)) := by
  have hα_pos : 0 < α := by linarith
  have h_eq : ∀ ε : ℝ, 0 < ε →
      (∫ x : ℝ, (abelAsymmetricFresnelKernel ε α p x t : ℂ) * φ x) =
        (2 * Real.pi)⁻¹ * ∫ γ : ℝ,
          ((Real.exp (-ε * |γ| ^ α * t) : ℝ) : ℂ) *
            asymmetricFresnelCharFun α p γ t * angularFourier (φ : ℝ → ℂ) γ := by
    intro ε hε
    let d : ℝ → ℝ := fun γ ↦ Real.exp (-ε * |γ| ^ α * t)
    let K : ℝ → ℝ → ℝ := fun x γ ↦
      p * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) +
        (1 - p) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t))
    have hd_meas : Measurable d :=
      (Real.continuous_exp.comp
        ((continuous_const.mul
          (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le)).mul
          continuous_const)).measurable
    have hd_int : Integrable d volume := by
      refine (integrable_exp_neg_mul_rpow_abs_local (mul_pos hε ht) hα).congr
        (Eventually.of_forall fun γ ↦ ?_)
      dsimp [d]; ring_nf
    have hK_bound : ∀ x γ : ℝ, |K x γ| ≤ |p| + |1 - p| := fun x γ ↦ by
      dsimp [K]
      calc |p * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t)) +
            (1 - p) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t))|
          ≤ |p * Real.cos (γ * x - Real.sign γ * (|γ| ^ α * t))| +
            |(1 - p) * Real.cos (γ * x + Real.sign γ * (|γ| ^ α * t))| := abs_add_le _ _
        _ = |p| * |Real.cos _| + |1 - p| * |Real.cos _| := by rw [abs_mul, abs_mul]
        _ ≤ |p| * 1 + |1 - p| * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
        _ = |p| + |1 - p| := by ring
    have hprod_int : Integrable
        (Function.uncurry fun x γ : ℝ ↦ ((d γ * K x γ : ℝ) : ℂ) * φ x) (volume.prod volume) := by
      have hdom : Integrable
          (Function.uncurry fun x γ : ℝ ↦ ((|p| + |1 - p|) * d γ) * ‖φ x‖)
          (volume.prod volume) := by
        have h0 := φ.integrable.norm.mul_prod (μ := volume) (ν := volume)
          (hd_int.const_mul (|p| + |1 - p|))
        refine h0.congr (Eventually.of_forall fun ⟨x, γ⟩ ↦ ?_)
        dsimp [Function.uncurry]; ring
      have hK_meas : Measurable (Function.uncurry K) := by
        have hsgn : Measurable fun q : ℝ × ℝ ↦ Real.sign q.2 :=
          measurable_real_sign_local.comp measurable_snd
        have hrpow : Measurable fun q : ℝ × ℝ ↦ |q.2| ^ α * t :=
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).mul
            continuous_const).measurable.comp measurable_snd
        exact (measurable_const.mul (Real.continuous_cos.measurable.comp
            ((measurable_snd.mul measurable_fst).sub (hsgn.mul hrpow)))).add
          (measurable_const.mul (Real.continuous_cos.measurable.comp
            ((measurable_snd.mul measurable_fst).add (hsgn.mul hrpow))))
      have hm : AEStronglyMeasurable
          (Function.uncurry fun x γ : ℝ ↦ ((d γ * K x γ : ℝ) : ℂ) * φ x)
          (volume.prod volume) :=
        ((Complex.continuous_ofReal.measurable.comp
            ((hd_meas.comp measurable_snd).mul hK_meas)).mul
          (φ.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
      refine hdom.mono' hm (Eventually.of_forall fun ⟨x, γ⟩ ↦ ?_)
      dsimp [Function.uncurry]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-ε * |γ| ^ α * t) * |K x γ| * ‖φ x‖
          ≤ Real.exp (-ε * |γ| ^ α * t) * (|p| + |1 - p|) * ‖φ x‖ := by
            gcongr; exact hK_bound x γ
        _ = (|p| + |1 - p|) * d γ * ‖φ x‖ := by dsimp [d]; ring
    have hfubini :
        (∫ x : ℝ, (abelAsymmetricFresnelKernel ε α p x t : ℂ) * φ x) =
          (2 * Real.pi)⁻¹ * ∫ γ : ℝ, (d γ : ℂ) * ∫ x : ℝ, ((K x γ : ℝ) : ℂ) * φ x := by
      have h1 : (∫ x : ℝ, (abelAsymmetricFresnelKernel ε α p x t : ℂ) * φ x) =
          (2 * Real.pi)⁻¹ * ∫ x : ℝ, ∫ γ : ℝ, ((d γ * K x γ : ℝ) : ℂ) * φ x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [abelAsymmetricFresnelKernel_def, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_mul, Complex.ofReal_ofNat, ← integral_complex_ofReal,
          mul_assoc, ← integral_mul_const]
      rw [h1, integral_integral_swap hprod_int]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      dsimp only
      have hrew : (fun x : ℝ ↦ ((d γ * K x γ : ℝ) : ℂ) * φ x) =
          fun x : ℝ ↦ (d γ : ℂ) * (((K x γ : ℝ) : ℂ) * φ x) := by
        ext x; push_cast; ring
      rw [hrew, integral_const_mul]
    rw [hfubini]
    congr 1
    have hK_four : ∀ γ : ℝ,
        (∫ x : ℝ, ((K x γ : ℝ) : ℂ) * φ x) =
          (1 / 2 : ℂ) *
            (asymmetricFresnelCharFun α p (-γ) t * angularFourier (φ : ℝ → ℂ) (-γ) +
             asymmetricFresnelCharFun α p γ t * angularFourier (φ : ℝ → ℂ) γ) := by
      intro γ
      let θ : ℝ := Real.sign γ * (|γ| ^ α * t)
      have h1 :
          Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ((γ * x : ℝ) : ℂ)) * φ x) volume := by
        refine φ.integrable.norm.mono'
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
            φ.continuous).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, show Complex.I * ((γ * x : ℝ) : ℂ) = ((γ * x : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      have h2 :
          Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * ((γ * x : ℝ) : ℂ)) * φ x) volume := by
        refine φ.integrable.norm.mono'
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
            φ.continuous).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, show -Complex.I * ((γ * x : ℝ) : ℂ) = (((-(γ * x) : ℝ) : ℂ)) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hch_pos :
          (p : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
            ((1 - p : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) =
          asymmetricFresnelCharFun α p γ t := by
        rw [asymmetricFresnelCharFun_def]
        congr 2 <;> dsimp [θ] <;> push_cast <;> ring
      have hch_neg :
          (p : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) +
            ((1 - p : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
          asymmetricFresnelCharFun α p (-γ) t := by
        rw [asymmetricFresnelCharFun_def]
        rw [Real.sign_neg, abs_neg]
        congr 2 <;> dsimp [θ] <;> push_cast <;> ring
      have hcongr : (fun x : ℝ ↦ ((K x γ : ℝ) : ℂ) * φ x) =
          fun x : ℝ ↦ (1 / 2 : ℂ) *
            (asymmetricFresnelCharFun α p (-γ) t *
              (Complex.exp (Complex.I * ((γ * x : ℝ) : ℂ)) * φ x) +
             asymmetricFresnelCharFun α p γ t *
              (Complex.exp (-Complex.I * ((γ * x : ℝ) : ℂ)) * φ x)) := by
        ext x; dsimp [K]
        rw [abelAsymmetric_trig_ident p θ (γ * x), hch_pos, hch_neg]; ring
      rw [hcongr, integral_const_mul, integral_add (h1.const_mul _) (h2.const_mul _),
        integral_const_mul, integral_const_mul]
      congr 1
      have hf_pos : (∫ x : ℝ, Complex.exp (Complex.I * ((γ * x : ℝ) : ℂ)) * φ x) =
          angularFourier (φ : ℝ → ℂ) (-γ) := by
        rw [angularFourier_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; push_cast; ring
      have hf_neg : (∫ x : ℝ, Complex.exp (-Complex.I * ((γ * x : ℝ) : ℂ)) * φ x) =
          angularFourier (φ : ℝ → ℂ) γ := by
        rw [angularFourier_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; push_cast; ring
      rw [hf_pos, hf_neg]
    have hφ_bound : ∀ γ : ℝ, ‖angularFourier (φ : ℝ → ℂ) γ‖ ≤ ∫ x : ℝ, ‖φ x‖ := by
      intro γ
      rw [angularFourier_def]
      calc ‖∫ x : ℝ, Complex.exp (-(Complex.I * (γ : ℂ) * (x : ℂ))) * φ x‖
          ≤ ∫ x : ℝ, ‖Complex.exp (-(Complex.I * (γ : ℂ) * (x : ℂ))) * φ x‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ x : ℝ, ‖φ x‖ := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [norm_mul,
              show -(Complex.I * (γ : ℂ) * (x : ℂ)) = ((-(γ * x) : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsplit_int :
        (∫ γ : ℝ, (d γ : ℂ) * ∫ x : ℝ, ((K x γ : ℝ) : ℂ) * φ x) =
          (1 / 2 : ℂ) *
            ((∫ γ : ℝ, (d γ : ℂ) * asymmetricFresnelCharFun α p (-γ) t *
                angularFourier (φ : ℝ → ℂ) (-γ)) +
             (∫ γ : ℝ, (d γ : ℂ) * asymmetricFresnelCharFun α p γ t *
                angularFourier (φ : ℝ → ℂ) γ)) := by
      let Cφ : ℝ := ∫ x : ℝ, ‖φ x‖
      have hm_d : AEStronglyMeasurable (fun γ : ℝ ↦ (d γ : ℂ)) volume :=
        (Complex.continuous_ofReal.measurable.comp hd_meas).aestronglyMeasurable
      have hm_ch_pos :
          AEStronglyMeasurable (fun γ : ℝ ↦ asymmetricFresnelCharFun α p γ t) volume := by
        have hsgn : Measurable fun γ : ℝ ↦ (Real.sign γ : ℂ) :=
          Complex.continuous_ofReal.measurable.comp measurable_real_sign_local
        have hrpow : Measurable fun γ : ℝ ↦ ((|γ| ^ α * t : ℝ) : ℂ) :=
          Complex.continuous_ofReal.measurable.comp
            ((continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).mul
              continuous_const).measurable
        have harg : Measurable fun γ : ℝ ↦
            Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ) :=
          (measurable_const.mul hsgn).mul hrpow
        simp only [asymmetricFresnelCharFun_def]
        exact ((measurable_const.mul (Complex.continuous_exp.measurable.comp harg)).add
          (measurable_const.mul
            (Complex.continuous_exp.measurable.comp harg.neg))).aestronglyMeasurable
      have hm_ch_neg :
          AEStronglyMeasurable (fun γ : ℝ ↦ asymmetricFresnelCharFun α p (-γ) t) volume :=
        hm_ch_pos.comp_measurePreserving (Measure.measurePreserving_neg volume)
      have hm_four : AEStronglyMeasurable (angularFourier (φ : ℝ → ℂ)) volume :=
        (integrable_angularFourier_schwartz_local φ).aestronglyMeasurable
      have hi1 : Integrable (fun γ : ℝ ↦
          (d γ : ℂ) * asymmetricFresnelCharFun α p (-γ) t *
            angularFourier (φ : ℝ → ℂ) (-γ)) volume := by
        refine (hd_int.const_mul ((|p| + |1 - p|) * Cφ)).mono'
          ((hm_d.mul hm_ch_neg).mul
            (hm_four.comp_measurePreserving (Measure.measurePreserving_neg volume)))
          (Eventually.of_forall fun γ ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-ε * |γ| ^ α * t) * ‖asymmetricFresnelCharFun α p (-γ) t‖ *
              ‖angularFourier (φ : ℝ → ℂ) (-γ)‖
            ≤ Real.exp (-ε * |γ| ^ α * t) * (|p| + |1 - p|) * Cφ := by
              gcongr
              · exact norm_asymmetricFresnelCharFun_le_abs_local p α (-γ) t
              · exact hφ_bound (-γ)
          _ = (|p| + |1 - p|) * Cφ * d γ := by dsimp [d]; ring
      have hi2 : Integrable (fun γ : ℝ ↦
          (d γ : ℂ) * asymmetricFresnelCharFun α p γ t *
            angularFourier (φ : ℝ → ℂ) γ) volume := by
        refine (hd_int.const_mul ((|p| + |1 - p|) * Cφ)).mono' ((hm_d.mul hm_ch_pos).mul hm_four)
          (Eventually.of_forall fun γ ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-ε * |γ| ^ α * t) * ‖asymmetricFresnelCharFun α p γ t‖ *
              ‖angularFourier (φ : ℝ → ℂ) γ‖
            ≤ Real.exp (-ε * |γ| ^ α * t) * (|p| + |1 - p|) * Cφ := by
              gcongr
              · exact norm_asymmetricFresnelCharFun_le_abs_local p α γ t
              · exact hφ_bound γ
          _ = (|p| + |1 - p|) * Cφ * d γ := by dsimp [d]; ring
      have hcongr :
          (fun γ : ℝ ↦ (d γ : ℂ) * ∫ x : ℝ, ((K x γ : ℝ) : ℂ) * φ x) =
            fun γ : ℝ ↦ (1 / 2 : ℂ) *
              ((d γ : ℂ) * asymmetricFresnelCharFun α p (-γ) t *
                  angularFourier (φ : ℝ → ℂ) (-γ) +
               (d γ : ℂ) * asymmetricFresnelCharFun α p γ t *
                  angularFourier (φ : ℝ → ℂ) γ) := by
        ext γ; rw [hK_four γ]; ring
      rw [hcongr, integral_const_mul, integral_add hi1 hi2]
    have hneg_swap :
        (∫ γ : ℝ, (d γ : ℂ) * asymmetricFresnelCharFun α p (-γ) t *
            angularFourier (φ : ℝ → ℂ) (-γ)) =
          ∫ γ : ℝ, (d γ : ℂ) * asymmetricFresnelCharFun α p γ t *
            angularFourier (φ : ℝ → ℂ) γ := by
      have hmp := (Measure.measurePreserving_neg volume).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun γ : ℝ ↦ (d γ : ℂ) * asymmetricFresnelCharFun α p γ t * angularFourier (φ : ℝ → ℂ) γ)
      rw [← hmp]
      refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
      simp [d]
    rw [hsplit_int, hneg_swap]
    ring
  have hfour_int := integrable_angularFourier_schwartz_local φ
  have h_dom : Tendsto (fun ε : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ γ : ℝ,
      ((Real.exp (-ε * |γ| ^ α * t) : ℝ) : ℂ) *
        asymmetricFresnelCharFun α p γ t * angularFourier (φ : ℝ → ℂ) γ)
      (𝓝[>] 0) (𝓝 (fresnelSchwartzPairing α p t φ)) := by
    rw [fresnelSchwartzPairing_def]
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun γ : ℝ ↦ (|p| + |1 - p|) * ‖angularFourier (φ : ℝ → ℂ) γ‖) ?_ ?_
      (hfour_int.norm.const_mul (|p| + |1 - p|)) ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
      have hm1 :
          AEStronglyMeasurable (fun γ : ℝ ↦ ((Real.exp (-ε * |γ| ^ α * t) : ℝ) : ℂ)) volume :=
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le)).mul
            continuous_const))).aestronglyMeasurable
      have hm2 :
          AEStronglyMeasurable (fun γ : ℝ ↦ asymmetricFresnelCharFun α p γ t) volume := by
        have hsgn : Measurable fun γ : ℝ ↦ (Real.sign γ : ℂ) :=
          Complex.continuous_ofReal.measurable.comp measurable_real_sign_local
        have hrpow : Measurable fun γ : ℝ ↦ ((|γ| ^ α * t : ℝ) : ℂ) :=
          Complex.continuous_ofReal.measurable.comp
            ((continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).mul
              continuous_const).measurable
        have harg : Measurable fun γ : ℝ ↦
            Complex.I * (Real.sign γ : ℂ) * ((|γ| ^ α * t : ℝ) : ℂ) :=
          (measurable_const.mul hsgn).mul hrpow
        simp only [asymmetricFresnelCharFun_def]
        exact ((measurable_const.mul (Complex.continuous_exp.measurable.comp harg)).add
          (measurable_const.mul
            (Complex.continuous_exp.measurable.comp harg.neg))).aestronglyMeasurable
      exact (hm1.mul hm2).mul hfour_int.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with γ
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-ε * |γ| ^ α * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ ε * |γ| ^ α * t := by positivity
          linarith)
      calc Real.exp (-ε * |γ| ^ α * t) * ‖asymmetricFresnelCharFun α p γ t‖ *
            ‖angularFourier (φ : ℝ → ℂ) γ‖
          ≤ 1 * (|p| + |1 - p|) * ‖angularFourier (φ : ℝ → ℂ) γ‖ := by
            gcongr
            exact norm_asymmetricFresnelCharFun_le_abs_local p α γ t
        _ = (|p| + |1 - p|) * ‖angularFourier (φ : ℝ → ℂ) γ‖ := by ring
    · filter_upwards with γ
      have hlim :
          Tendsto (fun ε : ℝ ↦ ((Real.exp (-ε * |γ| ^ α * t) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
        have h1 : Tendsto (fun ε : ℝ ↦ -ε * |γ| ^ α * t) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous fun ε : ℝ ↦ -ε * |γ| ^ α * t :=
            ((continuous_neg (G := ℝ)).mul continuous_const).mul continuous_const
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
        have h2 : Tendsto (fun ε : ℝ ↦ Real.exp (-ε * |γ| ^ α * t)) (𝓝[>] 0) (𝓝 1) := by
          simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1
        exact (Complex.continuous_ofReal.tendsto 1).comp h2
      simpa using (hlim.mul_const (asymmetricFresnelCharFun α p γ t)).mul_const
        (angularFourier (φ : ℝ → ℂ) γ)
  refine h_dom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (h_eq ε hε).symm

end

end Papers.arxiv_2212_06913
