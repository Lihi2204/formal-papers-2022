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

public import Papers.arxiv_2210_00656.Combinatorics
public import Papers.arxiv_2210_00656.IntegralFormulas

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Central Cylinder Geometry, Kernel Taylor Expansions, and Gaussian Sandwich Bounds

This module establishes under standard Lean axioms the central-region Fourier cylinder geometry,
local third-order characteristic-function expansions, Householder coordinate parametrizations, and
Gaussian integral sandwich bounds for the first and second moments of `perfectPartitionCount` in
Boris Pittel, *Perfect partitions of a random set of integers* (`arXiv:2210.00656`).

## Main declarations

* `norm_uniformIccCharFun_div_sub_quad_le`, `norm_sum_uniformIccCharFun_div_sub_le`,
  `norm_doubleSum_uniformIccCharFun_div_sub_le`: third-order Taylor and zero-sum kernel bounds,
  together with the counterexample `not_doubleSum_unscaled_quad_witness_three` when the factor `ν`
  on the quadratic term is omitted.
* `shiftCylinder`, `shiftCylinderClosed`, `disjoint_shiftCylinderClosed_of_lt_dist`,
  `disjoint_shiftCylinder_even_mul_pi`, `disjoint_shiftCylinderClosed_even_div_nu`,
  `evenZeroSumBox`, `centralUnion`, `firstMomentAsymptotic`, `secondMomentSingleBox`,
  `secondMomentPairBox`, `secondMomentCentralPair`, `secondMomentCentralUnion`: thin Fourier
  cylinders, central unions, and concrete origin membership witnesses.
* `secondMomentCoeff_le_one`, `norm_pow_sub_exp_pow_le`, `shiftMinReal`, `shiftMaxReal`,
  `gapReal`, `setIntegral_shiftCylinderClosed_exp_le`, `le_setIntegral_shiftCylinder_exp`,
  `tendsto_Ioo_exp_neg_sq`, `tendsto_log_pow_three_div_sqrt_nat`, `tendsto_log_div_sqrt_nat`,
  `cylAsymptoticTerm`, `gaussian_scale_eq_cylAsymptoticTerm`, `gapReal_mul_eq`,
  `uniformIccCharFun_add_int_two_pi`, `uniformIccCharFun_add_even_pi`, `log_div_sqrt_nonneg`,
  `nat_mul_log_div_sqrt_cube`, `sum_abs_cube_le_of_sum_sq_le`: reusable Gaussian and cylinder
  analytic estimates.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.00656`), Section 3 Part (III)
lines 845–968 (`\eqref{new3.71}`, `\eqref{new3.715}`, `\eqref{new3.716}`) and Section 4 lines
1171–1214 (`\eqref{par}`, `\mathcal{C}^*_{\mathbf{k}, \boldsymbol{\kappa}}`).

## Formalization Notes

* **Line 1201 (first line of the display for
  $\mathbb{E}[f(\mathbf{x}, X)\overline{f(\mathbf{x}', X)}]$)**:
  Summing $-\frac{\mathbb{E}[X^2]}{2 M^2} (\xi_\alpha(\mathbf{x}) - \eta_\beta(\mathbf{x}'))^2$ over
  $\alpha, \beta \in [\nu]$ with $\sum_\alpha \xi_\alpha(\mathbf{x}) = 0$ and
  $\sum_\beta \eta_\beta(\mathbf{x}') = 0$ yields
  $-\nu \frac{\mathbb{E}[X^2]}{2 M^2} (\|\boldsymbol{\xi}(\mathbf{x})\|^2 +
  \|\boldsymbol{\eta}(\mathbf{x}')\|^2)$ (`norm_doubleSum_uniformIccCharFun_div_sub_le`), whereas
  line 1201 omits the factor $\nu$. Without that factor $\nu$, the remainder at $\nu = 3, M = 2$
  along $\boldsymbol{\xi}(t) = (t, -t, 0)$ and $\boldsymbol{\eta} = 0$ is of order $t^2$ rather
  than $O(t^3)$ (`not_doubleSum_unscaled_quad_witness_three`). Line 1216 uses the intended Gaussian
  exponent $-\frac{c_M n}{2 \nu} \rho^2$, matching the corrected factor $\nu$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2210_00656

/-! ### Third-order Taylor expansion of `uniformIccCharFun` and zero-sum kernels -/

private lemma norm_exp_I_mul_sub_quad_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) -
        (1 + Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2)‖ ≤ |t| ^ 3 / 6 := by
  have h := ProbabilityTheory.norm_exp_I_mul_sub_sum_range_le 2 t
  have hsum : ∑ k ∈ Finset.range 3, (Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ) =
      1 + Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  simpa only [hsum, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]] using h

/-- Third-order local Taylor remainder bound for `uniformIccCharFun M (ξ / M)` when `1 ≤ M`. -/
theorem norm_uniformIccCharFun_div_sub_quad_le {M : ℕ} (hM : 1 ≤ M) (ξ : ℝ) :
    ‖uniformIccCharFun M (ξ / (M : ℝ)) -
        (1 + Complex.I * (((M : ℝ) + 1) / (2 * (M : ℝ))) * (ξ : ℂ) -
          ((secondMomentCoeff M / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2)‖ ≤ |ξ| ^ 3 / 6 := by
  have _ := isProbabilityMeasure_uniformIccMeasure hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let μ := uniformIccMeasure M
  let q : ℤ → ℂ := fun η ↦ 1 + Complex.I * ((ξ / (M : ℝ) * (η : ℝ) : ℝ) : ℂ) -
    ((ξ / (M : ℝ) * (η : ℝ) : ℝ) : ℂ) ^ 2 / 2
  have hq_int : ∫ η : ℤ, q η ∂μ =
      1 + Complex.I * (((M : ℝ) + 1) / (2 * (M : ℝ))) * (ξ : ℂ) -
        ((secondMomentCoeff M / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2 := by
    have hq_eq : q = fun η : ℤ ↦
        ((1 : ℂ) + (Complex.I * ((ξ / (M : ℝ) : ℝ) : ℂ)) * ((η : ℝ) : ℂ)) -
          (((ξ / (M : ℝ) : ℝ) : ℂ) ^ 2 / 2) * (((η : ℝ) ^ 2 : ℝ) : ℂ) := by
      ext η; simp only [q]; push_cast; ring
    rw [hq_eq, integral_sub (integrable_uniformIccMeasure M _) (integrable_uniformIccMeasure M _),
      integral_add (integrable_uniformIccMeasure M _) (integrable_uniformIccMeasure M _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal, integral_intCast_uniformIccMeasure hM]
    have hsq : ∫ η : ℤ, (η : ℝ) ^ 2 ∂μ = (M : ℝ) ^ 2 * secondMomentCoeff M := by
      simp only [μ, secondMomentCoeff_def]; field_simp
    rw [hsq]; have hM0C : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp
  rw [uniformIccCharFun_def, ← hq_int,
    ← integral_sub (integrable_uniformIccMeasure M _) (integrable_uniformIccMeasure M _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_uniformIccMeasure, smul_eq_mul]
  have hsum : ∑ k ∈ Finset.Icc (1 : ℤ) M,
      ‖Complex.exp (Complex.I * ((ξ / (M : ℝ) : ℝ) : ℂ) * (k : ℂ)) - q k‖ ≤
      ∑ _k ∈ Finset.Icc (1 : ℤ) M, (|ξ| ^ 3 / 6) := Finset.sum_le_sum fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
    have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_mem.2
    have habs : |ξ / (M : ℝ) * (k : ℝ)| ≤ |ξ| := by
      rw [abs_mul, abs_div, abs_of_pos hMpos, abs_of_nonneg hk0]
      exact (mul_le_mul_of_nonneg_left hkM (by positivity)).trans_eq (div_mul_cancel₀ _ hM0)
    rw [show Complex.I * ((ξ / (M : ℝ) : ℝ) : ℂ) * (k : ℂ) =
      Complex.I * ((ξ / (M : ℝ) * (k : ℝ) : ℝ) : ℂ) by
      simp only [Complex.ofReal_mul, Complex.ofReal_intCast]; ring]
    exact (norm_exp_I_mul_sub_quad_le _).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 3) (by positivity))
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
    show (((M : ℤ) + 1 - 1).toNat : ℝ) = (M : ℝ) by simp, inv_mul_cancel_left₀ hM0]

/-- First-moment zero-sum characteristic kernel expansion: when `∑ a, ξ a = 0`, the linear moment
term cancels identically and the remainder is bounded by `(∑ a, |ξ a| ^ 3) / 6`. -/
theorem norm_sum_uniformIccCharFun_div_sub_le (ν : ℕ) {M : ℕ} (hM : 1 ≤ M) {ξ : Fin ν → ℝ}
    (hξ : ∑ a : Fin ν, ξ a = 0) :
    ‖(∑ a : Fin ν, uniformIccCharFun M (ξ a / (M : ℝ))) -
        ((ν : ℂ) - ((secondMomentCoeff M / 2 : ℝ) : ℂ) * ∑ a : Fin ν, (ξ a : ℂ) ^ 2)‖ ≤
      (∑ a : Fin ν, |ξ a| ^ 3) / 6 := by
  have hξC : ∑ a : Fin ν, (ξ a : ℂ) = 0 := by exact_mod_cast hξ
  have hsum_quad : ∑ a : Fin ν,
      (1 + Complex.I * (((M : ℝ) + 1) / (2 * (M : ℝ))) * (ξ a : ℂ) -
        ((secondMomentCoeff M / 2 : ℝ) : ℂ) * (ξ a : ℂ) ^ 2) =
      (ν : ℂ) - ((secondMomentCoeff M / 2 : ℝ) : ℂ) * ∑ a : Fin ν, (ξ a : ℂ) ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hξC, mul_zero, add_zero]
  rw [← hsum_quad, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
    norm_uniformIccCharFun_div_sub_quad_le hM (ξ a))

/-- Second-moment zero-sum characteristic kernel expansion: when `∑ a, ξ a = 0` and
`∑ b, η b = 0`, all linear and bilinear cross terms cancel and the cubic remainder is bounded by
`(2 * ν / 3) * ((∑ a, |ξ a| ^ 3) + ∑ b, |η b| ^ 3)`. -/
theorem norm_doubleSum_uniformIccCharFun_div_sub_le (ν : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {ξ η : Fin ν → ℝ} (hξ : ∑ a : Fin ν, ξ a = 0) (hη : ∑ b : Fin ν, η b = 0) :
    ‖(∑ a : Fin ν, ∑ b : Fin ν, uniformIccCharFun M ((ξ a - η b) / (M : ℝ))) -
        (((ν : ℂ) ^ 2) - (((ν : ℝ) * secondMomentCoeff M / 2 : ℝ) : ℂ) *
          ((∑ a : Fin ν, (ξ a : ℂ) ^ 2) + ∑ b : Fin ν, (η b : ℂ) ^ 2))‖ ≤
      (2 * (ν : ℝ) / 3) * ((∑ a : Fin ν, |ξ a| ^ 3) + ∑ b : Fin ν, |η b| ^ 3) := by
  have hξC : ∑ a : Fin ν, (ξ a : ℂ) = 0 := by exact_mod_cast hξ
  have hηC : ∑ b : Fin ν, (η b : ℂ) = 0 := by exact_mod_cast hη
  let q : Fin ν → Fin ν → ℂ := fun a b ↦
    1 + Complex.I * (((M : ℝ) + 1) / (2 * (M : ℝ))) * ((ξ a - η b : ℝ) : ℂ) -
      ((secondMomentCoeff M / 2 : ℝ) : ℂ) * ((ξ a - η b : ℝ) : ℂ) ^ 2
  have hsum_q : ∑ a : Fin ν, ∑ b : Fin ν, q a b = (ν : ℂ) ^ 2 -
      (((ν : ℝ) * secondMomentCoeff M / 2 : ℝ) : ℂ) *
        ((∑ a : Fin ν, (ξ a : ℂ) ^ 2) + ∑ b : Fin ν, (η b : ℂ) ^ 2) := by
    have hlin : ∑ a : Fin ν, ∑ b : Fin ν, ((ξ a - η b : ℝ) : ℂ) = 0 := by
      simp only [Complex.ofReal_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hξC, hηC, mul_zero, sub_zero]
    have hsq : ∑ a : Fin ν, ∑ b : Fin ν, ((ξ a - η b : ℝ) : ℂ) ^ 2 =
        (ν : ℂ) * ((∑ a : Fin ν, (ξ a : ℂ) ^ 2) + ∑ b : Fin ν, (η b : ℂ) ^ 2) := by
      have hexp : ∀ a b, ((ξ a - η b : ℝ) : ℂ) ^ 2 =
          (ξ a : ℂ) ^ 2 - 2 * (ξ a : ℂ) * (η b : ℂ) + (η b : ℂ) ^ 2 := fun _ _ ↦ by
        push_cast; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hηC,
        mul_zero, Finset.sum_const_zero, sub_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    simp only [q, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hlin, mul_zero,
      add_zero, hsq]; push_cast; ring
  rw [← hsum_q, ← Finset.sum_sub_distrib]
  calc
    ‖∑ a : Fin ν, ((∑ b : Fin ν, uniformIccCharFun M ((ξ a - η b) / (M : ℝ))) - ∑ b, q a b)‖
        ≤ ∑ a : Fin ν, ∑ b : Fin ν, (|ξ a - η b| ^ 3 / 6) :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ ↦ by
        rw [← Finset.sum_sub_distrib]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦
          norm_uniformIccCharFun_div_sub_quad_le hM (ξ a - η b))
    _ ≤ ∑ a : Fin ν, ∑ b : Fin ν, ((2 : ℝ) / 3 * (|ξ a| ^ 3 + |η b| ^ 3)) :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
        have hcube : |ξ a - η b| ^ 3 ≤ (|ξ a| + |η b|) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 3
        nlinarith [abs_nonneg (ξ a), abs_nonneg (η b), sq_nonneg (|ξ a| - |η b|)]
    _ = (2 * (ν : ℝ) / 3) * ((∑ a : Fin ν, |ξ a| ^ 3) + ∑ b : Fin ν, |η b| ^ 3) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring

/-- Concrete counterexample at `ν = 3`, `M = 2` along `ξ(t) = ![t, -t, 0]` and `η = 0`: omitting
the factor `ν = 3` on `secondMomentCoeff 2 / 2` leaves an error bounded below by `(1 / 4) * t ^ 2`
on `(0, 1 / 10)` and therefore not bounded by `C * t ^ 3`. -/
theorem not_doubleSum_unscaled_quad_witness_three :
    (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 10),
      (1 / 4 : ℝ) * t ^ 2 ≤
        ‖(∑ a : Fin 3, ∑ b : Fin 3,
            uniformIccCharFun 2 ((![t, -t, 0] a - (0 : Fin 3 → ℝ) b) / (2 : ℝ))) -
          (((3 : ℂ) ^ 2) - ((secondMomentCoeff 2 / 2 : ℝ) : ℂ) *
            ((∑ a : Fin 3, (![t, -t, 0] a : ℂ) ^ 2) +
              ∑ b : Fin 3, ((0 : Fin 3 → ℝ) b : ℂ) ^ 2))‖) ∧
    ¬ ∃ C : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 10),
      ‖(∑ a : Fin 3, ∑ b : Fin 3,
          uniformIccCharFun 2 ((![t, -t, 0] a - (0 : Fin 3 → ℝ) b) / (2 : ℝ))) -
        (((3 : ℂ) ^ 2) - ((secondMomentCoeff 2 / 2 : ℝ) : ℂ) *
          ((∑ a : Fin 3, (![t, -t, 0] a : ℂ) ^ 2) +
            ∑ b : Fin 3, ((0 : Fin 3 → ℝ) b : ℂ) ^ 2))‖ ≤ C * t ^ 3 := by
  have hlower : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 10),
      (1 / 4 : ℝ) * t ^ 2 ≤
        ‖(∑ a : Fin 3, ∑ b : Fin 3,
            uniformIccCharFun 2 ((![t, -t, 0] a - (0 : Fin 3 → ℝ) b) / (2 : ℝ))) -
          (((3 : ℂ) ^ 2) - ((secondMomentCoeff 2 / 2 : ℝ) : ℂ) *
            ((∑ a : Fin 3, (![t, -t, 0] a : ℂ) ^ 2) +
              ∑ b : Fin 3, ((0 : Fin 3 → ℝ) b : ℂ) ^ 2))‖ := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := Set.mem_Ioo.mp ht
    let ξ : Fin 3 → ℝ := ![t, -t, 0]
    let η : Fin 3 → ℝ := 0
    have hξ_sum : ∑ a : Fin 3, ξ a = 0 := by simp [ξ, Fin.sum_univ_three]
    have hη_sum : ∑ b : Fin 3, η b = 0 := by simp [η]
    have hcub := norm_doubleSum_uniformIccCharFun_div_sub_le 3 (by decide : 1 ≤ 2) hξ_sum hη_sum
    have habs_ξ : ∑ a : Fin 3, |ξ a| ^ 3 = 2 * t ^ 3 := by
      simp [ξ, Fin.sum_univ_three, abs_of_pos ht0]; ring
    have habs_η : ∑ b : Fin 3, |η b| ^ 3 = 0 := by simp [η]
    have hsq_C : ((∑ a : Fin 3, (ξ a : ℂ) ^ 2) + ∑ b : Fin 3, (η b : ℂ) ^ 2) =
        2 * (t : ℂ) ^ 2 := by
      simp [ξ, η, Fin.sum_univ_three]; ring
    let S : ℂ := ∑ a : Fin 3, ∑ b : Fin 3, uniformIccCharFun 2 ((ξ a - η b) / (2 : ℝ))
    let Q_true : ℂ := (3 : ℂ) ^ 2 - (((3 : ℝ) * secondMomentCoeff 2 / 2 : ℝ) : ℂ) *
      ((∑ a : Fin 3, (ξ a : ℂ) ^ 2) + ∑ b : Fin 3, (η b : ℂ) ^ 2)
    let Q_disp : ℂ := (3 : ℂ) ^ 2 - ((secondMomentCoeff 2 / 2 : ℝ) : ℂ) *
      ((∑ a : Fin 3, (ξ a : ℂ) ^ 2) + ∑ b : Fin 3, (η b : ℂ) ^ 2)
    have hcub' : ‖S - Q_true‖ ≤ 4 * t ^ 3 := by
      change ‖S - Q_true‖ ≤ _ at hcub
      rw [habs_ξ, habs_η] at hcub
      linarith
    have hgap : Q_disp - Q_true = ((2 * secondMomentCoeff 2 * t ^ 2 : ℝ) : ℂ) := by
      simp only [Q_disp, Q_true, hsq_C]; push_cast; ring
    have hc3 : (1 / 3 : ℝ) ≤ secondMomentCoeff 2 := one_third_le_secondMomentCoeff (by decide)
    have hgap_norm : (2 / 3 : ℝ) * t ^ 2 ≤ ‖Q_disp - Q_true‖ := by
      rw [hgap, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg t]
    have htri : ‖Q_disp - Q_true‖ ≤ ‖S - Q_disp‖ + ‖S - Q_true‖ := by
      have h := norm_sub_le (S - Q_true) (S - Q_disp)
      rw [show (S - Q_true) - (S - Q_disp) = Q_disp - Q_true by ring] at h
      linarith
    change (1 / 4 : ℝ) * t ^ 2 ≤ ‖S - Q_disp‖
    nlinarith [pow_pos ht0 2]
  refine ⟨hlower, ?_⟩
  rintro ⟨C, hC⟩
  let B : ℝ := max C 1
  have hB1 : 1 ≤ B := le_max_right C 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
  let t₀ : ℝ := 1 / (20 * B)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_lt : t₀ < 1 / 10 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) (1 / 10) := ⟨ht₀_pos, ht₀_lt⟩
  have hlo := hlower t₀ ht₀_mem
  have hhi := (hC t₀ ht₀_mem).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg ht₀_pos.le 3))
  have hle : (1 / 4 : ℝ) * t₀ ^ 2 ≤ B * t₀ ^ 3 := hlo.trans hhi
  have hmul : B * t₀ = 1 / 20 := by simp only [t₀]; field_simp [hB_pos.ne']
  nlinarith [pow_pos ht₀_pos 2]

/-! ### Shift cylinders, disjointness, and central unions -/

/-- Open thin cylinder inside `fourierCube ν` around `partDiffCoord ν x = v` of radius `r`. -/
noncomputable def shiftCylinder (ν : ℕ) (v : Fin ν → ℝ) (r : ℝ) : Set (Fin ν → ℝ) :=
  {x ∈ fourierCube ν | ∑ a : Fin ν, (partDiffCoord ν x a - v a) ^ 2 < r ^ 2}

/-- Unfolding lemma for `shiftCylinder`. -/
lemma shiftCylinder_def (ν : ℕ) (v : Fin ν → ℝ) (r : ℝ) :
    shiftCylinder ν v r =
      {x ∈ fourierCube ν | ∑ a : Fin ν, (partDiffCoord ν x a - v a) ^ 2 < r ^ 2} := rfl

/-- Closed thin cylinder inside `fourierCube ν` around `partDiffCoord ν x = v` of radius `r`. -/
noncomputable def shiftCylinderClosed (ν : ℕ) (v : Fin ν → ℝ) (r : ℝ) : Set (Fin ν → ℝ) :=
  {x ∈ fourierCube ν | ∑ a : Fin ν, (partDiffCoord ν x a - v a) ^ 2 ≤ r ^ 2}

/-- Unfolding lemma for `shiftCylinderClosed`. -/
lemma shiftCylinderClosed_def (ν : ℕ) (v : Fin ν → ℝ) (r : ℝ) :
    shiftCylinderClosed ν v r =
      {x ∈ fourierCube ν | ∑ a : Fin ν, (partDiffCoord ν x a - v a) ^ 2 ≤ r ^ 2} := rfl

@[simp, grind =]
theorem mem_shiftCylinder_iff {ν : ℕ} {v : Fin ν → ℝ} {r : ℝ} {x : Fin ν → ℝ} :
    x ∈ shiftCylinder ν v r ↔
      x ∈ fourierCube ν ∧ ∑ a : Fin ν, (partDiffCoord ν x a - v a) ^ 2 < r ^ 2 := Iff.rfl

@[simp, grind =]
theorem mem_shiftCylinderClosed_iff {ν : ℕ} {v : Fin ν → ℝ} {r : ℝ} {x : Fin ν → ℝ} :
    x ∈ shiftCylinderClosed ν v r ↔
      x ∈ fourierCube ν ∧ ∑ a : Fin ν, (partDiffCoord ν x a - v a) ^ 2 ≤ r ^ 2 := Iff.rfl

/-- The origin lies in `shiftCylinder ν 0 r` whenever `0 < r`. -/
theorem zero_mem_shiftCylinder (ν : ℕ) {r : ℝ} (hr : 0 < r) :
    (0 : Fin ν → ℝ) ∈ shiftCylinder ν 0 r := by
  refine ⟨zero_mem_fourierCube ν, ?_⟩
  simp only [partDiffCoord_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  positivity

/-- The origin lies in `shiftCylinderClosed ν 0 r` for every `r : ℝ`. -/
theorem zero_mem_shiftCylinderClosed (ν : ℕ) (r : ℝ) :
    (0 : Fin ν → ℝ) ∈ shiftCylinderClosed ν 0 r := by
  refine ⟨zero_mem_fourierCube ν, ?_⟩
  simp only [partDiffCoord_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact sq_nonneg r

/-- Every open shift cylinder is contained in the corresponding closed shift cylinder. -/
theorem shiftCylinder_subset_shiftCylinderClosed (ν : ℕ) (v : Fin ν → ℝ) (r : ℝ) :
    shiftCylinder ν v r ⊆ shiftCylinderClosed ν v r := fun _ hx ↦ ⟨hx.1, hx.2.le⟩

/-- Every open shift cylinder lies inside `fourierCube ν`. -/
theorem shiftCylinder_subset_fourierCube (ν : ℕ) (v : Fin ν → ℝ) (r : ℝ) :
    shiftCylinder ν v r ⊆ fourierCube ν := fun _ hx ↦ hx.1

/-- Every closed shift cylinder lies inside `fourierCube ν`. -/
theorem shiftCylinderClosed_subset_fourierCube (ν : ℕ) (v : Fin ν → ℝ) (r : ℝ) :
    shiftCylinderClosed ν v r ⊆ fourierCube ν := fun _ hx ↦ hx.1

/-- `shiftCylinder ν v r` is measurable. -/
theorem measurableSet_shiftCylinder (ν : ℕ) (v : Fin ν → ℝ) (r : ℝ) :
    MeasurableSet (shiftCylinder ν v r) :=
  (measurableSet_fourierCube ν).inter (isOpen_lt
    (continuous_finsetSum _ fun a _ ↦ ((continuous_partDiffCoord ν a).sub continuous_const).pow 2)
    continuous_const).measurableSet

/-- `shiftCylinderClosed ν v r` is measurable. -/
theorem measurableSet_shiftCylinderClosed (ν : ℕ) (v : Fin ν → ℝ) (r : ℝ) :
    MeasurableSet (shiftCylinderClosed ν v r) :=
  (measurableSet_fourierCube ν).inter (isClosed_le
    (continuous_finsetSum _ fun a _ ↦ ((continuous_partDiffCoord ν a).sub continuous_const).pow 2)
    continuous_const).measurableSet

/-- Closed shift cylinders of radius `r` around `v₁` and `v₂` are disjoint whenever
`(2 * r)^2 < ∑ a, (v₁ a - v₂ a)^2`. -/
theorem disjoint_shiftCylinderClosed_of_lt_dist {ν : ℕ} {v₁ v₂ : Fin ν → ℝ} {r : ℝ}
    (h : (2 * r) ^ 2 < ∑ a : Fin ν, (v₁ a - v₂ a) ^ 2) :
    Disjoint (shiftCylinderClosed ν v₁ r) (shiftCylinderClosed ν v₂ r) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hle : ∑ a : Fin ν, (v₁ a - v₂ a) ^ 2 ≤
      2 * (∑ a : Fin ν, (partDiffCoord ν x a - v₁ a) ^ 2) +
        2 * (∑ a : Fin ν, (partDiffCoord ν x a - v₂ a) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ by
      nlinarith [sq_nonneg ((partDiffCoord ν x a - v₁ a) + (partDiffCoord ν x a - v₂ a))]
  linarith [hx₁.2, hx₂.2]

/-- Open shift cylinders of radius `r` around `v₁` and `v₂` are disjoint whenever
`(2 * r)^2 < ∑ a, (v₁ a - v₂ a)^2`. -/
theorem disjoint_shiftCylinder_of_lt_dist {ν : ℕ} {v₁ v₂ : Fin ν → ℝ} {r : ℝ}
    (h : (2 * r) ^ 2 < ∑ a : Fin ν, (v₁ a - v₂ a) ^ 2) :
    Disjoint (shiftCylinder ν v₁ r) (shiftCylinder ν v₂ r) :=
  (disjoint_shiftCylinderClosed_of_lt_dist h).mono
    (shiftCylinder_subset_shiftCylinderClosed _ _ _)
    (shiftCylinder_subset_shiftCylinderClosed _ _ _)

private lemma disjoint_shiftCylinderClosed_even_smul {ν : ℕ} {k₁ k₂ : Fin ν → ℤ} (hne : k₁ ≠ k₂)
    (hk₁ : ∀ a, Even (k₁ a)) (hk₂ : ∀ a, Even (k₂ a)) {c r : ℝ} (hc : 0 < c) (hr0 : 0 ≤ r)
    (hr : r < c) :
    Disjoint (shiftCylinderClosed ν (fun a ↦ c * (k₁ a : ℝ)) r)
      (shiftCylinderClosed ν (fun a ↦ c * (k₂ a : ℝ)) r) := by
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hne
  obtain ⟨m, hm⟩ := (hk₁ a₀).sub (hk₂ a₀)
  have hm0 : m ≠ 0 := fun h0 ↦ ha₀ (sub_eq_zero.mp (by omega))
  have habs : (2 : ℝ) ≤ |(k₁ a₀ : ℝ) - (k₂ a₀ : ℝ)| := by
    have hz : (2 : ℤ) ≤ |k₁ a₀ - k₂ a₀| := by cases abs_cases (k₁ a₀ - k₂ a₀) <;> omega
    exact_mod_cast hz
  have h1 : (2 * c) ^ 2 ≤ (c * |(k₁ a₀ : ℝ) - (k₂ a₀ : ℝ)|) ^ 2 := by rw [mul_comm 2 c]; gcongr
  have h2 : (c * |(k₁ a₀ : ℝ) - (k₂ a₀ : ℝ)|) ^ 2 = (c * (k₁ a₀ : ℝ) - c * (k₂ a₀ : ℝ)) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  exact disjoint_shiftCylinderClosed_of_lt_dist <| lt_of_lt_of_le (by nlinarith) <|
    (h1.trans_eq h2).trans <| Finset.single_le_sum
      (f := fun a ↦ (c * (k₁ a : ℝ) - c * (k₂ a : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a₀)

/-- Distinct even integer tuples `k₁ ≠ k₂` generate disjoint shift cylinders around `k_a * π`
whenever `0 ≤ r < π`. -/
theorem disjoint_shiftCylinder_even_mul_pi {ν : ℕ} {k₁ k₂ : Fin ν → ℤ} (hne : k₁ ≠ k₂)
    (hk₁ : ∀ a, Even (k₁ a)) (hk₂ : ∀ a, Even (k₂ a)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi) :
    Disjoint (shiftCylinder ν (fun a ↦ (k₁ a : ℝ) * Real.pi) r)
      (shiftCylinder ν (fun a ↦ (k₂ a : ℝ) * Real.pi) r) := by
  simp_rw [mul_comm (_ : ℝ) Real.pi]
  exact (disjoint_shiftCylinderClosed_even_smul hne hk₁ hk₂ Real.pi_pos hr0 hr).mono
    (shiftCylinder_subset_shiftCylinderClosed _ _ _)
    (shiftCylinder_subset_shiftCylinderClosed _ _ _)

/-- Distinct even integer tuples `k₁ ≠ k₂` generate disjoint closed second-moment shift cylinders
around `(π / ν) * k_a` whenever `1 ≤ ν` and `0 ≤ r < π / ν`. -/
theorem disjoint_shiftCylinderClosed_even_div_nu {ν : ℕ} (hν : 1 ≤ ν) {k₁ k₂ : Fin ν → ℤ}
    (hne : k₁ ≠ k₂) (hk₁ : ∀ a, Even (k₁ a)) (hk₂ : ∀ a, Even (k₂ a)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < Real.pi / (ν : ℝ)) :
    Disjoint (shiftCylinderClosed ν (fun a ↦ (Real.pi / (ν : ℝ)) * (k₁ a : ℝ)) r)
      (shiftCylinderClosed ν (fun a ↦ (Real.pi / (ν : ℝ)) * (k₂ a : ℝ)) r) :=
  disjoint_shiftCylinderClosed_even_smul hne hk₁ hk₂
    (div_pos Real.pi_pos (Nat.cast_pos.mpr hν)) hr0 hr

/-- Finite box of all even zero-sum tuples `k : Fin ν → ℤ` in `[-2(ν - 1), 2(ν - 1)]^ν`. -/
noncomputable def evenZeroSumBox (ν : ℕ) : Finset (Fin ν → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin ν ↦
    Finset.Icc (-2 * ((ν - 1 : ℕ) : ℤ)) (2 * ((ν - 1 : ℕ) : ℤ))).filter
    fun k ↦ (∀ a, Even (k a)) ∧ ∑ a, k a = 0

/-- Unfolding lemma for `evenZeroSumBox`. -/
lemma evenZeroSumBox_def (ν : ℕ) :
    evenZeroSumBox ν = by
      classical
      exact (Fintype.piFinset fun _ : Fin ν ↦
        Finset.Icc (-2 * ((ν - 1 : ℕ) : ℤ)) (2 * ((ν - 1 : ℕ) : ℤ))).filter
        fun k ↦ (∀ a, Even (k a)) ∧ ∑ a, k a = 0 := rfl

@[simp, grind =]
theorem mem_evenZeroSumBox_iff {ν : ℕ} {k : Fin ν → ℤ} :
    k ∈ evenZeroSumBox ν ↔
      (∀ a, |k a| ≤ 2 * ((ν - 1 : ℕ) : ℤ)) ∧ (∀ a, Even (k a)) ∧ ∑ a, k a = 0 := by
  classical
  rw [evenZeroSumBox_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le, neg_mul]

/-- Every admissible first-moment tuple lies in `evenZeroSumBox ν`. -/
theorem admissibleEvenTuples_subset_evenZeroSumBox (ν : ℕ) :
    admissibleEvenTuples ν ⊆ evenZeroSumBox ν := by
  intro k hk; have hk' := mem_admissibleEvenTuples_iff.mp hk; have := hk'.pos
  exact mem_evenZeroSumBox_iff.mpr ⟨fun a ↦ by have := hk'.abs_le_two_mul_sub_two a; omega,
    hk'.even, hk'.sum_eq_zero⟩

/-- Any even zero-sum tuple whose closed shift cylinder of radius `r < 2 * π` (`0 ≤ r`, `1 ≤ ν`)
meets `fourierCube ν` must lie in `evenZeroSumBox ν`. -/
theorem mem_evenZeroSumBox_of_shiftCylinderClosed_nonempty {ν : ℕ} (hν : 1 ≤ ν)
    {k : Fin ν → ℤ} (heven : ∀ a, Even (k a)) (hsum : ∑ a, k a = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 2 * Real.pi)
    (hne : (shiftCylinderClosed ν (fun a ↦ (k a : ℝ) * Real.pi) r).Nonempty) :
    k ∈ evenZeroSumBox ν := by
  obtain ⟨x, hx_cube, hx_rad⟩ := hne; dsimp only at hx_rad
  refine mem_evenZeroSumBox_iff.mpr ⟨fun a ↦ ?_, heven, hsum⟩
  have hy_abs : |partDiffCoord ν x a| ≤ 2 * ((ν - 1 : ℕ) : ℝ) * Real.pi := by
    have heq : partDiffCoord ν x a = ∑ b ∈ Finset.univ.erase a, (x a - x b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, partDiffCoord_def,
        ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ a)]
      push_cast [hν]; ring
    rw [heq]
    calc
      |∑ b ∈ Finset.univ.erase a, (x a - x b)|
          ≤ ∑ b ∈ Finset.univ.erase a, |x a - x b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Finset.univ.erase a, (2 * Real.pi) := Finset.sum_le_sum fun b _ ↦ by
        have hxa := Set.mem_Icc.mp ((mem_fourierCube_iff.mp hx_cube) a)
        have hxb := Set.mem_Icc.mp ((mem_fourierCube_iff.mp hx_cube) b)
        rw [abs_le]; constructor <;> linarith
      _ = 2 * ((ν - 1 : ℕ) : ℝ) * Real.pi := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
  have hcoord : |partDiffCoord ν x a - (k a : ℝ) * Real.pi| ≤ r := by
    have hsq :=
      (Finset.single_le_sum (f := fun b ↦ (partDiffCoord ν x b - (k b : ℝ) * Real.pi) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans hx_rad
    nlinarith [sq_abs (partDiffCoord ν x a - (k a : ℝ) * Real.pi),
      abs_nonneg (partDiffCoord ν x a - (k a : ℝ) * Real.pi)]
  have htri : |(k a : ℝ)| * Real.pi ≤
      |partDiffCoord ν x a| + |partDiffCoord ν x a - (k a : ℝ) * Real.pi| := by
    have h1 := abs_sub_le ((k a : ℝ) * Real.pi) (partDiffCoord ν x a) 0
    rw [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_pos Real.pi_pos] at h1; linarith
  have hk_lt : |(k a : ℝ)| < 2 * ((ν - 1 : ℕ) : ℝ) + 2 :=
    (mul_lt_mul_iff_left₀ Real.pi_pos).mp (by linarith)
  have hk_int : |k a| < 2 * ((ν - 1 : ℕ) : ℤ) + 2 := by exact_mod_cast hk_lt
  obtain ⟨m, hm⟩ := heven a; cases abs_cases (k a) <;> omega

/-- Union of first-moment central cylinders over `evenZeroSumBox ν` of radius `log n / (M √n)`. -/
noncomputable def centralUnion (ν n M : ℕ) : Set (Fin ν → ℝ) :=
  ⋃ k ∈ evenZeroSumBox ν,
    shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi) (Real.log n / ((M : ℝ) * Real.sqrt n))

/-- Unfolding lemma for `centralUnion`. -/
lemma centralUnion_def (ν n M : ℕ) :
    centralUnion ν n M = ⋃ k ∈ evenZeroSumBox ν,
      shiftCylinder ν (fun a ↦ (k a : ℝ) * Real.pi) (Real.log n / ((M : ℝ) * Real.sqrt n)) := rfl

/-- `centralUnion ν n M` is measurable. -/
theorem measurableSet_centralUnion (ν n M : ℕ) : MeasurableSet (centralUnion ν n M) :=
  (evenZeroSumBox ν).measurableSet_biUnion fun _ _ ↦ measurableSet_shiftCylinder _ _ _

/-- `centralUnion ν n M` lies inside `fourierCube ν`. -/
theorem centralUnion_subset_fourierCube (ν n M : ℕ) : centralUnion ν n M ⊆ fourierCube ν :=
  Set.iUnion₂_subset fun _ _ ↦ shiftCylinder_subset_fourierCube _ _ _

/-- The origin lies in `centralUnion ν n M` whenever `2 ≤ n` and `1 ≤ M`. -/
theorem zero_mem_centralUnion (ν : ℕ) {n M : ℕ} (hn : 2 ≤ n) (hM : 1 ≤ M) :
    (0 : Fin ν → ℝ) ∈ centralUnion ν n M := by
  rw [centralUnion_def]
  have hk0 : (0 : Fin ν → ℤ) ∈ evenZeroSumBox ν :=
    mem_evenZeroSumBox_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ Even.zero, by simp⟩
  have hr : 0 < Real.log (n : ℝ) / ((M : ℝ) * Real.sqrt (n : ℝ)) :=
    div_pos (Real.log_pos (by exact_mod_cast hn))
      (mul_pos (Nat.cast_pos.mpr hM) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
  refine Set.mem_biUnion hk0 ?_
  simpa using zero_mem_shiftCylinder ν hr

/-- Canonical first-moment asymptotic main term for `𝔼[perfectPartitionCount ν n]` in the central
Gaussian regime. -/
noncomputable def firstMomentAsymptotic (ν n M : ℕ) : ℝ :=
  ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) *
    ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
      (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2))

/-- Unfolding lemma for `firstMomentAsymptotic`. -/
lemma firstMomentAsymptotic_def (ν n M : ℕ) :
    firstMomentAsymptotic ν n M =
      ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) *
        ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
          (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2)) := rfl

/-- `firstMomentAsymptotic ν n M` is strictly positive whenever `1 ≤ ν`, `1 ≤ n`, and `1 ≤ M`. -/
theorem firstMomentAsymptotic_pos {ν n M : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n) (hM : 1 ≤ M) :
    0 < firstMomentAsymptotic ν n M := by
  rw [firstMomentAsymptotic_def]
  have := Nat.cast_pos (α := ℝ).mpr hν; have := Nat.cast_pos (α := ℝ).mpr hn
  have := Nat.cast_pos (α := ℝ).mpr hM; have := secondMomentCoeff_pos hM
  positivity

/-- Finite box of even zero-sum tuples in `[-2ν^2, 2ν^2]^ν`. -/
noncomputable def secondMomentSingleBox (ν : ℕ) : Finset (Fin ν → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin ν ↦
    Finset.Icc (-2 * (ν : ℤ) ^ 2) (2 * (ν : ℤ) ^ 2)).filter
    fun k ↦ (∀ a, Even (k a)) ∧ ∑ a, k a = 0

/-- Unfolding lemma for `secondMomentSingleBox`. -/
lemma secondMomentSingleBox_def (ν : ℕ) :
    secondMomentSingleBox ν = by
      classical
      exact (Fintype.piFinset fun _ : Fin ν ↦
        Finset.Icc (-2 * (ν : ℤ) ^ 2) (2 * (ν : ℤ) ^ 2)).filter
        fun k ↦ (∀ a, Even (k a)) ∧ ∑ a, k a = 0 := rfl

@[simp, grind =]
theorem mem_secondMomentSingleBox_iff {ν : ℕ} {k : Fin ν → ℤ} :
    k ∈ secondMomentSingleBox ν ↔
      (∀ a, |k a| ≤ 2 * (ν : ℤ) ^ 2) ∧ (∀ a, Even (k a)) ∧ ∑ a, k a = 0 := by
  classical
  rw [secondMomentSingleBox_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le, neg_mul]

/-- Every admissible second-moment tuple lies in `secondMomentSingleBox ν`. -/
theorem secondMomentTuples_subset_secondMomentSingleBox (ν : ℕ) :
    secondMomentTuples ν ⊆ secondMomentSingleBox ν := by
  intro k hk
  have hk' := mem_secondMomentTuples_iff.mp hk
  exact mem_secondMomentSingleBox_iff.mpr ⟨hk'.abs_le_two_mul_sq, hk'.even, hk'.sum_eq_zero⟩

/-- Finite set of pairs `(k, κ)` of even zero-sum tuples in `[-2ν^2, 2ν^2]^ν` whose cross
differences `k a - κ b` are all divisible by `2 * ν`. -/
noncomputable def secondMomentPairBox (ν : ℕ) : Finset ((Fin ν → ℤ) × (Fin ν → ℤ)) := by
  classical
  exact (secondMomentSingleBox ν ×ˢ secondMomentSingleBox ν).filter
    fun p ↦ ∀ a b, (2 * (ν : ℤ)) ∣ (p.1 a - p.2 b)

/-- Unfolding lemma for `secondMomentPairBox`. -/
lemma secondMomentPairBox_def (ν : ℕ) :
    secondMomentPairBox ν = by
      classical
      exact (secondMomentSingleBox ν ×ˢ secondMomentSingleBox ν).filter
        fun p ↦ ∀ a b, (2 * (ν : ℤ)) ∣ (p.1 a - p.2 b) := rfl

@[simp, grind =]
theorem mem_secondMomentPairBox_iff {ν : ℕ} {p : (Fin ν → ℤ) × (Fin ν → ℤ)} :
    p ∈ secondMomentPairBox ν ↔
      p.1 ∈ secondMomentSingleBox ν ∧ p.2 ∈ secondMomentSingleBox ν ∧
        ∀ a b, (2 * (ν : ℤ)) ∣ (p.1 a - p.2 b) := by
  classical
  rw [secondMomentPairBox_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Product of closed thin cylinders around `(π / ν) k` and `(π / ν) κ` of radius
`log n / (M √n)`. -/
noncomputable def secondMomentCentralPair (ν n M : ℕ) (k κ : Fin ν → ℤ) :
    Set ((Fin ν → ℝ) × (Fin ν → ℝ)) :=
  shiftCylinderClosed ν (fun a ↦ (Real.pi / (ν : ℝ)) * (k a : ℝ))
      (Real.log n / ((M : ℝ) * Real.sqrt n)) ×ˢ
    shiftCylinderClosed ν (fun b ↦ (Real.pi / (ν : ℝ)) * (κ b : ℝ))
      (Real.log n / ((M : ℝ) * Real.sqrt n))

/-- Unfolding lemma for `secondMomentCentralPair`. -/
lemma secondMomentCentralPair_def (ν n M : ℕ) (k κ : Fin ν → ℤ) :
    secondMomentCentralPair ν n M k κ =
      shiftCylinderClosed ν (fun a ↦ (Real.pi / (ν : ℝ)) * (k a : ℝ))
          (Real.log n / ((M : ℝ) * Real.sqrt n)) ×ˢ
        shiftCylinderClosed ν (fun b ↦ (Real.pi / (ν : ℝ)) * (κ b : ℝ))
          (Real.log n / ((M : ℝ) * Real.sqrt n)) := rfl

/-- Union of all second-moment central cylinder pairs over `secondMomentPairBox ν`. -/
noncomputable def secondMomentCentralUnion (ν n M : ℕ) : Set ((Fin ν → ℝ) × (Fin ν → ℝ)) :=
  ⋃ p ∈ secondMomentPairBox ν, secondMomentCentralPair ν n M p.1 p.2

/-- Unfolding lemma for `secondMomentCentralUnion`. -/
lemma secondMomentCentralUnion_def (ν n M : ℕ) :
    secondMomentCentralUnion ν n M =
      ⋃ p ∈ secondMomentPairBox ν, secondMomentCentralPair ν n M p.1 p.2 := rfl

/-- `secondMomentCentralPair ν n M k κ` is measurable. -/
theorem measurableSet_secondMomentCentralPair (ν n M : ℕ) (k κ : Fin ν → ℤ) :
    MeasurableSet (secondMomentCentralPair ν n M k κ) :=
  (measurableSet_shiftCylinderClosed _ _ _).prod (measurableSet_shiftCylinderClosed _ _ _)

/-- `secondMomentCentralUnion ν n M` is measurable. -/
theorem measurableSet_secondMomentCentralUnion (ν n M : ℕ) :
    MeasurableSet (secondMomentCentralUnion ν n M) :=
  (secondMomentPairBox ν).measurableSet_biUnion fun p _ ↦
    measurableSet_secondMomentCentralPair ν n M p.1 p.2

/-- `secondMomentCentralPair ν n M k κ` lies inside `fourierCube ν ×ˢ fourierCube ν`. -/
theorem secondMomentCentralPair_subset (ν n M : ℕ) (k κ : Fin ν → ℤ) :
    secondMomentCentralPair ν n M k κ ⊆ fourierCube ν ×ˢ fourierCube ν :=
  Set.prod_mono (shiftCylinderClosed_subset_fourierCube _ _ _)
    (shiftCylinderClosed_subset_fourierCube _ _ _)

/-- `secondMomentCentralUnion ν n M` lies inside `fourierCube ν ×ˢ fourierCube ν`. -/
theorem secondMomentCentralUnion_subset (ν n M : ℕ) :
    secondMomentCentralUnion ν n M ⊆ fourierCube ν ×ˢ fourierCube ν :=
  Set.iUnion₂_subset fun p _ ↦ secondMomentCentralPair_subset ν n M p.1 p.2

/-- The origin pair `(0, 0)` lies in `secondMomentCentralUnion ν n M` for all `ν, n, M`. -/
theorem zero_mem_secondMomentCentralUnion (ν n M : ℕ) :
    ((0 : Fin ν → ℝ), (0 : Fin ν → ℝ)) ∈ secondMomentCentralUnion ν n M := by
  rw [secondMomentCentralUnion_def]
  have hk0 : (0 : Fin ν → ℤ) ∈ secondMomentSingleBox ν :=
    mem_secondMomentSingleBox_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ Even.zero, by simp⟩
  have hp0 : ((0 : Fin ν → ℤ), (0 : Fin ν → ℤ)) ∈ secondMomentPairBox ν :=
    mem_secondMomentPairBox_iff.mpr ⟨hk0, hk0, fun _ _ ↦ by simp⟩
  refine Set.mem_biUnion hp0 ?_
  rw [secondMomentCentralPair_def]
  exact ⟨by simpa using zero_mem_shiftCylinderClosed ν (Real.log n / ((M : ℝ) * Real.sqrt n)),
    by simpa using zero_mem_shiftCylinderClosed ν (Real.log n / ((M : ℝ) * Real.sqrt n))⟩

/-! ### Householder reflection, coordinate sandwich, and Gaussian cylinder bounds -/

/-- Upper bound `secondMomentCoeff M ≤ 1` for `1 ≤ M`. -/
theorem secondMomentCoeff_le_one {M : ℕ} (hM : 1 ≤ M) : secondMomentCoeff M ≤ 1 := by
  rw [secondMomentCoeff_eq hM, div_le_one (by positivity)]
  nlinarith [Nat.one_le_cast (α := ℝ).mpr hM]

private lemma abs_exp_neg_sub_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (-u)])]
  let g : ℝ → ℝ := fun x ↦ (1 - x) + x ^ 2 / 2 - Real.exp (-x)
  have hg' : ∀ x : ℝ, HasDerivAt g (Real.exp (-x) - (1 - x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    convert (h1.add h2).sub h3 using 1; ring
  have hmono : Monotone g := monotone_of_deriv_nonneg
    (fun x ↦ (hg' x).differentiableAt) fun x ↦ by
      rw [(hg' x).deriv]; linarith [Real.add_one_le_exp (-x)]
  have h0 : g 0 ≤ g u := hmono hu
  simp only [g, neg_zero, Real.exp_zero] at h0; linarith

private lemma norm_pow_sub_pow_le {z w : ℂ} {B : ℝ} (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B)
    (hB : 0 ≤ B) : ∀ n : ℕ, ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * B ^ (n - 1) * ‖z - w‖
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih : ‖z ^ (m + 1) - w ^ (m + 1)‖ ≤ ((m : ℝ) + 1) * B ^ m * ‖z - w‖ := by
      simpa using norm_pow_sub_pow_le hz hw hB (m + 1)
    calc
      ‖z ^ (m + 2) - w ^ (m + 2)‖ = ‖z * (z ^ (m + 1) - w ^ (m + 1)) + (z - w) * w ^ (m + 1)‖ :=
        congrArg norm (by ring)
      _ ≤ ‖z‖ * ‖z ^ (m + 1) - w ^ (m + 1)‖ + ‖z - w‖ * ‖w‖ ^ (m + 1) := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_pow]
      _ ≤ B * (((m : ℝ) + 1) * B ^ m * ‖z - w‖) + ‖z - w‖ * B ^ (m + 1) :=
        add_le_add (mul_le_mul hz ih (norm_nonneg _) hB)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _))
      _ = ((m + 2 : ℕ) : ℝ) * B ^ (m + 1) * ‖z - w‖ := by push_cast; ring

/-- Power-to-Gaussian comparison bound: if `W` approximates `1 - u` within `C * ρ ^ 3` for
`0 ≤ u ≤ ρ ^ 2` and `0 ≤ ρ ≤ 1 / 2`, then `W ^ n` approximates `exp (-n * u)` up to a
multiplicative factor controlled by `n * ρ ^ 3`. -/
theorem norm_pow_sub_exp_pow_le {W : ℂ} {u ρ C : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ ρ ^ 2)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (hC : 0 ≤ C)
    (hW : ‖W - ((1 - u : ℝ) : ℂ)‖ ≤ C * ρ ^ 3) (n : ℕ) :
    ‖W ^ n - (Real.exp (-(n : ℝ) * u) : ℂ)‖ ≤
      (2 * (C + 1 / 4) * ((n : ℝ) * ρ ^ 3) *
          Real.exp (2 * (C + 1 / 4) * ((n : ℝ) * ρ ^ 3))) * Real.exp (-(n : ℝ) * u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hE_half : 1 / 2 ≤ Real.exp (-u) := by
    have : u ≤ 1 / 4 := hu.trans (by nlinarith)
    linarith [Real.add_one_le_exp (-u)]
  have hE_pos : 0 < Real.exp (-u) := Real.exp_pos _
  let δ : ℝ := (C + 1 / 4) * ρ ^ 3
  have hδ0 : 0 ≤ δ := by positivity
  have hWE : ‖W - (Real.exp (-u) : ℂ)‖ ≤ δ := by
    have hexp_diff : ‖((1 - u : ℝ) : ℂ) - (Real.exp (-u) : ℂ)‖ ≤ (1 / 4) * ρ ^ 3 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact (abs_exp_neg_sub_one_sub_le hu0).trans
        (by nlinarith [pow_nonneg hρ0 3] : u ^ 2 / 2 ≤ (1 / 4) * ρ ^ 3)
    rw [show W - (Real.exp (-u) : ℂ) =
      (W - ((1 - u : ℝ) : ℂ)) + (((1 - u : ℝ) : ℂ) - (Real.exp (-u) : ℂ)) by ring]
    exact ((norm_add_le _ _).trans (add_le_add hW hexp_diff)).trans_eq (by simp [δ]; ring)
  let B : ℝ := Real.exp (-u) * Real.exp (2 * δ)
  have hW_norm : ‖W‖ ≤ B := by
    have h1 : ‖W‖ ≤ Real.exp (-u) + δ := by
      rw [show W = (Real.exp (-u) : ℂ) + (W - (Real.exp (-u) : ℂ)) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hE_pos.le]; linarith
    exact (h1.trans (by nlinarith : Real.exp (-u) + δ ≤ Real.exp (-u) * (1 + 2 * δ))).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * δ)]) hE_pos.le)
  have hE_norm : ‖(Real.exp (-u) : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_of_nonneg hE_pos.le]
    exact le_mul_of_one_le_right hE_pos.le (Real.one_le_exp (by positivity))
  rw [show (Real.exp (-(n : ℝ) * u) : ℂ) = (Real.exp (-u) : ℂ) ^ n by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring]
  have hBpow : B ^ (n - 1) ≤ 2 * Real.exp (-(n : ℝ) * u) * Real.exp (2 * (n : ℝ) * δ) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hle1 : ((n - 1 : ℕ) : ℝ) * (2 * δ) ≤ 2 * (n : ℝ) * δ := by
      nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le n 1)]
    have hle2 : Real.exp (((n - 1 : ℕ) : ℝ) * (-u)) ≤ 2 * Real.exp (-(n : ℝ) * u) := by
      rw [show Real.exp (-(n : ℝ) * u) = Real.exp (((n - 1 : ℕ) : ℝ) * (-u)) * Real.exp (-u) by
        rw [← Real.exp_add]; congr 1; push_cast [hn]; ring]
      nlinarith [Real.exp_pos (((n - 1 : ℕ) : ℝ) * (-u))]
    exact (mul_le_mul hle2 (Real.exp_le_exp.mpr hle1) (by positivity) (by positivity)).trans_eq
      (by ring)
  calc
    ‖W ^ n - (Real.exp (-u) : ℂ) ^ n‖
        ≤ (n : ℝ) * B ^ (n - 1) * ‖W - (Real.exp (-u) : ℂ)‖ :=
      norm_pow_sub_pow_le hW_norm hE_norm (by positivity) n
    _ ≤ (n : ℝ) * (2 * Real.exp (-(n : ℝ) * u) * Real.exp (2 * (n : ℝ) * δ)) * δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hBpow (Nat.cast_nonneg n)) hWE
        (norm_nonneg _) (by positivity)
    _ = (2 * (C + 1 / 4) * ((n : ℝ) * ρ ^ 3) *
          Real.exp (2 * (C + 1 / 4) * ((n : ℝ) * ρ ^ 3))) * Real.exp (-(n : ℝ) * u) := by
      simp only [δ]; ring_nf

private def consReal {d : ℕ} (t : ℝ) (z : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  @Fin.cons d (fun _ ↦ ℝ) t z

private noncomputable def reflVec (d : ℕ) : Fin (d + 1) → ℝ :=
  fun a ↦ (if a = 0 then 1 else 0) + (Real.sqrt (d + 1 : ℝ))⁻¹

private lemma sum_sq_reflVec (d : ℕ) :
    ∑ a : Fin (d + 1), (reflVec d a) ^ 2 = 2 * (1 + (Real.sqrt (d + 1 : ℝ))⁻¹) := by
  have hs_pos : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : (Real.sqrt (d + 1 : ℝ)) ^ 2 = (d + 1 : ℝ) := Real.sq_sqrt (by positivity)
  rw [Fin.sum_univ_succ]
  simp only [reflVec, ↓reduceIte, Fin.succ_ne_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hs_pos.ne']; nlinarith

private lemma sum_reflVec (d : ℕ) :
    ∑ a : Fin (d + 1), reflVec d a =
      Real.sqrt (d + 1 : ℝ) * (1 + (Real.sqrt (d + 1 : ℝ))⁻¹) := by
  have hs_pos : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : (Real.sqrt (d + 1 : ℝ)) ^ 2 = (d + 1 : ℝ) := Real.sq_sqrt (by positivity)
  rw [Fin.sum_univ_succ]
  simp only [reflVec, ↓reduceIte, Fin.succ_ne_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hs_pos.ne']; nlinarith

private noncomputable def householderMap (d : ℕ) :
    (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun y a :=
    ((∑ b : Fin (d + 1), reflVec d b * y b) / (1 + (Real.sqrt (d + 1 : ℝ))⁻¹)) * reflVec d a - y a
  map_add' x y := by
    ext a; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]; ring
  map_smul' c x := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show ∑ b : Fin (d + 1), reflVec d b * (c * x b) =
      c * ∑ b : Fin (d + 1), reflVec d b * x b by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma householderMap_involutive (d : ℕ) (y : Fin (d + 1) → ℝ) :
    householderMap d (householderMap d y) = y := by
  have hden : 0 < 1 + (Real.sqrt (d + 1 : ℝ))⁻¹ := by positivity
  let c : ℝ := (∑ b : Fin (d + 1), reflVec d b * y b) / (1 + (Real.sqrt (d + 1 : ℝ))⁻¹)
  have hinner : ∑ b : Fin (d + 1), reflVec d b * (householderMap d y b) =
      c * (1 + (Real.sqrt (d + 1 : ℝ))⁻¹) := by
    change ∑ b : Fin (d + 1), reflVec d b * (c * reflVec d b - y b) = _
    have h1 : ∑ b : Fin (d + 1), reflVec d b * (c * reflVec d b - y b) =
        c * (∑ b : Fin (d + 1), (reflVec d b) ^ 2) - ∑ b : Fin (d + 1), reflVec d b * y b := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, sum_sq_reflVec]
    linarith [div_mul_cancel₀ (∑ b : Fin (d + 1), reflVec d b * y b) hden.ne']
  ext a
  change ((∑ b : Fin (d + 1), reflVec d b * householderMap d y b) /
      (1 + (Real.sqrt (d + 1 : ℝ))⁻¹)) * reflVec d a - (c * reflVec d a - y a) = y a
  rw [hinner, mul_div_cancel_right₀ _ hden.ne']; ring

private lemma sum_sq_householderMap (d : ℕ) (y : Fin (d + 1) → ℝ) :
    ∑ a : Fin (d + 1), (householderMap d y a) ^ 2 = ∑ a : Fin (d + 1), (y a) ^ 2 := by
  have hden : 0 < 1 + (Real.sqrt (d + 1 : ℝ))⁻¹ := by positivity
  let c : ℝ := (∑ b : Fin (d + 1), reflVec d b * y b) / (1 + (Real.sqrt (d + 1 : ℝ))⁻¹)
  have hc_mul : ∑ b : Fin (d + 1), reflVec d b * y b = c * (1 + (Real.sqrt (d + 1 : ℝ))⁻¹) :=
    (div_mul_cancel₀ _ hden.ne').symm
  calc
    ∑ a : Fin (d + 1), (householderMap d y a) ^ 2
        = ∑ a : Fin (d + 1), (c ^ 2 * (reflVec d a) ^ 2 - 2 * c * (reflVec d a * y a) +
            (y a) ^ 2) := Finset.sum_congr rfl fun a _ ↦ by
          change (c * reflVec d a - y a) ^ 2 = _; ring
    _ = c ^ 2 * (∑ a, (reflVec d a) ^ 2) - 2 * c * (∑ a, reflVec d a * y a) + ∑ a, (y a) ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ a : Fin (d + 1), (y a) ^ 2 := by rw [sum_sq_reflVec, hc_mul]; ring

private lemma sum_householderMap (d : ℕ) (y : Fin (d + 1) → ℝ) :
    ∑ a : Fin (d + 1), householderMap d y a = Real.sqrt (d + 1 : ℝ) * y 0 := by
  have hs_pos : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 1 + (Real.sqrt (d + 1 : ℝ))⁻¹ := by positivity
  let c : ℝ := (∑ b : Fin (d + 1), reflVec d b * y b) / (1 + (Real.sqrt (d + 1 : ℝ))⁻¹)
  change ∑ a : Fin (d + 1), (c * reflVec d a - y a) = _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_reflVec]
  have hc_cancel : c * (Real.sqrt (d + 1 : ℝ) * (1 + (Real.sqrt (d + 1 : ℝ))⁻¹)) =
      Real.sqrt (d + 1 : ℝ) * ∑ b : Fin (d + 1), reflVec d b * y b := by
    simp only [c]; field_simp [hden.ne']
  rw [hc_cancel, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [reflVec, ↓reduceIte, Fin.succ_ne_zero, zero_add, ← Finset.mul_sum]
  field_simp [hs_pos.ne']; ring

private lemma householderMap_single_zero (d : ℕ) (t : ℝ) (a : Fin (d + 1)) :
    householderMap d (consReal t 0) a = t / Real.sqrt (d + 1 : ℝ) := by
  have hden : 0 < 1 + (Real.sqrt (d + 1 : ℝ))⁻¹ := by positivity
  have hsum : ∑ b : Fin (d + 1), reflVec d b * consReal t 0 b =
      t * (1 + (Real.sqrt (d + 1 : ℝ))⁻¹) := by
    rw [Fin.sum_univ_succ]; simp [consReal, reflVec, mul_comm]
  change ((∑ b : Fin (d + 1), reflVec d b * consReal t 0 b) /
      (1 + (Real.sqrt (d + 1 : ℝ))⁻¹)) * reflVec d a - consReal t 0 a = _
  rw [hsum, mul_div_cancel_right₀ _ hden.ne']
  refine Fin.cases (by simp [consReal, reflVec, div_eq_mul_inv]; ring)
    (fun i ↦ by simp [consReal, reflVec, div_eq_mul_inv]) a

private noncomputable def cylEquiv (d : ℕ) (v : Fin (d + 1) → ℝ) :
    (Fin (d + 1) → ℝ) ≃ᵐ (Fin (d + 1) → ℝ) where
  toFun y a := ((d + 1 : ℝ))⁻¹ * (v a + householderMap d y a)
  invFun x := householderMap d (fun a ↦ (d + 1 : ℝ) * x a - v a)
  left_inv y := by
    have hd : (d + 1 : ℝ) ≠ 0 := by positivity
    dsimp only
    rw [show (fun a ↦ (d + 1 : ℝ) * (((d + 1 : ℝ))⁻¹ * (v a + householderMap d y a)) - v a) =
      householderMap d y by ext a; rw [mul_inv_cancel_left₀ hd]; ring, householderMap_involutive]
  right_inv x := by
    have hd : (d + 1 : ℝ) ≠ 0 := by positivity
    ext a; dsimp only; rw [householderMap_involutive]; field_simp [hd]; ring
  measurable_toFun := Continuous.measurable (continuous_pi fun a ↦
    continuous_const.mul (continuous_const.add
      ((continuous_apply a).comp (householderMap d).continuous_of_finiteDimensional)))
  measurable_invFun := Continuous.measurable
    ((householderMap d).continuous_of_finiteDimensional.comp (continuous_pi fun a ↦
      (continuous_const.mul (continuous_apply a)).sub continuous_const))

private lemma setIntegral_cylEquiv (d : ℕ) (v : Fin (d + 1) → ℝ) (S : Set (Fin (d + 1) → ℝ))
    (g : (Fin (d + 1) → ℝ) → ℝ) :
    ∫ x in S, g x =
      ((d + 1 : ℝ) ^ (d + 1))⁻¹ * ∫ y in (cylEquiv d v) ⁻¹' S, g (cylEquiv d v y) := by
  let L : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := ((d + 1 : ℝ))⁻¹ • householderMap d
  have hH_det_sq : (LinearMap.det (householderMap d)) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp,
      show (householderMap d).comp (householderMap d) = LinearMap.id from
        LinearMap.ext (householderMap_involutive d), LinearMap.det_id]
  have hH_abs : |LinearMap.det (householderMap d)| = 1 := by
    rcases sq_eq_one_iff.mp hH_det_sq with h | h <;> simp [h]
  have hL_det : LinearMap.det L =
      (((d + 1 : ℝ))⁻¹) ^ (d + 1) * LinearMap.det (householderMap d) := by simp [L]
  have hL_abs_inv : |(LinearMap.det L)⁻¹| = (d + 1 : ℝ) ^ (d + 1) := by
    rw [hL_det, abs_inv, abs_mul, hH_abs, mul_one, abs_pow,
      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < d + 1)), inv_pow, inv_inv]
  have hL_ne : LinearMap.det L ≠ 0 := by
    rw [hL_det]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by positivity)))
      (fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hH_det_sq; norm_num at hH_det_sq)
  have hmap_L : Measure.map L volume = ENNReal.ofReal ((d + 1 : ℝ) ^ (d + 1)) • volume := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hL_ne, hL_abs_inv]
  have he_eq : (cylEquiv d v : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) =
      (fun z ↦ z + ((d + 1 : ℝ))⁻¹ • v) ∘ L := by ext y a; simp [cylEquiv, L, mul_add, add_comm]
  have hmap_e : Measure.map (cylEquiv d v) volume =
      ENNReal.ofReal ((d + 1 : ℝ) ^ (d + 1)) • volume := by
    rw [he_eq, ← Measure.map_map (measurable_add_const _)
      L.continuous_of_finiteDimensional.measurable, hmap_L]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (measurable_add_const _) hA, smul_apply,
      ← Measure.map_apply (measurable_add_const _) hA,
      (measurePreserving_add_right volume (((d + 1 : ℝ))⁻¹ • v)).map_eq, smul_apply]
  have h_eq := setIntegral_map_equiv (μ := volume) (cylEquiv d v) g S
  rw [hmap_e, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h_eq
  rw [← h_eq, inv_mul_cancel_left₀ (by positivity : (d + 1 : ℝ) ^ (d + 1) ≠ 0)]

private lemma cylEquiv_cons_apply (d : ℕ) (v : Fin (d + 1) → ℝ) (t : ℝ) (z : Fin d → ℝ)
    (a : Fin (d + 1)) :
    cylEquiv d v (consReal t z) a =
      ((d + 1 : ℝ))⁻¹ *
        (t / Real.sqrt (d + 1 : ℝ) + v a + householderMap d (consReal 0 z) a) := by
  have hcons : consReal t z = consReal t 0 + consReal 0 z := by
    ext b; refine Fin.cases ?_ (fun i ↦ ?_) b <;> simp [consReal]
  change ((d + 1 : ℝ))⁻¹ * (v a + householderMap d (consReal t z) a) = _
  rw [hcons, map_add, Pi.add_apply, householderMap_single_zero]; ring

private lemma sum_sq_partDiffCoord_cylEquiv_sub (d : ℕ) {v : Fin (d + 1) → ℝ}
    (hv : ∑ a : Fin (d + 1), v a = 0) (t : ℝ) (z : Fin d → ℝ) :
    ∑ a : Fin (d + 1), (partDiffCoord (d + 1) (cylEquiv d v (consReal t z)) a - v a) ^ 2 =
      ∑ i : Fin d, (z i) ^ 2 := by
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  have hs_pos : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : (Real.sqrt (d + 1 : ℝ)) ^ 2 = (d + 1 : ℝ) := Real.sq_sqrt (by positivity)
  have hsum_x : ∑ b : Fin (d + 1), cylEquiv d v (consReal t z) b =
      t / Real.sqrt (d + 1 : ℝ) := by
    simp only [cylEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ← Finset.mul_sum,
      Finset.sum_add_distrib, hv, zero_add, sum_householderMap, consReal, Fin.cons_zero]
    field_simp [hd, hs_pos.ne']; rw [hs_sq]
  have hcoord : ∀ a, partDiffCoord (d + 1) (cylEquiv d v (consReal t z)) a - v a =
      householderMap d (consReal 0 z) a := fun a ↦ by
    rw [partDiffCoord_def, hsum_x, cylEquiv_cons_apply,
      show (↑(d + 1) : ℝ) = (d + 1 : ℝ) by push_cast; rfl, mul_inv_cancel_left₀ hd]; ring
  simp_rw [hcoord]; rw [sum_sq_householderMap, Fin.sum_univ_succ]; simp [consReal]

/-- Minimum coordinate of a real shift vector `v : Fin (d + 1) → ℝ`. -/
noncomputable def shiftMinReal {d : ℕ} (v : Fin (d + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty v

/-- Unfolding lemma for `shiftMinReal`. -/
lemma shiftMinReal_def {d : ℕ} (v : Fin (d + 1) → ℝ) :
    shiftMinReal v = Finset.univ.inf' Finset.univ_nonempty v := rfl

/-- Maximum coordinate of a real shift vector `v : Fin (d + 1) → ℝ`. -/
noncomputable def shiftMaxReal {d : ℕ} (v : Fin (d + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

/-- Unfolding lemma for `shiftMaxReal`. -/
lemma shiftMaxReal_def {d : ℕ} (v : Fin (d + 1) → ℝ) :
    shiftMaxReal v = Finset.univ.sup' Finset.univ_nonempty v := rfl

/-- Real parameter-interval width `2 * π * (d + 1) - (shiftMaxReal v - shiftMinReal v)` of the
line segment `partDiffCoord (d + 1) x = v` inside `fourierCube (d + 1)`. -/
noncomputable def gapReal {d : ℕ} (v : Fin (d + 1) → ℝ) : ℝ :=
  2 * Real.pi * (d + 1 : ℝ) - (shiftMaxReal v - shiftMinReal v)

/-- Unfolding lemma for `gapReal`. -/
lemma gapReal_def {d : ℕ} (v : Fin (d + 1) → ℝ) :
    gapReal v = 2 * Real.pi * (d + 1 : ℝ) - (shiftMaxReal v - shiftMinReal v) := rfl

private lemma abs_householderMap_cons_zero_le (d : ℕ) {z : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hz : ∑ i : Fin d, (z i) ^ 2 ≤ r ^ 2) (a : Fin (d + 1)) :
    |householderMap d (consReal 0 z) a| ≤ r := by
  have hsq : (householderMap d (consReal 0 z) a) ^ 2 ≤ r ^ 2 := by
    refine (Finset.single_le_sum (f := fun b ↦ (householderMap d (consReal 0 z) b) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans ?_
    rw [sum_sq_householderMap, Fin.sum_univ_succ]; simpa [consReal] using hz
  nlinarith [sq_abs (householderMap d (consReal 0 z) a),
    abs_nonneg (householderMap d (consReal 0 z) a)]

private lemma mem_outer_Icc_of_shiftCylinderClosed (d : ℕ) {v : Fin (d + 1) → ℝ}
    (hv : ∑ a : Fin (d + 1), v a = 0) {r : ℝ} (hr : 0 ≤ r) {t : ℝ} {z : Fin d → ℝ}
    (hx : cylEquiv d v (consReal t z) ∈ shiftCylinderClosed (d + 1) v r) :
    t ∈ Set.Icc
      (Real.sqrt (d + 1 : ℝ) * (-Real.pi * (d + 1 : ℝ) - shiftMinReal v - r))
      (Real.sqrt (d + 1 : ℝ) * (Real.pi * (d + 1 : ℝ) - shiftMaxReal v + r)) := by
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  have hs_pos : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hz : ∑ i : Fin d, (z i) ^ 2 ≤ r ^ 2 := by
    simpa only [sum_sq_partDiffCoord_cylEquiv_sub d hv t z] using hx.2
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  obtain ⟨a₂, _, ha₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have hc₁ := (mem_fourierCube_iff.mp hx.1) a₁; have hc₂ := (mem_fourierCube_iff.mp hx.1) a₂
  rw [cylEquiv_cons_apply, Set.mem_Icc] at hc₁ hc₂
  have hw₁ := (abs_le.mp (abs_householderMap_cons_zero_le d hr hz a₁)).2
  have hw₂ := (abs_le.mp (abs_householderMap_cons_zero_le d hr hz a₂)).1
  have hlo : -Real.pi * (d + 1 : ℝ) - shiftMinReal v - r ≤ t / Real.sqrt (d + 1 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hc₁.1 hd_pos.le
    rw [mul_inv_cancel_left₀ hd_pos.ne'] at this; change shiftMinReal v = v a₁ at ha₁; linarith
  have hhi : t / Real.sqrt (d + 1 : ℝ) ≤ Real.pi * (d + 1 : ℝ) - shiftMaxReal v + r := by
    have := mul_le_mul_of_nonneg_left hc₂.2 hd_pos.le
    rw [mul_inv_cancel_left₀ hd_pos.ne'] at this; change shiftMaxReal v = v a₂ at ha₂; linarith
  exact ⟨(le_div_iff₀' hs_pos).mp hlo, (div_le_iff₀' hs_pos).mp hhi⟩

private lemma mem_shiftCylinder_of_inner_box {d : ℕ} (hd1 : 1 ≤ d) {v : Fin (d + 1) → ℝ}
    (hv : ∑ a : Fin (d + 1), v a = 0) {r : ℝ} (hr : 0 < r) {t : ℝ} {z : Fin d → ℝ}
    (ht : t ∈ Set.Icc
      (Real.sqrt (d + 1 : ℝ) * (-Real.pi * (d + 1 : ℝ) - shiftMinReal v + r))
      (Real.sqrt (d + 1 : ℝ) * (Real.pi * (d + 1 : ℝ) - shiftMaxReal v - r)))
    (hz : z ∈ Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-r / Real.sqrt d) (r / Real.sqrt d)) :
    cylEquiv d v (consReal t z) ∈ shiftCylinder (d + 1) v r := by
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  have hs_pos : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hz_lt : ∑ i : Fin d, (z i) ^ 2 < r ^ 2 := by
    have hterm : ∀ i : Fin d, (z i) ^ 2 < r ^ 2 / (d : ℝ) := fun i ↦ by
      have hi := Set.mem_Ioo.mp (hz i (Set.mem_univ i))
      have habs : |z i| < r / Real.sqrt d := abs_lt.mpr ⟨by rw [← neg_div]; exact hi.1, hi.2⟩
      have hsq : (z i) ^ 2 < (r / Real.sqrt d) ^ 2 := by rw [← sq_abs (z i)]; gcongr
      rwa [div_pow, Real.sq_sqrt hd0.le] at hsq
    refine (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd1⟩, Finset.mem_univ _⟩ fun i _ ↦ hterm i).trans_eq
      ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hd0.ne']
  refine ⟨mem_fourierCube_iff.mpr fun a ↦ ?_, ?_⟩
  · rw [cylEquiv_cons_apply, inv_mul_eq_div, Set.mem_Icc]
    have ht_lo := (le_div_iff₀' hs_pos).mpr ht.1; have ht_hi := (div_le_iff₀' hs_pos).mpr ht.2
    have hv_lo : shiftMinReal v ≤ v a := Finset.inf'_le v (Finset.mem_univ a)
    have hv_hi : v a ≤ shiftMaxReal v := Finset.le_sup' v (Finset.mem_univ a)
    have hw := abs_le.mp (abs_householderMap_cons_zero_le d hr.le hz_lt.le a)
    exact ⟨(le_div_iff₀ hd_pos).mpr (by linarith), (div_le_iff₀ hd_pos).mpr (by linarith)⟩
  · rwa [sum_sq_partDiffCoord_cylEquiv_sub d hv t z]

/-- Gaussian upper bound on `shiftCylinderClosed (d + 1) v r` when `∑ a, v a = 0`. -/
theorem setIntegral_shiftCylinderClosed_exp_le (d : ℕ) {v : Fin (d + 1) → ℝ}
    (hv : ∑ a : Fin (d + 1), v a = 0) {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    ∫ x in shiftCylinderClosed (d + 1) v r,
        Real.exp (-α * ∑ a : Fin (d + 1), (partDiffCoord (d + 1) x a - v a) ^ 2) ≤
      ((d + 1 : ℝ) ^ (d + 1))⁻¹ *
        (Real.sqrt (d + 1 : ℝ) * max (gapReal v + 2 * r) 0) * (Real.sqrt (Real.pi / α)) ^ d := by
  rw [setIntegral_cylEquiv d v]
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hmap₀ : Measure.map e₀.symm volume = volume :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) 0).symm.map_eq
  have he₀_symm : ∀ p : ℝ × (Fin d → ℝ), e₀.symm p = consReal p.1 p.2 := fun p ↦ by
    ext a; refine Fin.cases ?_ (fun i ↦ ?_) a <;> simp [e₀, consReal]
  let S' := (cylEquiv d v) ⁻¹' shiftCylinderClosed (d + 1) v r
  have h1 := setIntegral_map_equiv (μ := volume) e₀.symm
    (fun y ↦ Real.exp (-α * ∑ a, (partDiffCoord (d + 1) (cylEquiv d v y) a - v a) ^ 2)) S'
  rw [hmap₀] at h1
  change ((d + 1 : ℝ) ^ (d + 1))⁻¹ *
    (∫ y in S', Real.exp (-α * ∑ a, (partDiffCoord (d + 1) (cylEquiv d v y) a - v a) ^ 2)) ≤ _
  rw [h1]
  let a_out := Real.sqrt (d + 1 : ℝ) * (-Real.pi * (d + 1 : ℝ) - shiftMinReal v - r)
  let b_out := Real.sqrt (d + 1 : ℝ) * (Real.pi * (d + 1 : ℝ) - shiftMaxReal v + r)
  have hsub : e₀.symm ⁻¹' S' ⊆ Set.Icc a_out b_out ×ˢ Set.univ := fun p hp ↦ by
    rw [Set.mem_preimage, he₀_symm] at hp
    exact ⟨mem_outer_Icc_of_shiftCylinderClosed d hv hr hp, trivial⟩
  have hfun : ∀ p : ℝ × (Fin d → ℝ),
      Real.exp (-α * ∑ a, (partDiffCoord (d + 1) (cylEquiv d v (e₀.symm p)) a - v a) ^ 2) =
        (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ∏ i : Fin d, Real.exp (-α * (p.2 i) ^ 2) := fun p ↦ by
    rw [he₀_symm, sum_sq_partDiffCoord_cylEquiv_sub d hv, one_mul, ← Real.exp_sum, Finset.mul_sum]
  simp_rw [hfun]
  have hint_prod : IntegrableOn
      (fun p : ℝ × (Fin d → ℝ) ↦
        (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ∏ i : Fin d, Real.exp (-α * (p.2 i) ^ 2))
      (Set.Icc a_out b_out ×ˢ Set.univ) volume := by
    rw [IntegrableOn, show (volume : Measure (ℝ × (Fin d → ℝ))) = volume.prod volume from rfl,
      ← Measure.prod_restrict, Measure.restrict_univ]
    have : Fact (volume (Set.Icc a_out b_out) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
    exact Integrable.mul_prod
      (integrable_const (μ := volume.restrict (Set.Icc a_out b_out)) (1 : ℝ))
      (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hα)
  have hmono := setIntegral_mono_set hint_prod
    (Filter.Eventually.of_forall fun _ ↦ by positivity) (Filter.Eventually.of_forall hsub)
  have heval : ∫ p in Set.Icc a_out b_out ×ˢ (Set.univ : Set (Fin d → ℝ)),
      (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ∏ i : Fin d, Real.exp (-α * (p.2 i) ^ 2) =
      (Real.sqrt (d + 1 : ℝ) * max (gapReal v + 2 * r) 0) * (Real.sqrt (Real.pi / α)) ^ d := by
    rw [show (volume : Measure (ℝ × (Fin d → ℝ))) = volume.prod volume from rfl,
      MeasureTheory.setIntegral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ))
        (g := fun z : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-α * (z i) ^ 2)), setIntegral_univ,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc,
      show b_out - a_out = Real.sqrt (d + 1 : ℝ) * (gapReal v + 2 * r) by
        simp only [a_out, b_out, gapReal]; ring]
    have hvol : (ENNReal.ofReal (Real.sqrt (d + 1 : ℝ) * (gapReal v + 2 * r))).toReal =
        Real.sqrt (d + 1 : ℝ) * max (gapReal v + 2 * r) 0 := by
      by_cases h0 : 0 ≤ gapReal v + 2 * r
      · rw [ENNReal.toReal_ofReal (by positivity), max_eq_left h0]
      · push Not at h0
        rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h0.le),
          ENNReal.toReal_zero, max_eq_right h0.le, mul_zero]
    rw [hvol, integral_fintype_prod_volume_eq_pow (f := fun u : ℝ ↦ Real.exp (-α * u ^ 2)),
      Fintype.card_fin, integral_gaussian]
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hmono.trans_eq heval) (by positivity)

/-- Gaussian lower bound on `shiftCylinder (d + 1) v r` via an inscribed hypercube when `1 ≤ d`,
`∑ a, v a = 0`, and `2 * r ≤ gapReal v`. -/
theorem le_setIntegral_shiftCylinder_exp {d : ℕ} (hd1 : 1 ≤ d) {v : Fin (d + 1) → ℝ}
    (hv : ∑ a : Fin (d + 1), v a = 0) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hgap : 2 * r ≤ gapReal v) :
    ((d + 1 : ℝ) ^ (d + 1))⁻¹ * (Real.sqrt (d + 1 : ℝ) * (gapReal v - 2 * r)) *
        (((Real.sqrt Real.pi)⁻¹ *
            ∫ s in Set.Ioo (-Real.sqrt (α / (d : ℝ)) * r) (Real.sqrt (α / (d : ℝ)) * r),
              Real.exp (-s ^ 2)) ^ d * (Real.sqrt (Real.pi / α)) ^ d) ≤
      ∫ x in shiftCylinder (d + 1) v r,
        Real.exp (-α * ∑ a : Fin (d + 1), (partDiffCoord (d + 1) x a - v a) ^ 2) := by
  rw [setIntegral_cylEquiv d v]
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hmap₀ : Measure.map e₀.symm volume = volume :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) 0).symm.map_eq
  have he₀_symm : ∀ p : ℝ × (Fin d → ℝ), e₀.symm p = consReal p.1 p.2 := fun p ↦ by
    ext a; refine Fin.cases ?_ (fun i ↦ ?_) a <;> simp [e₀, consReal]
  let S_open := (cylEquiv d v) ⁻¹' shiftCylinder (d + 1) v r
  have h1 := setIntegral_map_equiv (μ := volume) e₀.symm
    (fun y ↦ Real.exp (-α * ∑ a, (partDiffCoord (d + 1) (cylEquiv d v y) a - v a) ^ 2)) S_open
  rw [hmap₀] at h1
  change _ ≤ ((d + 1 : ℝ) ^ (d + 1))⁻¹ *
    (∫ y in S_open, Real.exp (-α * ∑ a, (partDiffCoord (d + 1) (cylEquiv d v y) a - v a) ^ 2))
  rw [h1]
  let a_in := Real.sqrt (d + 1 : ℝ) * (-Real.pi * (d + 1 : ℝ) - shiftMinReal v + r)
  let b_in := Real.sqrt (d + 1 : ℝ) * (Real.pi * (d + 1 : ℝ) - shiftMaxReal v - r)
  let a_out := Real.sqrt (d + 1 : ℝ) * (-Real.pi * (d + 1 : ℝ) - shiftMinReal v - r)
  let b_out := Real.sqrt (d + 1 : ℝ) * (Real.pi * (d + 1 : ℝ) - shiftMaxReal v + r)
  let C_in := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-r / Real.sqrt d) (r / Real.sqrt d)
  have hsub_in : Set.Icc a_in b_in ×ˢ C_in ⊆ e₀.symm ⁻¹' S_open := fun p hp ↦ by
    rw [Set.mem_preimage, he₀_symm]; exact mem_shiftCylinder_of_inner_box hd1 hv hr hp.1 hp.2
  have hsub_out : e₀.symm ⁻¹' S_open ⊆ Set.Icc a_out b_out ×ˢ Set.univ := fun p hp ↦ by
    rw [Set.mem_preimage, he₀_symm] at hp
    exact ⟨mem_outer_Icc_of_shiftCylinderClosed d hv hr.le
      (shiftCylinder_subset_shiftCylinderClosed _ _ _ hp), trivial⟩
  have hfun : ∀ p : ℝ × (Fin d → ℝ),
      Real.exp (-α * ∑ a, (partDiffCoord (d + 1) (cylEquiv d v (e₀.symm p)) a - v a) ^ 2) =
        (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ∏ i : Fin d, Real.exp (-α * (p.2 i) ^ 2) := fun p ↦ by
    rw [he₀_symm, sum_sq_partDiffCoord_cylEquiv_sub d hv, one_mul, ← Real.exp_sum, Finset.mul_sum]
  simp_rw [hfun]
  have hint_open : IntegrableOn
      (fun p : ℝ × (Fin d → ℝ) ↦
        (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ∏ i : Fin d, Real.exp (-α * (p.2 i) ^ 2))
      (e₀.symm ⁻¹' S_open) volume := by
    refine IntegrableOn.mono_set ?_ hsub_out
    rw [IntegrableOn, show (volume : Measure (ℝ × (Fin d → ℝ))) = volume.prod volume from rfl,
      ← Measure.prod_restrict, Measure.restrict_univ]
    have : Fact (volume (Set.Icc a_out b_out) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
    exact Integrable.mul_prod
      (integrable_const (μ := volume.restrict (Set.Icc a_out b_out)) (1 : ℝ))
      (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hα)
  have hmono := setIntegral_mono_set hint_open
    (Filter.Eventually.of_forall fun _ ↦ by positivity) (Filter.Eventually.of_forall hsub_in)
  have heval : ∫ p in Set.Icc a_in b_in ×ˢ C_in,
      (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ∏ i : Fin d, Real.exp (-α * (p.2 i) ^ 2) =
      (Real.sqrt (d + 1 : ℝ) * (gapReal v - 2 * r)) *
        (((Real.sqrt Real.pi)⁻¹ *
            ∫ s in Set.Ioo (-Real.sqrt (α / (d : ℝ)) * r) (Real.sqrt (α / (d : ℝ)) * r),
              Real.exp (-s ^ 2)) ^ d * (Real.sqrt (Real.pi / α)) ^ d) := by
    rw [show (volume : Measure (ℝ × (Fin d → ℝ))) = volume.prod volume from rfl,
      MeasureTheory.setIntegral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ))
        (g := fun z : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-α * (z i) ^ 2)), setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc,
      show b_in - a_in = Real.sqrt (d + 1 : ℝ) * (gapReal v - 2 * r) by
        simp only [a_in, b_in, gapReal]; ring,
      ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]
    congr 1
    have hpi : ∫ z in C_in, ∏ i : Fin d, Real.exp (-α * (z i) ^ 2) =
        (∫ u in Set.Ioo (-r / Real.sqrt d) (r / Real.sqrt d), Real.exp (-α * u ^ 2)) ^ d := by
      change ∫ z, (∏ i : Fin d, Real.exp (-α * (z i) ^ 2))
        ∂((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict C_in) = _
      rw [Measure.restrict_pi_pi,
        integral_fintype_prod_eq_pow (f := fun u : ℝ ↦ Real.exp (-α * u ^ 2)), Fintype.card_fin]
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have h1d : ∫ u in Set.Ioo (-r / Real.sqrt d) (r / Real.sqrt d), Real.exp (-α * u ^ 2) =
        ((Real.sqrt Real.pi)⁻¹ *
          ∫ s in Set.Ioo (-Real.sqrt (α / (d : ℝ)) * r) (Real.sqrt (α / (d : ℝ)) * r),
            Real.exp (-s ^ 2)) * Real.sqrt (Real.pi / α) := by
      have hfn : (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) =
          fun u : ℝ ↦ Real.exp (-(Real.sqrt α * u) ^ 2) := by
        ext u; rw [mul_pow, Real.sq_sqrt hα.le]; ring_nf
      have hR : Real.sqrt α * (r / Real.sqrt d) = Real.sqrt (α / (d : ℝ)) * r := by
        rw [Real.sqrt_div hα.le]; ring
      have hRn : Real.sqrt α * (-r / Real.sqrt d) = -Real.sqrt (α / (d : ℝ)) * r := by
        rw [Real.sqrt_div hα.le]; ring
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by
          have : 0 < r / Real.sqrt d := div_pos hr (Real.sqrt_pos.mpr hd0)
          rw [neg_div]; linarith), hfn,
        intervalIntegral.integral_comp_mul_left (Real.sqrt_pos.mpr hα).ne'
          (f := fun s ↦ Real.exp (-s ^ 2)), smul_eq_mul, hRn, hR,
        intervalIntegral.integral_of_le (by nlinarith [Real.sqrt_nonneg (α / d)]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, Real.sqrt_div Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hα).ne']
    rw [hpi, h1d, mul_pow]
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (heval ▸ hmono) (by positivity)

/-! ### Reusable Gaussian scaling and logarithmic limit lemmas -/

/-- Truncated one-dimensional Gaussian integral `∫_{-R}^R exp (-s^2) ds → √π` as `R → ∞`. -/
theorem tendsto_Ioo_exp_neg_sq :
    Tendsto (fun R : ℝ ↦ ∫ s in Set.Ioo (-R) R, Real.exp (-s ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
  have h1 : Real.sqrt Real.pi = ∫ s : ℝ, Real.exp (-s ^ 2) := by
    simpa using (integral_gaussian 1).symm
  rw [h1]
  simp_rw [← integral_indicator measurableSet_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ Real.exp (-s ^ 2))
    (Filter.Eventually.of_forall fun R ↦
      (((continuous_id.pow 2).neg.rexp).aestronglyMeasurable.indicator measurableSet_Ioo))
    (Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun s ↦
      (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (by positivity)))
    (by simpa using integrable_exp_neg_mul_sq (b := 1) one_pos)
    (Filter.Eventually.of_forall fun s ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop |s|] with R hR
  exact (Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨(abs_lt.mp hR).1, (abs_lt.mp hR).2⟩)
    (fun s : ℝ ↦ Real.exp (-s ^ 2))).symm

/-- Logarithmic decay `(log n)^3 / √n → 0` as `n → ∞`. -/
theorem tendsto_log_pow_three_div_sqrt_nat :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1728 * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul 1728
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ ?_)
    (Filter.Eventually.of_forall fun n ↦ ?_) hlim
  · rcases le_or_gt 1 n with hn | hn
    · exact div_nonneg (pow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) 3)
        (Real.sqrt_nonneg _)
    · interval_cases n; simp
  · rcases le_or_gt 1 n with hn | hn
    · have hx : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      have hlog : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ (1 / 12 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 12 : ℝ))
        rw [Real.log_rpow hx] at h; linarith
      calc
        (Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ)
            ≤ (12 * (n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 / (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hlog0 hlog 3) (by positivity)
        _ = 1728 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hx.le,
            mul_div_assoc, ← Real.rpow_sub hx]; norm_num
    · interval_cases n; simp

/-- Logarithmic decay `log n / √n → 0` as `n → ∞`. -/
theorem tendsto_log_div_sqrt_nat :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 12 * (n : ℝ) ^ (-(5 / 12 : ℝ))) atTop (𝓝 0) := by
    simpa using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 12)).comp
        tendsto_natCast_atTop_atTop).const_mul 12
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ ?_)
    (Filter.Eventually.of_forall fun n ↦ ?_) hlim
  · rcases le_or_gt 1 n with hn | hn
    · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (Real.sqrt_nonneg _)
    · interval_cases n; simp
  · rcases le_or_gt 1 n with hn | hn
    · have hx : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ (1 / 12 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 12 : ℝ))
        rw [Real.log_rpow hx] at h; linarith
      calc
        Real.log (n : ℝ) / Real.sqrt (n : ℝ)
            ≤ (12 * (n : ℝ) ^ (1 / 12 : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact div_le_div_of_nonneg_right hlog (by positivity)
        _ = 12 * (n : ℝ) ^ (-(5 / 12 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub hx]; norm_num
    · interval_cases n; simp

/-- Per-cylinder Gaussian asymptotic scale associated to an in-cube line-segment length `L`. -/
noncomputable def cylAsymptoticTerm (ν n M : ℕ) (L : ℝ) : ℝ :=
  ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) *
    (L / (2 * Real.pi *
      (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2)))

/-- Unfolding lemma for `cylAsymptoticTerm`. -/
lemma cylAsymptoticTerm_def (ν n M : ℕ) (L : ℝ) :
    cylAsymptoticTerm ν n M L =
      ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) *
        (L / (2 * Real.pi *
          (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2))) := rfl

/-- Exact algebraic simplification identifying the normalized `(d + 1)`-dimensional cylinder
Gaussian integral factor with `cylAsymptoticTerm (d + 1) n M (g / √(d + 1))`. -/
theorem gaussian_scale_eq_cylAsymptoticTerm {d n M : ℕ} (hd1 : 1 ≤ d) (hn : 1 ≤ n)
    (hM : 1 ≤ M) (g : ℝ) :
    ((2 * Real.pi) ^ (d + 1))⁻¹ *
      (((d + 1 : ℝ) ^ n) * ((((d + 1 : ℝ) ^ (d + 1))⁻¹ * (Real.sqrt (d + 1 : ℝ) * g)) *
        (Real.sqrt (Real.pi /
          (secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (d + 1 : ℝ))))) ^ d)) =
      cylAsymptoticTerm (d + 1) n M (g / Real.sqrt (d + 1 : ℝ)) := by
  have _ := hd1
  have hd_pos : (0 : ℝ) < d + 1 := by positivity
  have hs_pos : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < secondMomentCoeff M := secondMomentCoeff_pos hM
  let q : ℝ := 2 * Real.pi * (d + 1 : ℝ) * secondMomentCoeff M * (n : ℝ)
  have hq_pos : 0 < q := by positivity
  have hdiv : Real.pi / (secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (d + 1 : ℝ))) =
      (2 * Real.pi * (d + 1 : ℝ)) ^ 2 / (q * (M : ℝ) ^ 2) := by
    simp only [q]; field_simp [Real.pi_pos.ne', hd_pos.ne', hM_pos.ne', hn_pos.ne', hc_pos.ne']
  have hsqrt : Real.sqrt (Real.pi /
      (secondMomentCoeff M * (n : ℝ) * (M : ℝ) ^ 2 / (2 * (d + 1 : ℝ)))) =
      2 * Real.pi * (d + 1 : ℝ) / ((M : ℝ) * Real.sqrt q) := by
    rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul hq_pos.le, Real.sqrt_sq hM_pos.le, mul_comm (Real.sqrt q)]
  have hq_pow : (Real.sqrt q) ^ d = q ^ (((↑(d + 1) : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 1; push_cast; ring
  have hcast : (↑(d + 1) : ℝ) = (d + 1 : ℝ) := by push_cast; rfl
  rw [hsqrt, div_pow, mul_pow (2 * Real.pi) (d + 1 : ℝ) d, mul_pow (M : ℝ) (Real.sqrt q) d,
    hq_pow, cylAsymptoticTerm, Nat.add_sub_cancel]
  simp only [q, hcast]
  have h_sqrt_g : Real.sqrt (d + 1 : ℝ) * g = (d + 1 : ℝ) * (g / Real.sqrt (d + 1 : ℝ)) := by
    conv_rhs => arg 1; rw [← Real.sq_sqrt hd_pos.le]
    field_simp [hs_pos.ne']
  rw [h_sqrt_g, pow_succ (2 * Real.pi) d, pow_succ (d + 1 : ℝ) d]
  field_simp [Real.pi_pos.ne', hd_pos.ne', hM_pos.ne', (Real.rpow_pos_of_pos hq_pos _).ne']

/-- Formula for `gapReal` on a positively scaled integer tuple `fun a ↦ c * k a`. -/
theorem gapReal_mul_eq (d : ℕ) {k : Fin (d + 1) → ℤ} {c : ℝ} (hc : 0 < c) :
    gapReal (fun a ↦ c * (k a : ℝ)) = 2 * Real.pi * (d + 1 : ℝ) - c * (tupleRange k : ℝ) := by
  have hmin : shiftMinReal (fun a ↦ c * (k a : ℝ)) = c * (tupleMin k : ℝ) := by
    obtain ⟨a₀, ha₀⟩ := exists_eq_tupleMin (Nat.succ_pos d) k
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ a₀)).trans_eq (by simp [ha₀])) ?_
    exact (Finset.le_inf'_iff _ _).mpr fun a _ ↦
      mul_le_mul_of_nonneg_left (Int.cast_le.mpr (tupleMin_le k a)) hc.le
  have hmax : shiftMaxReal (fun a ↦ c * (k a : ℝ)) = c * (tupleMax k : ℝ) := by
    obtain ⟨a₀, ha₀⟩ := exists_eq_tupleMax (Nat.succ_pos d) k
    refine le_antisymm ?_
      ((Finset.le_sup' (fun a ↦ c * (k a : ℝ)) (Finset.mem_univ a₀)).trans_eq' (by simp [ha₀]))
    exact (Finset.sup'_le_iff _ _).mpr fun a _ ↦
      mul_le_mul_of_nonneg_left (Int.cast_le.mpr (le_tupleMax k a)) hc.le
  rw [gapReal, hmin, hmax, tupleRange_def]; push_cast; ring

/-- `uniformIccCharFun M` is invariant under shifts by integer multiples of `2 * π`. -/
theorem uniformIccCharFun_add_int_two_pi (M : ℕ) (z : ℝ) (m : ℤ) :
    uniformIccCharFun M (z + (m : ℝ) * (2 * Real.pi)) = uniformIccCharFun M z := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [show z + (((j : ℕ) : ℤ) + 1 : ℤ) * (2 * Real.pi) =
      (z + ((j : ℕ) : ℤ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
      uniformIccCharFun_add_two_pi, ih]
  | pred j ih =>
    have hsub : uniformIccCharFun M (z + (-((j : ℕ) : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi) =
        uniformIccCharFun M (z + (-((j : ℕ) : ℤ) : ℤ) * (2 * Real.pi)) := by
      congr 1; push_cast; ring
    rw [← uniformIccCharFun_add_two_pi M (z + (-((j : ℕ) : ℤ) - 1 : ℤ) * (2 * Real.pi)), hsub, ih]

/-- `uniformIccCharFun M` is invariant under shifts by even integer multiples of `π`. -/
theorem uniformIccCharFun_add_even_pi (M : ℕ) (y : ℝ) {k : ℤ} (hk : Even k) :
    uniformIccCharFun M ((k : ℝ) * Real.pi + y) = uniformIccCharFun M y := by
  obtain ⟨m, rfl⟩ := hk
  rw [show ((m + m : ℤ) : ℝ) * Real.pi + y = y + (m : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact uniformIccCharFun_add_int_two_pi M y m

/-- Nonnegativity of `log n / √n` for every natural number `n`. -/
theorem log_div_sqrt_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (Real.sqrt_nonneg _)

/-- Algebraic identity `n * (log n / √n)^3 = (log n)^3 / √n` for all `n : ℕ`. -/
theorem nat_mul_log_div_sqrt_cube (n : ℕ) :
    (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ^ 3 =
      (Real.log (n : ℝ)) ^ 3 / Real.sqrt (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    conv_lhs => arg 1; rw [← Real.sq_sqrt hn0.le]
    rw [div_pow]; field_simp [hs0.ne']

/-- Cubic `ℓ³` norm bound `∑ a, |ξ a|^3 ≤ ρ^3` from the Euclidean bound `∑ a, (ξ a)^2 ≤ ρ^2`. -/
theorem sum_abs_cube_le_of_sum_sq_le {ν : ℕ} {ξ : Fin ν → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsq : ∑ a : Fin ν, (ξ a) ^ 2 ≤ ρ ^ 2) : ∑ a : Fin ν, |ξ a| ^ 3 ≤ ρ ^ 3 := by
  have hterm : ∀ a : Fin ν, |ξ a| ^ 3 ≤ ρ * (ξ a) ^ 2 := fun a ↦ by
    have ha2 : (ξ a) ^ 2 ≤ ρ ^ 2 :=
      (Finset.single_le_sum (f := fun b ↦ (ξ b) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ a)).trans hsq
    have habs : |ξ a| ≤ ρ := by nlinarith [sq_abs (ξ a), abs_nonneg (ξ a)]
    calc
      |ξ a| ^ 3 = |ξ a| * |ξ a| ^ 2 := by ring
      _ = |ξ a| * (ξ a) ^ 2 := by rw [sq_abs]
      _ ≤ ρ * (ξ a) ^ 2 := mul_le_mul_of_nonneg_right habs (sq_nonneg _)
  exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans
    (by rw [← Finset.mul_sum]; nlinarith : ∑ a : Fin ν, ρ * (ξ a) ^ 2 ≤ ρ ^ 3)

end Papers.arxiv_2210_00656
