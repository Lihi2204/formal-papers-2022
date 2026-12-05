module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.DirectionalBorel
public import PaperLib.Analysis.Asymptotics.LaplaceMethod
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SymmetricGauss
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SymmetricGaussLog
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.IntegerOrder

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Formal Gevrey-1 Series, Borel Transform, and Resurgent Structure

This module formalizes Sections 7.2–7.3 (`Stokes2DToda-20220324f.tex`, lines 1338–1418) and
Appendix B.2 (Lemma B.1, lines 1920–1963) of `arXiv:2203.13142v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Directional Borel–Laplace resummation, modified
Bessel evaluation, and all-orders asymptotics live in `BorelResummation` and `BorelAsymptotics`.

## Main declarations

* `Papers.arxiv_2203_13142.lemma_aux_hg`: 1-to-1 paper recall of Lemma B.1 (`lemma:aux-hg`,
  `Stokes2DToda-20220324f.tex:1920–1929`), identifying the binomial series
  $\sum_{k \ge 0} \binom{-1/2}{k} \binom{m + k - 1/2}{2k} z^k$ on $|z| < 4$ with
  ${}_2F_1(\tfrac12 - m, \tfrac12 + m; 1; z/4)$.
* `Papers.arxiv_2203_13142.formalPhiCoeff`, `Papers.arxiv_2203_13142.formalPhiSeries`:
  coefficients and formal power series $\varphi_p^m(\zeta)$ (Eq. (7.17)).
* `Papers.arxiv_2203_13142.not_summable_formalPhiCoeff`,
  `Papers.arxiv_2203_13142.isGevreySeries_formalPhiCoeff`: nowhere-convergence (Remark 7.2)
  and Gevrey-$1$ growth of $\varphi_p^m$.
* `Papers.arxiv_2203_13142.borelPhi`,
  `Papers.arxiv_2203_13142.hasSum_borelTransform_formalPhiSeries`,
  `Papers.arxiv_2203_13142.not_summable_borelTransform_formalPhiSeries_at_sing`: Borel
  transform $\widehat{\varphi}_p^m(\chi)$ (Proposition 7.3, sharp open-disk convergence
  $|\chi| < |4 e^u / p|$ and boundary divergence counterexample at $\chi_p = 4 e^u / p$).
* `Papers.arxiv_2203_13142.resurgent_singularity_borelPhi`: logarithmic branch-point
  expansion of $\widehat{\varphi}_p^m(\chi_p + \xi)$ around $\chi_p = 4 e^u / p$ (Eq. (7.25)).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

/-! ### 1. Formal series `φ_p^m(ζ)` (`§7.2`, Eq. (7.17), Remark 7.2) -/

/-- `k`-th formal power series coefficient of `φ_p^m(ζ)` in powers of `ζ⁻¹` (Eq. (7.17)):
`(Γ(1/2 - k))⁻¹ * choose(m + k - 1/2, 2k) * (p / e^u)^k`. -/
@[expose] def formalPhiCoeff (u p : ℂ) (m : ℤ) (k : ℕ) : ℂ :=
  (Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)))⁻¹ *
    Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * (p / Complex.exp u) ^ k

/-- Unapplied definitional equation for `formalPhiCoeff`. -/
theorem formalPhiCoeff_def :
    formalPhiCoeff = fun (u p : ℂ) (m : ℤ) (k : ℕ) ↦
      (Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)))⁻¹ *
        Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * (p / Complex.exp u) ^ k :=
  rfl

/-- Pointwise evaluation formula for `formalPhiCoeff`. -/
@[simp] theorem formalPhiCoeff_apply (u p : ℂ) (m : ℤ) (k : ℕ) :
    formalPhiCoeff u p m k =
      (Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)))⁻¹ *
        Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * (p / Complex.exp u) ^ k :=
  rfl

/-- Formal power series `φ_p^m(ζ)` in powers of `ζ⁻¹` (Eq. (7.17)). -/
@[expose] def formalPhiSeries (u p : ℂ) (m : ℤ) : PowerSeries ℂ :=
  PowerSeries.mk (formalPhiCoeff u p m)

/-- Unapplied definitional equation for `formalPhiSeries`. -/
theorem formalPhiSeries_def :
    formalPhiSeries = fun (u p : ℂ) (m : ℤ) ↦ PowerSeries.mk (formalPhiCoeff u p m) :=
  rfl

/-- `k`-th coefficient of `formalPhiSeries u p m`. -/
@[simp] theorem coeff_formalPhiSeries (u p : ℂ) (m : ℤ) (k : ℕ) :
    PowerSeries.coeff k (formalPhiSeries u p m) = formalPhiCoeff u p m k :=
  PowerSeries.coeff_mk k (formalPhiCoeff u p m)

private lemma gamma_half_add_nat (k : ℕ) :
    Complex.Gamma ((1 / 2 : ℂ) + (k : ℂ)) =
      (ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, ascPochhammer_zero, Polynomial.eval_one, one_mul]
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, mul_right_comm, ← ih, Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one]
    · ring
    · intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma factorial_mul_ringChoose_neg_half (k : ℕ) :
    (k.factorial : ℂ) * Ring.choose (-1 / 2 : ℂ) k =
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) := by
  have hsmeval : ∀ n : ℕ, (descPochhammer ℤ n).smeval (-1 / 2 : ℂ) =
      (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (1 / 2 : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, ihn, ascPochhammer_succ_right,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
        pow_succ]
      simp only [nsmul_eq_mul]
      ring
  rw [Ring.choose_eq_smul, smul_eq_mul, hsmeval]
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk_ne]

private lemma inv_gamma_half_sub_nat (k : ℕ) :
    (Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)))⁻¹ =
      (k.factorial : ℂ) / (Real.sqrt Real.pi : ℂ) * Ring.choose (-1 / 2 : ℂ) k := by
  have href := Complex.Gamma_mul_Gamma_one_sub ((1 / 2 : ℂ) + (k : ℂ))
  have h1 : (1 : ℂ) - ((1 / 2 : ℂ) + (k : ℂ)) = (1 / 2 : ℂ) - (k : ℂ) := by ring
  have hsin : Complex.sin ((Real.pi : ℂ) * ((1 / 2 : ℂ) + (k : ℂ))) = (-1 : ℂ) ^ k := by
    have heq : (Real.pi : ℂ) * ((1 / 2 : ℂ) + (k : ℂ)) =
        (((k : ℝ) * Real.pi : ℝ) : ℂ) + (Real.pi : ℂ) / 2 := by push_cast; ring
    rw [heq, Complex.sin_add_pi_div_two, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast; rfl
  rw [h1, hsin] at href
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hsqrt_sq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsign : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hsign_sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hp_ne : ∀ n : ℕ, (ascPochhammer ℂ n).eval (1 / 2 : ℂ) ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
      refine mul_ne_zero ih fun h0 ↦ ?_
      have hre := congrArg Complex.re h0
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden_ne : (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) ≠ 0 :=
    mul_ne_zero hsign (hp_ne k)
  rw [div_mul_eq_mul_div, factorial_mul_ringChoose_neg_half, inv_eq_iff_eq_inv, inv_div,
    eq_div_iff hden_ne]
  have hmul : Complex.Gamma ((1 / 2 : ℂ) + (k : ℂ)) * Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)) =
      (-1 : ℂ) ^ k * (Real.pi : ℂ) := by
    rw [href, div_eq_iff hsign]
    calc (Real.pi : ℂ) = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (Real.pi : ℂ) := by rw [hsign_sq, one_mul]
      _ = (-1 : ℂ) ^ k * (Real.pi : ℂ) * (-1 : ℂ) ^ k := by ring
  rw [gamma_half_add_nat] at hmul
  calc Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)) *
          ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ))
      = ((-1 : ℂ) ^ k * ((ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) *
          Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)))) / (Real.sqrt Real.pi : ℂ) := by
          have : (-1 : ℂ) ^ k * ((ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) *
              Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ))) =
              (Complex.Gamma ((1 / 2 : ℂ) - (k : ℂ)) *
                ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (1 / 2 : ℂ))) * (Real.sqrt Real.pi : ℂ) :=
            by ring
          rw [this, mul_div_cancel_right₀ _ hsqrt_ne]
    _ = ((-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * (Real.pi : ℂ))) / (Real.sqrt Real.pi : ℂ) := by
          rw [hmul]
    _ = ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) / (Real.sqrt Real.pi : ℂ) := by
          rw [← mul_assoc, hsign_sq, one_mul, hsqrt_sq]
    _ = (Real.sqrt Real.pi : ℂ) := mul_div_cancel_right₀ _ hsqrt_ne

private lemma formalPhiCoeff_eq_factorial_mul (u p : ℂ) (m : ℤ) (k : ℕ) :
    formalPhiCoeff u p m k =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        ((k.factorial : ℂ) * Ring.choose (-1 / 2 : ℂ) k *
          Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * (p / Complex.exp u) ^ k) := by
  rw [formalPhiCoeff_apply, inv_gamma_half_sub_nat]
  ring

/-- **Remark 7.2**: for `p ≠ 0` and `ζ ≠ 0`, the formal series `φ_p^m(ζ)` is nowhere convergent
in `ζ⁻¹`. -/
theorem not_summable_formalPhiCoeff (u p ζ : ℂ) (m : ℤ) (hp : p ≠ 0) (hζ : ζ ≠ 0) :
    ¬ Summable fun k : ℕ ↦ formalPhiCoeff u p m k * ζ⁻¹ ^ k := by
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hw : p / Complex.exp u * ζ⁻¹ ≠ 0 :=
    mul_ne_zero (div_ne_zero hp (Complex.exp_ne_zero u)) (inv_ne_zero hζ)
  have hns := Hypergeometric.not_summable_factorial_mul_binom_mul_binom m hw
  refine fun hsum ↦ hns ((hsum.mul_left (Real.sqrt Real.pi : ℂ)).congr fun k ↦ ?_)
  rw [formalPhiCoeff_eq_factorial_mul, ← mul_assoc, mul_inv_cancel_left₀ hsqrt_ne, mul_assoc,
    ← mul_pow]

/-- The formal series `φ_p^m` is Gevrey-1 for all parameters `u, p : ℂ` and `m : ℤ`. -/
theorem isGevreySeries_formalPhiCoeff (u p : ℂ) (m : ℤ) :
    Asymptotics.IsGevreySeries 1 (formalPhiCoeff u p m) := by
  obtain ⟨C, hC, A, hA, hbd⟩ := Hypergeometric.isGevreySeries_one_factorial_mul_binom_mul_binom m
  let r : ℝ := ‖p / Complex.exp u‖
  refine ⟨(Real.sqrt Real.pi)⁻¹ * C, by positivity, A * (r + 1), by positivity, fun k ↦ ?_⟩
  rw [formalPhiCoeff_eq_factorial_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos), norm_mul, norm_pow,
    Real.rpow_one]
  have hk_bd : ‖(k.factorial : ℂ) * Ring.choose (-1 / 2 : ℂ) k *
      Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k)‖ ≤ C * A ^ k * (k.factorial : ℝ) := by
    simpa [Real.rpow_one] using hbd k
  have hr_pow : r ^ k ≤ (r + 1) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  calc (Real.sqrt Real.pi)⁻¹ *
          (‖(k.factorial : ℂ) * Ring.choose (-1 / 2 : ℂ) k *
            Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k)‖ * r ^ k)
      ≤ (Real.sqrt Real.pi)⁻¹ * ((C * A ^ k * (k.factorial : ℝ)) * (r + 1) ^ k) := by
        gcongr
    _ = (Real.sqrt Real.pi)⁻¹ * C * (A * (r + 1)) ^ k * (k.factorial : ℝ) := by
        rw [mul_pow]; ring

/-! ### 2. Borel transform `φ̂_p^m(χ)` and Proposition 7.3 (open disk of convergence) -/

/-- Analytic continuation of the Borel transform `φ̂_p^m(χ)` (Eq. (7.20)):
`π⁻¹/² * ₂F₁(1/2 - m, 1/2 + m; 1; p χ / (4 e^u))` represented via `Hypergeometric.symmGaussSlit`. -/
@[expose] def borelPhi (u p : ℂ) (m : ℤ) (χ : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ)⁻¹ * Hypergeometric.symmGaussSlit m (p * χ / (4 * Complex.exp u))

/-- Unapplied definitional equation for `borelPhi`. -/
theorem borelPhi_def :
    borelPhi = fun (u p : ℂ) (m : ℤ) (χ : ℂ) ↦
      (Real.sqrt Real.pi : ℂ)⁻¹ * Hypergeometric.symmGaussSlit m (p * χ / (4 * Complex.exp u)) :=
  rfl

/-- Pointwise evaluation formula for `borelPhi`. -/
@[simp] theorem borelPhi_apply (u p : ℂ) (m : ℤ) (χ : ℂ) :
    borelPhi u p m χ =
      (Real.sqrt Real.pi : ℂ)⁻¹ * Hypergeometric.symmGaussSlit m (p * χ / (4 * Complex.exp u)) :=
  rfl

private lemma coeff_borelTransform_formalPhiSeries (u p : ℂ) (m : ℤ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.borelTransform (formalPhiSeries u p m)) * (1 : ℂ) =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        (Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) *
          (p / Complex.exp u) ^ k) := by
  rw [mul_one, PowerSeries.coeff_borelTransform_eq_div, coeff_formalPhiSeries,
    formalPhiCoeff_eq_factorial_mul]
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk_ne]

/-- **Proposition 7.3 (sharp open-disk repair)**: for `p ≠ 0` and `‖χ‖ < ‖4 e^u / p‖`, the Borel
transform series of `φ_p^m` converges to `borelPhi u p m χ` and equals
`π⁻¹/² * ₂F₁(1/2 - m, 1/2 + m; 1; p χ / (4 e^u))`. -/
theorem hasSum_borelTransform_formalPhiSeries (u p χ : ℂ) (m : ℤ) (hp : p ≠ 0)
    (hχ : ‖χ‖ < ‖4 * Complex.exp u / p‖) :
    HasSum
      (fun k : ℕ ↦
        PowerSeries.coeff k (PowerSeries.borelTransform (formalPhiSeries u p m)) * χ ^ k)
      (borelPhi u p m χ) ∧
    borelPhi u p m χ =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ)
          (p * χ / (4 * Complex.exp u)) := by
  have hexp_ne : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hz4 : ‖p * χ / Complex.exp u‖ < 4 := by
    have hnorm : ‖4 * Complex.exp u / p‖ = 4 * ‖Complex.exp u‖ / ‖p‖ := by
      rw [norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    rw [hnorm, lt_div_iff₀ (norm_pos_iff.mpr hp)] at hχ
    rw [norm_div, norm_mul, div_lt_iff₀ (norm_pos_iff.mpr hexp_ne)]
    linarith [mul_comm ‖p‖ ‖χ‖]
  have hz1 : ‖p * χ / (4 * Complex.exp u)‖ < 1 := by
    rw [show p * χ / (4 * Complex.exp u) = (p * χ / Complex.exp u) / 4 by ring,
      norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith
  have hB_eq : borelPhi u p m χ =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ)
          (p * χ / (4 * Complex.exp u)) := by
    rw [borelPhi_apply, Hypergeometric.symmGaussSlit_eq_ordinaryHypergeometric m hz1]
  refine ⟨?_, hB_eq⟩
  rw [hB_eq, show p * χ / (4 * Complex.exp u) = (p * χ / Complex.exp u) / 4 by ring]
  refine ((Hypergeometric.hasSum_binom_mul_binom_eq_ordinaryHypergeometric m hz4).mul_left
    (Real.sqrt Real.pi : ℂ)⁻¹).congr_fun fun k ↦ ?_
  have h1 := coeff_borelTransform_formalPhiSeries u p m k
  rw [mul_one] at h1
  rw [h1, mul_assoc, mul_assoc, ← mul_pow, div_mul_eq_mul_div]

/-- **Proposition 7.3 boundary counterexample**: at the singular point `χ_p = 4 e^u / p`
(`‖χ_p‖ = ‖4 e^u / p‖`, `p ≠ 0`), the Borel transform series of `φ_p^m` diverges for every
`m : ℤ`. -/
theorem not_summable_borelTransform_formalPhiSeries_at_sing (u p : ℂ) (m : ℤ) (hp : p ≠ 0) :
    ¬ Summable fun k : ℕ ↦
      PowerSeries.coeff k (PowerSeries.borelTransform (formalPhiSeries u p m)) *
        (4 * Complex.exp u / p) ^ k := by
  have hexp_ne : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hns := Hypergeometric.not_summable_binom_mul_binom_four m
  refine fun hsum ↦ hns ((hsum.mul_left (Real.sqrt Real.pi : ℂ)).congr fun k ↦ ?_)
  have h1 := coeff_borelTransform_formalPhiSeries u p m k
  rw [mul_one] at h1
  rw [h1, ← mul_assoc, mul_inv_cancel_left₀ hsqrt_ne, mul_assoc]
  congr 1
  rw [← mul_pow]
  congr 1
  field_simp [hp, hexp_ne]

/-! ### 3. Resurgent structure near `χ_p = 4 e^u / p` (`§7.3`, Eq. (7.25)–(7.27)) -/

/-- **Resurgent structure around `χ_p = 4 e^u / p` (Eq. (7.25))**: near `χ_p = 4 e^u / p`,
`borelPhi u p m (χ_p + ξ) = ((-1)^(m+1) / π) * log(-p ξ / (4 e^u)) * borelPhi u (-p) m ξ + fReg ξ`
with `fReg` analytic on the open disk `Metric.ball 0 ‖χ_p‖`. -/
theorem resurgent_singularity_borelPhi (u p : ℂ) (m : ℤ) (hp : p ≠ 0) :
    let χ_p : ℂ := 4 * Complex.exp u / p
    ∃ fReg : ℂ → ℂ, AnalyticOnNhd ℂ fReg (Metric.ball (0 : ℂ) ‖χ_p‖) ∧
      ∀ ξ ∈ Metric.ball (0 : ℂ) ‖χ_p‖, -p * ξ / (4 * Complex.exp u) ∈ Complex.slitPlane →
        borelPhi u p m (χ_p + ξ) =
          ((-1 : ℂ) ^ (m + 1) / (Real.pi : ℂ)) *
            Complex.log (-p * ξ / (4 * Complex.exp u)) *
            borelPhi u (-p) m ξ + fReg ξ := by
  intro χ_p
  have hexp_ne : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
  have hc_ne : 4 * Complex.exp u ≠ 0 := mul_ne_zero (by norm_num) hexp_ne
  obtain ⟨gReg, hgReg_an, hgReg_eq⟩ := Hypergeometric.exists_analyticAt_symmGaussSlit_one_sub m
  let scale : ℂ → ℂ := fun ξ ↦ -p * ξ / (4 * Complex.exp u)
  have hscale_an : AnalyticOnNhd ℂ scale univ := fun ξ _ ↦
    (analyticAt_const.mul analyticAt_id).div_const
  have hscale_maps : MapsTo scale (Metric.ball (0 : ℂ) ‖χ_p‖) (Metric.ball (0 : ℂ) 1) := by
    intro ξ hξ
    rw [mem_ball_zero_iff] at hξ ⊢
    have hχ_norm : ‖χ_p‖ = 4 * ‖Complex.exp u‖ / ‖p‖ := by
      dsimp only [χ_p]
      rw [norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    rw [hχ_norm, lt_div_iff₀ (norm_pos_iff.mpr hp)] at hξ
    dsimp only [scale]
    rw [norm_div, norm_mul, norm_neg, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num,
      div_lt_one (by positivity)]
    linarith [mul_comm ‖p‖ ‖ξ‖]
  refine ⟨fun ξ ↦ (Real.sqrt Real.pi : ℂ)⁻¹ * gReg (scale ξ),
    analyticOnNhd_const.mul (hgReg_an.comp (hscale_an.mono (subset_univ _)) hscale_maps),
    fun ξ hξ hslit ↦ ?_⟩
  have hw_ball : scale ξ ∈ Metric.ball (0 : ℂ) 1 := hscale_maps hξ
  have hw_norm : ‖scale ξ‖ < 1 := mem_ball_zero_iff.mp hw_ball
  have harg : p * (χ_p + ξ) / (4 * Complex.exp u) = 1 - scale ξ := by
    dsimp only [χ_p, scale]
    field_simp [hp, hc_ne]
    ring
  have harg_neg : -p * ξ / (4 * Complex.exp u) = scale ξ := rfl
  rw [borelPhi_apply, harg, hgReg_eq (scale ξ) hw_ball hslit, borelPhi_apply, harg_neg,
    ← Hypergeometric.symmGaussSlit_eq_ordinaryHypergeometric m hw_norm]
  ring

/-- **Lemma B.1 (`lemma:aux-hg`, `Stokes2DToda-20220324f.tex:1920–1929`)**: for `‖z‖ < 4`, the
binomial power series `∑' k, choose (-1/2) k * choose (m + k - 1/2) (2k) * z^k` converges and
equals the Gauss hypergeometric function `₂F₁(1/2 - m, 1/2 + m; 1; z / 4)`. -/
theorem lemma_aux_hg (m : ℤ) {z : ℂ} (hz : ‖z‖ < 4) :
    HasSum
      (fun k : ℕ ↦
        Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * z ^ k)
      (ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) (z / 4)) :=
  Hypergeometric.hasSum_binom_mul_binom_eq_ordinaryHypergeometric m hz

end Papers.arxiv_2203_13142

end
