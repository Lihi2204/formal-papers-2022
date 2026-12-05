module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, Oona Rainio, Matti Vuorinen,
   "Landen transformations applied to approximation", arXiv:2212.09336,
   https://arxiv.org/abs/2212.09336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaRealization
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2212_09336.GrotzschModulus
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss

/-!
# Jacobi Theta-Series and Infinite-Product Representations of the Inverse Grötzsch Modulus

This module proves Jacobi's theta-series and infinite-product formulas for the inverse Grötzsch
ring modulus $\mu^{-1}(y)$ ($y > 0$) from Section 2 of Rahim Kargar, Oona Rainio, and Matti
Vuorinen, *Landen transformations applied to approximation* (`arXiv:2212.09336`, lines 437–444),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09336.legendreK_jacobiModulus_ofImag`: the AGM bridge
  $\mathcal{K}(k(it)) = \frac{\pi}{2}\vartheta_3(t)^2$ for $t > 0$.
* `Papers.arxiv_2212_09336.grotzschMu_jacobiModulus_ofImag`:
  $\mu(k(it)) = \frac{\pi}{2} t$ for $t > 0$.
* `Papers.arxiv_2212_09336.summable_grotzschMuInv_theta_num`,
  `Papers.arxiv_2212_09336.summable_grotzschMuInv_theta_den`,
  `Papers.arxiv_2212_09336.grotzschMuInv_eq_theta_series`: convergence of both theta series and
  Jacobi's theta-series formula
  $\mu^{-1}(y) = \bigl(2 \sum_{n=0}^{\infty} q^{(n+1/2)^2} /
  (1 + 2 \sum_{n=1}^{\infty} q^{n^2})\bigr)^2$ with $q = e^{-2y}$ for $y > 0$.
* `Papers.arxiv_2212_09336.multipliable_grotzschMuInv_factors`,
  `Papers.arxiv_2212_09336.grotzschMuInv_eq_tprod`,
  `Papers.arxiv_2212_09336.grotzschMuInv_tendsto_prod`: convergence and Jacobi's infinite-product
  representation $\mu^{-1}(y) = 4\sqrt{q}\prod_{n=0}^{\infty}
  \bigl((1 + q^{2n+2})/(1 + q^{2n+1})\bigr)^4$ for $y > 0$.
* `Papers.arxiv_2212_09336.multipliable_grotzschMuInv_compl_factors`,
  `Papers.arxiv_2212_09336.grotzschMuInv_compl_eq_tprod`,
  `Papers.arxiv_2212_09336.grotzschMuInv_compl_tendsto_prod`: the companion infinite product
  $\sqrt{1 - \mu^{-1}(y)^2} = \prod_{n=0}^{\infty}
  \bigl((1 - q^{2n+1})/(1 + q^{2n+1})\bigr)^4$ for $y > 0$.

## Source correspondence

* `pafa-KRV20240520.tex`:
  * Lines 437–442: `grotzschMuInv_eq_theta_series`.
  * Lines 443–444: `grotzschMuInv_eq_tprod`, `grotzschMuInv_tendsto_prod`,
    `grotzschMuInv_compl_eq_tprod`, `grotzschMuInv_compl_tendsto_prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09336

open _root_.Real Filter Set UpperHalfPlane PaperLib.UpperHalfPlane TauCeti.Real
open scoped Topology Complex

/-! ### Theta evaluations on the imaginary axis and the AGM bridge -/

private lemma theta00_ofImag_zero {t : ℝ} (ht : 0 < t) :
    theta00 (ofImag t ht) 0 = (jacobiTheta₃ t : ℂ) := by
  rw [theta00_eq_jacobiTheta₂, coe_ofImag, ← jacobiTheta_eq_jacobiTheta₂, ofReal_jacobiTheta₃ ht]

private lemma theta01_ofImag_zero {t : ℝ} (ht : 0 < t) :
    theta01 (ofImag t ht) 0 = (jacobiTheta₄ t : ℂ) := by
  have h1 := hasSum_theta01 (ofImag t ht) 0
  have h2 : HasSum
      (fun n : ℤ ↦ (((-1 : ℝ) ^ n * Real.exp (-π * (n : ℝ) ^ 2 * t) : ℝ) : ℂ))
      (jacobiTheta₄ t : ℂ) :=
    (hasSum_jacobiTheta₄ ht).map Complex.ofRealHom Complex.continuous_ofReal
  have hEq :
      (fun n : ℤ ↦ Complex.exp (π * Complex.I * (n : ℂ) ^ 2 * ((ofImag t ht : ℍ) : ℂ) +
        2 * π * Complex.I * (n : ℂ) * (0 + 1 / 2))) =
      (fun n : ℤ ↦ (((-1 : ℝ) ^ n * Real.exp (-π * (n : ℝ) ^ 2 * t) : ℝ) : ℂ)) := by
    funext n
    rw [coe_ofImag]
    have harg :
        (π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * (t : ℂ)) +
          2 * (π : ℂ) * Complex.I * (n : ℂ) * (0 + 1 / 2) =
        ((n : ℂ) * ((π : ℂ) * Complex.I)) + ((-π * (n : ℝ) ^ 2 * t : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    push_cast
    rfl
  rw [hEq] at h1
  exact h1.unique h2

private lemma modular_S_smul_ofImag {t : ℝ} (ht : 0 < t) :
    ModularGroup.S • ofImag t ht = ofImag t⁻¹ (inv_pos.mpr ht) := by
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, coe_ofImag, coe_ofImag]
  rw [inv_neg, mul_inv, Complex.inv_I, Complex.ofReal_inv]
  ring

private lemma jacobiModulus_S_ofImag {t : ℝ} (ht : 0 < t) :
    (ofImag t⁻¹ (inv_pos.mpr ht)).jacobiModulus = (ofImag t ht).jacobiCompModulus := by
  rw [← modular_S_smul_ofImag ht, jacobiModulus_def, jacobiCompModulus_def]
  have h10 := theta10_S (ofImag t ht) 0
  have h00 := theta00_S (ofImag t ht) 0
  simp only [zero_div, zero_pow two_ne_zero, mul_zero, Complex.exp_zero, mul_one] at h10 h00
  rw [h10, h00]
  have hne : ((-Complex.I * ((ofImag t ht : ℍ) : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 := by
    rw [coe_ofImag]
    have hval : -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hval]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hne)]

/-- AGM evaluation of the complete elliptic integral of the first kind at the elliptic modulus
$k(it)$ on the imaginary axis: $\mathcal{K}(k(it)) = \frac{\pi}{2}\vartheta_3(t)^2$ for $t > 0$. -/
theorem legendreK_jacobiModulus_ofImag {t : ℝ} (ht : 0 < t) :
    legendreK ((ofImag t ht).jacobiModulus).re = (π / 2) * jacobiTheta₃ t ^ 2 := by
  set τ := ofImag t ht
  set r := (τ.jacobiModulus).re
  have hr0 : 0 < r := jacobiModulus_ofImag_re_pos t ht
  have hr1 : r < 1 := jacobiModulus_ofImag_re_lt_one t ht
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hr' : √(1 - r ^ 2) = jacobiTheta₄ t ^ 2 / jacobiTheta₃ t ^ 2 := by
    rw [← jacobiCompModulus_ofImag_re_eq_sqrt t ht, jacobiCompModulus_def,
      theta01_ofImag_zero ht, theta00_ofImag_zero ht]
    norm_cast
  have hθ3 : 0 < jacobiTheta₃ t ^ 2 := pow_pos (jacobiTheta₃_pos ht) 2
  have hθ4 : 0 ≤ jacobiTheta₄ t ^ 2 := sq_nonneg _
  have hagm1 := agm_jacobiTheta₃_sq_jacobiTheta₄_sq ht
  set c : NNReal := (jacobiTheta₃ t ^ 2).toNNReal
  have hc_val : (c : ℝ) = jacobiTheta₃ t ^ 2 := Real.coe_toNNReal _ hθ3.le
  have hc_mul : c * (√(1 - r ^ 2)).toNNReal = (jacobiTheta₄ t ^ 2).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, hc_val, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      Real.coe_toNNReal _ hθ4, hr', mul_div_cancel₀ _ hθ3.ne']
  have hagm_prod :
      (c : ℝ) * (NNReal.agm 1 (√(1 - r ^ 2)).toNNReal : ℝ) = 1 := by
    have hnn : c * NNReal.agm 1 (√(1 - r ^ 2)).toNNReal = 1 := by
      rw [← NNReal.agm_mul_distrib, mul_one, hc_mul, hagm1]
    exact_mod_cast hnn
  have hagm_ne : (NNReal.agm 1 (√(1 - r ^ 2)).toNNReal : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hagm_prod
    exact zero_ne_one hagm_prod
  rw [legendreK_eq_pi_div_two_mul_agm hr2]
  rw [hc_val] at hagm_prod
  field_simp [hagm_ne]
  linarith [hagm_prod]

/-- Value of the Grötzsch ring modulus at the elliptic modulus $k(it)$:
$\mu(k(it)) = \frac{\pi}{2} t$ for $t > 0$. -/
theorem grotzschMu_jacobiModulus_ofImag {t : ℝ} (ht : 0 < t) :
    grotzschMu ((ofImag t ht).jacobiModulus).re = (π / 2) * t := by
  set τ := ofImag t ht
  set r := (τ.jacobiModulus).re
  have hr' : √(1 - r ^ 2) = ((ofImag t⁻¹ (inv_pos.mpr ht)).jacobiModulus).re := by
    rw [jacobiModulus_S_ofImag ht, jacobiCompModulus_ofImag_re_eq_sqrt t ht]
  have hK : legendreK r = (π / 2) * jacobiTheta₃ t ^ 2 := legendreK_jacobiModulus_ofImag ht
  have hK' : legendreK √(1 - r ^ 2) = (π / 2) * jacobiTheta₃ t⁻¹ ^ 2 := by
    rw [hr']; exact legendreK_jacobiModulus_ofImag (inv_pos.mpr ht)
  have hinv : jacobiTheta₃ t⁻¹ = √t * jacobiTheta₃ t := by
    rw [← one_div]; exact jacobiTheta₃_inv ht
  have hθ3 : jacobiTheta₃ t ≠ 0 := (jacobiTheta₃_pos ht).ne'
  rw [grotzschMu_def, hK', hK, hinv, mul_pow, Real.sq_sqrt ht.le]
  field_simp [Real.pi_ne_zero, hθ3]

private lemma grotzschMuInv_eq_jacobiModulus_re {y : ℝ} (hy : 0 < y) :
    grotzschMuInv y = ((ofImag (2 * y / π) (by positivity)).jacobiModulus).re := by
  have ht : 0 < 2 * y / π := by positivity
  have hmem : ((ofImag (2 * y / π) ht).jacobiModulus).re ∈ Ioo (0 : ℝ) 1 :=
    ⟨jacobiModulus_ofImag_re_pos _ ht, jacobiModulus_ofImag_re_lt_one _ ht⟩
  have hmu : grotzschMu ((ofImag (2 * y / π) ht).jacobiModulus).re = y := by
    rw [grotzschMu_jacobiModulus_ofImag ht]
    field_simp [Real.pi_ne_zero]
  conv_lhs => rw [← hmu]
  exact grotzschMuInv_grotzschMu hmem

/-! ### Jacobi's theta-series representation of $\mu^{-1}(y)$ -/

private lemma theta10_ofImag_summand {t : ℝ} (ht : 0 < t) (n : ℤ) :
    Complex.exp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * ((ofImag t ht : ℍ) : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + 1 / 2) * 0) =
      ((Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) : ℝ) : ℂ) := by
  rw [coe_ofImag]
  have harg :
      (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (Complex.I * (t : ℂ)) +
        2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) * 0 =
      ((-π * ((n : ℝ) + 1 / 2) ^ 2 * t : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [harg, Complex.ofReal_exp]

private lemma summable_exp_neg_pi_half_shift_int {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ ↦ Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) := by
  have h := (hasSum_theta10 (ofImag t ht) 0).summable
  have hEq :
      (fun n : ℤ ↦ Complex.exp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 *
        ((ofImag t ht : ℍ) : ℂ) + 2 * π * Complex.I * ((n : ℂ) + 1 / 2) * 0)) =
      (fun n : ℤ ↦ ((Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) : ℝ) : ℂ)) :=
    funext (theta10_ofImag_summand ht)
  rw [hEq] at h
  exact (Complex.reCLM.summable h).congr fun n ↦ Complex.ofReal_re _

private lemma theta10_ofImag_zero {t : ℝ} (ht : 0 < t) :
    theta10 (ofImag t ht) 0 =
      ((2 * ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) : ℝ) : ℂ) := by
  set f : ℤ → ℝ := fun n ↦ Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t)
  have hf_sum : Summable f := summable_exp_neg_pi_half_shift_int ht
  have h1 := hasSum_theta10 (ofImag t ht) 0
  have hEq :
      (fun n : ℤ ↦ Complex.exp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 *
        ((ofImag t ht : ℍ) : ℂ) + 2 * π * Complex.I * ((n : ℂ) + 1 / 2) * 0)) =
      (fun n : ℤ ↦ (f n : ℂ)) := funext (theta10_ofImag_summand ht)
  rw [hEq] at h1
  have h2 : HasSum (fun n : ℤ ↦ (f n : ℂ)) ((∑' n : ℤ, f n : ℝ) : ℂ) :=
    hf_sum.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
  have htsum_eq : theta10 (ofImag t ht) 0 = ((∑' n : ℤ, f n : ℝ) : ℂ) := h1.unique h2
  rw [htsum_eq]
  congr 1
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun z ↦ match z with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc n => Sum.inr n
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }
  have h_inl : HasSum (fun n : ℕ ↦ f (Int.ofNat n)) (∑' n : ℕ, f (Int.ofNat n)) :=
    (hf_sum.comp_injective Int.ofNat_injective).hasSum
  have h_inr : HasSum (fun n : ℕ ↦ f (Int.negSucc n)) (∑' n : ℕ, f (Int.negSucc n)) :=
    (hf_sum.comp_injective fun a b hab ↦ Int.negSucc.inj hab).hasSum
  have h_sum : HasSum (f ∘ e)
      ((∑' n : ℕ, f (Int.ofNat n)) + ∑' n : ℕ, f (Int.negSucc n)) :=
    HasSum.sum h_inl h_inr
  have hsplit : ∑' n : ℤ, f n =
      (∑' n : ℕ, f (Int.ofNat n)) + ∑' n : ℕ, f (Int.negSucc n) := by
    rw [← Equiv.tsum_eq e f]
    exact h_sum.tsum_eq
  have hsymm : ∀ n : ℕ, f (Int.negSucc n) = f (Int.ofNat n) := by
    intro n
    dsimp [f]
    congr 1
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := by
      simp [Int.cast_negSucc]
    rw [hcast]
    simp only [Int.cast_natCast]
    ring
  have hpos : (fun n : ℕ ↦ f (Int.ofNat n)) =
      fun n : ℕ ↦ Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) := by
    funext n
    dsimp [f]
    simp only [Int.cast_natCast]
  rw [hsplit]
  simp_rw [hsymm]
  rw [hpos]
  ring

/-- Convergence of the numerator theta series $\sum_{n=0}^{\infty} q^{(n+1/2)^2}$ with
$q = e^{-2y}$ for $y > 0$. -/
theorem summable_grotzschMuInv_theta_num {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-2 * y)
    Summable fun n : ℕ ↦ q ^ (((n : ℝ) + 1 / 2) ^ 2) := by
  intro q
  have ht : 0 < 2 * y / π := by positivity
  have h := (summable_exp_neg_pi_half_shift_int ht).comp_injective Int.ofNat_injective
  refine h.congr fun n ↦ ?_
  dsimp [q]
  rw [← Real.exp_mul]
  congr 1
  simp only [Int.cast_natCast]
  field_simp [Real.pi_ne_zero]

/-- Convergence of the denominator theta series $\sum_{n=1}^{\infty} q^{n^2}$ with
$q = e^{-2y}$ for $y > 0$. -/
theorem summable_grotzschMuInv_theta_den {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-2 * y)
    Summable fun n : ℕ ↦ q ^ ((n + 1 : ℕ) ^ 2) := by
  intro q
  have ht : 0 < 2 * y / π := by positivity
  refine (summable_exp_neg_pi_mul_sq_nat ht).congr fun n ↦ ?_
  dsimp [q]
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Jacobi's theta-series formula for the inverse Grötzsch ring modulus:
$\mu^{-1}(y) = \bigl(2 \sum_{n=0}^{\infty} q^{(n+1/2)^2} /
(1 + 2 \sum_{n=1}^{\infty} q^{n^2})\bigr)^2$ where $q = e^{-2y}$ and $y > 0$. -/
theorem grotzschMuInv_eq_theta_series {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-2 * y)
    grotzschMuInv y =
      ((2 * ∑' n : ℕ, q ^ (((n : ℝ) + 1 / 2) ^ 2)) /
        (1 + 2 * ∑' n : ℕ, q ^ ((n + 1 : ℕ) ^ 2))) ^ 2 := by
  intro q
  have ht : 0 < 2 * y / π := by positivity
  set τ := ofImag (2 * y / π) ht
  have hnum :
      (∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * (2 * y / π))) =
        ∑' n : ℕ, q ^ (((n : ℝ) + 1 / 2) ^ 2) := by
    congr 1; funext n
    dsimp [q]
    rw [← Real.exp_mul]
    congr 1
    field_simp [Real.pi_ne_zero]
  have hden :
      jacobiTheta₃ (2 * y / π) = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1 : ℕ) ^ 2) := by
    rw [jacobiTheta₃_eq_one_add_two_mul_riemannPsi ht, riemannPsi_def]
    congr 2; congr 1; funext n
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [grotzschMuInv_eq_jacobiModulus_re hy, jacobiModulus_def,
    theta10_ofImag_zero ht, theta00_ofImag_zero ht, hnum, hden]
  rw [← div_pow]
  norm_cast

/-! ### Jacobi's infinite-product representations of $\mu^{-1}(y)$ and its complement -/

private lemma cexp_pi_mul_I_mul_ofImag {y : ℝ} (hy : 0 < y) :
    Complex.exp (π * Complex.I * ((ofImag (2 * y / π) (by positivity) : ℍ) : ℂ)) =
      ((Real.exp (-2 * y) : ℝ) : ℂ) := by
  rw [coe_ofImag]
  have harg :
      (π : ℂ) * Complex.I * (Complex.I * ((2 * y / π : ℝ) : ℂ)) =
        ((-2 * y : ℝ) : ℂ) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [harg, Complex.ofReal_exp]

private lemma cexp_pi_mul_I_mul_ofImag_div_two {y : ℝ} (hy : 0 < y) :
    Complex.exp (π * Complex.I * ((ofImag (2 * y / π) (by positivity) : ℍ) : ℂ) / 2) =
      ((√(Real.exp (-2 * y)) : ℝ) : ℂ) := by
  have hsqrt : √(Real.exp (-2 * y)) = Real.exp (-y) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  rw [hsqrt, coe_ofImag]
  have harg :
      (π : ℂ) * Complex.I * (Complex.I * ((2 * y / π : ℝ) : ℂ)) / 2 =
        ((-y : ℝ) : ℂ) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [harg, Complex.ofReal_exp]

private lemma multipliable_pow_four {f : ℕ → ℝ} (hf : Multipliable f) :
    Multipliable fun n : ℕ ↦ f n ^ 4 := by
  have h2 : Multipliable fun n : ℕ ↦ f n * f n := hf.mul hf
  have h4 : Multipliable fun n : ℕ ↦ (f n * f n) * (f n * f n) := h2.mul h2
  exact h4.congr fun n ↦ by ring

/-- Convergence of the infinite product factors for $\mu^{-1}(y)$ ($y > 0$). -/
theorem multipliable_grotzschMuInv_factors {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-2 * y)
    Multipliable fun n : ℕ ↦ ((1 + q ^ (2 * n + 2)) / (1 + q ^ (2 * n + 1))) ^ 4 := by
  intro q
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : Summable fun n : ℕ ↦ (q ^ (2 * n + 2) - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1)) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq0.le hq1) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div]
    have hden_ge : (1 : ℝ) ≤ 1 + q ^ (2 * n + 1) := le_add_of_nonneg_right (pow_nonneg hq0.le _)
    have hden_pos : 0 < 1 + q ^ (2 * n + 1) := by linarith
    have hnum_le : |q ^ (2 * n + 2) - q ^ (2 * n + 1)| ≤ q ^ (2 * n + 1) := by
      have hle : q ^ (2 * n + 2) ≤ q ^ (2 * n + 1) :=
        pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [pow_nonneg hq0.le (2 * n + 2)]
    calc |q ^ (2 * n + 2) - q ^ (2 * n + 1)| / |1 + q ^ (2 * n + 1)|
        = |q ^ (2 * n + 2) - q ^ (2 * n + 1)| / (1 + q ^ (2 * n + 1)) := by
          rw [abs_of_pos hden_pos]
      _ ≤ q ^ (2 * n + 1) / 1 :=
          div_le_div₀ (pow_nonneg hq0.le _) hnum_le zero_lt_one hden_ge
      _ = q ^ (2 * n + 1) := div_one _
      _ ≤ q ^ n := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have h1 : Multipliable fun n : ℕ ↦ (1 + q ^ (2 * n + 2)) / (1 + q ^ (2 * n + 1)) := by
    refine (Real.multipliable_one_add_of_summable hsum).congr fun n ↦ ?_
    have hden : 1 + q ^ (2 * n + 1) ≠ 0 := by positivity
    field_simp [hden]
    ring
  exact multipliable_pow_four h1

/-- Jacobi's infinite-product formula for the inverse Grötzsch ring modulus:
$\mu^{-1}(y) = 4\sqrt{q}\prod_{n=0}^{\infty}\bigl((1 + q^{2n+2})/(1 + q^{2n+1})\bigr)^4$
where $q = e^{-2y}$ and $y > 0$. -/
theorem grotzschMuInv_eq_tprod {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-2 * y)
    grotzschMuInv y =
      4 * √q * ∏' n : ℕ, ((1 + q ^ (2 * n + 2)) / (1 + q ^ (2 * n + 1))) ^ 4 := by
  intro q
  have ht : 0 < 2 * y / π := by positivity
  set τ := ofImag (2 * y / π) ht
  have hprod_re := (multipliable_grotzschMuInv_factors hy).hasProd
  have hprod_c :
      HasProd
        (fun n : ℕ ↦
          (((1 + (q : ℂ) ^ (2 * n + 2)) / (1 + (q : ℂ) ^ (2 * n + 1))) ^ 4 : ℂ))
        ((∏' n : ℕ, ((1 + q ^ (2 * n + 2)) / (1 + q ^ (2 * n + 1))) ^ 4 : ℝ) : ℂ) := by
    have hmap := hprod_re.map Complex.ofRealHom Complex.continuous_ofReal
    have hfn :
        (⇑Complex.ofRealHom ∘
          fun n : ℕ ↦ ((1 + Real.exp (-2 * y) ^ (2 * n + 2)) /
            (1 + Real.exp (-2 * y) ^ (2 * n + 1))) ^ 4) =
        (fun n : ℕ ↦
          (((1 + (q : ℂ) ^ (2 * n + 2)) / (1 + (q : ℂ) ^ (2 * n + 1))) ^ 4 : ℂ)) := by
      funext n
      dsimp [q]
      push_cast
      rfl
    rwa [← hfn]
  have hτ : τ.jacobiModulus =
      ((4 * √q * ∏' n : ℕ, ((1 + q ^ (2 * n + 2)) / (1 + q ^ (2 * n + 1))) ^ 4 : ℝ) : ℂ) := by
    rw [jacobiModulus_eq_tprod τ, cexp_pi_mul_I_mul_ofImag hy,
      cexp_pi_mul_I_mul_ofImag_div_two hy, hprod_c.tprod_eq]
    push_cast
    rfl
  rw [grotzschMuInv_eq_jacobiModulus_re hy, hτ, Complex.ofReal_re]

/-- Partial-product limit form of Jacobi's infinite product for $\mu^{-1}(y)$ ($y > 0$). -/
theorem grotzschMuInv_tendsto_prod {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-2 * y)
    Tendsto
      (fun N : ℕ ↦
        4 * √q * ∏ n ∈ Finset.range N, ((1 + q ^ (2 * n + 2)) / (1 + q ^ (2 * n + 1))) ^ 4)
      atTop (𝓝 (grotzschMuInv y)) := by
  intro q
  rw [grotzschMuInv_eq_tprod hy]
  exact tendsto_const_nhds.mul (multipliable_grotzschMuInv_factors hy).hasProd.tendsto_prod_nat

/-- Convergence of the infinite product factors for the complementary modulus
$\sqrt{1 - \mu^{-1}(y)^2}$ ($y > 0$). -/
theorem multipliable_grotzschMuInv_compl_factors {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-2 * y)
    Multipliable fun n : ℕ ↦ ((1 - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1))) ^ 4 := by
  intro q
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : Summable fun n : ℕ ↦ (-2 * q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left 2) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div]
    have hden_ge : (1 : ℝ) ≤ 1 + q ^ (2 * n + 1) := le_add_of_nonneg_right (pow_nonneg hq0.le _)
    have hden_pos : 0 < 1 + q ^ (2 * n + 1) := by linarith
    have hnum_eq : |-2 * q ^ (2 * n + 1)| = 2 * q ^ (2 * n + 1) := by
      rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos (pow_pos hq0 _)]
    calc |-2 * q ^ (2 * n + 1)| / |1 + q ^ (2 * n + 1)|
        = (2 * q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1)) := by
          rw [hnum_eq, abs_of_pos hden_pos]
      _ ≤ (2 * q ^ (2 * n + 1)) / 1 :=
          div_le_div₀ (by positivity) le_rfl zero_lt_one hden_ge
      _ = 2 * q ^ (2 * n + 1) := div_one _
      _ ≤ 2 * q ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) zero_le_two
  have h1 : Multipliable fun n : ℕ ↦ (1 - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1)) := by
    refine (Real.multipliable_one_add_of_summable hsum).congr fun n ↦ ?_
    have hden : 1 + q ^ (2 * n + 1) ≠ 0 := by positivity
    field_simp [hden]
    ring
  exact multipliable_pow_four h1

/-- Jacobi's companion infinite-product formula for the complementary modulus:
$\sqrt{1 - \mu^{-1}(y)^2} = \prod_{n=0}^{\infty}\bigl((1 - q^{2n+1})/(1 + q^{2n+1})\bigr)^4$
where $q = e^{-2y}$ and $y > 0$. -/
theorem grotzschMuInv_compl_eq_tprod {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-2 * y)
    √(1 - grotzschMuInv y ^ 2) =
      ∏' n : ℕ, ((1 - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1))) ^ 4 := by
  intro q
  have ht : 0 < 2 * y / π := by positivity
  set τ := ofImag (2 * y / π) ht
  have hprod_re := (multipliable_grotzschMuInv_compl_factors hy).hasProd
  have hprod_c :
      HasProd
        (fun n : ℕ ↦
          (((1 - (q : ℂ) ^ (2 * n + 1)) / (1 + (q : ℂ) ^ (2 * n + 1))) ^ 4 : ℂ))
        ((∏' n : ℕ, ((1 - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1))) ^ 4 : ℝ) : ℂ) := by
    have hmap := hprod_re.map Complex.ofRealHom Complex.continuous_ofReal
    have hfn :
        (⇑Complex.ofRealHom ∘
          fun n : ℕ ↦ ((1 - Real.exp (-2 * y) ^ (2 * n + 1)) /
            (1 + Real.exp (-2 * y) ^ (2 * n + 1))) ^ 4) =
        (fun n : ℕ ↦
          (((1 - (q : ℂ) ^ (2 * n + 1)) / (1 + (q : ℂ) ^ (2 * n + 1))) ^ 4 : ℂ)) := by
      funext n
      dsimp [q]
      push_cast
      rfl
    rwa [← hfn]
  have hτ : τ.jacobiCompModulus =
      ((∏' n : ℕ, ((1 - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1))) ^ 4 : ℝ) : ℂ) := by
    rw [jacobiCompModulus_eq_tprod τ, cexp_pi_mul_I_mul_ofImag hy, hprod_c.tprod_eq]
  rw [grotzschMuInv_eq_jacobiModulus_re hy, ← jacobiCompModulus_ofImag_re_eq_sqrt _ ht,
    hτ, Complex.ofReal_re]

/-- Partial-product limit form of Jacobi's companion infinite product for
$\sqrt{1 - \mu^{-1}(y)^2}$ ($y > 0$). -/
theorem grotzschMuInv_compl_tendsto_prod {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-2 * y)
    Tendsto
      (fun N : ℕ ↦
        ∏ n ∈ Finset.range N, ((1 - q ^ (2 * n + 1)) / (1 + q ^ (2 * n + 1))) ^ 4)
      atTop (𝓝 √(1 - grotzschMuInv y ^ 2)) := by
  intro q
  rw [grotzschMuInv_compl_eq_tprod hy]
  exact (multipliable_grotzschMuInv_compl_factors hy).hasProd.tendsto_prod_nat

end Papers.arxiv_2212_09336
