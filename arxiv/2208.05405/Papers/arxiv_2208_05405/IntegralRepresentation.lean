module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the theta
   function", arXiv:2208.05405, https://arxiv.org/abs/2208.05405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTheta
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2208_05405.Defs
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Jacobi Integral Representation and Log-Concavity (Theorem 3.1, Section 4)

This module formalizes Section 4 and Theorem 3.1 of Alexander Barvinok,
*Computing the theta function* (`arXiv:2208.05405`):

1. **Jacobi's triple product and $n$-fold product identity (Section 4.1)**: specialization of
   `QCalculus.tsum_jacobi_triple_product_pos` and `QSeries.qPochhammerInf_eq_tprod` to
   `q := q^2` and `z := w * q`, trigonometric specialization `w = exp (i θ)` yielding
   `jacobiCosFactor`, and the $n$-fold multivariate product `(4.1.1)`.
2. **Integral representation (Section 4.2, Theorem 3.1(1))**: positive definiteness of
   `s • 1 + (1 / 2 : ℝ) • (Aᵀ * A)`, integrability of `fullLogConcaveIntegrand A b s`, and the
   identity equating `(2 * π) ^ (-m / 2) * qEvenProd (exp (-s)) n * ∫ t, G(t)` to the
   character-modulated theta series `posDefThetaChar`.
3. **Logarithmic second-derivative estimate (Lemma 4.3)**: exact first and second derivatives
   of `τ ↦ log (1 + 2 q cos (α τ + β) + q^2)` and the bound `≤ 2 α^2 q / (1 - q)^2`.
4. **Geometric series bound and log-concavity (Section 4.4, Theorem 3.1(2))**: the bound
   `∑' k, q^(2k+1) / (1 - q^(2k+1))^2 ≤ q / ((1 - q)^2 (1 - q^2))`, concavity of
   `log ∘ truncLogConcaveIntegrand` for every `K : ℕ`, and concavity of
   `log ∘ fullLogConcaveIntegrand` as `K → ∞`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2208_05405

open Matrix MeasureTheory Filter
open scoped Real Topology InnerProductSpace Matrix.Norms.L2Operator

public section

/-! ## Section 4.1: Jacobi's Formula and the Multivariate Product Identity -/

private lemma multipliable_one_sub_even_pow_complex {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Multipliable fun k : ℕ ↦ (1 : ℂ) - (q : ℂ) ^ (2 * (k + 1)) := by
  refine multipliable_one_sub_of_summable ?_
  have hq2 : ‖(q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀]
    exact pow_lt_one₀ hq₀ hq₁ two_ne_zero
  have hsum := (summable_geometric_of_lt_one (norm_nonneg ((q : ℂ) ^ 2)) hq2).mul_left
    ‖(q : ℂ) ^ 2‖
  refine hsum.congr fun k ↦ ?_
  rw [← norm_pow, ← norm_mul, ← pow_succ', ← pow_mul, mul_comm 2 (k + 1)]

private lemma multipliable_one_add_mul_odd_pow {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (w : ℂ) :
    Multipliable fun k : ℕ ↦ (1 : ℂ) + w * (q : ℂ) ^ (2 * k + 1) := by
  refine multipliable_one_add_of_summable ?_
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq₀ hq₁ two_ne_zero
  have hsum := (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (‖w‖ * q)
  refine hsum.congr fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀, pow_add, pow_one, pow_mul]
  ring

theorem multipliable_jacobiTripleTerm {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (w : ℂ) :
    Multipliable fun k : ℕ ↦
      (1 - (q : ℂ) ^ (2 * (k + 1))) * (1 + w * (q : ℂ) ^ (2 * k + 1)) *
        (1 + w⁻¹ * (q : ℂ) ^ (2 * k + 1)) :=
  ((multipliable_one_sub_even_pow_complex hq₀ hq₁).mul
    (multipliable_one_add_mul_odd_pow hq₀ hq₁ w)).mul
    (multipliable_one_add_mul_odd_pow hq₀ hq₁ w⁻¹)

private lemma two_mul_int_mul_pred_div_two_add_self (ξ : ℤ) :
    2 * (ξ * (ξ - 1) / 2) + ξ = ξ ^ 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self ξ).two_dvd
  rw [show ξ * (ξ - 1) / 2 = m by omega]
  linarith

theorem summable_norm_jacobiTripleSum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) {w : ℂ}
    (hw : w ≠ 0) :
    Summable fun ξ : ℤ ↦ ‖w ^ ξ * (q : ℂ) ^ (ξ ^ 2)‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun ξ hξ ↦ ?_
    have hξ0 : ξ ≠ 0 := by simpa using hξ
    have hsq : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
    rw [Complex.ofReal_zero, _root_.zero_zpow _ hsq, mul_zero, norm_zero]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq₀ (Ne.symm hq0)
    have hq_c : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    have hq2 : ‖(q : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀]
      exact pow_lt_one₀ hq₀ hq₁ two_ne_zero
    have hwq : w * (q : ℂ) ≠ 0 := mul_ne_zero hw hq_c
    have hsum := QCalculus.summable_norm_jacobi_triple_product hq2 hwq
    refine hsum.congr fun ξ ↦ ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul, ← norm_mul]
    congr 1
    rw [mul_zpow, ← zpow_natCast (q : ℂ) 2, ← _root_.zpow_mul, Nat.cast_ofNat,
      mul_left_comm, ← _root_.zpow_add₀ hq_c, two_mul_int_mul_pred_div_two_add_self]

theorem summable_jacobiTripleSum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) {w : ℂ} (hw : w ≠ 0) :
    Summable fun ξ : ℤ ↦ w ^ ξ * (q : ℂ) ^ (ξ ^ 2) :=
  (summable_norm_jacobiTripleSum hq₀ hq₁ hw).of_norm

/-- 1D Jacobi triple product identity in the form of Section 4.1:
`∏' k, (1 - q^{2(k+1)}) (1 + w q^{2k+1}) (1 + w⁻¹ q^{2k+1}) = ∑' ξ : ℤ, w^ξ q^{ξ^2}`. -/
theorem jacobiTripleProduct_1d_split {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) {w : ℂ}
    (hw : w ≠ 0) :
    (∏' k : ℕ, (1 - (q : ℂ) ^ (2 * (k + 1)))) *
        (∏' k : ℕ, (1 + w * (q : ℂ) ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 + w⁻¹ * (q : ℂ) ^ (2 * k + 1))) =
      ∑' ξ : ℤ, w ^ ξ * (q : ℂ) ^ (ξ ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [Complex.ofReal_zero]
    have h1 : (∏' k : ℕ, (1 - (0 : ℂ) ^ (2 * (k + 1)))) = 1 := by simp
    have h2 : (∏' k : ℕ, (1 + w * (0 : ℂ) ^ (2 * k + 1))) = 1 := by simp
    have h3 : (∏' k : ℕ, (1 + w⁻¹ * (0 : ℂ) ^ (2 * k + 1))) = 1 := by simp
    rw [h1, h2, h3, one_mul, one_mul, tsum_eq_single (0 : ℤ)]
    · simp
    · intro ξ hξ
      rw [_root_.zero_zpow _ (pow_ne_zero 2 hξ), mul_zero]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq₀ (Ne.symm hq0)
    have hq_c : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    have hq2 : ‖(q : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀]
      exact pow_lt_one₀ hq₀ hq₁ two_ne_zero
    have hwq : w * (q : ℂ) ≠ 0 := mul_ne_zero hw hq_c
    have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq2 hwq
    have hL : (∑' ξ : ℤ, ((q : ℂ) ^ 2) ^ (ξ * (ξ - 1) / 2) * (w * (q : ℂ)) ^ ξ) =
        ∑' ξ : ℤ, w ^ ξ * (q : ℂ) ^ (ξ ^ 2) := by
      refine tsum_congr fun ξ ↦ ?_
      rw [mul_zpow, ← zpow_natCast (q : ℂ) 2, ← _root_.zpow_mul, Nat.cast_ofNat, mul_left_comm,
        ← _root_.zpow_add₀ hq_c, two_mul_int_mul_pred_div_two_add_self]
    have hP1 : TauCeti.qPochhammerInf ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) =
        ∏' k : ℕ, (1 - (q : ℂ) ^ (2 * (k + 1))) := by
      rw [QSeries.qPochhammerInf_self_eq_tprod hq2]
      refine tprod_congr fun k ↦ ?_
      rw [← pow_mul]
    have hP2 : TauCeti.qPochhammerInf (-(w * (q : ℂ))) ((q : ℂ) ^ 2) =
        ∏' k : ℕ, (1 + w * (q : ℂ) ^ (2 * k + 1)) := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq2]
      refine tprod_congr fun k ↦ ?_
      rw [← pow_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_succ']
    have hP3 : TauCeti.qPochhammerInf (-((q : ℂ) ^ 2) / (w * (q : ℂ))) ((q : ℂ) ^ 2) =
        ∏' k : ℕ, (1 + w⁻¹ * (q : ℂ) ^ (2 * k + 1)) := by
      rw [QSeries.qPochhammerInf_eq_tprod _ hq2]
      refine tprod_congr fun k ↦ ?_
      have hdiv : -((q : ℂ) ^ 2) / (w * (q : ℂ)) = -(w⁻¹ * (q : ℂ)) := by
        field_simp [hw, hq_c]
      rw [hdiv, ← pow_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_succ']
    rw [← hL, hjtp, hP1, hP2, hP3]

theorem jacobiTripleProduct_1d {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) {w : ℂ} (hw : w ≠ 0) :
    (∏' k : ℕ, (1 - (q : ℂ) ^ (2 * (k + 1))) * (1 + w * (q : ℂ) ^ (2 * k + 1)) *
        (1 + w⁻¹ * (q : ℂ) ^ (2 * k + 1))) =
      ∑' ξ : ℤ, w ^ ξ * (q : ℂ) ^ (ξ ^ 2) := by
  have hm1 := multipliable_one_sub_even_pow_complex hq₀ hq₁
  have hm2 := multipliable_one_add_mul_odd_pow hq₀ hq₁ w
  have hm3 := multipliable_one_add_mul_odd_pow hq₀ hq₁ w⁻¹
  rw [(hm1.mul hm2).tprod_mul hm3, hm1.tprod_mul hm2]
  exact jacobiTripleProduct_1d_split hq₀ hq₁ hw

private lemma multipliable_one_sub_even_pow_real {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Multipliable fun k : ℕ ↦ 1 - q ^ (2 * (k + 1)) := by
  refine multipliable_one_sub_of_summable ?_
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq₀ hq₁ two_ne_zero
  have hsum := (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (q ^ 2)
  refine hsum.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (pow_nonneg hq₀ _), ← pow_succ', ← pow_mul, mul_comm 2 (k + 1)]

private lemma summable_norm_jacobiCos_sub_one {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (θ : ℝ) :
    Summable fun k : ℕ ↦ ‖2 * q ^ (2 * k + 1) * Real.cos θ + q ^ (4 * k + 2)‖ := by
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq₀ hq₁ two_ne_zero
  have hgeom : Summable fun k : ℕ ↦ (q ^ 2) ^ k :=
    summable_geometric_of_lt_one (sq_nonneg q) hq2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hgeom.mul_left (2 * q + q ^ 2))
  have hle1 : q ^ (2 * k + 1) ≤ q * (q ^ 2) ^ k := by
    rw [pow_add, pow_one, pow_mul, mul_comm]
  have hle2 : q ^ (4 * k + 2) ≤ q ^ 2 * (q ^ 2) ^ k := by
    have h4 : q ^ (4 * k + 2) = q ^ 2 * (q ^ 2) ^ (2 * k) := by
      rw [← pow_mul, ← pow_add]
      ring_nf
    rw [h4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sq_nonneg q) hq2.le (by omega))
      (sq_nonneg q)
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  calc
    ‖2 * q ^ (2 * k + 1) * Real.cos θ + q ^ (4 * k + 2)‖
      ≤ ‖2 * q ^ (2 * k + 1) * Real.cos θ‖ + ‖q ^ (4 * k + 2)‖ := norm_add_le _ _
    _ = 2 * q ^ (2 * k + 1) * |Real.cos θ| + q ^ (4 * k + 2) := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (pow_nonneg hq₀ _), Real.norm_of_nonneg (pow_nonneg hq₀ _)]
    _ ≤ 2 * q ^ (2 * k + 1) * 1 + q ^ (4 * k + 2) := by gcongr
    _ ≤ 2 * (q * (q ^ 2) ^ k) + q ^ 2 * (q ^ 2) ^ k := by linarith
    _ = (2 * q + q ^ 2) * (q ^ 2) ^ k := by ring

theorem multipliable_jacobiCosFactor {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (θ : ℝ) :
    Multipliable fun k : ℕ ↦ jacobiCosFactor q θ k := by
  simpa [jacobiCosFactor_apply, add_assoc] using
    multipliable_one_add_of_summable (summable_norm_jacobiCos_sub_one hq₀ hq₁ θ)

private lemma cexp_factor_mul_eq_jacobiCosFactor (q θ : ℝ) (k : ℕ) :
    (1 + Complex.exp (Complex.I * (θ : ℂ)) * (q : ℂ) ^ (2 * k + 1)) *
        (1 + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ * (q : ℂ) ^ (2 * k + 1)) =
      (jacobiCosFactor q θ k : ℂ) := by
  have hexp_inv : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hcos : Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      2 * (Real.cos θ : ℂ) := by
    rw [hexp_inv, mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hmul_inv : Complex.exp (Complex.I * (θ : ℂ)) *
      (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have hpow : (q : ℂ) ^ (2 * k + 1) * (q : ℂ) ^ (2 * k + 1) = (q : ℂ) ^ (4 * k + 2) := by
    rw [← pow_add]
    ring_nf
  calc
    (1 + Complex.exp (Complex.I * (θ : ℂ)) * (q : ℂ) ^ (2 * k + 1)) *
        (1 + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ * (q : ℂ) ^ (2 * k + 1))
      = 1 + (Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) *
          (q : ℂ) ^ (2 * k + 1) +
        (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) *
          ((q : ℂ) ^ (2 * k + 1) * (q : ℂ) ^ (2 * k + 1)) := by ring
    _ = 1 + 2 * (Real.cos θ : ℂ) * (q : ℂ) ^ (2 * k + 1) + (q : ℂ) ^ (4 * k + 2) := by
        rw [hcos, hmul_inv, one_mul, hpow]
    _ = (jacobiCosFactor q θ k : ℂ) := by
        rw [jacobiCosFactor_apply]
        push_cast
        ring

private lemma ofReal_tprod {f : ℕ → ℝ} (hf : Multipliable f) :
    ((∏' k : ℕ, f k : ℝ) : ℂ) = ∏' k : ℕ, (f k : ℂ) :=
  (hf.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq.symm

/-- Trigonometric specialization of the 1D Jacobi triple product to `w = exp (i θ)`. -/
theorem jacobiCosFactor_tprod_eq_tsum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (θ : ℝ) :
    (((∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) * ∏' k : ℕ, jacobiCosFactor q θ k : ℝ) : ℂ) =
      ∑' ξ : ℤ, Complex.exp (Complex.I * ((θ : ℂ) * ξ)) * (q : ℂ) ^ (ξ ^ 2) := by
  let w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hm_even := multipliable_one_sub_even_pow_real hq₀ hq₁
  have hm_cos := multipliable_jacobiCosFactor hq₀ hq₁ θ
  have hm_w := multipliable_one_add_mul_odd_pow hq₀ hq₁ w
  have hm_winv := multipliable_one_add_mul_odd_pow hq₀ hq₁ w⁻¹
  rw [Complex.ofReal_mul, ofReal_tprod hm_even, ofReal_tprod hm_cos]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hcongr : (fun k : ℕ ↦ (jacobiCosFactor q θ k : ℂ)) =
      fun k : ℕ ↦ (1 + w * (q : ℂ) ^ (2 * k + 1)) * (1 + w⁻¹ * (q : ℂ) ^ (2 * k + 1)) :=
    funext fun k ↦ (cexp_factor_mul_eq_jacobiCosFactor q θ k).symm
  rw [hcongr, hm_w.tprod_mul hm_winv, ← mul_assoc, jacobiTripleProduct_1d_split hq₀ hq₁ hw]
  refine tsum_congr fun ξ ↦ ?_
  have hw_pow : w ^ ξ = Complex.exp (Complex.I * ((θ : ℂ) * ξ)) := by
    dsimp only [w]
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  rw [hw_pow]

private lemma prod_tsum_fin_int {n : ℕ} (f : Fin n → ℤ → ℂ)
    (hf : ∀ j, Summable fun ξ : ℤ ↦ ‖f j ξ‖) :
    (Summable fun x : Fin n → ℤ ↦ ‖∏ j : Fin n, f j (x j)‖) ∧
      (∏ j : Fin n, ∑' ξ : ℤ, f j ξ) = ∑' x : Fin n → ℤ, ∏ j : Fin n, f j (x j) := by
  induction n with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp [tsum_fintype]
  | succ n ih =>
    let f' : Fin n → ℤ → ℂ := fun j ξ ↦ f j.succ ξ
    have hf' : ∀ j, Summable fun ξ : ℤ ↦ ‖f' j ξ‖ := fun j ↦ hf j.succ
    obtain ⟨hsum_tail, hprod_tail⟩ := ih f' hf'
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)
    have hsplit : ∀ p : ℤ × (Fin n → ℤ),
        (∏ j : Fin (n + 1), f j (e p j)) = f 0 p.1 * ∏ j : Fin n, f' j (p.2 j) := by
      intro ⟨a, y⟩
      rw [Fin.prod_univ_succ]
      dsimp only [e]
      rw [Fin.consEquiv_apply, Fin.cons_zero]
      congr 1
    have hmul_norm : Summable fun p : ℤ × (Fin n → ℤ) ↦
        ‖f 0 p.1 * ∏ j : Fin n, f' j (p.2 j)‖ :=
      (hf 0).mul_norm hsum_tail
    have hsum_e : Summable fun p : ℤ × (Fin n → ℤ) ↦ ‖∏ j : Fin (n + 1), f j (e p j)‖ :=
      hmul_norm.congr fun p ↦ congrArg norm (hsplit p).symm
    refine ⟨(Equiv.summable_iff e).mp hsum_e, ?_⟩
    rw [Fin.prod_univ_succ, hprod_tail,
      tsum_mul_tsum_of_summable_norm (hf 0) hsum_tail, ← e.tsum_eq]
    exact tsum_congr fun p ↦ (hsplit p).symm

private lemma prod_zpow_fin {n : ℕ} {c : ℂ} (hc : c ≠ 0) (g : Fin n → ℤ) :
    (∏ j : Fin n, c ^ g j) = c ^ (∑ j : Fin n, g j) := by
  have hgen : ∀ s : Finset (Fin n), (∏ j ∈ s, c ^ g j) = c ^ (∑ j ∈ s, g j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, _root_.zpow_add₀ hc]
  exact hgen Finset.univ

/-- Equation `(4.1.1)`: the `n`-fold Jacobi triple product identity over `Fin n → ℤ`. -/
theorem jacobiTripleProduct_nfold (n : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    {w : Fin n → ℂ} (hw : ∀ j, w j ≠ 0) :
    (∏ j : Fin n, ∏' k : ℕ, (1 - (q : ℂ) ^ (2 * (k + 1))) *
        (1 + w j * (q : ℂ) ^ (2 * k + 1)) * (1 + (w j)⁻¹ * (q : ℂ) ^ (2 * k + 1))) =
      ∑' x : Fin n → ℤ, (q : ℂ) ^ (∑ j : Fin n, (x j) ^ 2) * ∏ j : Fin n, w j ^ x j := by
  let f : Fin n → ℤ → ℂ := fun j ξ ↦ w j ^ ξ * (q : ℂ) ^ (ξ ^ 2)
  have hf : ∀ j, Summable fun ξ : ℤ ↦ ‖f j ξ‖ := fun j ↦
    summable_norm_jacobiTripleSum hq₀ hq₁ (hw j)
  have hcongr : (∏ j : Fin n, ∏' k : ℕ, (1 - (q : ℂ) ^ (2 * (k + 1))) *
      (1 + w j * (q : ℂ) ^ (2 * k + 1)) * (1 + (w j)⁻¹ * (q : ℂ) ^ (2 * k + 1))) =
      ∏ j : Fin n, ∑' ξ : ℤ, f j ξ :=
    Finset.prod_congr rfl fun j _ ↦ jacobiTripleProduct_1d hq₀ hq₁ (hw j)
  rw [hcongr, (prod_tsum_fin_int f hf).2]
  refine tsum_congr fun x ↦ ?_
  dsimp only [f]
  rw [Finset.prod_mul_distrib, mul_comm]
  congr 1
  by_cases hq0 : q = 0
  · subst hq0
    simp only [Complex.ofReal_zero]
    by_cases hx : ∀ j, x j = 0
    · simp [hx]
    · push Not at hx
      obtain ⟨j₀, hj₀⟩ := hx
      have hsq_pos : 0 < ∑ j : Fin n, x j ^ 2 :=
        Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j))
          ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
      have hprod0 : (∏ j : Fin n, (0 : ℂ) ^ (x j ^ 2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (_root_.zero_zpow _ (pow_ne_zero 2 hj₀))
      rw [hprod0, _root_.zero_zpow _ hsq_pos.ne']
  · exact prod_zpow_fin (Complex.ofReal_ne_zero.mpr hq0) (fun j ↦ x j ^ 2)

private lemma toEuclideanLin_apply_zVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℤ) (i : Fin m) :
    Matrix.toEuclideanLin A (zVec x) i = ∑ j : Fin n, A i j * (x j : ℝ) := by
  change (Matrix.toLpLin 2 2 A (zVec x)) i = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec]
  simp [dotProduct, zVec_apply]

private lemma qEvenProd_eq_pow {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (n : ℕ) :
    qEvenProd q n = (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) ^ n := by
  rw [qEvenProd_apply]
  exact (multipliable_one_sub_even_pow_real hq₀ hq₁).tprod_pow n

private lemma pow_eq_prod_const {n : ℕ} (c : ℝ) : c ^ n = ∏ _j : Fin n, c := by
  simp

/-- Equation `(4.2)`: the product `qEvenProd (exp (-s)) n * thetaIntegrandFactor A b s t` equals
the multivariate character series over `Fin n → ℤ`. -/
theorem qEvenProd_mul_thetaIntegrandFactor_eq_tsum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin m)) :
    ((qEvenProd (Real.exp (-s)) n * thetaIntegrandFactor A b s t : ℝ) : ℂ) =
      ∑' x : Fin n → ℤ,
        Complex.exp (-(s : ℂ) * (‖zVec x‖ ^ 2 : ℝ) +
          Complex.I * ((⟪b, zVec x⟫_ℝ + ⟪t, Matrix.toEuclideanLin A (zVec x)⟫_ℝ : ℝ) : ℂ)) := by
  set q : ℝ := Real.exp (-s)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hprod : qEvenProd q n * thetaIntegrandFactor A b s t =
      ∏ j : Fin n, ((∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) *
        ∏' k : ℕ, jacobiCosFactor q (phaseAngle A b t j) k) := by
    rw [qEvenProd_eq_pow hq₀ hq₁ n, pow_eq_prod_const, thetaIntegrandFactor_apply,
      ← Finset.prod_mul_distrib]
  rw [hprod, Complex.ofReal_prod]
  let f : Fin n → ℤ → ℂ := fun j ξ ↦
    Complex.exp (Complex.I * ((phaseAngle A b t j : ℂ) * ξ)) * (q : ℂ) ^ (ξ ^ 2)
  have hf : ∀ j, Summable fun ξ : ℤ ↦ ‖f j ξ‖ := fun j ↦ by
    have hsum := summable_norm_jacobiTripleSum hq₀ hq₁ (Complex.exp_ne_zero
      (Complex.I * (phaseAngle A b t j : ℂ)))
    refine hsum.congr fun ξ ↦ ?_
    dsimp only [f]
    congr 2
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  have hcongr : (∏ j : Fin n, ((∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) *
      ∏' k : ℕ, jacobiCosFactor q (phaseAngle A b t j) k : ℝ) : ℂ) =
      ∏ j : Fin n, ∑' ξ : ℤ, f j ξ :=
    Finset.prod_congr rfl fun j _ ↦ jacobiCosFactor_tprod_eq_tsum hq₀ hq₁ (phaseAngle A b t j)
  rw [hcongr, (prod_tsum_fin_int f hf).2]
  refine tsum_congr fun x ↦ ?_
  dsimp only [f]
  have hterm : ∀ j : Fin n,
      Complex.exp (Complex.I * ((phaseAngle A b t j : ℂ) * (x j : ℤ))) * (q : ℂ) ^ ((x j) ^ 2) =
        Complex.exp (-(s : ℂ) * ((x j : ℝ) ^ 2 : ℂ) +
          Complex.I * ((phaseAngle A b t j * (x j : ℝ) : ℝ) : ℂ)) := fun j ↦ by
    have hq_exp : (q : ℂ) ^ ((x j) ^ 2) = Complex.exp (-(s : ℂ) * ((x j : ℝ) ^ 2 : ℂ)) := by
      have hsq_int : (x j : ℤ) ^ 2 = (((x j).natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      have hsq_real : ((x j).natAbs : ℝ) ^ 2 = (x j : ℝ) ^ 2 := by
        rw [← Nat.cast_pow, ← Int.cast_natCast, ← hsq_int, Int.cast_pow]
      have hreal : q ^ ((x j) ^ 2) = Real.exp (-s * (x j : ℝ) ^ 2) := by
        dsimp only [q]
        rw [hsq_int, zpow_natCast, ← Real.exp_nat_mul]
        congr 1
        push_cast
        rw [hsq_real]
        ring
      have hcast : ((q : ℂ) ^ ((x j) ^ 2)) = ((q ^ ((x j) ^ 2) : ℝ) : ℂ) := by
        norm_cast
      rw [hcast, hreal, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hq_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm, ← Complex.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hnorm : (∑ j : Fin n, ((x j : ℝ) ^ 2 : ℂ)) = (‖zVec x‖ ^ 2 : ℝ) := by
    rw [norm_zVec_sq]
    push_cast
    rfl
  have him : (∑ j : Fin n, ((phaseAngle A b t j * (x j : ℝ) : ℝ) : ℂ)) =
      ((⟪b, zVec x⟫_ℝ + ⟪t, Matrix.toEuclideanLin A (zVec x)⟫_ℝ : ℝ) : ℂ) := by
    norm_cast
    simp only [phaseAngle_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact (inner_zVec_right b x).symm
    · rw [Finset.sum_comm, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_zVec, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnorm, him]

/-! ## Section 4.2: Integrability and Theorem 3.1(1) -/

/-- For every `s > 0` and real matrix `A`, `s I + (1/2) Aᵀ A` is positive definite. -/
theorem posDef_smul_one_add_half_transpose_mul_self {m n : ℕ} {s : ℝ} (hs : 0 < s)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (s • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • (Aᵀ * A)).PosDef := by
  have h1 : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hs
  have h2 : ((1 / 2 : ℝ) • (Aᵀ * A)).PosSemidef := by
    have hAA : (Aᵀ * A).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
      exact Matrix.posSemidef_conjTranspose_mul_self A
    exact hAA.smul (by norm_num)
  exact h1.add_posSemidef h2

theorem qEvenProd_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (n : ℕ) :
    0 < qEvenProd q n := by
  rw [qEvenProd_eq_pow hq₀ hq₁ n]
  refine pow_pos ?_ n
  have hhm := multipliable_one_sub_even_pow_real hq₀ hq₁
  have hnn : 0 ≤ ∏' k : ℕ, (1 - q ^ (2 * (k + 1))) := by
    refine ge_of_tendsto hhm.tendsto_prod_tprod_nat (Eventually.of_forall fun K ↦ ?_)
    refine Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr ?_
    exact (pow_lt_one₀ hq₀ hq₁ (by omega)).le
  have hne : (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) ≠ 0 := by
    have hsum : Summable fun k : ℕ ↦ ‖-(q ^ (2 * (k + 1)))‖ := by
      have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq₀ hq₁ two_ne_zero
      refine ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left (q ^ 2)).congr fun k ↦ ?_
      rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hq₀ _), ← pow_succ', ← pow_mul,
        mul_comm 2 (k + 1)]
    have hne' := tprod_one_add_ne_zero_of_summable (f := fun k : ℕ ↦ -(q ^ (2 * (k + 1))))
      (fun k ↦ by
        rw [← sub_eq_add_neg]
        exact (sub_pos.mpr (pow_lt_one₀ hq₀ hq₁ (by omega))).ne') hsum
    simpa [← sub_eq_add_neg] using hne'
  exact lt_of_le_of_ne hnn hne.symm

theorem jacobiCosFactor_tprod_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (θ : ℝ) :
    0 < ∏' k : ℕ, jacobiCosFactor q θ k := by
  have hm := multipliable_jacobiCosFactor hq₀ hq₁ θ
  have hnn : 0 ≤ ∏' k : ℕ, jacobiCosFactor q θ k := by
    refine ge_of_tendsto hm.tendsto_prod_tprod_nat (Eventually.of_forall fun K ↦ ?_)
    exact Finset.prod_nonneg fun k _ ↦ (jacobiCosFactor_pos hq₀ hq₁ θ k).le
  have hne : (∏' k : ℕ, jacobiCosFactor q θ k) ≠ 0 := by
    have hne' := tprod_one_add_ne_zero_of_summable
      (f := fun k : ℕ ↦ 2 * q ^ (2 * k + 1) * Real.cos θ + q ^ (4 * k + 2))
      (fun k ↦ by
        rw [← add_assoc, ← jacobiCosFactor_apply]
        exact (jacobiCosFactor_pos hq₀ hq₁ θ k).ne')
      (summable_norm_jacobiCos_sub_one hq₀ hq₁ θ)
    simpa [jacobiCosFactor_apply, add_assoc] using hne'
  exact lt_of_le_of_ne hnn hne.symm

theorem thetaIntegrandFactor_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin m)) :
    0 < thetaIntegrandFactor A b s t := by
  rw [thetaIntegrandFactor_apply]
  exact Finset.prod_pos fun j _ ↦
    jacobiCosFactor_tprod_pos (Real.exp_pos (-s)).le (Real.exp_lt_one_iff.mpr (by linarith)) _

theorem fullLogConcaveIntegrand_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin m)) :
    0 < fullLogConcaveIntegrand A b s t := by
  rw [fullLogConcaveIntegrand_apply]
  exact mul_pos (thetaIntegrandFactor_pos A b hs t) (Real.exp_pos _)

private lemma multipliable_one_add_odd_pow_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Multipliable fun k : ℕ ↦ (1 + q ^ (2 * k + 1)) ^ 2 := by
  have hm : Multipliable fun k : ℕ ↦ 1 + q ^ (2 * k + 1) := by
    refine Real.multipliable_one_add_of_summable ?_
    have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq₀ hq₁ two_ne_zero
    refine ((summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left q).congr fun k ↦ ?_
    rw [pow_add, pow_one, pow_mul, mul_comm]
  exact hm.pow 2

theorem thetaIntegrandFactor_le_const {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin m)) :
    thetaIntegrandFactor A b s t ≤
      (∏' k : ℕ, (1 + Real.exp (-s) ^ (2 * k + 1)) ^ 2) ^ n := by
  set q : ℝ := Real.exp (-s)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm_ub := multipliable_one_add_odd_pow_sq hq₀ hq₁
  rw [thetaIntegrandFactor_apply, pow_eq_prod_const]
  refine Finset.prod_le_prod₀ (fun j _ ↦ (jacobiCosFactor_tprod_pos hq₀ hq₁ _).le)
    fun j _ ↦ ?_
  have hm_j := multipliable_jacobiCosFactor hq₀ hq₁ (phaseAngle A b t j)
  refine le_of_tendsto_of_tendsto hm_j.tendsto_prod_tprod_nat hm_ub.tendsto_prod_tprod_nat
    (Eventually.of_forall fun K ↦ ?_)
  refine Finset.prod_le_prod₀ (fun k _ ↦ (jacobiCosFactor_pos hq₀ hq₁ _ k).le) fun k _ ↦ ?_
  exact jacobiCosFactor_le_sq_one_add hq₀ _ k

private lemma tendsto_finset_prod' {ι α β : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] {l : Filter β} (s : Finset ι) {f : ι → β → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun b ↦ ∏ i ∈ s, f i b) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem tendsto_truncLogConcaveIntegrand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun K : ℕ ↦ truncLogConcaveIntegrand A b s K t) atTop
      (𝓝 (fullLogConcaveIntegrand A b s t)) := by
  have hq₀ : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hq₁ : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfac : Tendsto (fun K : ℕ ↦ truncThetaIntegrandFactor A b s K t) atTop
      (𝓝 (thetaIntegrandFactor A b s t)) := by
    simp only [truncThetaIntegrandFactor_apply, thetaIntegrandFactor_apply]
    refine tendsto_finset_prod' Finset.univ fun j _ ↦ ?_
    exact (multipliable_jacobiCosFactor hq₀ hq₁ (phaseAngle A b t j)).tendsto_prod_tprod_nat
  simpa only [truncLogConcaveIntegrand_apply, fullLogConcaveIntegrand_apply,
    mul_comm (Real.exp (-‖t‖ ^ 2 / 2))] using hfac.mul_const (Real.exp (-‖t‖ ^ 2 / 2))

private lemma continuous_truncLogConcaveIntegrand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (s : ℝ) (K : ℕ) :
    Continuous (fun t : EuclideanSpace ℝ (Fin m) ↦ truncLogConcaveIntegrand A b s K t) := by
  simp only [truncLogConcaveIntegrand_apply, truncThetaIntegrandFactor_apply,
    jacobiCosFactor_apply, phaseAngle_apply]
  have hcont_t : ∀ i : Fin m, Continuous (fun t : EuclideanSpace ℝ (Fin m) ↦ t i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  fun_prop

theorem integrable_fullLogConcaveIntegrand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦ fullLogConcaveIntegrand A b s t) volume := by
  have hmeas : Measurable (fun t : EuclideanSpace ℝ (Fin m) ↦ fullLogConcaveIntegrand A b s t) :=
    measurable_of_tendsto_metrizable
      (fun K ↦ (continuous_truncLogConcaveIntegrand A b s K).measurable)
      (tendsto_pi_nhds.mpr fun t ↦ tendsto_truncLogConcaveIntegrand A b hs t)
  set C : ℝ := (∏' k : ℕ, (1 + Real.exp (-s) ^ (2 * k + 1)) ^ 2) ^ n
  have hgauss : Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-‖t‖ ^ 2 / 2) * C) volume := by
    have hc_int : Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦
        ‖Complex.exp (-(1 / 2 : ℂ) * (‖t‖ : ℂ) ^ 2 +
          Complex.I * ⟪(0 : EuclideanSpace ℝ (Fin m)), t⟫_ℝ)‖) volume :=
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin m))
        (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) Complex.I 0).norm
    have hrexp : Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦
        Real.exp (-‖t‖ ^ 2 / 2)) volume := by
      refine hc_int.congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Complex.norm_exp]
      simp [div_eq_inv_mul, ← Complex.ofReal_pow]
    exact hrexp.mul_const C
  refine hgauss.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (fullLogConcaveIntegrand_pos A b hs t).le,
    fullLogConcaveIntegrand_apply, mul_comm]
  exact mul_le_mul_of_nonneg_left (thetaIntegrandFactor_le_const A b hs t) (Real.exp_pos _).le

private lemma summable_exp_neg_mul_norm_zVec_sq {n : ℕ} {s : ℝ} (hs : 0 < s) :
    Summable fun x : Fin n → ℤ ↦ Real.exp (-s * ‖zVec x‖ ^ 2) := by
  have hsB : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hs
  refine hsB.summable_posDefTheta.congr fun x ↦ congrArg Real.exp ?_
  rw [← quadForm_zVec, quadForm_smul, quadForm_one]
  ring

/-- Complex form of Theorem 3.1(1): the normalized integral of `fullLogConcaveIntegrand A b s`
equals the character-modulated theta series `posDefThetaChar` of `s • 1 + (1 / 2) • (Aᵀ * A)`. -/
theorem ofReal_thetaIntegrand_integral_eq_posDefThetaChar {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    (((2 * Real.pi) ^ (-(m : ℝ) / 2) * qEvenProd (Real.exp (-s)) n *
        ∫ t : EuclideanSpace ℝ (Fin m), fullLogConcaveIntegrand A b s t : ℝ) : ℂ) =
      (s • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • (Aᵀ * A)).posDefThetaChar b := by
  let B : Matrix (Fin n) (Fin n) ℝ := s • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • (Aᵀ * A)
  let F : (Fin n → ℤ) → EuclideanSpace ℝ (Fin m) → ℂ := fun x t ↦
    Complex.exp (-(s : ℂ) * (‖zVec x‖ ^ 2 : ℝ) - (1 / 2 : ℂ) * (‖t‖ ^ 2 : ℝ) +
      Complex.I * ((⟪b, zVec x⟫_ℝ + ⟪t, Matrix.toEuclideanLin A (zVec x)⟫_ℝ : ℝ) : ℂ))
  have hF_split : ∀ x t, F x t =
      Complex.exp (-(s : ℂ) * (‖zVec x‖ ^ 2 : ℝ) + Complex.I * (⟪b, zVec x⟫_ℝ : ℂ)) *
        Complex.exp (-(1 / 2 : ℂ) * (‖t‖ : ℂ) ^ 2 +
          Complex.I * ⟪Matrix.toEuclideanLin A (zVec x), t⟫_ℝ) := fun x t ↦ by
    dsimp only [F]
    rw [← Complex.exp_add, real_inner_comm t]
    congr 1
    push_cast
    ring
  have hF_int : ∀ x : Fin n → ℤ, Integrable (F x) volume := fun x ↦ by
    change Integrable (fun t ↦ F x t) volume
    simp_rw [hF_split x]
    exact (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) Complex.I
      (Matrix.toEuclideanLin A (zVec x))).const_mul _
  have hnorm_F : ∀ x t, ‖F x t‖ = Real.exp (-s * ‖zVec x‖ ^ 2) * Real.exp (-(1 / 2) * ‖t‖ ^ 2) :=
    fun x t ↦ by
      dsimp only [F]
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re, Complex.I_im,
        zero_mul]
      norm_num
      ring
  have hF_sum_norm : Summable fun x : Fin n → ℤ ↦ ∫ t : EuclideanSpace ℝ (Fin m), ‖F x t‖ := by
    simp_rw [hnorm_F, MeasureTheory.integral_const_mul]
    exact (summable_exp_neg_mul_norm_zVec_sq hs).mul_right _
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hrhs : (∫ t : EuclideanSpace ℝ (Fin m), ∑' x : Fin n → ℤ, F x t) =
      ((qEvenProd (Real.exp (-s)) n *
        ∫ t : EuclideanSpace ℝ (Fin m), fullLogConcaveIntegrand A b s t : ℝ) : ℂ) := by
    have hpt : ∀ t : EuclideanSpace ℝ (Fin m), (∑' x : Fin n → ℤ, F x t) =
        ((qEvenProd (Real.exp (-s)) n * fullLogConcaveIntegrand A b s t : ℝ) : ℂ) := fun t ↦ by
      have hfac : ∀ x : Fin n → ℤ, F x t =
          Complex.exp (-(s : ℂ) * (‖zVec x‖ ^ 2 : ℝ) +
            Complex.I * ((⟪b, zVec x⟫_ℝ + ⟪t, Matrix.toEuclideanLin A (zVec x)⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-(1 / 2 : ℂ) * (‖t‖ ^ 2 : ℝ)) := fun x ↦ by
        dsimp only [F]
        rw [← Complex.exp_add]
        congr 1
        ring
      simp_rw [hfac, tsum_mul_right, ← qEvenProd_mul_thetaIntegrandFactor_eq_tsum A b hs t]
      have hexp_t : Complex.exp (-(1 / 2 : ℂ) * (‖t‖ ^ 2 : ℝ)) =
          ((Real.exp (-‖t‖ ^ 2 / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hexp_t, ← Complex.ofReal_mul, fullLogConcaveIntegrand_apply, mul_assoc]
    simp_rw [hpt]
    rw [integral_complex_ofReal, integral_const_mul]
  have hlhs : (∑' x : Fin n → ℤ, ∫ t : EuclideanSpace ℝ (Fin m), F x t) =
      (((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * B.posDefThetaChar b := by
    have hterm : ∀ x : Fin n → ℤ, (∫ t : EuclideanSpace ℝ (Fin m), F x t) =
        (((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) +
            Complex.I * ((∑ i, b i * (x i : ℝ) : ℝ) : ℂ)) := fun x ↦ by
      simp_rw [hF_split x, integral_const_mul]
      rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add
        (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) Complex.I
        (Matrix.toEuclideanLin A (zVec x))]
      rw [finrank_euclideanSpace_fin]
      have hpi : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((m : ℂ) / 2) =
          (((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
        have h2pi : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
          push_cast
          ring
        rw [h2pi, Complex.ofReal_cpow (by positivity)]
        congr 1
        push_cast
        rfl
      have hquad : -(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) =
          -(s : ℂ) * (‖zVec x‖ ^ 2 : ℝ) +
            Complex.I ^ 2 * (‖Matrix.toEuclideanLin A (zVec x)‖ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) := by
        have hB : ((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ))) =
            s * ‖zVec x‖ ^ 2 + (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (zVec x)‖ ^ 2 := by
          rw [← quadForm_zVec]
          dsimp only [B]
          rw [quadForm_add, quadForm_smul, quadForm_smul, quadForm_one,
            quadForm_transpose_mul_self]
        rw [hB, Complex.I_sq]
        push_cast
        ring
      have him : (∑ i : Fin n, b i * (x i : ℝ)) = ⟪b, zVec x⟫_ℝ := (inner_zVec_right b x).symm
      rw [hpi, mul_left_comm, ← Complex.exp_add, hquad, him]
      congr 2
      ring
    simp_rw [hterm, tsum_mul_left, Matrix.posDefThetaChar_def]
  have hcomb : (((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * B.posDefThetaChar b =
      ((qEvenProd (Real.exp (-s)) n *
        ∫ t : EuclideanSpace ℝ (Fin m), fullLogConcaveIntegrand A b s t : ℝ) : ℂ) :=
    hlhs.symm.trans (htsum_int.trans hrhs)
  have hscale := congrArg (fun z : ℂ ↦ (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * z) hcomb
  have hpi_inv : (2 * Real.pi) ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ ((m : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
  have hleft : (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      ((((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * B.posDefThetaChar b) =
      B.posDefThetaChar b := by
    rw [← mul_assoc, ← Complex.ofReal_mul, hpi_inv, Complex.ofReal_one, one_mul]
  rw [hleft, ← Complex.ofReal_mul, ← mul_assoc] at hscale
  exact hscale.symm

/-- Real form of Theorem 3.1(1): the normalized integral of `fullLogConcaveIntegrand A b s` equals
the real part of `posDefThetaChar` (whose imaginary part is identically zero). -/
theorem thetaIntegrand_integral_eq_posDefThetaChar {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    (2 * Real.pi) ^ (-(m : ℝ) / 2) * qEvenProd (Real.exp (-s)) n *
        ∫ t : EuclideanSpace ℝ (Fin m), fullLogConcaveIntegrand A b s t =
      ((s • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • (Aᵀ * A)).posDefThetaChar b).re := by
  have h := congrArg Complex.re (ofReal_thetaIntegrand_integral_eq_posDefThetaChar A b hs)
  simpa only [Complex.ofReal_re] using h

/-! ## Section 4.3: Second-Derivative Bound (Lemma 4.3) -/

theorem one_add_two_mul_q_cos_add_sq_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (α β τ : ℝ) :
    0 < 1 + 2 * q * Real.cos (α * τ + β) + q ^ 2 := by
  have hcos : -1 ≤ Real.cos (α * τ + β) := Real.neg_one_le_cos _
  have hsq : (1 - q) ^ 2 ≤ 1 + 2 * q * Real.cos (α * τ + β) + q ^ 2 := by nlinarith
  exact lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hq₁)) hsq

theorem contDiff_log_one_add_two_mul_q_cos_add_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (α β : ℝ) :
    ContDiff ℝ 2 (fun τ ↦ Real.log (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2)) := by
  rw [contDiff_iff_contDiffAt]
  intro τ
  have hu : ContDiffAt ℝ 2 (fun t ↦ 1 + 2 * q * Real.cos (α * t + β) + q ^ 2) τ := by
    fun_prop
  exact (Real.contDiffAt_log.mpr (one_add_two_mul_q_cos_add_sq_pos hq₀ hq₁ α β τ).ne').comp τ hu

theorem hasDerivAt_log_one_add_two_mul_q_cos_add_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (α β τ : ℝ) :
    HasDerivAt (fun t ↦ Real.log (1 + 2 * q * Real.cos (α * t + β) + q ^ 2))
      (-(2 * α * q * Real.sin (α * τ + β)) / (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2)) τ := by
  have harg : HasDerivAt (fun t ↦ α * t + β) α τ := by
    simpa using ((hasDerivAt_id τ).const_mul α).add_const β
  have hden : HasDerivAt (fun t ↦ 1 + 2 * q * Real.cos (α * t + β) + q ^ 2)
      (-(2 * α * q * Real.sin (α * τ + β))) τ := by
    convert (((harg.cos.const_mul (2 * q)).const_add 1).add_const (q ^ 2)) using 1
    ring
  exact hden.log (one_add_two_mul_q_cos_add_sq_pos hq₀ hq₁ α β τ).ne'

theorem differentiable_log_one_add_two_mul_q_cos_add_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (α β : ℝ) :
    Differentiable ℝ (fun τ ↦ Real.log (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2)) :=
  fun τ ↦ (hasDerivAt_log_one_add_two_mul_q_cos_add_sq hq₀ hq₁ α β τ).differentiableAt

theorem deriv_log_one_add_two_mul_q_cos_add_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (α β τ : ℝ) :
    deriv (fun t ↦ Real.log (1 + 2 * q * Real.cos (α * t + β) + q ^ 2)) τ =
      -(2 * α * q * Real.sin (α * τ + β)) / (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2) :=
  (hasDerivAt_log_one_add_two_mul_q_cos_add_sq hq₀ hq₁ α β τ).deriv

theorem hasDerivAt_deriv_log_one_add_two_mul_q_cos_add_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (α β τ : ℝ) :
    HasDerivAt (deriv fun t ↦ Real.log (1 + 2 * q * Real.cos (α * t + β) + q ^ 2))
      (-(2 * α ^ 2 * q * (1 + q ^ 2) * Real.cos (α * τ + β) + 4 * α ^ 2 * q ^ 2) /
        (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2) ^ 2) τ := by
  have heq : deriv (fun t ↦ Real.log (1 + 2 * q * Real.cos (α * t + β) + q ^ 2)) =
      fun t ↦ -(2 * α * q * Real.sin (α * t + β)) /
        (1 + 2 * q * Real.cos (α * t + β) + q ^ 2) :=
    funext fun t ↦ deriv_log_one_add_two_mul_q_cos_add_sq hq₀ hq₁ α β t
  rw [heq]
  have harg : HasDerivAt (fun t ↦ α * t + β) α τ := by
    simpa using ((hasDerivAt_id τ).const_mul α).add_const β
  have hnum : HasDerivAt (fun t ↦ -(2 * α * q * Real.sin (α * t + β)))
      (-(2 * α ^ 2 * q * Real.cos (α * τ + β))) τ := by
    convert (harg.sin.const_mul (-(2 * α * q))).congr_deriv ?_ using 1
    · ext t; ring
    · ring
  have hden : HasDerivAt (fun t ↦ 1 + 2 * q * Real.cos (α * t + β) + q ^ 2)
      (-(2 * α * q * Real.sin (α * τ + β))) τ := by
    convert (((harg.cos.const_mul (2 * q)).const_add 1).add_const (q ^ 2)) using 1
    ring
  have hdiv := hnum.div hden (one_add_two_mul_q_cos_add_sq_pos hq₀ hq₁ α β τ).ne'
  refine hdiv.congr_deriv ?_
  have htrig : Real.sin (α * τ + β) ^ 2 + Real.cos (α * τ + β) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  congr 1
  linear_combination -4 * α ^ 2 * q ^ 2 * htrig

theorem differentiable_deriv_log_one_add_two_mul_q_cos_add_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (α β : ℝ) :
    Differentiable ℝ (deriv fun τ ↦ Real.log (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2)) :=
  fun τ ↦ (hasDerivAt_deriv_log_one_add_two_mul_q_cos_add_sq hq₀ hq₁ α β τ).differentiableAt

theorem deriv2_log_one_add_two_mul_q_cos_add_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (α β τ : ℝ) :
    deriv^[2] (fun t ↦ Real.log (1 + 2 * q * Real.cos (α * t + β) + q ^ 2)) τ =
      -(2 * α ^ 2 * q * (1 + q ^ 2) * Real.cos (α * τ + β) + 4 * α ^ 2 * q ^ 2) /
        (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2) ^ 2 :=
  (hasDerivAt_deriv_log_one_add_two_mul_q_cos_add_sq hq₀ hq₁ α β τ).deriv

/-- **Lemma 4.3**: for `0 < q < 1` and `α, β, τ : ℝ`,
`d²/dτ² log (1 + 2 q cos (α τ + β) + q²) ≤ 2 α² q / (1 - q)²`. -/
theorem deriv2_log_one_add_two_mul_q_cos_add_sq_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (α β τ : ℝ) :
    deriv^[2] (fun t ↦ Real.log (1 + 2 * q * Real.cos (α * t + β) + q ^ 2)) τ ≤
      2 * α ^ 2 * q / (1 - q) ^ 2 := by
  rw [deriv2_log_one_add_two_mul_q_cos_add_sq hq₀.le hq₁ α β τ]
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hcos : -1 ≤ Real.cos (α * τ + β) := Real.neg_one_le_cos _
  have hden_ge : (1 - q) ^ 2 ≤ 1 + 2 * q * Real.cos (α * τ + β) + q ^ 2 := by nlinarith
  have hden4 : (1 - q) ^ 4 ≤ (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (sq_nonneg (1 - q)) hden_ge 2
    nlinarith
  have hnum_le : -(2 * α ^ 2 * q * (1 + q ^ 2) * Real.cos (α * τ + β) + 4 * α ^ 2 * q ^ 2) ≤
      2 * α ^ 2 * q * (1 - q) ^ 2 := by
    have hmul : -1 * (2 * α ^ 2 * q * (1 + q ^ 2)) ≤
        Real.cos (α * τ + β) * (2 * α ^ 2 * q * (1 + q ^ 2)) :=
      mul_le_mul_of_nonneg_right hcos (by positivity)
    linarith
  calc
    -(2 * α ^ 2 * q * (1 + q ^ 2) * Real.cos (α * τ + β) + 4 * α ^ 2 * q ^ 2) /
        (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2) ^ 2
      ≤ (2 * α ^ 2 * q * (1 - q) ^ 2) /
          (1 + 2 * q * Real.cos (α * τ + β) + q ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ ≤ (2 * α ^ 2 * q * (1 - q) ^ 2) / (1 - q) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos h1q 4) hden4
    _ = 2 * α ^ 2 * q / (1 - q) ^ 2 := by
        field_simp [h1q.ne']

/-! ## Section 4.4: Geometric Series Bound and Theorem 3.1(2) -/

private lemma odd_pow_div_one_sub_sq_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (k : ℕ) :
    q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 ≤ q / (1 - q) ^ 2 * (q ^ 2) ^ k := by
  have hle : q ^ (2 * k + 1) ≤ q := by
    rw [pow_add, pow_one, mul_comm]
    exact mul_le_of_le_one_right hq₀ (pow_le_one₀ hq₀ hq₁.le)
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hden : (1 - q) ^ 2 ≤ (1 - q ^ (2 * k + 1)) ^ 2 :=
    pow_le_pow_left₀ h1q.le (sub_le_sub_left hle 1) 2
  calc
    q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2
      ≤ q ^ (2 * k + 1) / (1 - q) ^ 2 :=
        div_le_div_of_nonneg_left (pow_nonneg hq₀ _) (sq_pos_of_pos h1q) hden
    _ = q / (1 - q) ^ 2 * (q ^ 2) ^ k := by
        rw [pow_add, pow_one, pow_mul]
        ring

theorem summable_odd_pow_div_one_sub_sq {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable fun k : ℕ ↦ q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 := by
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq₀ hq₁ two_ne_zero
  have hdom : Summable fun k : ℕ ↦ q / (1 - q) ^ 2 * (q ^ 2) ^ k :=
    (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (odd_pow_div_one_sub_sq_le hq₀ hq₁) hdom

/-- Geometric series bound from Section 3 (equations following Theorem 3.1):
`∑' k, q^(2k+1) / (1 - q^(2k+1))^2 ≤ q / ((1 - q)^2 * (1 - q^2))`. -/
theorem tsum_odd_pow_div_one_sub_sq_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    ∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 ≤ q / ((1 - q) ^ 2 * (1 - q ^ 2)) := by
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq₀ hq₁ two_ne_zero
  have hdom : Summable fun k : ℕ ↦ q / (1 - q) ^ 2 * (q ^ 2) ^ k :=
    (summable_geometric_of_lt_one (sq_nonneg q) hq2).mul_left _
  have hle_sum := (summable_odd_pow_div_one_sub_sq hq₀ hq₁).tsum_le_tsum
    (odd_pow_div_one_sub_sq_le hq₀ hq₁) hdom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2] at hle_sum
  refine hle_sum.trans_eq ?_
  field_simp [(sub_pos.mpr hq₁).ne', (sub_pos.mpr hq2).ne']

theorem tsum_exp_odd_pow_div_one_sub_sq_le {s : ℝ} (hs : 0 < s) :
    ∑' k : ℕ, Real.exp (-s) ^ (2 * k + 1) / (1 - Real.exp (-s) ^ (2 * k + 1)) ^ 2 ≤
      Real.exp (-s) / ((1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s))) := by
  have hq₀ : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hq₁ : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := tsum_odd_pow_div_one_sub_sq_le hq₀ hq₁
  have hsq : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rwa [hsq] at h

theorem tsum_mul_le_half_of_opNorm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {s : ℝ}
    (hs : 0 < s)
    (hA : ‖Aᵀ * A‖ ≤ (1 / 2) * Real.exp s * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s))) :
    ‖Aᵀ * A‖ * (∑' k : ℕ,
      Real.exp (-s) ^ (2 * k + 1) / (1 - Real.exp (-s) ^ (2 * k + 1)) ^ 2) ≤ 1 / 2 := by
  have hsum_nn : 0 ≤ ∑' k : ℕ,
      Real.exp (-s) ^ (2 * k + 1) / (1 - Real.exp (-s) ^ (2 * k + 1)) ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have h2 : 0 < 1 - Real.exp (-(2 * s)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2' : 0 < 1 - Real.exp (-2 * s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hs1 : Real.exp s - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hs).ne'
  calc
    ‖Aᵀ * A‖ * (∑' k : ℕ,
        Real.exp (-s) ^ (2 * k + 1) / (1 - Real.exp (-s) ^ (2 * k + 1)) ^ 2)
      ≤ ((1 / 2) * Real.exp s * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s))) *
          (Real.exp (-s) / ((1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)))) :=
        mul_le_mul hA (tsum_exp_odd_pow_div_one_sub_sq_le hs) hsum_nn
          (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
            (sq_nonneg _)) h2'.le)
    _ = 1 / 2 := by
        rw [Real.exp_neg, neg_mul]
        field_simp [hs1, (Real.exp_pos s).ne', h2.ne']

private lemma concaveOn_univ_of_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ}
    (hlines : ∀ (t₀ v : E), ‖v‖ = 1 → ConcaveOn ℝ Set.univ (fun τ : ℝ ↦ ψ (t₀ + τ • v))) :
    ConcaveOn ℝ Set.univ ψ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [smul_eq_mul]
    rw [← add_smul, hab, one_smul]
    exact le_of_eq (by
      calc
        a * ψ x + b * ψ x = (a + b) * ψ x := by ring
        _ = ψ x := by rw [hab, one_mul])
  · set d : ℝ := ‖y - x‖
    have hd : 0 < d := norm_sub_pos_iff.mpr (Ne.symm hxy)
    let v : E := d⁻¹ • (y - x)
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
    have hx_eq : x = x + (0 : ℝ) • v := by simp
    have hy_eq : y = x + d • v := by
      dsimp only [v]
      rw [← mul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]
    have hcombo : a • x + b • y = x + (a * 0 + b * d) • v := by
      calc
        a • x + b • y = a • x + b • (x + d • v) := by rw [← hy_eq]
        _ = (a + b) • x + (b * d) • v := by rw [smul_add, add_smul, mul_smul, add_assoc]
        _ = x + (a * 0 + b * d) • v := by rw [hab, one_smul, mul_zero, zero_add]
    have hc := (hlines x v hv).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ d) ha hb hab
    simpa only [← hx_eq, ← hy_eq, smul_eq_mul, hcombo] using hc

private lemma deriv_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {τ : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) τ) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, deriv (f i) τ) τ := by
  simpa using HasDerivAt.fun_sum fun i hi ↦ (hf i hi).hasDerivAt

private lemma line_norm_sq_eq {m : ℕ} (t₀ v : EuclideanSpace ℝ (Fin m)) (hv : ‖v‖ = 1) (τ : ℝ) :
    -‖t₀ + τ • v‖ ^ 2 / 2 = -(1 / 2 : ℝ) * τ ^ 2 - ⟪t₀, v⟫_ℝ * τ - ‖t₀‖ ^ 2 / 2 := by
  have hsq : ‖t₀ + τ • v‖ ^ 2 = ‖t₀‖ ^ 2 + 2 * ⟪t₀, v⟫_ℝ * τ + τ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one,
      inner_smul_right]
    ring
  linarith

private lemma line_sum_sq_phase_coeff_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (hv : ‖v‖ = 1) :
    (∑ j : Fin n, (∑ i : Fin m, A i j * v i) ^ 2) ≤ ‖Aᵀ * A‖ := by
  let w : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (Aᵀ *ᵥ v.ofLp)
  have hw_sq : ‖w‖ ^ 2 = ∑ j : Fin n, (∑ i : Fin m, A i j * v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : w j = ∑ i : Fin m, A i j * v i := by
      change (Aᵀ *ᵥ v.ofLp) j = _
      simp [Matrix.mulVec, dotProduct, transpose_apply]
    rw [hj, Real.norm_eq_abs, sq_abs]
  have hnorm_w : ‖w‖ ≤ ‖Aᵀ‖ * ‖v‖ := Matrix.l2_opNorm_mulVec Aᵀ v
  rw [hv, mul_one] at hnorm_w
  have hAT : ‖Aᵀ‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact Matrix.l2_opNorm_conjTranspose A
  have hATA : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact Matrix.l2_opNorm_conjTranspose_mul_self A
  calc
    (∑ j : Fin n, (∑ i : Fin m, A i j * v i) ^ 2) = ‖w‖ ^ 2 := hw_sq.symm
    _ ≤ ‖Aᵀ‖ ^ 2 := by
        rw [sq_le_sq₀ (norm_nonneg w) (norm_nonneg Aᵀ)]
        exact hnorm_w
    _ = ‖Aᵀ * A‖ := by rw [hAT, hATA, sq]

/-- Theorem 3.1(2) (truncated): for every `K : ℕ`, `log ∘ truncLogConcaveIntegrand A b s K` is
concave on `ℝᵐ` when `‖Aᵀ * A‖ * ∑' k, q^(2k+1) / (1 - q^(2k+1))^2 ≤ 1 / 2`. -/
theorem concaveOn_log_truncLogConcaveIntegrand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s)
    (hA : ‖Aᵀ * A‖ * (∑' k : ℕ,
      Real.exp (-s) ^ (2 * k + 1) / (1 - Real.exp (-s) ^ (2 * k + 1)) ^ 2) ≤ 1 / 2)
    (K : ℕ) :
    ConcaveOn ℝ Set.univ (fun t ↦ Real.log (truncLogConcaveIntegrand A b s K t)) := by
  set q : ℝ := Real.exp (-s)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine concaveOn_univ_of_lines fun t₀ v hv ↦ ?_
  let α : Fin n → ℝ := fun j ↦ ∑ i : Fin m, A i j * v i
  let β : Fin n → ℝ := fun j ↦ phaseAngle A b t₀ j
  let φ : Fin n → ℕ → ℝ → ℝ := fun j k τ ↦
    Real.log (1 + 2 * q ^ (2 * k + 1) * Real.cos (α j * τ + β j) + (q ^ (2 * k + 1)) ^ 2)
  have hqk_pos : ∀ k : ℕ, 0 < q ^ (2 * k + 1) := fun k ↦ pow_pos hq₀ _
  have hqk_lt : ∀ k : ℕ, q ^ (2 * k + 1) < 1 := fun k ↦ pow_lt_one₀ hq₀.le hq₁ (by omega)
  have hline_eq : (fun τ : ℝ ↦ Real.log (truncLogConcaveIntegrand A b s K (t₀ + τ • v))) =
      fun τ : ℝ ↦ (-‖t₀ + τ • v‖ ^ 2 / 2) +
        ∑ j : Fin n, ∑ k ∈ Finset.range K, φ j k τ := by
    ext τ
    rw [truncLogConcaveIntegrand_apply,
      Real.log_mul (Real.exp_pos _).ne' (truncThetaIntegrandFactor_pos A b hs K _).ne',
      Real.log_exp, truncThetaIntegrandFactor_apply,
      Real.log_prod fun j _ ↦ (Finset.prod_pos fun k _ ↦
        jacobiCosFactor_pos hq₀.le hq₁ _ k).ne']
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_prod fun k _ ↦ (jacobiCosFactor_pos hq₀.le hq₁ _ k).ne']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [φ, α, β]
    rw [jacobiCosFactor_apply]
    have hpow : q ^ (4 * k + 2) = (q ^ (2 * k + 1)) ^ 2 := by
      rw [← pow_mul]
      ring_nf
    have hphase : phaseAngle A b (t₀ + τ • v) j = α j * τ + β j := by
      dsimp only [α, β]
      simp only [phaseAngle_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      have hmul : (∑ i : Fin m, A i j * (τ * v i)) = τ * ∑ i : Fin m, A i j * v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul]
      ring
    rw [hpow, hphase]
  have hquad_d1 : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ -‖t₀ + t • v‖ ^ 2 / 2)
      (-τ - ⟪t₀, v⟫_ℝ) τ := fun τ ↦ by
    have hfun : (fun t : ℝ ↦ -‖t₀ + t • v‖ ^ 2 / 2) =
        fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2 - ⟪t₀, v⟫_ℝ * t - ‖t₀‖ ^ 2 / 2 :=
      funext (line_norm_sq_eq t₀ v hv)
    have hd := ((((hasDerivAt_pow 2 τ).const_mul (-(1 / 2 : ℝ))).sub
      ((hasDerivAt_id τ).const_mul ⟪t₀, v⟫_ℝ)).sub_const (‖t₀‖ ^ 2 / 2))
    rw [hfun]
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply, id_eq]
    · ring
  have hφ_d1 : ∀ j k τ, DifferentiableAt ℝ (φ j k) τ := fun j k τ ↦
    differentiable_log_one_add_two_mul_q_cos_add_sq (hqk_pos k).le (hqk_lt k) (α j) (β j) τ
  have hφ_d2 : ∀ j k τ, DifferentiableAt ℝ (deriv (φ j k)) τ := fun j k τ ↦
    differentiable_deriv_log_one_add_two_mul_q_cos_add_sq (hqk_pos k).le (hqk_lt k) (α j) (β j) τ
  have hinner_d1 : ∀ j τ, HasDerivAt (fun t ↦ ∑ k ∈ Finset.range K, φ j k t)
      (∑ k ∈ Finset.range K, deriv (φ j k) τ) τ := fun j τ ↦
    deriv_sum_finset (Finset.range K) fun k _ ↦ hφ_d1 j k τ
  have hsum_d1 : ∀ τ, HasDerivAt (fun t ↦ ∑ j : Fin n, ∑ k ∈ Finset.range K, φ j k t)
      (∑ j : Fin n, ∑ k ∈ Finset.range K, deriv (φ j k) τ) τ := fun τ ↦ by
    have hd := deriv_sum_finset Finset.univ (f := fun j t ↦ ∑ k ∈ Finset.range K, φ j k t)
      fun j _ ↦ (hinner_d1 j τ).differentiableAt
    simpa only [(hinner_d1 _ τ).deriv] using hd
  have hg_d1 : ∀ τ : ℝ, HasDerivAt
      (fun t ↦ (-‖t₀ + t • v‖ ^ 2 / 2) + ∑ j : Fin n, ∑ k ∈ Finset.range K, φ j k t)
      ((-τ - ⟪t₀, v⟫_ℝ) + ∑ j : Fin n, ∑ k ∈ Finset.range K, deriv (φ j k) τ) τ := fun τ ↦
    (hquad_d1 τ).add (hsum_d1 τ)
  have hderiv_eq : (deriv fun t ↦ (-‖t₀ + t • v‖ ^ 2 / 2) +
        ∑ j : Fin n, ∑ k ∈ Finset.range K, φ j k t) =
      fun τ ↦ (-τ - ⟪t₀, v⟫_ℝ) + ∑ j : Fin n, ∑ k ∈ Finset.range K, deriv (φ j k) τ :=
    funext fun τ ↦ (hg_d1 τ).deriv
  have hinner_d2 : ∀ j τ, HasDerivAt (fun t ↦ ∑ k ∈ Finset.range K, deriv (φ j k) t)
      (∑ k ∈ Finset.range K, deriv^[2] (φ j k) τ) τ := fun j τ ↦
    deriv_sum_finset (Finset.range K) fun k _ ↦ hφ_d2 j k τ
  have hsum_d2 : ∀ τ, HasDerivAt
      (fun t ↦ ∑ j : Fin n, ∑ k ∈ Finset.range K, deriv (φ j k) t)
      (∑ j : Fin n, ∑ k ∈ Finset.range K, deriv^[2] (φ j k) τ) τ := fun τ ↦ by
    have hd := deriv_sum_finset Finset.univ
      (f := fun j t ↦ ∑ k ∈ Finset.range K, deriv (φ j k) t)
      fun j _ ↦ (hinner_d2 j τ).differentiableAt
    simpa only [(hinner_d2 _ τ).deriv] using hd
  have hg_d2 : ∀ τ : ℝ, HasDerivAt
      (deriv fun t ↦ (-‖t₀ + t • v‖ ^ 2 / 2) + ∑ j : Fin n, ∑ k ∈ Finset.range K, φ j k t)
      (-1 + ∑ j : Fin n, ∑ k ∈ Finset.range K, deriv^[2] (φ j k) τ) τ := fun τ ↦ by
    rw [hderiv_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ -t - ⟪t₀, v⟫_ℝ) (-1 : ℝ) τ := by
      simpa using (hasDerivAt_id τ).neg.sub_const ⟪t₀, v⟫_ℝ
    exact hlin.add (hsum_d2 τ)
  rw [hline_eq]
  refine concaveOn_univ_of_deriv2_nonpos (fun τ ↦ (hg_d1 τ).differentiableAt)
    (fun τ ↦ (hg_d2 τ).differentiableAt) fun τ ↦ ?_
  change deriv (deriv fun t ↦ (-‖t₀ + t • v‖ ^ 2 / 2) +
    ∑ j : Fin n, ∑ k ∈ Finset.range K, φ j k t) τ ≤ 0
  rw [(hg_d2 τ).deriv]
  have hbound_terms :
      ∑ j : Fin n, ∑ k ∈ Finset.range K, deriv^[2] (φ j k) τ ≤
        ∑ j : Fin n, ∑ k ∈ Finset.range K,
          2 * α j ^ 2 * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      deriv2_log_one_add_two_mul_q_cos_add_sq_le (hqk_pos k) (hqk_lt k) (α j) (β j) τ
  have hfact :
      (∑ j : Fin n, ∑ k ∈ Finset.range K,
          2 * α j ^ 2 * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2) =
        2 * (∑ j : Fin n, α j ^ 2) *
          (∑ k ∈ Finset.range K, q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2) := by
    simp only [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_k : (∑ k ∈ Finset.range K, q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2) ≤
      ∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 :=
    (summable_odd_pow_div_one_sub_sq hq₀.le hq₁).sum_le_tsum (Finset.range K) fun _ _ ↦ by
      positivity
  have hsum_j : (∑ j : Fin n, α j ^ 2) ≤ ‖Aᵀ * A‖ := line_sum_sq_phase_coeff_le A v hv
  have hsum_k_nn : 0 ≤ ∑ k ∈ Finset.range K, q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  calc
    -1 + ∑ j : Fin n, ∑ k ∈ Finset.range K, deriv^[2] (φ j k) τ
      ≤ -1 + 2 * (∑ j : Fin n, α j ^ 2) *
          (∑ k ∈ Finset.range K, q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2) := by
        linarith [hbound_terms, hfact]
    _ ≤ -1 + 2 * (‖Aᵀ * A‖ * ∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2) := by
        have hmul := mul_le_mul hsum_j hsum_k hsum_k_nn (norm_nonneg (Aᵀ * A))
        linarith
    _ ≤ 0 := by linarith

/-- Theorem 3.1(2) (full integrand): `log ∘ fullLogConcaveIntegrand A b s` is concave on `ℝᵐ`
when `‖Aᵀ * A‖ * ∑' k, q^(2k+1) / (1 - q^(2k+1))^2 ≤ 1 / 2`. -/
theorem concaveOn_log_fullLogConcaveIntegrand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s)
    (hA : ‖Aᵀ * A‖ * (∑' k : ℕ,
      Real.exp (-s) ^ (2 * k + 1) / (1 - Real.exp (-s) ^ (2 * k + 1)) ^ 2) ≤ 1 / 2) :
    ConcaveOn ℝ Set.univ (fun t ↦ Real.log (fullLogConcaveIntegrand A b s t)) := by
  refine ⟨convex_univ, fun x _ y _ a b' ha hb hab ↦ ?_⟩
  have hlim : ∀ t : EuclideanSpace ℝ (Fin m),
      Tendsto (fun K : ℕ ↦ Real.log (truncLogConcaveIntegrand A b s K t)) atTop
        (𝓝 (Real.log (fullLogConcaveIntegrand A b s t))) := fun t ↦
    (Real.continuousAt_log (fullLogConcaveIntegrand_pos A b hs t).ne').tendsto.comp
      (tendsto_truncLogConcaveIntegrand A b hs t)
  have h_lhs : Tendsto (fun K : ℕ ↦
      a * Real.log (truncLogConcaveIntegrand A b s K x) +
        b' * Real.log (truncLogConcaveIntegrand A b s K y)) atTop
      (𝓝 (a * Real.log (fullLogConcaveIntegrand A b s x) +
        b' * Real.log (fullLogConcaveIntegrand A b s y))) :=
    ((hlim x).const_mul a).add ((hlim y).const_mul b')
  have h_le : ∀ K : ℕ,
      a * Real.log (truncLogConcaveIntegrand A b s K x) +
          b' * Real.log (truncLogConcaveIntegrand A b s K y) ≤
        Real.log (truncLogConcaveIntegrand A b s K (a • x + b' • y)) := fun K ↦ by
    simpa only [smul_eq_mul] using (concaveOn_log_truncLogConcaveIntegrand A b hs hA K).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simpa only [smul_eq_mul] using
    le_of_tendsto_of_tendsto h_lhs (hlim (a • x + b' • y)) (Eventually.of_forall h_le)

theorem logConcave_truncLogConcaveIntegrand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s)
    (hA : ‖Aᵀ * A‖ * (∑' k : ℕ,
      Real.exp (-s) ^ (2 * k + 1) / (1 - Real.exp (-s) ^ (2 * k + 1)) ^ 2) ≤ 1 / 2)
    (K : ℕ) {x y : EuclideanSpace ℝ (Fin m)} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) :
    truncLogConcaveIntegrand A b s K x ^ α * truncLogConcaveIntegrand A b s K y ^ β ≤
      truncLogConcaveIntegrand A b s K (α • x + β • y) := by
  have hx := truncLogConcaveIntegrand_pos A b hs K x
  have hy := truncLogConcaveIntegrand_pos A b hs K y
  have hxy := truncLogConcaveIntegrand_pos A b hs K (α • x + β • y)
  have hc := (concaveOn_log_truncLogConcaveIntegrand A b hs hA K).2
    (Set.mem_univ x) (Set.mem_univ y) hα hβ hαβ
  simp only [smul_eq_mul] at hc
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add]
  calc
    Real.exp (Real.log (truncLogConcaveIntegrand A b s K x) * α +
        Real.log (truncLogConcaveIntegrand A b s K y) * β)
      ≤ Real.exp (Real.log (truncLogConcaveIntegrand A b s K (α • x + β • y))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = truncLogConcaveIntegrand A b s K (α • x + β • y) := Real.exp_log hxy

theorem logConcave_fullLogConcaveIntegrand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s)
    (hA : ‖Aᵀ * A‖ * (∑' k : ℕ,
      Real.exp (-s) ^ (2 * k + 1) / (1 - Real.exp (-s) ^ (2 * k + 1)) ^ 2) ≤ 1 / 2)
    {x y : EuclideanSpace ℝ (Fin m)} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    fullLogConcaveIntegrand A b s x ^ α * fullLogConcaveIntegrand A b s y ^ β ≤
      fullLogConcaveIntegrand A b s (α • x + β • y) := by
  have hx := fullLogConcaveIntegrand_pos A b hs x
  have hy := fullLogConcaveIntegrand_pos A b hs y
  have hxy := fullLogConcaveIntegrand_pos A b hs (α • x + β • y)
  have hc := (concaveOn_log_fullLogConcaveIntegrand A b hs hA).2
    (Set.mem_univ x) (Set.mem_univ y) hα hβ hαβ
  simp only [smul_eq_mul] at hc
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add]
  calc
    Real.exp (Real.log (fullLogConcaveIntegrand A b s x) * α +
        Real.log (fullLogConcaveIntegrand A b s y) * β)
      ≤ Real.exp (Real.log (fullLogConcaveIntegrand A b s (α • x + β • y))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = fullLogConcaveIntegrand A b s (α • x + β • y) := Real.exp_log hxy

theorem concaveOn_log_truncLogConcaveIntegrand_of_opNorm_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s)
    (hA : ‖Aᵀ * A‖ ≤ (1 / 2) * Real.exp s * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)))
    (K : ℕ) :
    ConcaveOn ℝ Set.univ (fun t ↦ Real.log (truncLogConcaveIntegrand A b s K t)) :=
  concaveOn_log_truncLogConcaveIntegrand A b hs (tsum_mul_le_half_of_opNorm_le A hs hA) K

theorem concaveOn_log_fullLogConcaveIntegrand_of_opNorm_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s)
    (hA : ‖Aᵀ * A‖ ≤ (1 / 2) * Real.exp s * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s))) :
    ConcaveOn ℝ Set.univ (fun t ↦ Real.log (fullLogConcaveIntegrand A b s t)) :=
  concaveOn_log_fullLogConcaveIntegrand A b hs (tsum_mul_le_half_of_opNorm_le A hs hA)

end

end Papers.arxiv_2208_05405
