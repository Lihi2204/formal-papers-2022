module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, "H\"older and Kurokawa
   meet Borwein--Dykshoorn and Adamchik", arXiv:2205.09492, https://arxiv.org/abs/2205.09492.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MultipleSine.KurokawaValues
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Kachi--Tzermias Product, Hu--Kim and Kurokawa $\zeta(3)$ Identities, and Holcombe's Product

This module formalizes the Section 1 $\zeta(3)$ identities (Hu--Kim, Kachi--Tzermias, and
Kurokawa) and Section 5 (Holcombe's infinite product for $\pi$, its derivation via
$\mathcal{S}_3'(1) = -2\pi$, and the sharp repair and counterexample for the difference-quotient
formula) from J.-P. Allouche, *"H\"older and Kurokawa meet Borwein--Dykshoorn and Adamchik"*
(`arXiv:2205.09492`).

## Main declarations

* `Papers.arxiv_2205_09492.hu_kim_zeta_three`: the Hu--Kim formula expressing $\zeta(3)$ in
  terms of Catalan's constant $G$ and $\mathcal{C}_3(1/4)$.
* `Papers.arxiv_2205_09492.kurokawaSine_three_half_eq_prod`: infinite-product evaluation
  $\mathcal{S}_3(1/2) = e^{1/8} \prod_{n \ge 1} ((1 - 1/(4n^2))^{n^2} e^{1/4})$.
* `Papers.arxiv_2205_09492.kurokawa_zeta_three_eq_log`: Kurokawa's logarithmic formula for
  $\zeta(3)$ in terms of $\mathcal{S}_3(1/2)$.
* `Papers.arxiv_2205_09492.kachiTzermias_zeta_three_product`: the first Kachi--Tzermias
  alternating-exponent infinite product converging to $\exp(7\zeta(3)/(4\pi^2) + 1/4)$.
* `Papers.arxiv_2205_09492.holcombe_pi_product`: Holcombe's infinite product for $\pi$.
* `Papers.arxiv_2205_09492.kurokawaSine_three_deriv_one`: $\mathcal{S}_3'(1) = -2\pi$.
* `Papers.arxiv_2205_09492.kurokawaSine_three_diff_quot_eq`: exact difference quotient
  $(\mathcal{S}_3(z) - \mathcal{S}_3(1)) / (z - 1)$ for $z \ne 1$.
* `Papers.arxiv_2205_09492.erratum_holcombe_line430_disproof`: counterexample at $z = 0$
  disproving the literal difference-quotient formula in Section 5.
-/

public section

open Filter Topology PaperLib

namespace Papers.arxiv_2205_09492

/-! ### Section 1: Hu--Kim, Kurokawa, and Kachi--Tzermias $\zeta(3)$ identities -/

/-- Hu--Kim identity expressing $\zeta(3)$ in terms of Catalan's constant $G$ and
$\mathcal{C}_3(1/4)$. -/
theorem hu_kim_zeta_three :
    (riemannZeta 3).re =
      4 * Real.pi ^ 2 / 21 *
        Real.log
          (Real.exp (4 * DirichletBeta.catalanConstant / Real.pi) *
            (Complex.kurokawaCosThree (1 / 4 : ℂ)).re ^ 16 / Real.sqrt 2) := by
  have hcos :
      (Complex.kurokawaCosThree (1 / 4 : ℂ)).re =
        (2 : ℝ) ^ (1 / 32 : ℝ) *
          Real.exp (21 * (riemannZeta 3).re / (64 * Real.pi ^ 2) -
            DirichletBeta.catalanConstant / (4 * Real.pi)) := by
    rw [Complex.kurokawaCosThree_quarter, Complex.ofReal_re]
  have h2pow : ((2 : ℝ) ^ (1 / 32 : ℝ)) ^ 16 = Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Real.sqrt_eq_rpow]; norm_num
  have hpow16 :
      (Complex.kurokawaCosThree (1 / 4 : ℂ)).re ^ 16 =
        Real.sqrt 2 * Real.exp (21 * (riemannZeta 3).re / (4 * Real.pi ^ 2) -
          4 * DirichletBeta.catalanConstant / Real.pi) := by
    rw [hcos, mul_pow, h2pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have harg :
      Real.exp (4 * DirichletBeta.catalanConstant / Real.pi) *
          (Complex.kurokawaCosThree (1 / 4 : ℂ)).re ^ 16 / Real.sqrt 2 =
        Real.exp (21 * (riemannZeta 3).re / (4 * Real.pi ^ 2)) := by
    rw [hpow16, mul_div_assoc, mul_div_cancel_left₀ _ hsqrt_ne, ← Real.exp_add]
    congr 1; ring
  rw [harg, Real.log_exp]
  field_simp [Real.pi_pos.ne']

private noncomputable def kurokawaHalfFactor (m : ℕ) : ℝ :=
  (1 - 1 / (4 * ((m : ℝ) + 1) ^ 2)) ^ ((m + 1) ^ 2) * Real.exp (1 / 4)

private lemma kurokawaHalfFactor_base_pos (m : ℕ) :
    0 < 1 - 1 / (4 * ((m : ℝ) + 1) ^ 2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden : (4 : ℝ) ≤ 4 * ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hdiv : 1 / (4 * ((m : ℝ) + 1) ^ 2) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hden
  linarith

private lemma kurokawaHalfFactor_pos (m : ℕ) : 0 < kurokawaHalfFactor m :=
  mul_pos (pow_pos (kurokawaHalfFactor_base_pos m) _) (Real.exp_pos _)

private lemma log_kurokawaHalfFactor_eq (m : ℕ) :
    Real.log (kurokawaHalfFactor m) =
      ((m : ℝ) + 1) ^ 2 * Real.log (1 - 1 / (4 * ((m : ℝ) + 1) ^ 2)) + 1 / 4 := by
  dsimp only [kurokawaHalfFactor]
  rw [Real.log_mul (pow_pos (kurokawaHalfFactor_base_pos m) _).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp]
  push_cast
  ring

private lemma abs_log_kurokawaHalfFactor_le (m : ℕ) :
    |Real.log (kurokawaHalfFactor m)| ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
  rw [log_kurokawaHalfFactor_eq]
  set u : ℝ := -(1 / (4 * ((m : ℝ) + 1) ^ 2))
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hu_abs : |u| = 1 / (4 * ((m : ℝ) + 1) ^ 2) := by
    dsimp only [u]
    rw [abs_neg, abs_of_pos (by positivity)]
  have hu_le : |u| ≤ 1 / 4 := by
    rw [hu_abs]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hu_norm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hlog_sub := Complex.norm_log_sub_logTaylor_le 1 hu_norm
  have h1u_pos : 0 < 1 + u := by
    dsimp only [u]
    have h := kurokawaHalfFactor_base_pos m
    linarith
  have hcomplex_eq :
      Complex.log (1 + (u : ℂ)) - Complex.logTaylor 2 (u : ℂ) =
        ((Real.log (1 + u) - u : ℝ) : ℂ) := by
    have h1 : (1 : ℂ) + (u : ℂ) = ((1 + u : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_log h1u_pos.le]
    rw [Complex.logTaylor_succ, Complex.logTaylor_succ, Complex.logTaylor_zero]
    simp
  rw [hcomplex_eq, Complex.norm_real, Real.norm_eq_abs] at hlog_sub
  rw [Complex.norm_real, Real.norm_eq_abs] at hlog_sub
  norm_num at hlog_sub
  have hinv : (1 - |u|)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hbound : |Real.log (1 + u) - u| ≤ |u| ^ 2 := by
    rw [← sq_abs u] at hlog_sub
    refine hlog_sub.trans ?_
    have hmul : |u| ^ 2 * (1 - |u|)⁻¹ / 2 ≤ |u| ^ 2 * (4 / 3) / 2 := by
      gcongr
    linarith [sq_nonneg |u|]
  have hid :
      ((m : ℝ) + 1) ^ 2 * Real.log (1 - 1 / (4 * ((m : ℝ) + 1) ^ 2)) + 1 / 4 =
        ((m : ℝ) + 1) ^ 2 * (Real.log (1 + u) - u) := by
    have harg : 1 - 1 / (4 * ((m : ℝ) + 1) ^ 2) = 1 + u := by
      dsimp only [u]
      ring
    rw [harg]
    dsimp only [u]
    field_simp [hm_pos.ne']
    ring
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    ((m : ℝ) + 1) ^ 2 * |Real.log (1 + u) - u| ≤ ((m : ℝ) + 1) ^ 2 * |u| ^ 2 :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = 1 / (16 * ((m : ℝ) + 1) ^ 2) := by
      rw [hu_abs, div_pow]
      field_simp [hm_pos.ne']
      ring
    _ ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
      gcongr
      nlinarith

private lemma summable_log_kurokawaHalfFactor :
    Summable (fun m : ℕ ↦ Real.log (kurokawaHalfFactor m)) := by
  have h1 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h.congr fun m ↦ ?_
    push_cast
    rfl
  exact h1.of_norm_bounded fun m ↦ by
    rw [Real.norm_eq_abs]
    exact abs_log_kurokawaHalfFactor_le m

private lemma multipliable_kurokawaHalfFactor : Multipliable kurokawaHalfFactor :=
  Real.multipliable_of_summable_log kurokawaHalfFactor_pos summable_log_kurokawaHalfFactor

/-- Infinite-product representation of $\mathcal{S}_3(1/2)$:
$\mathcal{S}_3(1/2) = e^{1/8} \prod_{n \ge 1} ((1 - 1/(4n^2))^{n^2} e^{1/4})$. -/
theorem kurokawaSine_three_half_eq_prod :
    Complex.kurokawaSine 3 (1 / 2 : ℂ) =
      ((Real.exp (1 / 8) *
        ∏' m : ℕ,
          ((1 - 1 / (4 * ((m : ℝ) + 1) ^ 2)) ^ ((m + 1) ^ 2) * Real.exp (1 / 4)) : ℝ) : ℂ) := by
  rw [Complex.kurokawaSine_three_eq_tprod]
  have hterm :
      (fun m : ℕ ↦
          Complex.exp ((1 / 2 : ℂ) ^ 2) *
            (1 - (1 / 2 : ℂ) ^ 2 / ((m : ℂ) + 1) ^ 2) ^ ((m + 1) ^ 2)) =
        fun m : ℕ ↦ ((kurokawaHalfFactor m : ℝ) : ℂ) := by
    ext m
    dsimp only [kurokawaHalfFactor]
    have hexp14 : Complex.exp ((1 / 2 : ℂ) ^ 2) = ((Real.exp (1 / 4) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      norm_num
    have hbase :
        1 - (1 / 2 : ℂ) ^ 2 / ((m : ℂ) + 1) ^ 2 =
          ((1 - 1 / (4 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
      have hm_ne : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      push_cast
      field_simp [hm_ne]
      ring
    rw [hexp14, hbase, ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
  have hprodC :
      (∏' m : ℕ, ((kurokawaHalfFactor m : ℝ) : ℂ)) =
        ((∏' m : ℕ, kurokawaHalfFactor m : ℝ) : ℂ) :=
    (multipliable_kurokawaHalfFactor.hasProd.map
      Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  rw [hterm, hprodC]
  have hexp : Complex.exp ((1 / 2 : ℂ) ^ 2 / 2) = ((Real.exp (1 / 8) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    norm_num
  rw [hexp, ← Complex.ofReal_mul]
  rfl

/-- Kurokawa's identity $\zeta(3) = \frac{8\pi^2}{7} \log(2^{1/4} / \mathcal{S}_3(1/2))$. -/
theorem kurokawa_zeta_three_eq_log :
    (riemannZeta 3).re =
      8 * Real.pi ^ 2 / 7 *
        Real.log ((2 : ℝ) ^ (1 / 4 : ℝ) / (Complex.kurokawaSine 3 (1 / 2 : ℂ)).re) := by
  have hs3 :
      (Complex.kurokawaSine 3 (1 / 2 : ℂ)).re =
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-7 * (riemannZeta 3).re / (8 * Real.pi ^ 2)) := by
    rw [Complex.kurokawaSine_three_half, Complex.ofReal_re]
  have h2ne : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hdiv :
      (2 : ℝ) ^ (1 / 4 : ℝ) / (Complex.kurokawaSine 3 (1 / 2 : ℂ)).re =
        Real.exp (7 * (riemannZeta 3).re / (8 * Real.pi ^ 2)) := by
    rw [hs3, div_mul_eq_div_div, div_self h2ne, one_div, ← Real.exp_neg]
    congr 1
    ring
  rw [hdiv, Real.log_exp]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

private noncomputable def ktLogTerm (k : ℕ) : ℝ :=
  -1 / 4 + (((k * (k + 1) / 2 : ℕ) : ℝ) * (-1 : ℝ) ^ k) * Real.log (1 - 1 / ((k : ℝ) + 1))

private noncomputable def ktLogP (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (2 * n + 1), ktLogTerm k

private noncomputable def ktLogQ (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 * Real.log (1 - 1 / (4 * (m : ℝ) ^ 2)) + 1 / 4)

private lemma exp_ktLogP_eq_prod (n : ℕ) :
    Real.exp (ktLogP n) =
      ∏ k ∈ Finset.Icc 1 (2 * n + 1),
        Real.exp (-1 / 4) *
          (1 - 1 / ((k : ℝ) + 1)) ^ (((k * (k + 1) / 2 : ℕ) : ℤ) * (-1 : ℤ) ^ k) := by
  dsimp only [ktLogP]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hbase : 0 < 1 - 1 / ((k : ℝ) + 1) := by
    have h1 : 1 / ((k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  set z : ℤ := ((k * (k + 1) / 2 : ℕ) : ℤ) * (-1 : ℤ) ^ k
  have hz_cast : (z : ℝ) = ((k * (k + 1) / 2 : ℕ) : ℝ) * (-1 : ℝ) ^ k := by
    dsimp only [z]
    push_cast
    rfl
  dsimp only [ktLogTerm]
  rw [Real.exp_add, ← hz_cast]
  congr 1
  rw [← Real.exp_log (zpow_pos hbase z), Real.log_zpow, mul_comm]

private lemma ktLogQ_eq_sum_range (n : ℕ) :
    ktLogQ n = ∑ m ∈ Finset.range n, Real.log (kurokawaHalfFactor m) := by
  induction n with
  | zero =>
    simp [ktLogQ]
  | succ n ih =>
    rw [ktLogQ, Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.sum_range_succ]
    change ktLogQ n + _ = _
    rw [ih, log_kurokawaHalfFactor_eq]
    push_cast
    ring

private lemma ktLogP_add_two_mul_ktLogQ (n : ℕ) :
    ktLogP n + 2 * ktLogQ n =
      -1 / 4 + ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * Real.log (2 * (n : ℝ) + 2) -
        2 * ((n : ℝ) + 1) ^ 2 * Real.log (2 * (n : ℝ) + 1) +
        Real.log (((2 * n + 1).factorial : ℝ)) -
        (n : ℝ) * Real.log 2 - Real.log ((n.factorial : ℝ)) := by
  induction n with
  | zero =>
    have hp0 : ktLogP 0 = -1 / 4 + Real.log 2 := by
      rw [ktLogP, show 2 * 0 + 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
      dsimp only [ktLogTerm]
      norm_num
      rw [one_div, Real.log_inv]
      ring
    have hq0 : ktLogQ 0 = 0 := by simp [ktLogQ]
    rw [hp0, hq0]
    norm_num
  | succ n ih =>
    have hp_step : ktLogP (n + 1) = ktLogP n + ktLogTerm (2 * n + 2) + ktLogTerm (2 * n + 3) := by
      dsimp only [ktLogP]
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
        Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hq_step :
        ktLogQ (n + 1) =
          ktLogQ n + (((n + 1 : ℕ) : ℝ) ^ 2 * Real.log (1 - 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) +
            1 / 4) := by
      dsimp only [ktLogQ]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have htri_even : (2 * n + 2) * (2 * n + 2 + 1) / 2 = (n + 1) * (2 * n + 3) := by
      rw [show (2 * n + 2) * (2 * n + 2 + 1) = 2 * ((n + 1) * (2 * n + 3)) by ring,
        Nat.mul_div_right _ zero_lt_two]
    have htri_odd : (2 * n + 3) * (2 * n + 3 + 1) / 2 = (2 * n + 3) * (n + 2) := by
      rw [show (2 * n + 3) * (2 * n + 3 + 1) = 2 * ((2 * n + 3) * (n + 2)) by ring,
        Nat.mul_div_right _ zero_lt_two]
    have hsgn_even : (-1 : ℝ) ^ (2 * n + 2) = 1 := by simp [pow_add, pow_mul]
    have hsgn_odd : (-1 : ℝ) ^ (2 * n + 3) = -1 := by simp [pow_add, pow_mul]; norm_num
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    have h2n3_pos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
    have h2n4_pos : (0 : ℝ) < 2 * (n : ℝ) + 4 := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_t1 :
        Real.log (1 - 1 / (((2 * n + 2 : ℕ) : ℝ) + 1)) =
          Real.log (2 * (n : ℝ) + 2) - Real.log (2 * (n : ℝ) + 3) := by
      have harg :
          1 - 1 / (((2 * n + 2 : ℕ) : ℝ) + 1) = (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 3) := by
        push_cast
        field_simp [h2n3_pos.ne']
        ring
      rw [harg, Real.log_div h2n2_pos.ne' h2n3_pos.ne']
    have hlog_t2 :
        Real.log (1 - 1 / (((2 * n + 3 : ℕ) : ℝ) + 1)) =
          Real.log (2 * (n : ℝ) + 3) - Real.log (2 * (n : ℝ) + 4) := by
      have harg :
          1 - 1 / (((2 * n + 3 : ℕ) : ℝ) + 1) = (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 4) := by
        push_cast
        field_simp [h2n4_pos.ne']
        ring
      rw [harg, Real.log_div h2n3_pos.ne' h2n4_pos.ne']
    have hlog_q :
        Real.log (1 - 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) =
          Real.log (2 * (n : ℝ) + 1) + Real.log (2 * (n : ℝ) + 3) -
            2 * Real.log (2 * (n : ℝ) + 2) := by
      have harg :
          1 - 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) =
            ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) / (2 * (n : ℝ) + 2) ^ 2 := by
        push_cast
        field_simp [h2n2_pos.ne']
        ring
      rw [harg, Real.log_div (mul_pos h2n1_pos h2n3_pos).ne' (pow_pos h2n2_pos 2).ne',
        Real.log_mul h2n1_pos.ne' h2n3_pos.ne', Real.log_pow]
      push_cast
      ring
    have hfac_odd :
        Real.log (((2 * (n + 1) + 1).factorial : ℝ)) =
          Real.log (2 * (n : ℝ) + 3) + Real.log (2 * (n : ℝ) + 2) +
            Real.log (((2 * n + 1).factorial : ℝ)) := by
      have hnat :
          (2 * (n + 1) + 1).factorial = (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        ring
      rw [hnat]
      push_cast
      rw [Real.log_mul (mul_pos h2n3_pos h2n2_pos).ne'
            (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
        Real.log_mul h2n3_pos.ne' h2n2_pos.ne']
    have hfac_n :
        Real.log (((n + 1).factorial : ℝ)) =
          Real.log (2 * (n : ℝ) + 2) - Real.log 2 + Real.log ((n.factorial : ℝ)) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul hn1_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
      have h22 : Real.log (2 * (n : ℝ) + 2) = Real.log 2 + Real.log ((n : ℝ) + 1) := by
        rw [show 2 * (n : ℝ) + 2 = 2 * ((n : ℝ) + 1) by ring,
          Real.log_mul two_ne_zero hn1_pos.ne']
      linarith
    have ht1_val :
        ktLogTerm (2 * n + 2) =
          -1 / 4 + ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) *
            (Real.log (2 * (n : ℝ) + 2) - Real.log (2 * (n : ℝ) + 3)) := by
      dsimp only [ktLogTerm]
      rw [htri_even, hsgn_even, hlog_t1]
      push_cast
      ring
    have ht2_val :
        ktLogTerm (2 * n + 3) =
          -1 / 4 - (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) *
            (Real.log (2 * (n : ℝ) + 3) - Real.log (2 * (n : ℝ) + 4)) := by
      dsimp only [ktLogTerm]
      rw [htri_odd, hsgn_odd, hlog_t2]
      push_cast
      ring
    rw [hp_step, hq_step, ht1_val, ht2_val, hlog_q, hfac_odd, hfac_n, eq_sub_of_add_eq ih]
    push_cast
    ring

private noncomputable def stirlingErr (k : ℕ) : ℝ :=
  Real.log (k.factorial : ℝ) -
    (((k : ℝ) + 1 / 2) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1) +
      Real.log (2 * Real.pi) / 2)

private lemma tendsto_logRem :
    Tendsto
      (fun n : ℕ ↦
        2 * ((n : ℝ) + 1) ^ 2 *
          (Real.log (1 + 1 / (2 * (n : ℝ) + 1)) -
            (1 / (2 * (n : ℝ) + 1) - (1 / (2 * (n : ℝ) + 1)) ^ 2 / 2)))
      atTop (𝓝 0) := by
  have h2_tend : Tendsto (fun n : ℕ ↦ 2 / (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2_tend
  filter_upwards [eventually_ge_atTop 1] with n hn
  set x : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hx_pos : 0 < x := by
    dsimp only [x]
    positivity
  have hx_le : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [one_div_le (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    linarith
  have hlog_sub := Complex.norm_log_sub_logTaylor_le 2 hx_norm
  have hcomplex_eq :
      Complex.log (1 + (x : ℂ)) - Complex.logTaylor 3 (x : ℂ) =
        ((Real.log (1 + x) - (x - x ^ 2 / 2) : ℝ) : ℂ) := by
    have h1 : (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_log (by linarith)]
    rw [Complex.logTaylor_succ, Complex.logTaylor_succ, Complex.logTaylor_succ,
      Complex.logTaylor_zero]
    simp only [Pi.add_apply, pow_one, zero_add]
    norm_num
    ring
  rw [hcomplex_eq, Complex.norm_real, Real.norm_eq_abs] at hlog_sub
  rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at hlog_sub
  norm_num at hlog_sub
  have hinv : (1 - x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hbound : |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ x ^ 3 := by
    refine hlog_sub.trans ?_
    have hmul : x ^ 3 * (1 - x)⁻¹ / 3 ≤ x ^ 3 * 2 / 3 := by gcongr
    linarith [pow_nonneg hx_pos.le 3]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hn_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq_le : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn_le
  calc
    2 * ((n : ℝ) + 1) ^ 2 * |Real.log (1 + x) - (x - x ^ 2 / 2)|
        ≤ 2 * ((n : ℝ) + 1) ^ 2 * x ^ 3 :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ 2 * (2 * (n : ℝ) + 1) ^ 2 * x ^ 3 := by gcongr
    _ = 2 / (2 * (n : ℝ) + 1) := by
      dsimp only [x]
      have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]

private lemma tendsto_ktLogP_add_two_mul_ktLogQ :
    Tendsto (fun n : ℕ ↦ ktLogP n + 2 * ktLogQ n) atTop (𝓝 ((1 / 2 : ℝ) * Real.log 2)) := by
  have hst_n : Tendsto stirlingErr atTop (𝓝 0) :=
    Stirling.tendsto_log_factorial_sub_stirling
  have h2n1_top : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hst_2n1 : Tendsto (fun n : ℕ ↦ stirlingErr (2 * n + 1)) atTop (𝓝 0) :=
    hst_n.comp h2n1_top
  have hst_diff : Tendsto (fun n : ℕ ↦ stirlingErr (2 * n + 1) - stirlingErr n) atTop (𝓝 0) := by
    simpa using hst_2n1.sub hst_n
  have hquad : Tendsto (fun n : ℕ ↦ -(1 / (4 * (2 * (n : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
    have hpos : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (4 * (2 * (n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have hlin : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
      exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlin).const_mul_atTop (by norm_num)
    simpa using hpos.neg
  have hdiff_zero :
      Tendsto (fun n : ℕ ↦ ktLogP n + 2 * ktLogQ n - (1 / 2 : ℝ) * Real.log 2) atTop (𝓝 0) := by
    have hsum := (hst_diff.add tendsto_logRem).add hquad
    rw [add_zero, add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [ktLogP_add_two_mul_ktLogQ]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    have hlog2 :
        Real.log ((n : ℝ) + 1) = Real.log (2 * (n : ℝ) + 2) - Real.log 2 := by
      have h := Real.log_mul two_ne_zero hn1_pos.ne'
      rw [show 2 * ((n : ℝ) + 1) = 2 * (n : ℝ) + 2 by ring] at h
      linarith
    have hlog1p :
        Real.log (1 + 1 / (2 * (n : ℝ) + 1)) =
          Real.log (2 * (n : ℝ) + 2) - Real.log (2 * (n : ℝ) + 1) := by
      have harg : 1 + 1 / (2 * (n : ℝ) + 1) = (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) := by
        field_simp [h2n1_pos.ne']
        ring
      rw [harg, Real.log_div h2n2_pos.ne' h2n1_pos.ne']
    have hpoly :
        2 * ((n : ℝ) + 1) ^ 2 * (1 / (2 * (n : ℝ) + 1) - (1 / (2 * (n : ℝ) + 1)) ^ 2 / 2) +
            1 / (4 * (2 * (n : ℝ) + 1) ^ 2) =
          (n : ℝ) + 5 / 4 := by
      field_simp [h2n1_pos.ne']
      ring
    dsimp only [stirlingErr]
    push_cast
    rw [show (2 : ℝ) * (n : ℝ) + 1 + 1 = 2 * (n : ℝ) + 2 by ring, hlog2, hlog1p]
    linarith [hpoly]
  have hres := hdiff_zero.add_const ((1 / 2 : ℝ) * Real.log 2)
  simpa [sub_add_cancel] using hres

/-- First Kachi--Tzermias alternating-exponent infinite product identity:
$\lim_{n \to \infty} \prod_{k=1}^{2n+1} e^{-1/4} (1 - 1/(k+1))^{\frac{k(k+1)}{2}(-1)^k}
= \exp\bigl(\frac{7\zeta(3)}{4\pi^2} + \frac{1}{4}\bigr)$. -/
theorem kachiTzermias_zeta_three_product :
    Tendsto
      (fun n : ℕ ↦
        ∏ k ∈ Finset.Icc 1 (2 * n + 1),
          Real.exp (-1 / 4) *
            (1 - 1 / ((k : ℝ) + 1)) ^ (((k * (k + 1) / 2 : ℕ) : ℤ) * (-1 : ℤ) ^ k))
      atTop (𝓝 (Real.exp (7 * (riemannZeta 3).re / (4 * Real.pi ^ 2) + 1 / 4))) := by
  have hnum :
      Tendsto (fun n : ℕ ↦ Real.exp (ktLogP n + 2 * ktLogQ n)) atTop
        (𝓝 (Real.exp ((1 / 2 : ℝ) * Real.log 2))) :=
    (Real.continuous_exp.tendsto _).comp tendsto_ktLogP_add_two_mul_ktLogQ
  set Q : ℝ := ∏' m : ℕ, kurokawaHalfFactor m
  have hq_lim : Tendsto (fun n : ℕ ↦ Real.exp (ktLogQ n)) atTop (𝓝 Q) := by
    have ht := multipliable_kurokawaHalfFactor.tendsto_prod_tprod_nat
    refine ht.congr fun n ↦ ?_
    rw [ktLogQ_eq_sum_range, Real.exp_sum]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Real.exp_log (kurokawaHalfFactor_pos m)]
  have hden_lim : Tendsto (fun n : ℕ ↦ Real.exp (2 * ktLogQ n)) atTop (𝓝 (Q ^ 2)) := by
    have ht := hq_lim.pow 2
    refine ht.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rfl
  have hQ_val :
      Real.exp (1 / 8) * Q =
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-7 * (riemannZeta 3).re / (8 * Real.pi ^ 2)) := by
    have h1 := kurokawaSine_three_half_eq_prod
    have h2 := Complex.kurokawaSine_three_half
    rw [h1] at h2
    exact Complex.ofReal_inj.mp h2
  have hQ_eq :
      Q =
        Real.exp
          ((1 / 4 : ℝ) * Real.log 2 - 7 * (riemannZeta 3).re / (8 * Real.pi ^ 2) - 1 / 8) := by
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) = Real.exp ((1 / 4 : ℝ) * Real.log 2) := by
      rw [Real.rpow_def_of_pos two_pos]
      congr 1
      ring
    have he18 : Real.exp (1 / 8) ≠ 0 := (Real.exp_pos _).ne'
    calc
      Q = (Real.exp (1 / 8) * Q) / Real.exp (1 / 8) := by field_simp [he18]
      _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-7 * (riemannZeta 3).re / (8 * Real.pi ^ 2))) /
            Real.exp (1 / 8) := by rw [hQ_val]
      _ = Real.exp
            ((1 / 4 : ℝ) * Real.log 2 - 7 * (riemannZeta 3).re / (8 * Real.pi ^ 2) - 1 / 8) := by
        rw [h2, ← Real.exp_add, ← Real.exp_sub]
        congr 1
        ring
  have hQ_pos : 0 < Q := by
    rw [hQ_eq]
    exact Real.exp_pos _
  have hdiv := hnum.div hden_lim (pow_ne_zero 2 hQ_pos.ne')
  have hlim_eq :
      Real.exp ((1 / 2 : ℝ) * Real.log 2) / Q ^ 2 =
        Real.exp (7 * (riemannZeta 3).re / (4 * Real.pi ^ 2) + 1 / 4) := by
    rw [hQ_eq, ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr fun n ↦ ?_
  change Real.exp (ktLogP n + 2 * ktLogQ n) / Real.exp (2 * ktLogQ n) = _
  rw [← Real.exp_sub, show ktLogP n + 2 * ktLogQ n - 2 * ktLogQ n = ktLogP n by ring,
    exp_ktLogP_eq_prod]

/-! ### Section 5: Holcombe's infinite product and the line-430 erratum -/

/-- Holcombe's infinite product representation of $\pi$:
$\pi = e^{3/2} \prod_{n \ge 2} \bigl(e(1 - 1/n^2)^{n^2}\bigr)$. -/
theorem holcombe_pi_product :
    Real.pi = Real.exp (3 / 2) *
      ∏' m : ℕ, (Real.exp 1 * (1 - 1 / ((m : ℝ) + 2) ^ 2) ^ ((m + 2) ^ 2)) :=
  Real.holcombe_pi_product

/-- Value of the derivative of Kurokawa's triple sine function at $z = 1$:
$\mathcal{S}_3'(1) = -2\pi$. -/
theorem kurokawaSine_three_deriv_one :
    deriv (Complex.kurokawaSine 3) 1 = -2 * (Real.pi : ℂ) :=
  Complex.deriv_kurokawaSine_three_one

private lemma multipliable_sineThreeFactor (z : ℂ) :
    Multipliable
      (fun m : ℕ ↦ Complex.exp (z ^ 2) * (1 - z ^ 2 / ((m : ℂ) + 2) ^ 2) ^ ((m + 2) ^ 2)) := by
  let f : ℕ → ℂ := fun m ↦ Complex.exp (z ^ 2) * (1 - z ^ 2 / ((m : ℂ) + 2) ^ 2) ^ ((m + 2) ^ 2)
  have hu : Summable (fun m : ℕ ↦ 8 * ‖z‖ ^ 4 / ((m : ℝ) + 2) ^ 2) := by
    have h1 := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact (h1.mul_left (8 * ‖z‖ ^ 4)).congr fun m ↦ by push_cast; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * ‖z‖) (4 * ‖z‖ ^ 4 + 1))
  have hbound : ∀ᶠ m in atTop, ‖f m - 1‖ ≤ 8 * ‖z‖ ^ 4 / ((m : ℝ) + 2) ^ 2 := by
    rw [eventually_atTop]
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm_gt : max (2 * ‖z‖) (4 * ‖z‖ ^ 4 + 1) < (m : ℝ) + 2 :=
      lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ m + 2))
    have hm1 : 2 * ‖z‖ < (m : ℝ) + 2 := lt_of_le_of_lt (le_max_left _ _) hm_gt
    have hm2 : 4 * ‖z‖ ^ 4 + 1 < (m : ℝ) + 2 := lt_of_le_of_lt (le_max_right _ _) hm_gt
    have hden_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    set w : ℂ := z ^ 2 / ((m : ℂ) + 2) ^ 2
    have hden : ‖(m : ℂ) + 2‖ = (m : ℝ) + 2 := by
      have hcast : (m : ℂ) + 2 = (((m : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    have hw_norm : ‖w‖ ≤ ‖z‖ ^ 2 / ((m : ℝ) + 2) ^ 2 := by
      rw [norm_div, norm_pow, norm_pow, hden]
    have hw_half : ‖w‖ ≤ 1 / 4 := by
      refine hw_norm.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg z]
    have h1w_ne : 1 - w ≠ 0 := fun h ↦ by
      rw [(sub_eq_zero.mp h).symm, norm_one] at hw_half; norm_num at hw_half
    have hfac_eq : f m = Complex.exp ((((m + 2) ^ 2 : ℕ) : ℂ) * (Complex.log (1 - w) + w)) := by
      dsimp only [f]
      change Complex.exp (z ^ 2) * (1 - w) ^ ((m + 2) ^ 2) = _
      rw [← Complex.cpow_natCast (1 - w) ((m + 2) ^ 2),
        Complex.cpow_def_of_ne_zero h1w_ne, ← Complex.exp_add]
      congr 1
      have hden_ne : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      have hmul : (((m + 2) ^ 2 : ℕ) : ℂ) * w = z ^ 2 := by
        dsimp only [w]; push_cast; field_simp [hden_ne]
      rw [mul_add, hmul]; ring
    have hlog_le : ‖Complex.log (1 - w) + w‖ ≤ ‖w‖ ^ 2 := by
      have hw_lt : ‖-w‖ < 1 := by rw [norm_neg]; exact lt_of_le_of_lt hw_half (by norm_num)
      have hlog_eq :
          Complex.log (1 - w) + w = Complex.log (1 + -w) - Complex.logTaylor 2 (-w) := by
        rw [Complex.logTaylor_succ, Complex.logTaylor_succ, Complex.logTaylor_zero]
        simp [sub_eq_add_neg]
      have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hlt := Complex.norm_log_sub_logTaylor_le 1 hw_lt
      rw [← hlog_eq, norm_neg] at hlt
      norm_num at hlt
      exact hlt.trans (by calc ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
        _ = ‖w‖ ^ 2 := by ring)
    have hexp_norm :
        ‖(((m + 2) ^ 2 : ℕ) : ℂ) * (Complex.log (1 - w) + w)‖ ≤
          4 * ‖z‖ ^ 4 / ((m : ℝ) + 2) ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, show (((m + 2) ^ 2 : ℕ) : ℝ) = ((m : ℝ) + 2) ^ 2 by
        push_cast; ring]
      have hpow : ‖w‖ ^ 2 ≤ (‖z‖ ^ 2 / ((m : ℝ) + 2) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
      have hstep : ((m : ℝ) + 2) ^ 2 * ‖w‖ ^ 2 ≤ ‖z‖ ^ 4 / ((m : ℝ) + 2) ^ 2 := by
        calc ((m : ℝ) + 2) ^ 2 * ‖w‖ ^ 2
            ≤ ((m : ℝ) + 2) ^ 2 * (‖z‖ ^ 2 / ((m : ℝ) + 2) ^ 2) ^ 2 := by gcongr
          _ = ‖z‖ ^ 4 / ((m : ℝ) + 2) ^ 2 := by field_simp [hden_pos.ne']
      refine (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans (hstep.trans ?_)
      exact div_le_div_of_nonneg_right
        (by nlinarith [pow_nonneg (norm_nonneg z) 4]) (by positivity)
    have hexp_le_one : ‖(((m + 2) ^ 2 : ℕ) : ℂ) * (Complex.log (1 - w) + w)‖ ≤ 1 := by
      refine hexp_norm.trans ?_
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [sq_nonneg ((m : ℝ) + 2), pow_nonneg (norm_nonneg z) 4]
    rw [hfac_eq]
    exact (Complex.norm_exp_sub_one_le hexp_le_one).trans
      ((mul_le_mul_of_nonneg_left hexp_norm (by norm_num)).trans_eq (by ring))
  have hs_norm : Summable (fun m : ℕ ↦ ‖f m - 1‖) :=
    Summable.of_norm_bounded_eventually_nat hu
      (hbound.mono fun m hm ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hm)
  exact (multipliable_one_add_of_summable hs_norm).congr fun m ↦ add_sub_cancel 1 (f m)

/-- Sharp repair of the difference-quotient identity in Section 5 for all $z \ne 1$:
$(\mathcal{S}_3(z) - \mathcal{S}_3(1)) / (z - 1)
= -e^{3 z^2 / 2} (1 + z) \prod_{n \ge 2} (e^{z^2} (1 - z^2 / n^2)^{n^2})$. -/
theorem kurokawaSine_three_diff_quot_eq {z : ℂ} (hz : z ≠ 1) :
    (Complex.kurokawaSine 3 z - Complex.kurokawaSine 3 1) / (z - 1) =
      -Complex.exp (3 * z ^ 2 / 2) * (1 + z) *
        ∏' m : ℕ,
          (Complex.exp (z ^ 2) * (1 - z ^ 2 / ((m : ℂ) + 2) ^ 2) ^ ((m + 2) ^ 2)) := by
  rw [Complex.kurokawaSine_three_one, sub_zero, Complex.kurokawaSine_three_eq_tprod]
  have hcast : ∀ m : ℕ,
      Complex.exp (z ^ 2) * (1 - z ^ 2 / (((m + 1 : ℕ) : ℂ) + 1) ^ 2) ^ ((m + 1 + 1) ^ 2) =
        Complex.exp (z ^ 2) * (1 - z ^ 2 / ((m : ℂ) + 2) ^ 2) ^ ((m + 2) ^ 2) := fun m ↦ by
    rw [show ((m + 1 : ℕ) : ℂ) + 1 = (m : ℂ) + 2 by push_cast; ring,
      show m + 1 + 1 = m + 2 by omega]
  have hm_tail :
      Multipliable
        (fun m : ℕ ↦
          Complex.exp (z ^ 2) * (1 - z ^ 2 / (((m + 1 : ℕ) : ℂ) + 1) ^ 2) ^ ((m + 1 + 1) ^ 2)) :=
    (multipliable_sineThreeFactor z).congr fun m ↦ (hcast m).symm
  have h0 :
      Complex.exp (z ^ 2) * (1 - z ^ 2 / (((0 : ℕ) : ℂ) + 1) ^ 2) ^ ((0 + 1) ^ 2) =
        Complex.exp (z ^ 2) * (1 - z ^ 2) := by simp
  have hshift := tprod_eq_zero_mul' (f := fun n : ℕ ↦
    Complex.exp (z ^ 2) * (1 - z ^ 2 / ((n : ℂ) + 1) ^ 2) ^ ((n + 1) ^ 2)) hm_tail
  rw [hshift, h0, tprod_congr hcast]
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hexp : Complex.exp (z ^ 2 / 2) * Complex.exp (z ^ 2) = Complex.exp (3 * z ^ 2 / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hquot : (1 - z ^ 2) / (z - 1) = -(1 + z) := by field_simp [hz1]; ring
  calc
    Complex.exp (z ^ 2 / 2) * (Complex.exp (z ^ 2) * (1 - z ^ 2) *
        ∏' m : ℕ, (Complex.exp (z ^ 2) * (1 - z ^ 2 / ((m : ℂ) + 2) ^ 2) ^ ((m + 2) ^ 2))) /
        (z - 1)
      = (Complex.exp (z ^ 2 / 2) * Complex.exp (z ^ 2)) * ((1 - z ^ 2) / (z - 1)) *
          ∏' m : ℕ, (Complex.exp (z ^ 2) * (1 - z ^ 2 / ((m : ℂ) + 2) ^ 2) ^ ((m + 2) ^ 2)) := by
        ring
    _ = _ := by rw [hexp, hquot]; ring

/-- Explicit counterexample at $x = 0$ disproving the literal difference-quotient formula in
Section 5: the left-hand side evaluates to $-1$, whereas the right-hand side evaluates to
$-\pi$. -/
theorem erratum_holcombe_line430_disproof :
    ((Complex.kurokawaSine 3 (0 : ℂ) - Complex.kurokawaSine 3 1) / ((0 : ℂ) - 1)) ≠
      -Complex.exp (3 / 2) * (1 + (0 : ℂ)) *
        (((∏' m : ℕ, (Real.exp 1 * (1 - 1 / ((m : ℝ) + 2) ^ 2) ^ ((m + 2) ^ 2)) : ℝ) : ℂ)) := by
  intro h
  have hlhs :
      (Complex.kurokawaSine 3 (0 : ℂ) - Complex.kurokawaSine 3 1) / ((0 : ℂ) - 1) = -1 := by
    rw [Complex.kurokawaSine_three_zero, Complex.kurokawaSine_three_one]
    norm_num
  have hrhs :
      -Complex.exp (3 / 2) * (1 + (0 : ℂ)) *
          (((∏' m : ℕ, (Real.exp 1 * (1 - 1 / ((m : ℝ) + 2) ^ 2) ^ ((m + 2) ^ 2)) : ℝ) : ℂ)) =
        -(Real.pi : ℂ) := by
    have hexp : Complex.exp (3 / 2 : ℂ) = ((Real.exp (3 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [hexp, add_zero, mul_one, neg_mul, ← Complex.ofReal_mul, ← holcombe_pi_product]
  rw [hlhs, hrhs] at h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
  linarith [Real.pi_gt_three]

end Papers.arxiv_2205_09492
