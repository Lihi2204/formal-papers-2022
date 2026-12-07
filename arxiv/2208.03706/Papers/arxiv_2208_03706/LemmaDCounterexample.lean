module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v2,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.ForelliRudin

import PaperLib.Analysis.InnerFunctionRegularity.Sharpness
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Counterexample to $p^* > 0$ Defect–Derivative Comparability

Establishes `not_innerDefectIntegral_comparable_of_pStar_pos` on genuine unit-disc carriers: for
$S(z) = \exp((z + 1)/(z - 1))$ and $f(z) = (1 - z)^{10}\exp(-2(z + 1)/(z - 1)) \in H(\mathbb{D})$
at $(p, q, s, p^*, a) = (5, 3, 0, 2, 0)$, `innerDerivIntegral` is finite while `innerDefectIntegral`
equals `⊤`, under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2208.03706».not_innerDefectIntegral_comparable_of_pStar_pos`

## Source correspondence
`main.tex` (`arXiv:2208.03706v2`), Section 3, Lemma D
(`\label{2F-Inner}`, lines 409–415).

## Formalization notes
See `Papers.«arxiv-2208.03706».LemmaD` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2208_03706

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

noncomputable section

private lemma diskArea_ae_mem_ball_ce : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]

private lemma one_sub_norm_sq_pos_ce {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

section LemmaDCounterexample
private lemma atomicCounterexample_box_bound (m j : ℕ) (hmj : m + 100 ≤ j) (hj20 : 20 ≤ j) :
    let a : ℝ := (2 : ℝ) ^ (-((4 * j : ℕ) : ℝ))
    let b : ℝ := (2 : ℝ) ^ (-((3 * j : ℕ) : ℝ))
    let B : Set ℂ := {z : ℂ | 1 - z.re ∈ Set.Ioo (a / 2) a ∧ z.im ∈ Set.Ioo (b / 2) b}
    let S : ℂ → ℂ := Complex.atomicDiskSingularInner
    let f : ℂ → ℂ := fun z ↦ (1 - z) ^ (10 : ℕ) * Complex.exp (-2 * ((z + 1) / (z - 1)))
    B ⊆ ball (0 : ℂ) 1 ∧
    Complex.diskArea B = ENNReal.ofReal (Real.pi⁻¹ * (a * b / 4)) ∧
    ∀ z ∈ B, ENNReal.ofReal (Real.pi * (Nat.factorial 35 : ℝ) * (m + 1 : ℝ) *
        (4 / (a * b)) * Real.pi) ≤
      ENNReal.ofReal (‖f z‖ ^ (2 : ℝ) * (1 - ‖S z‖ ^ 2) ^ (5 : ℝ) *
        (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
        (1 - ‖Complex.mobiusInvolution 0 z‖ ^ 2) ^ (0 : ℝ)) := by
  intro a b B S f
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have ha_le : a ≤ (2 : ℝ) ^ (-(80 : ℝ)) := by
    dsimp only [a]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (80 : ℝ) ≤ ((4 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : 80 ≤ 4 * j)
    linarith
  have hb2_le_a : b ^ 2 ≤ a * (2 : ℝ) ^ (-(2 * (j : ℝ))) := by
    dsimp only [a, b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast; linarith
  have hpow_j : b ^ 2 ≤ a / 4 := by
    calc b ^ 2 ≤ a * (2 : ℝ) ^ (-(2 * (j : ℝ))) := hb2_le_a
      _ ≤ a * (2 : ℝ) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by
            have hjR : (20 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj20
            linarith)) ha_pos.le
      _ = a / 4 := by norm_num; ring
  have ha_small : a < 1 / 4 := ha_le.trans_lt (by norm_num)
  have hB_meas : MeasurableSet B :=
    ((measurableSet_Ioo.preimage (measurable_const.sub Complex.continuous_re.measurable)).inter
      (measurableSet_Ioo.preimage Complex.continuous_im.measurable))
  have hB_sub : B ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Real.sqrt_lt' one_pos, one_pow]
    have hx1 : a / 2 < 1 - z.re := hz.1.1
    have hx2 : 1 - z.re < a := hz.1.2
    have hy1 : b / 2 < z.im := hz.2.1
    have hy2 : z.im < b := hz.2.2
    have hzx : z.re ^ 2 = 1 - 2 * (1 - z.re) + (1 - z.re) ^ 2 := by ring
    have hx_sq : (1 - z.re) ^ 2 < a ^ 2 := pow_lt_pow_left₀ hx2 (by linarith) two_ne_zero
    have ha_sq : a ^ 2 < a / 4 := by
      rw [sq]
      exact (mul_lt_mul_of_pos_left ha_small ha_pos).trans_eq (by ring)
    have hy_sq : z.im ^ 2 < b ^ 2 := pow_lt_pow_left₀ hy2 (by linarith) two_ne_zero
    linarith [hpow_j, hzx, hx_sq, ha_sq, hy_sq, hx1]
  have hvol_B : Complex.diskArea B = ENNReal.ofReal (Real.pi⁻¹ * (a * b / 4)) := by
    have hB_pre : B = Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioo (1 - a) (1 - a / 2) ×ˢ Set.Ioo (b / 2) b) := by
      ext z
      simp only [B, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
        Complex.measurableEquivRealProd_apply, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    have hvol_real : volume B = ENNReal.ofReal (a * b / 4) := by
      have hmp := Complex.volume_preserving_equiv_real_prod
      rw [hB_pre, hmp.measure_preimage
        (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        show (1 - a / 2) - (1 - a) = a / 2 by ring, show b - b / 2 = b / 2 by ring,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply hB_meas, Set.inter_eq_left.mpr hB_sub, hvol_real,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  have hre_id : ∀ z : ℂ, ((z + 1) / (z - 1)).re = -(1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := fun z ↦ by
    by_cases hz1 : z = 1
    · subst hz1; simp
    · have hnz : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hden : (z - 1) * star (z - 1) = ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj,
          show z - 1 = -(1 - z) by ring, Complex.normSq_neg]
      have hnum_rw : (z + 1) / (z - 1) = ((z + 1) * star (z - 1)) / ((z - 1) * star (z - 1)) := by
        rw [mul_div_mul_right _ _ (star_ne_zero.mpr hnz)]
      rw [hnum_rw, hden, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
        add_zero, Complex.star_def, Complex.conj_re, Complex.sub_re, Complex.conj_im,
        Complex.sub_im]
      have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq]; ring
  have hre_neg2 : ∀ z : ℂ, (-2 * ((z + 1) / (z - 1))).re = 2 * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 :=
    fun z ↦ by
      rw [show (-2 : ℂ) * ((z + 1) / (z - 1)) = ((-2 : ℝ) : ℂ) * ((z + 1) / (z - 1)) by norm_num,
        Complex.re_ofReal_mul, hre_id]
      ring
  refine ⟨hB_sub, hvol_B, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ ball (0 : ℂ) 1 := hB_sub hz
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_ce hz_ball
  have hx1 : a / 2 < 1 - z.re := hz.1.1
  have hx2 : 1 - z.re < a := hz.1.2
  have hy1 : b / 2 < z.im := hz.2.1
  have hy2 : z.im < b := hz.2.2
  have h1z_sq : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have h1z_sq_le : ‖1 - z‖ ^ 2 ≤ 2 * b ^ 2 := by
    have hx_sq : (1 - z.re) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) hx2.le 2
    have hy_sq : z.im ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hy2.le 2
    have ha2_le : a ^ 2 ≤ b ^ 2 := by
      dsimp only [a, b]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      push_cast; linarith
    linarith [h1z_sq]
  have h1z_sq_ge : b ^ 2 / 4 ≤ ‖1 - z‖ ^ 2 := by
    have hy_sq : (b / 2) ^ 2 ≤ z.im ^ 2 := pow_le_pow_left₀ (by linarith) hy1.le 2
    rw [h1z_sq]; linarith [sq_nonneg (1 - z.re)]
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro h; have h1 := mem_ball_zero_iff.mp hz_ball
    rw [← h, norm_one] at h1; exact lt_irrefl 1 h1))
  have h1z2_ge : a / 2 ≤ 1 - ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hzx : 1 - (z.re ^ 2 + z.im ^ 2) = 2 * (1 - z.re) - (1 - z.re) ^ 2 - z.im ^ 2 := by ring
    have hx_sq : (1 - z.re) ^ 2 < a ^ 2 := pow_lt_pow_left₀ hx2 (by linarith) two_ne_zero
    have ha_sq : a ^ 2 < a / 4 := by
      rw [sq]
      exact (mul_lt_mul_of_pos_left ha_small ha_pos).trans_eq (by ring)
    have hy_sq : z.im ^ 2 < b ^ 2 := pow_lt_pow_left₀ hy2 (by linarith) two_ne_zero
    linarith [hpow_j, hzx, hx_sq, ha_sq, hy_sq, hx1]
  have h1z2_le : 1 - ‖z‖ ^ 2 ≤ 2 * a := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hzx : 1 - (z.re ^ 2 + z.im ^ 2) = 2 * (1 - z.re) - (1 - z.re) ^ 2 - z.im ^ 2 := by ring
    linarith [sq_nonneg (1 - z.re), sq_nonneg z.im, hzx, hx2]
  have hS_norm_le : ‖S z‖ ≤ Real.exp (-2) := by
    dsimp only [S]
    rw [Complex.atomicDiskSingularInner_apply, Complex.norm_exp, hre_id, Real.exp_le_exp]
    have hrat : 2 ≤ (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1z_pos)]
      calc 2 * ‖1 - z‖ ^ 2 ≤ 4 * b ^ 2 := by linarith [h1z_sq_le]
        _ ≤ 4 * (a * (2 : ℝ) ^ (-(2 * (j : ℝ)))) :=
            mul_le_mul_of_nonneg_left hb2_le_a (by norm_num)
        _ ≤ 4 * (a * (1 / 8)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha_pos.le)
              (by norm_num)
            calc (2 : ℝ) ^ (-(2 * (j : ℝ))) ≤ (2 : ℝ) ^ (-(3 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by
                    have hjR : (20 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj20
                    linarith)
              _ = 1 / 8 := by norm_num
        _ = a / 2 := by ring
        _ ≤ 1 - ‖z‖ ^ 2 := h1z2_ge
    have hneg : -(1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 = -((1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2) := by ring
    rw [hneg]; linarith
  have hS_defect : (1 / 2 : ℝ) ≤ 1 - ‖S z‖ ^ 2 := by
    have hexp_le : Real.exp (-2) ≤ 1 / 4 := by
      have h1e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2e : 4 ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1e h1e zero_le_two (Real.exp_pos _).le
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    nlinarith [norm_nonneg (S z), hS_norm_le, hexp_le]
  have hexp_arg : (2 : ℝ) ^ ((2 * j : ℕ) : ℝ) ≤
      2 * (-2 * ((z + 1) / (z - 1))).re := by
    rw [hre_neg2]
    have h1 : 2 * (2 * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2) =
        4 * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by ring
    rw [h1, le_div_iff₀ (sq_pos_of_pos h1z_pos)]
    have hb2_eq : b ^ 2 = (2 : ℝ) ^ (-((6 * j : ℕ) : ℝ)) := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    have hmul_ab : (2 : ℝ) ^ ((2 * j : ℕ) : ℝ) * b ^ 2 = a := by
      rw [hb2_eq]
      dsimp only [a]
      rw [← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    calc (2 : ℝ) ^ ((2 * j : ℕ) : ℝ) * ‖1 - z‖ ^ 2
        ≤ (2 : ℝ) ^ ((2 * j : ℕ) : ℝ) * (2 * b ^ 2) :=
          mul_le_mul_of_nonneg_left h1z_sq_le (by positivity)
      _ = 2 * ((2 : ℝ) ^ ((2 * j : ℕ) : ℝ) * b ^ 2) := by ring
      _ = 2 * a := by rw [hmul_ab]
      _ = 4 * (a / 2) := by ring
      _ ≤ 4 * (1 - ‖z‖ ^ 2) := by linarith [h1z2_ge]
  have hexp_f_ge : ((2 : ℝ) ^ ((2 * j : ℕ) : ℝ)) ^ 35 / (Nat.factorial 35 : ℝ) ≤
      Real.exp (2 * (-2 * ((z + 1) / (z - 1))).re) := by
    have h1 := Real.pow_div_factorial_le_exp ((2 : ℝ) ^ ((2 * j : ℕ) : ℝ)) (by positivity) 35
    exact h1.trans (Real.exp_le_exp.mpr hexp_arg)
  have hf_norm : ‖f z‖ ^ (2 : ℝ) =
      (‖1 - z‖ ^ 2) ^ (10 : ℕ) * Real.exp (2 * (-2 * ((z + 1) / (z - 1))).re) := by
    dsimp only [f]
    rw [norm_mul, norm_pow, Complex.norm_exp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_pow, ← pow_mul, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show 10 * 2 = 2 * 10 by norm_num, pow_mul]
  have h1z_pow10 : (b ^ 2 / 4) ^ (10 : ℕ) ≤ (‖1 - z‖ ^ 2) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (by positivity) h1z_sq_ge 10
  have h1z2_inv : (2 * a) ^ (-2 : ℝ) ≤ (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hz_pos h1z2_le (by norm_num)
  have hS5 : (1 / 2 : ℝ) ^ (5 : ℝ) ≤ (1 - ‖S z‖ ^ 2) ^ (5 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hS_defect (by norm_num)
  have hmain_real : ((b ^ 2 / 4) ^ (10 : ℕ) *
        (((2 : ℝ) ^ ((2 * j : ℕ) : ℝ)) ^ 35 / (Nat.factorial 35 : ℝ))) *
        (1 / 2 : ℝ) ^ (5 : ℝ) * (2 * a) ^ (-2 : ℝ) ≤
      ‖f z‖ ^ (2 : ℝ) * (1 - ‖S z‖ ^ 2) ^ (5 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
        (1 - ‖Complex.mobiusInvolution 0 z‖ ^ 2) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one, hf_norm]
    exact mul_le_mul (mul_le_mul (mul_le_mul h1z_pow10 hexp_f_ge (by positivity) (by positivity))
      hS5 (by positivity) (by positivity)) h1z2_inv (by positivity) (by positivity)
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hmain_real)
  have h2_35 : ((2 : ℝ) ^ ((2 * j : ℕ) : ℝ)) ^ (35 : ℕ) = (2 : ℝ) ^ ((70 * j : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  have hb_20 : (b ^ 2 / 4) ^ (10 : ℕ) = (2 : ℝ) ^ (-((60 * j + 20 : ℕ) : ℝ)) := by
    have hb2_eq : b ^ 2 = (2 : ℝ) ^ (-((6 * j : ℕ) : ℝ)) := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    have h4_eq : (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-(2 : ℝ)) := by norm_num
    rw [hb2_eq, div_eq_mul_inv, h4_eq, ← Real.rpow_add two_pos, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  have ha_m2 : (2 * a) ^ (-2 : ℝ) = (2 : ℝ) ^ (((8 * j - 2 : ℕ) : ℝ)) := by
    have h2a : (2 : ℝ) * a = (2 : ℝ) ^ ((1 : ℝ) - ((4 * j : ℕ) : ℝ)) := by
      dsimp only [a]
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos, sub_eq_add_neg]
    rw [h2a, ← Real.rpow_mul zero_le_two]
    congr 1
    have h8j : (8 * j - 2 : ℝ) = ((8 * j - 2 : ℕ) : ℝ) := by
      have : 2 ≤ 8 * j := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [← h8j]; push_cast; ring
  have hs5 : (1 / 2 : ℝ) ^ (5 : ℝ) = (2 : ℝ) ^ (-(5 : ℝ)) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  have hab_inv : 4 / (a * b) = (2 : ℝ) ^ (((7 * j + 2 : ℕ) : ℝ)) := by
    dsimp only [a, b]
    rw [← Real.rpow_add two_pos, show (4 : ℝ) = (2 : ℝ) ^ ((2 : ℝ)) by norm_num,
      div_eq_mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have hpow_comb : ((b ^ 2 / 4) ^ (10 : ℕ) *
        (((2 : ℝ) ^ ((2 * j : ℕ) : ℝ)) ^ 35 / (Nat.factorial 35 : ℝ))) *
        (1 / 2 : ℝ) ^ (5 : ℝ) * (2 * a) ^ (-2 : ℝ) =
      (2 : ℝ) ^ (((11 * j - 29 : ℕ) : ℝ)) * (4 / (a * b)) / (Nat.factorial 35 : ℝ) := by
    rw [hb_20, h2_35, hs5, ha_m2, hab_inv]
    have h29 : (11 * j - 29 : ℝ) = ((11 * j - 29 : ℕ) : ℝ) := by
      have : 29 ≤ 11 * j := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hj8 : (8 * j - 2 : ℝ) = ((8 * j - 2 : ℕ) : ℝ) := by
      have : 2 ≤ 8 * j := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hLHS_mul : ((2 : ℝ) ^ (-((60 * j + 20 : ℕ) : ℝ)) *
          ((2 : ℝ) ^ ((70 * j : ℕ) : ℝ) / (Nat.factorial 35 : ℝ))) *
          (2 : ℝ) ^ (-(5 : ℝ)) * (2 : ℝ) ^ (((8 * j - 2 : ℕ) : ℝ)) =
        (((2 : ℝ) ^ (-((60 * j + 20 : ℕ) : ℝ)) * (2 : ℝ) ^ ((70 * j : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (-(5 : ℝ)) * (2 : ℝ) ^ (((8 * j - 2 : ℕ) : ℝ)))) /
          (Nat.factorial 35 : ℝ) := by ring
    have hexp_pow : (((2 : ℝ) ^ (-((60 * j + 20 : ℕ) : ℝ)) * (2 : ℝ) ^ ((70 * j : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (-(5 : ℝ)) * (2 : ℝ) ^ (((8 * j - 2 : ℕ) : ℝ)))) =
        (2 : ℝ) ^ (((11 * j - 29 : ℕ) : ℝ)) * (2 : ℝ) ^ (((7 * j + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add two_pos (-((60 * j + 20 : ℕ) : ℝ)) ((70 * j : ℕ) : ℝ),
        ← Real.rpow_add two_pos (-(5 : ℝ)) (((8 * j - 2 : ℕ) : ℝ)),
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; rw [← h29, ← hj8]; push_cast; ring
    rw [hLHS_mul, hexp_pow]
  rw [hpow_comb]
  have hfac_pos : (0 : ℝ) < (Nat.factorial 35 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 35)
  rw [le_div_iff₀ hfac_pos]
  have hbig : Real.pi * (Nat.factorial 35 : ℝ) * (m + 1 : ℝ) * Real.pi *
      (Nat.factorial 35 : ℝ) ≤ (2 : ℝ) ^ (((11 * j - 29 : ℕ) : ℝ)) := by
    have hpi_le4 : Real.pi ≤ 4 := Real.pi_le_four
    have hpow_m_nat : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
      induction k with
      | zero => norm_num
      | succ n ih =>
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        calc n + 1 + 1 ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
          _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left h1 (2 ^ n)
          _ = 2 ^ (n + 1) := by ring
    have hpow_m : (m + 1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow_m_nat m
    have hfac_le210 : (Nat.factorial 35 : ℝ) ≤ (2 : ℝ) ^ (210 : ℕ) := by
      have h1 : ∀ n : ℕ, n ≤ 35 → Nat.factorial n ≤ 35 ^ n := fun n hn ↦ by
        induction n with
        | zero => norm_num
        | succ k ih =>
          calc Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
            _ ≤ 35 * 35 ^ k := Nat.mul_le_mul hn (ih (by omega))
            _ = 35 ^ (k + 1) := by ring
      have h64 : (35 : ℕ) ≤ 2 ^ 6 := by decide
      have h2 : Nat.factorial 35 ≤ 2 ^ 210 :=
        (h1 35 le_rfl).trans ((Nat.pow_le_pow_left h64 35).trans_eq (by rw [← pow_mul]))
      exact_mod_cast h2
    have h11j_ge : (Nat.factorial 35 : ℝ) ^ 2 * 16 ≤ (2 : ℝ) ^ (430 : ℕ) := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      calc (Nat.factorial 35 : ℝ) ^ 2 * 16
          = (Nat.factorial 35 : ℝ) ^ 2 * (2 : ℝ) ^ (4 : ℕ) := by rw [h24]
        _ ≤ ((2 : ℝ) ^ (210 : ℕ)) ^ 2 * (2 : ℝ) ^ (4 : ℕ) := by gcongr
        _ = (2 : ℝ) ^ (424 : ℕ) := by rw [← pow_mul, ← pow_add]
        _ ≤ (2 : ℝ) ^ (430 : ℕ) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    rw [Real.rpow_natCast]
    have hsub_ge : 430 ≤ 11 * j - 29 - m := by omega
    calc Real.pi * (Nat.factorial 35 : ℝ) * (m + 1 : ℝ) * Real.pi * (Nat.factorial 35 : ℝ)
        ≤ 4 * (Nat.factorial 35 : ℝ) * (2 : ℝ) ^ m * 4 * (Nat.factorial 35 : ℝ) := by
          gcongr
      _ = (2 : ℝ) ^ m * ((Nat.factorial 35 : ℝ) ^ 2 * 16) := by ring
      _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (430 : ℕ) := by gcongr
      _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (11 * j - 29 - m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hsub_ge) (by positivity)
      _ = (2 : ℝ) ^ (11 * j - 29) := by
          rw [← pow_add, show m + (11 * j - 29 - m) = 11 * j - 29 by omega]
  calc Real.pi * (Nat.factorial 35 : ℝ) * (m + 1 : ℝ) * (4 / (a * b)) * Real.pi *
        (Nat.factorial 35 : ℝ)
      = (Real.pi * (Nat.factorial 35 : ℝ) * (m + 1 : ℝ) * Real.pi *
          (Nat.factorial 35 : ℝ)) * (4 / (a * b)) := by ring
    _ ≤ (2 : ℝ) ^ (((11 * j - 29 : ℕ) : ℝ)) * (4 / (a * b)) :=
        mul_le_mul_of_nonneg_right hbig (by positivity)

/-- **Counterexample to weighted inner defect–derivative comparability at $p^* > 0$**:
for $p = 5$, $q = 3$, $s = 0$, $p^* = 2$, $a = 0$, the atomic singular inner function
$S(z) = \exp((z + 1)/(z - 1))$, and the holomorphic weight
$f(z) = (1 - z)^{10} \exp(-2(z + 1)/(z - 1))$, all parameter bounds
($1 \le p$, $-2 < q$, $0 \le s$, $0 < p^*$, $0 < q + s + 1$, $q + s + 1 < p$) and
$a \in \mathbb{D}$ hold, $S$ is an inner function on $\mathbb{D}$, $f$ is holomorphic on
$\mathbb{D}$, and `innerDerivIntegral 5 3 0 2 f S 0 < ⊤`, yet
`innerDefectIntegral 5 3 0 2 f S 0 = ⊤`. -/
theorem not_innerDefectIntegral_comparable_of_pStar_pos :
    ∃ (p q s pStar : ℝ) (a : ℂ) (f S : ℂ → ℂ),
      1 ≤ p ∧ -2 < q ∧ 0 ≤ s ∧ 0 < pStar ∧ 0 < q + s + 1 ∧ q + s + 1 < p ∧
      a ∈ ball (0 : ℂ) 1 ∧ Complex.IsDiskInnerFunction S ∧
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      innerDerivIntegral p q s pStar f S a < ⊤ ∧
      innerDefectIntegral p q s pStar f S a = ⊤ := by
  let S : ℂ → ℂ := Complex.atomicDiskSingularInner
  let f : ℂ → ℂ := fun z ↦ (1 - z) ^ (10 : ℕ) * Complex.exp (-2 * ((z + 1) / (z - 1)))
  have hS_inner : Complex.IsDiskInnerFunction S :=
    Complex.isDiskInnerFunction_atomicDiskSingularInner
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro h; have h1 := mem_ball_zero_iff.mp hz; rw [h, norm_one] at h1; exact lt_irrefl 1 h1)
    have hpoly : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) ^ (10 : ℕ)) z :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 10
    have hrat : DifferentiableAt ℂ (fun w : ℂ ↦ (w + 1) / (w - 1)) z :=
      (differentiableAt_id.add (differentiableAt_const (1 : ℂ))).div
        (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))) hz1
    exact (hpoly.mul ((hrat.const_mul (-2 : ℂ)).cexp)).differentiableWithinAt
  have hderiv_S : ∀ z ∈ ball (0 : ℂ) 1,
      deriv S z = -2 / (1 - z) ^ 2 * Complex.exp ((z + 1) / (z - 1)) := fun z hz ↦ by
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro h; have h1 := mem_ball_zero_iff.mp hz; rw [h, norm_one] at h1; exact lt_irrefl 1 h1)
    have hS_eq : S =ᶠ[𝓝 z] fun w ↦ Complex.exp ((w + 1) / (w - 1)) :=
      Filter.Eventually.of_forall fun w ↦ rfl
    have hder : HasDerivAt (fun w ↦ Complex.exp ((w + 1) / (w - 1)))
        (Complex.exp ((z + 1) / (z - 1)) * (((1 * (z - 1) - (z + 1) * 1) / (z - 1) ^ 2))) z := by
      have hnum : HasDerivAt (fun w : ℂ ↦ w + 1) 1 z := by
        simpa using (hasDerivAt_id z).add_const (1 : ℂ)
      have hden : HasDerivAt (fun w : ℂ ↦ w - 1) 1 z := by
        simpa using (hasDerivAt_id z).sub_const (1 : ℂ)
      exact (hnum.div hden hz1).cexp
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (by
      intro h; have h1 := mem_ball_zero_iff.mp hz; rw [← h, norm_one] at h1; exact lt_irrefl 1 h1)
    rw [hS_eq.deriv_eq, hder.deriv, show (z - 1) ^ 2 = (1 - z) ^ 2 by ring]
    field_simp [h1z]
    ring
  have hre_id : ∀ z : ℂ, ((z + 1) / (z - 1)).re = -(1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := fun z ↦ by
    by_cases hz1 : z = 1
    · subst hz1; simp
    · have hnz : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hden : (z - 1) * star (z - 1) = ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj,
          show z - 1 = -(1 - z) by ring, Complex.normSq_neg]
      have hnum_rw : (z + 1) / (z - 1) = ((z + 1) * star (z - 1)) / ((z - 1) * star (z - 1)) := by
        rw [mul_div_mul_right _ _ (star_ne_zero.mpr hnz)]
      rw [hnum_rw, hden, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
        add_zero, Complex.star_def, Complex.conj_re, Complex.sub_re, Complex.conj_im,
        Complex.sub_im]
      have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq]; ring
  have hre_neg2 : ∀ z : ℂ, (-2 * ((z + 1) / (z - 1))).re = 2 * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 :=
    fun z ↦ by
      rw [show (-2 : ℂ) * ((z + 1) / (z - 1)) = ((-2 : ℝ) : ℂ) * ((z + 1) / (z - 1)) by norm_num,
        Complex.re_ofReal_mul, hre_id]
      ring
  have hderiv_fin : innerDerivIntegral 5 3 0 2 f S 0 < ⊤ := by
    rw [innerDerivIntegral_def]
    have hpt : ∀ᵐ z ∂Complex.diskArea,
        ENNReal.ofReal (‖f z‖ ^ (2 : ℝ) * ‖deriv S z‖ ^ (5 : ℝ) * (1 - ‖z‖ ^ 2) ^ (3 : ℝ) *
          (1 - ‖Complex.mobiusInvolution 0 z‖ ^ 2) ^ (0 : ℝ)) ≤
          ENNReal.ofReal (32 * 2 ^ 10) := by
      filter_upwards [diskArea_ae_mem_ball_ce] with z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_ce hz
      have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
        intro h; rw [← h, norm_one] at hz1; exact lt_irrefl 1 hz1))
      have h1z_le2 : ‖1 - z‖ ≤ 2 := (norm_sub_le 1 z).trans (by rw [norm_one]; linarith)
      have hre_sum : 2 * (-2 * ((z + 1) / (z - 1))).re + 5 * ((z + 1) / (z - 1)).re =
          -(1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
        rw [hre_neg2, hre_id]; ring
      have hexp_le1 :
          Real.exp (2 * (-2 * ((z + 1) / (z - 1))).re + 5 * ((z + 1) / (z - 1)).re) ≤ 1 := by
        rw [Real.exp_le_one_iff, hre_sum]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hz_pos]) (sq_nonneg _)
      have hval_le : ‖f z‖ ^ (2 : ℝ) * ‖deriv S z‖ ^ (5 : ℝ) * (1 - ‖z‖ ^ 2) ^ (3 : ℝ) *
          (1 - ‖Complex.mobiusInvolution 0 z‖ ^ 2) ^ (0 : ℝ) ≤ 32 * 2 ^ 10 := by
        rw [Real.rpow_zero, mul_one, hderiv_S z hz]
        have hf_norm : ‖f z‖ ^ (2 : ℝ) =
            ‖1 - z‖ ^ (20 : ℝ) * Real.exp (2 * (-2 * ((z + 1) / (z - 1))).re) := by
          dsimp only [f]
          rw [norm_mul, norm_pow, Complex.norm_exp,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
            ← pow_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
          norm_cast
        have hS'_norm : ‖-2 / (1 - z) ^ 2 * Complex.exp ((z + 1) / (z - 1))‖ ^ (5 : ℝ) =
            32 * ‖1 - z‖ ^ (-10 : ℝ) * Real.exp (5 * ((z + 1) / (z - 1)).re) := by
          rw [norm_mul, norm_div, norm_neg, Complex.norm_ofNat, norm_pow, Complex.norm_exp,
            show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, div_pow,
            ← pow_mul, ← Real.exp_nat_mul, div_eq_mul_inv,
            show ((2 : ℝ) ^ (5 : ℕ)) = 32 by norm_num,
            show (‖1 - z‖ ^ (10 : ℕ))⁻¹ = ‖1 - z‖ ^ (-10 : ℝ) by
              rw [Real.rpow_neg h1z_pos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]]
        rw [hf_norm, hS'_norm]
        have hpow_comb : ‖1 - z‖ ^ (20 : ℝ) * ‖1 - z‖ ^ (-10 : ℝ) = ‖1 - z‖ ^ (10 : ℕ) := by
          rw [← Real.rpow_add h1z_pos, show (20 : ℝ) + -10 = ((10 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        calc ‖1 - z‖ ^ (20 : ℝ) * Real.exp (2 * (-2 * ((z + 1) / (z - 1))).re) *
              (32 * ‖1 - z‖ ^ (-10 : ℝ) * Real.exp (5 * ((z + 1) / (z - 1)).re)) *
              (1 - ‖z‖ ^ 2) ^ (3 : ℝ)
            = 32 * (‖1 - z‖ ^ (20 : ℝ) * ‖1 - z‖ ^ (-10 : ℝ)) *
                Real.exp (2 * (-2 * ((z + 1) / (z - 1))).re + 5 * ((z + 1) / (z - 1)).re) *
                (1 - ‖z‖ ^ 2) ^ (3 : ℝ) := by
              rw [Real.exp_add]; ring
          _ ≤ 32 * (2 : ℝ) ^ (10 : ℕ) * 1 * 1 := by
              rw [hpow_comb]
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ h1z_pos.le h1z_le2 10) (by norm_num)) hexp_le1
                (Real.exp_pos _).le (by positivity))
                (Real.rpow_le_one hz_pos.le (by nlinarith [norm_nonneg z]) (by norm_num))
                (by positivity) (by positivity)
          _ = 32 * 2 ^ 10 := by ring
      exact ENNReal.ofReal_le_ofReal hval_le
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_const, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, Complex.volume_ball]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))
  have hdef_top : innerDefectIntegral 5 3 0 2 f S 0 = ⊤ := by
    rw [innerDefectIntegral_def]
    by_contra hne
    let C := ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ (2 : ℝ) * (1 - ‖S z‖ ^ 2) ^ (5 : ℝ) *
      (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
      (1 - ‖Complex.mobiusInvolution 0 z‖ ^ 2) ^ (0 : ℝ)) ∂Complex.diskArea
    have hC : C < ⊤ := by
      have hC_eq : C = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ (2 : ℝ) * (1 - ‖S z‖ ^ 2) ^ (5 : ℝ) *
          (1 - ‖z‖ ^ 2) ^ ((3 : ℝ) - 5) *
          (1 - ‖Complex.mobiusInvolution 0 z‖ ^ 2) ^ (0 : ℝ)) ∂Complex.diskArea := by
        norm_num [C]
      rw [hC_eq]; exact lt_top_iff_ne_top.mpr hne
    obtain ⟨m : ℕ, hm⟩ := exists_nat_gt (ENNReal.toReal C)
    let j : ℕ := max 20 (m + 100)
    let a : ℝ := (2 : ℝ) ^ (-((4 * j : ℕ) : ℝ))
    let b : ℝ := (2 : ℝ) ^ (-((3 * j : ℕ) : ℝ))
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    let B : Set ℂ := {z : ℂ | 1 - z.re ∈ Set.Ioo (a / 2) a ∧ z.im ∈ Set.Ioo (b / 2) b}
    have hB_meas : MeasurableSet B :=
      ((measurableSet_Ioo.preimage (measurable_const.sub Complex.continuous_re.measurable)).inter
        (measurableSet_Ioo.preimage Complex.continuous_im.measurable))
    obtain ⟨_, hvol_B, hB_pt⟩ :=
      atomicCounterexample_box_bound m j (le_max_right _ _) (le_max_left _ _)
    have hconst_B : ENNReal.ofReal (Real.pi * (Nat.factorial 35 : ℝ) * (m + 1 : ℝ) *
          (4 / (a * b)) * Real.pi) * Complex.diskArea B ≤
        ∫⁻ z in B, ENNReal.ofReal (‖f z‖ ^ (2 : ℝ) * (1 - ‖S z‖ ^ 2) ^ (5 : ℝ) *
          (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
          (1 - ‖Complex.mobiusInvolution 0 z‖ ^ 2) ^ (0 : ℝ)) ∂Complex.diskArea := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hB_meas hB_pt
    have hfin_lt : C < ENNReal.ofReal (m + 1 : ℝ) := by
      rw [← ENNReal.ofReal_toReal hC.ne]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
    have hle_C : ENNReal.ofReal (m + 1 : ℝ) ≤ C := by
      refine le_trans ?_ ((hconst_B).trans (setLIntegral_le_lintegral B _))
      rw [hvol_B, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial 35 : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos 35)
      have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      calc (m + 1 : ℝ) = 1 * 1 * (m + 1 : ℝ) * 1 := by ring
        _ ≤ Real.pi * (Nat.factorial 35 : ℝ) * (m + 1 : ℝ) * 1 := by gcongr
        _ = Real.pi * (Nat.factorial 35 : ℝ) * (m + 1 : ℝ) * (4 / (a * b)) * Real.pi *
              (Real.pi⁻¹ * (a * b / 4)) := by
            field_simp [Real.pi_pos.ne', ha_pos.ne', hb_pos.ne']
    exact hfin_lt.not_ge hle_C
  exact ⟨5, 3, 0, 2, 0, f, S, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, mem_ball_self zero_lt_one, hS_inner, hf_diff, hderiv_fin, hdef_top⟩


end LemmaDCounterexample

end

end Papers.arxiv_2208_03706
