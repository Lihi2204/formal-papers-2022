module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lang, Hamilton Wan, Nancy Xu,
   "Distributions of hook lengths divisible by two or three", arXiv:2207.06486,
   https://arxiv.org/abs/2207.06486, DOI: https://doi.org/10.1016/j.jnt.2022.11.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2207_06486.SaddlePointMajor

import PaperLib.Combinatorics.Partition.ColoredAsymptotic
import PaperLib.Combinatorics.Partition.SaddlePoint
import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds

/-!
# Saddle-Point Asymptotics for Hook-Divisibility Polynomials

This module proves the full saddle-point asymptotic formula for $P_t(n, \exp(\alpha / \sqrt{n}))$
for all integers $t \ge 2$ and $\alpha \in i\mathbb{R}$ (`α.re = 0`) with relative error
$O_\alpha(n^{-1/7})$, generalizing the $t \in \{2, 3\}$ statement of Lang–Wan–Xu
(`arXiv:2207.06486v2`) to every $t \ge 2$ under standard Lean axioms. Combining the major-arc
estimate from `Papers.arxiv_2207_06486.SaddlePointMajor` with minor-arc bounds away from and
near roots of unity $e^{2\pi i j / t}$ yields `prop_formula_hookDivPoly`,
`prop_formula_hookDivPoly_mul_one_add`, and `tendsto_eval_hookDivPoly_div_card_partition`.

## Source correspondence

Source file: `hooklengthdistributionsv2.tex`
(`arXiv:2207.06486v2`):
- `\label{prop:formula_P(n, x)}` (lines 601–624): `prop_formula_hookDivPoly`,
  `prop_formula_hookDivPoly_mul_one_add`, `tendsto_eval_hookDivPoly_div_card_partition`.
-/

public section

namespace Papers.arxiv_2207_06486

open Asymptotics Filter MeasureTheory
open scoped BigOperators Real Topology

/-! ### Step 1: Product majorants, logarithm series, and trigonometric lower bounds -/

private lemma sq_norm_one_sub_mul_cexp (r φ : ℝ) :
    ‖1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))‖ ^ 2 =
      r ^ 2 - 2 * r * Real.cos φ + 1 := by
  rw [show 1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) =
      1 - (r : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) by push_cast; ring_nf,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ

private lemma exp_div_eight_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    Real.exp (x / 8) ≤ 1 + x := by
  have h1 : 1 - x / 8 ≤ Real.exp (-x / 8) := by linarith [Real.add_one_le_exp (-x / 8)]
  have h3 := (by nlinarith : 1 ≤ (1 + x) * (1 - x / 8)).trans
    (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg (x / 8))
  rwa [one_mul, mul_assoc, ← Real.exp_add, show -x / 8 + x / 8 = 0 by ring, Real.exp_zero,
    mul_one] at h4

private lemma norm_inv_one_sub_mul_cexp_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ) :
    ‖(1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))⁻¹‖ ≤
      (1 - r)⁻¹ * Real.exp (-r * (1 - Real.cos φ) / 8) := by
  have hcos_lo := Real.neg_one_le_cos φ; have hcos_hi := Real.cos_le_one φ
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hexp := exp_div_eight_le_one_add (x := 2 * r * (1 - Real.cos φ))
    (by nlinarith) (by nlinarith)
  have hsq_ge : ((1 - r) * Real.exp (r * (1 - Real.cos φ) / 8)) ^ 2 ≤
      ‖1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))‖ ^ 2 := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show r * (1 - Real.cos φ) / 8 + r * (1 - Real.cos φ) / 8 =
        2 * r * (1 - Real.cos φ) / 8 by ring]
    refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_
    rw [sq_norm_one_sub_mul_cexp]
    nlinarith [mul_le_of_le_one_left (by nlinarith : 0 ≤ 2 * r * (1 - Real.cos φ))
      (by nlinarith : (1 - r) ^ 2 ≤ 1)]
  have hw_ge : (1 - r) * Real.exp (r * (1 - Real.cos φ) / 8) ≤
      ‖1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))‖ := by
    nlinarith [norm_nonneg (1 - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))),
      (by positivity : 0 < (1 - r) * Real.exp (r * (1 - Real.cos φ) / 8))]
  rw [norm_inv]; exact (inv_anti₀ (by positivity) hw_ge).trans_eq <| by
    rw [mul_inv, ← Real.exp_neg]; congr 2; ring

private lemma qPochhammerInf_real_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < TauCeti.qPochhammerInf r r := by
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  exact lt_of_le_of_ne (ge_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm r)
    (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hr1 hr0 hr1.le m).le))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr_norm hr_norm).symm

private lemma norm_inv_qPochhammerInf_cexp_le {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) (K : ℕ)
    (hKρ : (K : ℝ) * ρ ≤ 1) :
    ‖(TauCeti.qPochhammerInf (Complex.exp (-((ρ : ℂ) + Complex.I * (θ : ℂ))))
        (Complex.exp (-((ρ : ℂ) + Complex.I * (θ : ℂ)))))⁻¹‖ ≤
      (TauCeti.qPochhammerInf (Real.exp (-ρ)) (Real.exp (-ρ)))⁻¹ *
        Real.exp (-Real.exp (-1) / 8 * ∑ j ∈ Finset.Icc 1 K, (1 - Real.cos ((j : ℝ) * θ))) := by
  let q : ℂ := Complex.exp (-((ρ : ℂ) + Complex.I * (θ : ℂ))); let qR : ℝ := Real.exp (-ρ)
  have hqR0 : 0 < qR := Real.exp_pos _
  have hqR1 : qR < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqR_norm : ‖qR‖ < 1 := by simpa [Real.norm_of_nonneg hqR0.le] using hqR1
  have hq_norm : ‖q‖ < 1 := by
    rwa [show ‖q‖ = qR by dsimp [q, qR]; rw [Complex.norm_exp]; congr 1; simp]
  let fC : ℕ → ℂ := fun k ↦ (1 - q ^ (k + 1))⁻¹; let fR : ℕ → ℝ := fun k ↦ (1 - qR ^ (k + 1))⁻¹
  have hpC := (hasProd_one_sub_pow_succ hq_norm).inv₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm)
  have hpR_tend : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, fR k) atTop
      (𝓝 (TauCeti.qPochhammerInf qR qR)⁻¹) :=
    ((TauCeti.tendsto_qPochhammer hqR_norm qR).inv₀
      (qPochhammerInf_real_pos hqR0.le hqR1).ne').congr fun N ↦ by
      simp [fR, TauCeti.qPochhammer_def, Finset.prod_inv_distrib, pow_succ']
  have hfR0 : ∀ k : ℕ, 0 ≤ fR k :=
    fun _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hqR0.le hqR1.le))
  have hfac : ∀ k : ℕ, ‖fC k‖ ≤ fR k *
      Real.exp (-qR ^ (k + 1) * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)) / 8) := fun k ↦ by
    have hqk : q ^ (k + 1) = ((qR ^ (k + 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) := by
      dsimp [q, qR]; rw [← Complex.exp_nat_mul, ← Real.exp_nat_mul, Complex.ofReal_exp,
        ← Complex.exp_add]; congr 1; push_cast; ring
    dsimp [fC, fR]; rw [hqk]
    exact norm_inv_one_sub_mul_cexp_le (pow_pos hqR0 _)
      (pow_lt_one₀ hqR0.le hqR1 (Nat.succ_ne_zero k)) _
  refine le_of_tendsto_of_tendsto
    (((continuous_norm.tendsto _).comp hpC.tendsto_prod_nat).congr fun N ↦ norm_prod _ fC)
    (hpR_tend.mul_const _) ?_
  filter_upwards [eventually_ge_atTop K] with N hNK
  have hsum_Icc : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
      ∑ j ∈ Finset.Icc 1 M, (1 - Real.cos ((j : ℝ) * θ)) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos M)]
  have hprod1 : ∏ k ∈ Finset.range K, ‖fC k‖ ≤ (∏ k ∈ Finset.range K, fR k) *
      Real.exp (-Real.exp (-1) / 8 * ∑ j ∈ Finset.Icc 1 K, (1 - Real.cos ((j : ℝ) * θ))) := by
    calc ∏ k ∈ Finset.range K, ‖fC k‖ ≤ ∏ k ∈ Finset.range K,
          (fR k * Real.exp (-Real.exp (-1) / 8 * (1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ)))) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
          have hkrho := (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk) :
              ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ)) hρ.le).trans hKρ
          have hqR_ge : Real.exp (-1) ≤ qR ^ (k + 1) := by
            dsimp [qR]; rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith
          have hc : 0 ≤ 1 - Real.cos (((k + 1 : ℕ) : ℝ) * θ) := sub_nonneg.mpr (Real.cos_le_one _)
          exact (hfac k).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hfR0 k))
      _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, hsum_Icc K]
  have hprod2 :
      ∏ i ∈ Finset.range (N - K), ‖fC (K + i)‖ ≤ ∏ i ∈ Finset.range (N - K), fR (K + i) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (hfac (K + i)).trans
      (mul_le_of_le_one_right (hfR0 _) (Real.exp_le_one_iff.mpr (by
        have : 0 ≤ 1 - Real.cos (((K + i + 1 : ℕ) : ℝ) * θ) := sub_nonneg.mpr (Real.cos_le_one _)
        nlinarith [pow_nonneg hqR0.le (K + i + 1)])))
  rw [← Nat.add_sub_of_le hNK, Finset.prod_range_add, Finset.prod_range_add]
  exact (mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (Finset.prod_nonneg fun k _ ↦ hfR0 k) (Real.exp_nonneg _))).trans_eq (by ring)

private lemma hookDivGenFun_eq_zero_mul {t : ℕ} (ht : 1 ≤ t) {x q : ℂ} (hq : ‖q‖ < 1)
    (hxq : ‖x * q ^ t‖ < 1) :
    hookDivGenFun t x q = hookDivGenFun t 0 q *
      ((TauCeti.qPochhammerInf (x * q ^ t) (x * q ^ t))⁻¹) ^ t := by
  rw [hookDivGenFun_eq_qPochhammerInf ht hq hxq, hookDivGenFun_eq_qPochhammerInf ht hq (by simp),
    zero_mul, TauCeti.qPochhammerInf_zero_left, inv_one, one_pow, mul_one]

private lemma norm_saddleIntegrand_eq {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) {α : ℂ}
    (hα : α.re = 0) (u : ℝ) :
    let q : ℂ := Complex.exp (-shiftedSaddleZ t α n u)
    ‖q‖ = Real.exp (-saddleRadius n) ∧ ‖q‖ < 1 ∧
      ‖saddleIntegrand t α n u‖ = Real.exp ((n : ℝ) * saddleRadius n) *
        (‖hookDivGenFun t 0 q‖ *
          ‖(TauCeti.qPochhammerInf (Complex.exp (-quotientSaddleZ t n u))
            (Complex.exp (-quotientSaddleZ t n u)))⁻¹‖ ^ t) := by
  intro q; have hρ_pos := saddleRadius_pos hn
  have hq_norm : ‖q‖ = Real.exp (-saddleRadius n) := by
    dsimp [q]; rw [Complex.norm_exp, Complex.neg_re, re_shiftedSaddleZ]
  have hq : ‖q‖ < 1 := by rw [hq_norm, Real.exp_lt_one_iff]; linarith
  have hxq_eq := exp_alpha_mul_exp_neg_shiftedSaddleZ_pow ht hα n u
  have hxq : ‖Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)) * q ^ t‖ < 1 := by
    rw [hxq_eq, Complex.norm_exp, Complex.neg_re, re_quotientSaddleZ, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos (Nat.cast_pos.mpr ht) hρ_pos)
  refine ⟨hq_norm, hq, ?_⟩; rw [saddleIntegrand_def]; dsimp only
  change ‖Complex.exp ((n : ℂ) * shiftedSaddleZ t α n u) * hookDivGenFun t _ q‖ = _
  rw [hookDivGenFun_eq_zero_mul ht hq hxq, hxq_eq, norm_mul, norm_mul, norm_pow, Complex.norm_exp,
    show ((n : ℂ) * shiftedSaddleZ t α n u).re = (n : ℝ) * saddleRadius n by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
        re_shiftedSaddleZ]]

private lemma tendsto_saddleRadius : Tendsto saddleRadius atTop (𝓝[>] 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ Real.pi / Real.sqrt (6 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hdiv.congr fun _ ↦ saddleRadius_def ▸ rfl)
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ saddleRadius_pos hn⟩)

private lemma n_mul_saddleRadius_add_pi_sq_div {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * saddleRadius n + Real.pi ^ 2 / (6 * saddleRadius n) =
      Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ_pos := saddleRadius_pos hn
  have hsq := pi_sq_div_six_saddleRadius_sq hn; rw [div_eq_iff (by positivity)] at hsq
  have h_eq : (n : ℝ) * saddleRadius n = Real.pi ^ 2 / (6 * saddleRadius n) := by
    rw [eq_div_iff (by positivity)]; linarith
  have h2 : 2 * ((n : ℝ) * saddleRadius n) = Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, mul_pow, saddleRadius_sq hn, Real.sq_sqrt (by positivity)]
    field_simp [hn0.ne']; ring
  linarith

private lemma cexp_neg_quotientSaddleZ_eq (t n : ℕ) (u : ℝ) :
    let j := round ((t : ℝ) * u / (2 * Real.pi))
    let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
    Complex.exp (-quotientSaddleZ t n u) =
      Complex.exp (-((((t : ℝ) * saddleRadius n : ℝ) : ℂ) + Complex.I * (φ : ℂ))) := by
  intro j φ; rw [quotientSaddleZ_def]
  rw [show -((t : ℂ) * ((saddleRadius n : ℂ) + Complex.I * (u : ℂ))) =
      -((((t : ℝ) * saddleRadius n : ℝ) : ℂ) + Complex.I * (φ : ℂ)) +
        ((-j : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by dsimp [φ]; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exists_inv_qPochhammerInf_exp_neg_bound :
    ∃ C > 0, ∃ δ > 0, ∀ {y : ℝ}, 0 < y → y < δ →
      (TauCeti.qPochhammerInf (Real.exp (-y)) (Real.exp (-y)))⁻¹ ≤
        C * Real.exp (Real.pi ^ 2 / (6 * y)) := by
  obtain ⟨C, hC_pos, hC_ev⟩ := QSeries.isEquivalent_inv_qPochhammerInf_exp_neg.isBigO.exists_pos
  have hbd_ev := hC_ev.bound; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbd_ev
  rcases hbd_ev with ⟨δ, hδ_pos, hbd⟩
  refine ⟨C, hC_pos, min δ (2 * Real.pi), lt_min hδ_pos (by positivity), fun {y} hy0 hyδ ↦ ?_⟩
  have h1 := hbd
    (by simpa [Real.dist_eq, abs_of_pos hy0] using lt_of_lt_of_le hyδ (min_le_left _ _)) hy0
  have hsqrt1 : Real.sqrt (y / (2 * Real.pi)) ≤ 1 := Real.sqrt_le_one.mpr
    (div_le_one_of_le₀ (le_of_lt (lt_of_lt_of_le hyδ (min_le_right _ _))) (by positivity))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))] at h1
  exact (Real.le_norm_self _).trans
    (h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_nonneg _) hsqrt1)
      hC_pos.le))

private noncomputable def logQPochSeries (q : ℂ) (m : ℕ) : ℝ :=
  (q ^ (m + 1) / (1 - q ^ (m + 1)) / ((m : ℂ) + 1)).re

private lemma summable_logQPochSeries_and_eq {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (logQPochSeries q) ∧
      Real.log ‖(TauCeti.qPochhammerInf q q)⁻¹‖ = ∑' m : ℕ, logQPochSeries q m := by
  let r : ℕ → ℂ := fun k ↦ q ^ (k + 1)
  have hr : Summable r := by
    simpa [r, pow_succ'] using (summable_geometric_of_norm_lt_one hq).mul_left q
  have h1 : ∀ k : ℕ, ‖r k‖ < 1 := fun k ↦ by
    dsimp [r]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  let F : ℕ × ℕ → ℂ := fun km ↦ r km.1 ^ (km.2 + 1) / ((km.2 : ℂ) + 1)
  have hF : Summable F := Complex.summable_taylorSeries_neg_log hr h1
  have hexp_prod : HasProd (fun k : ℕ ↦ (1 - r k)⁻¹) (Complex.exp (∑' km : ℕ × ℕ, F km)) := by
    refine ((Complex.continuous_exp.tendsto _).comp
      (hF.hasSum.prod_fiberwise fun k ↦ Complex.hasSum_taylorSeries_neg_log' (h1 k))).congr
      fun s ↦ ?_
    rw [Function.comp_apply, Complex.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [Complex.exp_neg,
        Complex.exp_log (sub_ne_zero.mpr fun h ↦ (h1 k).ne (by rw [← h, norm_one]))]
  have hlog_eq : Real.log ‖(TauCeti.qPochhammerInf q q)⁻¹‖ = (∑' km : ℕ × ℕ, F km).re := by
    rw [((hasProd_one_sub_pow_succ hq).inv₀
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)).unique hexp_prod,
      Complex.norm_exp, Real.log_exp]
  have hfib2 : ∀ m : ℕ, HasSum (fun k ↦ F (k, m))
      (q ^ (m + 1) / (1 - q ^ (m + 1)) / ((m : ℂ) + 1)) := fun m ↦ by
    have hm1 : ‖q ^ (m + 1)‖ < 1 := h1 m
    have hgeom : HasSum (fun k ↦ (q ^ (m + 1)) ^ (k + 1)) (q ^ (m + 1) / (1 - q ^ (m + 1))) := by
      simpa [pow_succ', div_eq_mul_inv] using
        (hasSum_geometric_of_norm_lt_one hm1).mul_left (q ^ (m + 1))
    refine (hgeom.div_const ((m : ℂ) + 1)).congr_fun fun k ↦ ?_
    dsimp [F, r]; rw [← pow_mul, ← pow_mul, mul_comm (k + 1) (m + 1)]
  have hseries_C : HasSum (fun m : ℕ ↦ q ^ (m + 1) / (1 - q ^ (m + 1)) / ((m : ℂ) + 1))
      (∑' km : ℕ × ℕ, F km) := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq F]
    exact (hF.comp_injective (Equiv.prodComm ℕ ℕ).injective).hasSum.prod_fiberwise hfib2
  have hseries_R := Complex.reCLM.hasSum hseries_C
  exact ⟨hseries_R.summable, hlog_eq.trans hseries_R.tsum_eq.symm⟩

private lemma norm_one_sub_mul_cexp_ge_sin {r ψ θ₀ : ℝ} (hr : 0 ≤ r) (hθ₀_pos : 0 < θ₀)
    (hθ₀_half : θ₀ ≤ Real.pi / 2) (hψ_lo : θ₀ ≤ ψ) (hψ_hi : ψ ≤ 2 * Real.pi - θ₀) :
    Real.sin θ₀ ≤ ‖1 - (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ))‖ := by
  have hcos_le : Real.cos ψ ≤ Real.cos θ₀ := by
    rcases le_or_gt ψ Real.pi with hψ | hψ
    · exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith, hψ⟩ hψ_lo
    · simpa [Real.cos_two_pi_sub] using Real.strictAntiOn_cos.antitoneOn
        ⟨hθ₀_pos.le, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith⟩
        (by linarith : θ₀ ≤ 2 * Real.pi - ψ)
  have hsin_sq_le : Real.sin θ₀ ^ 2 ≤
      ‖1 - (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ))‖ ^ 2 := by
    rw [sq_norm_one_sub_mul_cexp]; have hsincos := Real.cos_sq_add_sin_sq θ₀
    rcases le_or_gt (Real.cos ψ) 0 with hc | hc
    · nlinarith [Real.sin_sq_le_one θ₀, sq_nonneg r]
    · have hsq_cos : Real.cos ψ ^ 2 ≤ Real.cos θ₀ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (r - Real.cos ψ), Real.cos_sq_add_sin_sq ψ]
  have hsin_pos : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  nlinarith [norm_nonneg (1 - (r : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)))]

private lemma sum_range_inv_succ_le (M : ℕ) :
    ∑ m ∈ Finset.range M, ((m : ℝ) + 1)⁻¹ ≤ 1 + Real.log (max (M : ℝ) 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases M with _ | M
    · simp
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ M by positivity]
      have hM2 : (0 : ℝ) < (M : ℝ) + 1 + 1 := by positivity
      have hlog :=
        Real.one_sub_inv_le_log_of_pos (div_pos hM2 (by positivity : (0 : ℝ) < (M : ℝ) + 1))
      rw [inv_div, Real.log_div hM2.ne' (by positivity)] at hlog
      have hid : ((M : ℝ) + 1 + 1)⁻¹ = 1 - ((M : ℝ) + 1) / ((M : ℝ) + 1 + 1) := by
        field_simp [hM2.ne']; ring
      push_cast at ih ⊢; rw [max_eq_left hM1] at ih
      rw [Finset.sum_range_succ, Nat.cast_succ, max_eq_left (by linarith : (1 : ℝ) ≤ _)]
      linarith

private lemma norm_cpow_half_eq (w : ℂ) : ‖w ^ ((1 : ℂ) / 2)‖ = Real.sqrt ‖w‖ := by
  simpa [Real.sqrt_eq_rpow] using
    Complex.norm_cpow_of_imp (z := w) (w := (1 : ℂ) / 2) (fun _ h ↦ by norm_num at h)

/-! ### Step 2: Minor-arc bound away from $2\pi j / t$ -/

private lemma norm_saddleIntegrand_minor_case1 {t : ℕ} (ht : 2 ≤ t) {α : ℂ} (hα : α.re = 0) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      let j := round ((t : ℝ) * u / (2 * Real.pi))
      let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
      majorCutoff n ≤ |φ| → |φ| ≤ Real.pi →
      ‖saddleIntegrand t α n u‖ ≤
        C * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-2 : ℝ) := by
  have ht0 : (0 : ℝ) < t := by positivity
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := Nat.Partition.exists_pos_le_sum_one_sub_cos
  obtain ⟨C₁, hC₁_pos, δ₁, hδ₁_pos, hC₁⟩ := exists_inv_qPochhammerInf_exp_neg_bound
  have hρ_small : ∀ᶠ n : ℕ in atTop,
      saddleRadius n < δ₁ ∧ (t : ℝ) * saddleRadius n ≤ 1 / 2 :=
    ((tendsto_saddleRadius.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ₁_pos)).and
      (((tendsto_saddleRadius.mono_right nhdsWithin_le_nhds).const_mul (t : ℝ)).eventually
        (Iic_mem_nhds (by norm_num : (t : ℝ) * 0 < 1 / 2)))
  let κ : ℝ := Real.sqrt 6 / (2 * Real.pi * (t : ℝ))
  let c_min : ℝ := min (κ ^ 3) κ; let δ : ℝ := (t : ℝ) * (Real.exp (-1) / 8) * c₀ * c_min
  have hκ_pos : 0 < κ := by positivity
  have hδ_pos : 0 < δ := by positivity
  let C_exp : ℝ := ((28 : ℕ).factorial : ℝ) / δ ^ 28
  refine ⟨C₁ * C_exp, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hρ_small] with n hn ⟨hρδ, htρ⟩ u
  dsimp only; intro hφ_lo hφ_hi
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ_pos := saddleRadius_pos hn; have htρ_pos : 0 < (t : ℝ) * saddleRadius n := by positivity
  let q : ℂ := Complex.exp (-shiftedSaddleZ t α n u)
  obtain ⟨hq_norm, hq, hsad⟩ := norm_saddleIntegrand_eq (by omega : 1 ≤ t) hn hα u
  let j := round ((t : ℝ) * u / (2 * Real.pi)); let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
  let K : ℕ := Nat.floor (1 / ((t : ℝ) * saddleRadius n))
  have h2_le : (2 : ℝ) ≤ 1 / ((t : ℝ) * saddleRadius n) := by rw [le_div_iff₀ htρ_pos]; linarith
  have hK1 : 1 ≤ K := by have : 2 ≤ K := Nat.le_floor h2_le; omega
  have hKρ_le : (K : ℝ) * ((t : ℝ) * saddleRadius n) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) htρ_pos.le).trans_eq
      (one_div_mul_cancel htρ_pos.ne')
  have hK_ge : κ * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (K : ℝ) := by
    have heq : (1 / ((t : ℝ) * saddleRadius n)) / 2 = κ * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [saddleRadius_def]; dsimp only
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), ← Real.sqrt_eq_rpow]
      dsimp [κ]; field_simp [Real.pi_pos.ne', ht0.ne']
    linarith [Nat.sub_one_lt_floor (1 / ((t : ℝ) * saddleRadius n))]
  have hmin_ge : c_min * (n : ℝ) ^ (1 / 14 : ℝ) ≤ min ((K : ℝ) ^ 3 * φ ^ 2) (K : ℝ) := by
    refine le_min ?_ ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
        hκ_pos.le).trans hK_ge))
    have hφ_sq : majorCutoff n ^ 2 ≤ φ ^ 2 := by
      rw [← sq_abs φ]; exact pow_le_pow_left₀ (majorCutoff_pos hn).le hφ_lo 2
    have hcut_sq : majorCutoff n ^ 2 = (n : ℝ) ^ (-(10 / 7 : ℝ)) := by
      rw [majorCutoff_def, sq, ← Real.rpow_add hn0]; norm_num
    have hK3 : κ ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (K : ℝ) ^ 3 := by
      have hp := pow_le_pow_left₀ (by positivity) hK_ge 3
      rwa [mul_pow, ← Real.rpow_mul_natCast hn0.le,
        show (1 / 2 : ℝ) * (3 : ℕ) = (3 / 2 : ℝ) by norm_num] at hp
    calc c_min * (n : ℝ) ^ (1 / 14 : ℝ)
        ≤ (κ ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) * majorCutoff n ^ 2 := by
          rw [hcut_sq, mul_assoc, ← Real.rpow_add hn0,
            show (3 / 2 : ℝ) + -(10 / 7 : ℝ) = 1 / 14 by norm_num]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (K : ℝ) ^ 3 * φ ^ 2 := mul_le_mul hK3 hφ_sq (by positivity) (by positivity)
  have hcos_sum := (mul_le_mul_of_nonneg_left hmin_ge hc₀_pos.le).trans (hc₀ K hK1 φ hφ_hi)
  have hqR_le : (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ ≤
      C₁ * Real.exp (Real.pi ^ 2 / (6 * saddleRadius n)) := hq_norm ▸ hC₁ hρ_pos hρδ
  let q_tR : ℝ := Real.exp (-((t : ℝ) * saddleRadius n))
  have hqtR_pow : ‖q‖ ^ t = q_tR := by rw [hq_norm, ← Real.exp_nat_mul]; congr 1; ring
  have hqtR_pos : 0 < TauCeti.qPochhammerInf q_tR q_tR :=
    qPochhammerInf_real_pos (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  have hinv_t : ‖(TauCeti.qPochhammerInf (Complex.exp (-quotientSaddleZ t n u))
      (Complex.exp (-quotientSaddleZ t n u)))⁻¹‖ ^ t ≤
      ((TauCeti.qPochhammerInf q_tR q_tR)⁻¹) ^ t * Real.exp (-δ * (n : ℝ) ^ (1 / 14 : ℝ)) := by
    rw [cexp_neg_quotientSaddleZ_eq]
    have hcos_exp : -Real.exp (-1) / 8 * ∑ j ∈ Finset.Icc 1 K, (1 - Real.cos ((j : ℝ) * φ)) ≤
        -(Real.exp (-1) / 8) * (c₀ * (c_min * (n : ℝ) ^ (1 / 14 : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hcos_sum (by positivity : 0 ≤ Real.exp (-1) / 8); linarith
    have h1 := (norm_inv_qPochhammerInf_cexp_le htρ_pos φ K hKρ_le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcos_exp) (inv_nonneg.mpr hqtR_pos.le))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 t).trans_eq (by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; dsimp [δ]; ring)
  have hdecay : Real.exp (-δ * (n : ℝ) ^ (1 / 14 : ℝ)) ≤ C_exp * (n : ℝ) ^ (-2 : ℝ) :=
    (rpow_neg_le_of_exp_bound (δ := (1 / 14 : ℝ)) hδ_pos hn0 28).trans_eq (by congr 2; norm_num)
  have hgf0 := norm_hookDivGenFun_zero_le (by omega : 1 ≤ t) hq; rw [hqtR_pow] at hgf0
  have hcancel : (TauCeti.qPochhammerInf q_tR q_tR) ^ t *
      ((TauCeti.qPochhammerInf q_tR q_tR)⁻¹) ^ t = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hqtR_pos.ne', one_pow]
  have hq0_pos := qPochhammerInf_real_pos (norm_nonneg q) hq
  have hgf_prod : ‖hookDivGenFun t 0 q‖ *
      ‖(TauCeti.qPochhammerInf (Complex.exp (-quotientSaddleZ t n u))
        (Complex.exp (-quotientSaddleZ t n u)))⁻¹‖ ^ t ≤
      (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ * Real.exp (-δ * (n : ℝ) ^ (1 / 14 : ℝ)) :=
    (mul_le_mul hgf0 hinv_t (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (inv_nonneg.mpr hq0_pos.le) (pow_nonneg hqtR_pos.le _))).trans_eq (by
      rw [mul_assoc, ← mul_assoc ((TauCeti.qPochhammerInf q_tR q_tR) ^ t), hcancel, one_mul])
  rw [hsad]
  calc Real.exp ((n : ℝ) * saddleRadius n) * _
      ≤ (Real.exp ((n : ℝ) * saddleRadius n) *
          (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹) * Real.exp (-δ * (n : ℝ) ^ (1 / 14 : ℝ)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgf_prod (Real.exp_nonneg _)
    _ ≤ (Real.exp ((n : ℝ) * saddleRadius n) *
          (C₁ * Real.exp (Real.pi ^ 2 / (6 * saddleRadius n)))) *
          (C_exp * (n : ℝ) ^ (-2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqR_le (Real.exp_nonneg _)) hdecay
          (Real.exp_nonneg _) (by positivity)
    _ = C₁ * C_exp * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-2 : ℝ) := by
        rw [← n_mul_saddleRadius_add_pi_sq_div hn, Real.exp_add]; ring

/-! ### Step 3: Minor-arc bound near $2\pi j / t$ -/

private lemma minor_case2_divisor {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) {u : ℝ}
    (hu_lo : majorCutoff n ≤ |u|) (hu_hi : |u| ≤ Real.pi)
    (hφ_lt : |(t : ℝ) * u - 2 * Real.pi * (round ((t : ℝ) * u / (2 * Real.pi)) : ℝ)| <
      majorCutoff n) :
    let j := round ((t : ℝ) * u / (2 * Real.pi))
    let d := t / Nat.gcd t j.natAbs
    1 ≤ j.natAbs ∧ j.natAbs < t ∧ 2 ≤ d ∧ d ∣ t ∧
      ∀ m : ℕ, d ∣ m ↔ (t : ℤ) ∣ (m : ℤ) * j := by
  intro j d; let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
  have hu0_pos : 0 < majorCutoff n := majorCutoff_pos hn
  have h1t : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
  have hj0 : j ≠ 0 := by
    intro hj
    have htu : (t : ℝ) * |u| < majorCutoff n := by
      rw [show (t : ℝ) * u - 2 * Real.pi * (round ((t : ℝ) * u / (2 * Real.pi)) : ℝ) = φ from
        rfl, show φ = (t : ℝ) * u by dsimp [φ]; simp [hj], abs_mul, Nat.abs_cast] at hφ_lt
      exact hφ_lt
    nlinarith
  have hj_ge : 1 ≤ j.natAbs := Int.natAbs_pos.mpr hj0
  have hcut_le1 : majorCutoff n ≤ 1 := by
    rw [majorCutoff_def]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have hj_mul_lt : |(j : ℝ)| * (2 * Real.pi) < (t : ℝ) * (2 * Real.pi) := by
    have h2pi_j : |(j : ℝ)| * (2 * Real.pi) = |(t : ℝ) * u - φ| := by
      rw [mul_comm, ← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_mul]
      congr 1; dsimp [φ]; ring
    have htri : |(t : ℝ) * u - φ| ≤ (t : ℝ) * |u| + |φ| := by
      simpa [abs_mul, Nat.abs_cast] using abs_sub ((t : ℝ) * u) φ
    have hpi2 := Real.two_le_pi
    have htu_pi : (t : ℝ) * |u| ≤ (t : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_left hu_hi (by positivity)
    nlinarith
  have hj_lt : j.natAbs < t := by
    have : |(j : ℝ)| < (t : ℝ) := lt_of_mul_lt_mul_right hj_mul_lt (by positivity)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
    exact_mod_cast this
  let g := Nat.gcd t j.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_t : g ∣ t := Nat.gcd_dvd_left t j.natAbs
  have hg_lt : g < t := (Nat.gcd_le_right _ hj_ge).trans_lt hj_lt
  have hd2 : 2 ≤ d := by
    by_contra! hd_lt
    have hdg : d * g = t := Nat.div_mul_cancel hg_t
    have : t ≤ 1 * g := hdg ▸ Nat.mul_le_mul_right g (by omega)
    omega
  refine ⟨hj_ge, hj_lt, hd2, Nat.div_dvd_of_dvd hg_t, fun m ↦ ?_⟩
  have hcop : Nat.Coprime d (j.natAbs / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast,
    ← Nat.div_mul_cancel hg_t, ← Nat.div_mul_cancel (Nat.gcd_dvd_right t j.natAbs),
    ← mul_assoc, Nat.mul_dvd_mul_iff_right hg_pos]
  exact ⟨fun h ↦ dvd_mul_of_dvd_left h _, hcop.dvd_of_dvd_mul_right⟩

private lemma cexp_root_pow (z₀ : ℂ) {t m : ℕ} (ht : t ≠ 0) (j k_int r_int : ℤ)
    (hmj : (m : ℤ) * j = (t : ℤ) * k_int + r_int) :
    (Complex.exp (-z₀) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (t : ℝ) : ℝ) : ℂ))) ^ m =
      Complex.exp (-((m : ℂ) * z₀)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (r_int : ℝ) / (t : ℝ) : ℝ) : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  have hmjC : (m : ℂ) * (j : ℂ) = (t : ℂ) * (k_int : ℂ) + (r_int : ℂ) := by exact_mod_cast hmj
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1; · congr 1; ring
  rw [show (m : ℂ) * (-Complex.I * ((2 * Real.pi * (j : ℝ) / (t : ℝ) : ℝ) : ℂ)) =
      -Complex.I * ((2 * Real.pi * (r_int : ℝ) / (t : ℝ) : ℝ) : ℂ) +
        ((-k_int : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
    push_cast; rw [show (m : ℂ) * (-Complex.I * (2 * (Real.pi : ℂ) * (j : ℂ) / (t : ℂ))) =
      -Complex.I * (2 * (Real.pi : ℂ) * ((m : ℂ) * (j : ℂ)) / (t : ℂ)) by ring, hmjC]
    field_simp [htC]; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma log_norm_inv_qPochhammerInf_near_root_le {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n)
    (hρ_le1 : saddleRadius n ≤ 1) {j : ℤ} {θ₀ A_im : ℝ} {d : ℕ} (hd2 : 2 ≤ d)
    (hd_iff : ∀ m : ℕ, d ∣ m ↔ (t : ℤ) ∣ (m : ℤ) * j) (hA : 0 ≤ A_im)
    (hθ₀ : |θ₀| ≤ (A_im + 1) / ((t : ℝ) * Real.sqrt (n : ℝ))) :
    let z₀ : ℂ := (saddleRadius n : ℂ) + Complex.I * (θ₀ : ℂ)
    let q : ℂ := Complex.exp (-z₀) *
      Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (t : ℝ) : ℝ) : ℂ))
    let η : ℝ := Real.pi ^ 2 / (Real.sqrt 6 * (A_im + 1))
    let C_log : ℝ := (Real.sin (Real.pi / (t : ℝ)))⁻¹
    Real.log ‖(TauCeti.qPochhammerInf q q)⁻¹‖ ≤
      (d : ℝ)⁻¹ * Real.log ‖(TauCeti.qPochhammerInf (Complex.exp (-((d : ℂ) * z₀)))
        (Complex.exp (-((d : ℂ) * z₀))))⁻¹‖ + (C_log / 2) * Real.log (n : ℝ) +
        (C_log * (1 + Real.log (Real.pi / (A_im + 1) + 1)) +
          ((1 - Real.exp (-η)) * (η / 2))⁻¹) := by
  intro z₀ q η C_log
  have hn0 : (0 : ℝ) < n := by positivity
  have hρ_pos : 0 < saddleRadius n := saddleRadius_pos hn
  have hq_norm : ‖q‖ = Real.exp (-saddleRadius n) := by
    dsimp [q, z₀]; rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, add_zero, neg_mul, Real.exp_zero, mul_one]
  have hq : ‖q‖ < 1 := by rw [hq_norm, Real.exp_lt_one_iff]; linarith
  have hqd_norm : ‖Complex.exp (-((d : ℂ) * z₀))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re, ← Complex.ofReal_natCast,
      Complex.re_ofReal_mul, show z₀.re = saddleRadius n by dsimp [z₀]; simp]
    exact neg_neg_of_pos (mul_pos (by positivity) hρ_pos)
  obtain ⟨hsum_q, hlog_q⟩ := summable_logQPochSeries_and_eq hq
  obtain ⟨_, hlog_qd⟩ := summable_logQPochSeries_and_eq hqd_norm
  let f_div : ℕ → ℝ := fun m ↦ if d ∣ m + 1 then logQPochSeries q m else 0
  let f_non : ℕ → ℝ := fun m ↦ if d ∣ m + 1 then 0 else logQPochSeries q m
  let g : ℕ → ℝ := fun m ↦ ‖q ^ (m + 1) / (1 - q ^ (m + 1)) / ((m : ℂ) + 1)‖
  let H : ℕ → ℝ := fun m ↦ if d ∣ m + 1 then 0 else g m
  have hg_sum : Summable g := by
    have hdom : Summable (fun m : ℕ ↦ (1 - ‖q‖)⁻¹ * ‖q‖ ^ (m + 1)) := by
      simpa [pow_succ'] using
        ((summable_geometric_of_norm_lt_one (by simpa using hq)).mul_left ‖q‖).mul_left
          (1 - ‖q‖)⁻¹
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
    have hden : 1 - ‖q‖ ≤ ‖1 - q ^ (m + 1)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (q ^ (m + 1)); rw [norm_one, norm_pow] at htri
      have hpow1 : ‖q‖ ^ (m + 1) ≤ ‖q‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ m + 1)
      linarith
    dsimp [g]; rw [norm_div, norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
    push_cast
    refine (div_le_self (div_nonneg (pow_nonneg (norm_nonneg q) _) (norm_nonneg _)) hm1).trans ?_
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.mpr hq) hden) (by positivity)
  have hf_div_sum : Summable f_div :=
    hsum_q.norm.of_norm_bounded fun m ↦ by dsimp [f_div]; split_ifs <;> simp
  have hf_non_sum : Summable f_non :=
    hsum_q.norm.of_norm_bounded fun m ↦ by dsimp [f_non]; split_ifs <;> simp
  have hH_sum : Summable H :=
    hg_sum.of_nonneg_of_le (fun m ↦ by dsimp [H]; split_ifs <;> positivity)
      (fun m ↦ by dsimp [H]; split_ifs; exacts [norm_nonneg _, le_rfl])
  have hsplit_sum : (∑' m : ℕ, logQPochSeries q m) =
      (∑' m : ℕ, f_div m) + (∑' m : ℕ, f_non m) := by
    rw [← hf_div_sum.tsum_add hf_non_sum]
    exact tsum_congr fun m ↦ by dsimp [f_div, f_non]; split_ifs <;> ring
  have hdiv_eq : (∑' m : ℕ, f_div m) =
      (d : ℝ)⁻¹ * Real.log ‖(TauCeti.qPochhammerInf (Complex.exp (-((d : ℂ) * z₀)))
        (Complex.exp (-((d : ℂ) * z₀))))⁻¹‖ := by
    let idx : ℕ → ℕ := fun k ↦ d * (k + 1) - 1
    have hidx_inj : Function.Injective idx := fun k₁ k₂ hk ↦ by
      have h1 : 1 ≤ d * (k₁ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k₁)
      have h2 : 1 ≤ d * (k₂ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k₂)
      have hmul : d * (k₁ + 1) = d * (k₂ + 1) := by dsimp [idx] at hk; omega
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hmul)
    have hsupp : Function.support f_div ⊆ Set.range idx := fun m hm ↦ by
      by_contra hnot; apply hm; dsimp [f_div]; refine ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ ?_
      have hk1 : 1 ≤ k := by nlinarith
      exact (hnot ⟨k - 1, by dsimp [idx]; rw [Nat.sub_add_cancel hk1, ← hk]; omega⟩).elim
    have hterm : ∀ k : ℕ, f_div (idx k) =
        (d : ℝ)⁻¹ * logQPochSeries (Complex.exp (-((d : ℂ) * z₀))) k := fun k ↦ by
      have h1 : 1 ≤ d * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
      have hsucc : idx k + 1 = d * (k + 1) := Nat.sub_add_cancel h1
      dsimp [f_div]; rw [ite_eq_left_iff.mpr (fun hd ↦ absurd ⟨k + 1, hsucc⟩ hd),
        logQPochSeries, logQPochSeries, hsucc]
      obtain ⟨c_int, hc_int⟩ := (hd_iff (d * (k + 1))).mp ⟨k + 1, rfl⟩
      have hq_pow : q ^ (d * (k + 1)) = (Complex.exp (-((d : ℂ) * z₀))) ^ (k + 1) := by
        dsimp [q]; rw [cexp_root_pow z₀ (by omega) j c_int 0 (by simpa using hc_int),
          Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          mul_one, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkC : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [hq_pow, show ((idx k : ℂ) + 1) = (d : ℂ) * ((k : ℂ) + 1) by
          rw [← Nat.cast_add_one, hsucc]; push_cast; ring,
        show Complex.exp (-((d : ℂ) * z₀)) ^ (k + 1) /
            (1 - Complex.exp (-((d : ℂ) * z₀)) ^ (k + 1)) / ((d : ℂ) * ((k : ℂ) + 1)) =
          (((d : ℝ)⁻¹ : ℝ) : ℂ) * (Complex.exp (-((d : ℂ) * z₀)) ^ (k + 1) /
            (1 - Complex.exp (-((d : ℂ) * z₀)) ^ (k + 1)) / ((k : ℂ) + 1)) by
          rw [Complex.ofReal_inv, Complex.ofReal_natCast]; field_simp [hdC, hkC],
        Complex.re_ofReal_mul]
    rw [← Function.Injective.tsum_eq hidx_inj hsupp]; simp_rw [hterm]; rw [tsum_mul_left, hlog_qd]
  have hnon_le_H : (∑' m : ℕ, f_non m) ≤ (∑' m : ℕ, H m) :=
    hf_non_sum.tsum_le_tsum
      (fun m ↦ by dsimp [f_non, H]; split_ifs; exacts [le_rfl, Complex.re_le_norm _]) hH_sum
  let M : ℕ := Nat.floor (Real.pi * Real.sqrt (n : ℝ) / (A_im + 1))
  have hH_split : (∑' m : ℕ, H m) = (∑ m ∈ Finset.range M, H m) + (∑' k : ℕ, H (k + M)) :=
    (hH_sum.sum_add_tsum_nat_add M).symm
  have hhead_le : (∑ m ∈ Finset.range M, H m) ≤
      (C_log / 2) * Real.log (n : ℝ) + C_log * (1 + Real.log (Real.pi / (A_im + 1) + 1)) := by
    have hClog_pos : 0 < C_log := inv_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (by exact_mod_cast ht)))
    have hterm_le : ∀ m ∈ Finset.range M, H m ≤ C_log * ((m : ℝ) + 1)⁻¹ := fun m hm ↦ by
      dsimp [H]; split_ifs with hd
      · positivity
      · have hm_le : ((m + 1 : ℕ) : ℝ) ≤ Real.pi * Real.sqrt (n : ℝ) / (A_im + 1) :=
          (Nat.cast_le.mpr (Finset.mem_range.mp hm)).trans (Nat.floor_le (by positivity))
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
        have ht0 : (t : ℝ) ≠ 0 := by positivity
        have hmθ : |((m + 1 : ℕ) : ℝ) * θ₀| ≤ Real.pi / (t : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact (mul_le_mul hm_le hθ₀ (abs_nonneg _) (by positivity)).trans_eq
            (by field_simp [hsn, ht0, (by linarith : A_im + 1 ≠ 0)])
        let a : ℤ := ((m + 1 : ℕ) : ℤ) * j; let k_int := a / (t : ℤ); let r_int := a % (t : ℤ)
        have hr_ne : r_int ≠ 0 := fun h ↦ hd ((hd_iff (m + 1)).mpr (Int.dvd_of_emod_eq_zero h))
        have hr0 : 0 ≤ r_int := Int.emod_nonneg a (by positivity)
        have hr_lt : r_int < (t : ℤ) := Int.emod_lt_of_pos a (by positivity)
        have hr1 : (1 : ℝ) ≤ (r_int : ℝ) := by exact_mod_cast (by omega : 1 ≤ r_int)
        have hrt1 : (r_int : ℝ) ≤ (t : ℝ) - 1 := by exact_mod_cast (by omega : r_int ≤ t - 1)
        let ψ : ℝ := 2 * Real.pi * (r_int : ℝ) / (t : ℝ) + ((m + 1 : ℕ) : ℝ) * θ₀
        have h2pi_t : 2 * Real.pi / (t : ℝ) = 2 * (Real.pi / (t : ℝ)) := by ring
        have hψ_lo : Real.pi / (t : ℝ) ≤ ψ := by
          have h1 : 2 * Real.pi / (t : ℝ) ≤ 2 * Real.pi * (r_int : ℝ) / (t : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
          dsimp [ψ]; linarith [(abs_le.mp hmθ).1, h2pi_t]
        have hψ_hi : ψ ≤ 2 * Real.pi - Real.pi / (t : ℝ) := by
          have h1 :
              2 * Real.pi * (r_int : ℝ) / (t : ℝ) ≤ 2 * Real.pi - 2 * Real.pi / (t : ℝ) :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrt1 (by positivity))
              (by positivity)).trans_eq (by field_simp [ht0])
          dsimp [ψ]; linarith [(abs_le.mp hmθ).2, h2pi_t]
        have hq_pow : q ^ (m + 1) = (((Real.exp (-saddleRadius n)) ^ (m + 1) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ψ : ℂ)) := by
          dsimp [q, z₀]
          rw [cexp_root_pow _ (by omega) j k_int r_int (Int.mul_ediv_add_emod a (t : ℤ)).symm,
            ← Complex.exp_add, ← Real.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; dsimp [ψ]; push_cast; ring
        have hsin_le : Real.sin (Real.pi / (t : ℝ)) ≤ ‖1 - q ^ (m + 1)‖ := by
          rw [hq_pow]; exact norm_one_sub_mul_cexp_ge_sin (by positivity) (by positivity)
            (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast ht))
            hψ_lo hψ_hi
        have hsin_pos : 0 < Real.sin (Real.pi / (t : ℝ)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (div_lt_self Real.pi_pos (by exact_mod_cast ht))
        dsimp [g]; rw [norm_div, norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
        have h1 : ‖q‖ ^ (m + 1) / ‖1 - q ^ (m + 1)‖ ≤ C_log :=
          (div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg q) hq.le) hsin_pos hsin_le).trans_eq
            (one_div _)
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq
          (by push_cast; rw [div_eq_mul_inv])
    have hmax_le : max (M : ℝ) 1 ≤ (Real.pi / (A_im + 1) + 1) * Real.sqrt (n : ℝ) := by
      have hsn1 : 1 ≤ Real.sqrt (n : ℝ) := by
        simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      refine max_le ((Nat.floor_le (by positivity)).trans
          (by rw [add_mul, one_mul, mul_div_right_comm]; linarith [Real.sqrt_nonneg (n : ℝ)]))
        (by nlinarith [show (0 : ℝ) ≤ Real.pi / (A_im + 1) by positivity])
    have hlog_le : Real.log (max (M : ℝ) 1) ≤
        Real.log (Real.pi / (A_im + 1) + 1) + (1 / 2 : ℝ) * Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
      rw [Real.log_mul (by positivity) (by positivity), Real.sqrt_eq_rpow,
        Real.log_rpow hn0] at h1
      linarith
    calc ∑ m ∈ Finset.range M, H m ≤ C_log * ∑ m ∈ Finset.range M, ((m : ℝ) + 1)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      _ ≤ C_log * (1 + Real.log (max (M : ℝ) 1)) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_succ_le M) hClog_pos.le
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (max (M : ℝ) 1) ≤
              1 + (Real.log (Real.pi / (A_im + 1) + 1) + (1 / 2 : ℝ) * Real.log (n : ℝ)))
            hClog_pos.le
          linarith
  have htail_le : (∑' k : ℕ, H (k + M)) ≤ ((1 - Real.exp (-η)) * (η / 2))⁻¹ := by
    have hη_pos : 0 < η := by positivity
    have h1e_pos : 0 < 1 - Real.exp (-η) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    let rR : ℝ := Real.exp (-saddleRadius n)
    have hrR0 : 0 < rR := Real.exp_pos _
    have hrR1 : rR < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hM1_gt : Real.pi * Real.sqrt (n : ℝ) / (A_im + 1) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hid_η : (Real.pi * Real.sqrt (n : ℝ) / (A_im + 1)) * saddleRadius n = η := by
      rw [saddleRadius_def]; dsimp only; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      have hs6 : Real.sqrt 6 ≠ 0 := by positivity
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      dsimp [η]; field_simp [hs6, hsn, (by linarith : A_im + 1 ≠ 0)]
    have htail_bound : ∀ k : ℕ, H (k + M) ≤
        ((1 - Real.exp (-η))⁻¹ * ((M : ℝ) + 1)⁻¹) * rR ^ k := fun k ↦ by
      dsimp [H]; split_ifs
      · positivity
      · have hkm_rho : η ≤ ((k + M + 1 : ℕ) : ℝ) * saddleRadius n := by
          rw [← hid_η]; exact mul_le_mul_of_nonneg_right
            (by have : (M : ℝ) + 1 ≤ ((k + M + 1 : ℕ) : ℝ) := by push_cast; linarith
                linarith) hρ_pos.le
        have hq_tail : ‖q ^ (k + M + 1)‖ ≤ Real.exp (-η) := by
          rw [norm_pow, hq_norm, ← Real.exp_nat_mul, Real.exp_le_exp]; linarith
        have hden1 : 1 - Real.exp (-η) ≤ ‖1 - q ^ (k + M + 1)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (q ^ (k + M + 1)); rw [norm_one] at this; linarith
        have hpow_le : ‖q‖ ^ (k + M + 1) ≤ rR ^ k := by
          rw [hq_norm]; exact pow_le_pow_of_le_one hrR0.le hrR1.le (by omega)
        have hinv2 : ((k : ℝ) + (M : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith [show (0 : ℝ) ≤ k by positivity])
        dsimp [g]; rw [norm_div, norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast,
          div_eq_mul_inv, div_eq_mul_inv]; push_cast
        exact (mul_le_mul (mul_le_mul hpow_le (inv_anti₀ h1e_pos hden1) (by positivity)
          (by positivity)) hinv2 (by positivity) (by positivity)).trans_eq (by ring)
    have htsum1 : (∑' k : ℕ, H (k + M)) ≤
        ((1 - Real.exp (-η))⁻¹ * ((M : ℝ) + 1)⁻¹) * (1 - rR)⁻¹ :=
      ((hH_sum.comp_injective (add_left_injective M)).tsum_le_tsum htail_bound
        ((summable_geometric_of_lt_one hrR0.le hrR1).mul_left _)).trans_eq (by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hrR0.le hrR1])
    have h1mr : saddleRadius n / 2 ≤ 1 - rR := by
      have hinv : rR ≤ (1 + saddleRadius n)⁻¹ := by
        dsimp [rR]; rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (saddleRadius n)])
      have h2 : 1 - (1 + saddleRadius n)⁻¹ = saddleRadius n / (1 + saddleRadius n) := by
        field_simp [(by linarith : 1 + saddleRadius n ≠ 0)]; ring
      have h3 : saddleRadius n / (1 + saddleRadius n) ≤ 1 - rR := by linarith
      exact (div_le_div_of_nonneg_left hρ_pos.le (by linarith) (by linarith)).trans h3
    have hprod_ge : η / 2 ≤ ((M : ℝ) + 1) * (1 - rR) := by
      rw [show η / 2 = (Real.pi * Real.sqrt (n : ℝ) / (A_im + 1)) * (saddleRadius n / 2) by
        rw [← hid_η]; ring]
      exact mul_le_mul hM1_gt.le h1mr (by positivity) (by positivity)
    exact htsum1.trans (by
      rw [mul_assoc, ← mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hprod_ge h1e_pos.le))
  rw [hlog_q, hsplit_sum, hdiv_eq]; linarith [hnon_le_H, hH_split, hhead_le, htail_le]

private lemma exists_stolz_inv_bound {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C > 0, ∃ δ > 0, ∀ {w : ℂ}, 0 < w.re → |w.im| ≤ Δ * w.re → ‖w‖ < δ →
      ‖w‖ ≤ 2 * Real.pi →
      ‖(TauCeti.qPochhammerInf (Complex.exp (-w)) (Complex.exp (-w)))⁻¹‖ ≤
        C * Real.exp ((Real.pi ^ 2 / 6) * w⁻¹.re) := by
  obtain ⟨C, hC_pos, hC_ev⟩ :=
    (QSeries.isEquivalent_inv_qPochhammerInf_cexp_neg_stolz hΔ).isBigO.exists_pos
  have hbd_ev := hC_ev.bound; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbd_ev
  rcases hbd_ev with ⟨δ, hδ_pos, hbd⟩
  refine ⟨C, hC_pos, δ, hδ_pos, fun {w} hw_re hw_stolz hw_δ hw_2pi ↦ ?_⟩
  have h1 := hbd (by rwa [dist_zero_right]) ⟨hw_re, hw_stolz⟩
  have hsqrt1 : ‖(w / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)‖ ≤ 1 := by
    rw [norm_cpow_half_eq, Real.sqrt_le_one, norm_div, norm_mul 2 (Real.pi : ℂ),
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_one_of_le₀ hw_2pi (by positivity)
  rw [norm_mul, Complex.norm_exp, show (Real.pi : ℂ) ^ 2 / (6 * w) =
      ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * w⁻¹ by push_cast; ring, Complex.re_ofReal_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_nonneg _) hsqrt1)
    hC_pos.le)

private lemma exists_stolz_qPoch_bound {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C > 0, ∃ δ > 0, ∀ {w : ℂ}, 0 < w.re → |w.im| ≤ Δ * w.re → ‖w‖ < δ →
      ‖TauCeti.qPochhammerInf (Complex.exp (-w)) (Complex.exp (-w))‖ ≤
        C * (Real.sqrt ‖w / (2 * (Real.pi : ℂ))‖)⁻¹ *
          Real.exp (-(Real.pi ^ 2 / 6) * w⁻¹.re) := by
  obtain ⟨C, hC_pos, hC_ev⟩ :=
    (QSeries.isEquivalent_qPochhammerInf_cexp_neg_stolz hΔ).isBigO.exists_pos
  have hbd_ev := hC_ev.bound; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbd_ev
  rcases hbd_ev with ⟨δ, hδ_pos, hbd⟩
  refine ⟨C, hC_pos, δ, hδ_pos, fun {w} hw_re hw_stolz hw_δ ↦ ?_⟩
  have h1 := hbd (by rwa [dist_zero_right]) ⟨hw_re, hw_stolz⟩
  rw [norm_inv, norm_mul, mul_inv, norm_cpow_half_eq, Complex.norm_exp, ← Real.exp_neg,
    show (Real.pi : ℂ) ^ 2 / (6 * w) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) * w⁻¹ by push_cast; ring,
    Complex.re_ofReal_mul] at h1
  exact h1.trans_eq (by ring)

private lemma norm_saddleIntegrand_minor_case2 {t : ℕ} (ht : 2 ≤ t) {α : ℂ} (hα : α.re = 0) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      let j := round ((t : ℝ) * u / (2 * Real.pi))
      let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
      majorCutoff n ≤ |u| → |u| ≤ Real.pi → |φ| < majorCutoff n →
      ‖saddleIntegrand t α n u‖ ≤
        C * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-2 : ℝ) := by
  let Δ₀ : ℝ := (|α.im| + 1) * Real.sqrt 6 / (Real.pi * (t : ℝ))
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  obtain ⟨C₁, hC₁_pos, δ₁, hδ₁_pos, hC₁_bd⟩ := exists_stolz_inv_bound hΔ₀_pos
  obtain ⟨C₂, hC₂_pos, δ₂, hδ₂_pos, hC₂_bd⟩ := exists_stolz_qPoch_bound hΔ₀_pos
  obtain ⟨C₃, hC₃_pos, δ₃, hδ₃_pos, hC₃_bd⟩ := exists_inv_qPochhammerInf_exp_neg_bound
  have hρ0 : Tendsto saddleRadius atTop (𝓝 0) :=
    tendsto_saddleRadius.mono_right nhdsWithin_le_nhds
  let c_stolz : ℝ := (t : ℝ) * Real.sqrt (1 + Δ₀ ^ 2)
  have hρ_small : ∀ᶠ n : ℕ in atTop,
      c_stolz * saddleRadius n < min δ₁ δ₂ ∧ c_stolz * saddleRadius n ≤ 2 * Real.pi ∧
        saddleRadius n ≤ 1 ∧ (t : ℝ) * saddleRadius n < δ₃ :=
    (((hρ0.const_mul c_stolz).eventually
        (gt_mem_nhds (by rw [mul_zero]; exact lt_min hδ₁_pos hδ₂_pos))).and
      ((hρ0.const_mul c_stolz).eventually
        (Iic_mem_nhds (by rw [mul_zero]; exact mul_pos two_pos Real.pi_pos)))).and
      ((hρ0.eventually (Iic_mem_nhds one_pos)).and
        ((hρ0.const_mul (t : ℝ)).eventually (gt_mem_nhds (by rw [mul_zero]; exact hδ₃_pos))))
      |>.mono fun _ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩
  let η : ℝ := Real.pi ^ 2 / (Real.sqrt 6 * (|α.im| + 1))
  let C_log : ℝ := (Real.sin (Real.pi / (t : ℝ)))⁻¹
  let C_const : ℝ := C_log * (1 + Real.log (Real.pi / (|α.im| + 1) + 1)) +
    ((1 - Real.exp (-η)) * (η / 2))⁻¹
  let A : ℝ := C_log / 2 + (t : ℝ) / 4
  have hC_log_pos : 0 < C_log := inv_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos (by exact_mod_cast ht)))
  let c' : ℝ := (3 / 4 : ℝ) * (Real.pi * Real.sqrt 6 / (6 * (1 + Δ₀ ^ 2)))
  have hc'_pos : 0 < c' := by positivity
  let M_exp : ℕ := 2 * (Nat.ceil A + 2)
  let C_decay : ℝ := (M_exp.factorial : ℝ) / c' ^ M_exp
  let C_pref : ℝ := C₃ ^ t * Real.exp (max (Real.log C₁) 0 + C_const) *
    C₂ ^ t * (2 * Real.sqrt 6) ^ ((t : ℝ) / 2)
  refine ⟨C_pref * C_decay, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hρ_small] with n hn ⟨hρ1, hρ2, hρ_le1, htρ⟩ u
  dsimp only; intro hu_lo hu_hi hφ_lt
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ_pos := saddleRadius_pos hn; have htρ_pos : 0 < (t : ℝ) * saddleRadius n := by positivity
  have ht0 : (0 : ℝ) < t := by positivity
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  let j := round ((t : ℝ) * u / (2 * Real.pi)); let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
  let d := t / Nat.gcd t j.natAbs
  obtain ⟨_, _, hd2, _, hd_iff⟩ := minor_case2_divisor ht hn hu_lo hu_hi hφ_lt
  let θ₀ : ℝ := α.im / ((t : ℝ) * Real.sqrt (n : ℝ)) + φ / (t : ℝ)
  let z₀ : ℂ := (saddleRadius n : ℂ) + Complex.I * (θ₀ : ℂ)
  have hcut_le_sqrt : majorCutoff n ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    rw [majorCutoff_def, Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hθ₀_bd : |θ₀| ≤ (|α.im| + 1) / ((t : ℝ) * Real.sqrt (n : ℝ)) := by
    have h1 : |φ / (t : ℝ)| ≤ 1 / ((t : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [abs_div, abs_of_pos ht0]
      exact (div_le_div_of_nonneg_right (hφ_lt.le.trans hcut_le_sqrt) ht0.le).trans_eq
        (by rw [div_eq_mul_inv, ← mul_inv, mul_comm, one_div])
    have h2 : |α.im / ((t : ℝ) * Real.sqrt (n : ℝ))| =
        |α.im| / ((t : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [abs_div, abs_of_pos (mul_pos ht0 (Real.sqrt_pos.mpr hn0))]
    linarith [abs_add_le (α.im / ((t : ℝ) * Real.sqrt (n : ℝ))) (φ / (t : ℝ)),
      show |α.im| / ((t : ℝ) * Real.sqrt (n : ℝ)) + 1 / ((t : ℝ) * Real.sqrt (n : ℝ)) =
        (|α.im| + 1) / ((t : ℝ) * Real.sqrt (n : ℝ)) by ring]
  have hz₀_re : z₀.re = saddleRadius n := by dsimp [z₀]; simp
  have hz₀_im : z₀.im = θ₀ := by dsimp [z₀]; simp
  have hz₀_stolz : |z₀.im| ≤ Δ₀ * z₀.re := by
    rw [hz₀_re, hz₀_im]; refine hθ₀_bd.trans_eq ?_
    rw [saddleRadius_def]; dsimp only [Δ₀]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have hs6 : Real.sqrt 6 ≠ 0 := by positivity
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', ht0.ne', hs6, hsn]
  have hz₀_norm : ‖z₀‖ ≤ Real.sqrt (1 + Δ₀ ^ 2) * saddleRadius n := by
    have him : z₀.im ^ 2 ≤ (Δ₀ * z₀.re) ^ 2 := by
      rw [← sq_abs z₀.im]; exact pow_le_pow_left₀ (abs_nonneg _) hz₀_stolz 2
    have hsq : ‖z₀‖ ^ 2 ≤ (Real.sqrt (1 + Δ₀ ^ 2) * saddleRadius n) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, mul_pow,
        Real.sq_sqrt (by positivity)]; rw [hz₀_re] at him ⊢; linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hstolz_mul : ∀ {c : ℕ}, 1 ≤ c → c ≤ t →
      let w : ℂ := (c : ℂ) * z₀
      0 < w.re ∧ |w.im| ≤ Δ₀ * w.re ∧ ‖w‖ < min δ₁ δ₂ ∧ ‖w‖ ≤ 2 * Real.pi := by
    intro c hc1 hct w
    have hc_pos : (0 : ℝ) < c := by positivity
    have hw_re : w.re = (c : ℝ) * saddleRadius n := by
      dsimp [w]; rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, hz₀_re]
    have hw_im : w.im = (c : ℝ) * z₀.im := by
      dsimp [w]; rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]
    have hw_norm : ‖w‖ ≤ c_stolz * saddleRadius n := by
      dsimp [w]; rw [norm_mul, Complex.norm_natCast]
      have hctR : (c : ℝ) ≤ (t : ℝ) := by exact_mod_cast hct
      exact (mul_le_mul hctR hz₀_norm (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp [c_stolz]; ring)
    exact ⟨by rw [hw_re]; positivity,
      by rw [hw_im, hw_re, abs_mul, abs_of_pos hc_pos, mul_left_comm, ← hz₀_re]
         exact mul_le_mul_of_nonneg_left hz₀_stolz hc_pos.le,
      hw_norm.trans_lt hρ1, hw_norm.trans hρ2⟩
  obtain ⟨hdz_re, hdz_stolz, hdz_ball, hdz_2pi⟩ :=
    hstolz_mul (Nat.le_trans (by decide : 1 ≤ 2) hd2) (Nat.div_le_self t _)
  obtain ⟨htz_re, htz_stolz, htz_ball, _⟩ := hstolz_mul (by omega : 1 ≤ t) le_rfl
  let q : ℂ := Complex.exp (-shiftedSaddleZ t α n u)
  obtain ⟨hq_norm, hq, hsad⟩ := norm_saddleIntegrand_eq (by omega : 1 ≤ t) hn hα u
  have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_eq : q = Complex.exp (-z₀) *
      Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (t : ℝ) : ℝ) : ℂ)) := by
    dsimp [q, z₀, θ₀]; rw [← Complex.exp_add, shiftedSaddleZ_def]
    congr 1; dsimp [φ]; push_cast; field_simp [htC]; ring
  have hqt_eq : q ^ t = Complex.exp (-((t : ℂ) * z₀)) := by
    rw [hq_eq, cexp_root_pow z₀ (by omega) j j 0 (by simp), Int.cast_zero, mul_zero, zero_div,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hthird : ‖(TauCeti.qPochhammerInf (Complex.exp (-quotientSaddleZ t n u))
      (Complex.exp (-quotientSaddleZ t n u)))⁻¹‖ ^ t ≤
      C₃ ^ t * Real.exp (Real.pi ^ 2 / (6 * saddleRadius n)) := by
    rw [cexp_neg_quotientSaddleZ_eq]
    have h0 := norm_inv_qPochhammerInf_cexp_le htρ_pos φ 0 (by simp)
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
      mul_zero, Real.exp_zero, mul_one] at h0
    exact (pow_le_pow_left₀ (norm_nonneg _) (h0.trans (hC₃_bd htρ_pos htρ)) t).trans_eq (by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp [ht0.ne'])
  have hinv_z_re : ((z₀)⁻¹).re = saddleRadius n / Complex.normSq z₀ := by
    rw [Complex.inv_re, hz₀_re]
  have hz₀_ns_pos : 0 < Complex.normSq z₀ :=
    Complex.normSq_pos.mpr fun h ↦ by rw [h, Complex.zero_re] at hz₀_re; linarith
  have hinv_z_pos : 0 < ((z₀)⁻¹).re := by rw [hinv_z_re]; exact div_pos hρ_pos hz₀_ns_pos
  have hfirst_norm : ‖(TauCeti.qPochhammerInf q q)⁻¹‖ ≤
      Real.exp (max (Real.log C₁) 0 + C_const) * (n : ℝ) ^ (C_log / 2) *
        Real.exp ((1 / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)) := by
    have hdz_bd : ‖(TauCeti.qPochhammerInf (Complex.exp (-((d : ℂ) * z₀)))
        (Complex.exp (-((d : ℂ) * z₀))))⁻¹‖ ≤
        C₁ * Real.exp ((Real.pi ^ 2 / (6 * (d : ℝ))) * ((z₀)⁻¹).re) := by
      refine (hC₁_bd hdz_re hdz_stolz
        (lt_of_lt_of_le hdz_ball (min_le_left _ _)) hdz_2pi).trans_eq ?_
      rw [mul_inv, show (d : ℂ)⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]; congr 2; ring
    have hqd1 : ‖Complex.exp (-((d : ℂ) * z₀))‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re]; linarith
    have hlog_dz := Real.log_le_log (norm_pos_iff.mpr (inv_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqd1 hqd1))) hdz_bd
    rw [Real.log_mul hC₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_dz
    have hlog_inv_q : Real.log ‖(TauCeti.qPochhammerInf q q)⁻¹‖ ≤
        (d : ℝ)⁻¹ * Real.log ‖(TauCeti.qPochhammerInf (Complex.exp (-((d : ℂ) * z₀)))
          (Complex.exp (-((d : ℂ) * z₀))))⁻¹‖ + (C_log / 2) * Real.log (n : ℝ) + C_const := by
      rw [hq_eq]; exact log_norm_inv_qPochhammerInf_near_root_le ht hn hρ_le1 hd2 hd_iff
        (abs_nonneg α.im) hθ₀_bd
    have hd1 : (d : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2).trans hd2)
    have hd_log : (d : ℝ)⁻¹ * Real.log C₁ ≤ max (Real.log C₁) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hd1 (le_max_right _ _)).trans_eq (one_mul _))
    have hcomb : Real.log ‖(TauCeti.qPochhammerInf q q)⁻¹‖ ≤
        (max (Real.log C₁) 0 + C_const) + (Real.log (n : ℝ) * (C_log / 2)) +
          (1 / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6 * ((z₀)⁻¹).re) := by
      have := mul_le_mul_of_nonneg_left hlog_dz (by positivity : 0 ≤ (d : ℝ)⁻¹)
      have hmul : (d : ℝ)⁻¹ * (Real.log C₁ + (Real.pi ^ 2 / (6 * (d : ℝ))) * ((z₀)⁻¹).re) =
          (d : ℝ)⁻¹ * Real.log C₁ + (1 / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6 * ((z₀)⁻¹).re) := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hcomb
    rwa [Real.exp_log (norm_pos_iff.mpr (inv_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))), Real.exp_add, Real.exp_add,
      ← Real.rpow_def_of_pos hn0] at hexp
  have hsecond_norm : ‖TauCeti.qPochhammerInf (q ^ t) (q ^ t)‖ ^ t ≤
      C₂ ^ t * (2 * Real.sqrt 6) ^ ((t : ℝ) / 2) * (n : ℝ) ^ ((t : ℝ) / 4) *
        Real.exp (-(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)) := by
    have hnorm_ge : (2 * Real.sqrt 6 * Real.sqrt (n : ℝ))⁻¹ ≤
        ‖(t : ℂ) * z₀ / (2 * (Real.pi : ℂ))‖ := by
      have hre_eq : ((t : ℂ) * z₀ / (2 * (Real.pi : ℂ))).re =
          (t : ℝ) * saddleRadius n / (2 * Real.pi) := by
        rw [show (t : ℂ) * z₀ / (2 * (Real.pi : ℂ)) =
            (((t : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * z₀ by push_cast; ring,
          Complex.re_ofReal_mul, hz₀_re]; ring
      have h1 : (2 * Real.sqrt 6 * Real.sqrt (n : ℝ))⁻¹ = saddleRadius n / (2 * Real.pi) := by
        rw [saddleRadius_def]; dsimp only; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
        have hs6 : Real.sqrt 6 ≠ 0 := by positivity
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
        field_simp [Real.pi_pos.ne', hs6, hsn]
      exact (le_trans (h1 ▸ div_le_div_of_nonneg_right (le_mul_of_one_le_left hρ_pos.le h1t)
        (by positivity)) (hre_eq ▸ Complex.re_le_norm _))
    have hinv_sqrt : (Real.sqrt ‖(t : ℂ) * z₀ / (2 * (Real.pi : ℂ))‖)⁻¹ ≤
        Real.sqrt (2 * Real.sqrt 6) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.sqrt_inv]
      refine (Real.sqrt_le_sqrt
        ((inv_anti₀ (by positivity) hnorm_ge).trans_eq (inv_inv _))).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (Real.sqrt (n : ℝ)),
        Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_mul hn0.le]; norm_num
    have htz_bd : ‖TauCeti.qPochhammerInf (Complex.exp (-((t : ℂ) * z₀)))
        (Complex.exp (-((t : ℂ) * z₀)))‖ ≤
        C₂ * Real.sqrt (2 * Real.sqrt 6) * (n : ℝ) ^ (1 / 4 : ℝ) *
          Real.exp (-((Real.pi ^ 2 / (6 * (t : ℝ))) * ((z₀)⁻¹).re)) := by
      have hbd := hC₂_bd htz_re htz_stolz (lt_of_lt_of_le htz_ball (min_le_right _ _))
      rw [mul_inv, show (t : ℂ)⁻¹ = (((t : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul] at hbd
      refine hbd.trans ?_
      rw [show -(Real.pi ^ 2 / 6) * ((t : ℝ)⁻¹ * z₀⁻¹.re) =
        -((Real.pi ^ 2 / (6 * (t : ℝ))) * z₀⁻¹.re) by ring, mul_assoc C₂]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_sqrt (Real.exp_nonneg _))
        hC₂_pos.le).trans_eq (by ring)
    rw [hqt_eq]
    refine (pow_le_pow_left₀ (norm_nonneg _) htz_bd t).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (Real.sqrt (2 * Real.sqrt 6)) t,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast hn0.le,
      ← Real.exp_nat_mul, show (1 / 2 : ℝ) * (t : ℝ) = (t : ℝ) / 2 by ring,
      show (1 / 4 : ℝ) * (t : ℝ) = (t : ℝ) / 4 by ring,
      show (t : ℝ) * -((Real.pi ^ 2 / (6 * (t : ℝ))) * ((z₀)⁻¹).re) =
        -(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re) by field_simp [ht0.ne']]
  have hinv_z_ge : Real.sqrt 6 / (Real.pi * (1 + Δ₀ ^ 2)) * Real.sqrt (n : ℝ) ≤ ((z₀)⁻¹).re := by
    have him2 : z₀.im ^ 2 ≤ (Δ₀ * saddleRadius n) ^ 2 := by
      rw [← sq_abs z₀.im]; exact pow_le_pow_left₀ (abs_nonneg _) (hz₀_re ▸ hz₀_stolz) 2
    have hns : Complex.normSq z₀ ≤ (1 + Δ₀ ^ 2) * saddleRadius n ^ 2 := by
      rw [Complex.normSq_apply, ← sq, ← sq, hz₀_re]; linarith
    refine le_trans (le_of_eq ?_) (hinv_z_re ▸ div_le_div_of_nonneg_left hρ_pos.le hz₀_ns_pos hns)
    rw [saddleRadius_def]; dsimp only; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have hs6 : Real.sqrt 6 ≠ 0 := by positivity
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hdelta_ne : 1 + Δ₀ ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', hs6, hsn, hdelta_ne]
  have hexp_comb : Real.exp ((1 / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)) *
        Real.exp (-(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)) ≤
      Real.exp (-c' * (n : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hd_sq : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
      simpa [sq, show (4 : ℝ) = 2 * 2 by norm_num] using
        mul_le_mul hd_real hd_real (by norm_num) (by positivity)
    have hcoeff : 1 / (d : ℝ) ^ 2 - 1 ≤ -(3 / 4 : ℝ) := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hd_sq; linarith
    rw [Real.sqrt_eq_rpow (n : ℝ)] at hinv_z_ge
    calc (1 / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6 * ((z₀)⁻¹).re) + -(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)
        = (1 / (d : ℝ) ^ 2 - 1) * (Real.pi ^ 2 / 6 * ((z₀)⁻¹).re) := by ring
      _ ≤ -(3 / 4 : ℝ) * (Real.pi ^ 2 / 6 * ((z₀)⁻¹).re) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ ≤ -(3 / 4 : ℝ) * (Real.pi ^ 2 / 6 *
            (Real.sqrt 6 / (Real.pi * (1 + Δ₀ ^ 2)) * (n : ℝ) ^ (1 / 2 : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hinv_z_ge (by positivity : 0 ≤ Real.pi ^ 2 / 6)
          linarith
      _ = -c' * (n : ℝ) ^ (1 / 2 : ℝ) := by dsimp [c']; field_simp [Real.pi_pos.ne']
  have hpow_comb : (n : ℝ) ^ (C_log / 2) * (n : ℝ) ^ ((t : ℝ) / 4) *
        Real.exp (-c' * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ C_decay * (n : ℝ) ^ (-2 : ℝ) := by
    have hM_ge : A + 2 ≤ (M_exp : ℝ) * (1 / 2 : ℝ) := by
      have hceil := Nat.le_ceil A; dsimp [M_exp]; push_cast; linarith
    calc (n : ℝ) ^ (C_log / 2) * (n : ℝ) ^ ((t : ℝ) / 4) * Real.exp (-c' * (n : ℝ) ^ (1 / 2 : ℝ))
        = (n : ℝ) ^ A * Real.exp (-c' * (n : ℝ) ^ (1 / 2 : ℝ)) := by rw [← Real.rpow_add hn0]
      _ ≤ (n : ℝ) ^ A * (C_decay * (n : ℝ) ^ (-(M_exp : ℝ) * (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (rpow_neg_le_of_exp_bound (δ := (1 / 2 : ℝ)) hc'_pos hn0 M_exp) (by positivity)
      _ = C_decay * (n : ℝ) ^ (A - (M_exp : ℝ) * (1 / 2 : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_add hn0]; congr 2; ring
      _ ≤ C_decay * (n : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
            (by positivity)
  rw [hsad, hookDivGenFun_eq_qPochhammerInf (by omega : 1 ≤ t) hq (by simp), zero_mul,
    TauCeti.qPochhammerInf_zero_left, inv_one, one_pow, mul_one, norm_mul, norm_pow]
  have hgf0_le : ‖(TauCeti.qPochhammerInf q q)⁻¹‖ * ‖TauCeti.qPochhammerInf (q ^ t) (q ^ t)‖ ^ t ≤
      (Real.exp (max (Real.log C₁) 0 + C_const) * C₂ ^ t * (2 * Real.sqrt 6) ^ ((t : ℝ) / 2)) *
        (C_decay * (n : ℝ) ^ (-2 : ℝ)) := by
    refine (mul_le_mul hfirst_norm hsecond_norm (pow_nonneg (norm_nonneg _) _)
      (by positivity)).trans ?_
    calc _ = (Real.exp (max (Real.log C₁) 0 + C_const) * C₂ ^ t *
            (2 * Real.sqrt 6) ^ ((t : ℝ) / 2)) *
          ((n : ℝ) ^ (C_log / 2) * (n : ℝ) ^ ((t : ℝ) / 4) *
            (Real.exp ((1 / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)) *
              Real.exp (-(Real.pi ^ 2 / 6 * ((z₀)⁻¹).re)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hexp_comb (by positivity)).trans hpow_comb) (by positivity)
  calc Real.exp ((n : ℝ) * saddleRadius n) *
        ((‖(TauCeti.qPochhammerInf q q)⁻¹‖ * ‖TauCeti.qPochhammerInf (q ^ t) (q ^ t)‖ ^ t) *
          ‖(TauCeti.qPochhammerInf (Complex.exp (-quotientSaddleZ t n u))
            (Complex.exp (-quotientSaddleZ t n u)))⁻¹‖ ^ t)
      ≤ Real.exp ((n : ℝ) * saddleRadius n) *
          (((Real.exp (max (Real.log C₁) 0 + C_const) * C₂ ^ t *
              (2 * Real.sqrt 6) ^ ((t : ℝ) / 2)) * (C_decay * (n : ℝ) ^ (-2 : ℝ))) *
            (C₃ ^ t * Real.exp (Real.pi ^ 2 / (6 * saddleRadius n)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hgf0_le hthird (pow_nonneg (norm_nonneg _) _)
          (by positivity)) (Real.exp_nonneg _)
    _ = C_pref * C_decay *
          (Real.exp ((n : ℝ) * saddleRadius n) * Real.exp (Real.pi ^ 2 / (6 * saddleRadius n))) *
          (n : ℝ) ^ (-2 : ℝ) := by dsimp [C_pref]; ring
    _ = _ := by rw [← Real.exp_add, n_mul_saddleRadius_add_pi_sq_div hn]

/-! ### Step 4: Combined minor-arc estimate and main asymptotic theorems -/

private lemma minor_arc_integrals_bound {t : ℕ} (ht : 2 ≤ t) {α : ℂ} (hα : α.re = 0) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ‖(1 / (2 * (Real.pi : ℂ))) *
          ((∫ u in -Real.pi..(-majorCutoff n), saddleIntegrand t α n u) +
            (∫ u in (majorCutoff n)..Real.pi, saddleIntegrand t α n u))‖ ≤
        C * ‖hookDivPolyAsymptoticMain t α n‖ * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
  obtain ⟨C₁, _, hC₁⟩ := norm_saddleIntegrand_minor_case1 ht hα
  obtain ⟨C₂, _, hC₂⟩ := norm_saddleIntegrand_minor_case2 ht hα
  have hmc_pos : 0 < ‖mainPrefactorConst t α‖ :=
    norm_pos_iff.mpr (mainPrefactorConst_ne_zero (by omega : 1 ≤ t) hα)
  let C_tot : ℝ := max C₁ C₂ / ‖mainPrefactorConst t α‖
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hC₁, hC₂] with n hn h1 h2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcut_pos : 0 < majorCutoff n := majorCutoff_pos hn
  have hcut_pi : majorCutoff n ≤ Real.pi := by
    have hle1 : majorCutoff n ≤ 1 := by
      rw [majorCutoff_def]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    linarith [Real.two_le_pi]
  let B : ℝ := max C₁ C₂ * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * (n : ℝ) ^ (-2 : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hpt : ∀ u : ℝ, majorCutoff n ≤ |u| → |u| ≤ Real.pi → ‖saddleIntegrand t α n u‖ ≤ B :=
    fun u hu_lo hu_hi ↦ by
      let j := round ((t : ℝ) * u / (2 * Real.pi)); let φ := (t : ℝ) * u - 2 * Real.pi * (j : ℝ)
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hφ_hi : |φ| ≤ Real.pi := by
        have hid : φ = (2 * Real.pi) * ((t : ℝ) * u / (2 * Real.pi) - (j : ℝ)) := by
          dsimp [φ]; field_simp [h2pi.ne']
        rw [hid, abs_mul, abs_of_pos h2pi]
        exact (mul_le_mul_of_nonneg_left (abs_sub_round _) h2pi.le).trans_eq (by ring)
      by_cases hφ_case : majorCutoff n ≤ |φ|
      · exact (h1 u hφ_case hφ_hi).trans (by dsimp [B]; gcongr; exact le_max_left _ _)
      · push Not at hφ_case
        exact (h2 u hu_lo hu_hi hφ_case).trans (by dsimp [B]; gcongr; exact le_max_right _ _)
  have hint_bnd : ∀ a b : ℝ, a ≤ b → b - a ≤ Real.pi →
      (∀ u ∈ Set.Ioc a b, majorCutoff n ≤ |u| ∧ |u| ≤ Real.pi) →
      ‖∫ u in a..b, saddleIntegrand t α n u‖ ≤ B * Real.pi := fun a b hab hba hmem ↦
    (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
      rw [Set.uIoc_of_le hab] at hu; exact hpt u (hmem u hu).1 (hmem u hu).2).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact hba) hB_nn)
  have hleft := hint_bnd (-Real.pi) (-majorCutoff n) (by linarith) (by linarith) fun u hu ↦
    ⟨by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2],
      by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.1]⟩
  have hright := hint_bnd (majorCutoff n) Real.pi hcut_pi (by linarith) fun u hu ↦
    ⟨by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1],
      by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.2]⟩
  have h2pi_norm : ‖(1 / (2 * (Real.pi : ℂ)))‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, one_div]
  have hn_rpow : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  rw [norm_mul, h2pi_norm]
  calc (2 * Real.pi)⁻¹ * ‖(∫ u in -Real.pi..(-majorCutoff n), saddleIntegrand t α n u) +
          ∫ u in (majorCutoff n)..Real.pi, saddleIntegrand t α n u‖
      ≤ (2 * Real.pi)⁻¹ * (B * Real.pi + B * Real.pi) := mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add hleft hright)) (by positivity)
    _ = B := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ max C₁ C₂ * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
          ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 7 : ℝ))) :=
        mul_le_mul_of_nonneg_left hn_rpow (by positivity)
    _ = C_tot * ‖hookDivPolyAsymptoticMain t α n‖ * (n : ℝ) ^ (-(1 / 7 : ℝ)) := by
        rw [norm_hookDivPolyAsymptoticMain (by omega : 1 ≤ t) hα n]
        dsimp [C_tot]; field_simp [hmc_pos.ne']

/-- **Additive saddle-point asymptotic** for `Nat.Partition.hookDivPoly ℂ t n` evaluated at
$\exp(\alpha / \sqrt{n})$ for every integer $t \ge 2$ and $\mathrm{Re}\,\alpha = 0$. -/
theorem prop_formula_hookDivPoly {t : ℕ} (ht : 2 ≤ t) {α : ℂ} (hα : α.re = 0) :
    (fun n : ℕ ↦
      Polynomial.eval (Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)))
        (Nat.Partition.hookDivPoly ℂ t n) -
      hookDivPolyAsymptoticMain t α n) =O[atTop]
    (fun n : ℕ ↦ hookDivPolyAsymptoticMain t α n * (((n : ℝ) ^ (-(1 / 7 : ℝ)) : ℝ) : ℂ)) := by
  obtain ⟨C_maj, _, hMaj⟩ := major_arc_integral_sub_main_bound (by omega : 1 ≤ t) hα
  obtain ⟨C_min, _, hMin⟩ := minor_arc_integrals_bound ht hα
  refine Asymptotics.IsBigO.of_bound (C_maj + C_min) ?_
  filter_upwards [eventually_ge_atTop 1, hMaj, hMin] with n hn hmaj_n hmin_n
  have hcont := continuous_saddleIntegrand (by omega : 1 ≤ t) hn hα
  have hcauchy := eval_hookDivPoly_eq_shifted_integral (by omega : 1 ≤ t) n (saddleRadius_pos hn)
    (norm_exp_div_sqrt_eq_one hα n) (α.im / ((t : ℝ) * Real.sqrt (n : ℝ)))
  have heq_sad : (∫ u in -Real.pi..Real.pi,
      Complex.exp ((n : ℂ) * ((saddleRadius n : ℂ) +
          Complex.I * ((α.im / ((t : ℝ) * Real.sqrt (n : ℝ)) + u : ℝ) : ℂ))) *
        hookDivGenFun t (Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)))
          (Complex.exp (-((saddleRadius n : ℂ) +
            Complex.I * ((α.im / ((t : ℝ) * Real.sqrt (n : ℝ)) + u : ℝ) : ℂ))))) =
      ∫ u in -Real.pi..Real.pi, saddleIntegrand t α n u :=
    intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [saddleIntegrand_def, shiftedSaddleZ_def]
  have hsplit_int : (∫ u in -Real.pi..Real.pi, saddleIntegrand t α n u) =
      (∫ u in -Real.pi..(-majorCutoff n), saddleIntegrand t α n u) +
        (∫ u in -majorCutoff n..majorCutoff n, saddleIntegrand t α n u) +
        (∫ u in majorCutoff n..Real.pi, saddleIntegrand t α n u) := by
    have hi1 : IntervalIntegrable (saddleIntegrand t α n) volume (-Real.pi) (majorCutoff n) :=
      (hcont.intervalIntegrable (-Real.pi) (-majorCutoff n)).trans
        (hcont.intervalIntegrable (-majorCutoff n) (majorCutoff n))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hcont.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-Real.pi) (-majorCutoff n))
        (hcont.intervalIntegrable (-majorCutoff n) (majorCutoff n))]
  rw [show Polynomial.eval (Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)))
        (Nat.Partition.hookDivPoly ℂ t n) - hookDivPolyAsymptoticMain t α n =
      ((1 / (2 * (Real.pi : ℂ))) *
          (∫ u in -majorCutoff n..majorCutoff n, saddleIntegrand t α n u) -
        hookDivPolyAsymptoticMain t α n) +
      (1 / (2 * (Real.pi : ℂ))) *
        ((∫ u in -Real.pi..(-majorCutoff n), saddleIntegrand t α n u) +
          ∫ u in majorCutoff n..Real.pi, saddleIntegrand t α n u) by
      rw [hcauchy, heq_sad, hsplit_int]; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (norm_add_le _ _).trans ((add_le_add hmaj_n hmin_n).trans_eq (by ring))

/-- **Multiplicative saddle-point asymptotic** for `Nat.Partition.hookDivPoly ℂ t n` evaluated at
$\exp(\alpha / \sqrt{n})$ for every integer $t \ge 2$ and $\mathrm{Re}\,\alpha = 0$. -/
theorem prop_formula_hookDivPoly_mul_one_add {t : ℕ} (ht : 2 ≤ t) {α : ℂ} (hα : α.re = 0) :
    ∃ β : ℕ → ℂ,
      (∀ᶠ n : ℕ in atTop,
        Polynomial.eval (Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)))
          (Nat.Partition.hookDivPoly ℂ t n) =
        hookDivPolyAsymptoticMain t α n * (1 + β n)) ∧
      β =O[atTop] (fun n : ℕ ↦ (((n : ℝ) ^ (-(1 / 7 : ℝ)) : ℝ) : ℂ)) := by
  let β : ℕ → ℂ := fun n ↦
    (Polynomial.eval (Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)))
        (Nat.Partition.hookDivPoly ℂ t n) -
      hookDivPolyAsymptoticMain t α n) / hookDivPolyAsymptoticMain t α n
  refine ⟨β, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hne := hookDivPolyAsymptoticMain_ne_zero (by omega : 1 ≤ t) hn hα
    dsimp [β]; field_simp [hne]; ring
  · obtain ⟨C, hC⟩ := (prop_formula_hookDivPoly ht hα).bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1, hC] with n hn hbd
    have hne := hookDivPolyAsymptoticMain_ne_zero (by omega : 1 ≤ t) hn hα
    dsimp [β]; rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
    rw [norm_mul] at hbd; linarith

/-- **Characteristic-function convergence**: as $n \to \infty$,
$P_t(n, \exp(\alpha / \sqrt{n})) / (p(n) \exp(\alpha \sqrt{n} / t))$ converges to
$(1 + \alpha \sqrt{6} / (\pi t))^{-(t - 1) / 2}$ for every integer $t \ge 2$ and
$\mathrm{Re}\,\alpha = 0$. -/
theorem tendsto_eval_hookDivPoly_div_card_partition {t : ℕ} (ht : 2 ≤ t) {α : ℂ}
    (hα : α.re = 0) :
    Tendsto (fun n : ℕ ↦
      Polynomial.eval (Complex.exp (α / (Real.sqrt (n : ℝ) : ℂ)))
        (Nat.Partition.hookDivPoly ℂ t n) /
      ((Fintype.card n.Partition : ℂ) *
        Complex.exp (α * (Real.sqrt (n : ℝ) : ℂ) / (t : ℂ))))
      atTop
      (𝓝 ((1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ))) ^
        (-(((t : ℂ) - 1) / 2)))) := by
  let L : ℂ :=
    (1 + α * (Real.sqrt 6 : ℂ) / ((Real.pi : ℂ) * (t : ℂ))) ^ (-(((t : ℂ) - 1) / 2))
  obtain ⟨β, hβ_eq, hβ_O⟩ := prop_formula_hookDivPoly_mul_one_add ht hα
  have h1β : Tendsto (fun n : ℕ ↦ 1 + β n) atTop (𝓝 1) := by
    have hR := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp
      tendsto_natCast_atTop_atTop
    have hβ_lim := hβ_O.trans_tendsto
      (((Complex.continuous_ofReal.tendsto 0).comp hR).congr fun n ↦ by simp)
    simpa using tendsto_const_nhds.add hβ_lim
  obtain ⟨β₀, hβ₀_eq, hβ₀_O⟩ := Nat.Partition.exists_relError_card_partition
  have hcard_R : Tendsto (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) /
      Nat.Partition.hardyRamanujanMainTerm n) atTop (𝓝 1) := by
    have hβ₀_lim := hβ₀_O.trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    refine (by simpa using tendsto_const_nhds.add hβ₀_lim :
      Tendsto (fun n : ℕ ↦ 1 + β₀ n) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hβ₀_eq n hn, mul_div_cancel_left₀ _ (Nat.Partition.hardyRamanujanMainTerm_pos hn).ne']
  have hhr_div_card : Tendsto (fun n : ℕ ↦ hookDivPolyAsymptoticMain t 0 n /
      (Fintype.card n.Partition : ℂ)) atTop (𝓝 1) := by
    refine ((Complex.continuous_ofReal.tendsto 1).comp
      (by simpa [inv_div] using hcard_R.inv₀ one_ne_zero)).congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_div,
      Nat.Partition.hardyRamanujanMainTerm_def, hookDivPolyAsymptoticMain_zero_alpha]
    push_cast; rfl
  have hcard_ne : ∀ᶠ n : ℕ in atTop, (Fintype.card n.Partition : ℂ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1,
      hcard_R.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hgt h0
    have hhr := Nat.Partition.hardyRamanujanMainTerm_pos hn
    have : (Fintype.card n.Partition : ℝ) = 0 := by exact_mod_cast h0
    rw [this, zero_div] at hgt; linarith
  have hprod : Tendsto (fun n : ℕ ↦ L * (1 + β n) *
      (hookDivPolyAsymptoticMain t 0 n / (Fintype.card n.Partition : ℂ))) atTop (𝓝 L) := by
    simpa using ((tendsto_const_nhds (x := L)).mul h1β).mul hhr_div_card
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hβ_eq, hcard_ne] with n hn hP hcard
  have hratio := hookDivPolyAsymptoticMain_ratio_zero_alpha (by omega : 1 ≤ t) hn hα
  have hM0 := hookDivPolyAsymptoticMain_ne_zero (by omega : 1 ≤ t) hn (rfl : (0 : ℂ).re = 0)
  have hexp0 := Complex.exp_ne_zero (α * (Real.sqrt (n : ℝ) : ℂ) / (t : ℂ))
  dsimp [L]; rw [hP, ← hratio]; field_simp [hcard, hM0, hexp0]

end Papers.arxiv_2207_06486
