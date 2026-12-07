module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05210.MonotoneTaylorBergman

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Property $(\star)$ for Weighted Dirichlet Spaces ($1 < p < \infty$)

Establishes two-sided derivative radial-mean estimates and proves Remark 6.1(2)
(`mem_diskWeightedDirichlet_iff_summable_of_antitone`,
`hasMonotoneTaylorProperty_diskWeightedDirichlet`) and the Proposition 6.2 corollary for
`DiskWeightedDirichletSpace p α` from Section 6 of Jianjun Jin, Shuan Tang, and Xiaogao Feng,
*Hilbert-type operators acting between weighted Fock spaces* (`arXiv:2205.05210v5`, *Complex Anal.
Oper. Theory* **16**, 103 (2022)) unconditionally under standard Lean axioms for all
$1 < p < \infty$.

## Main declarations

* `Papers.«arxiv-2205.05210».mem_diskWeightedDirichlet_iff_summable_of_antitone`,
  `Papers.«arxiv-2205.05210».hasMonotoneTaylorProperty_diskWeightedDirichlet`: explicit-exponent
  characterization and Property $(\star)$ on `DiskWeightedDirichletSpace p α` ($1 < p < \infty$,
  $p - 2 < \alpha \le p - 1$) with exponent $G = 2p - 3 - \alpha$.
* `Papers.«arxiv-2205.05210».one_le_of_isBoundedDiskHilbertTypeOp_diskWeightedDirichlet`:
  Proposition 6.2 necessary bound $1 \le \lambda$ on `DiskWeightedDirichletSpace p α`.

## Source correspondence

From `main.tex`, Section 6, lines 464--514.
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 4. Derivative Circle Bounds, Remark 6.1(2), and Proposition 6.2 for $D^p_\alpha$ -/

private lemma add_rpow_le {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ (2 : ℝ) ^ p * (x ^ p + y ^ p) := by
  have hle : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  calc (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (add_nonneg hx hy) hle hp
    _ = (2 : ℝ) ^ p * (max x y) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left hx)
    _ ≤ (2 : ℝ) ^ p * (x ^ p + y ^ p) := mul_le_mul_of_nonneg_left (by
        rcases le_total x y with hxy | hxy
        · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg hx p]
        · rw [max_eq_left hxy]; linarith [Real.rpow_nonneg hy p]) (by positivity)

private lemma norm_one_sub_exp_I_mul_ge' {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    2 * t / Real.pi ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ := by
  have hsin : t / Real.pi ≤ Real.sin (t / 2) :=
    (Real.mul_le_sin (div_nonneg ht0 zero_le_two) (by linarith)).trans_eq' (by ring)
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
    have hsc := Real.sin_sq_add_cos_sq t
    calc (1 - Real.cos t) * (1 - Real.cos t) + (0 - Real.sin t) * (0 - Real.sin t)
        = 2 - 2 * Real.cos t - (1 - (Real.sin t ^ 2 + Real.cos t ^ 2)) := by ring
      _ = 4 * Real.sin (t / 2) ^ 2 := by rw [hsc, hcos]; ring
  have hsq_le : (2 * t / Real.pi) ^ 2 ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 := by
    rw [hsq, show (2 * t / Real.pi) ^ 2 = 4 * (t / Real.pi) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg ht0 Real.pi_pos.le) hsin 2) (by norm_num)
  rw [← Real.sqrt_sq (div_nonneg (mul_nonneg zero_le_two ht0) Real.pi_pos.le),
    ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_le

private lemma deriv_powerSeriesFun_radialMean_lower {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (K : ℕ) :
    ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * (a (n + 1) * r ^ n) ^ p ≤
      ((2 * Real.pi) * (p / (p - 1)) ^ p * ((6 * Real.pi) ^ p * (4 / Real.pi))) *
        Complex.DiskHardySpace.radialMean p (deriv (powerSeriesFun a)) r := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd_diff : DifferentiableOn ℂ (deriv (powerSeriesFun a)) (ball (0 : ℂ) 1) :=
    (differentiableOn_powerSeriesFun ha_nn ha_anti).1.deriv isOpen_ball
  let g : ℝ → ℝ := fun s ↦
    ‖deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ)))‖
  have hg_cont : Continuous g := by
    simpa only [g, Real.rpow_one] using
      continuous_norm_circle_rpow one_pos hd_diff.continuousOn hr0 hr1
  have hhardy := continuous_hardy_ineq hp (by positivity : 0 < Real.pi / 2)
    hg_cont.continuousOn fun _ _ ↦ norm_nonneg _
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let F : ℝ → ℝ := fun t ↦ (t⁻¹ * G t) ^ p
  have hG_cont : ContinuousOn G (Icc 0 (Real.pi / 2)) :=
    (intervalIntegral.continuousOn_primitive (μ := volume)
      (hg_cont.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)).congr
      fun t ht ↦ by dsimp only [G]; rw [intervalIntegral.integral_of_le ht.1]
  have hF_cont : ContinuousOn F (Ioc 0 (Real.pi / 2)) :=
    ((continuousOn_id.inv₀ fun t (ht : t ∈ Ioc 0 (Real.pi / 2)) ↦ ht.1.ne').mul
      (hG_cont.mono Ioc_subset_Icc_self)).rpow_const fun _ _ ↦ Or.inr hp0.le
  have hF_nn : ∀ t ∈ Ioc 0 (Real.pi / 2), 0 ≤ F t := fun t ht ↦
    Real.rpow_nonneg (mul_nonneg (inv_pos.mpr ht.1).le
      (intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ norm_nonneg _)) p
  let c : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m
  have hc_nn : ∀ m, 0 ≤ c m := fun m ↦
    mul_nonneg (mul_nonneg (by positivity) (ha_nn _)) (pow_nonneg hr0 _)
  have hc_sum : Summable c :=
    ((summable_nat_add_one_mul_pow hr0 hr1).mul_left (a 0)).of_nonneg_of_le hc_nn fun m ↦ by
      dsimp only [c]
      calc ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m
          = a (m + 1) * (((m + 1 : ℕ) : ℝ) * r ^ m) := by ring
        _ ≤ a 0 * (((m + 1 : ℕ) : ℝ) * r ^ m) :=
            mul_le_mul_of_nonneg_right (ha_anti (Nat.zero_le _)) (by positivity)
  have him_eq : ∀ s : ℝ,
      (Complex.exp (Complex.I * (s : ℂ)) *
          deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ)))).im =
        ∑' m : ℕ, c m * Real.sin (((m + 1 : ℕ) : ℝ) * s) := fun s ↦ by
    have him_term : ∀ m : ℕ,
        (Complex.exp (Complex.I * (s : ℂ)) *
          (((m + 1 : ℕ) : ℂ) * (a (m + 1) : ℂ) *
            ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ^ m)).im =
          c m * Real.sin (((m + 1 : ℕ) : ℝ) * s) := fun m ↦ by
      have hpow : Complex.exp (Complex.I * (s : ℂ)) *
            ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ^ m =
          ((r ^ m : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * s : ℝ) * Complex.I) := by
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
        calc Complex.exp (Complex.I * (s : ℂ)) *
              (((r ^ m : ℝ) : ℂ) * Complex.exp (m * (Complex.I * (s : ℂ))))
            = ((r ^ m : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (m * (Complex.I * (s : ℂ)))) := by
              ring
          _ = ((r ^ m : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * s : ℝ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      have hre : ((c m : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * s : ℝ) * Complex.I) =
          Complex.exp (Complex.I * (s : ℂ)) *
            (((m + 1 : ℕ) : ℂ) * (a (m + 1) : ℂ) *
              ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ^ m) := by
        calc ((c m : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * s : ℝ) * Complex.I)
            = (((m + 1 : ℕ) : ℂ) * (a (m + 1) : ℂ)) *
                (((r ^ m : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * s : ℝ) * Complex.I)) := by
              dsimp only [c]; push_cast; ring
          _ = _ := by rw [← hpow]; ring
      rw [← hre, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hsum_rot := (hasSum_deriv_powerSeriesFun ha_nn ha_anti
      (circle_mem_ball hr0 hr1 s)).mul_left (Complex.exp (Complex.I * (s : ℂ)))
    have h0 := (Complex.imCLM.hasSum hsum_rot).tsum_eq.symm
    simpa only [Complex.imCLM_apply, him_term] using h0
  let u : ℕ → ℝ := fun k ↦ ((6 * Real.pi)⁻¹ * ((k : ℝ) ^ 2) * (a k * r ^ (k - 1))) ^ p
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ Real.rpow_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (ha_nn k) (pow_nonneg hr0 _))) p
  have hbd : ∀ k ∈ Finset.Ico 1 (K + 1),
      ∀ t ∈ Ioc (Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) (Real.pi / (2 * (k : ℝ))), u k ≤ F t := by
    intro k hk t ht
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have ht0 : 0 < t := lt_trans (div_pos Real.pi_pos (by positivity)) ht.1
    have hG_ge_im :
        ∫ s in (0 : ℝ)..t, (∑' m : ℕ, c m * Real.sin (((m + 1 : ℕ) : ℝ) * s)) ≤ G t := by
      rw [intervalIntegral.integral_of_le ht0.le]
      dsimp only [G]; rw [intervalIntegral.integral_of_le ht0.le]
      have hcont_im : Continuous (fun s : ℝ ↦ (Complex.exp (Complex.I * (s : ℂ)) *
          deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ)))).im) :=
        Complex.continuous_im.comp ((Complex.continuous_exp.comp (continuous_const.mul
          Complex.continuous_ofReal)).mul (hd_diff.continuousOn.comp_continuous
            (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))) (circle_mem_ball hr0 hr1)))
      refine setIntegral_mono_on
        ((hcont_im.congr fun s ↦ him_eq s).continuousOn.integrableOn_compact isCompact_Icc
          |>.mono_set Ioc_subset_Icc_self)
        ((hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun s _ ↦ ?_
      rw [← him_eq s]
      refine ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans_eq ?_
      dsimp only [g]
      rw [norm_mul, mul_comm Complex.I (s : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [integral_tsum_sin_succ hc_nn hc_sum ht0.le] at hG_ge_im
    have hsum_term_nn : ∀ m : ℕ,
        0 ≤ c m * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ)) :=
      fun m ↦ mul_nonneg (hc_nn m)
        (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by positivity))
    have hsumm_sin : Summable
        (fun m : ℕ ↦ c m * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ))) :=
      (hc_sum.mul_left 2).of_nonneg_of_le hsum_term_nn fun m ↦ by
        have h1 : Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_le_one (((m + 1 : ℕ) : ℝ) * t / 2),
            Real.neg_one_le_sin (((m + 1 : ℕ) : ℝ) * t / 2)]
        have h2 : 2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ) ≤ 2 :=
          div_le_of_le_mul₀ (by positivity) (by positivity) (by
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            nlinarith)
        exact (mul_le_mul_of_nonneg_left h2 (hc_nn m)).trans_eq (mul_comm _ _)
    have hpart_le :
        ∑ m ∈ Finset.range k,
            c m * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ)) ≤ G t :=
      (hsumm_sin.sum_le_tsum (Finset.range k) fun m _ ↦ hsum_term_nn m).trans hG_ge_im
    have hsin_m : ∀ m ∈ Finset.range k,
        (a k * r ^ (k - 1)) * (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 / Real.pi ^ 2) ≤
          c m * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      have hmk : m + 1 ≤ k := Finset.mem_range.mp hm
      have hm_le : m ≤ k - 1 := by omega
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have harg_le : ((m + 1 : ℕ) : ℝ) * t / 2 ≤ Real.pi / 2 := by
        have hm_le_k : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
        calc ((m + 1 : ℕ) : ℝ) * t / 2 ≤ (k : ℝ) * (Real.pi / (2 * (k : ℝ))) / 2 := by
              gcongr; exact ht.2
          _ = Real.pi / 4 := by field_simp [hk_pos.ne']; ring
          _ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have hsin_div : ((m + 1 : ℕ) : ℝ) * t / Real.pi ≤ Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) :=
        (Real.mul_le_sin (by positivity) harg_le).trans_eq' (by ring)
      have hsq : (((m + 1 : ℕ) : ℝ) * t / Real.pi) ^ 2 ≤
          Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsin_div 2
      have hterm_eq :
          c m * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ)) =
            (a (m + 1) * r ^ m) * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2) := by
        dsimp only [c]; field_simp [hm_pos.ne']
      have hcoeff_ge : a k * r ^ (k - 1) ≤ a (m + 1) * r ^ m :=
        mul_le_mul (ha_anti hmk) (pow_le_pow_of_le_one hr0 hr1.le hm_le)
          (pow_nonneg hr0 _) (ha_nn (m + 1))
      have hsin_sq_ge : 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 / Real.pi ^ 2 ≤
          2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 :=
        (show 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 / Real.pi ^ 2 =
          2 * (((m + 1 : ℕ) : ℝ) * t / Real.pi) ^ 2 by ring) ▸
          mul_le_mul_of_nonneg_left hsq zero_le_two
      rw [hterm_eq]
      exact mul_le_mul hcoeff_ge hsin_sq_ge (by positivity)
        (mul_nonneg (ha_nn _) (pow_nonneg hr0 _))
    have hsum_nat : ∀ m : ℕ, m ^ 3 ≤ 3 * ∑ j ∈ Finset.range m, (j + 1) ^ 2 := fun m ↦ by
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hstep : (n + 1) ^ 3 ≤ n ^ 3 + 3 * (n + 1) ^ 2 := by ring_nf; omega
        omega
    have hsum_k : (k : ℝ) ^ 3 ≤ 3 * ∑ m ∈ Finset.range k, ((m + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hsum_nat k
    have hG_lower : (a k * r ^ (k - 1)) * (2 * (k : ℝ) ^ 3 * t ^ 2 / (3 * Real.pi ^ 2)) ≤ G t := by
      calc (a k * r ^ (k - 1)) * (2 * (k : ℝ) ^ 3 * t ^ 2 / (3 * Real.pi ^ 2))
          ≤ (a k * r ^ (k - 1)) *
              (2 * (3 * ∑ m ∈ Finset.range k, ((m + 1 : ℕ) : ℝ) ^ 2) *
                t ^ 2 / (3 * Real.pi ^ 2)) := by
            gcongr; exact mul_nonneg (ha_nn k) (pow_nonneg hr0 _)
        _ = ∑ m ∈ Finset.range k,
              (a k * r ^ (k - 1)) * (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 / Real.pi ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ _ := (Finset.sum_le_sum hsin_m).trans hpart_le
    have hdiv_lower : (6 * Real.pi)⁻¹ * (k : ℝ) ^ 2 * (a k * r ^ (k - 1)) ≤ t⁻¹ * G t := by
      have hk_le2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
      have ht_lower : Real.pi / (4 * (k : ℝ)) ≤ t :=
        calc Real.pi / (4 * (k : ℝ)) = Real.pi / (2 * (2 * (k : ℝ))) := by ring
          _ ≤ Real.pi / (2 * ((k + 1 : ℕ) : ℝ)) := by gcongr
          _ ≤ t := ht.1.le
      calc (6 * Real.pi)⁻¹ * (k : ℝ) ^ 2 * (a k * r ^ (k - 1))
          = (a k * r ^ (k - 1)) *
              (2 * (k : ℝ) ^ 3 * (Real.pi / (4 * (k : ℝ))) / (3 * Real.pi ^ 2)) := by
            field_simp [hk_pos.ne', Real.pi_ne_zero]; ring
        _ ≤ (a k * r ^ (k - 1)) * (2 * (k : ℝ) ^ 3 * t / (3 * Real.pi ^ 2)) := by
            gcongr; exact mul_nonneg (ha_nn k) (pow_nonneg hr0 _)
        _ = t⁻¹ * ((a k * r ^ (k - 1)) * (2 * (k : ℝ) ^ 3 * t ^ 2 / (3 * Real.pi ^ 2))) := by
            field_simp [ht0.ne']
        _ ≤ t⁻¹ * G t := mul_le_mul_of_nonneg_left hG_lower (inv_pos.mpr ht0).le
    exact Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (ha_nn k) (pow_nonneg hr0 _))) hdiv_lower hp0.le
  have htotal :
      ∑ k ∈ Finset.Ico 1 (K + 1), (Real.pi / 4) * ((k : ℝ) ^ (-2 : ℝ)) * u k ≤
        (p / (p - 1)) ^ p *
          (2 * Real.pi * Complex.DiskHardySpace.radialMean p (deriv (powerSeriesFun a)) r) :=
    (sum_Ico_le_integral_Ioc_pi_div_two hF_cont hhardy.1 hF_nn hu_nn K hbd).trans
      (hhardy.2.trans (mul_le_mul_of_nonneg_left
        (integral_Ioc_zero_pi_div_two_le_two_pi_mul_radialMean hp0 hd_diff.continuousOn hr0 hr1)
        (by positivity)))
  have hrewrite :
      ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * (a (n + 1) * r ^ n) ^ p =
        ((6 * Real.pi) ^ p * (4 / Real.pi)) *
          ∑ k ∈ Finset.Ico 1 (K + 1), (Real.pi / 4) * ((k : ℝ) ^ (-2 : ℝ)) * u k := by
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h6pi : (0 : ℝ) < 6 * Real.pi := by positivity
    have hu_eq : u (1 + n) = ((6 * Real.pi)⁻¹) ^ p * (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ^ p *
          (a (n + 1) * r ^ n) ^ p := by
      dsimp only [u]
      rw [show 1 + n = n + 1 by omega, show n + 1 - 1 = n by omega,
        Real.mul_rpow (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg (ha_nn (n + 1)) (pow_nonneg hr0 n)),
        Real.mul_rpow (by positivity) (sq_nonneg _)]
    have hk_pow : ((1 + n : ℕ) : ℝ) ^ (-2 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ^ p =
        ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) := by
      rw [show 1 + n = n + 1 by omega, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; push_cast; ring
    have h6pi_cancel : (6 * Real.pi) ^ p * ((6 * Real.pi)⁻¹) ^ p = 1 := by
      rw [← Real.mul_rpow h6pi.le (inv_pos.mpr h6pi).le, mul_inv_cancel₀ h6pi.ne', Real.one_rpow]
    rw [hu_eq]
    calc ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * (a (n + 1) * r ^ n) ^ p
        = (((6 * Real.pi) ^ p * ((6 * Real.pi)⁻¹) ^ p) * ((4 / Real.pi) * (Real.pi / 4))) *
            ((((1 + n : ℕ) : ℝ) ^ (-2 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ^ p) *
              (a (n + 1) * r ^ n) ^ p) := by
          rw [h6pi_cancel, hk_pow]; field_simp [Real.pi_ne_zero]
      _ = _ := by ring
  rw [hrewrite]
  exact (mul_le_mul_of_nonneg_left htotal (by positivity)).trans_eq (by ring)

private lemma deriv_powerSeriesFun_radialMean_upper {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.DiskHardySpace.radialMean p (deriv (powerSeriesFun a)) r ≤
      ((2 * (1 + 2 * Real.pi)) ^ p *
          ((1 + hardyTailConst p ^ p) + 2 * Real.pi⁻¹ * ((2 * p) ^ p + hardyTailConst p ^ p))) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * (a (n + 1) * r ^ n) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd_diff : DifferentiableOn ℂ (deriv (powerSeriesFun a)) (ball (0 : ℂ) 1) :=
    (differentiableOn_powerSeriesFun ha_nn ha_anti).1.deriv isOpen_ball
  let F : ℝ → ℝ := fun t ↦
    ‖deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p
  have hF_cont : ContinuousOn F (Icc 0 Real.pi) :=
    (continuous_norm_circle_rpow hp0 hd_diff.continuousOn hr0 hr1).continuousOn
  have hF_nn : ∀ t ∈ Icc 0 Real.pi, 0 ≤ F t := fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  let b : ℕ → ℝ := fun n ↦ a (n + 1) * r ^ n
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ mul_nonneg (ha_nn _) (pow_nonneg hr0 n)
  have hb_anti : Antitone b := fun m n hmn ↦
    mul_le_mul (ha_anti (Nat.add_le_add_right hmn 1)) (pow_le_pow_of_le_one hr0 hr1.le hmn)
      (pow_nonneg hr0 _) (ha_nn _)
  have hb_sum : Summable b :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (a 0)).of_nonneg_of_le hb_nn fun n ↦
      mul_le_mul_of_nonneg_right (ha_anti (Nat.zero_le _)) (pow_nonneg hr0 n)
  have hb_wsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * b n ^ p) :=
    summable_rpow_mul_antitone_mul_pow hp0 (2 * p - 2) (fun n ↦ ha_nn (n + 1))
      (fun _ _ hmn ↦ ha_anti (Nat.add_le_add_right hmn 1)) hr0 hr1
  have htail_hardy := discrete_hardy_tail hp hb_nn hb_sum hb_wsum
  have hc_nn : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) * b n := fun n ↦
    mul_nonneg (Nat.cast_nonneg _) (hb_nn n)
  have hb_mul_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * b n) :=
    ((summable_nat_add_one_mul_pow hr0 hr1).mul_left (a 0)).of_nonneg_of_le hc_nn fun n ↦ by
      dsimp only [b]
      calc ((n + 1 : ℕ) : ℝ) * (a (n + 1) * r ^ n)
          = a (n + 1) * (((n + 1 : ℕ) : ℝ) * r ^ n) := by ring
        _ ≤ a 0 * (((n + 1 : ℕ) : ℝ) * r ^ n) :=
            mul_le_mul_of_nonneg_right (ha_anti (Nat.zero_le _)) (by positivity)
  have hhead_hardy := discrete_hardy_head hp hc_nn
    (hb_wsum.congr fun n ↦ by
      have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [Real.mul_rpow hn1.le (hb_nn n), ← mul_assoc, ← Real.rpow_add hn1]; congr 2; ring)
  have htail_bound : ∀ (m : ℕ) {t : ℝ}, 0 < t → t ≤ Real.pi →
      ‖deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        (∑ n ∈ Finset.range m, ((n + 1 : ℕ) : ℝ) * b n) +
          (Real.pi / t) * ((m : ℝ) * b m + ∑' j : ℕ, b (j + m)) := by
    intro m t ht0 htpi
    let z : ℂ := Complex.exp (Complex.I * (t : ℂ))
    have hz1 : ‖z‖ = 1 := by
      dsimp [z]; rw [mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hsum_ps : HasSum (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) * b n : ℝ) : ℂ) * z ^ n)
        (deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) :=
      (hasSum_deriv_powerSeriesFun ha_nn ha_anti (circle_mem_ball hr0 hr1 t)).congr_fun
        fun n ↦ by dsimp only [b, z]; rw [mul_pow, ← Complex.ofReal_pow]; push_cast; ring
    have hsplit : deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
        (∑ n ∈ Finset.range m, ((((n + 1 : ℕ) : ℝ) * b n : ℝ) : ℂ) * z ^ n) +
          z ^ m * ∑' j : ℕ, ((((j + m + 1 : ℕ) : ℝ) * b (j + m) : ℝ) : ℂ) * z ^ j := by
      rw [← hsum_ps.tsum_eq, ← hsum_ps.summable.sum_add_tsum_nat_add m]
      congr 1; rw [← tsum_mul_left]
      exact tsum_congr fun j ↦ by rw [pow_add, show j + m + 1 = (j + m) + 1 by omega]; ring
    have hhead : ‖∑ n ∈ Finset.range m, ((((n + 1 : ℕ) : ℝ) * b n : ℝ) : ℂ) * z ^ n‖ ≤
        ∑ n ∈ Finset.range m, ((n + 1 : ℕ) : ℝ) * b n :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_mul, Complex.norm_of_nonneg (hc_nn n), norm_pow, hz1, one_pow, mul_one])
    have hz_ge : 2 * t / Real.pi ≤ ‖1 - z‖ := norm_one_sub_exp_I_mul_ge' ht0.le htpi
    have h1z_pos : 0 < ‖1 - z‖ := lt_of_lt_of_le (by positivity) hz_ge
    have hzne : z ≠ 1 := fun h ↦ by
      rw [h, sub_self, norm_zero] at h1z_pos; exact lt_irrefl 0 h1z_pos
    let d : ℕ → ℝ := fun j ↦ ((j + m + 1 : ℕ) : ℝ) * b (j + m)
    have hd_nn : ∀ j, 0 ≤ d j := fun j ↦ mul_nonneg (by positivity) (hb_nn _)
    have hd_sum : Summable (fun j : ℕ ↦ (d j : ℂ) * z ^ j) := by
      refine (((summable_nat_add_iff m).mpr hb_mul_sum).congr fun j ↦ ?_).of_norm
      rw [norm_mul, Complex.norm_of_nonneg (hd_nn j), norm_pow, hz1, one_pow, mul_one]
    have hB : ∀ L : ℕ, |d 0| + |d L| + ∑ j ∈ Finset.range L, |d (j + 1) - d j| ≤
        2 * ((m : ℝ) * b m + ∑' j : ℕ, b (j + m)) := by
      intro L
      have hdiff_le : ∀ j : ℕ, |d (j + 1) - d j| ≤ (d j - d (j + 1)) + 2 * b (j + m + 1) := by
        intro j
        have heq : d (j + 1) - d j =
            b (j + m + 1) - ((j + m + 1 : ℕ) : ℝ) * (b (j + m) - b (j + m + 1)) := by
          dsimp only [d]; push_cast; ring
        have hsub_nn : 0 ≤ ((j + m + 1 : ℕ) : ℝ) * (b (j + m) - b (j + m + 1)) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (hb_anti (Nat.le_succ _)))
        have h1 : |d (j + 1) - d j| ≤
            b (j + m + 1) + ((j + m + 1 : ℕ) : ℝ) * (b (j + m) - b (j + m + 1)) := by
          rw [heq]
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hb_nn _), abs_of_nonneg hsub_nn])
        exact h1.trans_eq (by dsimp only [d]; push_cast; ring)
      have htele : ∑ j ∈ Finset.range L, (d j - d (j + 1)) = d 0 - d L := by
        induction L with
        | zero => simp
        | succ L ih => rw [Finset.sum_range_succ, ih]; ring
      have hsum_b_le : ∑ j ∈ Finset.range L, b (j + m + 1) ≤ ∑' j : ℕ, b (j + m + 1) := by
        have hs : Summable (fun j : ℕ ↦ b (j + m + 1)) := by
          simpa [add_assoc] using (summable_nat_add_iff (m + 1)).mpr hb_sum
        exact hs.sum_le_tsum (Finset.range L) fun _ _ ↦ hb_nn _
      have htsum_shift : ∑' j : ℕ, b (j + m) = b m + ∑' j : ℕ, b (j + m + 1) := by
        have hs : Summable (fun j : ℕ ↦ b (j + m)) := (summable_nat_add_iff m).mpr hb_sum
        rw [hs.tsum_eq_zero_add, zero_add]
        congr 1; exact tsum_congr fun j ↦ by rw [add_right_comm]
      calc |d 0| + |d L| + ∑ j ∈ Finset.range L, |d (j + 1) - d j|
          ≤ d 0 + d L + ∑ j ∈ Finset.range L, ((d j - d (j + 1)) + 2 * b (j + m + 1)) := by
            rw [abs_of_nonneg (hd_nn 0), abs_of_nonneg (hd_nn L)]
            exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hdiff_le j)
        _ = 2 * d 0 + 2 * ∑ j ∈ Finset.range L, b (j + m + 1) := by
            rw [Finset.sum_add_distrib, htele, ← Finset.mul_sum]; ring
        _ ≤ 2 * (((m + 1 : ℕ) : ℝ) * b m + ∑' j : ℕ, b (j + m + 1)) := by
            dsimp only [d]; simp only [zero_add]; linarith
        _ = 2 * ((m : ℝ) * b m + ∑' j : ℕ, b (j + m)) := by
            rw [htsum_shift]; push_cast; ring
    have htail : ‖z ^ m * ∑' j : ℕ, (d j : ℂ) * z ^ j‖ ≤
        (Real.pi / t) * ((m : ℝ) * b m + ∑' j : ℕ, b (j + m)) := by
      rw [norm_mul, norm_pow, hz1, one_pow, one_mul]
      calc ‖∑' j : ℕ, (d j : ℂ) * z ^ j‖
          ≤ (2 * ((m : ℝ) * b m + ∑' j : ℕ, b (j + m))) / ‖1 - z‖ :=
            norm_tsum_mul_pow_le_abel hz1.le hzne hd_sum hB
        _ ≤ (2 * ((m : ℝ) * b m + ∑' j : ℕ, b (j + m))) / (2 * t / Real.pi) :=
            div_le_div_of_nonneg_left (mul_nonneg zero_le_two
              (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb_nn _))
                (tsum_nonneg fun _ ↦ hb_nn _))) (by positivity) hz_ge
        _ = (Real.pi / t) * ((m : ℝ) * b m + ∑' j : ℕ, b (j + m)) := by
            field_simp [Real.pi_ne_zero, ht0.ne']
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hhead htail)
  let u₀ : ℝ := (2 * (1 + 2 * Real.pi)) ^ p * (b 0 ^ p + (∑' j : ℕ, b (j + 1)) ^ p)
  have hu₀ : ∀ t ∈ Ioc (1 : ℝ) Real.pi, F t ≤ u₀ := fun t ht ↦ by
    have hnorm := htail_bound 1 (lt_trans zero_lt_one ht.1) ht.2
    rw [Finset.sum_range_one] at hnorm
    have hb1 : b 1 ≤ b 0 := hb_anti (Nat.zero_le 1)
    have hpi_le : Real.pi / t ≤ Real.pi := div_le_self Real.pi_pos.le ht.1.le
    have hmul : (Real.pi / t) * ((1 : ℝ) * b 1 + ∑' j : ℕ, b (j + 1)) ≤
        Real.pi * (b 0 + ∑' j : ℕ, b (j + 1)) :=
      mul_le_mul hpi_le (by linarith) (add_nonneg (mul_nonneg zero_le_one (hb_nn 1))
        (tsum_nonneg fun _ ↦ hb_nn _)) Real.pi_pos.le
    have hle : ‖deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        (1 + 2 * Real.pi) * (b 0 + ∑' j : ℕ, b (j + 1)) := by
      have hts_nn : 0 ≤ ∑' j : ℕ, b (j + 1) := tsum_nonneg fun _ ↦ hb_nn _
      simp only [zero_add, Nat.cast_one, one_mul] at hnorm hmul
      calc ‖deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖
          ≤ b 0 + Real.pi * (b 0 + ∑' j : ℕ, b (j + 1)) := hnorm.trans (add_le_add le_rfl hmul)
        _ ≤ (1 + 2 * Real.pi) * (b 0 + ∑' j : ℕ, b (j + 1)) := by
            nlinarith [Real.pi_pos, hb_nn 0, hts_nn]
    exact (Real.rpow_le_rpow (norm_nonneg _) hle hp0.le).trans
      ((Real.mul_rpow (by positivity) (add_nonneg (hb_nn 0)
        (tsum_nonneg fun _ ↦ hb_nn _))).trans_le ((mul_le_mul_of_nonneg_left
          (add_rpow_le hp0.le (hb_nn 0) (tsum_nonneg fun _ ↦ hb_nn _)) (by positivity)).trans_eq
            (by dsimp only [u₀]; rw [← mul_assoc, ← Real.mul_rpow (by positivity) zero_le_two,
              mul_comm (1 + 2 * Real.pi) 2])))
  let u : ℕ → ℝ := fun k ↦ (2 * (1 + 2 * Real.pi)) ^ p *
    ((∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n) ^ p +
      (((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, b (j + k + 1)) ^ p)
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg (by positivity) (add_nonneg
    (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ hc_nn n) p)
    (Real.rpow_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ hb_nn _)) p))
  have hu_split : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k = (2 * (1 + 2 * Real.pi)) ^ p *
      (((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n) ^ p +
        ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑' j : ℕ, b (j + k + 1)) ^ p) := fun k ↦ by
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          (((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, b (j + k + 1)) ^ p =
        ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (∑' j : ℕ, b (j + k + 1)) ^ p := by
      rw [Real.mul_rpow hk1.le (tsum_nonneg fun _ ↦ hb_nn _), ← mul_assoc,
        ← Real.rpow_add hk1, show (-2 : ℝ) + p = p - 2 by ring]
    dsimp only [u]
    calc ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          ((2 * (1 + 2 * Real.pi)) ^ p *
            ((∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n) ^ p +
              (((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, b (j + k + 1)) ^ p))
        = (2 * (1 + 2 * Real.pi)) ^ p *
            (((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
                (∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n) ^ p +
              ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
                (((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, b (j + k + 1)) ^ p) := by ring
      _ = _ := by rw [hpow]
  have hu_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k) :=
    ((hhead_hardy.1.add htail_hardy.1).mul_left ((2 * (1 + 2 * Real.pi)) ^ p)).congr
      fun k ↦ (hu_split k).symm
  have hbd : ∀ k : ℕ, 1 ≤ k →
      ∀ t ∈ Ioc (((k + 1 : ℕ) : ℝ)⁻¹) (((k : ℕ) : ℝ)⁻¹), F t ≤ u k := fun k hk t ht ↦ by
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have ht_pi : t ≤ Real.pi := by
      have : t ≤ 1 := ht.2.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
      linarith [Real.two_le_pi]
    have hnorm := htail_bound (k + 1) ht0 ht_pi
    have ht_inv : t⁻¹ ≤ ((k + 1 : ℕ) : ℝ) := (inv_le_comm₀ ht0 (by positivity)).mpr ht.1.le
    have hpi_le : Real.pi / t ≤ Real.pi * ((k + 1 : ℕ) : ℝ) := by
      calc Real.pi / t = Real.pi * t⁻¹ := div_eq_mul_inv _ _
        _ ≤ Real.pi * ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left ht_inv Real.pi_pos.le
    have hsum_nat : ∀ m : ℕ, m ^ 2 ≤ 2 * ∑ n ∈ Finset.range m, (n + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add]; ring_nf at ih ⊢; omega
    have hsq_le : ((k + 1 : ℕ) : ℝ) ^ 2 * b (k + 1) ≤
        2 * ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n := by
      have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat (k + 1)
      have h2 : (∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ)) * b (k + 1) ≤
          ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
          (hb_anti (Finset.mem_range.mp hn).le) (by positivity)
      calc ((k + 1 : ℕ) : ℝ) ^ 2 * b (k + 1)
          ≤ (2 * ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ)) * b (k + 1) :=
            mul_le_mul_of_nonneg_right h1 (hb_nn _)
        _ ≤ 2 * ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n := by linarith
    have htail_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * b (k + 1) + ∑' j : ℕ, b (j + (k + 1)) :=
      add_nonneg (mul_nonneg (by positivity) (hb_nn _)) (tsum_nonneg fun _ ↦ hb_nn _)
    have hmul : (Real.pi / t) * (((k + 1 : ℕ) : ℝ) * b (k + 1) + ∑' j : ℕ, b (j + (k + 1))) ≤
        (Real.pi * ((k + 1 : ℕ) : ℝ)) *
          (((k + 1 : ℕ) : ℝ) * b (k + 1) + ∑' j : ℕ, b (j + (k + 1))) :=
      mul_le_mul_of_nonneg_right hpi_le htail_nn
    have hts_eq : ∑' j : ℕ, b (j + (k + 1)) = ∑' j : ℕ, b (j + k + 1) :=
      tsum_congr fun j ↦ by rw [add_assoc]
    have hle : ‖deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        (1 + 2 * Real.pi) * (∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n +
          ((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, b (j + k + 1)) := by
      have hA_nn : 0 ≤ ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n :=
        Finset.sum_nonneg fun n _ ↦ hc_nn n
      have hB_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, b (j + k + 1) :=
        mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ hb_nn _)
      rw [hts_eq] at hnorm hmul
      calc ‖deriv (powerSeriesFun a) ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖
          ≤ ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n +
              Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 * b (k + 1)) +
              Real.pi * (((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, b (j + k + 1)) := by
            nlinarith [hnorm, hmul]
        _ ≤ ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n +
              Real.pi * (2 * ∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n) +
              Real.pi * (((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, b (j + k + 1)) := by
            gcongr
        _ ≤ (1 + 2 * Real.pi) * (∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) * b n +
              ((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, b (j + k + 1)) := by
            nlinarith [Real.pi_pos, hA_nn, hB_nn]
    exact (Real.rpow_le_rpow (norm_nonneg _) hle hp0.le).trans
      ((Real.mul_rpow (by positivity) (add_nonneg (Finset.sum_nonneg fun n _ ↦ hc_nn n)
        (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ hb_nn _)))).trans_le
        ((mul_le_mul_of_nonneg_left (add_rpow_le hp0.le
          (Finset.sum_nonneg fun n _ ↦ hc_nn n)
          (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ hb_nn _))) (by positivity)).trans_eq
          (by dsimp only [u]; rw [← mul_assoc, ← Real.mul_rpow (by positivity) zero_le_two,
            mul_comm (1 + 2 * Real.pi) 2])))
  have hint_pi := integral_Ioc_zero_pi_le_of_dyadic hF_cont hF_nn hu₀ hu_nn hu_sum hbd
  let S : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (2 * p - 2) * b n ^ p
  have hb0_le : b 0 ^ p ≤ S := by
    have h0 := hb_wsum.le_tsum 0 fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hb_nn _) _)
    calc b 0 ^ p = ((0 + 1 : ℕ) : ℝ) ^ (2 * p - 2) * b 0 ^ p := by simp
      _ ≤ S := h0
  have htail0_le : (∑' j : ℕ, b (j + 1)) ^ p ≤ hardyTailConst p ^ p * S := by
    have h0 := htail_hardy.1.le_tsum 0 fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (tsum_nonneg fun _ ↦ hb_nn _) _)
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, one_mul, add_zero] at h0
    exact h0.trans htail_hardy.2
  have hu₀_le : u₀ ≤ (2 * (1 + 2 * Real.pi)) ^ p * (1 + hardyTailConst p ^ p) * S := by
    dsimp only [u₀]
    calc (2 * (1 + 2 * Real.pi)) ^ p * (b 0 ^ p + (∑' j : ℕ, b (j + 1)) ^ p)
        ≤ (2 * (1 + 2 * Real.pi)) ^ p * (S + hardyTailConst p ^ p * S) :=
          mul_le_mul_of_nonneg_left (add_le_add hb0_le htail0_le) (by positivity)
      _ = _ := by ring
  have hu_tsum_le : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k ≤
      (2 * (1 + 2 * Real.pi)) ^ p * (((2 * p) ^ p + hardyTailConst p ^ p) * S) := by
    have hhead_tsum_eq :
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (((n + 1 : ℕ) : ℝ) * b n) ^ p = S :=
      tsum_congr fun n ↦ by
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [Real.mul_rpow hn1.le (hb_nn n), ← mul_assoc, ← Real.rpow_add hn1]; congr 2; ring
    have hhead_bd := hhead_hardy.2.trans_eq (by rw [hhead_tsum_eq])
    simp_rw [hu_split, tsum_mul_left, Summable.tsum_add hhead_hardy.1 htail_hardy.1]
    exact mul_le_mul_of_nonneg_left ((add_le_add hhead_bd htail_hardy.2).trans_eq (by ring))
      (by positivity)
  have hreal_ps : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) * a (n + 1) : ℝ) : ℂ) * z ^ n)
        (deriv (powerSeriesFun a) z) := fun z hz ↦
    (hasSum_deriv_powerSeriesFun ha_nn ha_anti hz).congr_fun fun n ↦ by push_cast; ring
  rw [radialMean_eq_pi_inv_integral hp0 hreal_ps hd_diff.continuousOn hr0 hr1]
  calc Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi, F t
      ≤ Real.pi⁻¹ * (Real.pi * u₀ + 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k) :=
        mul_le_mul_of_nonneg_left hint_pi (inv_pos.mpr Real.pi_pos).le
    _ = u₀ + 2 * Real.pi⁻¹ * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]; ring
    _ ≤ (2 * (1 + 2 * Real.pi)) ^ p * (1 + hardyTailConst p ^ p) * S +
          2 * Real.pi⁻¹ * ((2 * (1 + 2 * Real.pi)) ^ p *
            (((2 * p) ^ p + hardyTailConst p ^ p) * S)) :=
        add_le_add hu₀_le (mul_le_mul_of_nonneg_left hu_tsum_le (by positivity))
    _ = _ := by dsimp only [S, b]; ring

/-- **Remark 6.1(2)**: explicit-exponent monotone Taylor coefficient characterization for
`DiskWeightedDirichletSpace p α` ($1 < p < \infty$, $-1 < \alpha$), with exponent
$G = 2p - 3 - \alpha$. -/
theorem mem_diskWeightedDirichlet_iff_summable_of_antitone (p α : ℝ) (hp : 1 < p) (hα : -1 < α)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) :
    (∃ g : DiskWeightedDirichletSpace p α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (g z)) ↔
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (2 * p - 3 - α) * a (n + 1) ^ p) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact (-1 < α) := ⟨hα⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ha_sum ↦ ?_⟩
  · have hfg : ∀ z ∈ ball (0 : ℂ) 1, g z = powerSeriesFun a z := fun z hz ↦
      (hg z hz).unique (hasSum_powerSeriesFun ha_nn ha_anti hz)
    have hd_eq : ∀ z ∈ ball (0 : ℂ) 1,
        g.derivBergman z = deriv (powerSeriesFun a) z := fun z hz ↦ by
      rw [g.derivBergman_apply_of_mem hz]
      exact Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hfg)
    refine (summable_rpow_of_radialWeight_lower (G := 2 * p - 2) hp0 hα 0
      (fun n ↦ ha_nn (n + 1)) (g := g.derivBergman) (M := ‖g.derivBergman‖ ^ p)
      (C₀ := (2 * Real.pi) * (p / (p - 1)) ^ p * ((6 * Real.pi) ^ p * (4 / Real.pi)))
      (by positivity) g.derivBergman.integrable_norm_rpow
      g.derivBergman.norm_rpow_eq_integral.symm.le fun hr0 hr1 K ↦ ?_).congr
      fun n ↦ by congr 2; ring
    rw [circleAverage_norm_rpow_eq_radialMean_of_eqOn hr0.le hr1 hd_eq]
    simpa only [Nat.add_zero] using
      deriv_powerSeriesFun_radialMean_lower hp ha_nn ha_anti hr0.le hr1 K
  · let f := powerSeriesFun a
    have hf_diff := (differentiableOn_powerSeriesFun ha_nn ha_anti).1
    have hd_diff := hf_diff.deriv isOpen_ball
    have hd_memLp := memLp_weightedDiskAreaMeasure_of_radialMean_upper (G := 2 * p - 2)
      hp hα 0 (fun n ↦ ha_nn (n + 1)) (ha_sum.congr fun n ↦ by congr 2; ring) hd_diff
      (C₀ := (2 * (1 + 2 * Real.pi)) ^ p *
        ((1 + hardyTailConst p ^ p) + 2 * Real.pi⁻¹ * ((2 * p) ^ p + hardyTailConst p ^ p)))
      (c₀ := 0) (by have := hardyTailConst_pos hp; positivity) le_rfl
      (fun {r} hr0 hr1 ↦ by
        simpa only [Nat.add_zero] using summable_rpow_mul_antitone_mul_pow hp0 (2 * p - 2)
          (fun n ↦ ha_nn (n + 1)) (fun _ _ hmn ↦ ha_anti (Nat.add_le_add_right hmn 1)) hr0.le hr1)
      (fun {r} hr0 hr1 ↦
        (deriv_powerSeriesFun_radialMean_upper hp ha_nn ha_anti hr0.le hr1).trans_eq (by simp))
    let g : DiskWeightedDirichletSpace p α :=
      { toFun := (ball (0 : ℂ) 1).indicator f
        differentiableOn' := hf_diff.congr fun _ hz ↦ indicator_of_mem hz _
        memLp_deriv' := hd_memLp.ae_eq <| (ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦
          (Filter.EventuallyEq.deriv_eq
            (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
              indicator_of_mem hw _)).symm
        eq_zero_of_notMem' := fun _ hz ↦ indicator_of_notMem hz _ }
    refine ⟨g, fun z hz ↦ ?_⟩
    change HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) ((ball (0 : ℂ) 1).indicator f z)
    rw [indicator_of_mem hz]
    exact hasSum_powerSeriesFun ha_nn ha_anti hz

/-- **Remark 6.1(2)**: Property $(\star)$ (`HasMonotoneTaylorProperty`) on
`DiskWeightedDirichletSpace p α` for all $1 < p < \infty$ and $p - 2 < \alpha \le p - 1$, with
exponent $G = 2p - 3 - \alpha$. -/
theorem hasMonotoneTaylorProperty_diskWeightedDirichlet (p α : ℝ) (hp : 1 < p)
    (hα₁ : p - 2 < α) (hα₂ : α ≤ p - 1) :
    have : Fact (1 ≤ p) := ⟨hp.le⟩
    HasMonotoneTaylorProperty (DiskWeightedDirichletSpace p α) p := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact (-1 < α) := ⟨by linarith⟩
  exact ⟨⟨2 * p - 3 - α, by linarith, fun _ ha_nn ha_anti ↦
    mem_diskWeightedDirichlet_iff_summable_of_antitone p α hp (by linarith) ha_nn ha_anti⟩⟩

/-- Corollary of Proposition 6.2 for `DiskWeightedDirichletSpace p α`
($1 < p < \infty$, $p - 2 < \alpha \le p - 1$). -/
theorem one_le_of_isBoundedDiskHilbertTypeOp_diskWeightedDirichlet (p α : ℝ) (hp : 1 < p)
    (hα₁ : p - 2 < α) (hα₂ : α ≤ p - 1) {lam : ℝ} (hlam : 0 < lam)
    (hbdd : have : Fact (1 ≤ p) := ⟨hp.le⟩
      IsBoundedDiskHilbertTypeOp (DiskWeightedDirichletSpace p α) lam) : 1 ≤ lam := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact (-1 < α) := ⟨by linarith⟩
  have : HasMonotoneTaylorProperty (DiskWeightedDirichletSpace p α) p :=
    hasMonotoneTaylorProperty_diskWeightedDirichlet p α hp hα₁ hα₂
  exact one_le_of_isBoundedDiskHilbertTypeOp (zero_lt_one.trans hp) hlam hbdd

end Papers.arxiv_2205_05210
