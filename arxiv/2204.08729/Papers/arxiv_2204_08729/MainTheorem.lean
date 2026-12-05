module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08729.PhaseMismatch

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2204_08729.Errata

/-!
# Section 3: Main Stability Theorems for First-Order Complex DDEs

Formalization of Section 3 (Theorem 8 in sharp repaired form and Corollary 9) from Kapica and
Zawiski, *Conditions for asymptotic stability of first order scalar differential-difference
equation with complex coefficients*, `arXiv:2204.08729v2` (2022-10-24).

## Main declarations

* Sharp repaired Theorem 8 (`theorem1_repaired`, `theorem1_lt`), using the monotone phase-mismatch
  analysis from `Papers.arxiv-2204.08729.PhaseMismatch`.
* Corollary 9 (`corollary6_part1`, `corollary6_part1_unconditional`, `corollary6_part2`,
  `corollary6_part2_unconditional`), characterizing asymptotic stability (`s ∈ cMinus` for all
  characteristic roots) in both real-`a` and complex-`λ` forms.

## Source correspondence

* `Kapica_Zawiski_roots_2022.10.24_arxiv.tex` (`arXiv:2204.08729`):
  - `\label{thm:stability_of_complex_polynomial}` (L309-315): `theorem1_repaired`, `theorem1_lt`.
  - `\label{cor:stability_of_complex_polynomial}` (L608-625): `corollary6_part1`,
    `corollary6_part1_unconditional`, `corollary6_part2`, `corollary6_part2_unconditional`.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2204_08729

private theorem sq_mul_exp_neg (r x τ : ℝ) :
    (r * Real.exp (-x * τ)) ^ 2 = r ^ 2 * Real.exp (-2 * x * τ) := by
  rw [mul_pow, ← Real.exp_nat_mul]
  have h2 : (2 : ℕ) * (-x * τ) = -2 * x * τ := by push_cast; ring
  rw [h2]

private theorem isCharRoot_neg_real_zero (a τ : ℝ) : isCharRoot a (-a : ℂ) τ 0 := by
  simp [isCharRoot_iff, charFun_apply]

private theorem arg_pos_of_im_pos {η : ℂ} (him : 0 < η.im) : 0 < η.arg :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
    (fun h0 ↦ absurd (Complex.arg_eq_zero_iff.mp h0.symm).2 him.ne')

private theorem re_add_a_nonpos_of_mem_closure {τ a : ℝ} {η : ℂ} (hτ : 0 < τ) (hat : a < 1 / τ)
    (hη : η ∈ closure (stabilityRegion τ a)) : η.re + a ≤ 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [stabilityRegion_of_neg ha, mem_closure_lambdaNeg_iff hτ ha] at hη
    rcases hη with hle | ⟨_, hre, _⟩
    · have : η.re ≤ ‖η‖ := Complex.re_le_norm η
      rw [abs_of_neg ha] at hle
      linarith
    · exact hre
  · rw [stabilityRegion_zero, mem_closure_lambdaZero_iff hτ] at hη
    rcases hη with rfl | ⟨_, hre, _⟩ <;> simp_all
  · rw [stabilityRegion_of_pos_of_lt ha hat, mem_closure_lambdaPos_iff hτ ha hat] at hη
    exact hη.1

private theorem sₘ_lt_sPiPos {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hat : a < 1 / τ) :
    Real.sqrt (a / τ - a ^ 2) < sPiPos τ a := by
  obtain ⟨hsPi_pos, hsPi_eq⟩ := sPiPos_spec hτ ha hat
  obtain ⟨hanti, _⟩ := argFunNeg_strictAnti_strictMono_of_pos hτ ha hat
  have h0 : argFunNeg τ a 0 = 0 := by simp [argFunNeg_apply]
  by_contra hle
  push Not at hle
  have hneg := hanti ⟨le_rfl, Real.sqrt_nonneg _⟩ ⟨hsPi_pos.le, hle⟩ hsPi_pos
  linarith

private theorem pi_lt_deltaGammaPosPos_of_gt {τ a w : ℝ} (hτ : 0 < τ) (ha : 0 < a)
    (hat : a < 1 / τ) (hw : etaPiNormPos τ a < w) :
    Real.pi < deltaGammaPosPos τ a w := by
  obtain ⟨hsPi_pos, hsPi_eq⟩ := sPiPos_spec hτ ha hat
  obtain ⟨_, hmono⟩ := argFunNeg_strictAnti_strictMono_of_pos hτ ha hat
  have hsₘ_lt_sPi := sₘ_lt_sPiPos hτ ha hat
  have hpi_def : etaPiNormPos τ a = Real.sqrt (sPiPos τ a ^ 2 + a ^ 2) := by
    rw [etaPiNormPos_def]; split_ifs; rfl
  have hs_gt : sPiPos τ a < Real.sqrt (w ^ 2 - a ^ 2) := by
    have hpi_pos : 0 < etaPiNormPos τ a := lt_trans ha (etaPiNormPos_spec hτ ha hat).1
    have hsq_gt : etaPiNormPos τ a ^ 2 < w ^ 2 := sq_lt_sq' (by linarith) hw
    rw [hpi_def, Real.sq_sqrt (by positivity)] at hsq_gt
    rw [← Real.sqrt_sq hsPi_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hpos : 0 < argFunNeg τ a (Real.sqrt (w ^ 2 - a ^ 2)) := by
    rw [← hsPi_eq]
    exact hmono hsₘ_lt_sPi.le (hsₘ_lt_sPi.le.trans hs_gt.le) hs_gt
  rw [deltaGammaPosPos_apply]
  linarith

private theorem pi_lt_deltaGammaPosPos_of_le_inv {τ a w : ℝ} (hτ : 0 < τ) (hat : 1 / τ ≤ a)
    (hw : a < w) : Real.pi < deltaGammaPosPos τ a w := by
  have ha : 0 < a := lt_of_lt_of_le (one_div_pos.mpr hτ) hat
  have hmono : StrictMonoOn (argFunNeg τ a) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_argFunNeg τ a).continuousOn
    intro s hs
    rw [interior_Ici] at hs
    rw [(hasDerivAt_argFunNeg ha.ne' s).deriv]
    have haτ : 1 ≤ a * τ := (div_le_iff₀ hτ).mp hat
    have hden : 0 < a ^ 2 + s ^ 2 := by positivity
    have hs_pos : 0 < s := hs
    rw [sub_pos, div_lt_iff₀ hden]
    calc
      a ≤ a * (a * τ) := le_mul_of_one_le_right ha.le haτ
      _ = τ * a ^ 2 := by ring
      _ < τ * (a ^ 2 + s ^ 2) := by nlinarith [sq_pos_of_pos hs_pos]
  have h0 : argFunNeg τ a 0 = 0 := by simp [argFunNeg_apply]
  have hs_pos : 0 < Real.sqrt (w ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hpos : 0 < argFunNeg τ a (Real.sqrt (w ^ 2 - a ^ 2)) := by
    rw [← h0]; exact hmono le_rfl hs_pos.le hs_pos
  rw [deltaGammaPosPos_apply]
  linarith

private theorem deltaGammaPosNeg_pos_of_lt {τ a w : ℝ} (hτ : 0 < τ) (ha : a < 0) (hw : |a| < w) :
    0 < deltaGammaPosNeg τ a w := by
  have hsub : 0 < w ^ 2 - a ^ 2 := by
    have : |a| ^ 2 < w ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a]) hw
    simpa [sq_abs] using this
  have hs : 0 < Real.sqrt (w ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hsub
  have h0 : argFunNeg τ a 0 = 0 := by simp [argFunNeg_apply]
  rw [deltaGammaPosNeg_apply, ← h0]
  exact strictMono_argFunNeg_of_neg hτ ha hs

private theorem arg_eq_arctan_div {η : ℂ} (hre : 0 < η.re) (him : 0 < η.im) :
    η.arg = Real.arctan (η.im / η.re) := by
  have hη : η ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have harg_lt : η.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2
  have htan : Real.tan η.arg = η.im / η.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hη]
    field_simp [norm_ne_zero_iff.mpr hη]
  rw [← htan, Real.arctan_tan
    (by linarith [Real.pi_pos, Complex.arg_nonneg_iff.mpr him.le]) harg_lt]

private theorem arg_eq_pi_sub_arctan_div {η : ℂ} (hre : η.re < 0) (him : 0 < η.im) :
    η.arg = Real.pi - Real.arctan (η.im / (-η.re)) := by
  have hη : η ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have harg_gt : Real.pi / 2 < η.arg := by
    have h1 : Real.pi / 2 < |η.arg| := by
      by_contra! hle
      exact absurd (Complex.abs_arg_le_pi_div_two_iff.mp hle) (not_le.mpr hre)
    rwa [abs_of_nonneg (Complex.arg_nonneg_iff.mpr him.le)] at h1
  have harg_lt : η.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  have htan : Real.tan (Real.pi - η.arg) = η.im / (-η.re) := by
    rw [Real.tan_pi_sub, Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hη]
    field_simp [norm_ne_zero_iff.mpr hη, hre.ne]
  have hbeta : Real.pi - η.arg = Real.arctan (η.im / (-η.re)) := by
    rw [← htan, Real.arctan_tan (by linarith) (by linarith [Real.pi_pos])]
  linarith

private theorem thetaPlus_lt_arg_of_closure {τ a : ℝ} {η : ℂ} (hτ : 0 < τ) (hat : a < 1 / τ)
    (hη : η ≠ 0) (hηim : 0 ≤ η.im) (hcl : η ∈ closure (stabilityRegion τ a))
    (hgt_ball : a < 0 → |a| < ‖η‖) {x : ℝ} (hx : 0 < x)
    (hrad : 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2) :
    thetaPlus τ a ‖η‖ x < η.arg := by
  have hre_le : η.re + a ≤ 0 := re_add_a_nonpos_of_mem_closure hτ hat hcl
  have hrad_Ioc : ∀ t ∈ Ioc 0 x, 0 < ‖η‖ ^ 2 * Real.exp (-2 * t * τ) - (t - a) ^ 2 := by
    intro t ht
    rcases le_or_gt a t with hat_le | hta_lt
    · have hexp : Real.exp (-2 * x * τ) ≤ Real.exp (-2 * t * τ) := by
        rw [Real.exp_le_exp]; nlinarith [ht.2]
      have hsq : (t - a) ^ 2 ≤ (x - a) ^ 2 := by nlinarith [ht.2]
      have hmul : ‖η‖ ^ 2 * Real.exp (-2 * x * τ) ≤ ‖η‖ ^ 2 * Real.exp (-2 * t * τ) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_lt ht.1.le hta_lt
      have hnorm_ge : a ≤ ‖η‖ := by
        have : a ≤ |η.re| := by rw [abs_of_neg (by linarith)]; linarith
        exact this.trans (Complex.abs_re_le_norm η)
      exact radicand_pos_on_Ioc_zero_a hτ ha_pos hat.le hnorm_ge ⟨ht.1, hta_lt.le⟩
  have harg_abs : |η.arg| = η.arg := abs_of_nonneg (Complex.arg_nonneg_iff.mpr hηim)
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hnorm_gt : |a| < ‖η‖ := hgt_ball ha
    have hrad0 : 0 < ‖η‖ ^ 2 * Real.exp (-2 * 0 * τ) - (0 - a) ^ 2 := by
      have : |a| ^ 2 < ‖η‖ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a]) hnorm_gt
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, zero_sub, neg_sq]
      simpa [sq_abs] using sub_pos.mpr this
    have hrad_Icc : ∀ t ∈ Icc 0 x, 0 < ‖η‖ ^ 2 * Real.exp (-2 * t * τ) - (t - a) ^ 2 := fun t ht ↦
      (eq_or_lt_of_le ht.1).elim (fun h0 ↦ h0 ▸ hrad0) (fun ht0 ↦ hrad_Ioc t ⟨ht0, ht.2⟩)
    have hlt0 : thetaPlus τ a ‖η‖ x < thetaPlus τ a ‖η‖ 0 :=
      strictAntiOn_thetaPlus (convex_Icc 0 x) hrad_Icc ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
    rw [thetaPlus_zero_of_neg ha hnorm_gt] at hlt0
    rw [stabilityRegion_of_neg ha, mem_closure_lambdaNeg_iff hτ ha] at hcl
    rcases hcl with hle | ⟨_, _, _, hdelta⟩ <;> linarith [harg_abs]
  · have hnorm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have hrad0 : 0 < ‖η‖ ^ 2 * Real.exp (-2 * 0 * τ) - (0 - 0) ^ 2 := by
      simp [sq_pos_of_pos hnorm_pos]
    have hrad_Icc : ∀ t ∈ Icc 0 x, 0 < ‖η‖ ^ 2 * Real.exp (-2 * t * τ) - (t - 0) ^ 2 := fun t ht ↦
      (eq_or_lt_of_le ht.1).elim (fun h0 ↦ h0 ▸ hrad0) (fun ht0 ↦ hrad_Ioc t ⟨ht0, ht.2⟩)
    have hlt0 : thetaPlus τ 0 ‖η‖ x < thetaPlus τ 0 ‖η‖ 0 :=
      strictAntiOn_thetaPlus (convex_Icc 0 x) hrad_Icc ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
    rw [thetaPlus_zero_of_zero hnorm_pos] at hlt0
    rw [stabilityRegion_zero, mem_closure_lambdaZero_iff hτ] at hcl
    rcases hcl with rfl | ⟨_, _, _, hdelta⟩
    · exact absurd rfl hη
    · linarith [harg_abs]
  · have hnorm_ge : a ≤ ‖η‖ := by
      have : a ≤ |η.re| := by rw [abs_of_neg (by linarith)]; linarith
      exact this.trans (Complex.abs_re_le_norm η)
    rcases eq_or_lt_of_le hnorm_ge with hnorm_eq | hnorm_gt
    · have hre_eq : η.re = -a := by
        have : -η.re ≤ ‖η‖ := (neg_le_abs η.re).trans (Complex.abs_re_le_norm η)
        linarith
      have him_eq : η.im = 0 := by
        have hns := Complex.normSq_apply η
        rw [← Complex.sq_norm, ← hnorm_eq, hre_eq] at hns
        nlinarith [sq_nonneg η.im]
      have harg_pi : η.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨by linarith, him_eq⟩
      have hanti : StrictAntiOn (thetaPlus τ a ‖η‖) (Ioc 0 x) :=
        strictAntiOn_thetaPlus (convex_Ioc 0 x) hrad_Ioc
      have hx2 : thetaPlus τ a ‖η‖ x < thetaPlus τ a ‖η‖ (x / 2) :=
        hanti ⟨half_pos hx, half_le_self hx.le⟩ ⟨hx, le_rfl⟩ (half_lt_self hx)
      have htend : Tendsto (thetaPlus τ a ‖η‖) (𝓝[>] 0) (𝓝 Real.pi) := by
        refine tendsto_thetaPlus_nhdsGT_pi ha (by simp [hnorm_eq]) ?_
        filter_upwards [Ioc_mem_nhdsGT hx] with t ht
        exact hrad_Ioc t ht
      have hle_pi : thetaPlus τ a ‖η‖ (x / 2) ≤ Real.pi := by
        refine ge_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with t ht
        exact (hanti ⟨ht.1, ht.2.le.trans (half_le_self hx.le)⟩
          ⟨half_pos hx, half_le_self hx.le⟩ ht.2).le
      linarith [harg_pi]
    · have hrad0 : 0 < ‖η‖ ^ 2 * Real.exp (-2 * 0 * τ) - (0 - a) ^ 2 := by simp; nlinarith
      have hrad_Icc : ∀ t ∈ Icc 0 x, 0 < ‖η‖ ^ 2 * Real.exp (-2 * t * τ) - (t - a) ^ 2 :=
        fun t ht ↦ (eq_or_lt_of_le ht.1).elim (fun h0 ↦ h0 ▸ hrad0)
          (fun ht0 ↦ hrad_Ioc t ⟨ht0, ht.2⟩)
      have hlt0 : thetaPlus τ a ‖η‖ x < thetaPlus τ a ‖η‖ 0 :=
        strictAntiOn_thetaPlus (convex_Icc 0 x) hrad_Icc ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
      rw [thetaPlus_zero_of_pos ha hnorm_gt] at hlt0
      rw [stabilityRegion_of_pos_of_lt ha hat, mem_closure_lambdaPos_iff hτ ha hat] at hcl
      linarith [hcl.2.2, harg_abs]

private theorem theorem1_suff_nonneg_im {τ a : ℝ} {η : ℂ} (hτ : 0 < τ) (hηim : 0 ≤ η.im)
    (hrhs : (a < 1 / τ ∧ η ∈ closure (stabilityRegion τ a)) ∨
      (a = 1 / τ ∧ η = -(1 / τ : ℂ)))
    {s : ℂ} (hs : isCharRoot a η τ s) : s ∈ cPlusᶜ := by
  rcases hrhs with ⟨hat, hcl⟩ | ⟨rfl, rfl⟩
  · by_cases hη0 : η = 0
    · subst hη0
      have hs_eq : s = (a : ℂ) := by
        rw [isCharRoot_iff, charFun_apply, zero_mul, sub_zero, sub_eq_zero] at hs; exact hs
      have ha_le : a ≤ 0 := by simpa using re_add_a_nonpos_of_mem_closure hτ hat hcl
      rw [mem_compl_cPlus_iff, hs_eq, Complex.ofReal_re]
      exact ha_le
    have hre_le : η.re + a ≤ 0 := re_add_a_nonpos_of_mem_closure hτ hat hcl
    by_cases hball : a < 0 ∧ ‖η‖ ≤ |a|
    · rw [mem_compl_cPlus_iff]
      by_contra! hs_pos
      have hs_eq : s - (a : ℂ) = η * Complex.exp (-s * (τ : ℂ)) := by
        rw [isCharRoot_iff, charFun_apply, sub_eq_zero] at hs; exact hs
      have h1 : |a| < ‖s - (a : ℂ)‖ := by
        have hre_diff : |a| < s.re - a := by rw [abs_of_neg hball.1]; linarith
        exact lt_of_lt_of_le hre_diff (by simpa using Complex.re_le_norm (s - (a : ℂ)))
      have h2 : ‖η * Complex.exp (-s * (τ : ℂ))‖ ≤ |a| := by
        rw [norm_mul, Complex.norm_exp]
        have hexp_le : Real.exp ((-s * (τ : ℂ)).re) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : (-s * (τ : ℂ)).re = -s.re * τ := by simp
          rw [this]; nlinarith
        calc
          ‖η‖ * Real.exp ((-s * (τ : ℂ)).re) ≤ |a| * 1 :=
            mul_le_mul hball.2 hexp_le (Real.exp_pos _).le (abs_nonneg a)
          _ = |a| := mul_one _
      rw [hs_eq] at h1
      linarith
    rw [mem_compl_cPlus_iff]
    by_contra! hx_pos
    set x := s.re
    by_cases hsim : s.im = 0
    · have hs_real : s = (x : ℂ) := Complex.ext rfl (by simpa using hsim)
      have hexp_eq : Complex.exp (-(x : ℂ) * (τ : ℂ)) = ((Real.exp (-x * τ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hs_real, isCharRoot_iff, charFun_apply, sub_eq_zero, hexp_eq] at hs
      have hre_eq : x - a = η.re * Real.exp (-x * τ) := by
        have h := congrArg Complex.re hs
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          mul_zero, sub_zero] at h
        exact h
      have him_eq : 0 = η.im * Real.exp (-x * τ) := by
        have h := congrArg Complex.im hs
        simp only [Complex.sub_im, Complex.ofReal_im, sub_self, Complex.mul_im,
          Complex.ofReal_re, mul_zero, zero_add] at h
        exact h
      have hηim0 : η.im = 0 := (mul_eq_zero.mp him_eq.symm).resolve_right (Real.exp_ne_zero _)
      rcases le_or_gt a 0 with ha_nonpos | ha_pos
      · have hηre_neg : η.re < 0 := by
          rcases eq_or_lt_of_le ha_nonpos with rfl | ha_neg
          · have hne : η.re ≠ 0 := fun h0 ↦ hη0 (Complex.ext h0 hηim0)
            exact lt_of_le_of_ne (by linarith) hne
          · have hgt : |a| < ‖η‖ := not_le.mp fun hle ↦ hball ⟨ha_neg, hle⟩
            have hnorm_eq : ‖η‖ = |η.re| := by
              rw [Complex.norm_def, Complex.normSq_apply, hηim0, mul_zero, add_zero, ← sq,
                Real.sqrt_sq_eq_abs]
            rw [hnorm_eq, abs_of_neg ha_neg] at hgt
            rcases le_or_gt 0 η.re with hnn | hneg
            · rw [abs_of_nonneg hnn] at hgt; linarith
            · exact hneg
        have : η.re * Real.exp (-x * τ) < 0 := mul_neg_of_neg_of_pos hηre_neg (Real.exp_pos _)
        linarith
      · have hexp_gt : 1 - x * τ < Real.exp (-x * τ) := by
          have hne : -x * τ ≠ 0 := by
            rw [neg_mul]; exact neg_ne_zero.mpr (mul_ne_zero hx_pos.ne' hτ.ne')
          linarith [Real.add_one_lt_exp hne]
        have haτ : a * τ < 1 := (lt_div_iff₀ hτ).mp hat
        have h1 : x - a ≤ (-a) * Real.exp (-x * τ) := by
          rw [hre_eq]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        have h2 : a * (1 - x * τ) < a * Real.exp (-x * τ) :=
          mul_lt_mul_of_pos_left hexp_gt ha_pos
        nlinarith
    · have hex_root :
          ∃ s' η' : ℂ, 0 < s'.im ∧ s'.re = x ∧ ‖η'‖ = ‖η‖ ∧ isCharRoot a η' τ s' ∧
            (η' = η ∨ η' = starRingEnd ℂ η) := by
        rcases lt_or_gt_of_ne hsim with him_neg | him_pos
        · refine ⟨starRingEnd ℂ s, starRingEnd ℂ η,
            by rw [Complex.conj_im]; exact neg_pos.mpr him_neg,
            by simp [x], Complex.norm_conj η, ?_, Or.inr rfl⟩
          have := (isCharRoot_conj_iff (a : ℂ) η τ s).mpr hs
          rwa [Complex.conj_ofReal] at this
        · exact ⟨s, η, him_pos, rfl, rfl, hs, Or.inl rfl⟩
      obtain ⟨s', η', hs'_im, hs'_re, hnorm_eq, hs'_root, hη'_cases⟩ := hex_root
      have hη'0 : η' ≠ 0 := fun h0 ↦ hη0 (norm_eq_zero.mp (by rw [← hnorm_eq, h0, norm_zero]))
      obtain ⟨hrad', _, k, hk⟩ := thetaPlus_eq_of_isCharRoot hη'0 hs'_im hs'_root
      rw [hs'_re, hnorm_eq] at hrad' hk
      have hθ_pos : 0 < thetaPlus τ a ‖η‖ x := thetaPlus_pos hτ.le hrad'
      have hθ_lt : thetaPlus τ a ‖η‖ x < η.arg :=
        thetaPlus_lt_arg_of_closure hτ hat hη0 hηim hcl
          (fun ha ↦ not_le.mp fun hle ↦ hball ⟨ha, hle⟩) hx_pos hrad'
      have harg_le : η.arg ≤ Real.pi := Complex.arg_le_pi η
      rcases hη'_cases with rfl | rfl
      · rcases le_or_gt 0 k with hk0 | hk0
        · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk0
          have : 0 ≤ 2 * (k : ℝ) * Real.pi := by positivity
          linarith
        · have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
          have : 2 * (k : ℝ) * Real.pi ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
          linarith
      · rcases eq_or_lt_of_le hηim with hηim0 | hηim_pos
        · have harg_pi : η.arg = Real.pi := by
            by_cases hre_neg : η.re < 0
            · exact Complex.arg_eq_pi_iff.mpr ⟨hre_neg, hηim0.symm⟩
            · push Not at hre_neg
              have harg0 : η.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre_neg, hηim0.symm⟩
              linarith
          have hconj : starRingEnd ℂ η = η := Complex.conj_eq_iff_im.mpr hηim0.symm
          rw [hconj, harg_pi] at hk
          rcases le_or_gt 0 k with hk0 | hk0
          · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk0
            have : 0 ≤ 2 * (k : ℝ) * Real.pi := by positivity
            linarith [harg_pi]
          · have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
            have : 2 * (k : ℝ) * Real.pi ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
            linarith [harg_pi]
        · have harg_lt_pi : η.arg < Real.pi := (Complex.arg_lt_pi_iff).mpr (Or.inr hηim_pos.ne')
          have hconj_arg : (starRingEnd ℂ η).arg = -η.arg := by
            rw [Complex.arg_conj]
            simp [harg_lt_pi.ne]
          rw [hconj_arg] at hk
          have hsum_pos : 0 < thetaPlus τ a ‖η‖ x + η.arg := by linarith
          have hsum_lt : thetaPlus τ a ‖η‖ x + η.arg < 2 * Real.pi := by linarith
          rcases le_or_gt k 0 with hk0 | hk1
          · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
            have : 2 * (k : ℝ) * Real.pi ≤ 0 := by nlinarith [Real.pi_pos]
            linarith
          · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            have : 2 * Real.pi ≤ 2 * (k : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
            linarith
  · have hs' : isCharRoot (1 / (τ : ℂ)) (-(1 / τ : ℂ)) τ s := by
      simpa [Complex.ofReal_div, Complex.ofReal_one] using hs
    exact critical_eq_has_no_pos_root hτ hs'

private theorem exists_root_of_thetaPlus_Ico {τ a : ℝ} {η : ℂ} (hη : η ≠ 0)
    {x₀ xR : ℝ} (hx₀ : 0 ≤ x₀) (hx₀R : x₀ < xR) (haR : a < xR)
    (hxR : xR - a = ‖η‖ * Real.exp (-xR * τ))
    (hpos : ∀ x ∈ Ico x₀ xR, 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2)
    (harg_pos : 0 < η.arg) (harg_lt : η.arg < thetaPlus τ a ‖η‖ x₀) :
    ∃ s : ℂ, 0 < s.re ∧ isCharRoot a η τ s := by
  have htend : Tendsto (thetaPlus τ a ‖η‖) (𝓝[<] xR) (𝓝 0) := by
    refine tendsto_thetaPlus_nhdsLT_zero haR hxR ?_
    filter_upwards [Ico_mem_nhdsLT hx₀R] with x hx
    exact hpos x hx
  have hev1 : ∀ᶠ x in 𝓝[<] xR, thetaPlus τ a ‖η‖ x < η.arg :=
    htend.eventually (eventually_lt_nhds harg_pos)
  obtain ⟨x₁, hx₁_lt, hx₁_mem⟩ := (hev1.and (Ioo_mem_nhdsLT hx₀R)).exists
  have hcont : ContinuousOn (fun x ↦ -thetaPlus τ a ‖η‖ x) (Icc x₀ x₁) :=
    (continuousOn_thetaPlus (S := Icc x₀ x₁) fun x hx ↦
      hpos x ⟨hx.1, hx.2.trans_lt hx₁_mem.2⟩).neg
  have hIVT : (-η.arg) ∈ (fun x ↦ -thetaPlus τ a ‖η‖ x) '' Icc x₀ x₁ :=
    intermediate_value_Icc hx₁_mem.1.le hcont ⟨by linarith, by linarith⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := hIVT
  have hθ_eq : thetaPlus τ a ‖η‖ x = η.arg := by linarith
  have hx_gt : x₀ < x := (eq_or_lt_of_le hx_mem.1).elim
    (fun heq ↦ absurd (by rwa [heq, hθ_eq] at harg_lt) (lt_irrefl _)) id
  have hx_rad : 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2 :=
    hpos x ⟨hx_mem.1, hx_mem.2.trans_lt hx₁_mem.2⟩
  refine ⟨(x : ℂ) + Complex.I * (yAmp τ a ‖η‖ x : ℂ), ?_,
    isCharRoot_of_thetaPlus_eq hη hx_rad hθ_eq⟩
  simpa using lt_of_le_of_lt hx₀ hx_gt

private theorem exists_root_of_thetaPlus_Ioo {τ a : ℝ} {η : ℂ} (hη : η ≠ 0)
    {xL xR : ℝ} (hxL_nonneg : 0 ≤ xL) (hxLR : xL < xR) (hxLa : xL < a) (haR : a < xR)
    (hxL : a - xL = ‖η‖ * Real.exp (-xL * τ)) (hxR : xR - a = ‖η‖ * Real.exp (-xR * τ))
    (hpos : ∀ x ∈ Ioo xL xR, 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2)
    (harg_pos : 0 < η.arg) (harg_lt : η.arg < Real.pi) :
    ∃ s : ℂ, 0 < s.re ∧ isCharRoot a η τ s := by
  have htendL : Tendsto (thetaPlus τ a ‖η‖) (𝓝[>] xL) (𝓝 Real.pi) := by
    refine tendsto_thetaPlus_nhdsGT_pi hxLa hxL ?_
    filter_upwards [Ioo_mem_nhdsGT hxLR] with x hx
    exact hpos x hx
  have hevL : ∀ᶠ x in 𝓝[>] xL, η.arg < thetaPlus τ a ‖η‖ x :=
    htendL.eventually (eventually_gt_nhds harg_lt)
  obtain ⟨x₁, hx₁_gt, hx₁_mem⟩ := (hevL.and (Ioo_mem_nhdsGT hxLR)).exists
  have htendR : Tendsto (thetaPlus τ a ‖η‖) (𝓝[<] xR) (𝓝 0) := by
    refine tendsto_thetaPlus_nhdsLT_zero haR hxR ?_
    filter_upwards [Ioo_mem_nhdsLT hxLR] with x hx
    exact hpos x hx
  have hevR : ∀ᶠ x in 𝓝[<] xR, thetaPlus τ a ‖η‖ x < η.arg :=
    htendR.eventually (eventually_lt_nhds harg_pos)
  obtain ⟨x₂, hx₂_lt, hx₂_mem⟩ := (hevR.and (Ioo_mem_nhdsLT hx₁_mem.2)).exists
  have hcont : ContinuousOn (fun x ↦ -thetaPlus τ a ‖η‖ x) (Icc x₁ x₂) :=
    (continuousOn_thetaPlus (S := Icc x₁ x₂) fun x hx ↦
      hpos x ⟨hx₁_mem.1.trans_le hx.1, hx.2.trans_lt hx₂_mem.2⟩).neg
  have hIVT : (-η.arg) ∈ (fun x ↦ -thetaPlus τ a ‖η‖ x) '' Icc x₁ x₂ :=
    intermediate_value_Icc hx₂_mem.1.le hcont ⟨by linarith, by linarith⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := hIVT
  have hθ_eq : thetaPlus τ a ‖η‖ x = η.arg := by linarith
  have hx_rad : 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2 :=
    hpos x ⟨hx₁_mem.1.trans_le hx_mem.1, hx_mem.2.trans_lt hx₂_mem.2⟩
  refine ⟨(x : ℂ) + Complex.I * (yAmp τ a ‖η‖ x : ℂ), ?_,
    isCharRoot_of_thetaPlus_eq hη hx_rad hθ_eq⟩
  have hx_pos : 0 < x := lt_of_le_of_lt hxL_nonneg (hx₁_mem.1.trans_le hx_mem.1)
  simpa using hx_pos

private theorem exists_root_of_split_Ioo {τ a : ℝ} {η : ℂ} (hη : η ≠ 0)
    {xL xR : ℝ} (hxL_nonneg : 0 ≤ xL) (hxLa : xL < a) (haR : a < xR)
    (hxL : a - xL = ‖η‖ * Real.exp (-xL * τ)) (hxR : xR - a = ‖η‖ * Real.exp (-xR * τ))
    (hradL : ∀ x ∈ Ioo xL a, 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2)
    (hradR : ∀ x ∈ Ico a xR, 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2)
    (harg_pos : 0 < η.arg) (harg_lt : η.arg < Real.pi) :
    ∃ s : ℂ, 0 < s.re ∧ isCharRoot a η τ s := by
  refine exists_root_of_thetaPlus_Ioo hη hxL_nonneg (hxLa.trans haR) hxLa haR hxL hxR
    (fun x hx ↦ (lt_or_ge x a).elim (fun hxa ↦ hradL x ⟨hx.1, hxa⟩)
      (fun hax ↦ hradR x ⟨hax, hx.2⟩))
    harg_pos harg_lt

private theorem real_root_of_leftEndpoint {τ a : ℝ} {η : ℂ} (hpos_real : ¬ (η.im = 0 ∧ 0 < η.re))
    (him0 : η.im = 0) {xL : ℝ} (hxL_pos : 0 < xL) (hxL_eq : a - xL = ‖η‖ * Real.exp (-xL * τ)) :
    ∃ s : ℂ, 0 < s.re ∧ isCharRoot a η τ s := by
  have hre_le : η.re ≤ 0 := by
    by_contra! hre_pos
    exact hpos_real ⟨him0, hre_pos⟩
  have hnorm_eq : ‖η‖ = -η.re := by
    rw [Complex.norm_def, Complex.normSq_apply, him0, mul_zero, add_zero, ← sq,
      Real.sqrt_sq_eq_abs, abs_of_nonpos hre_le]
  have hη_eq : η = (-‖η‖ : ℂ) := Complex.ext (by simp [hnorm_eq]) (by simpa using him0)
  have hexp_eq : Complex.exp (-(xL : ℂ) * (τ : ℂ)) = ((Real.exp (-xL * τ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  refine ⟨(xL : ℂ), by simpa using hxL_pos, ?_⟩
  have hre_sub : xL - a = -‖η‖ * Real.exp (-xL * τ) := by linarith
  rw [isCharRoot_iff, charFun_apply, sub_eq_zero, hη_eq, hexp_eq,
    ← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul, hre_sub]

private theorem arg_lt_thetaPlus_zero_of_neg_pos_re_add_a {τ a : ℝ} {η : ℂ}
    (hτ : 0 < τ) (ha : a < 0) (hre : 0 < η.re + a) (him : 0 < η.im) :
    η.arg < thetaPlus τ a ‖η‖ 0 := by
  have hηre_pos : 0 < η.re := by linarith
  have hnorm_gt : |a| < ‖η‖ := by
    rw [abs_of_neg ha]
    exact lt_of_lt_of_le (by linarith) (Complex.re_le_norm η)
  have harg_eq : η.arg = Real.arctan (η.im / η.re) := arg_eq_arctan_div hηre_pos him
  have hsq : η.im ^ 2 < ‖η‖ ^ 2 - a ^ 2 := by
    have hns := Complex.normSq_apply η
    rw [← Complex.sq_norm] at hns
    have : a ^ 2 < η.re ^ 2 := by nlinarith
    linarith
  have hsqrt : η.im < Real.sqrt (‖η‖ ^ 2 - a ^ 2) := Real.lt_sqrt_of_sq_lt hsq
  have hdiv : η.im / η.re < -(1 / a) * Real.sqrt (‖η‖ ^ 2 - a ^ 2) := by
    have h1 : η.im / η.re < η.im / (-a) :=
      div_lt_div_of_pos_left him (neg_pos.mpr ha) (by linarith)
    have h2 : η.im / (-a) < Real.sqrt (‖η‖ ^ 2 - a ^ 2) / (-a) :=
      div_lt_div_of_pos_right hsqrt (neg_pos.mpr ha)
    have h3 : Real.sqrt (‖η‖ ^ 2 - a ^ 2) / (-a) = -(1 / a) * Real.sqrt (‖η‖ ^ 2 - a ^ 2) := by
      field_simp [ha.ne]
    linarith
  have hsub_pos : 0 < ‖η‖ ^ 2 - a ^ 2 := by nlinarith [sq_pos_of_pos him]
  rw [thetaPlus_zero_of_neg ha hnorm_gt, deltaGammaPosNeg_apply, argFunNeg_apply, harg_eq]
  have harc := Real.arctan_strictMono hdiv
  have hτs : 0 < τ * Real.sqrt (‖η‖ ^ 2 - a ^ 2) := mul_pos hτ (Real.sqrt_pos.mpr hsub_pos)
  linarith

private theorem arg_lt_thetaPlus_zero_of_pos_pos_re_add_a {τ a : ℝ} {η : ℂ}
    (hτ : 0 < τ) (ha : 0 < a) (hnorm : a < ‖η‖) (hre : 0 < η.re + a) (him : 0 ≤ η.im) :
    η.arg < thetaPlus τ a ‖η‖ 0 := by
  have hsub_pos : 0 < ‖η‖ ^ 2 - a ^ 2 := by nlinarith
  have hs_pos : 0 < Real.sqrt (‖η‖ ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hsub_pos
  rw [thetaPlus_zero_of_pos ha hnorm, deltaGammaPosPos_apply, argFunNeg_apply]
  rcases le_or_gt 0 η.re with hηre | hηre
  · have harg_le : η.arg ≤ Real.pi / 2 :=
      (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hηre)).2
    have hlt_pi2 : -(Real.pi / 2) < Real.arctan (-(1 / a) * Real.sqrt (‖η‖ ^ 2 - a ^ 2)) :=
      Real.neg_pi_div_two_lt_arctan _
    have hτs : 0 < τ * Real.sqrt (‖η‖ ^ 2 - a ^ 2) := mul_pos hτ hs_pos
    linarith
  · have him_pos : 0 < η.im := by
      by_contra! him0
      have him_eq : η.im = 0 := le_antisymm him0 him
      have hns := Complex.normSq_apply η
      rw [← Complex.sq_norm, him_eq] at hns
      nlinarith
    have hbeta_eq : Real.pi - η.arg = Real.arctan (η.im / (-η.re)) := by
      have := arg_eq_pi_sub_arctan_div hηre him_pos
      linarith
    have hsq : ‖η‖ ^ 2 - a ^ 2 < η.im ^ 2 := by
      have hns := Complex.normSq_apply η
      rw [← Complex.sq_norm] at hns
      have : η.re ^ 2 < a ^ 2 := by nlinarith
      linarith
    have hsqrt : Real.sqrt (‖η‖ ^ 2 - a ^ 2) < η.im := by
      rw [← Real.sqrt_sq him_pos.le]
      exact Real.sqrt_lt_sqrt hsub_pos.le hsq
    have hdiv : Real.sqrt (‖η‖ ^ 2 - a ^ 2) / a < η.im / (-η.re) := by
      have h1 : Real.sqrt (‖η‖ ^ 2 - a ^ 2) / a < η.im / a :=
        div_lt_div_of_pos_right hsqrt ha
      have h2 : η.im / a < η.im / (-η.re) :=
        div_lt_div_of_pos_left him_pos (neg_pos.mpr hηre) (by linarith)
      exact h1.trans h2
    have hneg_arc : Real.arctan (-(1 / a) * Real.sqrt (‖η‖ ^ 2 - a ^ 2)) =
        -Real.arctan (Real.sqrt (‖η‖ ^ 2 - a ^ 2) / a) := by
      have : -(1 / a) * Real.sqrt (‖η‖ ^ 2 - a ^ 2) = -(Real.sqrt (‖η‖ ^ 2 - a ^ 2) / a) := by
        field_simp [ha.ne']
      rw [this, Real.arctan_neg]
    have harc := Real.arctan_strictMono hdiv
    have hτs : 0 < τ * Real.sqrt (‖η‖ ^ 2 - a ^ 2) := mul_pos hτ hs_pos
    linarith

private theorem theorem1_nec_nonneg_im {τ a : ℝ} {η : ℂ} (hτ : 0 < τ) (hη : η ≠ 0)
    (hηim : 0 ≤ η.im)
    (hnot : ¬ ((a < 1 / τ ∧ η ∈ closure (stabilityRegion τ a)) ∨
      (a = 1 / τ ∧ η = -(1 / τ : ℂ)))) :
    ∃ s : ℂ, 0 < s.re ∧ isCharRoot a η τ s := by
  have hnorm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  by_cases hpos_real : η.im = 0 ∧ 0 < η.re
  · have hη_eq : η = (‖η‖ : ℂ) := by
      have hnorm : ‖η‖ = η.re := by
        rw [Complex.norm_def, Complex.normSq_apply, hpos_real.1, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs, abs_of_pos hpos_real.2]
      exact Complex.ext (by simpa using hnorm.symm) hpos_real.1
    by_cases hneg_ball : a < 0 ∧ ‖η‖ ≤ |a|
    · exfalso; apply hnot; refine Or.inl ⟨lt_trans hneg_ball.1 (one_div_pos.mpr hτ), ?_⟩
      rw [stabilityRegion_of_neg hneg_ball.1, mem_closure_lambdaNeg_iff hτ hneg_ball.1]
      exact Or.inl hneg_ball.2
    · have hm : max a 0 - a < ‖η‖ * Real.exp (-max a 0 * τ) := by
        rcases le_or_gt 0 a with ha_nonneg | ha_neg
        · rw [max_eq_left ha_nonneg, sub_self]; exact mul_pos hnorm_pos (Real.exp_pos _)
        · rw [max_eq_right ha_neg.le, zero_sub, neg_zero, zero_mul, Real.exp_zero, mul_one]
          have hgt : |a| < ‖η‖ := not_le.mp fun hle ↦ hneg_ball ⟨ha_neg, hle⟩
          rwa [abs_of_neg ha_neg] at hgt
      obtain ⟨xR, hxR_gt, hxR_eq, _⟩ := exists_rightEndpoint hτ.le hnorm_pos hm
      have hxR_pos : 0 < xR := lt_of_le_of_lt (le_max_right a 0) hxR_gt
      have hexp_eq : Complex.exp (-(xR : ℂ) * (τ : ℂ)) = ((Real.exp (-xR * τ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      refine ⟨(xR : ℂ), by simpa using hxR_pos, ?_⟩
      rw [isCharRoot_iff, charFun_apply, sub_eq_zero, hη_eq, hexp_eq,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul, hxR_eq]
  · have harg_pos : 0 < η.arg := by
      rcases eq_or_lt_of_le hηim with him0 | him_pos
      · have hre_le : η.re ≤ 0 := by
          by_contra! hre_pos; exact hpos_real ⟨him0.symm, hre_pos⟩
        have hre_neg : η.re < 0 := lt_of_le_of_ne hre_le fun h0 ↦ hη (Complex.ext h0 him0.symm)
        rw [Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him0.symm⟩]
        exact Real.pi_pos
      · exact arg_pos_of_im_pos him_pos
    rcases le_or_gt a 0 with ha_nonpos | ha_pos
    · rcases eq_or_lt_of_le ha_nonpos with rfl | ha_neg
      · have hm : max (0 : ℝ) 0 - 0 < ‖η‖ * Real.exp (-max (0 : ℝ) 0 * τ) := by
          simp [hnorm_pos]
        obtain ⟨xR, hxR_gt, hxR_eq, hradR⟩ := exists_rightEndpoint hτ.le hnorm_pos hm
        have hxR_pos : 0 < xR := by simpa using hxR_gt
        have harg_lt : η.arg < thetaPlus τ 0 ‖η‖ 0 := by
          rw [thetaPlus_zero_of_zero hnorm_pos]
          by_cases hre : 0 < η.re
          · have : η.arg ≤ Real.pi / 2 :=
              (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre.le)).2
            linarith [mul_pos hτ hnorm_pos]
          · push Not at hre
            have hnot_mem : η ∉ closure (lambdaZero τ) := fun hmem ↦
              hnot (Or.inl ⟨one_div_pos.mpr hτ, by rwa [stabilityRegion_zero]⟩)
            rw [mem_closure_lambdaZero_iff hτ] at hnot_mem
            push Not at hnot_mem
            by_cases hpi : Real.pi / (2 * τ) < ‖η‖
            · have hle : Real.pi / 2 < τ * ‖η‖ := by
                have := mul_lt_mul_of_pos_left hpi hτ
                have hcancel : τ * (Real.pi / (2 * τ)) = Real.pi / 2 := by field_simp [hτ.ne']
                linarith
              linarith [Complex.arg_le_pi η]
            · have hdelta := hnot_mem.2 hη hre (not_lt.mp hpi)
              rwa [abs_of_nonneg harg_pos.le] at hdelta
        exact exists_root_of_thetaPlus_Ico hη le_rfl hxR_pos hxR_pos hxR_eq
          (fun x hx ↦ hradR x ⟨by simpa using hx.1, hx.2⟩) harg_pos harg_lt
      · have hnorm_gt : |a| < ‖η‖ := by
          by_contra! hle
          apply hnot
          refine Or.inl ⟨lt_trans ha_neg (one_div_pos.mpr hτ), ?_⟩
          rw [stabilityRegion_of_neg ha_neg, mem_closure_lambdaNeg_iff hτ ha_neg]
          exact Or.inl hle
        have hm : max a 0 - a < ‖η‖ * Real.exp (-max a 0 * τ) := by
          rw [max_eq_right ha_neg.le, zero_sub, neg_zero, zero_mul, Real.exp_zero, mul_one]
          rwa [abs_of_neg ha_neg] at hnorm_gt
        obtain ⟨xR, hxR_gt, hxR_eq, hradR⟩ := exists_rightEndpoint hτ.le hnorm_pos hm
        have hxR_pos : 0 < xR := by simpa [max_eq_right ha_neg.le] using hxR_gt
        have harg_lt : η.arg < thetaPlus τ a ‖η‖ 0 := by
          by_cases hre : 0 < η.re + a
          · have him_pos : 0 < η.im := by
              by_contra! him0
              exact hpos_real ⟨le_antisymm him0 hηim, by linarith⟩
            exact arg_lt_thetaPlus_zero_of_neg_pos_re_add_a hτ ha_neg hre him_pos
          · push Not at hre
            have hnot_mem : η ∉ closure (lambdaNeg τ a) := fun hmem ↦
              hnot (Or.inl ⟨lt_trans ha_neg (one_div_pos.mpr hτ),
                by rwa [stabilityRegion_of_neg ha_neg]⟩)
            rw [mem_closure_lambdaNeg_iff hτ ha_neg] at hnot_mem
            push Not at hnot_mem
            by_cases hpi : etaPiNormNeg τ a < ‖η‖
            · have hlt_pi : Real.pi < deltaGammaPosNeg τ a ‖η‖ := by
                rw [← (etaPiNormNeg_spec hτ ha_neg).2, deltaGammaPosNeg_apply,
                  deltaGammaPosNeg_apply]
                refine strictMono_argFunNeg_of_neg hτ ha_neg ?_
                have hlt_a := (etaPiNormNeg_spec hτ ha_neg).1
                have hsub1 : 0 ≤ etaPiNormNeg τ a ^ 2 - a ^ 2 := by
                  have : |a| ^ 2 ≤ etaPiNormNeg τ a ^ 2 :=
                    sq_le_sq' (by linarith [abs_nonneg a]) hlt_a.le
                  simpa [sq_abs] using this
                have hpi_pos : 0 ≤ etaPiNormNeg τ a := (abs_nonneg a).trans hlt_a.le
                have hsq_lt : etaPiNormNeg τ a ^ 2 < ‖η‖ ^ 2 := sq_lt_sq' (by linarith) hpi
                exact Real.sqrt_lt_sqrt hsub1 (by linarith)
              rw [thetaPlus_zero_of_neg ha_neg hnorm_gt]
              linarith [Complex.arg_le_pi η]
            · have hdelta := hnot_mem.2 hnorm_gt.le hre (not_lt.mp hpi)
              rw [thetaPlus_zero_of_neg ha_neg hnorm_gt]
              rwa [abs_of_nonneg harg_pos.le] at hdelta
        exact exists_root_of_thetaPlus_Ico hη le_rfl hxR_pos (ha_neg.trans hxR_pos) hxR_eq
          (fun x hx ↦ hradR x ⟨by simpa [max_eq_right ha_neg.le] using hx.1, hx.2⟩)
          harg_pos harg_lt
    · have hm : max a 0 - a < ‖η‖ * Real.exp (-max a 0 * τ) := by
        rw [max_eq_left ha_pos.le, sub_self]
        exact mul_pos hnorm_pos (Real.exp_pos _)
      obtain ⟨xR, hxR_gt, hxR_eq, hradR⟩ := exists_rightEndpoint hτ.le hnorm_pos hm
      have ha_lt_xR : a < xR := by simpa [max_eq_left ha_pos.le] using hxR_gt
      have hrad_right : ∀ x ∈ Ico a xR, 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2 :=
        fun x hx ↦ hradR x ⟨by simpa [max_eq_left ha_pos.le] using hx.1, hx.2⟩
      by_cases hlt_a : ‖η‖ < a
      · obtain ⟨t₀, ht₀_mem, ht₀_le⟩ :=
          exists_leftWitness_of_lt_or_critical hτ ha_pos hnorm_pos (Or.inl hlt_a)
        obtain ⟨xL, hxL_mem, hxL_eq, hradL⟩ :=
          exists_leftEndpoint_of_witness ha_pos hnorm_pos ht₀_mem ht₀_le
        rcases eq_or_lt_of_le hηim with him0 | him_pos
        · exact real_root_of_leftEndpoint hpos_real him0.symm hxL_mem.1 hxL_eq
        · have harg_lt_pi : η.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
          exact exists_root_of_split_Ioo hη hxL_mem.1.le hxL_mem.2 ha_lt_xR hxL_eq hxR_eq
            hradL hrad_right harg_pos harg_lt_pi
      · push Not at hlt_a
        rcases eq_or_lt_of_le hlt_a with heq_a | hgt_a
        · by_cases hat_le : a ≤ 1 / τ
          · have hre_pos : 0 < η.re + a := by
              by_contra! hre_le
              have hre_eq : η.re = -a := by
                have : -η.re ≤ ‖η‖ := (neg_le_abs η.re).trans (Complex.abs_re_le_norm η)
                linarith
              have him_eq : η.im = 0 := by
                have hns := Complex.normSq_apply η
                rw [← Complex.sq_norm, ← heq_a, hre_eq] at hns
                nlinarith [sq_nonneg η.im]
              have hη_eq : η = (-a : ℂ) :=
                Complex.ext (by simpa using hre_eq) (by simpa using him_eq)
              apply hnot
              rcases eq_or_lt_of_le hat_le with hat_eq | hat_lt
              · refine Or.inr ⟨hat_eq, ?_⟩
                rw [hη_eq, hat_eq]; simp
              · refine Or.inl ⟨hat_lt, ?_⟩
                rw [stabilityRegion_of_pos_of_lt ha_pos hat_lt,
                  mem_closure_lambdaPos_iff hτ ha_pos hat_lt, hη_eq]
                have hnorm_neg_a : ‖(-a : ℂ)‖ = a := by
                  rw [norm_neg, Complex.norm_of_nonneg ha_pos.le]
                have harg_neg_a : |(-a : ℂ).arg| = Real.pi :=
                  (abs_arg_eq_pi_iff (-a : ℂ)).mpr ⟨by simp [ha_pos], by simp⟩
                refine ⟨by simp, ?_, ?_⟩
                · rw [hnorm_neg_a]
                  exact (etaPiNormPos_spec hτ ha_pos hat_lt).1.le
                rw [hnorm_neg_a, harg_neg_a, deltaGammaPosPos_apply]
                simp [argFunNeg_apply]
            have him_pos : 0 < η.im := by
              by_contra! him0
              have him_eq : η.im = 0 := le_antisymm him0 hηim
              have hns := Complex.normSq_apply η
              rw [← Complex.sq_norm, ← heq_a, him_eq] at hns
              have hprod : (η.re + a) * (η.re - a) = 0 := by nlinarith
              rcases mul_eq_zero.mp hprod with h1 | h2
              · linarith
              · exact hpos_real ⟨him_eq, by linarith⟩
            have harg_lt_pi : η.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
            exact exists_root_of_split_Ioo hη le_rfl ha_pos ha_lt_xR (by simp [heq_a]) hxR_eq
              (fun x hx ↦ radicand_pos_on_Ioc_zero_a hτ ha_pos hat_le heq_a.le ⟨hx.1, hx.2.le⟩)
              hrad_right harg_pos harg_lt_pi
          · push Not at hat_le
            rcases eq_or_lt_of_le hηim with him0 | him_pos
            · have hre_le : η.re ≤ 0 := by
                by_contra! hre_pos; exact hpos_real ⟨him0.symm, hre_pos⟩
              have hnorm_eq : ‖η‖ = -η.re := by
                rw [Complex.norm_def, Complex.normSq_apply, him0.symm, mul_zero, add_zero, ← sq,
                  Real.sqrt_sq_eq_abs, abs_of_nonpos hre_le]
              have hη_eq : η = (-a : ℂ) :=
                Complex.ext (by simp; linarith) (by simpa using him0.symm)
              rw [hη_eq]
              obtain ⟨s, hs_pos, hs_root⟩ := exists_pos_root_of_gt_inv_at_neg hτ hat_le
              exact ⟨s, (mem_cPlus_iff s).mp hs_pos, hs_root⟩
            · have harg_lt_pi : η.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
              obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := exists_leftWitness_of_lt_or_critical
                hτ ha_pos hnorm_pos (Or.inr ⟨hat_le, heq_a.symm⟩)
              obtain ⟨xL, hxL_mem, hxL_eq, hradL⟩ :=
                exists_leftEndpoint_of_witness ha_pos hnorm_pos ht₀_mem ht₀_le
              exact exists_root_of_split_Ioo hη hxL_mem.1.le hxL_mem.2 ha_lt_xR hxL_eq hxR_eq
                hradL hrad_right harg_pos harg_lt_pi
        · by_cases hwit : ∃ t₀ ∈ Ioo 0 a, 0 ≤ (a - t₀) - ‖η‖ * Real.exp (-t₀ * τ)
          · obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := hwit
            obtain ⟨xL, hxL_mem, hxL_eq, hradL⟩ :=
              exists_leftEndpoint_of_witness ha_pos hnorm_pos ht₀_mem ht₀_le
            rcases eq_or_lt_of_le hηim with him0 | him_pos
            · exact real_root_of_leftEndpoint hpos_real him0.symm hxL_mem.1 hxL_eq
            · have harg_lt_pi : η.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
              exact exists_root_of_split_Ioo hη hxL_mem.1.le hxL_mem.2 ha_lt_xR hxL_eq hxR_eq
                hradL hrad_right harg_pos harg_lt_pi
          · push Not at hwit
            have hrad_Ico : ∀ x ∈ Ico 0 xR, 0 < ‖η‖ ^ 2 * Real.exp (-2 * x * τ) - (x - a) ^ 2 := by
              intro x hx
              rcases lt_or_ge x a with hxa | hax
              · rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
                · simp; nlinarith
                · have hax_lt := hwit x ⟨hx_pos, hxa⟩
                  have hlt : a - x < ‖η‖ * Real.exp (-x * τ) := by linarith
                  have hsq : (a - x) ^ 2 < (‖η‖ * Real.exp (-x * τ)) ^ 2 :=
                    sq_lt_sq' (by linarith) hlt
                  rw [sq_mul_exp_neg] at hsq
                  have hxa_sq : (x - a) ^ 2 = (a - x) ^ 2 := by ring
                  linarith
              · exact hrad_right x ⟨hax, hx.2⟩
            have harg_lt : η.arg < thetaPlus τ a ‖η‖ 0 := by
              by_cases hat_lt : a < 1 / τ
              · by_cases hre : 0 < η.re + a
                · exact arg_lt_thetaPlus_zero_of_pos_pos_re_add_a hτ ha_pos hgt_a hre hηim
                · push Not at hre
                  have hnot_mem : η ∉ closure (lambdaPos τ a) := fun hmem ↦
                    hnot (Or.inl ⟨hat_lt, by rwa [stabilityRegion_of_pos_of_lt ha_pos hat_lt]⟩)
                  rw [mem_closure_lambdaPos_iff hτ ha_pos hat_lt] at hnot_mem
                  push Not at hnot_mem
                  by_cases hpi : etaPiNormPos τ a < ‖η‖
                  · have := pi_lt_deltaGammaPosPos_of_gt hτ ha_pos hat_lt hpi
                    rw [thetaPlus_zero_of_pos ha_pos hgt_a]
                    linarith [Complex.arg_le_pi η]
                  · have hdelta := hnot_mem hre (not_lt.mp hpi)
                    rw [thetaPlus_zero_of_pos ha_pos hgt_a]
                    rwa [abs_of_nonneg harg_pos.le] at hdelta
              · push Not at hat_lt
                have := pi_lt_deltaGammaPosPos_of_le_inv hτ hat_lt hgt_a
                rw [thetaPlus_zero_of_pos ha_pos hgt_a]
                linarith [Complex.arg_le_pi η]
            exact exists_root_of_thetaPlus_Ico hη le_rfl (ha_pos.trans ha_lt_xR) ha_lt_xR hxR_eq
              hrad_Ico harg_pos harg_lt

/-- **Theorem 8** (`\label{thm:stability_of_complex_polynomial}`, sharp repaired statement):
for $\tau > 0$, $a \in \mathbb{R}$, and $\eta \in \mathbb{C}$, every root of
$s - a - \eta e^{-s\tau} = 0$ lies in $\mathbb{C} \setminus \mathbb{C}_+$ if and only if
either $a < 1/\tau$ and $\eta \in \overline{\Lambda_{\tau, a}}$, or $a = 1/\tau$ and
$\eta = -1/\tau$. -/
theorem theorem1_repaired {τ a : ℝ} {η : ℂ} (hτ : 0 < τ) :
    (∀ s : ℂ, isCharRoot a η τ s → s ∈ cPlusᶜ) ↔
      (a < 1 / τ ∧ η ∈ closure (stabilityRegion τ a)) ∨
        (a = 1 / τ ∧ η = -(1 / τ : ℂ)) := by
  suffices h_nonneg : ∀ ζ : ℂ, 0 ≤ ζ.im →
      ((∀ s : ℂ, isCharRoot a ζ τ s → s ∈ cPlusᶜ) ↔
        (a < 1 / τ ∧ ζ ∈ closure (stabilityRegion τ a)) ∨
          (a = 1 / τ ∧ ζ = -(1 / τ : ℂ))) by
    rcases le_or_gt 0 η.im with him | him
    · exact h_nonneg η him
    · have hconj := h_nonneg (starRingEnd ℂ η) (by simp; linarith)
      have hlhs : (∀ s : ℂ, isCharRoot a (starRingEnd ℂ η) τ s → s ∈ cPlusᶜ) ↔
          (∀ s : ℂ, isCharRoot a η τ s → s ∈ cPlusᶜ) := by
        constructor <;> intro hall s hs
        · have hs' : isCharRoot a (starRingEnd ℂ η) τ (starRingEnd ℂ s) := by
            have := (isCharRoot_conj_iff (a : ℂ) η τ s).mpr hs
            rwa [Complex.conj_ofReal] at this
          have hmem := hall (starRingEnd ℂ s) hs'
          rw [mem_compl_cPlus_iff, Complex.conj_re] at hmem
          rwa [mem_compl_cPlus_iff]
        · have hs' : isCharRoot a η τ (starRingEnd ℂ s) := by
            have h := isCharRoot_conj_iff (a : ℂ) η τ (starRingEnd ℂ s)
            rw [Complex.conj_ofReal, Complex.conj_conj] at h
            exact h.mp hs
          have hmem := hall (starRingEnd ℂ s) hs'
          rw [mem_compl_cPlus_iff, Complex.conj_re] at hmem
          rwa [mem_compl_cPlus_iff]
      have hrhs : ((a < 1 / τ ∧ starRingEnd ℂ η ∈ closure (stabilityRegion τ a)) ∨
            (a = 1 / τ ∧ starRingEnd ℂ η = -(1 / τ : ℂ))) ↔
          ((a < 1 / τ ∧ η ∈ closure (stabilityRegion τ a)) ∨
            (a = 1 / τ ∧ η = -(1 / τ : ℂ))) := by
        have hcrit : starRingEnd ℂ η = -(1 / τ : ℂ) ↔ η = -(1 / τ : ℂ) := by
          constructor <;> intro h
          · simpa [Complex.conj_conj] using congrArg (starRingEnd ℂ) h
          · rw [h]; simp
        rw [conj_mem_closure_stabilityRegion_iff, hcrit]
      exact hlhs.symm.trans (hconj.trans hrhs)
  intro ζ hζim
  constructor
  · intro hall
    by_contra hnot
    by_cases hζ0 : ζ = 0
    · subst hζ0
      have hs0 : isCharRoot a (0 : ℂ) τ (a : ℂ) := by simp [isCharRoot_iff, charFun_apply]
      have ha_le : a ≤ 0 := by simpa [mem_compl_cPlus_iff] using hall (a : ℂ) hs0
      apply hnot
      refine Or.inl ⟨lt_of_le_of_lt ha_le (one_div_pos.mpr hτ), ?_⟩
      rcases eq_or_lt_of_le ha_le with rfl | ha_neg
      · rw [stabilityRegion_zero, mem_closure_lambdaZero_iff hτ]; exact Or.inl rfl
      · rw [stabilityRegion_of_neg ha_neg, mem_closure_lambdaNeg_iff hτ ha_neg]
        exact Or.inl (by simp)
    · obtain ⟨s, hs_re, hs_root⟩ := theorem1_nec_nonneg_im hτ hζ0 hζim hnot
      have hbad := hall s hs_root
      rw [mem_compl_cPlus_iff] at hbad
      linarith
  · intro hrhs s hs
    exact theorem1_suff_nonneg_im hτ hζim hrhs hs

/-- **Theorem 8** (strict subcritical regime $a < 1/\tau$):
every root of $s - a - \eta e^{-s\tau} = 0$ lies in $\mathbb{C} \setminus \mathbb{C}_+$ if and
only if $\eta \in \overline{\Lambda_{\tau, a}}$. -/
theorem theorem1_lt {τ a : ℝ} {η : ℂ} (hτ : 0 < τ) (hat : a < 1 / τ) :
    (∀ s : ℂ, isCharRoot a η τ s → s ∈ cPlusᶜ) ↔ η ∈ closure (stabilityRegion τ a) := by
  rw [theorem1_repaired hτ]
  constructor
  · rintro (⟨_, hcl⟩ | ⟨heq, _⟩)
    · exact hcl
    · exact absurd heq hat.ne
  · intro hcl
    exact Or.inl ⟨hat, hcl⟩

private theorem abs_arg_mul_exp_mul_I_le {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) :
    |((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).arg| ≤ θ := by
  rcases le_or_gt θ Real.pi with hle | hgt
  · rcases eq_or_lt_of_le hθ with rfl | _
    · simp [Complex.arg_ofReal_of_nonneg hr.le]
    · rw [Complex.exp_mul_I]
      have harg :
          ((r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).arg = θ :=
        Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], hle⟩
      rw [harg, abs_of_nonneg hθ]
  · exact (Complex.abs_arg_le_pi _).trans hgt.le

private theorem neg_a_not_mem_stabilityRegion {τ a : ℝ} (hat : a < 1 / τ) :
    (-a : ℂ) ∉ stabilityRegion τ a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [stabilityRegion_of_neg ha, mem_lambdaNeg_iff]
    rintro (⟨_, hre, _⟩ | hball)
    · simp at hre
    · simp [Complex.norm_real] at hball
  · rw [stabilityRegion_zero, mem_lambdaZero_iff]; simp
  · rw [stabilityRegion_of_pos_of_lt ha hat, mem_lambdaPos_iff]; simp

private theorem false_of_eq_gammaPlus {τ a : ℝ} {ζ : ℂ}
    (hζ : ζ = gammaPlus τ a ‖ζ‖) (hζall : ∀ s : ℂ, isCharRoot a ζ τ s → s ∈ cMinus) : False := by
  have hroot := isCharRoot_gammaPlus τ a ‖ζ‖
  rw [← hζ] at hroot
  have hmem := hζall (Complex.I * Real.sqrt (‖ζ‖ ^ 2 - a ^ 2)) hroot
  rw [mem_cMinus_iff] at hmem
  simp at hmem

private theorem eq_polar_of_abs_arg {ζ : ℂ} (hζim : 0 ≤ ζ.im) {θ : ℝ} (harg : |ζ.arg| = θ) :
    ζ = (‖ζ‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have harg_eq : ζ.arg = θ := by
    rwa [abs_of_nonneg (Complex.arg_nonneg_iff.mpr hζim)] at harg
  rw [← harg_eq]
  exact (Complex.norm_mul_exp_arg_mul_I ζ).symm

/-- **Corollary 9(i)** (unconditional form): for $\tau > 0$, $a \in \mathbb{R}$, and
$\eta \in \mathbb{C}$, every root of $s - a - \eta e^{-s\tau} = 0$ lies in $\mathbb{C}_-$ if and
only if $a < 1/\tau$ and $\eta \in \Lambda_{\tau, a}$. -/
theorem corollary6_part1_unconditional {τ a : ℝ} {η : ℂ} (hτ : 0 < τ) :
    (∀ s : ℂ, isCharRoot a η τ s → s ∈ cMinus) ↔
      a < 1 / τ ∧ η ∈ stabilityRegion τ a := by
  constructor
  · intro hall
    have hcompl : ∀ s : ℂ, isCharRoot a η τ s → s ∈ cPlusᶜ := fun s hs ↦ by
      have hm := hall s hs
      rw [mem_cMinus_iff] at hm
      rw [mem_compl_cPlus_iff]
      exact hm.le
    rcases (theorem1_repaired hτ).mp hcompl with ⟨hat, hcl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hat, ?_⟩
      suffices h_nonneg : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ ∈ closure (stabilityRegion τ a) →
          (∀ s : ℂ, isCharRoot a ζ τ s → s ∈ cMinus) → ζ ∈ stabilityRegion τ a by
        rcases le_or_gt 0 η.im with him | him
        · exact h_nonneg η him hcl hall
        · have hconj_mem := h_nonneg (starRingEnd ℂ η) (by simp; linarith)
            ((conj_mem_closure_stabilityRegion_iff τ a η).mpr hcl) fun s hs ↦ by
            have hs' : isCharRoot a η τ (starRingEnd ℂ s) := by
              have h := isCharRoot_conj_iff (a : ℂ) η τ (starRingEnd ℂ s)
              rw [Complex.conj_ofReal, Complex.conj_conj] at h
              exact h.mp hs
            have hm := hall (starRingEnd ℂ s) hs'
            rw [mem_cMinus_iff, Complex.conj_re] at hm
            rwa [mem_cMinus_iff]
          exact (conj_mem_stabilityRegion_iff τ a η).mp hconj_mem
      intro ζ hζim hζcl hζall
      by_contra hnot
      have harg_abs : |ζ.arg| = ζ.arg := abs_of_nonneg (Complex.arg_nonneg_iff.mpr hζim)
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rw [stabilityRegion_of_neg ha, mem_closure_lambdaNeg_iff hτ ha] at hζcl
        rw [stabilityRegion_of_neg ha, mem_lambdaNeg_iff] at hnot
        have hge : |a| ≤ ‖ζ‖ := not_lt.mp fun hlt ↦ hnot (Or.inr hlt)
        rcases eq_or_lt_of_le hge with hnorm_eq_symm | hnorm_gt
        · have hnorm_eq : ‖ζ‖ = |a| := hnorm_eq_symm.symm
          by_cases hζ_eq : ζ = (-a : ℂ)
          · have hm := hζall 0 (by rw [hζ_eq]; exact isCharRoot_neg_real_zero a τ)
            simp [mem_cMinus_iff] at hm
          · have hre_lt : ζ.re + a < 0 := by
              have hre_le : ζ.re ≤ -a := by
                have := Complex.re_le_norm ζ; rw [hnorm_eq, abs_of_neg ha] at this; exact this
              rcases eq_or_lt_of_le hre_le with heq | hlt
              · exfalso; apply hζ_eq
                have him_eq : ζ.im = 0 := by
                  have hns := Complex.normSq_apply ζ
                  rw [← Complex.sq_norm, hnorm_eq, abs_of_neg ha, heq] at hns
                  nlinarith [sq_nonneg ζ.im]
                exact Complex.ext (by simpa using heq) (by simpa using him_eq)
              · linarith
            have hnorm_lt : ‖ζ‖ < etaPiNormNeg τ a := by
              rw [hnorm_eq]; exact (etaPiNormNeg_spec hτ ha).1
            have harg_pos : 0 < |ζ.arg| := by
              by_contra! hle0
              have harg0 : ζ.arg = 0 := le_antisymm (by rw [← harg_abs]; exact hle0)
                (Complex.arg_nonneg_iff.mpr hζim)
              obtain ⟨_, him0⟩ := Complex.arg_eq_zero_iff.mp harg0
              have hre_eq : ζ.re = -a := by
                have hns := Complex.normSq_apply ζ
                rw [← Complex.sq_norm, hnorm_eq, abs_of_neg ha, him0] at hns
                nlinarith
              exact hζ_eq (Complex.ext (by simpa using hre_eq) (by simpa using him0))
            have hdg0 : deltaGammaPosNeg τ a ‖ζ‖ = 0 := by
              rw [hnorm_eq, deltaGammaPosNeg_apply, sq_abs, sub_self, Real.sqrt_zero,
                argFunNeg_apply]
              simp
            exact hnot (Or.inl ⟨hge, hre_lt, hnorm_lt, by linarith⟩)
        · have hbranch : |a| ≤ ‖ζ‖ ∧ ζ.re + a ≤ 0 ∧ ‖ζ‖ ≤ etaPiNormNeg τ a ∧
              deltaGammaPosNeg τ a ‖ζ‖ ≤ |ζ.arg| := by
            rcases hζcl with hle | hrest
            · linarith
            · exact hrest
          rcases hbranch with ⟨_, hre_le, hpi_le, hdelta_le⟩
          have hre_lt : ζ.re + a < 0 := by
            rcases eq_or_lt_of_le hre_le with hre0 | hre_strict
            · exfalso
              have hre_pos : 0 < ζ.re := by linarith
              have hsub_pos : 0 < ‖ζ‖ ^ 2 - a ^ 2 := by
                have : |a| ^ 2 < ‖ζ‖ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a]) hnorm_gt
                simpa [sq_abs] using sub_pos.mpr this
              have him_sq : ζ.im ^ 2 = ‖ζ‖ ^ 2 - a ^ 2 := by
                have hns := Complex.normSq_apply ζ
                rw [← Complex.sq_norm] at hns
                have hre_eq : ζ.re = -a := by linarith
                rw [hre_eq] at hns
                linarith
              have him_pos : 0 < ζ.im := by
                by_contra! him0
                have : ζ.im = 0 := le_antisymm him0 hζim
                rw [this] at him_sq; linarith
              have him_eq : ζ.im = Real.sqrt (‖ζ‖ ^ 2 - a ^ 2) := by
                rw [← him_sq, Real.sqrt_sq him_pos.le]
              have harg_eq : ζ.arg = Real.arctan (-(1 / a) * Real.sqrt (‖ζ‖ ^ 2 - a ^ 2)) := by
                rw [arg_eq_arctan_div hre_pos him_pos, him_eq]
                have hre_eq : ζ.re = -a := by linarith
                rw [hre_eq]
                congr 1; field_simp [ha.ne]
              rw [deltaGammaPosNeg_apply, argFunNeg_apply, ← harg_eq] at hdelta_le
              linarith [mul_pos hτ (Real.sqrt_pos.mpr hsub_pos), harg_abs]
            · exact hre_strict
          have harg_eq : |ζ.arg| = deltaGammaPosNeg τ a ‖ζ‖ := by
            rcases eq_or_lt_of_le hpi_le with hpi_eq | hpi_lt
            · have hdg : deltaGammaPosNeg τ a ‖ζ‖ = Real.pi := by
                rw [hpi_eq]; exact (etaPiNormNeg_spec hτ ha).2
              linarith [abs_arg_le_pi ζ]
            · have hnot_lt : ¬ (deltaGammaPosNeg τ a ‖ζ‖ < |ζ.arg|) := fun hlt ↦
                hnot (Or.inl ⟨hge, hre_lt, hpi_lt, hlt⟩)
              linarith
          have hζ_eq : ζ = gammaPlus τ a ‖ζ‖ :=
            calc
              ζ = (‖ζ‖ : ℂ) * Complex.exp ((deltaGammaPosNeg τ a ‖ζ‖ : ℂ) * Complex.I) :=
                  eq_polar_of_abs_arg hζim harg_eq
              _ = gammaPlus τ a ‖ζ‖ := (gammaPlus_eq_polar_neg ha hge).symm
          exact false_of_eq_gammaPlus hζ_eq hζall
      · rw [stabilityRegion_zero, mem_closure_lambdaZero_iff hτ] at hζcl
        rw [stabilityRegion_zero, mem_lambdaZero_iff] at hnot
        rcases hζcl with rfl | ⟨hζ0, hre_le, hpi_le, hdelta_le⟩
        · have hm := hζall 0 (by simp [isCharRoot_iff, charFun_apply])
          simp [mem_cMinus_iff] at hm
        · have hre_lt : ζ.re < 0 := by
            by_contra! hre0
            have harg_le : |ζ.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre0
            have hnorm_pos : 0 < τ * ‖ζ‖ := mul_pos hτ (norm_pos_iff.mpr hζ0)
            linarith
          have harg_eq : |ζ.arg| = τ * ‖ζ‖ + Real.pi / 2 := by
            rcases eq_or_lt_of_le hpi_le with hpi_eq | hpi_lt
            · have hval : τ * ‖ζ‖ + Real.pi / 2 = Real.pi := by
                rw [hpi_eq]; field_simp [hτ.ne']; ring
              linarith [abs_arg_le_pi ζ]
            · have hnot_lt : ¬ (τ * ‖ζ‖ + Real.pi / 2 < |ζ.arg|) := fun hlt ↦
                hnot ⟨hζ0, hre_lt, hpi_lt, hlt⟩
              linarith
          have hζ_eq : ζ = gammaPlus τ 0 ‖ζ‖ :=
            calc
              ζ = (‖ζ‖ : ℂ) * Complex.exp (((τ * ‖ζ‖ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) :=
                  eq_polar_of_abs_arg hζim harg_eq
              _ = gammaPlus τ 0 ‖ζ‖ := (gammaPlus_eq_polar_zero (norm_nonneg ζ)).symm
          exact false_of_eq_gammaPlus hζ_eq hζall
      · rw [stabilityRegion_of_pos_of_lt ha hat, mem_closure_lambdaPos_iff hτ ha hat] at hζcl
        rw [stabilityRegion_of_pos_of_lt ha hat, mem_lambdaPos_iff] at hnot
        rcases hζcl with ⟨hre_le, hpi_le, hdelta_le⟩
        have hnorm_ge : a ≤ ‖ζ‖ := by
          have : a ≤ |ζ.re| := by rw [abs_of_neg (by linarith)]; linarith
          exact this.trans (Complex.abs_re_le_norm ζ)
        have hre_lt : ζ.re + a < 0 := by
          rcases eq_or_lt_of_le hre_le with hre0 | hre_strict
          · exfalso
            have hre_eq : ζ.re = -a := by linarith
            rcases eq_or_lt_of_le hnorm_ge with hnorm_eq | hnorm_gt
            · have him_eq : ζ.im = 0 := by
                have hns := Complex.normSq_apply ζ
                rw [← Complex.sq_norm, ← hnorm_eq, hre_eq] at hns
                nlinarith [sq_nonneg ζ.im]
              have hζ_eq : ζ = (-a : ℂ) :=
                Complex.ext (by simpa using hre_eq) (by simpa using him_eq)
              have hm := hζall 0 (by rw [hζ_eq]; exact isCharRoot_neg_real_zero a τ)
              simp [mem_cMinus_iff] at hm
            · have hsub_pos : 0 < ‖ζ‖ ^ 2 - a ^ 2 := by nlinarith
              have him_sq : ζ.im ^ 2 = ‖ζ‖ ^ 2 - a ^ 2 := by
                have hns := Complex.normSq_apply ζ
                rw [← Complex.sq_norm, hre_eq] at hns
                linarith
              have him_pos : 0 < ζ.im := by
                by_contra! him0
                have : ζ.im = 0 := le_antisymm him0 hζim
                rw [this] at him_sq; linarith
              have him_eq : ζ.im = Real.sqrt (‖ζ‖ ^ 2 - a ^ 2) := by
                rw [← him_sq, Real.sqrt_sq him_pos.le]
              have harg_eq : ζ.arg =
                  Real.arctan (-(1 / a) * Real.sqrt (‖ζ‖ ^ 2 - a ^ 2)) + Real.pi := by
                rw [arg_eq_pi_sub_arctan_div (by linarith) him_pos, hre_eq, him_eq]
                have hneg_eq : Real.sqrt (‖ζ‖ ^ 2 - a ^ 2) / (-(-a)) =
                    -(-(1 / a) * Real.sqrt (‖ζ‖ ^ 2 - a ^ 2)) := by
                  field_simp [ha.ne']
                rw [hneg_eq, Real.arctan_neg]
                ring
              rw [deltaGammaPosPos_apply, argFunNeg_apply] at hdelta_le
              linarith [mul_pos hτ (Real.sqrt_pos.mpr hsub_pos), harg_abs, harg_eq]
          · exact hre_strict
        have hnorm_gt : a < ‖ζ‖ := by
          rcases eq_or_lt_of_le hnorm_ge with hnorm_eq | hlt
          · have : -ζ.re ≤ ‖ζ‖ := (neg_le_abs ζ.re).trans (Complex.abs_re_le_norm ζ)
            linarith
          · exact hlt
        have harg_eq : |ζ.arg| = deltaGammaPosPos τ a ‖ζ‖ := by
          rcases eq_or_lt_of_le hpi_le with hpi_eq | hpi_lt
          · have hdg : deltaGammaPosPos τ a ‖ζ‖ = Real.pi := by
              rw [hpi_eq]; exact (etaPiNormPos_spec hτ ha hat).2
            linarith [abs_arg_le_pi ζ]
          · have hnot_lt : ¬ (deltaGammaPosPos τ a ‖ζ‖ < |ζ.arg|) := fun hlt ↦
              hnot ⟨hre_lt, hpi_lt, hlt⟩
            linarith
        have hζ_eq : ζ = gammaPlus τ a ‖ζ‖ :=
          calc
            ζ = (‖ζ‖ : ℂ) * Complex.exp ((deltaGammaPosPos τ a ‖ζ‖ : ℂ) * Complex.I) :=
                eq_polar_of_abs_arg hζim harg_eq
            _ = gammaPlus τ a ‖ζ‖ := (gammaPlus_eq_polar_pos ha hnorm_gt.le).symm
        exact false_of_eq_gammaPlus hζ_eq hζall
    · exfalso
      have h0 : isCharRoot ((1 / τ : ℝ) : ℂ) (-(1 / τ : ℂ)) τ 0 := by simp
      have hm := hall 0 h0
      simp [mem_cMinus_iff] at hm
  · rintro ⟨hat, hmem⟩ s hs
    have hle : s.re ≤ 0 := by
      have hc := (theorem1_lt hτ hat).mpr (subset_closure hmem) s hs
      rwa [mem_compl_cPlus_iff] at hc
    rw [mem_cMinus_iff]
    refine lt_of_le_of_ne hle ?_
    intro hre0
    set ω := s.im
    have hs_eq : s = Complex.I * (ω : ℂ) := Complex.ext (by simp [hre0]) (by simp [ω])
    rw [hs_eq] at hs
    by_cases hω : ω = 0
    · rw [hω, Complex.ofReal_zero, mul_zero] at hs
      have hη_eq : η = (-a : ℂ) := by
        rw [isCharRoot_iff, charFun_apply, neg_zero, zero_mul, Complex.exp_zero, mul_one,
          zero_sub, sub_eq_zero] at hs
        exact hs.symm
      rw [hη_eq] at hmem
      exact neg_a_not_mem_stabilityRegion hat hmem
    · have hs_eq' : Complex.I * (ω : ℂ) - (a : ℂ) =
          η * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) := by
        rw [isCharRoot_iff, charFun_apply, sub_eq_zero] at hs; exact hs
      have hnorm_sq : ‖η‖ ^ 2 = a ^ 2 + ω ^ 2 := by
        have hns := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hs_eq'
        have hexp_re : (-(Complex.I * (ω : ℂ)) * (τ : ℂ)).re = 0 := by simp
        have hexp_norm : ‖Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ))‖ = 1 := by
          rw [Complex.norm_exp, hexp_re, Real.exp_zero]
        rw [norm_mul, mul_pow, hexp_norm, one_pow, mul_one, Complex.sq_norm,
          Complex.normSq_apply] at hns
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_sub, Complex.sub_im,
          Complex.mul_im, one_mul, sub_zero] at hns
        linarith
      have hnorm_gt : |a| < ‖η‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg η)]
        exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [sq_pos_of_ne_zero hω])
      have hsqrt_eq : Real.sqrt (‖η‖ ^ 2 - a ^ 2) = |ω| := by
        have : ‖η‖ ^ 2 - a ^ 2 = ω ^ 2 := by linarith
        rw [this, Real.sqrt_sq_eq_abs]
      have hζ_ex : ∃ ζ ∈ stabilityRegion τ a, |a| < ‖ζ‖ ∧ ζ = gammaPlus τ a ‖ζ‖ := by
        have hη_exp : η = Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
            ((-a : ℂ) + Complex.I * (ω : ℂ)) := by
          have hexp1 : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) *
              Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) = 1 := by
            rw [← Complex.exp_add]
            have h0 : -(Complex.I * (ω : ℂ)) * (τ : ℂ) + Complex.I * (ω : ℂ) * (τ : ℂ) = 0 := by
              ring
            rw [h0, Complex.exp_zero]
          calc
            η = η * (Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) *
                  Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) := by rw [hexp1, mul_one]
            _ = (η * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ))) *
                  Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) := by rw [mul_assoc η]
            _ = (Complex.I * (ω : ℂ) - (a : ℂ)) *
                  Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) := by rw [← hs_eq']
            _ = Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
                  ((-a : ℂ) + Complex.I * (ω : ℂ)) := by ring
        rcases lt_or_gt_of_ne hω with hω_neg | hω_pos
        · refine ⟨starRingEnd ℂ η, (conj_mem_stabilityRegion_iff τ a η).mpr hmem,
            by simpa [Complex.norm_conj] using hnorm_gt, ?_⟩
          rw [Complex.norm_conj, gammaPlus_apply, hsqrt_eq, abs_of_neg hω_neg, hη_exp, map_mul,
            ← Complex.exp_conj]
          simp only [map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal]
          congr 2 <;> push_cast <;> ring
        · refine ⟨η, hmem, hnorm_gt, ?_⟩
          rw [gammaPlus_apply, hsqrt_eq, abs_of_pos hω_pos, hη_exp]
      obtain ⟨ζ, hζ_mem, hζ_gt, hζ_eq⟩ := hζ_ex
      have hζ_pos : 0 < ‖ζ‖ := lt_of_le_of_lt (abs_nonneg a) hζ_gt
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rw [stabilityRegion_of_neg ha, mem_lambdaNeg_iff] at hζ_mem
        rcases hζ_mem with ⟨_, _, _, hdelta⟩ | hball
        · have hpol := gammaPlus_eq_polar_neg (τ := τ) ha hζ_gt.le
          rw [← hζ_eq] at hpol
          have harg_le := abs_arg_mul_exp_mul_I_le hζ_pos
            (deltaGammaPosNeg_pos_of_lt hτ ha hζ_gt).le
          rw [← hpol] at harg_le
          linarith
        · linarith
      · rw [stabilityRegion_zero, mem_lambdaZero_iff] at hζ_mem
        have hpol := gammaPlus_eq_polar_zero (τ := τ) (norm_nonneg ζ)
        rw [← hζ_eq] at hpol
        have harg_le := abs_arg_mul_exp_mul_I_le (norm_pos_iff.mpr hζ_mem.1)
          (by positivity : 0 ≤ τ * ‖ζ‖ + Real.pi / 2)
        rw [← hpol] at harg_le
        linarith [hζ_mem.2.2.2]
      · rw [stabilityRegion_of_pos_of_lt ha hat, mem_lambdaPos_iff] at hζ_mem
        have hpol := gammaPlus_eq_polar_pos (τ := τ) ha (by simpa [abs_of_pos ha] using hζ_gt.le)
        rw [← hζ_eq] at hpol
        have hdg_nonneg : 0 ≤ deltaGammaPosPos τ a ‖ζ‖ := by
          rw [deltaGammaPosPos_apply, argFunNeg_apply]
          have h1 : 0 ≤ τ * Real.sqrt (‖ζ‖ ^ 2 - a ^ 2) :=
            mul_nonneg hτ.le (Real.sqrt_nonneg _)
          have h2 : -(Real.pi / 2) ≤ Real.arctan (-(1 / a) * Real.sqrt (‖ζ‖ ^ 2 - a ^ 2)) :=
            (Real.neg_pi_div_two_lt_arctan _).le
          linarith [Real.pi_pos]
        have harg_le := abs_arg_mul_exp_mul_I_le hζ_pos hdg_nonneg
        rw [← hpol] at harg_le
        linarith [hζ_mem.2.2]

/-- **Corollary 9(i)** (`\label{cor:stability_of_complex_polynomial}`): for $\tau > 0$,
$a \le 1/\tau$, and $\eta \in \mathbb{C}$, every root of $s - a - \eta e^{-s\tau} = 0$ lies in
$\mathbb{C}_-$ if and only if $\eta \in \Lambda_{\tau, a}$. -/
theorem corollary6_part1 {τ a : ℝ} {η : ℂ} (hτ : 0 < τ) (hat : a ≤ 1 / τ) :
    (∀ s : ℂ, isCharRoot a η τ s → s ∈ cMinus) ↔ η ∈ stabilityRegion τ a := by
  rw [corollary6_part1_unconditional hτ]
  rcases eq_or_lt_of_le hat with rfl | hlt
  · rw [stabilityRegion_of_le hτ le_rfl]
    simp
  · simp only [hlt, true_and]

/-- **Corollary 9(ii)** (unconditional form): for $\tau > 0$ and $\lambda, \gamma \in \mathbb{C}$,
all roots of $s - \lambda - \gamma e^{-s\tau} = 0$ (and equivalently of
$s - \overline{\lambda} - \overline{\gamma} e^{-s\tau} = 0$) lie in $\mathbb{C}_-$ if and only
if $\mathrm{Re}\,\lambda < 1/\tau$ and
$\gamma e^{-i(\mathrm{Im}\,\lambda)\tau} \in \Lambda_{\tau, \mathrm{Re}\,\lambda}$. -/
theorem corollary6_part2_unconditional {τ : ℝ} {lam gam : ℂ} (hτ : 0 < τ) :
    ((∀ s : ℂ, isCharRoot lam gam τ s → s ∈ cMinus) ↔
      lam.re < 1 / τ ∧
        gam * Complex.exp (-(lam.im * τ : ℂ) * Complex.I) ∈ stabilityRegion τ lam.re) ∧
    ((∀ s : ℂ, isCharRoot (starRingEnd ℂ lam) (starRingEnd ℂ gam) τ s → s ∈ cMinus) ↔
      lam.re < 1 / τ ∧
        gam * Complex.exp (-(lam.im * τ : ℂ) * Complex.I) ∈ stabilityRegion τ lam.re) := by
  have hshift : (∀ s : ℂ, isCharRoot lam gam τ s → s ∈ cMinus) ↔
      (∀ z : ℂ, isCharRoot lam.re
        (gam * Complex.exp (-(lam.im * τ : ℂ) * Complex.I)) τ z → z ∈ cMinus) := by
    have hlam : lam = (lam.re : ℂ) + (lam.im : ℂ) * Complex.I := (Complex.re_add_im lam).symm
    have hgam : gam = (gam.re : ℂ) + (gam.im : ℂ) * Complex.I := (Complex.re_add_im gam).symm
    have hmul :
        Complex.exp (-(lam.im * τ : ℂ) * Complex.I) * ((gam.re : ℂ) + (gam.im : ℂ) * Complex.I) =
          gam * Complex.exp (-(lam.im * τ : ℂ) * Complex.I) := by
      rw [← hgam, mul_comm]
    conv_lhs => rw [hlam, hgam]
    rw [lemma3_cMinus lam.re lam.im gam.re gam.im τ, hmul]
  have hfirst : (∀ s : ℂ, isCharRoot lam gam τ s → s ∈ cMinus) ↔
      lam.re < 1 / τ ∧
        gam * Complex.exp (-(lam.im * τ : ℂ) * Complex.I) ∈ stabilityRegion τ lam.re :=
    hshift.trans (corollary6_part1_unconditional hτ)
  have hconj : (∀ s : ℂ, isCharRoot (starRingEnd ℂ lam) (starRingEnd ℂ gam) τ s → s ∈ cMinus) ↔
      (∀ s : ℂ, isCharRoot lam gam τ s → s ∈ cMinus) := by
    constructor <;> intro hall s hs
    · have hs' : isCharRoot (starRingEnd ℂ lam) (starRingEnd ℂ gam) τ (starRingEnd ℂ s) :=
        (isCharRoot_conj_iff lam gam τ s).mpr hs
      have hm := hall (starRingEnd ℂ s) hs'
      rw [mem_cMinus_iff, Complex.conj_re] at hm
      rwa [mem_cMinus_iff]
    · have hs' : isCharRoot lam gam τ (starRingEnd ℂ s) :=
        (isCharRoot_conj_iff lam gam τ (starRingEnd ℂ s)).mp (by
          simpa [Complex.conj_conj] using hs)
      have hm := hall (starRingEnd ℂ s) hs'
      rw [mem_cMinus_iff, Complex.conj_re] at hm
      rwa [mem_cMinus_iff]
  exact ⟨hfirst, hconj.trans hfirst⟩

/-- **Corollary 9(ii)** (`\label{cor:stability_of_complex_polynomial}`): for $\tau > 0$ and
$\lambda, \gamma \in \mathbb{C}$ with $\mathrm{Re}\,\lambda \le 1/\tau$, all roots of
$s - \lambda - \gamma e^{-s\tau} = 0$ and of
$s - \overline{\lambda} - \overline{\gamma} e^{-s\tau} = 0$ lie in $\mathbb{C}_-$ if and only
if $\gamma e^{-i(\mathrm{Im}\,\lambda)\tau} \in \Lambda_{\tau, \mathrm{Re}\,\lambda}$. -/
theorem corollary6_part2 {τ : ℝ} {lam gam : ℂ} (hτ : 0 < τ) (hat : lam.re ≤ 1 / τ) :
    ((∀ s : ℂ, isCharRoot lam gam τ s → s ∈ cMinus) ↔
      gam * Complex.exp (-(lam.im * τ : ℂ) * Complex.I) ∈ stabilityRegion τ lam.re) ∧
    ((∀ s : ℂ, isCharRoot (starRingEnd ℂ lam) (starRingEnd ℂ gam) τ s → s ∈ cMinus) ↔
      gam * Complex.exp (-(lam.im * τ : ℂ) * Complex.I) ∈ stabilityRegion τ lam.re) := by
  have hu := corollary6_part2_unconditional (τ := τ) (lam := lam) (gam := gam) hτ
  rcases eq_or_lt_of_le hat with heq | hlt
  · have hemp : stabilityRegion τ lam.re = ∅ := stabilityRegion_of_le hτ heq.symm.le
    have hnot : ¬ lam.re < 1 / τ := heq.not_lt
    simp only [hnot, false_and, hemp, mem_empty_iff_false] at hu ⊢
    exact hu
  · simp only [hlt, true_and] at hu
    exact hu

end Papers.arxiv_2204_08729
