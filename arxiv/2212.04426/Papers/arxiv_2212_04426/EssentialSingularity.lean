module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04426.SkewProductMap

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Essential Singularities at Infinity of $F$ and Diagonal-Sequence Counterexample

This module proves that every integer-slope point $[m : 1 : 0]$ on the line at infinity (in
particular $[2 : 1 : 0]$ and $[1 : 1 : 0]$) is an essential singularity at infinity for `skewMap`
and formalizes a concrete counterexample to the auxiliary diagonal-sequence argument in Section 1
(lines 76--81) of Ramanpreet Kaur, *Baker domain for a transcendental skew-product*
(`arXiv:2212.04426v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04426.isEssentialSingularityAtInfty_int`,
  `Papers.arxiv_2212_04426.isEssentialSingularityAtInfty_twoOneZero`,
  `Papers.arxiv_2212_04426.isEssentialSingularityAtInfty_oneOneZero`: integer-slope essential
  singularities at infinity for `skewMap`.
* `Papers.arxiv_2212_04426.auxEntireH`,
  `Papers.arxiv_2212_04426.exists_tendsto_auxEntireH_not_tendsto_skewMap`: counterexample to the
  diagonal-sequence step in lines 76--81.

## Source correspondence

* `main.tex`, Section 1 (lines 75--82).

## Formalization notes

* In `arXiv:2212.04426v2`, Section 1, lines 76--81 attempt to verify that $[2 : 1 : 0]$ is an
  essential singularity at infinity for $F$ along $(\zeta_n, 2\zeta_n)$ by picking $\zeta_n \to
  \infty$ with $h(\zeta_n) = (e^{-3\zeta_n} + 3\zeta_n - 1)/(4\zeta_n) \to s/t$ and concluding
  $F(\zeta_n, 2\zeta_n) \to [s : t : 0]$. However, $e^{-4\zeta_n}$ need not be $o(\zeta_n)$ when
  $e^{-3\zeta_n} = O(\zeta_n)$, as witnessed by `exists_tendsto_auxEntireH_not_tendsto_skewMap`.
  The claim itself holds for every integer slope $[m : 1 : 0]$
  (`isEssentialSingularityAtInfty_int`).
-/

public section
noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2212_04426

private lemma tendsto_log_div_nat_add_two :
    Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 2) : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma norm_two_pi_I_mul_nat_add_two (n : ℕ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 2)‖ = 2 * Real.pi * ((n : ℝ) + 2) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have heq : (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, Complex.norm_real, Real.norm_of_nonneg hn]

private lemma complex_log_norm_le_of_mul_norm {z : ℂ} (_hz : z ≠ 0) :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  have h1 : ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  rw [Complex.log_re, Complex.log_im] at h1
  exact h1.trans (by linarith [Complex.abs_arg_le_pi z])

private lemma tendsto_const_mul_inv_nat_add_two (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ c * ((n : ℝ) + 2)⁻¹) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rwa [mul_zero] at h

/-- Every integer-slope point $[m : 1 : 0]$ on the line at infinity is an essential singularity at
infinity for `skewMap`. -/
theorem isEssentialSingularityAtInfty_int (m : ℤ) :
    IsEssentialSingularityAtInfty skewMap (pointAtInfty (m : ℂ) 1 (.inr one_ne_zero)) := by
  rw [isEssentialSingularityAtInfty_iff]
  refine ⟨pointAtInfty_mem_lineAtInfty _ _ _, fun q hq ↦ ?_⟩
  obtain ⟨s, t, hst, rfl⟩ := exists_eq_pointAtInfty hq
  let w : ℕ → ℂ := fun n ↦ 2 * Real.pi * Complex.I * ((n : ℂ) + 2)
  have hw_ne : ∀ n : ℕ, w n ≠ 0 := fun n ↦ by
    apply mul_ne_zero
    · exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    · exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne'
  have hw_inv : Tendsto (fun n ↦ (w n)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n ↦ ‖(w n)⁻¹‖) = fun n : ℕ ↦ (2 * Real.pi * ((n : ℝ) + 2))⁻¹ := by
      funext n
      rw [norm_inv, norm_two_pi_I_mul_nat_add_two]
    rw [hnorm]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by positivity))
  have hskewSnd_w : ∀ n : ℕ, skewSnd (w n) = 2 * w n + 2 := fun n ↦ by
    have hexp : Complex.exp (-2 * w n) = 1 := by
      have harg : -2 * w n = ((-2 * ((n : ℤ) + 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [w]; push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [skewSnd_def]
    rw [hexp]
    ring
  have hskewSnd_ne : ∀ᶠ n in atTop, skewSnd (w n) ≠ 0 := by
    have hnorm_top : Tendsto (fun n ↦ ‖skewSnd (w n)‖) atTop atTop := by
      have hlim : Tendsto (fun n ↦ ‖w n‖) atTop atTop := by
        simp_rw [w, norm_two_pi_I_mul_nat_add_two]
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by positivity)
      have hsub : Tendsto (fun n ↦ 2 * ‖w n‖ - 2) atTop atTop := by
        simpa [sub_eq_add_neg] using (hlim.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono (fun n ↦ ?_) hsub
      rw [hskewSnd_w]
      calc
        2 * ‖w n‖ - 2 = ‖2 * w n‖ - ‖(2 : ℂ)‖ := by simp
        _ ≤ ‖2 * w n + 2‖ := by simpa [sub_neg_eq_add] using norm_sub_norm_le (2 * w n) (-2)
    filter_upwards [hnorm_top (Ioi_mem_atTop 0)] with n hn
    exact norm_pos_iff.mp hn
  have hskewSnd_inv : Tendsto (fun n ↦ (skewSnd (w n))⁻¹) atTop (𝓝 0) := by
    have hdiv : ∀ n : ℕ, (skewSnd (w n))⁻¹ = (w n)⁻¹ / (2 + 2 * (w n)⁻¹) := fun n ↦ by
      rw [hskewSnd_w]
      have hw0 := hw_ne n
      field_simp [hw0]
    have hden : Tendsto (fun n ↦ 2 + 2 * (w n)⁻¹) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hw_inv)
    have hq0 : Tendsto (fun n ↦ (w n)⁻¹ / (2 + 2 * (w n)⁻¹)) atTop (𝓝 (0 / 2)) :=
      hw_inv.div hden two_ne_zero
    rw [zero_div] at hq0
    exact hq0.congr fun n ↦ (hdiv n).symm
  by_cases ht : t = 0
  · subst ht
    have hs : s ≠ 0 := hst.resolve_right (by simp)
    let δ : ℕ → ℂ := fun n ↦ -(((2 * Real.log ((n : ℝ) + 2) : ℝ) : ℂ))
    let u : ℕ → ℂ × ℂ := fun n ↦ ((m : ℂ) * w n + δ n, w n)
    have hδ_div : Tendsto (fun n ↦ δ n / w n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ n : ℕ, ‖δ n / w n‖ =
          (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) / Real.pi := fun n ↦ by
        have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg hn2
        rw [norm_div, norm_two_pi_I_mul_nat_add_two]
        simp only [δ, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity :
          0 ≤ 2 * Real.log ((n : ℝ) + 2))]
        field_simp [Real.pi_ne_zero]
      simp_rw [hnorm]
      simpa using tendsto_log_div_nat_add_two.div_const Real.pi
    have hu_in : Tendsto (fun n ↦ embedCP2 (u n)) atTop
        (𝓝 (pointAtInfty (m : ℂ) 1 (.inr one_ne_zero))) := by
      refine tendsto_embedCP2_pointAtInfty_of_snd one_ne_zero (Eventually.of_forall hw_ne) ?_ hw_inv
      have hrat : ∀ n : ℕ, (u n).1 / (u n).2 = (m : ℂ) + δ n / w n := fun n ↦ by
        dsimp only [u]
        have hw0 := hw_ne n
        field_simp [hw0]
      have hlim : Tendsto (fun n ↦ (m : ℂ) + δ n / w n) atTop (𝓝 ((m : ℂ) / 1)) := by
        simpa [div_one] using tendsto_const_nhds.add hδ_div
      exact hlim.congr fun n ↦ (hrat n).symm
    have hexp_δ : ∀ n : ℕ, Complex.exp (-δ n) = ((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ) := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      dsimp only [δ]
      rw [neg_neg, ← Complex.ofReal_exp, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hn_pos,
        Real.rpow_two]
    have hskewFst_u : ∀ n : ℕ,
        skewFst (u n) = (((n : ℝ) + 2) ^ 2 : ℝ) + ((m : ℂ) + 1) * w n + δ n := fun n ↦ by
      have hexp_z : Complex.exp (-((u n).1 + (u n).2)) = Complex.exp (-δ n) := by
        have harg : -((u n).1 + (u n).2) =
            -δ n + (((-(m + 1) * ((n : ℤ) + 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
          dsimp only [u, w]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [skewFst_def]
      rw [hexp_z, hexp_δ]
      dsimp only [u]
      ring
    have hsq_inv : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun n : ℕ ↦ ‖((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ)⁻¹‖) =
          fun n : ℕ ↦ (((n : ℝ) + 2) ^ 2)⁻¹ := by
        funext n
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm]
      refine tendsto_inv_atTop_zero.comp ?_
      exact (tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hw_sq : Tendsto (fun n : ℕ ↦ w n / (((n : ℝ) + 2) ^ 2 : ℝ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ n : ℕ, ‖w n / (((n : ℝ) + 2) ^ 2 : ℝ)‖ =
          (2 * Real.pi) * ((n : ℝ) + 2)⁻¹ := fun n ↦ by
        rw [norm_div, norm_two_pi_I_mul_nat_add_two, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']
      simp_rw [hnorm]
      exact tendsto_const_mul_inv_nat_add_two (2 * Real.pi)
    have hq_norm : Tendsto (fun n : ℕ ↦ skewFst (u n) / (((n : ℝ) + 2) ^ 2 : ℝ)) atTop (𝓝 1) := by
      have hsplit : ∀ n : ℕ,
          skewFst (u n) / (((n : ℝ) + 2) ^ 2 : ℝ) =
            1 + ((m : ℂ) + 1) * (w n / (((n : ℝ) + 2) ^ 2 : ℝ)) +
              δ n / (((n : ℝ) + 2) ^ 2 : ℝ) := fun n ↦ by
        rw [hskewFst_u]
        have hn0 : ((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < ((n : ℝ) + 2) ^ 2).ne'
        field_simp [hn0]
      have hδ_sq : Tendsto (fun n : ℕ ↦ δ n / (((n : ℝ) + 2) ^ 2 : ℝ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : ∀ n : ℕ, ‖δ n / (((n : ℝ) + 2) ^ 2 : ℝ)‖ =
            2 * ((Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) * ((n : ℝ) + 2)⁻¹) := fun n ↦ by
          have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
          have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg hn2
          rw [norm_div]
          simp only [δ, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity :
            0 ≤ 2 * Real.log ((n : ℝ) + 2)), Real.norm_of_nonneg (by positivity :
            0 ≤ ((n : ℝ) + 2) ^ 2)]
          field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']
        simp_rw [hnorm]
        simpa using tendsto_const_nhds.mul (tendsto_log_div_nat_add_two.mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      have hlim : Tendsto
          (fun n : ℕ ↦ 1 + ((m : ℂ) + 1) * (w n / (((n : ℝ) + 2) ^ 2 : ℝ)) +
            δ n / (((n : ℝ) + 2) ^ 2 : ℝ)) atTop (𝓝 (1 + ((m : ℂ) + 1) * 0 + 0)) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hw_sq)).add hδ_sq
      simpa using hlim.congr fun n ↦ (hsplit n).symm
    have hskewFst_ne : ∀ᶠ n in atTop, skewFst (u n) ≠ 0 := by
      filter_upwards [(Metric.tendsto_nhds.mp hq_norm) (1 / 2) (by norm_num)] with n hn h0
      rw [h0, zero_div, dist_zero_left, norm_one] at hn
      norm_num at hn
    have hskewFst_inv : Tendsto (fun n ↦ (skewFst (u n))⁻¹) atTop (𝓝 0) := by
      have hfac : ∀ n : ℕ, (skewFst (u n))⁻¹ =
          ((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ)⁻¹ / (skewFst (u n) / (((n : ℝ) + 2) ^ 2 : ℝ)) :=
        fun n ↦ by
          have hn0 : ((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (by positivity : (0 : ℝ) < ((n : ℝ) + 2) ^ 2).ne'
          field_simp [hn0]
      have hlim := hsq_inv.div hq_norm one_ne_zero
      rw [zero_div] at hlim
      exact hlim.congr fun n ↦ (hfac n).symm
    have hsnd_div_fst : Tendsto (fun n ↦ skewSnd (w n) / skewFst (u n)) atTop (𝓝 (0 / s)) := by
      have hfac : ∀ n : ℕ, skewSnd (w n) / skewFst (u n) =
          ((2 * (w n / (((n : ℝ) + 2) ^ 2 : ℝ)) + 2 * ((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ)⁻¹)) /
            (skewFst (u n) / (((n : ℝ) + 2) ^ 2 : ℝ)) := fun n ↦ by
        rw [hskewSnd_w]
        have hn0 : ((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < ((n : ℝ) + 2) ^ 2).ne'
        field_simp [hn0]
      have hnum : Tendsto (fun n : ℕ ↦ 2 * (w n / (((n : ℝ) + 2) ^ 2 : ℝ)) +
          2 * ((((n : ℝ) + 2) ^ 2 : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hw_sq).add (tendsto_const_nhds.mul hsq_inv)
      have hlim := hnum.div hq_norm one_ne_zero
      rw [zero_div] at hlim
      rw [zero_div]
      exact hlim.congr fun n ↦ (hfac n).symm
    refine ⟨u, hu_in, ?_⟩
    apply tendsto_embedCP2_pointAtInfty_of_fst hs
    · simpa [skewMap_fst] using hskewFst_ne
    · simpa [skewMap_fst, skewMap_snd, u] using hsnd_div_fst
    · simpa [skewMap_fst] using hskewFst_inv
  · let α : ℂ := s / t - ((m : ℂ) + 1) / 2
    let δ : ℕ → ℂ := fun n ↦ if α = 0 then 0 else -Complex.log (α * (2 * w n))
    let u : ℕ → ℂ × ℂ := fun n ↦ ((m : ℂ) * w n + δ n, w n)
    have hδ_div : Tendsto (fun n ↦ δ n / w n) atTop (𝓝 0) := by
      by_cases hα : α = 0
      · simp [δ, hα]
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound : ∀ᶠ n in atTop,
            ‖δ n / w n‖ ≤ (|Real.log ‖4 * Real.pi * α‖| + Real.log ((n : ℝ) + 2) + Real.pi) /
              (2 * Real.pi * ((n : ℝ) + 2)) := by
          filter_upwards [eventually_ge_atTop (0 : ℕ)] with n _
          have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hmul_ne : α * (2 * w n) ≠ 0 :=
            mul_ne_zero hα (mul_ne_zero two_ne_zero (hw_ne n))
          have hnorm_prod : ‖α * (2 * w n)‖ = ‖4 * Real.pi * α‖ * ((n : ℝ) + 2) := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_two_pi_I_mul_nat_add_two,
              norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le]
            ring
          have hc4 : ‖4 * (Real.pi : ℂ) * α‖ ≠ 0 := by
            rw [norm_ne_zero_iff]
            exact mul_ne_zero
              (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hα
          have hlog_eq : Real.log ‖α * (2 * w n)‖ =
              Real.log ‖4 * Real.pi * α‖ + Real.log ((n : ℝ) + 2) := by
            rw [hnorm_prod, Real.log_mul hc4 hn2.ne']
          have hlog_abs : |Real.log ‖α * (2 * w n)‖| ≤
              |Real.log ‖4 * Real.pi * α‖| + Real.log ((n : ℝ) + 2) := by
            rw [hlog_eq]
            calc
              |Real.log ‖4 * Real.pi * α‖ + Real.log ((n : ℝ) + 2)|
                ≤ |Real.log ‖4 * Real.pi * α‖| + |Real.log ((n : ℝ) + 2)| := abs_add_le _ _
              _ = |Real.log ‖4 * Real.pi * α‖| + Real.log ((n : ℝ) + 2) := by
                  rw [abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2))]
          have hnum_le : ‖δ n‖ ≤
              |Real.log ‖4 * Real.pi * α‖| + Real.log ((n : ℝ) + 2) + Real.pi := by
            dsimp only [δ]
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hα h)), norm_neg]
            exact (complex_log_norm_le_of_mul_norm hmul_ne).trans (by linarith)
          rw [norm_div, norm_two_pi_I_mul_nat_add_two]
          exact div_le_div_of_nonneg_right hnum_le (by positivity)
        have hrhs : Tendsto (fun n : ℕ ↦
            (|Real.log ‖4 * Real.pi * α‖| + Real.log ((n : ℝ) + 2) + Real.pi) /
              (2 * Real.pi * ((n : ℝ) + 2))) atTop (𝓝 0) := by
          have hsplit : ∀ n : ℕ,
              (|Real.log ‖4 * Real.pi * α‖| + Real.log ((n : ℝ) + 2) + Real.pi) /
                (2 * Real.pi * ((n : ℝ) + 2)) =
              ((|Real.log ‖4 * Real.pi * α‖| + Real.pi) / (2 * Real.pi)) * ((n : ℝ) + 2)⁻¹ +
                (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) / (2 * Real.pi) := fun n ↦ by
            field_simp [Real.pi_ne_zero, (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']
            ring
          have h1 := tendsto_const_mul_inv_nat_add_two
            ((|Real.log ‖4 * Real.pi * α‖| + Real.pi) / (2 * Real.pi))
          have h2 : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) / (2 * Real.pi))
              atTop (𝓝 0) := by
            simpa using tendsto_log_div_nat_add_two.div_const (2 * Real.pi)
          have hsum : Tendsto (fun n : ℕ ↦
              ((|Real.log ‖4 * Real.pi * α‖| + Real.pi) / (2 * Real.pi)) * ((n : ℝ) + 2)⁻¹ +
                (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) / (2 * Real.pi)) atTop (𝓝 0) := by
            simpa using h1.add h2
          exact hsum.congr fun n ↦ (hsplit n).symm
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
          (Eventually.of_forall fun n ↦ norm_nonneg _) hbound
    have hu_in : Tendsto (fun n ↦ embedCP2 (u n)) atTop
        (𝓝 (pointAtInfty (m : ℂ) 1 (.inr one_ne_zero))) := by
      refine tendsto_embedCP2_pointAtInfty_of_snd one_ne_zero (Eventually.of_forall hw_ne) ?_ hw_inv
      have hrat : ∀ n : ℕ, (u n).1 / (u n).2 = (m : ℂ) + δ n / w n := fun n ↦ by
        dsimp only [u]
        have hw0 := hw_ne n
        field_simp [hw0]
      have hlim : Tendsto (fun n ↦ (m : ℂ) + δ n / w n) atTop (𝓝 ((m : ℂ) / 1)) := by
        simpa [div_one] using tendsto_const_nhds.add hδ_div
      exact hlim.congr fun n ↦ (hrat n).symm
    have hexp_δ : ∀ n : ℕ, Complex.exp (-δ n) = α * (2 * w n) + (if α = 0 then 1 else 0) := by
      intro n
      by_cases hα : α = 0
      · simp [δ, hα]
      · simp only [δ, hα, ite_false, neg_neg]
        rw [Complex.exp_log (mul_ne_zero hα (mul_ne_zero two_ne_zero (hw_ne n))), add_zero]
    have hratio_out : Tendsto (fun n ↦ skewFst (u n) / skewSnd (w n)) atTop (𝓝 (s / t)) := by
      have hsplit : ∀ n : ℕ,
          skewFst (u n) / skewSnd (w n) =
            (2 * α + (((m : ℂ) + 1) + δ n / w n) +
              (if α = 0 then 1 else 0) * (w n)⁻¹) / (2 + 2 * (w n)⁻¹) := fun n ↦ by
        have hexp_z : Complex.exp (-((u n).1 + (u n).2)) = Complex.exp (-δ n) := by
          have harg : -((u n).1 + (u n).2) =
              -δ n + (((-(m + 1) * ((n : ℤ) + 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
            dsimp only [u, w]; push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hf : skewFst (u n) = Complex.exp (-δ n) + ((m : ℂ) + 1) * w n + δ n := by
          rw [skewFst_def]
          dsimp only [u]
          rw [hexp_z]
          ring
        rw [hf, hexp_δ, hskewSnd_w]
        have hw0 := hw_ne n
        field_simp [hw0]
        ring
      have hnum : Tendsto (fun n : ℕ ↦
          2 * α + (((m : ℂ) + 1) + δ n / w n) + (if α = 0 then 1 else 0) * (w n)⁻¹) atTop
          (𝓝 (2 * α + ((m : ℂ) + 1))) := by
        have h1 : Tendsto (fun n : ℕ ↦ 2 * α + (((m : ℂ) + 1) + δ n / w n)) atTop
            (𝓝 (2 * α + ((m : ℂ) + 1))) := by
          simpa using (tendsto_const_nhds.add hδ_div).const_add (2 * α)
        have h2 : Tendsto (fun n : ℕ ↦ (if α = 0 then (1 : ℂ) else 0) * (w n)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := if α = 0 then (1 : ℂ) else 0)).mul hw_inv
        simpa using h1.add h2
      have hden : Tendsto (fun n ↦ 2 + 2 * (w n)⁻¹) atTop (𝓝 2) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hw_inv)
      have hdiv_lim := hnum.div hden two_ne_zero
      have hval : (2 * α + ((m : ℂ) + 1)) / 2 = s / t := by
        dsimp only [α]
        field_simp [ht]
        ring
      rw [hval] at hdiv_lim
      exact hdiv_lim.congr fun n ↦ (hsplit n).symm
    refine ⟨u, hu_in, ?_⟩
    apply tendsto_embedCP2_pointAtInfty_of_snd ht
    · simpa [skewMap_snd, u] using hskewSnd_ne
    · simpa [skewMap_fst, skewMap_snd, u] using hratio_out
    · simpa [skewMap_snd, u] using hskewSnd_inv

/-- `[2 : 1 : 0]` is an essential singularity at infinity for `skewMap`. -/
theorem isEssentialSingularityAtInfty_twoOneZero :
    IsEssentialSingularityAtInfty skewMap twoOneZero := by
  simpa [twoOneZero_eq_pointAtInfty (.inr one_ne_zero)] using isEssentialSingularityAtInfty_int 2

/-- `[1 : 1 : 0]` is an essential singularity at infinity for `skewMap`. -/
theorem isEssentialSingularityAtInfty_oneOneZero :
    IsEssentialSingularityAtInfty skewMap oneOneZero := by
  simpa [oneOneZero_eq_pointAtInfty (.inr one_ne_zero)] using isEssentialSingularityAtInfty_int 1

/-- The auxiliary function $h(\zeta) = (e^{-3\zeta} + 3\zeta - 1) / (4\zeta)$ used in Section 1 of
the paper (extended by $0$ at $\zeta = 0$). -/
def auxEntireH (ζ : ℂ) : ℂ :=
  if ζ = 0 then 0 else (Complex.exp (-3 * ζ) + 3 * ζ - 1) / (4 * ζ)

/-- Explicit counterexample showing that the diagonal sequence $(\zeta_n, 2\zeta_n)$ in lines
76--81 of the paper need not satisfy $F(\zeta_n, 2\zeta_n) \to [s : t : 0]$ when $h(\zeta_n) \to
s / t$: for $(s, t) = (7, 4)$, there exists a sequence $\zeta_n \to \infty$ with
`auxEntireH (ζ n) → 7 / 4`, yet `embedCP2 (skewMap (ζ n, 2 * ζ n))` converges to `[0 : 1 : 0]`
rather than `[7 : 4 : 0]`. -/
theorem exists_tendsto_auxEntireH_not_tendsto_skewMap :
    ∃ ζ : ℕ → ℂ,
      Tendsto (fun n ↦ ‖ζ n‖) atTop atTop ∧
      Tendsto (fun n ↦ auxEntireH (ζ n)) atTop (𝓝 (7 / 4 : ℂ)) ∧
      ¬ Tendsto (fun n ↦ embedCP2 (skewMap (ζ n, 2 * ζ n))) atTop
          (𝓝 (pointAtInfty 7 4 (Or.inr (by norm_num)))) := by
  let a : ℕ → ℂ := fun n ↦ (8 * Real.pi * ((n : ℝ) + 2) / 3 : ℝ) * Complex.I
  let ζ : ℕ → ℂ := fun n ↦ (2 * Real.pi * Complex.I * ((n : ℂ) + 2) - Complex.log (a n)) / 3
  have ha_ne : ∀ n : ℕ, a n ≠ 0 := fun n ↦ by
    apply mul_ne_zero _ Complex.I_ne_zero
    exact_mod_cast (by positivity : (0 : ℝ) < 8 * Real.pi * ((n : ℝ) + 2) / 3).ne'
  have hnorm_a : ∀ n : ℕ, ‖a n‖ = 8 * Real.pi * ((n : ℝ) + 2) / 3 := fun n ↦ by
    dsimp only [a]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 8 * Real.pi * ((n : ℝ) + 2) / 3),
      Complex.norm_I, mul_one]
  have ha_norm_top : Tendsto (fun n ↦ ‖a n‖) atTop atTop := by
    simp_rw [hnorm_a]
    exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (by positivity)).atTop_div_const (by norm_num)
  have hexp_3 : ∀ n : ℕ, Complex.exp (-3 * ζ n) = a n := fun n ↦ by
    have harg : -3 * ζ n =
        ((-((n : ℤ) + 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Complex.log (a n) := by
      dsimp only [ζ]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_log (ha_ne n)]
  have hlog_div : Tendsto (fun n ↦ Complex.log (a n) / (n + 2 : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ n in atTop,
        ‖Complex.log (a n) / ((n : ℂ) + 2)‖ ≤
          (|Real.log (8 * Real.pi / 3)| + Real.log ((n : ℝ) + 2) + Real.pi) /
            ((n : ℝ) + 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℕ)] with n _
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hc0 : (8 * Real.pi / 3 : ℝ) ≠ 0 := by positivity
      have hnorm_eq : ‖a n‖ = (8 * Real.pi / 3) * ((n : ℝ) + 2) := by
        rw [hnorm_a]; ring
      have hlog_abs : |Real.log ‖a n‖| ≤ |Real.log (8 * Real.pi / 3)| + Real.log ((n : ℝ) + 2) := by
        rw [hnorm_eq, Real.log_mul hc0 hn2.ne']
        calc
          |Real.log (8 * Real.pi / 3) + Real.log ((n : ℝ) + 2)|
            ≤ |Real.log (8 * Real.pi / 3)| + |Real.log ((n : ℝ) + 2)| := abs_add_le _ _
          _ = |Real.log (8 * Real.pi / 3)| + Real.log ((n : ℝ) + 2) := by
              rw [abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2))]
      have hnum : ‖Complex.log (a n)‖ ≤
          |Real.log (8 * Real.pi / 3)| + Real.log ((n : ℝ) + 2) + Real.pi :=
        (complex_log_norm_le_of_mul_norm (ha_ne n)).trans (by linarith)
      have hden : ‖((n : ℂ) + 2)‖ = (n : ℝ) + 2 := by
        have heq : (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [heq, Complex.norm_real, Real.norm_of_nonneg hn2.le]
      rw [norm_div, hden]
      exact div_le_div_of_nonneg_right hnum hn2.le
    have hrhs : Tendsto (fun n : ℕ ↦
        (|Real.log (8 * Real.pi / 3)| + Real.log ((n : ℝ) + 2) + Real.pi) /
          ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hsplit : ∀ n : ℕ,
          (|Real.log (8 * Real.pi / 3)| + Real.log ((n : ℝ) + 2) + Real.pi) / ((n : ℝ) + 2) =
          (|Real.log (8 * Real.pi / 3)| + Real.pi) * ((n : ℝ) + 2)⁻¹ +
            Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2) := fun n ↦ by
        field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']
        ring
      have h1 := tendsto_const_mul_inv_nat_add_two (|Real.log (8 * Real.pi / 3)| + Real.pi)
      have hsum : Tendsto (fun n : ℕ ↦
          (|Real.log (8 * Real.pi / 3)| + Real.pi) * ((n : ℝ) + 2)⁻¹ +
            Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using h1.add tendsto_log_div_nat_add_two
      exact hsum.congr fun n ↦ (hsplit n).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun n ↦ norm_nonneg _) hbound
  have hζ_div_n :
      Tendsto (fun n ↦ ζ n / ((n : ℂ) + 2)) atTop (𝓝 (2 * Real.pi * Complex.I / 3)) := by
    have hsplit : ∀ n : ℕ,
        ζ n / ((n : ℂ) + 2) = 2 * Real.pi * Complex.I / 3 - Complex.log (a n) / ((n : ℂ) + 2) / 3 :=
      fun n ↦ by
        dsimp only [ζ]
        have hn0 : (n : ℂ) + 2 ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne'
        field_simp [hn0]
    have hlim : Tendsto (fun n ↦
        2 * Real.pi * Complex.I / 3 - Complex.log (a n) / ((n : ℂ) + 2) / 3) atTop
        (𝓝 (2 * Real.pi * Complex.I / 3)) := by
      simpa using tendsto_const_nhds.sub (hlog_div.div_const 3)
    exact hlim.congr fun n ↦ (hsplit n).symm
  have hζ_norm_top : Tendsto (fun n ↦ ‖ζ n‖) atTop atTop := by
    have hmul : Tendsto (fun n : ℕ ↦ ‖ζ n / ((n : ℂ) + 2)‖ * ((n : ℝ) + 2)) atTop atTop := by
      refine Tendsto.pos_mul_atTop (norm_pos_iff.mpr ?_) hζ_div_n.norm
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
    refine hmul.congr fun n ↦ ?_
    have hden : ‖((n : ℂ) + 2)‖ = (n : ℝ) + 2 := by
      have heq : (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_div, hden, div_mul_cancel₀ _ (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']
  have hζ_ne : ∀ᶠ n in atTop, ζ n ≠ 0 := by
    filter_upwards [hζ_norm_top (Ioi_mem_atTop 0)] with n hn
    exact norm_pos_iff.mp hn
  have hζ_inv : Tendsto (fun n ↦ (ζ n)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_inv]
    exact tendsto_inv_atTop_zero.comp hζ_norm_top
  have ha_div_ζ : Tendsto (fun n ↦ a n / (4 * ζ n)) atTop (𝓝 1) := by
    have hfac : ∀ n : ℕ, a n / (4 * ζ n) =
        (2 * Real.pi * Complex.I / 3) / (ζ n / ((n : ℂ) + 2)) := fun n ↦ by
      dsimp only [a]
      have hn0 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne'
      push_cast
      field_simp [hn0]
      ring
    let c₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I / 3
    have hc_ne : c₀ ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
    have hlim : Tendsto (fun n ↦ c₀ / (ζ n / ((n : ℂ) + 2))) atTop (𝓝 (c₀ / c₀)) :=
      (tendsto_const_nhds (x := c₀)).div hζ_div_n hc_ne
    rw [div_self hc_ne] at hlim
    exact hlim.congr fun n ↦ (hfac n).symm
  have haux_lim : Tendsto (fun n ↦ auxEntireH (ζ n)) atTop (𝓝 (7 / 4 : ℂ)) := by
    have hev : ∀ᶠ n in atTop,
        auxEntireH (ζ n) = a n / (4 * ζ n) + 3 / 4 - (ζ n)⁻¹ / 4 := by
      filter_upwards [hζ_ne] with n hn
      dsimp only [auxEntireH]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h)), hexp_3]
      field_simp [hn]
    have hlim : Tendsto (fun n ↦ a n / (4 * ζ n) + 3 / 4 - (ζ n)⁻¹ / 4) atTop (𝓝 (7 / 4 : ℂ)) := by
      have h1 := (ha_div_ζ.add (tendsto_const_nhds (x := (3 / 4 : ℂ)))).sub (hζ_inv.div_const 4)
      have hval : (1 : ℂ) + 3 / 4 - 0 / 4 = 7 / 4 := by norm_num
      rwa [hval] at h1
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  refine ⟨ζ, hζ_norm_top, haux_lim, fun hbad ↦ ?_⟩
  obtain ⟨_, hrat, _, _⟩ :=
    tendsto_embedCP2_pointAtInfty_imp_snd (p := 7) (q := 4) (by norm_num) hbad
  have hfst : ∀ n : ℕ, skewFst (ζ n, 2 * ζ n) = a n + 3 * ζ n := fun n ↦ by
    rw [skewFst_def]
    have harg : -(ζ n + 2 * ζ n) = -3 * ζ n := by ring
    rw [harg, hexp_3]
    ring
  have hsnd_exp_norm : ∀ n : ℕ, ‖Complex.exp (-4 * ζ n)‖ = ‖a n‖ ^ (4 / 3 : ℝ) := fun n ↦ by
    have hre : (-4 * ζ n).re = (4 / 3 : ℝ) * Real.log ‖a n‖ := by
      have hζre : (ζ n).re = -(Real.log ‖a n‖) / 3 := by
        dsimp only [ζ]
        have h1 : (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 2) - Complex.log (a n)).re =
            -Real.log ‖a n‖ := by
          have hpure : (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 2)).re = 0 := by
            simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          simp [hpure, Complex.log_re]
        rw [Complex.div_ofNat_re, h1]
      have h4 : (-4 * ζ n).re = -4 * (ζ n).re := by simp [Complex.mul_re]
      rw [h4, hζre]
      ring
    rw [Complex.norm_exp, hre, mul_comm, Real.rpow_def_of_pos (norm_pos_iff.mpr (ha_ne n))]
  have hfst_div_a : Tendsto (fun n ↦ skewFst (ζ n, 2 * ζ n) / a n) atTop (𝓝 (7 / 4 : ℂ)) := by
    have hsplit : ∀ n : ℕ, skewFst (ζ n, 2 * ζ n) / a n = 1 + (3 / 4) * (4 * ζ n / a n) :=
      fun n ↦ by
        rw [hfst]
        have ha0 := ha_ne n
        field_simp [ha0]
    have hinv_a : Tendsto (fun n ↦ 4 * ζ n / a n) atTop (𝓝 1) := by
      have heq : ∀ n : ℕ, 4 * ζ n / a n = (a n / (4 * ζ n))⁻¹ := fun n ↦ by
        rw [inv_div]
      simpa using (ha_div_ζ.inv₀ one_ne_zero).congr fun n ↦ (heq n).symm
    have hlim : Tendsto (fun n ↦ (1 : ℂ) + (3 / 4 : ℂ) * (4 * ζ n / a n)) atTop
        (𝓝 ((1 : ℂ) + (3 / 4 : ℂ) * 1)) :=
      (tendsto_const_nhds (x := (1 : ℂ))).add
        ((tendsto_const_nhds (x := (3 / 4 : ℂ))).mul hinv_a)
    have hval : (1 : ℂ) + (3 / 4 : ℂ) * 1 = 7 / 4 := by norm_num
    rw [hval] at hlim
    exact hlim.congr fun n ↦ (hsplit n).symm
  have hsnd_div_exp : Tendsto (fun n ↦ skewSnd (2 * ζ n) / Complex.exp (-4 * ζ n)) atTop (𝓝 1) := by
    have hsplit : ∀ n : ℕ,
        skewSnd (2 * ζ n) / Complex.exp (-4 * ζ n) =
          1 + (4 * ζ n + 1) / Complex.exp (-4 * ζ n) := fun n ↦ by
      rw [skewSnd_def]
      have harg : -2 * (2 * ζ n) = -4 * ζ n := by ring
      rw [harg]
      have hexp0 : Complex.exp (-4 * ζ n) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hexp0]
      ring
    have hsmall : Tendsto (fun n ↦ (4 * ζ n + 1) / Complex.exp (-4 * ζ n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : ∀ᶠ n in atTop,
          ‖(4 * ζ n + 1) / Complex.exp (-4 * ζ n)‖ ≤
            (‖4 * ζ n / a n‖ + ‖a n‖⁻¹) * ‖a n‖ ^ (-(1 / 3 : ℝ)) := by
        filter_upwards [ha_norm_top (Ioi_mem_atTop 1)] with n hn
        have hpos : 0 < ‖a n‖ := lt_trans zero_lt_one hn
        have hrpow : ‖a n‖ / ‖a n‖ ^ (4 / 3 : ℝ) = ‖a n‖ ^ (-(1 / 3 : ℝ)) := by
          have hexp : (1 : ℝ) - 4 / 3 = -(1 / 3 : ℝ) := by norm_num
          calc
            ‖a n‖ / ‖a n‖ ^ (4 / 3 : ℝ) = ‖a n‖ ^ (1 : ℝ) / ‖a n‖ ^ (4 / 3 : ℝ) := by
              rw [Real.rpow_one]
            _ = ‖a n‖ ^ ((1 : ℝ) - 4 / 3) := (Real.rpow_sub hpos 1 (4 / 3)).symm
            _ = ‖a n‖ ^ (-(1 / 3 : ℝ)) := by rw [hexp]
        rw [norm_div, hsnd_exp_norm]
        calc
          ‖4 * ζ n + 1‖ / ‖a n‖ ^ (4 / 3 : ℝ)
            ≤ (‖4 * ζ n‖ + 1) / ‖a n‖ ^ (4 / 3 : ℝ) := by
                gcongr
                simpa using norm_add_le (4 * ζ n) 1
          _ = ((‖4 * ζ n‖ + 1) / ‖a n‖) * (‖a n‖ / ‖a n‖ ^ (4 / 3 : ℝ)) := by
                field_simp [hpos.ne']
          _ = (‖4 * ζ n / a n‖ + ‖a n‖⁻¹) * ‖a n‖ ^ (-(1 / 3 : ℝ)) := by
                rw [norm_div, hrpow, add_div, one_div]
      have hinv_a : Tendsto (fun n ↦ ‖4 * ζ n / a n‖) atTop (𝓝 1) := by
        have hlim : Tendsto (fun n ↦ 4 * ζ n / a n) atTop (𝓝 1) := by
          have heq : ∀ n : ℕ, 4 * ζ n / a n = (a n / (4 * ζ n))⁻¹ := fun n ↦ by rw [inv_div]
          simpa using (ha_div_ζ.inv₀ one_ne_zero).congr fun n ↦ (heq n).symm
        simpa using hlim.norm
      have ha_inv : Tendsto (fun n ↦ ‖a n‖⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ha_norm_top
      have hrpow_zero : Tendsto (fun n ↦ ‖a n‖ ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp ha_norm_top
      have hrhs : Tendsto (fun n ↦ (‖4 * ζ n / a n‖ + ‖a n‖⁻¹) * ‖a n‖ ^ (-(1 / 3 : ℝ)))
          atTop (𝓝 0) := by
        simpa using (hinv_a.add ha_inv).mul hrpow_zero
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Eventually.of_forall fun n ↦ norm_nonneg _) h1
    have hlim : Tendsto (fun n ↦ 1 + (4 * ζ n + 1) / Complex.exp (-4 * ζ n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hsmall
    exact hlim.congr fun n ↦ (hsplit n).symm
  have ha_div_exp : Tendsto (fun n ↦ a n / Complex.exp (-4 * ζ n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ n in atTop, ‖a n / Complex.exp (-4 * ζ n)‖ = ‖a n‖ ^ (-(1 / 3 : ℝ)) := by
      filter_upwards [ha_norm_top (Ioi_mem_atTop 0)] with n hn
      have hpos : 0 < ‖a n‖ := hn
      have hexp : (1 : ℝ) - 4 / 3 = -(1 / 3 : ℝ) := by norm_num
      rw [norm_div, hsnd_exp_norm]
      calc
        ‖a n‖ / ‖a n‖ ^ (4 / 3 : ℝ) = ‖a n‖ ^ (1 : ℝ) / ‖a n‖ ^ (4 / 3 : ℝ) := by
          rw [Real.rpow_one]
        _ = ‖a n‖ ^ ((1 : ℝ) - 4 / 3) := (Real.rpow_sub hpos 1 (4 / 3)).symm
        _ = ‖a n‖ ^ (-(1 / 3 : ℝ)) := by rw [hexp]
    exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp ha_norm_top).congr'
      (hnorm.mono fun _ h ↦ h.symm)
  have hrat_zero : Tendsto (fun n ↦ (skewMap (ζ n, 2 * ζ n)).1 / (skewMap (ζ n, 2 * ζ n)).2)
      atTop (𝓝 0) := by
    have hfac : ∀ n : ℕ,
        (skewMap (ζ n, 2 * ζ n)).1 / (skewMap (ζ n, 2 * ζ n)).2 =
          ((skewFst (ζ n, 2 * ζ n) / a n) * (a n / Complex.exp (-4 * ζ n))) /
            (skewSnd (2 * ζ n) / Complex.exp (-4 * ζ n)) := fun n ↦ by
      simp only [skewMap_fst, skewMap_snd]
      have ha0 := ha_ne n
      have hexp0 : Complex.exp (-4 * ζ n) ≠ 0 := Complex.exp_ne_zero _
      field_simp [ha0, hexp0]
    have hlim := ((hfst_div_a.mul ha_div_exp).div hsnd_div_exp one_ne_zero)
    have hval : ((7 / 4 : ℂ) * 0) / 1 = 0 := by norm_num
    rw [hval] at hlim
    exact hlim.congr fun n ↦ (hfac n).symm
  have heq : (7 / 4 : ℂ) = 0 := tendsto_nhds_unique hrat hrat_zero
  norm_num at heq

end Papers.arxiv_2212_04426
