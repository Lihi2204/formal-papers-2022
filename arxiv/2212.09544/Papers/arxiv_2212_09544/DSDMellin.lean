module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Convolution
public import Papers.arxiv_2212_09544.DSDIntegralEq

import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Mellin Transform Factorization of the DSD Prior

Formalizes the Mellin transforms of `Gamma(α̃, β̃)` and `dsdPDFReal` and their multiplicative
convolution factorization (`\eqref{eq:mellin_rel}`, `3_Balanced_priors.tex` line 156) from
Gardini, Greco, and Trivisano (`arXiv:2212.09544v1`) under standard Lean axioms.

## Main results

* `hasMellin_gammaPDFReal`, `hasMellin_dsdPDFReal`,
  `mellin_mellinMulConv_gammaPDFReal_dsdPDFReal`: Mellin transform identities for Theorem 3.1
  (`thm:balpri`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

/-- Mellin transform of the Gamma density `Gamma(α̃, β̃)` on `1 - α̃ < Re(z)`
(`\eqref{eq:mellin_gamma}`). -/
theorem hasMellin_gammaPDFReal
    {αTilde βTilde : ℝ} (hβT : 0 < βTilde)
    {z : ℂ} (hz : 1 - αTilde < z.re) :
    HasMellin (fun s : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde s : ℂ)) z
      ((βTilde : ℂ) ^ (1 - z) * Complex.Gamma ((αTilde : ℂ) + z - 1) /
        Complex.Gamma (αTilde : ℂ)) := by
  have ha_re : 0 < ((αTilde : ℂ) + z - 1).re := by simp; linarith
  have hβ_ne : (βTilde : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβT.ne'
  have hint_base : IntegrableOn
      (fun s : ℝ ↦ (s : ℂ) ^ (((αTilde : ℂ) + z - 1) - 1) *
        Complex.exp (-((βTilde : ℝ) * (s : ℝ)))) (Ioi 0) := by
    refine Integrable.mono' (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha_re hβT)
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0, Complex.norm_exp]
    simp [Complex.sub_re, Complex.add_re]
  have hcongr : EqOn
      (fun s : ℝ ↦ (s : ℂ) ^ (z - 1) • (ProbabilityTheory.gammaPDFReal αTilde βTilde s : ℂ))
      (fun s : ℝ ↦ ((βTilde : ℂ) ^ (αTilde : ℂ) / Complex.Gamma (αTilde : ℂ)) *
        ((s : ℂ) ^ (((αTilde : ℂ) + z - 1) - 1) *
          Complex.exp (-((βTilde : ℝ) * (s : ℝ))))) (Ioi 0) := by
    intro s hs; dsimp only; have hs0 : 0 < s := hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hs0.le]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_cpow hβT.le, Complex.ofReal_cpow hs0.le,
      ← Complex.Gamma_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
    have hspow : (s : ℂ) ^ (z - 1) * (s : ℂ) ^ ((αTilde : ℂ) - 1) =
        (s : ℂ) ^ (((αTilde : ℂ) + z - 1) - 1) := by
      rw [← Complex.cpow_add _ _ hs_ne]; congr 1; ring
    calc (s : ℂ) ^ (z - 1) * ((βTilde : ℂ) ^ (αTilde : ℂ) / Complex.Gamma (αTilde : ℂ) *
          (s : ℂ) ^ ((αTilde : ℂ) - 1) * Complex.exp (-((βTilde : ℂ) * (s : ℂ))))
        = ((βTilde : ℂ) ^ (αTilde : ℂ) / Complex.Gamma (αTilde : ℂ)) *
            (((s : ℂ) ^ (z - 1) * (s : ℂ) ^ ((αTilde : ℂ) - 1)) *
              Complex.exp (-((βTilde : ℝ) * (s : ℝ)))) := by ring
      _ = _ := by rw [hspow]
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent]
    exact IntegrableOn.congr_fun (hint_base.const_mul _) hcongr.symm measurableSet_Ioi
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      Complex.integral_cpow_mul_exp_neg_mul_Ioi ha_re hβT]
    have h1β : (1 / (βTilde : ℂ)) ^ ((αTilde : ℂ) + z - 1) =
        (βTilde : ℂ) ^ (-((αTilde : ℂ) + z - 1)) := by
      rw [one_div, Complex.inv_cpow _ _
        (by rw [Complex.arg_ofReal_of_nonneg hβT.le]; exact Real.pi_pos.ne), Complex.cpow_neg]
    have hβpow : (βTilde : ℂ) ^ (αTilde : ℂ) * (βTilde : ℂ) ^ (-((αTilde : ℂ) + z - 1)) =
        (βTilde : ℂ) ^ (1 - z) := by
      rw [← Complex.cpow_add _ _ hβ_ne]; congr 1; ring
    rw [h1β]
    calc ((βTilde : ℂ) ^ (αTilde : ℂ) / Complex.Gamma (αTilde : ℂ)) *
          ((βTilde : ℂ) ^ (-((αTilde : ℂ) + z - 1)) * Complex.Gamma ((αTilde : ℂ) + z - 1))
        = ((βTilde : ℂ) ^ (αTilde : ℂ) * (βTilde : ℂ) ^ (-((αTilde : ℂ) + z - 1))) *
            Complex.Gamma ((αTilde : ℂ) + z - 1) / Complex.Gamma (αTilde : ℂ) := by ring
      _ = _ := by rw [hβpow]

/-- **Mellin transform of the DSD prior density** across its strip of analyticity
`max (1 - p) (1 - α) < Re(z) < 1 + q` (Section 3.2, `3_Balanced_priors.tex` line 156). -/
theorem hasMellin_dsdPDFReal
    {α β αTilde βTilde b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde)
    {z : ℂ} (hz_bot : max (1 - p) (1 - α) < z.re) (hz_top : z.re < 1 + q) :
    HasMellin (fun s : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q s : ℂ)) z
      (((b * βTilde / β : ℝ) : ℂ) ^ (z - 1) *
        ((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ) *
        Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
        Complex.Gamma ((q : ℂ) - z + 1) / Complex.Gamma ((αTilde : ℂ) + z - 1)) := by
  have hconv : MellinConvergent (fun s : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q s : ℂ)) z := by
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (measurable_dsdPDFReal _ _ _ _ _ _ _).aestronglyMeasurable)]
    refine (integrableOn_rpow_mul_dsdPDFReal hα hβ hαT hβT hb hp hq hz_bot hz_top).congr_fun
      (fun s _ ↦ ?_) measurableSet_Ioi
    rw [Complex.norm_real, Real.norm_of_nonneg (dsdPDFReal_nonneg hpαT s)]
  refine ⟨hconv, ?_⟩
  let S : Set ℂ := {w : ℂ | max (1 - p) (1 - α) < w.re ∧ w.re < 1 + q}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hS_conv : Convex ℝ S := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  let F : ℂ → ℂ := mellin (fun s : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q s : ℂ))
  let G : ℂ → ℂ := fun w ↦
    ((b * βTilde / β : ℝ) : ℂ) ^ (w - 1) *
      ((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ) *
      Complex.Gamma ((α : ℂ) + w - 1) * Complex.Gamma ((p : ℂ) + w - 1) *
      Complex.Gamma ((q : ℂ) - w + 1) / Complex.Gamma ((αTilde : ℂ) + w - 1)
  have hF_ana : AnalyticOnNhd ℂ F S := by
    rw [Complex.analyticOnNhd_iff_differentiableOn hS_open]
    intro w hw
    let d_bot : ℝ := w.re - max (1 - p) (1 - α)
    let d_top : ℝ := (1 + q) - w.re
    have hd_bot : 0 < d_bot := sub_pos.mpr hw.1
    have hd_top : 0 < d_top := sub_pos.mpr hw.2
    let r : ℝ := min (d_bot / 3) (d_top / 3)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    let σ₁ : ℝ := w.re - 2 * r
    let σ₂ : ℝ := w.re + 2 * r
    have hσ₁_bot : max (1 - p) (1 - α) < σ₁ := by
      have : r ≤ d_bot / 3 := min_le_left _ _; dsimp only [σ₁, d_bot] at *; linarith
    have hσ₂_top : σ₂ < 1 + q := by
      have : r ≤ d_top / 3 := min_le_right _ _; dsimp only [σ₂, d_top] at *; linarith
    let bound : ℝ → ℝ := fun t ↦
      r⁻¹ * (t ^ (σ₁ - 1) * dsdPDFReal α β αTilde βTilde b p q t +
        t ^ (σ₂ - 1) * dsdPDFReal α β αTilde βTilde b p q t)
    have hbound_int : IntegrableOn bound (Ioi 0) :=
      ((integrableOn_rpow_mul_dsdPDFReal hα hβ hαT hβT hb hp hq hσ₁_bot
          (by linarith [show σ₁ < σ₂ by dsimp only [σ₁, σ₂]; linarith])).add
        (integrableOn_rpow_mul_dsdPDFReal hα hβ hαT hβT hb hp hq
          (by linarith [show σ₁ < σ₂ by dsimp only [σ₁, σ₂]; linarith]) hσ₂_top)).const_mul r⁻¹
    have hmeas : ∀ y : ℂ, AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (y - 1) * (dsdPDFReal α β αTilde βTilde b p q t : ℂ))
        (volume.restrict (Ioi 0)) := fun y ↦
      AEStronglyMeasurable.mul
        (f := fun t : ℝ ↦ (t : ℂ) ^ (y - 1))
        (g := fun t : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q t : ℂ))
        ((continuousOn_of_forall_continuousAt fun t (ht : t ∈ Ioi 0) ↦
          Complex.continuousAt_ofReal_cpow_const t (y - 1)
            (Or.inr (ne_of_gt ht))).aestronglyMeasurable
          (μ := volume) measurableSet_Ioi)
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (measurable_dsdPDFReal _ _ _ _ _ _ _).aestronglyMeasurable)
    have hF_int : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * (dsdPDFReal α β αTilde βTilde b p q t : ℂ))
        (Ioi 0) := by
      simp only [← smul_eq_mul]
      rw [mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (measurable_dsdPDFReal _ _ _ _ _ _ _).aestronglyMeasurable)]
      refine (integrableOn_rpow_mul_dsdPDFReal hα hβ hαT hβT hb hp hq hw.1 hw.2).congr_fun
        (fun s _ ↦ ?_) measurableSet_Ioi
      rw [Complex.norm_real, Real.norm_of_nonneg (dsdPDFReal_nonneg hpαT s)]
    have hmeas' : AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * (Real.log t : ℂ) *
          (dsdPDFReal α β αTilde βTilde b p q t : ℂ)) (volume.restrict (Ioi 0)) :=
      ((continuousOn_of_forall_continuousAt fun t ht ↦
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))).mul
        (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono
          (subset_compl_singleton_iff.mpr self_notMem_Ioi)))).aestronglyMeasurable
        measurableSet_Ioi |>.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (measurable_dsdPDFReal _ _ _ _ _ _ _).aestronglyMeasurable)
    have hdom : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        ∀ y ∈ Metric.ball w r,
          ‖(t : ℂ) ^ (y - 1) * (Real.log t : ℂ) *
            (dsdPDFReal α β αTilde βTilde b p q t : ℂ)‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      have ht0 : 0 < t := ht
      have hy_re : |y.re - w.re| ≤ r := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (y - w)).trans
          (by simpa [Metric.mem_ball, dist_eq_norm] using hy : ‖y - w‖ < r).le
      obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp hy_re
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (dsdPDFReal_nonneg hpαT t)]
      simp only [Complex.sub_re, Complex.one_re]; dsimp only [bound]
      have hlog_le : t ^ (y.re - 1) * |Real.log t| ≤
          r⁻¹ * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) := by
        rcases le_or_gt 1 t with ht1 | ht1
        · have hlog1 : |Real.log t| ≤ r⁻¹ * t ^ r := by
            rw [abs_of_nonneg (Real.log_nonneg ht1)]
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 r)
            rw [Real.log_rpow ht0] at h1; rw [le_inv_mul_iff₀ hr]; linarith
          have hpow1 : t ^ (y.re - 1) * t ^ r ≤ t ^ (σ₂ - 1) := by
            rw [← Real.rpow_add ht0]
            exact Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp only [σ₂]; linarith)
          calc t ^ (y.re - 1) * |Real.log t|
              ≤ t ^ (y.re - 1) * (r⁻¹ * t ^ r) := by gcongr
            _ = r⁻¹ * (t ^ (y.re - 1) * t ^ r) := by ring
            _ ≤ r⁻¹ * t ^ (σ₂ - 1) := by gcongr
            _ ≤ r⁻¹ * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) := by
                gcongr; linarith [Real.rpow_pos_of_pos ht0 (σ₁ - 1)]
        · have hlog2 : |Real.log t| ≤ r⁻¹ * t ^ (-r) := by
            rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1.le)]
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (-r))
            rw [Real.log_rpow ht0] at h1; rw [le_inv_mul_iff₀ hr]; linarith
          have hpow2 : t ^ (y.re - 1) * t ^ (-r) ≤ t ^ (σ₁ - 1) := by
            rw [← Real.rpow_add ht0]
            exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by dsimp only [σ₁]; linarith)
          calc t ^ (y.re - 1) * |Real.log t|
              ≤ t ^ (y.re - 1) * (r⁻¹ * t ^ (-r)) := by gcongr
            _ = r⁻¹ * (t ^ (y.re - 1) * t ^ (-r)) := by ring
            _ ≤ r⁻¹ * t ^ (σ₁ - 1) := by gcongr
            _ ≤ r⁻¹ * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) := by
                gcongr; linarith [Real.rpow_pos_of_pos ht0 (σ₂ - 1)]
      calc t ^ (y.re - 1) * |Real.log t| * dsdPDFReal α β αTilde βTilde b p q t
          ≤ r⁻¹ * (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * dsdPDFReal α β αTilde βTilde b p q t := by
            gcongr; exact dsdPDFReal_nonneg hpαT t
        _ = _ := by ring
    have hderiv : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        ∀ y ∈ Metric.ball w r,
          HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (u - 1) * (dsdPDFReal α β αTilde βTilde b p q t : ℂ))
            ((t : ℂ) ^ (y - 1) * (Real.log t : ℂ) *
              (dsdPDFReal α β αTilde βTilde b p q t : ℂ)) y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      have u1 : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (u - 1))
          ((t : ℂ) ^ (y - 1) * (Real.log t : ℂ)) y := by
        convert ((hasDerivAt_id' y).sub_const 1).const_cpow (Or.inl ht') using 1
        rw [Complex.ofReal_log (le_of_lt ht)]; ring
      exact u1.mul_const _
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hr)
      (Eventually.of_forall hmeas) hF_int hmeas' hdom hbound_int hderiv
    have hF_eq : F = fun u : ℂ ↦ ∫ t : ℝ in Ioi 0,
        (t : ℂ) ^ (u - 1) * (dsdPDFReal α β αTilde βTilde b p q t : ℂ) := by
      ext u; simp [F, mellin, smul_eq_mul]
    rw [hF_eq]; exact hmain.2.differentiableAt.differentiableWithinAt
  have hG_ana : AnalyticOnNhd ℂ G S := by
    rw [Complex.analyticOnNhd_iff_differentiableOn hS_open]
    intro w hw
    have hA_ne : ((b * βTilde / β : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ ((b * βTilde / β : ℝ) : ℂ) ^ (u - 1)) w :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).const_cpow (Or.inl hA_ne))
    have hΓ_diff : ∀ c : ℝ, 0 < c + w.re - 1 →
        DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((c : ℂ) + u - 1)) w := fun c hc ↦
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp w
        ((differentiableAt_const _).add differentiableAt_id |>.sub (differentiableAt_const _))
    have h4 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((q : ℂ) - u + 1)) w :=
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre
        have := hw.2; linarith [Nat.cast_nonneg (α := ℝ) m]).comp w
        (((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _))
    have h5_ne : Complex.Gamma ((αTilde : ℂ) + w - 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        simp; have : 1 - p < w.re := (le_max_left (1 - p) (1 - α)).trans_lt hw.1; linarith)
    exact ((((h1.mul (differentiableAt_const _)).mul
      (hΓ_diff α (by have := (le_max_right (1 - p) (1 - α)).trans_lt hw.1; linarith))).mul
      (hΓ_diff p (by have := (le_max_left (1 - p) (1 - α)).trans_lt hw.1; linarith))).mul h4).div
      (hΓ_diff αTilde (by have := (le_max_left (1 - p) (1 - α)).trans_lt hw.1; linarith)) h5_ne
      |>.differentiableWithinAt
  have heq_real : ∀ σ : ℝ, max (1 - p) (1 - α) < σ → σ < 1 + q → F (σ : ℂ) = G (σ : ℂ) := by
    intro σ hσ1 hσ2; dsimp only [F, G, mellin]
    have hcongr : ∫ t : ℝ in Ioi 0,
        (t : ℂ) ^ ((σ : ℂ) - 1) • (dsdPDFReal α β αTilde βTilde b p q t : ℂ) =
        ((∫ t : ℝ in Ioi 0, t ^ (σ - 1) * dsdPDFReal α β αTilde βTilde b p q t : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow ht0.le,
        Complex.ofReal_sub, Complex.ofReal_one]
    rw [hcongr, integral_rpow_mul_dsdPDFReal hα hβ hαT hβT hb hp hq hσ1 hσ2]
    have hA_pos : 0 < b * βTilde / β := by positivity
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hA_pos.le,
      ← Complex.Gamma_ofReal]
    push_cast; rfl
  have h1_mem : (1 : ℂ) ∈ S := by
    simp only [S, mem_ofPred_eq, Complex.one_re, max_lt_iff, sub_lt_self_iff,
      lt_add_iff_pos_right]
    exact ⟨⟨hp, hα⟩, hq⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨V, hV_open, h1V, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    let δ : ℝ := min (ε / 2) (min ((1 - max (1 - p) (1 - α)) / 2) (q / 2))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by simp [hp, hα]) (by positivity))
    refine ⟨((1 + δ : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, heq_real (1 + δ) ?_ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((1 + δ : ℝ) : ℂ) - 1 = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    · have : max (1 - p) (1 - α) < 1 := by simp [hp, hα]
      linarith
    · have : δ ≤ q / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
  exact hF_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hS_conv.isPreconnected
    h1_mem hfreq ⟨hz_bot, hz_top⟩

/-- **Mellin-transform factorization of Theorem 3.1 (`\eqref{eq:mellin_rel}`)**: on the strip
`max (1 - p) (1 - α) < Re(z) < 1 + q`, the Mellin transform of the multiplicative convolution of
`Gamma(α̃, β̃)` and `f_{σ²}^{DSD}` equals the product of their Mellin transforms and matches the
Mellin transform of `₂ℱ₀(α, β / b, p, q)`. -/
theorem mellin_mellinMulConv_gammaPDFReal_dsdPDFReal
    {α β αTilde βTilde b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde)
    {z : ℂ} (hz_bot : max (1 - p) (1 - α) < z.re) (hz_top : z.re < 1 + q) :
    mellin (MeasureTheory.mellinMulConv
        (fun x : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde x : ℂ))
        (fun s : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q s : ℂ))) z =
      mellin (fun v : ℝ ↦ (twoF0PDFReal α (β / b) p q v : ℂ)) z ∧
      mellin (MeasureTheory.mellinMulConv
        (fun x : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde x : ℂ))
        (fun s : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q s : ℂ))) z =
        ((β / b : ℝ) : ℂ) ^ (1 - z) *
          Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
          Complex.Gamma ((q : ℂ) - z + 1) /
          (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ)) := by
  have hz_αT : 1 - αTilde < z.re := by
    have : 1 - p < z.re := (le_max_left (1 - p) (1 - α)).trans_lt hz_bot; linarith
  have hm_gam := hasMellin_gammaPDFReal hβT hz_αT
  have hm_dsd := hasMellin_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT hz_bot hz_top
  have hconv_eq : EqOn
      (MeasureTheory.mellinMulConv
        (fun x : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde x : ℂ))
        (fun s : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q s : ℂ)))
      (fun v : ℝ ↦ (twoF0PDFReal α (β / b) p q v : ℂ)) (Ioi 0) := by
    intro v hv; have hv0 : 0 < v := hv
    rw [MeasureTheory.mellinMulConv_eq_integral]
    have hcongr : ∫ s : ℝ in Ioi 0,
        s⁻¹ • ((ProbabilityTheory.gammaPDFReal αTilde βTilde (v / s) : ℂ) *
          (dsdPDFReal α β αTilde βTilde b p q s : ℂ)) =
        ((∫ s : ℝ in Ioi 0,
          ProbabilityTheory.gammaPDFReal αTilde (βTilde / s) v *
            dsdPDFReal α β αTilde βTilde b p q s : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 < s := hs
      rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg (div_nonneg hv0.le hs0.le),
        TauCeti.Probability.gammaPDFReal_of_nonneg hv0.le,
        Real.div_rpow hv0.le hs0.le, Real.div_rpow hβT.le hs0.le,
        show βTilde * (v / s) = βTilde / s * v by ring]
      field_simp [hs0.ne', (Real.Gamma_pos_of_pos hαT).ne']
      rw [show αTilde = 1 + (αTilde - 1) by ring, Real.rpow_add hs0, Real.rpow_one]
      simp only [add_sub_cancel_left]; ring
    rw [hcongr, integral_gammaPDFReal_mul_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT hv0]
  have hm_eq :
      mellin (MeasureTheory.mellinMulConv
        (fun x : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde x : ℂ))
        (fun s : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q s : ℂ))) z =
      mellin (fun v : ℝ ↦ (twoF0PDFReal α (β / b) p q v : ℂ)) z := by
    rw [mellin, mellin]; refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    rw [hconv_eq hv]
  refine ⟨hm_eq, ?_⟩
  rw [MeasureTheory.mellin_mellinMulConv hm_gam.1 hm_dsd.1, hm_gam.2, hm_dsd.2]
  have hΓαT_ne : Complex.Gamma (αTilde : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hαT)
  have hΓαTz_ne : Complex.Gamma ((αTilde : ℂ) + z - 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hβT_ne : (βTilde : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβT.ne'
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hA_pow : ((b * βTilde / β : ℝ) : ℂ) ^ (z - 1) =
      ((β / b : ℝ) : ℂ) ^ (1 - z) * (βTilde : ℂ) ^ (z - 1) := by
    have h1 : ((b * βTilde / β : ℝ) : ℂ) = (((β / b)⁻¹ : ℝ) : ℂ) * (βTilde : ℂ) := by
      push_cast; field_simp [hβ_ne, hb_ne]
    have h2 : (((β / b)⁻¹ : ℝ) : ℂ) ^ (z - 1) = ((β / b : ℝ) : ℂ) ^ (1 - z) := by
      have harg : ((β / b : ℝ) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg (div_nonneg hβ.le hb.le)]; exact Real.pi_pos.ne
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg,
        show -(z - 1) = 1 - z by ring]
    rw [h1, Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr (div_nonneg hβ.le hb.le)) hβT.le, h2]
  have hβT_cancel : (βTilde : ℂ) ^ (1 - z) * (βTilde : ℂ) ^ (z - 1) = 1 := by
    rw [← Complex.cpow_add _ _ hβT_ne, show 1 - z + (z - 1) = 0 by ring, Complex.cpow_zero]
  rw [hA_pow]; push_cast; simp only [← Complex.Gamma_ofReal]
  calc ((βTilde : ℂ) ^ (1 - z) * Complex.Gamma ((αTilde : ℂ) + z - 1) /
          Complex.Gamma (αTilde : ℂ)) *
        (((β : ℂ) / (b : ℂ)) ^ (1 - z) * (βTilde : ℂ) ^ (z - 1) *
          (Complex.Gamma (αTilde : ℂ) /
            (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ))) *
          Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
          Complex.Gamma ((q : ℂ) - z + 1) / Complex.Gamma ((αTilde : ℂ) + z - 1))
      = ((βTilde : ℂ) ^ (1 - z) * (βTilde : ℂ) ^ (z - 1)) *
          ((Complex.Gamma (αTilde : ℂ) / Complex.Gamma (αTilde : ℂ)) *
            (Complex.Gamma ((αTilde : ℂ) + z - 1) / Complex.Gamma ((αTilde : ℂ) + z - 1))) *
          (((β : ℂ) / (b : ℂ)) ^ (1 - z) *
            Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
            Complex.Gamma ((q : ℂ) - z + 1) /
            (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ))) := by ring
    _ = _ := by
        rw [hβT_cancel, div_self hΓαT_ne, div_self hΓαTz_ne, one_mul, one_mul, one_mul]

end Papers.arxiv_2212_09544
