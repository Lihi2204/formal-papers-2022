module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_01523.VolterraTail
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Perturbed Second Painlevé Equation: Integral Equation and Maximal Decaying Solutions

Uniqueness, maximal leftward domain, blow-up alternative, continuous parameter dependence,
and right-half-line positivity for the decaying generalized-Airy family $y_k(x)$ of
$\mathrm{P}_{\mathrm{II}}(\mu)$, for Holroyd and Joshi (`arXiv:2209.01523v1`), under standard
Lean axioms (Lemma 4.4, Eq. (4.1), `main.tex:325-334`).
-/

public section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace Papers.arxiv_2209_01523

/-! ### Asymptotic Uniqueness and Maximal Leftward Solution -/

private lemma hasDerivAt_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {u : ℝ → E} {u' : E} {x : ℝ}
    (hu : HasDerivAt u u' x) : HasDerivAt (fun t ↦ L (u t)) (L u') x :=
  ((hasDerivAt_const x L).clm_apply hu).congr_deriv (zero_add _)

private lemma eqOn_Ioi_of_complexPainleve_tendsto {μ : ℕ} {a : ℝ} {c : ℂ} {y₁ y₂ : ℝ → ℂ}
    (hcd₁ : ContDiffOn ℝ 2 y₁ (Set.Ioi a))
    (hode₁ : ∀ x > a, deriv (deriv y₁) x = 2 * y₁ x ^ 3 + (x : ℂ) ^ μ * y₁ x)
    (ht₁ : Tendsto (fun x ↦ y₁ x / (genAiryF μ x : ℂ)) atTop (𝓝 c))
    (hcd₂ : ContDiffOn ℝ 2 y₂ (Set.Ioi a))
    (hode₂ : ∀ x > a, deriv (deriv y₂) x = 2 * y₂ x ^ 3 + (x : ℂ) ^ μ * y₂ x)
    (ht₂ : Tendsto (fun x ↦ y₂ x / (genAiryF μ x : ℂ)) atTop (𝓝 c)) :
    ∀ x > a, y₁ x = y₂ x := by
  have hcd_dy₁ := hcd₁.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  have hcd_dy₂ := hcd₂.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  have hd_y₁ : ∀ t > a, HasDerivAt y₁ (deriv y₁ t) t := fun t ht ↦
    ((hcd₁.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by decide)).hasDerivAt
  have hd_y₂ : ∀ t > a, HasDerivAt y₂ (deriv y₂ t) t := fun t ht ↦
    ((hcd₂.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by decide)).hasDerivAt
  have hd_dy₁ : ∀ t > a, HasDerivAt (deriv y₁) (2 * y₁ t ^ 3 + (t : ℂ) ^ μ * y₁ t) t :=
    fun t ht ↦ hode₁ t ht ▸ ((hcd_dy₁.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt
      (by decide)).hasDerivAt
  have hd_dy₂ : ∀ t > a, HasDerivAt (deriv y₂) (2 * y₂ t ^ 3 + (t : ℂ) ^ μ * y₂ t) t :=
    fun t ht ↦ hode₂ t ht ▸ ((hcd_dy₂.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt
      (by decide)).hasDerivAt
  let F : ℝ → ℂ := fun t ↦ (genAiryF μ t : ℂ)
  let dF : ℝ → ℂ := fun t ↦ Complex.ofReal (deriv (genAiryF μ) t)
  let w : ℝ → ℂ := fun t ↦ y₁ t - y₂ t
  let dw : ℝ → ℂ := fun t ↦ deriv y₁ t - deriv y₂ t
  let u : ℝ → ℂ := fun t ↦ w t / F t
  let W : ℝ → ℂ := fun t ↦ F t * dw t - dF t * w t
  let dW : ℝ → ℂ := fun t ↦ 2 * F t ^ 2 * (y₁ t ^ 2 + y₁ t * y₂ t + y₂ t ^ 2) * u t
  have hF_ne : ∀ t > (0 : ℝ), F t ≠ 0 :=
    fun t ht ↦ Complex.ofReal_ne_zero.mpr (genAiryF_pos μ ht).ne'
  have hd_W : ∀ t, max a 0 < t → HasDerivAt W (dW t) t := fun t ht ↦ by
    have hta : a < t := lt_of_le_of_lt (le_max_left _ _) ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
    have hdF : HasDerivAt F (dF t) t := (differentiableAt_genAiryF μ ht0).hasDerivAt.ofReal_comp
    have hddF : HasDerivAt dF ((t : ℂ) ^ μ * F t) t :=
      (differentiableAt_deriv_genAiryF μ ht0).hasDerivAt.ofReal_comp.congr_deriv
        (by rw [deriv_deriv_genAiryF μ ht0]; push_cast; rfl)
    have hdw := (hd_dy₁ t hta).sub (hd_dy₂ t hta)
    have hw := (hd_y₁ t hta).sub (hd_y₂ t hta)
    refine ((hdF.mul hdw).sub (hddF.mul hw)).congr_deriv ?_
    have hwu : w t = F t * u t := by dsimp [u]; field_simp [hF_ne t ht0]
    dsimp only [dW, dw, w, Pi.sub_apply] at hwu ⊢
    linear_combination 2 * F t * (y₁ t ^ 2 + y₁ t * y₂ t + y₂ t ^ 2) * hwu
  have hd_u : ∀ t, max a 0 < t → HasDerivAt u (W t / F t ^ 2) t := fun t ht ↦ by
    have hta : a < t := lt_of_le_of_lt (le_max_left _ _) ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
    exact (((hd_y₁ t hta).sub (hd_y₂ t hta)).div
      (differentiableAt_genAiryF μ ht0).hasDerivAt.ofReal_comp (hF_ne t ht0)).congr_deriv
      (by dsimp [W, dw, w]; ring)
  set M : ℝ := ‖c‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    simpa [u, w, F, sub_div] using ht₁.sub ht₂
  have hev_X₁ : ∀ᶠ t in atTop, max a 1 + 1 ≤ t ∧
      (3 / 4) * M ^ 2 * genAiryF μ t ^ 2 ≤ 1 / 2 ∧
      ‖y₁ t / F t‖ ≤ M ∧ ‖y₂ t / F t‖ ≤ M ∧ ‖u t‖ ≤ 1 := by
    refine (eventually_ge_atTop (max a 1 + 1)).and <|
      ((tendsto_const_mul_genAiryF_sq μ ((3 / 4) * M ^ 2)).eventually
        (ge_mem_nhds (by norm_num))).and <|
      (ht₁.norm.eventually (ge_mem_nhds (by dsimp [M]; linarith))).and <|
      (ht₂.norm.eventually (ge_mem_nhds (by dsimp [M]; linarith))).and
      (hu_tend.norm.eventually ( by simpa using ge_mem_nhds zero_lt_one ))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev_X₁
  have hX₁_ge : max a 1 + 1 ≤ X₁ := (hX₁ X₁ le_rfl).1
  have hX₁_small : (3 / 4) * M ^ 2 * genAiryF μ X₁ ^ 2 ≤ 1 / 2 := (hX₁ X₁ le_rfl).2.1
  have hX₁_bd : ∀ t ≥ X₁, ‖y₁ t / F t‖ ≤ M ∧ ‖y₂ t / F t‖ ≤ M ∧ ‖u t‖ ≤ 1 :=
    fun t ht ↦ (hX₁ t ht).2.2
  have haX₁ : a < X₁ := by linarith [le_max_left a 1]
  have h1X₁ : 1 ≤ X₁ := by linarith [le_max_right a 1]
  have h0X₁ : 0 < X₁ := by linarith
  have hbdd : BddAbove ((fun t ↦ ‖u t‖) '' Set.Ici X₁) :=
    ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hX₁_bd t ht).2.2⟩
  set S : ℝ := sSup ((fun t ↦ ‖u t‖) '' Set.Ici X₁)
  have hu_le_S : ∀ t ≥ X₁, ‖u t‖ ≤ S := fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩
  have hS_nn : 0 ≤ S := (norm_nonneg (u X₁)).trans (hu_le_S X₁ le_rfl)
  have hdW_cont : ContinuousOn dW (Set.Ioi (max a 0)) := by
    have hsub : Set.Ioi (max a 0) ⊆ Set.Ioi a := Set.Ioi_subset_Ioi (le_max_left _ _)
    have hsub0 : Set.Ioi (max a 0) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (le_max_right _ _)
    have hcF : ContinuousOn F (Set.Ioi (max a 0)) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((contDiffOn_genAiryF μ).continuousOn.mono hsub0)
    have hcy₁ := hcd₁.continuousOn.mono hsub
    have hcy₂ := hcd₂.continuousOn.mono hsub
    have hcu : ContinuousOn u (Set.Ioi (max a 0)) := (hcy₁.sub hcy₂).div hcF
      fun t ht ↦ hF_ne t (hsub0 ht)
    exact ((continuousOn_const.mul (hcF.pow 2)).mul
      (((hcy₁.pow 2).add (hcy₁.mul hcy₂)).add (hcy₂.pow 2))).mul hcu
  have hdW_norm : ∀ t ≥ X₁, ‖dW t‖ ≤ 6 * M ^ 2 * S * genAiryF μ t ^ 4 := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le h0X₁ ht
    have hf_pos := genAiryF_pos μ ht0
    have hy1 : ‖y₁ t‖ ≤ M * genAiryF μ t := by
      rw [← div_mul_cancel₀ (y₁ t) (hF_ne t ht0), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hf_pos.le]
      exact mul_le_mul_of_nonneg_right (hX₁_bd t ht).1 hf_pos.le
    have hy2 : ‖y₂ t‖ ≤ M * genAiryF μ t := by
      rw [← div_mul_cancel₀ (y₂ t) (hF_ne t ht0), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hf_pos.le]
      exact mul_le_mul_of_nonneg_right (hX₁_bd t ht).2.1 hf_pos.le
    have hpoly : ‖y₁ t ^ 2 + y₁ t * y₂ t + y₂ t ^ 2‖ ≤ 3 * M ^ 2 * genAiryF μ t ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg (y₁ t)) hy1 2
      have h2 := pow_le_pow_left₀ (norm_nonneg (y₂ t)) hy2 2
      have h3 := mul_le_mul hy1 hy2 (norm_nonneg (y₂ t)) (by positivity)
      have htri : ‖y₁ t ^ 2 + y₁ t * y₂ t + y₂ t ^ 2‖ ≤
          ‖y₁ t ^ 2‖ + ‖y₁ t * y₂ t‖ + ‖y₂ t ^ 2‖ := by
        linarith [norm_add_le (y₁ t ^ 2 + y₁ t * y₂ t) (y₂ t ^ 2),
          norm_add_le (y₁ t ^ 2) (y₁ t * y₂ t)]
      simp only [norm_pow, norm_mul] at htri; nlinarith
    have hF2 : ‖F t ^ 2‖ = genAiryF μ t ^ 2 := by
      rw [norm_pow, Complex.norm_of_nonneg hf_pos.le]
    dsimp only [dW]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hF2]
    calc 2 * genAiryF μ t ^ 2 * ‖y₁ t ^ 2 + y₁ t * y₂ t + y₂ t ^ 2‖ * ‖u t‖
        ≤ 2 * genAiryF μ t ^ 2 * (3 * M ^ 2 * genAiryF μ t ^ 2) * S :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
            (hu_le_S t ht) (norm_nonneg _) (by positivity)
      _ = 6 * M ^ 2 * S * genAiryF μ t ^ 4 := by ring
  have hdW_int : ∀ x ≥ X₁, IntegrableOn dW (Set.Ioi x) := fun x hx ↦ by
    refine ((integrableOn_genAiryF_pow_four μ (h1X₁.trans hx)).const_mul
      (6 * M ^ 2 * S)).mono' ((hdW_cont.mono (Set.Ioi_subset_Ioi
        (max_le haX₁.le h0X₁.le |>.trans hx))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hdW_norm t (hx.trans (Set.mem_Ioi.mp ht).le)
  have hW_ftc : ∀ {x y : ℝ}, X₁ ≤ x → x ≤ y → W y = W x + ∫ t in x..y, dW t :=
    fun {x y} hx hxy ↦ by
      have hsub : Set.uIcc x y ⊆ Set.Ioi (max a 0) := fun t ht ↦ Set.mem_Ioi.mpr <|
        lt_of_lt_of_le (max_lt haX₁ h0X₁) (hx.trans (Set.uIcc_of_le hxy ▸ ht).1)
      have hint : IntervalIntegrable dW volume x y :=
        (hdW_cont.mono hsub).intervalIntegrable
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hd_W t (hsub ht)) hint
      rw [h, add_sub_cancel]
  set L : ℂ := W X₁ + ∫ t in Set.Ioi X₁, dW t
  have hW_tend : Tendsto W atTop (𝓝 L) := by
    refine ((tendsto_const_nhds.add
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi X₁ (hdW_int X₁ le_rfl)
        tendsto_id))).congr' ?_
    filter_upwards [eventually_ge_atTop X₁] with y hy using (hW_ftc le_rfl hy).symm
  have hL_zero : L = 0 := by
    by_contra hL_ne
    set c₀ : ℝ := ‖L‖ ^ 2 / 2
    have hc₀ : 0 < c₀ := div_pos (pow_pos (norm_pos_iff.mpr hL_ne) 2) zero_lt_two
    let φ : ℝ → ℝ := fun t ↦ (u t * starRingEnd ℂ L).re
    have hφ_tend : Tendsto φ atTop (𝓝 0) :=
      (Complex.continuous_re.tendsto 0).comp
        (by simpa using hu_tend.mul_const (starRingEnd ℂ L))
    have hd_φ : ∀ t, max a 0 < t →
        HasDerivAt φ ((W t * starRingEnd ℂ L).re / genAiryF μ t ^ 2) t := fun t ht ↦ by
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
      have h1 := ((hd_u t ht).mul_const (starRingEnd ℂ L)).congr_deriv
        (show W t / F t ^ 2 * starRingEnd ℂ L =
          (W t * starRingEnd ℂ L) / ((genAiryF μ t ^ 2 : ℝ) : ℂ) by
          dsimp [F]; push_cast; ring)
      exact (hasDerivAt_clm_comp Complex.reCLM h1).congr_deriv (Complex.div_ofReal_re _ _)
    have hWL_tend : Tendsto (fun t ↦ (W t * starRingEnd ℂ L).re) atTop (𝓝 (2 * c₀)) := by
      have h := (Complex.continuous_re.tendsto (L * starRingEnd ℂ L)).comp
        (hW_tend.mul_const (starRingEnd ℂ L))
      rwa [Complex.mul_conj' L, ← Complex.ofReal_pow, Complex.ofReal_re,
        show ‖L‖ ^ 2 = 2 * c₀ by dsimp [c₀]; ring] at h
    have hev_X₂ : ∀ᶠ t in atTop, X₁ ≤ t ∧ c₀ ≤ (W t * starRingEnd ℂ L).re ∧
        genAiryF μ t ^ 2 ≤ 1 ∧ |φ t| < c₀ / 2 :=
      (eventually_ge_atTop X₁).and <|
        (hWL_tend.eventually (le_mem_nhds (by linarith))).and <|
        (((tendsto_const_mul_genAiryF_sq μ 1).congr fun _ ↦ one_mul _).eventually
          (ge_mem_nhds zero_lt_one)).and <|
        ((tendsto_zero_iff_norm_tendsto_zero.mp hφ_tend).eventually
          (gt_mem_nhds (half_pos hc₀))).mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h
    obtain ⟨X₂, hX₂⟩ := (Filter.eventually_atTop.mp hev_X₂).imp fun X₂ h ↦ h
    have hX₂_ge : X₁ ≤ X₂ := (hX₂ X₂ le_rfl).1
    have hma0 : max a 0 < X₂ := lt_of_lt_of_le (max_lt haX₁ h0X₁) hX₂_ge
    obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope φ (by linarith : X₂ < X₂ + 2)
      (fun t ht ↦ (hd_φ t (lt_of_lt_of_le hma0 ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_φ t (lt_trans hma0 ht.1)).differentiableAt.differentiableWithinAt)
    have hξ_ge : X₂ ≤ ξ := hξ.1.le
    have hξ0 : 0 < ξ := lt_of_lt_of_le h0X₁ (hX₂_ge.trans hξ_ge)
    have hdξ : c₀ ≤ deriv φ ξ := by
      rw [(hd_φ ξ (lt_trans hma0 hξ.1)).deriv]
      have hf2_pos : 0 < genAiryF μ ξ ^ 2 := pow_pos (genAiryF_pos μ hξ0) 2
      calc c₀ = c₀ / 1 := (div_one c₀).symm
        _ ≤ (W ξ * starRingEnd ℂ L).re / genAiryF μ ξ ^ 2 :=
            div_le_div₀ (hc₀.le.trans (hX₂ ξ hξ_ge).2.1) (hX₂ ξ hξ_ge).2.1 hf2_pos
              (hX₂ ξ hξ_ge).2.2.1
    rw [show X₂ + 2 - X₂ = 2 by ring, eq_div_iff two_ne_zero] at hmvt
    have hb0 := abs_lt.mp (hX₂ X₂ le_rfl).2.2.2
    have hb2 := abs_lt.mp (hX₂ (X₂ + 2) (by linarith)).2.2.2
    linarith
  rw [hL_zero] at hW_tend
  have hW_bound : ∀ x ≥ X₁, ‖W x‖ ≤ (3 / 2) * M ^ 2 * S * genAiryF μ x ^ 4 := fun x hx ↦ by
    have hlim : Tendsto W atTop (𝓝 (W x + ∫ t in Set.Ioi x, dW t)) :=
      ((tendsto_const_nhds.add
        (MeasureTheory.intervalIntegral_tendsto_integral_Ioi x (hdW_int x hx)
          tendsto_id))).congr' <| by
        filter_upwards [eventually_ge_atTop x] with y hy using (hW_ftc hx hy).symm
    have hWx : W x = -∫ t in Set.Ioi x, dW t :=
      eq_neg_of_add_eq_zero_left (tendsto_nhds_unique hlim hW_tend)
    rw [hWx, norm_neg]
    have h1 : ‖∫ t in Set.Ioi x, dW t‖ ≤ ∫ t in Set.Ioi x, ‖dW t‖ :=
      norm_integral_le_integral_norm _
    have h2 := setIntegral_mono_on (hdW_int x hx).norm
      ((integrableOn_genAiryF_pow_four μ (h1X₁.trans hx)).const_mul (6 * M ^ 2 * S))
      measurableSet_Ioi fun t ht ↦ hdW_norm t (hx.trans (Set.mem_Ioi.mp ht).le)
    rw [integral_const_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (integral_genAiryF_pow_four_le μ (h1X₁.trans hx))
      (by positivity : 0 ≤ 6 * M ^ 2 * S)
    linarith
  let du : ℝ → ℂ := fun t ↦ W t / F t ^ 2
  have hdu_cont : ContinuousOn du (Set.Ioi (max a 0)) := by
    have hsub : Set.Ioi (max a 0) ⊆ Set.Ioi a := Set.Ioi_subset_Ioi (le_max_left _ _)
    have hsub0 : Set.Ioi (max a 0) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (le_max_right _ _)
    have hcF : ContinuousOn F (Set.Ioi (max a 0)) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((contDiffOn_genAiryF μ).continuousOn.mono hsub0)
    have hcdF : ContinuousOn dF (Set.Ioi (max a 0)) :=
      Complex.continuous_ofReal.comp_continuousOn
        (((contDiffOn_genAiryF μ).deriv_of_isOpen isOpen_Ioi (m := 1)
          (by simp)).continuousOn.mono hsub0)
    have hcW : ContinuousOn W (Set.Ioi (max a 0)) :=
      (hcF.mul ((hcd_dy₁.continuousOn.sub hcd_dy₂.continuousOn).mono hsub)).sub
        (hcdF.mul ((hcd₁.continuousOn.sub hcd₂.continuousOn).mono hsub))
    exact hcW.div (hcF.pow 2) fun t ht ↦ pow_ne_zero 2 (hF_ne t (hsub0 ht))
  have hdu_norm : ∀ t ≥ X₁, ‖du t‖ ≤
      (3 / 2) * M ^ 2 * S * (genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t)) := fun t ht ↦ by
    have ht1 : 1 ≤ t := h1X₁.trans ht
    have ht0 : 0 < t := lt_of_lt_of_le h0X₁ ht
    have hf_pos := genAiryF_pos μ ht0
    dsimp only [du]
    rw [norm_div, norm_pow, Complex.norm_of_nonneg hf_pos.le]
    calc ‖W t‖ / genAiryF μ t ^ 2
        ≤ ((3 / 2) * M ^ 2 * S * genAiryF μ t ^ 4) / genAiryF μ t ^ 2 :=
          div_le_div_of_nonneg_right (hW_bound t ht) (sq_nonneg _)
      _ = (3 / 2) * M ^ 2 * S * (genAiryF μ t ^ 1 * genAiryF μ t) := by
          field_simp [hf_pos.ne']
      _ ≤ (3 / 2) * M ^ 2 * S * (genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (genAiryF_le_neg_deriv_genAiryF μ ht1) (by positivity))
            (by positivity)
  have hdu_int : ∀ x ≥ X₁, IntegrableOn du (Set.Ioi x) := fun x hx ↦ by
    refine ((integrableOn_pow_genAiryF_mul_neg_deriv μ 1 (lt_of_lt_of_le h0X₁ hx)).const_mul
      ((3 / 2) * M ^ 2 * S)).mono' ((hdu_cont.mono (Set.Ioi_subset_Ioi
        (max_le haX₁.le h0X₁.le |>.trans hx))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hdu_norm t (hx.trans (Set.mem_Ioi.mp ht).le)
  have hu_bound : ∀ x ≥ X₁, ‖u x‖ ≤ (1 / 2) * S := fun x hx ↦ by
    have hu_ftc : ∀ y ≥ x, u y = u x + ∫ t in x..y, du t := fun y hxy ↦ by
      have hsub : Set.uIcc x y ⊆ Set.Ioi (max a 0) := fun t ht ↦ Set.mem_Ioi.mpr <|
        lt_of_lt_of_le (max_lt haX₁ h0X₁) (hx.trans (Set.uIcc_of_le hxy ▸ ht).1)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hd_u t (hsub ht))
        (hdu_cont.mono hsub).intervalIntegrable
      rw [h, add_sub_cancel]
    have hlim : Tendsto u atTop (𝓝 (u x + ∫ t in Set.Ioi x, du t)) :=
      ((tendsto_const_nhds.add
        (MeasureTheory.intervalIntegral_tendsto_integral_Ioi x (hdu_int x hx)
          tendsto_id))).congr' <| by
        filter_upwards [eventually_ge_atTop x] with y hy using (hu_ftc y hy).symm
    have hux : u x = -∫ t in Set.Ioi x, du t :=
      eq_neg_of_add_eq_zero_left (tendsto_nhds_unique hlim hu_tend)
    have hfx_le : genAiryF μ x ^ 2 ≤ genAiryF μ X₁ ^ 2 :=
      pow_le_pow_left₀ (genAiryF_pos μ (lt_of_lt_of_le h0X₁ hx)).le
        ((strictAntiOn_genAiryF μ).antitoneOn h0X₁ (lt_of_lt_of_le h0X₁ hx) hx) 2
    rw [hux, norm_neg]
    have h1 : ‖∫ t in Set.Ioi x, du t‖ ≤ ∫ t in Set.Ioi x, ‖du t‖ :=
      norm_integral_le_integral_norm _
    have h2 := setIntegral_mono_on (hdu_int x hx).norm
      ((integrableOn_pow_genAiryF_mul_neg_deriv μ 1 (lt_of_lt_of_le h0X₁ hx)).const_mul
        ((3 / 2) * M ^ 2 * S)) measurableSet_Ioi
      fun t ht ↦ hdu_norm t (hx.trans (Set.mem_Ioi.mp ht).le)
    rw [integral_const_mul, integral_pow_genAiryF_mul_neg_deriv μ 1
      (lt_of_lt_of_le h0X₁ hx)] at h2
    have h3 : ((3 / 4) * M ^ 2 * genAiryF μ x ^ 2) * S ≤
        ((3 / 4) * M ^ 2 * genAiryF μ X₁ ^ 2) * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfx_le (by positivity)) hS_nn
    have h4 : ((3 / 4) * M ^ 2 * genAiryF μ X₁ ^ 2) * S ≤ (1 / 2) * S :=
      mul_le_mul_of_nonneg_right hX₁_small hS_nn
    push_cast at h2; linarith
  have hS_le : S ≤ (1 / 2) * S :=
    csSup_le ⟨‖u X₁‖, X₁, le_rfl, rfl⟩ <| by rintro _ ⟨t, ht, rfl⟩; exact hu_bound t ht
  have hw_tail : ∀ t ≥ X₁, w t = 0 := fun t ht ↦ by
    have hu0 : u t = 0 := norm_le_zero_iff.mp ((hu_le_S t ht).trans (by linarith))
    have : w t = F t * u t := by
      dsimp [u]; field_simp [hF_ne t (lt_of_lt_of_le h0X₁ ht)]
    rw [this, hu0, mul_zero]
  intro x₀ hx₀
  rcases le_or_gt X₁ x₀ with hx₀_ge | hx₀_lt
  · exact sub_eq_zero.mp (hw_tail x₀ hx₀_ge)
  · set T : ℝ := X₁ + 1
    have hxT : x₀ ≤ T := by dsimp [T]; linarith
    have hsub_a : Set.Icc x₀ T ⊆ Set.Ioi a := fun t ht ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le hx₀ ht.1)
    let coeff : ℝ → ℂ := fun t ↦ 2 * (y₁ t ^ 2 + y₁ t * y₂ t + y₂ t ^ 2) + (t : ℂ) ^ μ
    have hcoeff_cont : ContinuousOn coeff (Set.Icc x₀ T) := by
      have h1 := hcd₁.continuousOn.mono hsub_a
      have h2 := hcd₂.continuousOn.mono hsub_a
      exact (continuousOn_const.mul (((h1.pow 2).add (h1.mul h2)).add (h2.pow 2))).add
        (Complex.continuous_ofReal.continuousOn.pow μ)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoeff_cont
    set K : ℝ := max B 0 + 1
    have hK_pos : 0 < K := by dsimp [K]; positivity
    let γ : ℝ → ℂ × ℂ := fun t ↦ (w t, dw t)
    let γ' : ℝ → ℂ × ℂ := fun t ↦ (dw t, coeff t * w t)
    have hγ_cont : ContinuousOn γ (Set.Icc x₀ T) :=
      ((hcd₁.continuousOn.sub hcd₂.continuousOn).mono hsub_a).prodMk
        ((hcd_dy₁.continuousOn.sub hcd_dy₂.continuousOn).mono hsub_a)
    have hγ_deriv : ∀ t ∈ Set.Ioo x₀ T, HasDerivAt γ (γ' t) t := fun t ht ↦ by
      have hta : a < t := lt_trans hx₀ ht.1
      have hw_at : HasDerivAt w (dw t) t := (hd_y₁ t hta).sub (hd_y₂ t hta)
      have hdw_at : HasDerivAt dw (coeff t * w t) t :=
        ((hd_dy₁ t hta).sub (hd_dy₂ t hta)).congr_deriv (by dsimp [coeff, w]; ring)
      exact hw_at.prodMk hdw_at
    have hT_w : w T = 0 := hw_tail T (by dsimp [T]; linarith)
    have hT_dw : dw T = 0 := by
      have hev : w =ᶠ[𝓝 T] 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds (by dsimp [T]; linarith : X₁ < T)] with t ht
          using hw_tail t ht.le
      have h1 : deriv w T = dw T := ((hd_y₁ T (by dsimp [T]; linarith)).sub
        (hd_y₂ T (by dsimp [T]; linarith))).deriv
      rw [hev.deriv_eq] at h1
      simp only [Pi.zero_def, deriv_const] at h1
      exact h1.symm
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := γ) (f' := γ')
      (a := x₀) (b := T) (t₀ := T) (δ := 0) (K := K) (ε := 0) ⟨hxT, le_rfl⟩ hγ_cont hγ_deriv
      (by simp [γ, hT_w, hT_dw]) (fun t ht ↦ ?_) x₀ ⟨le_rfl, hxT⟩
    · rw [gronwallBound_ε0_δ0] at hgr
      have hw0 : w x₀ = 0 := (Prod.ext_iff.mp (norm_le_zero_iff.mp hgr)).1
      exact sub_eq_zero.mp hw0
    · rw [add_zero, Prod.norm_def, Prod.norm_def, norm_mul]
      have hB_le : ‖coeff t‖ ≤ K := (hB t (Set.Ioo_subset_Icc_self ht)).trans
        (by dsimp [K]; linarith [le_max_left B 0])
      have h1K : (1 : ℝ) ≤ K := by dsimp [K]; linarith [le_max_right B 0]
      exact max_le ((le_max_right ‖w t‖ ‖dw t‖).trans (le_mul_of_one_le_left
          ((norm_nonneg _).trans (le_max_right _ _)) h1K))
        (mul_le_mul hB_le (le_max_left _ _) (norm_nonneg _) hK_pos.le)

/-- Uniqueness of real $\mathrm{P}_{\mathrm{II}}(\mu)$ solutions on $(a, \infty)$ sharing the same
generalized-Airy asymptotic coefficient $k \in \mathbb{R}$. -/
theorem eqOn_Ioi_of_isRealPainleveIIMuOn_tendsto {μ : ℕ} {a k : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsRealPainleveIIMuOn μ y₁ (Set.Ioi a))
    (ht₁ : Tendsto (fun x ↦ y₁ x / genAiryF μ x) atTop (𝓝 k))
    (hy₂ : IsRealPainleveIIMuOn μ y₂ (Set.Ioi a))
    (ht₂ : Tendsto (fun x ↦ y₂ x / genAiryF μ x) atTop (𝓝 k)) :
    ∀ x > a, y₁ x = y₂ x := by
  have toC : ∀ {y : ℝ → ℝ}, IsRealPainleveIIMuOn μ y (Set.Ioi a) →
      ContDiffOn ℝ 2 (fun x ↦ (y x : ℂ)) (Set.Ioi a) ∧
      ∀ x > a, deriv (deriv (fun t : ℝ ↦ (y t : ℂ))) x =
        2 * (y x : ℂ) ^ 3 + (x : ℂ) ^ μ * (y x : ℂ) := fun {y} hy ↦ by
    rw [isRealPainleveIIMuOn_iff] at hy
    rcases hy with ⟨_, hcd, hode⟩
    refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hcd, fun x hx ↦ ?_⟩
    have hcd1 := hcd.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
    have hev : deriv (fun t : ℝ ↦ (y t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ ↦ Complex.ofReal (deriv y t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (((hcd.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt
        (by decide)).hasDerivAt.ofReal_comp).deriv
    have hd2 := (((hcd1.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt
      (by decide)).hasDerivAt.ofReal_comp).deriv
    rw [hev.deriv_eq, hd2, hode x hx]; push_cast; ring
  have hc₁ := toC hy₁
  have hc₂ := toC hy₂
  have htc₁ : Tendsto (fun x ↦ (y₁ x : ℂ) / (genAiryF μ x : ℂ)) atTop (𝓝 (k : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto k).comp ht₁).congr fun _ ↦ Complex.ofReal_div _ _
  have htc₂ : Tendsto (fun x ↦ (y₂ x : ℂ) / (genAiryF μ x : ℂ)) atTop (𝓝 (k : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto k).comp ht₂).congr fun _ ↦ Complex.ofReal_div _ _
  intro x hx
  exact Complex.ofReal_injective
    (eqOn_Ioi_of_complexPainleve_tendsto hc₁.1 hc₁.2 htc₁ hc₂.1 hc₂.2 htc₂ x hx)

/-- Leftward blow-up / singularity endpoint in `[-∞, +∞]` of the unique real solution of
$\mathrm{P}_{\mathrm{II}}(\mu)$ asymptotic to $k f_\mu(x)$ as $x \to +\infty$. -/
@[nolint defsWithUnderscore]
noncomputable def decayingSingPoint (μ : ℕ) (k : ℝ) : EReal :=
  sInf {a : EReal | ∃ a₀ : ℝ, a = (a₀ : EReal) ∧ ∃ y : ℝ → ℝ,
    IsRealPainleveIIMuOn μ y (Set.Ioi a₀) ∧
    Tendsto (fun x ↦ y x / genAiryF μ x) atTop (𝓝 k)}

theorem decayingSingPoint_def :
    decayingSingPoint = fun (μ : ℕ) (k : ℝ) ↦
      sInf {a : EReal | ∃ a₀ : ℝ, a = (a₀ : EReal) ∧ ∃ y : ℝ → ℝ,
        IsRealPainleveIIMuOn μ y (Set.Ioi a₀) ∧
        Tendsto (fun x ↦ y x / genAiryF μ x) atTop (𝓝 k)} := by rfl

/-- Maximal open right half-line on which the real solution $y_k(x)$ of
$\mathrm{P}_{\mathrm{II}}(\mu)$ asymptotic to $k f_\mu(x)$ continues to exist leftward. -/
@[nolint defsWithUnderscore]
def decayingDomain (μ : ℕ) (k : ℝ) : Set ℝ :=
  {x : ℝ | decayingSingPoint μ k < (x : EReal)}

theorem decayingDomain_def :
    decayingDomain = fun (μ : ℕ) (k : ℝ) ↦ {x : ℝ | decayingSingPoint μ k < (x : EReal)} := by rfl

@[simp] theorem mem_decayingDomain_iff {μ : ℕ} {k x : ℝ} :
    x ∈ decayingDomain μ k ↔ decayingSingPoint μ k < (x : EReal) := Iff.rfl

/-- Maximal leftward real solution $y_k(x)$ of $\mathrm{P}_{\mathrm{II}}(\mu)$ asymptotic to
$k f_\mu(x)$ as $x \to +\infty$, extended by $0$ outside `decayingDomain μ k`. -/
@[nolint defsWithUnderscore]
noncomputable def decayingSol (μ : ℕ) (k : ℝ) (x : ℝ) : ℝ :=
  @dite _ (∃ a₀ < x, ∃ y : ℝ → ℝ, IsRealPainleveIIMuOn μ y (Set.Ioi a₀) ∧
      Tendsto (fun t ↦ y t / genAiryF μ t) atTop (𝓝 k)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (Classical.choose_spec h).2 x) (fun _ ↦ 0)

theorem decayingSol_def :
    decayingSol = fun (μ : ℕ) (k : ℝ) (x : ℝ) ↦
      @dite _ (∃ a₀ < x, ∃ y : ℝ → ℝ, IsRealPainleveIIMuOn μ y (Set.Ioi a₀) ∧
          Tendsto (fun t ↦ y t / genAiryF μ t) atTop (𝓝 k)) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (Classical.choose_spec h).2 x) (fun _ ↦ 0) := by rfl

/-- Characterization of membership in `decayingDomain μ k`. -/
theorem mem_decayingDomain_iff_exists {μ : ℕ} {k x : ℝ} :
    x ∈ decayingDomain μ k ↔ ∃ a₀ < x, ∃ y : ℝ → ℝ,
      IsRealPainleveIIMuOn μ y (Set.Ioi a₀) ∧
      Tendsto (fun t ↦ y t / genAiryF μ t) atTop (𝓝 k) := by
  rw [mem_decayingDomain_iff, decayingSingPoint_def, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨a₀, rfl, y, hy, ht⟩, hlt⟩
    exact ⟨a₀, EReal.coe_lt_coe_iff.mp hlt, y, hy, ht⟩
  · rintro ⟨a₀, hlt, y, hy, ht⟩
    exact ⟨(a₀ : EReal), ⟨a₀, rfl, y, hy, ht⟩, EReal.coe_lt_coe_iff.mpr hlt⟩

/-- Any real solution of $\mathrm{P}_{\mathrm{II}}(\mu)$ on $(a, \infty)$ asymptotic to
$k f_\mu(x)$ bounds `decayingSingPoint μ k` above by `a` and agrees with `decayingSol μ k` on
$(a, \infty)$. -/
theorem eq_decayingSol_of_isRealPainleveIIMuOn {μ : ℕ} {k a : ℝ} {y : ℝ → ℝ}
    (hy : IsRealPainleveIIMuOn μ y (Set.Ioi a))
    (ht : Tendsto (fun x ↦ y x / genAiryF μ x) atTop (𝓝 k)) :
    decayingSingPoint μ k ≤ (a : EReal) ∧ Set.Ioi a ⊆ decayingDomain μ k ∧
      ∀ x > a, decayingSol μ k x = y x := by
  have hle : decayingSingPoint μ k ≤ (a : EReal) := by
    rw [decayingSingPoint_def]; exact sInf_le ⟨a, rfl, y, hy, ht⟩
  have hsub : Set.Ioi a ⊆ decayingDomain μ k := fun x hx ↦
    mem_decayingDomain_iff.mpr (lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hx))
  refine ⟨hle, hsub, fun x hx ↦ ?_⟩
  classical
  have hex : ∃ a₀ < x, ∃ z : ℝ → ℝ, IsRealPainleveIIMuOn μ z (Set.Ioi a₀) ∧
      Tendsto (fun t ↦ z t / genAiryF μ t) atTop (𝓝 k) := ⟨a, hx, y, hy, ht⟩
  rw [decayingSol_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set a₁ := Classical.choose hex
  have ha₁ : a₁ < x := (Classical.choose_spec hex).1
  set z := Classical.choose (Classical.choose_spec hex).2
  obtain ⟨hz, htz⟩ := Classical.choose_spec (Classical.choose_spec hex).2
  have hy_sub : IsRealPainleveIIMuOn μ y (Set.Ioi (max a a₁)) := by
    rw [isRealPainleveIIMuOn_iff] at hy ⊢
    exact ⟨isOpen_Ioi, hy.2.1.mono (Set.Ioi_subset_Ioi (le_max_left _ _)),
      fun t ht ↦ hy.2.2 t (lt_of_le_of_lt (le_max_left _ _) ht)⟩
  have hz_sub : IsRealPainleveIIMuOn μ z (Set.Ioi (max a a₁)) := by
    rw [isRealPainleveIIMuOn_iff] at hz ⊢
    exact ⟨isOpen_Ioi, hz.2.1.mono (Set.Ioi_subset_Ioi (le_max_right _ _)),
      fun t ht ↦ hz.2.2 t (lt_of_le_of_lt (le_max_right _ _) ht)⟩
  exact eqOn_Ioi_of_isRealPainleveIIMuOn_tendsto hz_sub htz hy_sub ht x (max_lt hx ha₁)

theorem decayingSingPoint_lt_top (μ : ℕ) (k : ℝ) : decayingSingPoint μ k < ⊤ := by
  obtain ⟨X₀, yFam, _, hp, _⟩ := exists_uniform_volterra_family μ (abs_nonneg k)
  obtain ⟨hy, ht, _⟩ := hp k le_rfl
  exact lt_of_le_of_lt (eq_decayingSol_of_isRealPainleveIIMuOn hy ht).1 (EReal.coe_lt_top X₀)

theorem isOpen_decayingDomain (μ : ℕ) (k : ℝ) : IsOpen (decayingDomain μ k) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨a₀, ha₀, y, hy, ht⟩ := mem_decayingDomain_iff_exists.mp hx
  exact Filter.mem_of_superset (isOpen_Ioi.mem_nhds ha₀)
    (eq_decayingSol_of_isRealPainleveIIMuOn hy ht).2.1

theorem exists_Ioi_subset_decayingDomain (μ : ℕ) (k : ℝ) :
    ∃ X₀ : ℝ, Set.Ioi X₀ ⊆ decayingDomain μ k := by
  obtain ⟨X₀, yFam, _, hp, _⟩ := exists_uniform_volterra_family μ (abs_nonneg k)
  obtain ⟨hy, ht, _⟩ := hp k le_rfl
  exact ⟨X₀, (eq_decayingSol_of_isRealPainleveIIMuOn hy ht).2.1⟩

theorem mem_decayingDomain_of_ge {μ : ℕ} {k x y : ℝ} (hx : x ∈ decayingDomain μ k)
    (hxy : x ≤ y) : y ∈ decayingDomain μ k :=
  mem_decayingDomain_iff.mpr (lt_of_lt_of_le (mem_decayingDomain_iff.mp hx)
    (EReal.coe_le_coe_iff.mpr hxy))

@[simp] theorem decayingDomain_eq_univ_iff {μ : ℕ} {k : ℝ} :
    decayingDomain μ k = Set.univ ↔ decayingSingPoint μ k = ⊥ := by
  constructor
  · intro huniv
    rcases eq_bot_or_bot_lt (decayingSingPoint μ k) with hbot | hlt
    · exact hbot
    · exfalso
      induction h : decayingSingPoint μ k using EReal.rec with
      | bot => exact hlt.ne' h
      | coe b =>
        have hb : b ∈ decayingDomain μ k := huniv ▸ Set.mem_univ b
        rw [mem_decayingDomain_iff, h] at hb
        exact lt_irrefl _ hb
      | top =>
        have h0 : (0 : ℝ) ∈ decayingDomain μ k := huniv ▸ Set.mem_univ 0
        rw [mem_decayingDomain_iff, h] at h0
        exact not_top_lt h0
  · intro hbot
    ext x
    simp [mem_decayingDomain_iff, hbot, EReal.bot_lt_coe]

theorem isRealPainleveIIMuOn_decayingSol (μ : ℕ) (k : ℝ) :
    IsRealPainleveIIMuOn μ (decayingSol μ k) (decayingDomain μ k) := by
  rw [isRealPainleveIIMuOn_iff]
  refine ⟨isOpen_decayingDomain μ k, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨a₀, ha₀, y, hy, ht⟩ := mem_decayingDomain_iff_exists.mp hx
    have heq := (eq_decayingSol_of_isRealPainleveIIMuOn hy ht).2.2
    rw [isRealPainleveIIMuOn_iff] at hy
    have hev : decayingSol μ k =ᶠ[𝓝 x] y := by
      filter_upwards [isOpen_Ioi.mem_nhds ha₀] with t ht' using heq t ht'
    exact (hy.2.1.contDiffAt (isOpen_Ioi.mem_nhds ha₀) |>.congr_of_eventuallyEq hev)
      |>.contDiffWithinAt
  · obtain ⟨a₀, ha₀, y, hy, ht⟩ := mem_decayingDomain_iff_exists.mp hx
    have heq := (eq_decayingSol_of_isRealPainleveIIMuOn hy ht).2.2
    rw [isRealPainleveIIMuOn_iff] at hy
    have hev : decayingSol μ k =ᶠ[𝓝 x] y := by
      filter_upwards [isOpen_Ioi.mem_nhds ha₀] with t ht' using heq t ht'
    have hev1 : deriv (decayingSol μ k) =ᶠ[𝓝 x] deriv y := hev.deriv
    rw [hev1.deriv_eq, hy.2.2 x ha₀, heq x ha₀]

theorem isRealPainleveIIMu_decayingSol_of_eq_bot (μ : ℕ) {k : ℝ}
    (h : decayingSingPoint μ k = ⊥) : IsRealPainleveIIMu μ (decayingSol μ k) := by
  have hon := isRealPainleveIIMuOn_decayingSol μ k
  rw [decayingDomain_eq_univ_iff.mpr h, isRealPainleveIIMuOn_iff] at hon
  rw [isRealPainleveIIMu_iff]
  exact ⟨contDiffOn_univ.mp hon.2.1, fun x ↦ hon.2.2 x (Set.mem_univ x)⟩

/-- Integral-equation representation of `decayingSol μ k` on
$(X_0, \infty)$ for sufficiently large $X_0$. -/
theorem exists_integral_eq_decayingSol (μ : ℕ) (k : ℝ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ Set.Ioi X₀ ⊆ decayingDomain μ k ∧
      ∀ x > X₀, IntegrableOn (fun t ↦
          (genAiryF μ x * genAiryG μ t - genAiryF μ t * genAiryG μ x) *
            decayingSol μ k t ^ 3) (Set.Ioi x) ∧
        decayingSol μ k x = k * genAiryF μ x + ∫ t in Set.Ioi x,
          (genAiryF μ x * genAiryG μ t - genAiryF μ t * genAiryG μ x) *
            decayingSol μ k t ^ 3 ∧
        deriv (decayingSol μ k) x = k * deriv (genAiryF μ) x +
          deriv (genAiryF μ) x * (∫ t in Set.Ioi x, genAiryG μ t * decayingSol μ k t ^ 3) -
          deriv (genAiryG μ) x * (∫ t in Set.Ioi x, genAiryF μ t * decayingSol μ k t ^ 3) := by
  obtain ⟨X₀, yFam, hX₀, hp, _⟩ := exists_uniform_volterra_family μ (abs_nonneg k)
  obtain ⟨hy, ht, _, hint_eq⟩ := hp k le_rfl
  obtain ⟨_, hsub, heq⟩ := eq_decayingSol_of_isRealPainleveIIMuOn hy ht
  refine ⟨X₀, hX₀, hsub, fun x hx ↦ ?_⟩
  obtain ⟨hint, hyeq, hdyeq⟩ := hint_eq x hx
  have hev_x : decayingSol μ k =ᶠ[𝓝 x] yFam k := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht' using heq t ht'
  have hcongr : ∀ G : ℝ → ℝ, ∫ t in Set.Ioi x, G t * decayingSol μ k t ^ 3 =
      ∫ t in Set.Ioi x, G t * yFam k t ^ 3 := fun G ↦
    setIntegral_congr_fun measurableSet_Ioi fun t ht' ↦ by rw [heq t (lt_trans hx ht')]
  refine ⟨hint.congr_fun (fun t ht' ↦ by dsimp only; rw [heq t (lt_trans hx ht')])
    measurableSet_Ioi, ?_, ?_⟩
  · rw [heq x hx, hcongr _, hyeq]
  · rw [hev_x.deriv_eq, hcongr _, hcongr _, hdyeq]

theorem tendsto_decayingSol_div_genAiryF (μ : ℕ) (k : ℝ) :
    Tendsto (fun x ↦ decayingSol μ k x / genAiryF μ x) atTop (𝓝 k) := by
  obtain ⟨X₀, yFam, _, hp, _⟩ := exists_uniform_volterra_family μ (abs_nonneg k)
  obtain ⟨hy, ht, _⟩ := hp k le_rfl
  have heq := (eq_decayingSol_of_isRealPainleveIIMuOn hy ht).2.2
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop X₀] with x hx
  rw [heq x hx]

theorem tendsto_deriv_decayingSol_div_deriv_genAiryF (μ : ℕ) (k : ℝ) :
    Tendsto (fun x ↦ deriv (decayingSol μ k) x / deriv (genAiryF μ) x) atTop (𝓝 k) := by
  obtain ⟨X₀, yFam, _, hp, _⟩ := exists_uniform_volterra_family μ (abs_nonneg k)
  obtain ⟨hy, ht, hdt, _⟩ := hp k le_rfl
  have heq := (eq_decayingSol_of_isRealPainleveIIMuOn hy ht).2.2
  refine hdt.congr' ?_
  filter_upwards [eventually_gt_atTop X₀] with x hx
  have hev : decayingSol μ k =ᶠ[𝓝 x] yFam k := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht' using heq t ht'
  rw [hev.deriv_eq]

/-- Global real uniqueness: any global real solution of $\mathrm{P}_{\mathrm{II}}(\mu)$ asymptotic
to $k f_\mu(x)$ forces `decayingSingPoint μ k = ⊥` and agrees with `decayingSol μ k` on
$\mathbb{R}$. -/
theorem eq_decayingSol_of_isRealPainleveIIMu {μ : ℕ} {k : ℝ} {y : ℝ → ℝ}
    (hy : IsRealPainleveIIMu μ y)
    (ht : Tendsto (fun x ↦ y x / genAiryF μ x) atTop (𝓝 k)) :
    decayingSingPoint μ k = ⊥ ∧ ∀ x : ℝ, y x = decayingSol μ k x := by
  have hall : ∀ x : ℝ, x ∈ decayingDomain μ k ∧ y x = decayingSol μ k x := fun x ↦ by
    have h := eq_decayingSol_of_isRealPainleveIIMuOn
      (hy.isRealPainleveIIMuOn (J := Set.Ioi (x - 1)) isOpen_Ioi) ht
    exact ⟨h.2.1 (by linarith : x - 1 < x), (h.2.2 x (by linarith)).symm⟩
  refine ⟨decayingDomain_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun x ↦ (hall x).1),
    fun x ↦ (hall x).2⟩

/-- Global complex-line uniqueness: any global complex-valued $C^2$ solution $y : \mathbb{R} \to
\mathbb{C}$ of $\mathrm{P}_{\mathrm{II}}(\mu)$ asymptotic to $k f_\mu(x)$ for a real parameter
$k \in \mathbb{R}$ is real-valued on $\mathbb{R}$, forces `decayingSingPoint μ k = ⊥`, and agrees
with `decayingSol μ k`. -/
theorem eq_ofReal_decayingSol_of_isComplexLinePainleveIIMu {μ : ℕ} {k : ℝ} {y : ℝ → ℂ}
    (hy : IsComplexLinePainleveIIMu μ y)
    (ht : Tendsto (fun x ↦ y x / (genAiryF μ x : ℂ)) atTop (𝓝 (k : ℂ))) :
    decayingSingPoint μ k = ⊥ ∧ ∀ x : ℝ, y x = (decayingSol μ k x : ℂ) := by
  rw [isComplexLinePainleveIIMu_iff] at hy
  rcases hy with ⟨hcd, hode⟩
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  let z : ℝ → ℂ := fun x ↦ conjL (y x)
  have hcd_z : ContDiff ℝ 2 z := conjL.contDiff.comp hcd
  have hd_y : ∀ x, HasDerivAt y (deriv y x) x :=
    fun x ↦ ((hcd.differentiable (by decide)) x).hasDerivAt
  have hcd_dy : ContDiff ℝ 1 (deriv y) :=
    contDiffOn_univ.mp ((contDiffOn_univ.mpr hcd).deriv_of_isOpen isOpen_univ (m := 1)
      (by norm_num))
  have hd_dy : ∀ x, HasDerivAt (deriv y) (deriv (deriv y) x) x :=
    fun x ↦ ((hcd_dy.differentiable (by decide)) x).hasDerivAt
  have hdz : deriv z = fun x ↦ conjL (deriv y x) :=
    funext fun x ↦ (hasDerivAt_clm_comp conjL (hd_y x)).deriv
  have hode_z : ∀ x : ℝ, deriv (deriv z) x = 2 * z x ^ 3 + (x : ℂ) ^ μ * z x := fun x ↦ by
    rw [hdz, (hasDerivAt_clm_comp conjL (hd_dy x)).deriv, hode x]
    change starRingEnd ℂ (2 * y x ^ 3 + (x : ℂ) ^ μ * y x) =
      2 * (starRingEnd ℂ (y x)) ^ 3 + (x : ℂ) ^ μ * starRingEnd ℂ (y x)
    simp [map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal]
  have ht_z : Tendsto (fun x ↦ z x / (genAiryF μ x : ℂ)) atTop (𝓝 (k : ℂ)) := by
    have h := (Complex.continuous_conj.tendsto (k : ℂ)).comp ht
    rw [Complex.conj_ofReal] at h
    refine h.congr fun x ↦ ?_
    change starRingEnd ℂ (y x / (genAiryF μ x : ℂ)) = starRingEnd ℂ (y x) / (genAiryF μ x : ℂ)
    rw [map_div₀, Complex.conj_ofReal]
  have hy_real : ∀ x : ℝ, y x = ((y x).re : ℂ) := fun x ↦ by
    have heq : y x = z x := eqOn_Ioi_of_complexPainleve_tendsto (a := x - 1)
      hcd.contDiffOn (fun t _ ↦ hode t) ht hcd_z.contDiffOn (fun t _ ↦ hode_z t) ht_z
      x (by linarith)
    have him : (y x).im = -(y x).im := by
      have := congrArg Complex.im heq
      simpa [z, conjL] using this
    exact Complex.ext rfl (by simp; linarith)
  have hu_sol : IsRealPainleveIIMu μ (fun x ↦ (y x).re) := by
    have hfn : (fun x ↦ ((y x).re : ℂ)) = y := funext fun x ↦ (hy_real x).symm
    rw [← isComplexLinePainleveIIMu_ofReal_iff, hfn, isComplexLinePainleveIIMu_iff]
    exact ⟨hcd, hode⟩
  have hu_tend : Tendsto (fun x ↦ (y x).re / genAiryF μ x) atTop (𝓝 k) := by
    have h := (Complex.continuous_re.tendsto (k : ℂ)).comp ht
    rw [Complex.ofReal_re] at h
    exact h.congr fun x ↦ Complex.div_ofReal_re (y x) (genAiryF μ x)
  obtain ⟨hbot, heq_u⟩ := eq_decayingSol_of_isRealPainleveIIMu hu_sol hu_tend
  exact ⟨hbot, fun x ↦ (hy_real x).trans (congrArg Complex.ofReal (heq_u x))⟩

@[simp] theorem decayingSingPoint_zero (μ : ℕ) : decayingSingPoint μ 0 = ⊥ :=
  (eq_decayingSol_of_isRealPainleveIIMu (isRealPainleveIIMu_zero μ) (by simp)).1

@[simp] theorem decayingSol_zero (μ : ℕ) (x : ℝ) : decayingSol μ 0 x = 0 :=
  ((eq_decayingSol_of_isRealPainleveIIMu (isRealPainleveIIMu_zero μ) (by simp)).2 x).symm

/-! ### Blow-Up Alternative, Continuous Parameter Dependence, and Right-Half-Line Positivity -/

private def clampR (R u : ℝ) : ℝ := max (-R) (min R u)

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : |clampR R u| ≤ R :=
  abs_le.mpr ⟨le_max_of_le_left le_rfl, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_of_abs_le {R u : ℝ} (hu : |u| ≤ R) : clampR R u = u := by
  rw [clampR, min_eq_right (abs_le.mp hu).2, max_eq_right (abs_le.mp hu).1]

private lemma abs_clampR_sub_le (R u v : ℝ) : |clampR R u - clampR R v| ≤ |u - v| := by
  have hmin : ∀ x y : ℝ, min R x - min R y ≤ |x - y| := fun x y ↦ by
    have hx : x - |x - y| ≤ y := by linarith [le_abs_self (x - y)]
    linarith [le_min ((sub_le_self (min R x) (abs_nonneg (x - y))).trans (min_le_left R x))
      ((sub_le_sub_right (min_le_right R x) _).trans hx)]
  have hmax : ∀ x y : ℝ, max (-R) x - max (-R) y ≤ |x - y| := fun x y ↦ by
    have hxy : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
    linarith [max_le ((le_max_left (-R) y).trans (le_add_of_nonneg_right (abs_nonneg (x - y))))
      (hxy.trans (add_le_add (le_max_right (-R) y) le_rfl))]
  have hmin_abs : |min R u - min R v| ≤ |u - v| :=
    abs_sub_le_iff.mpr ⟨hmin u v, by simpa [abs_sub_comm] using hmin v u⟩
  exact abs_sub_le_iff.mpr ⟨(hmax (min R u) (min R v)).trans hmin_abs,
    (hmax (min R v) (min R u)).trans (by simpa [abs_sub_comm (min R u) (min R v)] using hmin_abs)⟩

private def truncP2Field (μ : ℕ) (R t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, 2 * clampR R p.1 ^ 3 + t ^ μ * clampR R p.1)

private lemma continuous_uncurry_truncP2Field (μ : ℕ) (R : ℝ) :
    Continuous (Function.uncurry (truncP2Field μ R)) := by
  have hc : Continuous fun q : ℝ × (ℝ × ℝ) ↦ clampR R q.2.1 :=
    continuous_const.max (continuous_const.min (continuous_fst.comp continuous_snd))
  exact (continuous_snd.comp continuous_snd).prodMk
    ((continuous_const.mul (hc.pow 3)).add ((continuous_fst.pow μ).mul hc))

private lemma lipschitz_truncP2Field (μ : ℕ) {a b R : ℝ} (hR : 0 ≤ R) :
    ∀ t ∈ Set.Icc a b, ∀ p q : ℝ × ℝ,
      ‖truncP2Field μ R t p - truncP2Field μ R t q‖ ≤
        (1 + 6 * R ^ 2 + max |a| |b| ^ μ) * ‖p - q‖ := by
  set T := max |a| |b|
  set K := 1 + 6 * R ^ 2 + T ^ μ
  have hT_nn : 0 ≤ T := le_trans (abs_nonneg a) (le_max_left _ _)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  intro t ht p q
  have ht_abs : |t| ≤ T := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
  have ht_pow : |t ^ μ| ≤ T ^ μ := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs μ
  set u := clampR R p.1; set v := clampR R q.1
  have hu : |u| ≤ R := abs_clampR_le hR p.1
  have hv : |v| ≤ R := abs_clampR_le hR q.1
  have huv : |u - v| ≤ ‖p - q‖ := (abs_clampR_sub_le R p.1 q.1).trans (le_max_left _ _)
  have hpoly : |2 * (u ^ 2 + u * v + v ^ 2) + t ^ μ| ≤ 6 * R ^ 2 + T ^ μ := by
    have h1 : |u| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
    have h2 : |v| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
    have h3 : |u| * |v| ≤ R * R := mul_le_mul hu hv (abs_nonneg v) hR
    have htri : |u ^ 2 + u * v + v ^ 2| ≤ |u ^ 2| + |u * v| + |v ^ 2| := by
      linarith [abs_add_le (u ^ 2 + u * v) (v ^ 2), abs_add_le (u ^ 2) (u * v)]
    simp only [abs_mul, abs_pow] at htri
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg zero_le_two]; nlinarith)
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1K : (1 : ℝ) ≤ K := by dsimp [K]; linarith [sq_nonneg R, pow_nonneg hT_nn μ]
  refine max_le ((le_max_right |p.1 - q.1| |p.2 - q.2|).trans
    (le_mul_of_one_le_left ((abs_nonneg _).trans (le_max_right _ _)) h1K)) ?_
  dsimp only [truncP2Field]
  rw [show (2 * u ^ 3 + t ^ μ * u) - (2 * v ^ 3 + t ^ μ * v) =
    (2 * (u ^ 2 + u * v + v ^ 2) + t ^ μ) * (u - v) by ring, abs_mul]
  exact (mul_le_mul hpoly huv (abs_nonneg _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))

private lemma glue_painleve_two_open {μ : ℕ} {a c d : ℝ} (hcd : c < d) (_hac : a ≤ c)
    {y₁ y₂ : ℝ → ℝ} (h₁ : IsRealPainleveIIMuOn μ y₁ (Set.Ioo a d))
    (h₂ : IsRealPainleveIIMuOn μ y₂ (Set.Ioi c))
    (heq : ∀ t ∈ Set.Ioo c d, y₁ t = y₂ t) :
    ∃ z : ℝ → ℝ, IsRealPainleveIIMuOn μ z (Set.Ioi a) ∧
      (∀ t ∈ Set.Ioo a d, z t = y₁ t) ∧ (∀ t > c, z t = y₂ t) := by
  set m := (c + d) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hmd : m < d := by dsimp [m]; linarith
  let z : ℝ → ℝ := fun t ↦ if t ≤ m then y₁ t else y₂ t
  have hz₁ : ∀ t ∈ Set.Ioo a d, z t = y₁ t := fun t ht ↦ by
    dsimp [z]; split_ifs with htm
    · rfl
    · exact (heq t ⟨lt_trans hcm (not_le.mp htm), ht.2⟩).symm
  have hz₂ : ∀ t > c, z t = y₂ t := fun t ht ↦ by
    dsimp [z]; split_ifs with htm
    · exact heq t ⟨ht, lt_of_le_of_lt htm hmd⟩
    · rfl
  rw [isRealPainleveIIMuOn_iff] at h₁ h₂
  refine ⟨z, ?_, hz₁, hz₂⟩
  rw [isRealPainleveIIMuOn_iff]
  refine ⟨isOpen_Ioi, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases lt_or_ge x d with hxd | hdx
    · exact (h₁.2.1.contDiffAt (isOpen_Ioo.mem_nhds ⟨hx, hxd⟩) |>.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx, hxd⟩) hz₁)).contDiffWithinAt
    · exact (h₂.2.1.contDiffAt (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hcd hdx))
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem
          (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hcd hdx)) hz₂)).contDiffWithinAt
  · rcases lt_or_ge x d with hxd | hdx
    · have hev : z =ᶠ[𝓝 x] y₁ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx, hxd⟩) hz₁
      rw [hev.deriv.deriv_eq, h₁.2.2 x ⟨hx, hxd⟩, hz₁ x ⟨hx, hxd⟩]
    · have hcx : c < x := lt_of_lt_of_le hcd hdx
      have hev : z =ᶠ[𝓝 x] y₂ := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hcx) hz₂
      rw [hev.deriv.deriv_eq, h₂.2.2 x hcx, hz₂ x hcx]

/-- **Blow-up alternative**: if `decayingSingPoint μ k = (b : EReal)` is finite, then
`decayingSol μ k` is unbounded on $(b, b + \delta)$ for every $\delta > 0$. -/
theorem unbounded_decayingSol_of_decayingSingPoint_eq_coe {μ : ℕ} {k b : ℝ}
    (hb : decayingSingPoint μ k = (b : EReal)) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ Set.Ioo b (b + δ), M < |decayingSol μ k x| := by
  by_contra! hbd
  set x₀ := b + δ / 2
  have hbx₀ : b < x₀ := by dsimp [x₀]; linarith
  have hsub_dom : Set.Ioi b ⊆ decayingDomain μ k := fun t ht ↦
    mem_decayingDomain_iff.mpr (hb ▸ EReal.coe_lt_coe_iff.mpr ht)
  have hy_sol := isRealPainleveIIMuOn_decayingSol μ k
  rw [isRealPainleveIIMuOn_iff] at hy_sol
  have hcd_dy := hy_sol.2.1.deriv_of_isOpen hy_sol.1 (m := 1) (by norm_num)
  set M' := max M 0
  set R := M' + |decayingSol μ k x₀| + 2
  have hR_pos : 0 < R := by dsimp [R, M']; positivity
  have hy_le : ∀ t ∈ Set.Ioc b x₀, |decayingSol μ k t| ≤ R - 2 := fun t ht ↦ by
    have h1 : |decayingSol μ k t| ≤ M' :=
      (hbd t ⟨ht.1, by dsimp [x₀] at ht; linarith [ht.2]⟩).trans (le_max_left _ _)
    dsimp [R]; linarith [abs_nonneg (decayingSol μ k x₀)]
  let F := truncP2Field μ R
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (b - 1) (x₀ + 1) ×ˢ Set.univ) :=
    (continuous_uncurry_truncP2Field μ R).continuousOn
  have hF_lip := lipschitz_truncP2Field μ (a := b - 1) (b := x₀ + 1) hR_pos.le
  have hx₀_mem : x₀ ∈ Set.Icc (b - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  let p₀ : ℝ × ℝ := (decayingSol μ k x₀, deriv (decayingSol μ k) x₀)
  let γ : ℝ → ℝ × ℝ := ODE.nonautFlow F (b - 1) (x₀ + 1) x₀ p₀
  have hγ_cont := ODE.continuousOn_nonautFlow hx₀_mem hF_cont hF_lip p₀
  have hγ_deriv : ∀ t ∈ Set.Ioo (b - 1) (x₀ + 1), HasDerivAt γ (F t (γ t)) t :=
    fun t ht ↦ ODE.hasDerivAt_nonautFlow hx₀_mem hF_cont hF_lip p₀ ht
  have hγ_eq : ∀ t ∈ Set.Ioo b x₀, γ t = (decayingSol μ k t, deriv (decayingSol μ k) t) :=
    fun t ht ↦ by
      have hsub_c : Set.Icc t x₀ ⊆ decayingDomain μ k :=
        fun s hs ↦ hsub_dom (lt_of_lt_of_le ht.1 hs.1)
      have hsub_big : Set.Icc t x₀ ⊆ Set.Icc (b - 1) (x₀ + 1) :=
        fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩
      let σ : ℝ → ℝ × ℝ := fun s ↦ (decayingSol μ k s, deriv (decayingSol μ k) s)
      have hσ_cont : ContinuousOn σ (Set.Icc t x₀) :=
        (hy_sol.2.1.continuousOn.mono hsub_c).prodMk (hcd_dy.continuousOn.mono hsub_c)
      have hσ_deriv : ∀ s ∈ Set.Ioo t x₀, HasDerivAt σ (F s (σ s)) s := fun s hs ↦ by
        have hsd : s ∈ decayingDomain μ k := hsub_dom (lt_trans ht.1 hs.1)
        have hd1 := ((hy_sol.2.1.contDiffAt (hy_sol.1.mem_nhds hsd)).differentiableAt
          (by decide)).hasDerivAt
        have hd2 := ((hcd_dy.contDiffAt (hy_sol.1.mem_nhds hsd)).differentiableAt
          (by decide)).hasDerivAt
        have hclamp : clampR R (decayingSol μ k s) = decayingSol μ k s :=
          clampR_eq_of_abs_le ((hy_le s ⟨lt_trans ht.1 hs.1, hs.2.le⟩).trans (by linarith))
        refine hd1.prodMk (hd2.congr_deriv ?_)
        rw [hy_sol.2.2 s hsd]; dsimp [F, σ, truncP2Field]; rw [hclamp]
      have hflow_t := ODE.eq_nonautFlow_of_hasDerivAt ⟨ht.2.le, le_rfl⟩
        (hF_cont.mono (Set.prod_mono hsub_big Subset.rfl))
        (fun s hs ↦ hF_lip s (hsub_big hs)) hσ_cont rfl hσ_deriv ⟨le_rfl, ht.2.le⟩
      have hflow_γ := ODE.eq_nonautFlow_of_hasDerivAt ⟨ht.2.le, le_rfl⟩
        (hF_cont.mono (Set.prod_mono hsub_big Subset.rfl))
        (fun s hs ↦ hF_lip s (hsub_big hs)) (hγ_cont.mono hsub_big)
        (ODE.nonautFlow_init F hx₀_mem p₀)
        (fun s hs ↦ hγ_deriv s ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩) ⟨le_rfl, ht.2.le⟩
      exact hflow_γ.trans hflow_t.symm
  have hb_mem : b ∈ Set.Icc (b - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  have hγ1_cont_at : ContinuousAt (fun t ↦ |(γ t).1|) b :=
    continuous_abs.continuousAt.comp
      (continuous_fst.continuousAt.comp (hγ_cont.continuousAt
        (Icc_mem_nhds (by linarith) (by linarith))))
  have hγb_le : |(γ b).1| ≤ R - 2 := by
    have hnb : (𝓝[Set.Ioo b x₀] b).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hbx₀.ne]
      exact ⟨le_rfl, hbx₀.le⟩
    exact le_of_tendsto (hγ1_cont_at.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [hγ_eq t ht]; exact hy_le t ⟨ht.1, ht.2.le⟩)
  obtain ⟨η₀, hη₀_pos, hη₀_ball⟩ := Metric.continuousAt_iff.mp hγ1_cont_at 1 zero_lt_one
  set η := min η₀ (1 / 2)
  have hη_pos : 0 < η := lt_min hη₀_pos (by norm_num)
  have hγ_le_R : ∀ t ∈ Set.Ioo (b - η) x₀, |(γ t).1| ≤ R := fun t ht ↦ by
    rcases lt_or_ge b t with hbt | htb
    · rw [hγ_eq t ⟨hbt, ht.2⟩]; linarith [hy_le t ⟨hbt, ht.2.le⟩]
    · have hdist : dist t b < η₀ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith [ht.1, min_le_left η₀ (1 / 2)]
      have hlt := hη₀_ball hdist
      rw [Real.dist_eq] at hlt
      linarith [(abs_lt.mp hlt).2, hγb_le]
  have hγ_sol : IsRealPainleveIIMuOn μ (fun t ↦ (γ t).1) (Set.Ioo (b - η) x₀) := by
    refine isRealPainleveIIMuOn_of_hasDerivAt (y' := fun t ↦ (γ t).2) isOpen_Ioo
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hγ_deriv t ⟨by linarith [ht.1, min_le_right η₀ (1 / 2)], by linarith [ht.2]⟩))
    · have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hγ_deriv t ⟨by linarith [ht.1, min_le_right η₀ (1 / 2)], by linarith [ht.2]⟩))
      refine hd.congr_deriv ?_
      change 2 * clampR R (γ t).1 ^ 3 + t ^ μ * clampR R (γ t).1 =
        2 * (γ t).1 ^ 3 + t ^ μ * (γ t).1
      rw [clampR_eq_of_abs_le (hγ_le_R t ht)]
  have hy_b : IsRealPainleveIIMuOn μ (decayingSol μ k) (Set.Ioi b) := by
    rw [isRealPainleveIIMuOn_iff]
    exact ⟨isOpen_Ioi, hy_sol.2.1.mono hsub_dom, fun t ht ↦ hy_sol.2.2 t (hsub_dom ht)⟩
  obtain ⟨z, hz_sol, _, hz_right⟩ := glue_painleve_two_open hbx₀ (by linarith) hγ_sol hy_b
    fun t ht ↦ congrArg Prod.fst (hγ_eq t ht)
  have hz_tend : Tendsto (fun t ↦ z t / genAiryF μ t) atTop (𝓝 k) := by
    refine (tendsto_decayingSol_div_genAiryF μ k).congr' ?_
    filter_upwards [eventually_gt_atTop b] with t ht
    rw [hz_right t ht]
  have hle := (eq_decayingSol_of_isRealPainleveIIMuOn hz_sol hz_tend).1
  rw [hb, EReal.coe_le_coe_iff] at hle
  linarith

/-- Uniform stability and domain persistence of `decayingSol μ k` and its derivative on compact
intervals $[a, b] \subseteq \text{decayingDomain }\mu\,k_0$. -/
theorem exists_Icc_subset_decayingDomain_and_uniform_close (μ : ℕ) (k₀ : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ decayingDomain μ k₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k : ℝ, |k - k₀| < δ → Set.Icc a b ⊆ decayingDomain μ k ∧
      ∀ x ∈ Set.Icc a b, |decayingSol μ k x - decayingSol μ k₀ x| < ε ∧
        |deriv (decayingSol μ k) x - deriv (decayingSol μ k₀) x| < ε := by
  have ha_mem : a ∈ decayingDomain μ k₀ := hsub ⟨le_rfl, hab⟩
  obtain ⟨a', ha'a, ha'_mem⟩ : ∃ a' < a, a' ∈ decayingDomain μ k₀ := by
    obtain ⟨a₀, ha₀, y, hy, ht⟩ := mem_decayingDomain_iff_exists.mp ha_mem
    refine ⟨(a₀ + a) / 2, by linarith,
      (eq_decayingSol_of_isRealPainleveIIMuOn hy ht).2.1 (by linarith : a₀ < (a₀ + a) / 2)⟩
  set Kpar := |k₀| + 1
  obtain ⟨X₀, yFam, hX₀_ge, hpFam, hcontFam⟩ :=
    exists_uniform_volterra_family μ (by dsimp [Kpar]; positivity : 0 ≤ Kpar)
  set X₁ := max b X₀ + 1
  have hbX₁ : b < X₁ := by dsimp [X₁]; linarith [le_max_left b X₀]
  have hX₀X₁ : X₀ < X₁ := by dsimp [X₁]; linarith [le_max_right b X₀]
  have ha'X₁ : a' < X₁ := lt_of_lt_of_le ha'a (hab.trans hbX₁.le)
  have hsub_k₀ : Set.Icc a' (X₁ + 1) ⊆ decayingDomain μ k₀ :=
    fun t ht ↦ mem_decayingDomain_of_ge ha'_mem ht.1
  have hy_k₀ := isRealPainleveIIMuOn_decayingSol μ k₀
  rw [isRealPainleveIIMuOn_iff] at hy_k₀
  have hcd_dy₀ := hy_k₀.2.1.deriv_of_isOpen hy_k₀.1 (m := 1) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy_k₀.2.1.continuousOn.mono hsub_k₀)
  set R := max M₀ 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let F := truncP2Field μ R
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc a' (X₁ + 1) ×ˢ Set.univ) :=
    (continuous_uncurry_truncP2Field μ R).continuousOn
  have hF_lip := lipschitz_truncP2Field μ (a := a') (b := X₁ + 1) hR_pos.le
  set Klip := 1 + 6 * R ^ 2 + max |a'| |X₁ + 1| ^ μ
  have hX₁_mem : X₁ ∈ Set.Icc a' (X₁ + 1) := ⟨ha'X₁.le, by linarith⟩
  let p : ℝ → ℝ × ℝ := fun k ↦ (yFam k X₁, deriv (yFam k) X₁)
  let γ : ℝ → ℝ → ℝ × ℝ := fun k ↦ ODE.nonautFlow F a' (X₁ + 1) X₁ (p k)
  have hk₀_abs : |k₀| ≤ Kpar := by dsimp [Kpar]; linarith
  have heq_k₀_tail := (eq_decayingSol_of_isRealPainleveIIMuOn (hpFam k₀ hk₀_abs).1
    (hpFam k₀ hk₀_abs).2.1).2.2
  have hp_k₀ : p k₀ = (decayingSol μ k₀ X₁, deriv (decayingSol μ k₀) X₁) := by
    have hev : decayingSol μ k₀ =ᶠ[𝓝 X₁] yFam k₀ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hX₀X₁) fun t ht ↦ heq_k₀_tail t ht
    exact Prod.ext (heq_k₀_tail X₁ hX₀X₁).symm hev.deriv_eq.symm
  have hγ_k₀ : Set.EqOn (fun t ↦ (decayingSol μ k₀ t, deriv (decayingSol μ k₀) t)) (γ k₀)
      (Set.Icc a' (X₁ + 1)) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt hX₁_mem hF_cont hF_lip
      ((hy_k₀.2.1.continuousOn.mono hsub_k₀).prodMk (hcd_dy₀.continuousOn.mono hsub_k₀))
      hp_k₀.symm fun t ht ↦ ?_
    have htd : t ∈ decayingDomain μ k₀ := hsub_k₀ (Set.Ioo_subset_Icc_self ht)
    have hd1 := ((hy_k₀.2.1.contDiffAt (hy_k₀.1.mem_nhds htd)).differentiableAt
      (by decide)).hasDerivAt
    have hd2 := ((hcd_dy₀.contDiffAt (hy_k₀.1.mem_nhds htd)).differentiableAt
      (by decide)).hasDerivAt
    have hclamp : clampR R (decayingSol μ k₀ t) = decayingSol μ k₀ t := by
      apply clampR_eq_of_abs_le
      have h1 := hM₀ t (Set.Ioo_subset_Icc_self ht)
      rw [Real.norm_eq_abs] at h1
      dsimp [R]; linarith [le_max_left M₀ 0]
    refine hd1.prodMk (hd2.congr_deriv ?_)
    rw [hy_k₀.2.2 t htd]; dsimp [F, truncP2Field]; rw [hclamp]
  have hp_cont : ContinuousAt p k₀ := by
    refine (hcontFam X₁ hX₀X₁).continuousAt (Metric.closedBall_mem_nhds_of_mem ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; dsimp [Kpar]; linarith
  set Cexp := Real.exp (Klip * (X₁ + 1 - a'))
  have hCexp_pos : 0 < Cexp := Real.exp_pos _
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hp_cont
    (min ε 1 / Cexp) (div_pos (lt_min hε zero_lt_one) hCexp_pos)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun k hk ↦ ?_⟩
  have hk_abs : |k| ≤ Kpar := by
    have : |k| - |k₀| ≤ |k - k₀| := abs_sub_abs_le_abs_sub k k₀
    dsimp [Kpar]; linarith [lt_of_lt_of_le hk (min_le_right δ₀ 1)]
  have hp_dist : dist (p k) (p k₀) < min ε 1 / Cexp :=
    hδ₀ (by rw [Real.dist_eq]; exact lt_of_lt_of_le hk (min_le_left δ₀ 1))
  have hγ_close : ∀ t ∈ Set.Icc a' (X₁ + 1),
      dist (γ k t) (decayingSol μ k₀ t, deriv (decayingSol μ k₀) t) < min ε 1 := fun t ht ↦ by
    rw [show (decayingSol μ k₀ t, deriv (decayingSol μ k₀) t) = γ k₀ t from hγ_k₀ ht]
    have hst := ODE.dist_nonautFlow_self_le hX₁_mem ht hF_cont hF_lip (p k) (p k₀)
    have habs_le : |t - X₁| ≤ X₁ + 1 - a' :=
      abs_le.mpr ⟨by linarith [ht.1, ha'X₁], by linarith [ht.2, ha'X₁]⟩
    have hK_nn : 0 ≤ Klip := by
      dsimp [Klip]; have := le_trans (abs_nonneg a') (le_max_left |a'| |X₁ + 1|); positivity
    have hexp_le : Real.exp (Klip * |t - X₁|) ≤ Cexp :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le hK_nn)
    calc dist (γ k t) (γ k₀ t)
        ≤ dist (p k) (p k₀) * Real.exp (Klip * |t - X₁|) := hst
      _ ≤ dist (p k) (p k₀) * Cexp := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < (min ε 1 / Cexp) * Cexp := mul_lt_mul_of_pos_right hp_dist hCexp_pos
      _ = min ε 1 := div_mul_cancel₀ _ hCexp_pos.ne'
  have hγ_le_R : ∀ t ∈ Set.Icc a' (X₁ + 1), |(γ k t).1| ≤ R := fun t ht ↦ by
    have hc := (le_max_left _ _).trans (hγ_close t ht).le
    rw [Real.dist_eq] at hc
    have hm := hM₀ t ht; rw [Real.norm_eq_abs] at hm
    have h1 : |(γ k t).1| - |decayingSol μ k₀ t| ≤ |(γ k t).1 - decayingSol μ k₀ t| :=
      abs_sub_abs_le_abs_sub _ _
    dsimp [R]; linarith [le_max_left M₀ 0, min_le_right ε 1]
  have hγ_deriv_k : ∀ t ∈ Set.Ioo a' (X₁ + 1), HasDerivAt (γ k) (F t (γ k t)) t :=
    fun t ht ↦ ODE.hasDerivAt_nonautFlow hX₁_mem hF_cont hF_lip (p k) ht
  have hγ_sol : IsRealPainleveIIMuOn μ (fun t ↦ (γ k t).1) (Set.Ioo a' (X₁ + 1)) := by
    refine isRealPainleveIIMuOn_of_hasDerivAt (y' := fun t ↦ (γ k t).2) isOpen_Ioo
      (fun t ht ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hγ_deriv_k t ht))
      (fun t ht ↦ ?_)
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv_k t ht)).congr_deriv ?_
    change 2 * clampR R (γ k t).1 ^ 3 + t ^ μ * clampR R (γ k t).1 =
      2 * (γ k t).1 ^ 3 + t ^ μ * (γ k t).1
    rw [clampR_eq_of_abs_le (hγ_le_R t (Set.Ioo_subset_Icc_self ht))]
  set c := max a' X₀
  have hc_lt : c < X₁ + 1 := by linarith [max_lt ha'X₁ hX₀X₁]
  have hyFam_sol := (hpFam k hk_abs).1
  have hyFam_c : IsRealPainleveIIMuOn μ (yFam k) (Set.Ioi c) := by
    rw [isRealPainleveIIMuOn_iff] at hyFam_sol ⊢
    exact ⟨isOpen_Ioi, hyFam_sol.2.1.mono (Set.Ioi_subset_Ioi (le_max_right _ _)),
      fun t ht ↦ hyFam_sol.2.2 t (lt_of_le_of_lt (le_max_right _ _) ht)⟩
  have heq_overlap : ∀ t ∈ Set.Ioo c (X₁ + 1), (γ k t).1 = yFam k t := fun t ht ↦ by
    set uL := min t X₁
    set uR := max t X₁
    have huL_gt : c < uL := lt_min ht.1 (max_lt ha'X₁ hX₀X₁)
    have huR_lt : uR < X₁ + 1 := max_lt ht.2 (by linarith)
    have huLR : uL ≤ uR := min_le_max
    rw [isRealPainleveIIMuOn_iff] at hγ_sol hyFam_c
    have hcd_γ1 := hγ_sol.2.1.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)
    have hcd_y1 := hyFam_c.2.1.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
    have hsub1 : Set.Icc uL uR ⊆ Set.Ioo a' (X₁ + 1) :=
      fun s hs ↦ ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le huL_gt hs.1),
        lt_of_le_of_lt hs.2 huR_lt⟩
    have hsub2 : Set.Icc uL uR ⊆ Set.Ioi c := fun s hs ↦ lt_of_lt_of_le huL_gt hs.1
    let g₁ : ℝ → ℝ := fun s ↦ (γ k s).1
    let g₂ : ℝ → ℝ := yFam k
    let cf : ℝ → ℝ := fun s ↦ 2 * (g₁ s ^ 2 + g₁ s * g₂ s + g₂ s ^ 2) + s ^ μ
    have hcf_cont : ContinuousOn cf (Set.Icc uL uR) :=
      ((continuousOn_const.mul ((((hγ_sol.2.1.continuousOn.mono hsub1).pow 2).add
        ((hγ_sol.2.1.continuousOn.mono hsub1).mul (hyFam_c.2.1.continuousOn.mono hsub2))).add
        ((hyFam_c.2.1.continuousOn.mono hsub2).pow 2))).add (continuousOn_id.pow μ))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcf_cont
    set Kg := max B 0 + 1
    have hKg : 0 < Kg := by dsimp [Kg]; positivity
    let Δ : ℝ → ℝ × ℝ := fun s ↦ (g₁ s - g₂ s, deriv g₁ s - deriv g₂ s)
    let Δ' : ℝ → ℝ × ℝ := fun s ↦ (deriv g₁ s - deriv g₂ s, cf s * (g₁ s - g₂ s))
    have hX₁_init : Δ X₁ = 0 := by
      have hinit : γ k X₁ = p k := ODE.nonautFlow_init F hX₁_mem (p k)
      have hd_γ1 : deriv g₁ X₁ = (γ k X₁).2 :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt X₁
          (hγ_deriv_k X₁ ⟨ha'X₁, by linarith⟩)).deriv
      dsimp [Δ, g₁, g₂]
      rw [hd_γ1, hinit]; simp [p]
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := Δ) (f' := Δ')
      (a := uL) (b := uR) (t₀ := X₁) (δ := 0) (K := Kg) (ε := 0)
      ⟨min_le_right _ _, le_max_right _ _⟩
      (((hγ_sol.2.1.continuousOn.mono hsub1).sub (hyFam_c.2.1.continuousOn.mono hsub2)).prodMk
        ((hcd_γ1.continuousOn.mono hsub1).sub (hcd_y1.continuousOn.mono hsub2)))
      (fun s hs ↦ ?_) (by simp [hX₁_init]) (fun s hs ↦ ?_) t ⟨min_le_left _ _, le_max_left _ _⟩
    · rw [gronwallBound_ε0_δ0] at hgr
      exact sub_eq_zero.mp (Prod.ext_iff.mp (norm_le_zero_iff.mp hgr)).1
    · have hs1 := hsub1 (Set.Ioo_subset_Icc_self hs)
      have hs2 := hsub2 (Set.Ioo_subset_Icc_self hs)
      have hd1a := ((hγ_sol.2.1.contDiffAt (isOpen_Ioo.mem_nhds hs1)).differentiableAt
        (by decide)).hasDerivAt
      have hd1b := ((hyFam_c.2.1.contDiffAt (isOpen_Ioi.mem_nhds hs2)).differentiableAt
        (by decide)).hasDerivAt
      have hd2a := ((hcd_γ1.contDiffAt (isOpen_Ioo.mem_nhds hs1)).differentiableAt
        (by decide)).hasDerivAt
      have hd2b := ((hcd_y1.contDiffAt (isOpen_Ioi.mem_nhds hs2)).differentiableAt
        (by decide)).hasDerivAt
      refine (hd1a.sub hd1b).prodMk ((hd2a.sub hd2b).congr_deriv ?_)
      rw [hγ_sol.2.2 s hs1, hyFam_c.2.2 s hs2]; dsimp [Δ', cf, g₁, g₂]; ring
    · dsimp only [Δ']; rw [add_zero, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hB_le : |cf s| ≤ Kg := by
        have hm := hB s (Set.Ioo_subset_Icc_self hs); rw [Real.norm_eq_abs] at hm
        dsimp [Kg]; linarith [le_max_left B 0]
      have h1K : (1 : ℝ) ≤ Kg := by dsimp [Kg]; linarith [le_max_right B 0]
      exact max_le ((le_max_right |g₁ s - g₂ s| |deriv g₁ s - deriv g₂ s|).trans
          (le_mul_of_one_le_left ((abs_nonneg _).trans (le_max_right _ _)) h1K))
        (mul_le_mul hB_le (le_max_left _ _) (abs_nonneg _) hKg.le)
  obtain ⟨z, hz_sol, hz_left, hz_right⟩ :=
    glue_painleve_two_open hc_lt (le_max_left _ _) hγ_sol hyFam_c heq_overlap
  have hz_tend : Tendsto (fun t ↦ z t / genAiryF μ t) atTop (𝓝 k) := by
    refine (hpFam k hk_abs).2.1.congr' ?_
    filter_upwards [eventually_gt_atTop c] with t ht
    rw [hz_right t ht]
  obtain ⟨_, hz_dom, hz_eq⟩ := eq_decayingSol_of_isRealPainleveIIMuOn hz_sol hz_tend
  refine ⟨fun x hx ↦ hz_dom (lt_of_lt_of_le ha'a hx.1), fun x hx ↦ ?_⟩
  have hx_in : x ∈ Set.Ioo a' (X₁ + 1) := ⟨lt_of_lt_of_le ha'a hx.1, by linarith [hx.2, hbX₁]⟩
  have hev_sol : decayingSol μ k =ᶠ[𝓝 x] fun t ↦ (γ k t).1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_in] with t ht
    rw [hz_eq t ht.1, hz_left t ht]
  have hd_γ1 : deriv (fun t ↦ (γ k t).1) x = (γ k x).2 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hγ_deriv_k x hx_in)).deriv
  have hcl := hγ_close x (Set.Ioo_subset_Icc_self hx_in)
  rw [hev_sol.self_of_nhds, hev_sol.deriv_eq, hd_γ1]
  exact ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hcl (min_le_left _ _)),
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hcl (min_le_left _ _))⟩

theorem exists_Icc_subset_decayingDomain_of_near (μ : ℕ) (k₀ : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ decayingDomain μ k₀) :
    ∃ δ > 0, ∀ k : ℝ, |k - k₀| < δ → Set.Icc a b ⊆ decayingDomain μ k := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_Icc_subset_decayingDomain_and_uniform_close μ k₀ hab hsub zero_lt_one
  exact ⟨δ, hδ, fun k hk ↦ (h k hk).1⟩

theorem continuousAt_decayingSol (μ : ℕ) {k₀ x : ℝ} (hx : x ∈ decayingDomain μ k₀) :
    ContinuousAt (fun k ↦ decayingSol μ k x) k₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_Icc_subset_decayingDomain_and_uniform_close μ k₀ le_rfl
    (fun t ht ↦ by rw [Set.Icc_self, Set.mem_singleton_iff] at ht; rwa [ht]) hε
  exact ⟨δ, hδ, fun {k} hk ↦ (h k hk).2 x ⟨le_rfl, le_rfl⟩ |>.1⟩

theorem continuousAt_deriv_decayingSol (μ : ℕ) {k₀ x : ℝ} (hx : x ∈ decayingDomain μ k₀) :
    ContinuousAt (fun k ↦ deriv (decayingSol μ k) x) k₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_Icc_subset_decayingDomain_and_uniform_close μ k₀ le_rfl
    (fun t ht ↦ by rw [Set.Icc_self, Set.mem_singleton_iff] at ht; rwa [ht]) hε
  exact ⟨δ, hδ, fun {k} hk ↦ (h k hk).2 x ⟨le_rfl, le_rfl⟩ |>.2⟩

theorem continuousAt_deriv_deriv_decayingSol (μ : ℕ) {k₀ x : ℝ}
    (hx : x ∈ decayingDomain μ k₀) :
    ContinuousAt (fun k ↦ deriv (deriv (decayingSol μ k)) x) k₀ := by
  obtain ⟨δ, hδ, hdom⟩ := exists_Icc_subset_decayingDomain_of_near μ k₀ le_rfl
    (fun t ht ↦ by rw [Set.Icc_self, Set.mem_singleton_iff] at ht; rwa [ht])
  have hev : (fun k ↦ deriv (deriv (decayingSol μ k)) x) =ᶠ[𝓝 k₀]
      fun k ↦ 2 * decayingSol μ k x ^ 3 + x ^ μ * decayingSol μ k x := by
    filter_upwards [Metric.ball_mem_nhds k₀ hδ] with k hk
    have hxk : x ∈ decayingDomain μ k := hdom k hk ⟨le_rfl, le_rfl⟩
    have h := isRealPainleveIIMuOn_decayingSol μ k
    rw [isRealPainleveIIMuOn_iff] at h
    exact h.2.2 x hxk
  have hc := continuousAt_decayingSol μ hx
  exact (((continuousAt_const.mul (hc.pow 3)).add (continuousAt_const.mul hc))).congr hev.symm

/-- For every $k > 0$ and every $x > 0$ in `decayingDomain μ k`, $y_k(x) > k f_\mu(x)$ and
$y_k'(x) < k f_\mu'(x)$ (`main.tex`, proof of non-emptiness of $S_1$). -/
theorem genAiryF_mul_lt_decayingSol_and_deriv_lt (μ : ℕ) {k x : ℝ} (hk : 0 < k)
    (hx_dom : x ∈ decayingDomain μ k) (hx_pos : 0 < x) :
    k * genAiryF μ x < decayingSol μ k x ∧
      deriv (decayingSol μ k) x < k * deriv (genAiryF μ) x := by
  obtain ⟨X₀, hX₀_ge, hX₀_dom, hint_eq⟩ := exists_integral_eq_decayingSol μ k
  have ht_pos : ∀ᶠ t in atTop, X₀ < t ∧ 0 < decayingSol μ k t := by
    refine (eventually_gt_atTop X₀).and ?_
    filter_upwards [(tendsto_decayingSol_div_genAiryF μ k).eventually (Ioi_mem_nhds hk),
      eventually_gt_atTop (0 : ℝ)] with t htk ht0
    exact (div_pos_iff_of_pos_right (genAiryF_pos μ ht0)).mp htk
  obtain ⟨X₁, hX₁_all⟩ := Filter.eventually_atTop.mp ht_pos
  have hX₀X₁ : X₀ < X₁ + 1 := by linarith [(hX₁_all X₁ le_rfl).1]
  set X₂ := max (X₁ + 1) x + 1
  have hX₁X₂ : X₁ + 1 < X₂ := by dsimp [X₂]; linarith [le_max_left (X₁ + 1) x]
  have hxX₂ : x < X₂ := by dsimp [X₂]; linarith [le_max_right (X₁ + 1) x]
  let w : ℝ → ℝ := fun t ↦ decayingSol μ k t - k * genAiryF μ t
  let dw : ℝ → ℝ := fun t ↦ deriv (decayingSol μ k) t - k * deriv (genAiryF μ) t
  have hy_sol := isRealPainleveIIMuOn_decayingSol μ k
  rw [isRealPainleveIIMuOn_iff] at hy_sol
  have hcd_dy := hy_sol.2.1.deriv_of_isOpen hy_sol.1 (m := 1) (by norm_num)
  have hd_w : ∀ t ∈ decayingDomain μ k, 0 < t → HasDerivAt w (dw t) t ∧
      HasDerivAt dw (t ^ μ * w t + 2 * decayingSol μ k t ^ 3) t := fun t htd ht0 ↦ by
    have hdy := ((hy_sol.2.1.contDiffAt (hy_sol.1.mem_nhds htd)).differentiableAt
      (by decide)).hasDerivAt
    have hddy := ((hcd_dy.contDiffAt (hy_sol.1.mem_nhds htd)).differentiableAt
      (by decide)).hasDerivAt
    have hdf := (differentiableAt_genAiryF μ ht0).hasDerivAt
    have hddf := (differentiableAt_deriv_genAiryF μ ht0).hasDerivAt
    refine ⟨hdy.sub (hdf.const_mul k), (hddy.sub (hddf.const_mul k)).congr_deriv ?_⟩
    rw [hy_sol.2.2 t htd, deriv_deriv_genAiryF μ ht0]; dsimp [w]; ring
  have hw_tail_nn : ∀ t > X₁ + 1, 0 ≤ w t := fun t ht ↦ by
    have htX₀ : X₀ < t := lt_trans hX₀X₁ ht
    have ht0 : 0 < t := by linarith
    obtain ⟨_, hyeq, _⟩ := hint_eq t htX₀
    dsimp [w]; rw [hyeq, add_sub_cancel_left]
    refine setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_
    exact mul_nonneg (volterraKernel_bounds μ ht0 (Set.mem_Ioi.mp hs).le).1
      (pow_nonneg (hX₁_all s (by linarith [Set.mem_Ioi.mp hs])).2.le 3)
  have hdw_tend : Tendsto dw atTop (𝓝 0) := by
    have hdy0 : Tendsto (deriv (decayingSol μ k)) atTop (𝓝 0) := by
      have h := (tendsto_deriv_decayingSol_div_deriv_genAiryF μ k).mul
        (tendsto_deriv_genAiryF_atTop μ)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_mul_cancel₀ _ (deriv_genAiryF_neg μ ht).ne
    simpa [dw, neg_zero] using hdy0.sub ((tendsto_deriv_genAiryF_atTop μ).const_mul k)
  have hdw_mono_tail : StrictMonoOn dw (Set.Ioi (X₁ + 1)) := by
    have hi : interior (Set.Ioi (X₁ + 1)) = Set.Ioi (X₁ + 1) := interior_Ioi
    refine strictMonoOn_of_deriv_pos (convex_Ioi (X₁ + 1))
      (fun t ht ↦ (hd_w t (hX₀_dom (lt_trans hX₀X₁ (Set.mem_Ioi.mp ht)))
        (by linarith [Set.mem_Ioi.mp ht])).2.continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    have ht' : X₁ + 1 < t := Set.mem_Ioi.mp (hi ▸ ht)
    have ht0 : 0 < t := by linarith
    rw [(hd_w t (hX₀_dom (lt_trans hX₀X₁ ht')) ht0).2.deriv]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (pow_nonneg ht0.le μ) (hw_tail_nn t ht'))
      (mul_pos zero_lt_two (pow_pos (hX₁_all t (by linarith)).2 3))
  have hdw_X₂_neg : dw X₂ < 0 := by
    have hlt_tail : dw X₂ < dw (X₂ + 1) :=
      hdw_mono_tail (Set.mem_Ioi.mpr hX₁X₂) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
    have hle0 : dw (X₂ + 1) ≤ 0 := by
      refine ge_of_tendsto hdw_tend ?_
      filter_upwards [eventually_ge_atTop (X₂ + 1)] with t ht
      exact hdw_mono_tail.monotoneOn (Set.mem_Ioi.mpr (by linarith))
        (Set.mem_Ioi.mpr (by linarith)) ht
    linarith
  have hw_X₂_pos : 0 < w X₂ := by
    have hX₂_pos : 0 < X₂ := by linarith
    have hX₀X₂ : X₀ < X₂ := lt_trans hX₀X₁ hX₁X₂
    obtain ⟨hint, hyeq, _⟩ := hint_eq X₂ hX₀X₂
    dsimp [w]; rw [hyeq, add_sub_cancel_left]
    let g : ℝ → ℝ := fun t ↦
      (genAiryF μ X₂ * genAiryG μ t - genAiryF μ t * genAiryG μ X₂) * decayingSol μ k t ^ 3
    have hsplit : ∫ t in Set.Ioi X₂, g t =
        (∫ t in Set.Ioc X₂ (X₂ + 1), g t) + ∫ t in Set.Ioi (X₂ + 1), g t := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi (by linarith))),
        Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
    have hpos1 : 0 < ∫ t in Set.Ioc X₂ (X₂ + 1), g t := by
      rw [← intervalIntegral.integral_of_le (by linarith : X₂ ≤ X₂ + 1)]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : X₂ ≤ X₂ + 1) |>.mpr
          (hint.mono_set Set.Ioc_subset_Ioi_self))
        (fun t ht ↦ mul_pos (volterraKernel_pos μ hX₂_pos ht.1)
          (pow_pos (hX₁_all t (by linarith [ht.1])).2 3)) (by linarith)
    have hnn2 : 0 ≤ ∫ t in Set.Ioi (X₂ + 1), g t :=
      setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (volterraKernel_bounds μ hX₂_pos (lt_trans (by linarith) ht).le).1
          (pow_nonneg (hX₁_all t (by linarith [Set.mem_Ioi.mp ht])).2.le 3)
    change 0 < ∫ t in Set.Ioi X₂, g t; linarith
  let bad : Set ℝ := {t ∈ Set.Icc x X₂ | w t ≤ 0 ∨ 0 ≤ dw t}
  by_cases hne : bad.Nonempty
  · have hbdd : BddAbove bad := ⟨X₂, fun _ ht ↦ ht.1.2⟩
    have hsubd : Set.Icc x X₂ ⊆ decayingDomain μ k :=
      fun t ht ↦ mem_decayingDomain_of_ge hx_dom ht.1
    have hsub0 : Set.Icc x X₂ ⊆ Set.Ioi 0 :=
      fun t ht ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le hx_pos ht.1)
    have hcw : ContinuousOn w (Set.Icc x X₂) :=
      (hy_sol.2.1.continuousOn.mono hsubd).sub
        (continuousOn_const.mul ((contDiffOn_genAiryF μ).continuousOn.mono hsub0))
    have hcdw : ContinuousOn dw (Set.Icc x X₂) :=
      (hcd_dy.continuousOn.mono hsubd).sub
        (continuousOn_const.mul (((contDiffOn_genAiryF μ).deriv_of_isOpen isOpen_Ioi (m := 1)
          (by simp)).continuousOn.mono hsub0))
    have hclosed : IsClosed bad := by
      have h1 : IsClosed (Set.Icc x X₂ ∩ w ⁻¹' Set.Iic 0) :=
        hcw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have h2 : IsClosed (Set.Icc x X₂ ∩ dw ⁻¹' Set.Ici 0) :=
        hcdw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have heq : bad = (Set.Icc x X₂ ∩ w ⁻¹' Set.Iic 0) ∪ (Set.Icc x X₂ ∩ dw ⁻¹' Set.Ici 0) := by
        ext t; simp [bad]
      rw [heq]; exact h1.union h2
    set t₀ := sSup bad
    have ht₀_mem : t₀ ∈ bad := hclosed.csSup_mem hne hbdd
    have ht₀_lt : t₀ < X₂ := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
      rcases ht₀_mem.2 with hw0 | hdw0
      · rw [heq] at hw0; linarith
      · rw [heq] at hdw0; linarith
    have hgood : ∀ t ∈ Set.Ioc t₀ X₂, 0 < w t ∧ dw t < 0 := fun t ht ↦ by
      by_contra hnot
      have ht_bad : t ∈ bad := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, by
        rcases le_or_gt (w t) 0 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (le_of_not_gt fun h2 ↦ hnot ⟨h1, h2⟩)⟩
      exact absurd (le_csSup hbdd ht_bad) (not_le.mpr ht.1)
    have hw_t₀_pos : 0 < w t₀ := by
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope w ht₀_lt
        (hcw.mono (Set.Icc_subset_Icc ht₀_mem.1.1 le_rfl))
        fun t ht ↦ (hd_w t (hsubd ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩)
          (lt_of_lt_of_le hx_pos (ht₀_mem.1.1.trans ht.1.le))).1.differentiableAt
          |>.differentiableWithinAt
      have hξ_neg : deriv w ξ < 0 := by
        rw [(hd_w ξ (hsubd ⟨ht₀_mem.1.1.trans hξ.1.le, hξ.2.le⟩)
          (lt_of_lt_of_le hx_pos (ht₀_mem.1.1.trans hξ.1.le))).1.deriv]
        exact (hgood ξ ⟨hξ.1, hξ.2.le⟩).2
      have hden : 0 < X₂ - t₀ := sub_pos.mpr ht₀_lt
      have hdiff : w X₂ - w t₀ < 0 :=
        ((div_neg_iff.mp (hmvt ▸ hξ_neg)).resolve_left fun h ↦ by linarith [h.2]).1
      linarith
    have hdw_t₀_neg : dw t₀ < 0 := by
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope dw ht₀_lt
        (hcdw.mono (Set.Icc_subset_Icc ht₀_mem.1.1 le_rfl))
        fun t ht ↦ (hd_w t (hsubd ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩)
          (lt_of_lt_of_le hx_pos (ht₀_mem.1.1.trans ht.1.le))).2.differentiableAt
          |>.differentiableWithinAt
      have hξ_pos : 0 < deriv dw ξ := by
        have hξ0 : 0 < ξ := lt_of_lt_of_le hx_pos (ht₀_mem.1.1.trans hξ.1.le)
        have hξd : ξ ∈ decayingDomain μ k := hsubd ⟨ht₀_mem.1.1.trans hξ.1.le, hξ.2.le⟩
        rw [(hd_w ξ hξd hξ0).2.deriv]
        have hwξ : 0 < w ξ := (hgood ξ ⟨hξ.1, hξ.2.le⟩).1
        have hyξ : 0 < decayingSol μ k ξ := by
          have : 0 < k * genAiryF μ ξ := mul_pos hk (genAiryF_pos μ hξ0)
          dsimp [w] at hwξ; linarith
        exact add_pos (mul_pos (pow_pos hξ0 μ) hwξ) (mul_pos zero_lt_two (pow_pos hyξ 3))
      have hden : 0 < X₂ - t₀ := sub_pos.mpr ht₀_lt
      have hdiff : 0 < dw X₂ - dw t₀ := (div_pos_iff.mp (hmvt ▸ hξ_pos)).resolve_right
        (fun h ↦ by linarith [h.1]) |>.1
      linarith
    rcases ht₀_mem.2 with h1 | h2 <;> linarith
  · have hx_nbad : x ∉ bad := fun h ↦ hne ⟨x, h⟩
    have hx_in : x ∈ Set.Icc x X₂ := ⟨le_rfl, hxX₂.le⟩
    dsimp [bad] at hx_nbad
    push Not at hx_nbad
    obtain ⟨hw_pos, hdw_neg⟩ := hx_nbad hx_in
    dsimp [w, dw] at hw_pos hdw_neg
    exact ⟨by linarith, by linarith⟩

theorem decayingSol_pos_of_pos (μ : ℕ) {k x : ℝ} (hk : 0 < k) (hx_dom : x ∈ decayingDomain μ k)
    (hx_pos : 0 < x) : 0 < decayingSol μ k x :=
  lt_trans (mul_pos hk (genAiryF_pos μ hx_pos))
    (genAiryF_mul_lt_decayingSol_and_deriv_lt μ hk hx_dom hx_pos).1

theorem deriv_decayingSol_neg_of_pos (μ : ℕ) {k x : ℝ} (hk : 0 < k)
    (hx_dom : x ∈ decayingDomain μ k) (hx_pos : 0 < x) : deriv (decayingSol μ k) x < 0 :=
  lt_trans (genAiryF_mul_lt_decayingSol_and_deriv_lt μ hk hx_dom hx_pos).2
    (mul_neg_of_pos_of_neg hk (deriv_genAiryF_neg μ hx_pos))

end Papers.arxiv_2209_01523
