module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Information-Theoretic Capacity, Dispersion, and Gaussian Inverse Tail Functions

This module defines the base-2 Gaussian capacity `gaussianCap`, shell dispersion `shellDisp`,
i.i.d. Gaussian dispersion `iidGaussianDisp`, and inverse Gaussian upper tail function
`gaussianQInv` used throughout the formalization of Marcel Mross, Pin-Hsun Lin, and Eduard A.
Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
Blocklength Constraints* (`arXiv:2202.02110v1`).

## Main declarations

- `Papers.arxiv_2202_02110.gaussianCap`, `gaussianCap_def`, `gaussianCap_zero`,
  `gaussianCap_nonneg`, `gaussianCap_pos`, `strictMonoOn_gaussianCap`, `monotoneOn_gaussianCap`.
- `Papers.arxiv_2202_02110.shellDisp`, `shellDisp_def`, `shellDisp_zero`, `shellDisp_nonneg`,
  `shellDisp_pos`, `strictMonoOn_shellDisp`, `monotoneOn_shellDisp`.
- `Papers.arxiv_2202_02110.iidGaussianDisp`, `iidGaussianDisp_def`, `iidGaussianDisp_zero`,
  `iidGaussianDisp_nonneg`, `iidGaussianDisp_pos`, `strictMonoOn_iidGaussianDisp`,
  `monotoneOn_iidGaussianDisp`, `shellDisp_le_iidGaussianDisp`, `shellDisp_lt_iidGaussianDisp`.
- `Papers.arxiv_2202_02110.gaussianQInv`, `gaussianQInv_def`, `gaussianQ_gaussianQInv`,
  `gaussianQInv_gaussianQ`, `gaussianQInv_half`, `gaussianQInv_pos`, `gaussianQInv_nonneg`,
  `strictAntiOn_gaussianQInv`, `antitoneOn_gaussianQInv`, `abs_gaussianQInv_sub_le`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Section 2.1 (, line 118): `gaussianCap`, `shellDisp`,
  `iidGaussianDisp`, `gaussianQInv`.
- Appendix B and Appendix C.1 (lines 443, 608): `abs_gaussianQInv_sub_le` (Lipschitz
  perturbation bound for $Q^{-1}(\varepsilon \pm \eta) = Q^{-1}(\varepsilon) + O(\eta)$).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Gaussian capacity and dispersion functions -/

/-- Base-2 Gaussian capacity function $\mathsf{C}(x) = \frac{1}{2} \log_2(1 + x)$. -/
@[expose] def gaussianCap (x : ℝ) : ℝ := Real.logb 2 (1 + x) / 2

/-- Defining formula for `gaussianCap`. -/
theorem gaussianCap_def (x : ℝ) : gaussianCap x = Real.logb 2 (1 + x) / 2 := rfl

/-- At zero SNR, `gaussianCap 0 = 0`. -/
@[simp]
theorem gaussianCap_zero : gaussianCap 0 = 0 := by simp [gaussianCap_def]

/-- `gaussianCap x` is nonnegative for `0 ≤ x`. -/
theorem gaussianCap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gaussianCap x :=
  div_nonneg (Real.logb_nonneg one_lt_two (by linarith)) zero_le_two

/-- `gaussianCap x` is strictly positive for `0 < x`. -/
theorem gaussianCap_pos {x : ℝ} (hx : 0 < x) : 0 < gaussianCap x :=
  div_pos (Real.logb_pos one_lt_two (by linarith)) zero_lt_two

/-- `gaussianCap` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_gaussianCap : StrictMonoOn gaussianCap (Set.Ici 0) := fun x hx _ _ hxy ↦
  div_lt_div_of_pos_right
    (Real.logb_lt_logb one_lt_two (by linarith [hx.out]) (by linarith)) zero_lt_two

/-- `gaussianCap` is monotone on `[0, ∞)`. -/
theorem monotoneOn_gaussianCap : MonotoneOn gaussianCap (Set.Ici 0) :=
  strictMonoOn_gaussianCap.monotoneOn

private lemma logb_two_exp_one_pos : 0 < Real.logb 2 (Real.exp 1) :=
  Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)

/-- Base-2 shell dispersion function
$\mathsf{V}(x) = \frac{(\log_2 e)^2}{2} \frac{x(x + 2)}{(x + 1)^2}$. -/
@[expose] def shellDisp (x : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1)) ^ 2 / 2 * (x * (x + 2) / (x + 1) ^ 2)

/-- Defining formula for `shellDisp`. -/
theorem shellDisp_def (x : ℝ) :
    shellDisp x = (Real.logb 2 (Real.exp 1)) ^ 2 / 2 * (x * (x + 2) / (x + 1) ^ 2) := rfl

/-- At zero SNR, `shellDisp 0 = 0`. -/
@[simp]
theorem shellDisp_zero : shellDisp 0 = 0 := by simp [shellDisp_def]

/-- `shellDisp x` is nonnegative for `0 ≤ x`. -/
theorem shellDisp_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ shellDisp x := by
  rw [shellDisp_def]; positivity

/-- `shellDisp x` is strictly positive for `0 < x`. -/
theorem shellDisp_pos {x : ℝ} (hx : 0 < x) : 0 < shellDisp x := by
  have hlog := logb_two_exp_one_pos; rw [shellDisp_def]; positivity

/-- `shellDisp` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_shellDisp : StrictMonoOn shellDisp (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := hx; have hy0 : (0 : ℝ) ≤ y := hy
  have hlog := logb_two_exp_one_pos
  have hx1 : x + 1 ≠ 0 := by linarith
  have hy1 : y + 1 ≠ 0 := by linarith
  have hdiff : y * (y + 2) / (y + 1) ^ 2 - x * (x + 2) / (x + 1) ^ 2 =
      (y - x) * (x + y + 2) / ((x + 1) ^ 2 * (y + 1) ^ 2) := by field_simp; ring
  rw [shellDisp_def, shellDisp_def]
  exact mul_lt_mul_of_pos_left (sub_pos.mp (hdiff ▸ by positivity)) (by positivity)

/-- `shellDisp` is monotone on `[0, ∞)`. -/
theorem monotoneOn_shellDisp : MonotoneOn shellDisp (Set.Ici 0) :=
  strictMonoOn_shellDisp.monotoneOn

/-- Base-2 i.i.d. Gaussian dispersion function
$\mathsf{V}_{\mathrm{G}}(x) = (\log_2 e)^2 \frac{x}{x + 1}$. -/
@[expose] def iidGaussianDisp (x : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1)) ^ 2 * (x / (x + 1))

/-- Defining formula for `iidGaussianDisp`. -/
theorem iidGaussianDisp_def (x : ℝ) :
    iidGaussianDisp x = (Real.logb 2 (Real.exp 1)) ^ 2 * (x / (x + 1)) := rfl

/-- At zero SNR, `iidGaussianDisp 0 = 0`. -/
@[simp]
theorem iidGaussianDisp_zero : iidGaussianDisp 0 = 0 := by simp [iidGaussianDisp_def]

/-- `iidGaussianDisp x` is nonnegative for `0 ≤ x`. -/
theorem iidGaussianDisp_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ iidGaussianDisp x := by
  rw [iidGaussianDisp_def]; positivity

/-- `iidGaussianDisp x` is strictly positive for `0 < x`. -/
theorem iidGaussianDisp_pos {x : ℝ} (hx : 0 < x) : 0 < iidGaussianDisp x := by
  have hlog := logb_two_exp_one_pos; rw [iidGaussianDisp_def]; positivity

/-- `iidGaussianDisp` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_iidGaussianDisp : StrictMonoOn iidGaussianDisp (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := hx; have hy0 : (0 : ℝ) ≤ y := hy
  have hlog := logb_two_exp_one_pos
  have hx1 : x + 1 ≠ 0 := by linarith
  have hy1 : y + 1 ≠ 0 := by linarith
  have hdiff : y / (y + 1) - x / (x + 1) = (y - x) / ((x + 1) * (y + 1)) := by field_simp; ring
  rw [iidGaussianDisp_def, iidGaussianDisp_def]
  exact mul_lt_mul_of_pos_left (sub_pos.mp (hdiff ▸ by positivity)) (by positivity)

/-- `iidGaussianDisp` is monotone on `[0, ∞)`. -/
theorem monotoneOn_iidGaussianDisp : MonotoneOn iidGaussianDisp (Set.Ici 0) :=
  strictMonoOn_iidGaussianDisp.monotoneOn

private lemma iidGaussianDisp_sub_shellDisp {x : ℝ} (hx : x + 1 ≠ 0) :
    iidGaussianDisp x - shellDisp x =
      (Real.logb 2 (Real.exp 1)) ^ 2 * (x ^ 2 / (2 * (x + 1) ^ 2)) := by
  rw [iidGaussianDisp_def, shellDisp_def]; field_simp; ring

/-- For all `0 ≤ x`, the shell dispersion is at most the i.i.d. Gaussian dispersion. -/
theorem shellDisp_le_iidGaussianDisp {x : ℝ} (hx : 0 ≤ x) :
    shellDisp x ≤ iidGaussianDisp x := by
  rw [← sub_nonneg, iidGaussianDisp_sub_shellDisp (by linarith)]; positivity

/-- For all `0 < x`, the shell dispersion is strictly smaller than the i.i.d. Gaussian
dispersion. -/
theorem shellDisp_lt_iidGaussianDisp {x : ℝ} (hx : 0 < x) :
    shellDisp x < iidGaussianDisp x := by
  have hlog := logb_two_exp_one_pos
  rw [← sub_pos, iidGaussianDisp_sub_shellDisp (by linarith)]; positivity

/-! ### Gaussian inverse tail function `gaussianQInv` -/

/-- Inverse of the standard Gaussian upper tail function $Q^{-1}(\varepsilon)$, defined via the
negated quantile of `gaussianReal 0 1`. -/
@[expose] def gaussianQInv (ε : ℝ) : ℝ := -(gaussianReal 0 1).quantile ε

/-- Defining formula for `gaussianQInv`. -/
theorem gaussianQInv_def (ε : ℝ) : gaussianQInv ε = -(gaussianReal 0 1).quantile ε := rfl

/-- Right-inverse identity $Q(Q^{-1}(\varepsilon)) = \varepsilon$ for $\varepsilon \in (0, 1)$. -/
theorem gaussianQ_gaussianQInv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    gaussianQ (gaussianQInv ε) = ε := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [gaussianQInv_def, TauCeti.Probability.quantile_gaussianReal_zero_one ⟨hε₀, hε₁⟩,
    gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def,
    show -(Real.sqrt 2 * Real.erfInv (2 * ε - 1)) / Real.sqrt 2 = -Real.erfInv (2 * ε - 1) by
      field_simp,
    TauCeti.Real.erf_neg, Real.erf_erfInv ⟨by linarith, by linarith⟩]
  ring

/-- Left-inverse identity $Q^{-1}(Q(x)) = x$ for every $x \in \mathbb{R}$. -/
theorem gaussianQInv_gaussianQ (x : ℝ) : gaussianQInv (gaussianQ x) = x := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [gaussianQInv_def,
    TauCeti.Probability.quantile_gaussianReal_zero_one ⟨gaussianQ_pos x, gaussianQ_lt_one x⟩,
    gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def,
    show 2 * ((1 - TauCeti.Real.erf (x / Real.sqrt 2)) / 2) - 1 =
      -TauCeti.Real.erf (x / Real.sqrt 2) by ring,
    Real.erfInv_neg, Real.erfInv_erf]
  field_simp

/-- At $\varepsilon = 2^{-1}$, `gaussianQInv 2⁻¹ = 0`. -/
@[simp]
theorem gaussianQInv_inv_two : gaussianQInv (2⁻¹ : ℝ) = 0 := by
  rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← gaussianQ_zero, gaussianQInv_gaussianQ]

/-- At $\varepsilon = 1 / 2$, `gaussianQInv (1 / 2) = 0`. -/
theorem gaussianQInv_half : gaussianQInv (1 / 2) = 0 := by
  simpa only [one_div] using gaussianQInv_inv_two

/-- For $\varepsilon \in (0, 1 / 2)$, $Q^{-1}(\varepsilon) > 0$. -/
theorem gaussianQInv_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) : 0 < gaussianQInv ε := by
  rw [gaussianQInv_def, TauCeti.Probability.quantile_gaussianReal_zero_one ⟨hε₀, by linarith⟩,
    show -(Real.sqrt 2 * Real.erfInv (2 * ε - 1)) = Real.sqrt 2 * Real.erfInv (1 - 2 * ε) by
      rw [show (1 : ℝ) - 2 * ε = -(2 * ε - 1) by ring, Real.erfInv_neg]; ring]
  have herf : 0 < Real.erfInv (1 - 2 * ε) := Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩
  positivity

/-- For $\varepsilon \in (0, 1 / 2]$, $0 \le Q^{-1}(\varepsilon)$. -/
theorem gaussianQInv_nonneg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) : 0 ≤ gaussianQInv ε := by
  rcases eq_or_lt_of_le hε₁ with rfl | hlt
  · rw [gaussianQInv_half]
  · exact (gaussianQInv_pos hε₀ hlt).le

/-- `gaussianQInv` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_gaussianQInv : StrictAntiOn gaussianQInv (Set.Ioo 0 1) := by
  intro a ha b hb hab
  rw [gaussianQInv_def, gaussianQInv_def,
    TauCeti.Probability.quantile_gaussianReal_zero_one ha,
    TauCeti.Probability.quantile_gaussianReal_zero_one hb]
  exact neg_lt_neg (mul_lt_mul_of_pos_left
    (Real.strictMonoOn_erfInv ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith))
    (Real.sqrt_pos.mpr zero_lt_two))

/-- `gaussianQInv` is antitone on $(0, 1)$. -/
theorem antitoneOn_gaussianQInv : AntitoneOn gaussianQInv (Set.Ioo 0 1) :=
  strictAntiOn_gaussianQInv.antitoneOn

/-- Equivalence `gaussianQ x ≤ ε ↔ gaussianQInv ε ≤ x` for `ε ∈ (0, 1)`. -/
theorem gaussianQ_le_iff_gaussianQInv_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) :
    gaussianQ x ≤ ε ↔ gaussianQInv ε ≤ x := by
  calc gaussianQ x ≤ ε
      ↔ gaussianQ x ≤ gaussianQ (gaussianQInv ε) := by rw [gaussianQ_gaussianQInv hε₀ hε₁]
    _ ↔ gaussianQInv ε ≤ x := strictAnti_gaussianQ.le_iff_ge

/-- Equivalence `ε ≤ gaussianQ x ↔ x ≤ gaussianQInv ε` for `ε ∈ (0, 1)`. -/
theorem le_gaussianQ_iff_le_gaussianQInv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) :
    ε ≤ gaussianQ x ↔ x ≤ gaussianQInv ε := by
  calc ε ≤ gaussianQ x
      ↔ gaussianQ (gaussianQInv ε) ≤ gaussianQ x := by rw [gaussianQ_gaussianQInv hε₀ hε₁]
    _ ↔ x ≤ gaussianQInv ε := strictAnti_gaussianQ.le_iff_ge

/-- Lipschitz bound for `gaussianQInv` on any closed subinterval `[a, b] ⊆ (0, 1)`:
there exists `L > 0` depending only on `a, b` such that
`|gaussianQInv ε₁ - gaussianQInv ε₂| ≤ L * |ε₁ - ε₂|` for all `ε₁, ε₂ ∈ [a, b]`. -/
theorem exists_lipschitz_gaussianQInv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ L > 0, ∀ ε₁ ∈ Set.Icc a b, ∀ ε₂ ∈ Set.Icc a b,
      |gaussianQInv ε₁ - gaussianQInv ε₂| ≤ L * |ε₁ - ε₂| := by
  let M : ℝ := max |gaussianQInv a| |gaussianQInv b|
  let m : ℝ := gaussianPDFReal 0 1 M
  have hm_pos : 0 < m := by
    simp only [m, gaussianPDFReal_def]
    positivity
  refine ⟨m⁻¹, inv_pos.mpr hm_pos, fun ε₁ hε₁ ε₂ hε₂ ↦ ?_⟩
  wlog hle : gaussianQInv ε₁ ≤ gaussianQInv ε₂ generalizing ε₁ ε₂
  · rw [abs_sub_comm (gaussianQInv ε₁), abs_sub_comm ε₁]
    exact this ε₂ hε₂ ε₁ hε₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with heq | hlt
  · simp [heq, mul_nonneg (inv_nonneg.mpr hm_pos.le) (abs_nonneg _)]
  have hmvt : ∃ c ∈ Set.Ioo (gaussianQInv ε₁) (gaussianQInv ε₂),
      -gaussianPDFReal 0 1 c * (gaussianQInv ε₂ - gaussianQInv ε₁) =
        gaussianQ (gaussianQInv ε₂) - gaussianQ (gaussianQInv ε₁) := by
    have h := exists_hasDerivAt_eq_slope gaussianQ (fun x ↦ -gaussianPDFReal 0 1 x) hlt
      (continuous_gaussianQ.continuousOn) (fun x _ ↦ hasDerivAt_gaussianQ x)
    rcases h with ⟨c, hc, hslope⟩
    refine ⟨c, hc, ?_⟩
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  rcases hmvt with ⟨c, hc, hslope⟩
  have hε₁_oo : ε₁ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hε₁.1, hε₁.2.trans_lt hb⟩
  have hε₂_oo : ε₂ ∈ Set.Ioo 0 1 := ⟨ha.trans_le hε₂.1, hε₂.2.trans_lt hb⟩
  rw [gaussianQ_gaussianQInv hε₂_oo.1 hε₂_oo.2, gaussianQ_gaussianQInv hε₁_oo.1 hε₁_oo.2] at hslope
  have hb_oo : b ∈ Set.Ioo 0 1 := ⟨ha.trans_le hab, hb⟩
  have ha_oo : a ∈ Set.Ioo 0 1 := ⟨ha, hab.trans_lt hb⟩
  have hc_lo : gaussianQInv b ≤ c :=
    (antitoneOn_gaussianQInv hε₁_oo hb_oo hε₁.2).trans hc.1.le
  have hc_hi : c ≤ gaussianQInv a :=
    hc.2.le.trans (antitoneOn_gaussianQInv ha_oo hε₂_oo hε₂.1)
  have hc_abs : |c| ≤ M := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := neg_abs_le (gaussianQInv b)
      have h2 : |gaussianQInv b| ≤ M := le_max_right _ _
      linarith
    · have h1 := le_abs_self (gaussianQInv a)
      have h2 : |gaussianQInv a| ≤ M := le_max_left _ _
      linarith
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hm_le : m ≤ gaussianPDFReal 0 1 c := by
    simp only [m, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [abs_nonneg c, sq_abs c, hM_nonneg]
  have habs_eq : |ε₂ - ε₁| = gaussianPDFReal 0 1 c * |gaussianQInv ε₂ - gaussianQInv ε₁| := by
    rw [← hslope, abs_mul, abs_neg, abs_of_pos (gaussianPDFReal_pos 0 1 c one_ne_zero)]
  rw [abs_sub_comm (gaussianQInv ε₁), abs_sub_comm ε₁, habs_eq]
  calc |gaussianQInv ε₂ - gaussianQInv ε₁|
      = m⁻¹ * (m * |gaussianQInv ε₂ - gaussianQInv ε₁|) := by field_simp [hm_pos.ne']
    _ ≤ m⁻¹ * (gaussianPDFReal 0 1 c * |gaussianQInv ε₂ - gaussianQInv ε₁|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)) (inv_nonneg.mpr hm_pos.le)

end Papers.arxiv_2202_02110
