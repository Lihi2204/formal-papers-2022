module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2212_13957.ConformalLimitLiouville
public import Papers.arxiv_2212_13957.ConformalLimitRiccati
public import Papers.arxiv_2212_13957.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# WKB Antiderivative Decomposition, Momentum Quantization, and Effective Central Charge

Formalization of the WKB contour integrals and quantized spectrum in Appendix A.1 of
`arXiv:2212.13957v1` (Eqs. `(A.15)`–`(A.21)`): the antiderivative decomposition of `${S_2^{(L)}}'`,
the keyhole contour vanishing lemma `wkbKeyhole_exact_part_tendsto_zero`, the regularized WKB
chiral charge `wkbChiralEnergy`, and exact Beta/Gamma evaluation of the WKB momentum quantization
rule `\eqref{WKB:P}` (`(A.19)`) and effective central charge `\eqref{WKB:E}` (`(A.20)`–`(A.21)`).

## Main declarations

* `Papers.arxiv_2212_13957.wkbXiPot_zero`: `\xi_L(\hat{y}, 0) = L(\alpha+1)/(\lambda^2\hat{y}^2)`.
* `Papers.arxiv_2212_13957.cftRadius`, `effectiveCentralCharge`: CFT circumference `\mathcal{R}`
  and effective central charge `c_{\mathrm{eff}}`.
* `Papers.arxiv_2212_13957.integral_inv_yHat_sq_sqrt_wkbPotQ`, `integral_y_momentum_eq`:
  exact Beta/Gamma evaluations (`\eqref{momentum:last}`, `(A.17)`).
* `Papers.arxiv_2212_13957.wkbExactPrim`, `wkbS2RegIntegrand`,
  `wkbS2Deriv_eq_reg_add_deriv_prim`: regularized decomposition of `{S_2^{(L)}}'`.
* `Papers.arxiv_2212_13957.wkbKeyholeContour`, `wkbKeyhole_exact_part_tendsto_zero`:
  parabolic keyhole contour and general exact-derivative vanishing theorem.
* `Papers.arxiv_2212_13957.wkbChiralEnergy_eq`, `wkbMomentum_eq`, `wkbEnergy_eq`:
  quantized momentum `P = 2π (L - \bar{L}) / \mathcal{R}` and energy
  `E = -π c_{\mathrm{eff}} / (6 \mathcal{R})`.

## Source correspondence

`main.tex` (`arXiv:2212.13957v1`), Appendix A, equations
`\eqref{eq:WKBC}`–`\eqref{WKB:E}` (`(A.15)`–`(A.21)`). See
`Papers.arxiv_2212_13957.ConformalLimitKeyhole` for the complex keyhole shore-limit theorem
evaluating `\eqref{eq:WKBC}` to `wkbChiralEnergy`.

## Formalization notes

See `Papers.arxiv_2212_13957.ConformalLimitLiouville` and
`Papers.arxiv_2212_13957.ConformalLimitRiccati` for the statement clarifications in
`(A.4)`, `(A.8)`, and `(A.14)`.
-/

public section

open Complex Filter MeasureTheory Set TauCeti
open scoped ComplexConjugate Topology Interval

namespace Papers.arxiv_2212_13957

/-! ### WKB momentum quantization and effective central charge (Appendix A.1) -/

section WKBQuantization

/-- Leading `\epsilon = 0` value of `\xi_L(\hat{y}, 0) = L (α + 1) / (λ² \hat{y}²)`. -/
theorem wkbXiPot_zero {α lam yHat : ℝ} {L : ℕ} (ys : Fin L → ℝ)
    (hlam : lam ≠ 0) (hy : 0 < yHat) :
    wkbXiPot α lam ys 0 yHat = (L : ℝ) * (α + 1) / (lam ^ 2 * yHat ^ 2) := by
  have hpow : yHat ^ ((α + 1) / lam) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hlog := deriv_deriv_log_rpow_sub ((α + 1) / lam) 0 hy (by simpa using hpow)
  rw [show yHat ^ ((α + 1) / lam - 2) = yHat ^ ((α + 1) / lam) * (yHat ^ 2)⁻¹ by
    rw [sub_eq_add_neg, ← Real.rpow_two yHat, ← Real.rpow_neg hy.le, ← Real.rpow_add hy] ] at hlog
  have hlog' : deriv (deriv fun u : ℝ ↦ Real.log (u ^ ((α + 1) / lam))) yHat =
      -((α + 1) / lam) / yHat ^ 2 := by
    simpa [sub_zero] using (hlog.trans (by field_simp [hpow, hy.ne']; ring))
  rw [wkbXiPot_def]; simp [hlog']; field_simp [hlam, hy.ne']

/-- The CFT cylinder circumference `\mathcal{R}`. -/
noncomputable def cftRadius (M α : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi / M * Real.Gamma (1 + 1 / (2 * α)) / Real.Gamma (3 / 2 + 1 / (2 * α))

/-- The effective central charge `c_{\mathrm{eff}} = 1 - 6(l + 1/2)²/(α + 1) - 12(L + \bar{L})`. -/
noncomputable def effectiveCentralCharge (α l : ℝ) (L LBar : ℕ) : ℝ :=
  1 - 6 * (l + 1 / 2) ^ 2 / (α + 1) - 12 * ((L : ℝ) + (LBar : ℝ))

lemma cftRadius_def (M α : ℝ) : cftRadius M α =
    2 * Real.sqrt Real.pi / M * Real.Gamma (1 + 1 / (2 * α)) / Real.Gamma (3 / 2 + 1 / (2 * α)) :=
  by rfl
lemma effectiveCentralCharge_def (α l : ℝ) (L LBar : ℕ) : effectiveCentralCharge α l L LBar =
    1 - 6 * (l + 1 / 2) ^ 2 / (α + 1) - 12 * ((L : ℝ) + (LBar : ℝ)) := by rfl
lemma mul_cftRadius_eq_odeImVolume {M α : ℝ} (hM : M ≠ 0) :
    M * cftRadius M α = odeImVolume α 1 := by
  rw [cftRadius_def, odeImVolume_def]; simp only [Real.one_rpow, mul_one]; field_simp [hM]

lemma sqrt_wkbPotQ_of_gt {α lam u : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hu : 1 < u) :
    Real.sqrt (wkbPotQ α lam u) =
      (1 / (2 * lam)) * u ^ (1 / (2 * lam) - 1) * Real.sqrt (u ^ (α / lam) - 1) := by
  rw [show wkbPotQ α lam u =
      ((1 / (2 * lam)) * u ^ (1 / (2 * lam) - 1) * Real.sqrt (u ^ (α / lam) - 1)) ^ 2 by
    rw [wkbPotQ_def, mul_pow, mul_pow, ← Real.rpow_two (u ^ _),
      ← Real.rpow_mul (zero_lt_one.trans hu).le,
      Real.sq_sqrt (sub_nonneg.mpr (Real.one_lt_rpow hu (by positivity)).le),
      show (1 / (2 * lam) - 1) * 2 = 1 / lam - 2 by field_simp [hlam.ne'] ]; ring,
    Real.sqrt_sq (by positivity)]

private lemma tendsto_const_mul_rpow_neg_atTop {p : ℝ} (hp : 0 < p) (C : ℝ) :
    Tendsto (fun u : ℝ ↦ C * u ^ (-p)) atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop hp)

private lemma rpow_sub_one_neg_half_le {α lam r : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hr : (2 : ℝ) ^ (lam / α) ≤ r) :
    (r ^ (α / lam) - 1) ^ (-1 / 2 : ℝ) ≤ Real.sqrt 2 * r ^ (-α / (2 * lam)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hr
  have hpow2 : (2 : ℝ) ≤ r ^ (α / lam) := by
    have h := Real.rpow_le_rpow (by positivity) hr (show 0 ≤ α / lam by positivity)
    rwa [← Real.rpow_mul (by norm_num),
      show lam / α * (α / lam) = 1 by field_simp [hα.ne', hlam.ne'], Real.rpow_one] at h
  have hsub : 0 < r ^ (α / lam) - 1 := by linarith
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hsub.le]
  refine (inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
    (by linarith : (1 / 2) * r ^ (α / lam) ≤ r ^ (α / lam) - 1) (by norm_num))).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hr0 _).le, ← Real.rpow_mul hr0.le,
    one_div, Real.inv_rpow (by norm_num), mul_inv, inv_inv, ← one_div, ← Real.sqrt_eq_rpow,
    ← Real.rpow_neg hr0.le]; congr 2; field_simp [hlam.ne']

/-- Exact Beta/Gamma evaluation of `\int_1^\infty (\hat{y}^2 \sqrt{q(\hat{y})})^{-1} d\hat{y}`. -/
theorem integral_inv_yHat_sq_sqrt_wkbPotQ {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∫ yHat in Set.Ioi (1 : ℝ), (yHat ^ 2 * Real.sqrt (wkbPotQ α lam yHat))⁻¹ =
      4 * lam ^ 2 / (α + 1) * Real.sqrt Real.pi *
        Real.Gamma (3 / 2 + 1 / (2 * α)) / Real.Gamma (1 + 1 / (2 * α)) := by
  have hα_ne := hα.ne'; have hlam_ne := hlam.ne'
  let f : ℝ → ℝ := fun x ↦ (1 + x) ^ (lam / α)
  have hf_img : f '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, f]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ Real.one_lt_rpow (by linarith) (by positivity), fun hy ↦
      ⟨y ^ (α / lam) - 1, by linarith [Real.one_lt_rpow hy (show 0 < α / lam by positivity)],
        by rw [add_sub_cancel, ← Real.rpow_mul (zero_lt_one.trans hy).le,
          show α / lam * (lam / α) = 1 by field_simp [hα_ne, hlam_ne], Real.rpow_one]⟩⟩
  have hf_inj : Set.InjOn f (Set.Ioi (0 : ℝ)) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have hp := congrArg (· ^ (α / lam)) heq
    simp only [f, ← Real.rpow_mul (by linarith [hx₁.out] : (0 : ℝ) ≤ 1 + x₁),
      ← Real.rpow_mul (by linarith [hx₂.out] : (0 : ℝ) ≤ 1 + x₂),
      show lam / α * (α / lam) = 1 by field_simp [hα_ne, hlam_ne], Real.rpow_one] at hp; linarith
  rw [← hf_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx ↦ by simpa [f, mul_comm] using (((hasDerivAt_id x).const_add 1).rpow_const
      (Or.inl (by dsimp; linarith [hx.out]))).hasDerivWithinAt) hf_inj]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), |lam / α * (1 + x) ^ (lam / α - 1)| •
        ((f x) ^ 2 * Real.sqrt (wkbPotQ α lam (f x)))⁻¹ =
      (2 * lam ^ 2 / α) * ∫ x in Set.Ioi (0 : ℝ),
        x ^ ((1 / 2 : ℝ) - 1) * (1 + x) ^ (-((1 / 2 : ℝ) + (1 / 2 + 1 / (2 * α)))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have h1x : 0 < 1 + x := by linarith
    rw [smul_eq_mul, abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos h1x _)),
      sqrt_wkbPotQ_of_gt hα hlam (Real.one_lt_rpow (by linarith) (by positivity))]
    simp only [f, ← Real.rpow_mul h1x.le,
      show lam / α * (α / lam) = 1 by field_simp [hα_ne, hlam_ne], Real.rpow_one,
      add_sub_cancel_left, Real.sqrt_eq_rpow x, ← Real.rpow_two ((1 + x) ^ (lam / α))]
    have hp1 : (1 + x) ^ (lam / α - 1) *
        ((1 + x) ^ (lam / α * 2) * (1 + x) ^ (lam / α * (1 / (2 * lam) - 1)))⁻¹ =
        (1 + x) ^ (-((1 / 2 : ℝ) + (1 / 2 + 1 / (2 * α)))) := by
      rw [← Real.rpow_add h1x, ← Real.rpow_neg h1x.le, ← Real.rpow_add h1x]
      congr 1; field_simp [hα_ne, hlam_ne]; ring
    rw [mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hx.le,
      show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, ← hp1,
      show (1 / (2 * lam))⁻¹ = 2 * lam by field_simp [hlam_ne],
      show 2 * lam ^ 2 / α = lam / α * (2 * lam) by field_simp [hα_ne, hlam_ne] ]; ring
  rw [hcongr, TauCeti.integral_rpow_mul_one_add_rpow (by norm_num) (by positivity),
    ProbabilityTheory.beta_eq_betaIntegralReal _ _ (by norm_num) (by positivity),
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by simpa using (by positivity :
      0 < 1 / 2 + 1 / (2 * α))), ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re,
    Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + (1 / 2 + 1 / (2 * α)) = 1 + 1 / (2 * α) by ring,
    show (3 / 2 : ℝ) + 1 / (2 * α) = (1 / 2 + 1 / (2 * α)) + 1 by ring,
    Real.Gamma_add_one (by positivity)]
  have hγ : Real.Gamma (1 + 1 / (2 * α)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hα_ne, hγ]; ring

/-- The `y`-coordinate momentum integral identity. -/
theorem integral_y_momentum_eq {M α E : ℝ} {L : ℕ} (hM : 0 < M) (hα : 0 < α) (hE : 0 < E) :
    (M / wkbEps α E) * (L : ℝ) * (α + 1) *
        ∫ y in Set.Ioi (E ^ (1 / (2 * α))), (y ^ 2 * Real.sqrt (y ^ (2 * α) - E))⁻¹ =
      2 * Real.pi * (L : ℝ) / cftRadius M α := by
  have hα_ne := hα.ne'; have hc : 0 < E ^ (1 / (2 * α)) := Real.rpow_pos_of_pos hE _
  let g : ℝ → ℝ := fun u ↦ E ^ (1 / (2 * α)) * u
  have hg_img : g '' Set.Ioi (1 : ℝ) = Set.Ioi (E ^ (1 / (2 * α))) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, g]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ lt_mul_of_one_lt_right hc hu,
      fun hy ↦ ⟨y / E ^ (1 / (2 * α)), (one_lt_div hc).mpr hy, mul_div_cancel₀ y hc.ne'⟩⟩
  rw [← hg_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ by simpa [g] using ((hasDerivAt_id u).const_mul _).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h)]
  have hcongr : ∫ u in Set.Ioi (1 : ℝ), |E ^ (1 / (2 * α))| •
        ((g u) ^ 2 * Real.sqrt ((g u) ^ (2 * α) - E))⁻¹ =
      E ^ (-(α + 1) / (2 * α)) *
        ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 * Real.sqrt (wkbPotQ α (1 / 2) u))⁻¹ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    have hgu : (g u) ^ (2 * α) - E = E * wkbPotQ α (1 / 2) u := by
      simp only [g, wkbPotQ_def, Real.mul_rpow hc.le (zero_lt_one.trans hu).le,
        ← Real.rpow_mul hE.le, show 1 / (2 * α) * (2 * α) = 1 by field_simp [hα_ne],
        Real.rpow_one, show 1 / (1 / 2 : ℝ) - 2 = 0 by norm_num,
        show α / (1 / 2 : ℝ) = 2 * α by ring, Real.rpow_zero]; ring
    have hE_rel : E ^ (1 / (2 * α)) * ((E ^ (1 / (2 * α))) ^ 2 * Real.sqrt E)⁻¹ =
        E ^ (-(α + 1) / (2 * α)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_mul hE.le, ← Real.rpow_add hE,
        ← Real.rpow_neg hE.le, ← Real.rpow_add hE]; congr 1; field_simp [hα_ne]; ring
    rw [smul_eq_mul, abs_of_pos hc, hgu, Real.sqrt_mul hE.le]; simp only [g]; rw [← hE_rel]; ring
  rw [show ∫ x in Set.Ioi (1 : ℝ), |E ^ (α⁻¹ * 2⁻¹)| • ((E ^ (1 / (2 * α)) * x) ^ 2 *
        Real.sqrt ((E ^ (1 / (2 * α)) * x) ^ (2 * α) - E))⁻¹ = E ^ (-(α + 1) / (2 * α)) *
        ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 * Real.sqrt (wkbPotQ α (1 / 2) u))⁻¹ by
      simpa only [one_div, mul_inv_rev, g] using hcongr,
    integral_inv_yHat_sq_sqrt_wkbPotQ hα (by norm_num), cftRadius_def, wkbEps_def]
  have h1 : E ^ (-(α + 1) / (2 * α)) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
  have h2 : Real.Gamma (1 + 1 / (2 * α)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h3 : Real.Gamma (3 / 2 + 1 / (2 * α)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hα_ne, hM.ne', h1, h2, h3, h4]; rw [Real.sq_sqrt Real.pi_pos.le]; ring

private lemma deriv_wkbPotQ_of_pos {α lam u : ℝ} (hu : 0 < u) :
    deriv (wkbPotQ α lam) u = (1 / (4 * lam ^ 2)) * u ^ (1 / lam - 3) *
      (((α + 1) / lam - 2) * u ^ (α / lam) - (1 / lam - 2)) := by
  have hev : wkbPotQ α lam =ᶠ[𝓝 u] fun t : ℝ ↦
      (1 / (4 * lam ^ 2)) * (t ^ ((α + 1) / lam - 2) - t ^ (1 / lam - 2)) := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    rw [wkbPotQ_def, mul_sub, mul_one, mul_assoc, ← Real.rpow_add ht,
      show 1 / lam - 2 + α / lam = (α + 1) / lam - 2 by ring]; ring
  rw [(((((hasDerivAt_id u).rpow_const (p := (α + 1) / lam - 2) (Or.inl hu.ne')).sub
    ((hasDerivAt_id u).rpow_const (p := 1 / lam - 2) (Or.inl hu.ne'))).const_mul
    (1 / (4 * lam ^ 2))).congr_of_eventuallyEq hev).deriv]
  simp only [id_eq, one_mul, show (α + 1) / lam - 2 - 1 = 1 / lam - 3 + α / lam by ring,
    show 1 / lam - 2 - 1 = 1 / lam - 3 by ring, Real.rpow_add hu]; ring

private lemma wkbPotQ_rpow_three_halves {α lam u : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hu : 1 < u) :
    (wkbPotQ α lam u) ^ (3 / 2 : ℝ) =
      (1 / (8 * lam ^ 3)) * u ^ (3 / (2 * lam) - 3) * (u ^ (α / lam) - 1) ^ (3 / 2 : ℝ) := by
  have hu0 := zero_lt_one.trans hu
  rw [wkbPotQ_def, Real.mul_rpow (by positivity)
      (sub_nonneg.mpr (Real.one_lt_rpow hu (by positivity)).le),
    Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hu0 _).le, ← Real.rpow_mul hu0.le,
    show (1 / (4 * lam ^ 2)) ^ (3 / 2 : ℝ) = 1 / (8 * lam ^ 3) by
      rw [show (1 / (4 * lam ^ 2)) = (1 / (2 * lam)) ^ 2 by ring, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity) ]; norm_num; field_simp [hlam.ne']; norm_num]
  congr 2; field_simp [hlam.ne']

lemma deriv_wkbPotQ_div_rpow_eq {α lam u : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hu : 1 < u) :
    deriv (wkbPotQ α lam) u / (wkbPotQ α lam u) ^ (3 / 2 : ℝ) =
      2 * lam * (((α + 1) / lam - 2) * u ^ (-1 / (2 * lam) + α / lam) -
        (1 / lam - 2) * u ^ (-1 / (2 * lam))) * (u ^ (α / lam) - 1) ^ (-3 / 2 : ℝ) := by
  have hu0 := zero_lt_one.trans hu
  have hsub : 0 < u ^ (α / lam) - 1 := sub_pos.mpr (Real.one_lt_rpow hu (by positivity))
  rw [deriv_wkbPotQ_of_pos hu0, wkbPotQ_rpow_three_halves hα hlam hu, div_eq_mul_inv, mul_inv,
    mul_inv, ← Real.rpow_neg hsub.le, show -(3 / 2 : ℝ) = -3 / 2 by ring, Real.rpow_add hu0,
    show (1 / (8 * lam ^ 3))⁻¹ = 8 * lam ^ 3 by field_simp [hlam.ne'],
    ← show u ^ (1 / lam - 3) / u ^ (3 / (2 * lam) - 3) = u ^ (-1 / (2 * lam)) by
      rw [← Real.rpow_sub hu0]; congr 1; field_simp [hlam.ne']; ring]
  field_simp [hlam.ne', (Real.rpow_pos_of_pos hu0 (3 / (2 * lam) - 3)).ne']; ring

/-- Exact algebraic antiderivative decomposition of `q'' / q^{3/2}` on `(1, ∞)`. -/
theorem wkbPotQ_secondDeriv_div_rpow_eq {α lam yHat : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hy : 1 < yHat) :
    deriv (deriv (wkbPotQ α lam)) yHat / (wkbPotQ α lam yHat) ^ (3 / 2 : ℝ) =
      (6 - (α + 1) / lam ^ 2) * (yHat ^ 2 * Real.sqrt (wkbPotQ α lam yHat))⁻¹ -
        4 * lam * ((α + 2) / lam - 5) *
          deriv (fun u : ℝ ↦ u ^ (-1 / (2 * lam)) * (u ^ (α / lam) - 1) ^ (-1 / 2 : ℝ)) yHat := by
  have hy0 := zero_lt_one.trans hy; have hlam_ne := hlam.ne'
  set S : ℝ := yHat ^ (α / lam) - 1
  have hS_pos : 0 < S := sub_pos.mpr (Real.one_lt_rpow hy (by positivity))
  set a : ℝ := 1 / lam - 2; set b : ℝ := (α + 1) / lam - 2
  have hd2 : deriv (deriv (wkbPotQ α lam)) yHat =
      (1 / (4 * lam ^ 2)) * (b * (b - 1) * yHat ^ (b - 2) - a * (a - 1) * yHat ^ (a - 2)) := by
    have hev : deriv (wkbPotQ α lam) =ᶠ[𝓝 yHat]
        fun u : ℝ ↦ (1 / (4 * lam ^ 2)) * (b * u ^ (b - 1) - a * u ^ (a - 1)) := by
      filter_upwards [Ioi_mem_nhds hy0] with u hu
      rw [deriv_wkbPotQ_of_pos hu, mul_assoc, mul_sub, mul_left_comm (u ^ (1 / lam - 3)) _,
        ← Real.rpow_add hu, show 1 / lam - 3 + α / lam = b - 1 by simp only [b]; ring,
        show 1 / lam - 3 = a - 1 by simp only [a]; ring]; ring
    rw [(((((hasDerivAt_id yHat).rpow_const (p := b - 1) (Or.inl hy0.ne')).const_mul b).sub
      (((hasDerivAt_id yHat).rpow_const (p := a - 1) (Or.inl hy0.ne')).const_mul a)).const_mul
      (1 / (4 * lam ^ 2)) |>.congr_of_eventuallyEq hev).deriv]
    simp only [id_eq, one_mul, show b - 1 - 1 = b - 2 by ring,
      show a - 1 - 1 = a - 2 by ring]; ring
  have hm1 : HasDerivAt (fun u : ℝ ↦ u ^ (-1 / (2 * lam)))
      ((-1 / (2 * lam)) * yHat ^ (-1 / (2 * lam) - 1)) yHat := by
    simpa using (hasDerivAt_id yHat).rpow_const (Or.inl hy0.ne') (p := -1 / (2 * lam))
  have hm2 : HasDerivAt (fun u : ℝ ↦ (u ^ (α / lam) - 1) ^ (-1 / 2 : ℝ))
      ((α / lam * yHat ^ (α / lam - 1)) * (-1 / 2 : ℝ) * S ^ (-1 / 2 - 1 : ℝ)) yHat := by
    simpa [S] using (((hasDerivAt_id yHat).rpow_const (Or.inl hy0.ne')
      (p := α / lam)).sub_const 1).rpow_const (Or.inl hS_pos.ne') (p := (-1 / 2 : ℝ))
  have hm : HasDerivAt (fun u : ℝ ↦ u ^ (-1 / (2 * lam)) * (u ^ (α / lam) - 1) ^ (-1 / 2 : ℝ))
      ((-1 / (2 * lam)) * yHat ^ (-1 / (2 * lam) - 1) * S ^ (-1 / 2 : ℝ) + yHat ^ (-1 / (2 * lam)) *
        ((α / lam * yHat ^ (α / lam - 1)) * (-1 / 2 : ℝ) * S ^ (-1 / 2 - 1 : ℝ))) yHat :=
    hm1.mul hm2
  have hS_neg12 : S ^ (-1 / 2 : ℝ) = S * S ^ (-3 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one S]; rw [← Real.rpow_add hS_pos]; congr 1; norm_num
  have hys : yHat ^ (-1 / (2 * lam) - 1) * S =
      yHat ^ (-1 / (2 * lam) + α / lam - 1) - yHat ^ (-1 / (2 * lam) - 1) := by
    rw [show S = yHat ^ (α / lam) - 1 from rfl, mul_sub, mul_one, ← Real.rpow_add hy0]
    congr 2; ring
  have hLHS : deriv (deriv (wkbPotQ α lam)) yHat / (wkbPotQ α lam yHat) ^ (3 / 2 : ℝ) =
      2 * lam * (b * (b - 1) * yHat ^ (-1 / (2 * lam) + α / lam - 1) -
        a * (a - 1) * yHat ^ (-1 / (2 * lam) - 1)) * S ^ (-3 / 2 : ℝ) := by
    rw [hd2, wkbPotQ_rpow_three_halves hα hlam hy, div_eq_mul_inv, mul_inv, mul_inv,
      ← Real.rpow_neg hS_pos.le, show -(3 / 2 : ℝ) = -3 / 2 by ring,
      show yHat ^ (-1 / (2 * lam) + α / lam - 1) = yHat ^ (b - 2) * (yHat ^ (3 / (2 * lam) - 3))⁻¹
        by rw [← div_eq_mul_inv, ← Real.rpow_sub hy0]; congr 1; simp only [b]; ring,
      show yHat ^ (-1 / (2 * lam) - 1) = yHat ^ (a - 2) * (yHat ^ (3 / (2 * lam) - 3))⁻¹ by
        rw [← div_eq_mul_inv, ← Real.rpow_sub hy0]; congr 1; simp only [a]; ring]
    field_simp [hlam_ne]; ring
  have hRHS1 : (yHat ^ 2 * Real.sqrt (wkbPotQ α lam yHat))⁻¹ =
      2 * lam * (yHat ^ (-1 / (2 * lam) + α / lam - 1) - yHat ^ (-1 / (2 * lam) - 1)) *
        S ^ (-3 / 2 : ℝ) := by
    rw [sqrt_wkbPotQ_of_gt hα hlam hy, Real.sqrt_eq_rpow, ← mul_assoc, mul_inv, mul_inv, mul_inv,
      ← Real.rpow_two, ← Real.rpow_neg hy0.le, ← Real.rpow_neg hy0.le, ← Real.rpow_neg hS_pos.le,
      show -(1 / 2 : ℝ) = -1 / 2 by ring, hS_neg12,
      show yHat ^ (-(2 : ℝ)) * ((1 / (2 * lam))⁻¹ * yHat ^ (-(1 / (2 * lam) - 1))) =
        2 * lam * yHat ^ (-1 / (2 * lam) - 1) by
        rw [mul_left_comm, ← Real.rpow_add hy0,
          show -(2 : ℝ) + -(1 / (2 * lam) - 1) = -1 / (2 * lam) - 1 by ring]; field_simp [hlam_ne] ]
    linear_combination 2 * lam * S ^ (-3 / 2 : ℝ) * hys
  have hRHS2 : deriv (fun u : ℝ ↦ u ^ (-1 / (2 * lam)) * (u ^ (α / lam) - 1) ^ (-1 / 2 : ℝ)) yHat =
      (-(1 / (2 * lam)) * (yHat ^ (-1 / (2 * lam) + α / lam - 1) - yHat ^ (-1 / (2 * lam) - 1)) -
        (α / (2 * lam)) * yHat ^ (-1 / (2 * lam) + α / lam - 1)) * S ^ (-3 / 2 : ℝ) := by
    rw [hm.deriv, show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num, hS_neg12]
    have hpow : yHat ^ (-1 / (2 * lam)) * yHat ^ (α / lam - 1) =
        yHat ^ (-1 / (2 * lam) + α / lam - 1) := by rw [← Real.rpow_add hy0]; congr 1; ring
    linear_combination (-1 / (2 * lam)) * S ^ (-3 / 2 : ℝ) * hys -
      (α / (2 * lam)) * S ^ (-3 / 2 : ℝ) * hpow
  rw [hLHS, hRHS1, hRHS2]; simp only [a, b]; field_simp [hlam_ne]; ring

/-- The combined exact derivative primitive `G(\hat{y})` inside `{S_2^{(L)}}'(\hat{y})`. -/
noncomputable def wkbExactPrim (α lam : ℝ) (yHat : ℝ) : ℝ :=
  -(1 / 48) * (-4 * lam * ((α + 2) / lam - 5) *
      (yHat ^ (-1 / (2 * lam)) * (yHat ^ (α / lam) - 1) ^ (-1 / 2 : ℝ)) +
    5 * (deriv (wkbPotQ α lam) yHat / (wkbPotQ α lam yHat) ^ (3 / 2 : ℝ)))

lemma wkbExactPrim_def (α lam yHat : ℝ) : wkbExactPrim α lam yHat =
    -(1 / 48) * (-4 * lam * ((α + 2) / lam - 5) *
        (yHat ^ (-1 / (2 * lam)) * (yHat ^ (α / lam) - 1) ^ (-1 / 2 : ℝ)) +
      5 * (deriv (wkbPotQ α lam) yHat / (wkbPotQ α lam yHat) ^ (3 / 2 : ℝ))) := by rfl

/-- The regularized non-exact integrand of `{S_2^{(L)}}'(\hat{y})` on `(1, ∞)`. -/
noncomputable def wkbS2RegIntegrand (α l : ℝ) (L : ℕ) (yHat : ℝ) : ℝ :=
  -(1 / 48) * (6 - (α + 1) / (wkbLambda l) ^ 2) *
      (yHat ^ 2 * Real.sqrt (wkbPotQ α (wkbLambda l) yHat))⁻¹ -
    ((L : ℝ) * (α + 1) / ((wkbLambda l) ^ 2 * yHat ^ 2)) /
      (2 * Real.sqrt (wkbPotQ α (wkbLambda l) yHat))

lemma wkbS2RegIntegrand_def (α l : ℝ) (L : ℕ) (yHat : ℝ) : wkbS2RegIntegrand α l L yHat =
    -(1 / 48) * (6 - (α + 1) / (wkbLambda l) ^ 2) *
        (yHat ^ 2 * Real.sqrt (wkbPotQ α (wkbLambda l) yHat))⁻¹ -
      ((L : ℝ) * (α + 1) / ((wkbLambda l) ^ 2 * yHat ^ 2)) /
        (2 * Real.sqrt (wkbPotQ α (wkbLambda l) yHat)) := by rfl

lemma wkbS2RegIntegrand_integrableOn {α l : ℝ} (L : ℕ) (hα : 0 < α) (hl : -1 / 2 < l) :
    IntegrableOn (wkbS2RegIntegrand α l L) (Set.Ioi (1 : ℝ)) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hne : ∫ yHat in Set.Ioi (1 : ℝ), (yHat ^ 2 * Real.sqrt (wkbPotQ α lam yHat))⁻¹ ≠ 0 := by
    rw [integral_inv_yHat_sq_sqrt_wkbPotQ hα hlam]; positivity
  rw [show wkbS2RegIntegrand α l L = fun yHat : ℝ ↦
      (-(1 / 48) * (6 - (α + 1) / lam ^ 2) - (L : ℝ) * (α + 1) / (2 * lam ^ 2)) *
        (yHat ^ 2 * Real.sqrt (wkbPotQ α lam yHat))⁻¹ from
    funext fun yHat ↦ by rw [wkbS2RegIntegrand_def]; ring]
  exact (Integrable.of_integral_ne_zero hne).const_mul _

lemma differentiableAt_wkbExactPrim {α lam u : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hu : 1 < u) : DifferentiableAt ℝ (wkbExactPrim α lam) u ∧
      DifferentiableAt ℝ
        (fun t : ℝ ↦ t ^ (-1 / (2 * lam)) * (t ^ (α / lam) - 1) ^ (-1 / 2 : ℝ)) u ∧
      DifferentiableAt ℝ
        (fun t : ℝ ↦ deriv (wkbPotQ α lam) t / (wkbPotQ α lam t) ^ (3 / 2 : ℝ)) u := by
  have hu0 := zero_lt_one.trans hu
  have hsub : 0 < u ^ (α / lam) - 1 := sub_pos.mpr (Real.one_lt_rpow hu (by positivity))
  have hq_pos : 0 < wkbPotQ α lam u := by rw [wkbPotQ_def]; positivity
  have hd1 : DifferentiableAt ℝ
      (fun t : ℝ ↦ t ^ (-1 / (2 * lam)) * (t ^ (α / lam) - 1) ^ (-1 / 2 : ℝ)) u :=
    (Real.differentiableAt_rpow_const_of_ne (-1 / (2 * lam)) hu0.ne').mul
      (((Real.differentiableAt_rpow_const_of_ne (α / lam) hu0.ne').sub_const 1).rpow_const
        (Or.inl hsub.ne'))
  have hq_diff : DifferentiableAt ℝ (wkbPotQ α lam) u :=
    (((Real.differentiableAt_rpow_const_of_ne ((α + 1) / lam - 2) hu0.ne').sub
      (Real.differentiableAt_rpow_const_of_ne (1 / lam - 2) hu0.ne')).const_mul
      (1 / (4 * lam ^ 2))).congr_of_eventuallyEq <| Eventually.mono (Ioi_mem_nhds hu0) fun t ht ↦ by
        simp only [wkbPotQ_def, mul_sub, mul_one, Pi.sub_apply]
        rw [mul_assoc, ← Real.rpow_add ht, show 1 / lam - 2 + α / lam = (α + 1) / lam - 2 by ring]
  have hd2 : DifferentiableAt ℝ
      (fun t : ℝ ↦ deriv (wkbPotQ α lam) t / (wkbPotQ α lam t) ^ (3 / 2 : ℝ)) u :=
    ((((Real.differentiableAt_rpow_const_of_ne (1 / lam - 3) hu0.ne').const_mul _).mul
      (((Real.differentiableAt_rpow_const_of_ne (α / lam) hu0.ne').const_mul _).sub_const
        _)).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hu0) fun _ ht ↦
      deriv_wkbPotQ_of_pos ht)).div (hq_diff.rpow_const (Or.inl hq_pos.ne'))
      (Real.rpow_pos_of_pos hq_pos _).ne'
  exact ⟨(funext (wkbExactPrim_def α lam) : wkbExactPrim α lam = _) ▸
    ((hd1.const_mul _).add (hd2.const_mul 5)).const_mul _, hd1, hd2⟩

/-- Exact decomposition of `wkbS2Deriv` at `ε = 0` into the regularized integrand plus
`deriv (wkbExactPrim α lam)` on `(1, ∞)`. -/
theorem wkbS2Deriv_eq_reg_add_deriv_prim {α l yHat : ℝ} {L : ℕ} {ys : Fin L → ℝ}
    (hα : 0 < α) (hl : -1 / 2 < l) (hy : 1 < yHat) :
    wkbS2Deriv (wkbPotQ α (wkbLambda l)) (fun u ↦ wkbXiPot α (wkbLambda l) ys 0 u) yHat =
      wkbS2RegIntegrand α l L yHat + deriv (wkbExactPrim α (wkbLambda l)) yHat := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  obtain ⟨_, hd1, hd2⟩ := differentiableAt_wkbExactPrim hα hlam hy
  have hd_prim : deriv (wkbExactPrim α lam) yHat = -(1 / 48) * (-4 * lam * ((α + 2) / lam - 5) *
      deriv (fun u : ℝ ↦ u ^ (-1 / (2 * lam)) * (u ^ (α / lam) - 1) ^ (-1 / 2 : ℝ)) yHat +
      5 * deriv (fun u : ℝ ↦ deriv (wkbPotQ α lam) u / (wkbPotQ α lam u) ^ (3 / 2 : ℝ)) yHat) :=
    ((((hd1.hasDerivAt.const_mul (-4 * lam * ((α + 2) / lam - 5))).add
      (hd2.hasDerivAt.const_mul 5)).const_mul (-(1 / 48))).congr_of_eventuallyEq
      (.of_forall fun t ↦ (wkbExactPrim_def α lam t).symm)).deriv
  rw [wkbS2Deriv_def, wkbS2RegIntegrand_def, hd_prim,
    wkbXiPot_zero ys hlam.ne' (zero_lt_one.trans hy), wkbPotQ_secondDeriv_div_rpow_eq hα hlam hy]
  ring

/-- The exact primitive `wkbExactPrim α lam yHat` vanishes as `yHat → +∞`. -/
theorem tendsto_wkbExactPrim_atTop {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (wkbExactPrim α lam) atTop (𝓝 0) := by
  set C : ℝ := (1 / 48) * (4 * lam * |(α + 2) / lam - 5| * Real.sqrt 2 +
    5 * (2 * lam * (|(α + 1) / lam - 2| + |1 / lam - 2|) * (Real.sqrt 2) ^ 3))
  have hdom : ∀ᶠ u : ℝ in atTop, ‖wkbExactPrim α lam u‖ ≤ C * u ^ (-((α + 1) / (2 * lam))) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop ((2 : ℝ) ^ (lam / α))]
      with u hu1 hu2
    have hu0 := zero_lt_one.trans hu1
    have hsub_pos : 0 < u ^ (α / lam) - 1 := sub_pos.mpr (Real.one_lt_rpow hu1 (by positivity))
    have hinv_le := rpow_sub_one_neg_half_le hα hlam hu2
    have ht1 : |u ^ (-1 / (2 * lam)) * (u ^ (α / lam) - 1) ^ (-1 / 2 : ℝ)| ≤
        Real.sqrt 2 * u ^ (-((α + 1) / (2 * lam))) := by
      rw [abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add hu0]; congr 2; field_simp [hlam.ne']; ring
    have hinv3_le : (u ^ (α / lam) - 1) ^ (-3 / 2 : ℝ) ≤
        (Real.sqrt 2) ^ 3 * u ^ (-3 * α / (2 * lam)) := by
      rw [show (-3 / 2 : ℝ) = (-1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hsub_pos.le,
        Real.rpow_natCast]
      refine (pow_le_pow_left₀ (by positivity) hinv_le 3).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu0.le]; congr 2; ring
    have ht2 : |deriv (wkbPotQ α lam) u / (wkbPotQ α lam u) ^ (3 / 2 : ℝ)| ≤
        2 * lam * (|(α + 1) / lam - 2| + |1 / lam - 2|) * (Real.sqrt 2) ^ 3 *
          u ^ (-((α + 1) / (2 * lam))) := by
      rw [deriv_wkbPotQ_div_rpow_eq hα hlam hu1, abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_pos (Real.rpow_pos_of_pos hsub_pos _)]
      have h1_le := Real.rpow_le_rpow_of_exponent_le hu1.le
        (by linarith [show 0 < α / lam by positivity] : -1 / (2 * lam) ≤ -1 / (2 * lam) + α / lam)
      have hlin : |((α + 1) / lam - 2) * u ^ (-1 / (2 * lam) + α / lam) -
            (1 / lam - 2) * u ^ (-1 / (2 * lam))| ≤
          (|(α + 1) / lam - 2| + |1 / lam - 2|) * u ^ (-1 / (2 * lam) + α / lam) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
          abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
        nlinarith [abs_nonneg (1 / lam - 2)]
      calc 2 * lam * |_| * (u ^ (α / lam) - 1) ^ (-3 / 2 : ℝ)
          ≤ 2 * lam * ((|(α + 1) / lam - 2| + |1 / lam - 2|) * u ^ (-1 / (2 * lam) + α / lam)) *
              ((Real.sqrt 2) ^ 3 * u ^ (-3 * α / (2 * lam))) := by gcongr
        _ = _ := by
          rw [mul_assoc, mul_assoc (|(α + 1) / lam - 2| + |1 / lam - 2|),
            show u ^ (-1 / (2 * lam) + α / lam) * ((Real.sqrt 2) ^ 3 * u ^ (-3 * α / (2 * lam))) =
                (Real.sqrt 2) ^ 3 * u ^ (-((α + 1) / (2 * lam))) by
              rw [mul_left_comm, ← Real.rpow_add hu0,
                show -1 / (2 * lam) + α / lam + -3 * α / (2 * lam) = -((α + 1) / (2 * lam)) by
                  field_simp [hlam.ne']; ring] ]; ring
    have h1_abs : |-4 * lam * ((α + 2) / lam - 5) *
        (u ^ (-1 / (2 * lam)) * (u ^ (α / lam) - 1) ^ (-1 / 2 : ℝ))| ≤
        4 * lam * |(α + 2) / lam - 5| * (Real.sqrt 2 * u ^ (-((α + 1) / (2 * lam)))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hlam]
      gcongr
    have h2_abs : |5 * (deriv (wkbPotQ α lam) u / (wkbPotQ α lam u) ^ (3 / 2 : ℝ))| ≤
        5 * (2 * lam * (|(α + 1) / lam - 2| + |1 / lam - 2|) * (Real.sqrt 2) ^ 3 *
          u ^ (-((α + 1) / (2 * lam)))) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; gcongr
    rw [wkbExactPrim_def, Real.norm_eq_abs, abs_mul, show |-(1 / 48 : ℝ)| = 1 / 48 by norm_num]
    calc (1 / 48 : ℝ) * |-4 * lam * ((α + 2) / lam - 5) *
            (u ^ (-1 / (2 * lam)) * (u ^ (α / lam) - 1) ^ (-1 / 2 : ℝ)) +
          5 * (deriv (wkbPotQ α lam) u / (wkbPotQ α lam u) ^ (3 / 2 : ℝ))|
        ≤ (1 / 48) * (|-4 * lam * ((α + 2) / lam - 5) *
            (u ^ (-1 / (2 * lam)) * (u ^ (α / lam) - 1) ^ (-1 / 2 : ℝ))| +
          |5 * (deriv (wkbPotQ α lam) u / (wkbPotQ α lam u) ^ (3 / 2 : ℝ))|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ (1 / 48) * (4 * lam * |(α + 2) / lam - 5| *
              (Real.sqrt 2 * u ^ (-((α + 1) / (2 * lam)))) +
            5 * (2 * lam * (|(α + 1) / lam - 2| + |1 / lam - 2|) * (Real.sqrt 2) ^ 3 *
              u ^ (-((α + 1) / (2 * lam))))) :=
            mul_le_mul_of_nonneg_left (add_le_add h1_abs h2_abs) (by norm_num)
      _ = C * u ^ (-((α + 1) / (2 * lam))) := by simp only [C]; ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_mul_rpow_neg_atTop (by positivity) C)
    (.of_forall fun _ ↦ norm_nonneg _) hdom

/-- Smooth keyhole contour `\gamma_{R, \delta} : [-1, 1] \to \mathbb{C}` encircling `1` from
`R + i \delta` to `R - i \delta`. -/
noncomputable def wkbKeyholeContour (R δ t : ℝ) : ℂ :=
  ((1 / 2 + (R - 1 / 2) * t ^ 2 : ℝ) : ℂ) - I * (δ * t : ℝ)

lemma wkbKeyholeContour_def (R δ t : ℝ) :
    wkbKeyholeContour R δ t = ((1 / 2 + (R - 1 / 2) * t ^ 2 : ℝ) : ℂ) - I * (δ * t : ℝ) := by rfl
lemma wkbKeyholeContour_neg_one (R δ : ℝ) :
    wkbKeyholeContour R δ (-1) = (R : ℂ) + I * (δ : ℂ) := by
  simp only [wkbKeyholeContour_def]; push_cast; ring
lemma wkbKeyholeContour_one (R δ : ℝ) :
    wkbKeyholeContour R δ 1 = (R : ℂ) - I * (δ : ℂ) := by
  simp only [wkbKeyholeContour_def]; push_cast; ring

/-- Vanishing of the keyhole contour integral of any complex exact derivative `G'` whose
primitive `G` vanishes at `R \pm i \delta` as `R → +∞`, via
`TauCeti.Contour.integral_deriv_smul_comp_eq_sub_of_hasDerivAt`. -/
theorem wkbKeyhole_exact_part_tendsto_zero {δ : ℝ} {G G' : ℂ → ℂ}
    (hG_holo : ∀ R : ℝ, 1 < R → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt G (G' (wkbKeyholeContour R δ t)) (wkbKeyholeContour R δ t))
    (hG'_cont : ∀ R : ℝ, 1 < R →
      ContinuousOn G' (wkbKeyholeContour R δ '' Set.Icc (-1 : ℝ) 1))
    (hG_plus : Tendsto (fun R : ℝ ↦ G ((R : ℂ) + I * (δ : ℂ))) atTop (𝓝 0))
    (hG_minus : Tendsto (fun R : ℝ ↦ G ((R : ℂ) - I * (δ : ℂ))) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦
        ∫ t in (-1 : ℝ)..1, deriv (wkbKeyholeContour R δ) t * G' (wkbKeyholeContour R δ t))
      atTop (𝓝 0) := by
  have hev : ∀ᶠ R : ℝ in atTop,
      (∫ t in (-1 : ℝ)..1, deriv (wkbKeyholeContour R δ) t * G' (wkbKeyholeContour R δ t)) =
      G ((R : ℂ) - I * (δ : ℂ)) - G ((R : ℂ) + I * (δ : ℂ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hγ_diff : Differentiable ℝ (wkbKeyholeContour R δ) := fun t ↦ by
      change DifferentiableAt ℝ
        (fun x : ℝ ↦ ((1 / 2 + (R - 1 / 2) * x ^ 2 : ℝ) : ℂ) - I * (δ * x : ℝ)) t; fun_prop
    have hdγ_cont : Continuous (deriv (wkbKeyholeContour R δ)) := by
      have hdeq : deriv (wkbKeyholeContour R δ) = fun u : ℝ ↦
          ((2 * (R - 1 / 2) * u : ℝ) : ℂ) - I * (δ : ℂ) := by
        ext u; rw [show wkbKeyholeContour R δ = fun x : ℝ ↦
          ((1 / 2 + (R - 1 / 2) * x ^ 2 : ℝ) : ℂ) - I * (δ * x : ℝ) from
          funext (wkbKeyholeContour_def R δ)]
        have hd1 : HasDerivAt (fun x : ℝ ↦ ((1 / 2 + (R - 1 / 2) * x ^ 2 : ℝ) : ℂ))
            ((2 * (R - 1 / 2) * u : ℝ) : ℂ) u :=
          (by convert ((hasDerivAt_pow 2 u).const_mul (R - 1 / 2)).const_add (1 / 2) using 1; ring :
            HasDerivAt (fun x : ℝ ↦ 1 / 2 + (R - 1 / 2) * x ^ 2)
              (2 * (R - 1 / 2) * u) u).ofReal_comp
        exact (hd1.sub (by simpa using (((hasDerivAt_id' u).const_mul δ).ofReal_comp).const_mul I :
          HasDerivAt (fun x : ℝ ↦ I * ((δ * x : ℝ) : ℂ)) (I * (δ : ℂ)) u)).deriv
      rw [hdeq]; fun_prop
    have hu : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
    rw [← wkbKeyholeContour_one R δ, ← wkbKeyholeContour_neg_one R δ]
    simpa only [smul_eq_mul] using
      TauCeti.Contour.integral_deriv_smul_comp_eq_sub_of_hasDerivAt
        (hu ▸ fun t ht ↦
          ((hG_holo R hR t ht).continuousAt.comp (hγ_diff t).continuousAt).continuousWithinAt)
        (fun t _ ↦ hγ_diff t)
        (fun t ht ↦ hG_holo R hR t (Set.Ioo_subset_Icc_self (by simpa using ht)))
        (ContinuousOn.intervalIntegrable <| hu ▸
          hdγ_cont.continuousOn.smul ((hG'_cont R hR).comp hγ_diff.continuous.continuousOn
            (Set.mapsTo_image _ _)))
  rw [tendsto_congr' hev]; simpa using hG_minus.sub hG_plus

/-- Regularized left-moving WKB chiral charge `(M / 4) * (-2) * ∫_1^∞ S_{2,reg}'`. -/
noncomputable def wkbChiralEnergy (M α l : ℝ) (L : ℕ) : ℝ :=
  (M / 4) * (-2 * ∫ yHat in Set.Ioi (1 : ℝ), wkbS2RegIntegrand α l L yHat)
/-- Total WKB momentum `P = \mathcal{E} - \bar{\mathcal{E}}`. -/
noncomputable def wkbMomentum (M α l : ℝ) (L LBar : ℕ) : ℝ :=
  wkbChiralEnergy M α l L - wkbChiralEnergy M α l LBar
/-- Total WKB energy `E = \mathcal{E} + \bar{\mathcal{E}}`. -/
noncomputable def wkbEnergy (M α l : ℝ) (L LBar : ℕ) : ℝ :=
  wkbChiralEnergy M α l L + wkbChiralEnergy M α l LBar

lemma wkbChiralEnergy_def (M α l : ℝ) (L : ℕ) : wkbChiralEnergy M α l L =
    (M / 4) * (-2 * ∫ yHat in Set.Ioi (1 : ℝ), wkbS2RegIntegrand α l L yHat) := by rfl
lemma wkbMomentum_def (M α l : ℝ) (L LBar : ℕ) :
    wkbMomentum M α l L LBar = wkbChiralEnergy M α l L - wkbChiralEnergy M α l LBar := by rfl
lemma wkbEnergy_def (M α l : ℝ) (L LBar : ℕ) :
    wkbEnergy M α l L LBar = wkbChiralEnergy M α l L + wkbChiralEnergy M α l LBar := by rfl

/-- Exact evaluation of the left-moving WKB chiral charge `\mathcal{E}`. -/
theorem wkbChiralEnergy_eq {M α l : ℝ} (L : ℕ) (hM : 0 < M) (hα : 0 < α) (hl : -1 / 2 < l) :
    wkbChiralEnergy M α l L =
      -(Real.pi / (12 * cftRadius M α)) *
        (1 - 6 * (l + 1 / 2) ^ 2 / (α + 1) - 24 * (L : ℝ)) := by
  set lam := wkbLambda l; have hlam : 0 < lam := by simp only [lam, wkbLambda_def]; linarith
  have hfun : (fun yHat : ℝ ↦ wkbS2RegIntegrand α l L yHat) =
      fun yHat : ℝ ↦ (-(1 / 48) * (6 - (α + 1) / lam ^ 2) - (L : ℝ) * (α + 1) / (2 * lam ^ 2)) *
        (yHat ^ 2 * Real.sqrt (wkbPotQ α lam yHat))⁻¹ := by
    ext yHat; simp only [wkbS2RegIntegrand_def, lam]; ring
  rw [wkbChiralEnergy_def, hfun, MeasureTheory.integral_const_mul,
    integral_inv_yHat_sq_sqrt_wkbPotQ hα hlam, cftRadius_def]
  have hγ1 : Real.Gamma (1 + 1 / (2 * α)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hγ2 : Real.Gamma (3 / 2 + 1 / (2 * α)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hM.ne', (by linarith : α + 1 ≠ 0), hlam.ne', hγ1, hγ2, hpi]
  rw [Real.sq_sqrt Real.pi_pos.le]; simp only [lam, wkbLambda_def]; ring

/-- Exact WKB momentum quantization rule `P = 2π (L - \bar{L}) / \mathcal{R}`. -/
theorem wkbMomentum_eq {M α l : ℝ} (L LBar : ℕ) (hM : 0 < M) (hα : 0 < α) (hl : -1 / 2 < l) :
    wkbMomentum M α l L LBar = 2 * Real.pi * ((L : ℝ) - (LBar : ℝ)) / cftRadius M α := by
  rw [wkbMomentum_def, wkbChiralEnergy_eq L hM hα hl, wkbChiralEnergy_eq LBar hM hα hl]; ring

/-- Exact WKB total energy and effective central charge `E = -π c_{\mathrm{eff}} / (6 \mathcal{R})`.
-/
theorem wkbEnergy_eq {M α l : ℝ} (L LBar : ℕ) (hM : 0 < M) (hα : 0 < α) (hl : -1 / 2 < l) :
    wkbEnergy M α l L LBar =
      -(Real.pi / (6 * cftRadius M α)) * effectiveCentralCharge α l L LBar := by
  rw [wkbEnergy_def, wkbChiralEnergy_eq L hM hα hl, wkbChiralEnergy_eq LBar hM hα hl,
    effectiveCentralCharge_def]; ring

end WKBQuantization

end Papers.arxiv_2212_13957
