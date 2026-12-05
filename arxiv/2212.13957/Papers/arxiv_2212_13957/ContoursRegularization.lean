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

public import Papers.arxiv_2212_13957.ContoursCircumference

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Contour Equivalence and Analytic-Continuation Regularization

Formalization of the remaining Section 3.3–3.4 results from `arXiv:2212.13957v1`:

1. **Contour equivalence of `Γ₂` (`\bar{Γ}₂`) and `γ₂` (`\bar{γ}₂`)** (`main.tex:466–468`):
   for integrands `F : ℂ → ℂ` decaying faster than `ρ⁻¹` in the sector `|arg z| ≤ π / (2α + 2)`
   (in particular, `‖F z‖ ≤ C * ‖z‖ ^ (-β)` with `β > 1`), the upper and lower anti-Stokes arch
   integrals at radius `ρ` vanish as `ρ → +∞`.
2. **Analytic-continuation regularization `(3.23)`** (`main.tex:508–512`):
   evaluating `∫_{s}^{∞} (t^(2α) - s^(2α))^a dt` on the convergence strip `-1 < Re(a) < -1/(2α)`
   in terms of Beta/Gamma functions, proving holomorphicity of the regularized circumference
   `analyticRegMR α s a` away from Gamma poles (in particular at `a = 1/2` for `α > 1`), and
   showing that its analytic continuation to `a = 1/2` reproduces `odeImVolume α s`.

## Main declarations

* `Papers.arxiv_2212_13957.contourArchUpper`, `contourArchLower`, `contourArchSum`:
  anti-Stokes circular arch contour integrals along `θ ↦ ρ * exp (iθ)`.
* `Papers.arxiv_2212_13957.tendsto_contourArch_zero`: vanishing of the arch integrals for
  rapidly decaying integrands (`ρ * sup_{|θ| ≤ Ω} ‖F(ρ e^{iθ})‖ → 0`).
* `Papers.arxiv_2212_13957.tendsto_contourArch_zero_of_rpow_decay`: corollary for power decay
  `‖F z‖ ≤ C * ‖z‖ ^ (-β)` with `β > 1`.
* `Papers.arxiv_2212_13957.analyticRegMR`: the meromorphic continuation `(3.23)` of the
  branch-cut integral to complex exponents `a : ℂ`.
* `Papers.arxiv_2212_13957.integral_Ioi_mShGPotential_cpow`: exact Beta/Gamma evaluation on the
  convergence strip `-1 < Re(a) < -1 / (2 * α)`.
* `Papers.arxiv_2212_13957.differentiableAt_analyticRegMR`, `analyticRegMR_one_half`:
  holomorphicity away from Gamma poles and exact equality
  `analyticRegMR α s (1 / 2) = odeImVolume α s`.
-/

public section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2212_13957

/-! ### Contour equivalence of `Γ₂` and `γ₂` for rapidly decaying integrands -/

section ArchEquivalence

/-- Upper circular arch contour integral `∫_{0}^{Ω} F(ρ e^{iθ}) i ρ e^{iθ} dθ`. -/
noncomputable def contourArchUpper (F : ℂ → ℂ) (ρ Ω : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..Ω,
    F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) * (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ)))

lemma contourArchUpper_def (F : ℂ → ℂ) (ρ Ω : ℝ) :
    contourArchUpper F ρ Ω =
      ∫ θ in (0 : ℝ)..Ω,
        F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) * (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ))) := by
  rfl

/-- Lower circular arch contour integral `∫_{-Ω}^{0} F(ρ e^{iθ}) i ρ e^{iθ} dθ`. -/
noncomputable def contourArchLower (F : ℂ → ℂ) (ρ Ω : ℝ) : ℂ :=
  ∫ θ in (-Ω)..(0 : ℝ),
    F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) * (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ)))

lemma contourArchLower_def (F : ℂ → ℂ) (ρ Ω : ℝ) :
    contourArchLower F ρ Ω =
      ∫ θ in (-Ω)..(0 : ℝ),
        F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) * (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ))) := by
  rfl

/-- Combined anti-Stokes arch contour integral along `c₂⁻(ρ) ∪ c₂⁺(ρ)`. -/
noncomputable def contourArchSum (F : ℂ → ℂ) (ρ Ω : ℝ) : ℂ :=
  contourArchLower F ρ Ω + contourArchUpper F ρ Ω

lemma contourArchSum_def (F : ℂ → ℂ) (ρ Ω : ℝ) :
    contourArchSum F ρ Ω = contourArchLower F ρ Ω + contourArchUpper F ρ Ω := by
  rfl

lemma barArchSum_eq_neg_contourArchSum (α s ρ Ω : ℝ) :
    barArchSum α s ρ Ω = -contourArchSum (sqrtMShGPot α s) ρ Ω := by
  rw [barArchSum_def, contourArchSum_def, contourArchLower_def, contourArchUpper_def]
  simp only [← archIntegrand_def]
  rw [intervalIntegral.integral_symm 0 Ω, intervalIntegral.integral_symm (-Ω) 0]
  ring

private lemma norm_polar_reg {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (I * (θ : ℂ))‖ = ρ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, mul_comm I _,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_I_mul_polar_reg {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ))‖ = ρ := by
  rw [mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_polar_reg hρ θ]

lemma tendsto_contourArchUpper_zero {Ω : ℝ} (hΩ : 0 ≤ Ω) {F : ℂ → ℂ}
    (hdecay : ∃ g : ℝ → ℝ, Tendsto (fun ρ ↦ ρ * g ρ) atTop (𝓝 0) ∧
      ∀ᶠ ρ : ℝ in atTop, ∀ θ ∈ Set.Icc (-Ω) Ω,
        ‖F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ≤ g ρ) :
    Tendsto (fun ρ : ℝ ↦ contourArchUpper F ρ Ω) atTop (𝓝 0) := by
  rcases hdecay with ⟨g, hg_lim, hg_le⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hbound : ∀ᶠ ρ : ℝ in atTop, ‖contourArchUpper F ρ Ω‖ ≤ (ρ * g ρ) * Ω := by
    filter_upwards [hg_le, eventually_gt_atTop (0 : ℝ)] with ρ hρ_le hρ_pos
    have hpt : ∀ θ ∈ Set.uIoc 0 Ω,
        ‖F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) * (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ≤
          ρ * g ρ := by
      intro θ hθ
      rw [Set.uIoc_of_le hΩ] at hθ
      have hθ_mem : θ ∈ Set.Icc (-Ω) Ω := ⟨by linarith [hθ.1, hΩ], hθ.2⟩
      rw [norm_mul, norm_I_mul_polar_reg hρ_pos.le θ]
      calc ‖F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ)))‖ * ρ
          ≤ g ρ * ρ := mul_le_mul_of_nonneg_right (hρ_le θ hθ_mem) hρ_pos.le
        _ = ρ * g ρ := mul_comm _ _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_nonneg hΩ] at hint
    simpa only [contourArchUpper_def] using hint
  have hlim : Tendsto (fun ρ : ℝ ↦ (ρ * g ρ) * Ω) atTop (𝓝 0) := by
    simpa only [zero_mul] using hg_lim.mul_const Ω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ norm_nonneg _) hbound

lemma tendsto_contourArchLower_zero {Ω : ℝ} (hΩ : 0 ≤ Ω) {F : ℂ → ℂ}
    (hdecay : ∃ g : ℝ → ℝ, Tendsto (fun ρ ↦ ρ * g ρ) atTop (𝓝 0) ∧
      ∀ᶠ ρ : ℝ in atTop, ∀ θ ∈ Set.Icc (-Ω) Ω,
        ‖F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ≤ g ρ) :
    Tendsto (fun ρ : ℝ ↦ contourArchLower F ρ Ω) atTop (𝓝 0) := by
  rcases hdecay with ⟨g, hg_lim, hg_le⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hbound : ∀ᶠ ρ : ℝ in atTop, ‖contourArchLower F ρ Ω‖ ≤ (ρ * g ρ) * Ω := by
    filter_upwards [hg_le, eventually_gt_atTop (0 : ℝ)] with ρ hρ_le hρ_pos
    have hpt : ∀ θ ∈ Set.uIoc (-Ω) 0,
        ‖F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ))) * (I * (ρ : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ≤
          ρ * g ρ := by
      intro θ hθ
      rw [Set.uIoc_of_le (neg_nonpos.mpr hΩ)] at hθ
      have hθ_mem : θ ∈ Set.Icc (-Ω) Ω := ⟨hθ.1.le, by linarith [hθ.2, hΩ]⟩
      rw [norm_mul, norm_I_mul_polar_reg hρ_pos.le θ]
      calc ‖F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ)))‖ * ρ
          ≤ g ρ * ρ := mul_le_mul_of_nonneg_right (hρ_le θ hθ_mem) hρ_pos.le
        _ = ρ * g ρ := mul_comm _ _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [zero_sub, neg_neg, abs_of_nonneg hΩ] at hint
    simpa only [contourArchLower_def] using hint
  have hlim : Tendsto (fun ρ : ℝ ↦ (ρ * g ρ) * Ω) atTop (𝓝 0) := by
    simpa only [zero_mul] using hg_lim.mul_const Ω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ norm_nonneg _) hbound

/-- For any integrand decaying faster than `ρ⁻¹` uniformly on the anti-Stokes sector
`|θ| ≤ Ω := π / (2 * α + 2)`, both arch integrals and their sum vanish as `ρ → +∞`, making
the regularized contours `Γ₂` (`\bar{Γ}₂`) equivalent to `γ₂` (`\bar{γ}₂`). -/
theorem tendsto_contourArch_zero {α : ℝ} (hα : 0 < α) {F : ℂ → ℂ}
    (hdecay : ∃ g : ℝ → ℝ, Tendsto (fun ρ ↦ ρ * g ρ) atTop (𝓝 0) ∧
      ∀ᶠ ρ : ℝ in atTop, ∀ θ ∈ Set.Icc (-(Real.pi / (2 * α + 2))) (Real.pi / (2 * α + 2)),
        ‖F ((ρ : ℂ) * Complex.exp (I * (θ : ℂ)))‖ ≤ g ρ) :
    Tendsto (fun ρ : ℝ ↦ contourArchUpper F ρ (Real.pi / (2 * α + 2))) atTop (𝓝 0) ∧
    Tendsto (fun ρ : ℝ ↦ contourArchLower F ρ (Real.pi / (2 * α + 2))) atTop (𝓝 0) ∧
    Tendsto (fun ρ : ℝ ↦ contourArchSum F ρ (Real.pi / (2 * α + 2))) atTop (𝓝 0) := by
  have hΩ : 0 ≤ Real.pi / (2 * α + 2) := by positivity
  have hup := tendsto_contourArchUpper_zero hΩ hdecay
  have hlo := tendsto_contourArchLower_zero hΩ hdecay
  refine ⟨hup, hlo, ?_⟩
  simpa only [contourArchSum_def, add_zero] using hlo.add hup

/-- Power-decay corollary: if `‖F z‖ ≤ C * ‖z‖ ^ (-β)` with `β > 1` on `|arg z| ≤ π / (2α + 2)`
for `‖z‖ ≥ R₀`, then the anti-Stokes arch integrals vanish as `ρ → +∞`. -/
theorem tendsto_contourArch_zero_of_rpow_decay {α C β R₀ : ℝ} (hα : 0 < α) (hβ : 1 < β)
    {F : ℂ → ℂ}
    (hbound : ∀ z : ℂ, R₀ ≤ ‖z‖ → |z.arg| ≤ Real.pi / (2 * α + 2) →
      ‖F z‖ ≤ C * ‖z‖ ^ (-β)) :
    Tendsto (fun ρ : ℝ ↦ contourArchUpper F ρ (Real.pi / (2 * α + 2))) atTop (𝓝 0) ∧
    Tendsto (fun ρ : ℝ ↦ contourArchLower F ρ (Real.pi / (2 * α + 2))) atTop (𝓝 0) ∧
    Tendsto (fun ρ : ℝ ↦ contourArchSum F ρ (Real.pi / (2 * α + 2))) atTop (𝓝 0) := by
  let Ω : ℝ := Real.pi / (2 * α + 2)
  have hΩ_lt_pi : Ω < Real.pi := by
    dsimp only [Ω]
    exact div_lt_self Real.pi_pos (by linarith)
  refine tendsto_contourArch_zero hα ⟨fun ρ ↦ C * ρ ^ (-β), ?_, ?_⟩
  · have hr : Tendsto (fun ρ : ℝ ↦ ρ ^ (-(β - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hβ)
    have hconst : Tendsto (fun ρ : ℝ ↦ C * ρ ^ (-(β - 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hr
    refine hconst.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [show ρ * (C * ρ ^ (-β)) = C * (ρ * ρ ^ (-β)) by ring]
    congr 1
    rw [← Real.rpow_one_add' hρ.le (by linarith : 1 + -β ≠ 0)]
    congr 1
    ring
  · filter_upwards [eventually_ge_atTop (max R₀ 1)] with ρ hρ θ hθ
    have hρ_ge_R0 : R₀ ≤ ρ := le_trans (le_max_left _ _) hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hρ)
    set z : ℂ := (ρ : ℂ) * Complex.exp (I * (θ : ℂ))
    have hnz : ‖z‖ = ρ := norm_polar_reg hρ_pos.le θ
    have hθ_Ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
      rcases hθ with ⟨h1, h2⟩
      exact ⟨by linarith [hΩ_lt_pi], le_trans h2 hΩ_lt_pi.le⟩
    have harg : z.arg = θ := by
      rw [show z = (ρ : ℂ) * Complex.exp (I * (θ : ℂ)) from rfl, mul_comm I (θ : ℂ),
        Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I hρ_pos hθ_Ioc
    have hle := hbound z (by rwa [hnz]) (by rw [harg]; exact abs_le.mpr hθ)
    rwa [hnz] at hle

end ArchEquivalence

/-! ### Analytic-continuation regularization Eq. `(3.23)` -/

section AnalyticContinuationReg

/-- The analytic-continuation regularization `(3.23)` of the ODE/IM circumference:
`(2 / tan(π / (2α))) * (-s^(2αa + 1) / α * Γ(a + 1) * Γ(-a - 1/(2α)) / Γ(1 - 1/(2α)))`. -/
noncomputable def analyticRegMR (α s : ℝ) (a : ℂ) : ℂ :=
  ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
    (-(s : ℂ) ^ ((2 * α : ℂ) * a + 1) / (α : ℂ) * Complex.Gamma (a + 1) *
      Complex.Gamma (-a - 1 / (2 * α : ℂ)) / Complex.Gamma (1 - 1 / (2 * α : ℂ)))

lemma analyticRegMR_def (α s : ℝ) (a : ℂ) :
    analyticRegMR α s a =
      ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
        (-(s : ℂ) ^ ((2 * α : ℂ) * a + 1) / (α : ℂ) * Complex.Gamma (a + 1) *
          Complex.Gamma (-a - 1 / (2 * α : ℂ)) / Complex.Gamma (1 - 1 / (2 * α : ℂ))) := by
  rfl

private lemma ofReal_cpow_mul_left {x : ℝ} (hx : 0 < x) (p : ℝ) (a : ℂ) :
    ((x ^ p : ℝ) : ℂ) ^ a = (x : ℂ) ^ ((p : ℂ) * a) := by
  rw [Complex.ofReal_cpow hx.le p,
    Complex.cpow_def_of_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx.ne'))),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]
  have hlog : Complex.log (Complex.exp (Complex.log (x : ℂ) * (p : ℂ))) =
      Complex.log (x : ℂ) * (p : ℂ) := by
    refine Complex.log_exp ?_ ?_
    · rw [← Complex.ofReal_log hx.le, ← Complex.ofReal_mul, Complex.ofReal_im]
      linarith [Real.pi_pos]
    · rw [← Complex.ofReal_log hx.le, ← Complex.ofReal_mul, Complex.ofReal_im]
      exact Real.pi_pos.le
  rw [hlog, mul_assoc]

private lemma inv_ofReal_cpow_eq_cpow_neg {u : ℝ} (hu : 0 < u) (a : ℂ) :
    ((u⁻¹ : ℝ) : ℂ) ^ a = (u : ℂ) ^ (-a) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr hu).ne'),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log (inv_pos.mpr hu).le, Real.log_inv, Complex.ofReal_neg,
    Complex.ofReal_log hu.le]
  congr 1
  ring

private lemma betaChart_image {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    (fun u : ℝ ↦ s * u ^ (-(1 / (2 * α)))) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi s := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hpow : 1 < u ^ (-(1 / (2 * α))) := by
      rw [Real.rpow_neg hu.1.le, one_lt_inv₀ (Real.rpow_pos_of_pos hu.1 _)]
      exact Real.rpow_lt_one hu.1.le hu.2 (by positivity)
    simpa only [Set.mem_Ioi, mul_one] using mul_lt_mul_of_pos_left hpow hs
  · intro ht
    have ht_pos : 0 < t := lt_trans hs ht
    refine ⟨(s / t) ^ (2 * α), ⟨Real.rpow_pos_of_pos (div_pos hs ht_pos) _, ?_⟩, ?_⟩
    · exact Real.rpow_lt_one (div_pos hs ht_pos).le ((div_lt_one ht_pos).mpr ht) (by positivity)
    · dsimp only
      rw [← Real.rpow_mul (div_pos hs ht_pos).le,
        show 2 * α * -(1 / (2 * α)) = -1 by field_simp [hα.ne'], Real.rpow_neg_one, inv_div]
      field_simp [hs.ne']

private lemma betaChart_hasDerivWithinAt {α s u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ ↦ s * x ^ (-(1 / (2 * α))))
      (-(s / (2 * α)) * u ^ (-1 - 1 / (2 * α))) (Set.Ioo 0 1) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ s * x ^ (-(1 / (2 * α))))
      (s * (-(1 / (2 * α)) * u ^ (-(1 / (2 * α)) - 1))) u := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id u).rpow_const (Or.inl hu.1.ne')).const_mul s
  refine hd.hasDerivWithinAt.congr_deriv ?_
  rw [show -(1 / (2 * α)) - 1 = -1 - 1 / (2 * α) by ring]
  ring

private lemma betaChart_injOn {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    InjOn (fun u : ℝ ↦ s * u ^ (-(1 / (2 * α)))) (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv h
  have hu0 : 0 < u := hu.1
  have hv0 : 0 < v := hv.1
  have h1 : u ^ (-(1 / (2 * α))) = v ^ (-(1 / (2 * α))) := mul_left_cancel₀ hs.ne' h
  exact (Real.rpow_left_injOn (neg_ne_zero.mpr (by positivity))) hu0.le hv0.le h1

private lemma betaChart_integrand_eq {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (a : ℂ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    |-(s / (2 * α)) * u ^ (-1 - 1 / (2 * α))| •
        (((s * u ^ (-(1 / (2 * α)))) ^ (2 * α) - s ^ (2 * α) : ℝ) : ℂ) ^ a =
      ((s : ℂ) ^ ((2 * α : ℂ) * a + 1) / (2 * α : ℂ)) *
        ((u : ℂ) ^ (-a - 1 / (2 * α : ℂ) - 1) * (1 - (u : ℂ)) ^ ((a + 1) - 1)) := by
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hsα_pos : 0 < s ^ (2 * α) := Real.rpow_pos_of_pos hs _
  have habs : |-(s / (2 * α)) * u ^ (-1 - 1 / (2 * α))| =
      (s / (2 * α)) * u ^ (-1 - 1 / (2 * α)) := by
    rw [abs_mul, abs_neg, abs_of_pos (div_pos hs (by positivity)),
      abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
  have hpot : (s * u ^ (-(1 / (2 * α)))) ^ (2 * α) - s ^ (2 * α) =
      (s ^ (2 * α) * u⁻¹) * (1 - u) := by
    rw [Real.mul_rpow hs.le (Real.rpow_pos_of_pos hu0 _).le, ← Real.rpow_mul hu0.le,
      show -(1 / (2 * α)) * (2 * α) = -1 by field_simp [hα.ne'], Real.rpow_neg_one,
      mul_sub, mul_one, mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
  have hcpow_pot : (((s * u ^ (-(1 / (2 * α)))) ^ (2 * α) - s ^ (2 * α) : ℝ) : ℂ) ^ a =
      (s : ℂ) ^ ((2 * α : ℂ) * a) * (u : ℂ) ^ (-a) * (1 - (u : ℂ)) ^ a := by
    rw [hpot, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (mul_pos hsα_pos (inv_pos.mpr hu0)).le h1u.le,
      Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hsα_pos.le (inv_pos.mpr hu0).le,
      ofReal_cpow_mul_left hs (2 * α) a, inv_ofReal_cpow_eq_cpow_neg hu0 a,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [habs, hcpow_pot, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_cpow hu0.le (-1 - 1 / (2 * α)),
    show ((-1 - 1 / (2 * α) : ℝ) : ℂ) = -1 - 1 / (2 * α : ℂ) by push_cast; rfl,
    show ((2 * α : ℝ) : ℂ) = 2 * (α : ℂ) by push_cast; rfl, add_sub_cancel_right]
  have hs_pow : (s : ℂ) ^ ((2 * α : ℂ) * a + 1) = (s : ℂ) ^ ((2 * α : ℂ) * a) * (s : ℂ) := by
    rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hs.ne'), Complex.cpow_one]
  have hu_pow : (u : ℂ) ^ (-1 - 1 / (2 * α : ℂ)) * (u : ℂ) ^ (-a) =
      (u : ℂ) ^ (-a - 1 / (2 * α : ℂ) - 1) := by
    rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne')]
    congr 1
    ring
  rw [hs_pow, ← hu_pow]
  ring

private lemma re_one_div_two_mul (α : ℝ) : (1 / (2 * (α : ℂ))).re = 1 / (2 * α) := by
  rw [one_div, show 2 * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

/-- On the convergence strip `-1 < Re(a) < -1 / (2α)`, `(t^(2α) - s^(2α))^a` is integrable on
`(s, ∞)`. -/
theorem integrableOn_mShGPotential_cpow {α s : ℝ} (hα : 0 < α) (hs : 0 < s) {a : ℂ}
    (ha1 : -1 < a.re) (ha2 : a.re < -1 / (2 * α)) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ (2 * α) - s ^ (2 * α) : ℝ) : ℂ) ^ a) (Set.Ioi s) := by
  rw [neg_div] at ha2
  have hu_re : 0 < (-a - 1 / (2 * α : ℂ)).re := by
    simp only [sub_re, neg_re, re_one_div_two_mul]
    linarith
  have hv_re : 0 < (a + 1).re := by simp only [add_re, one_re]; linarith
  have hbeta_int : IntegrableOn
      (fun u : ℝ ↦ ((s : ℂ) ^ ((2 * α : ℂ) * a + 1) / (2 * α : ℂ)) *
        ((u : ℂ) ^ (-a - 1 / (2 * α : ℂ) - 1) * (1 - (u : ℂ)) ^ ((a + 1) - 1)))
      (Set.Ioo 0 1) := by
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hu_re hv_re)
    exact (h0.mono_set Set.Ioo_subset_Ioc_self).const_mul _
  rw [← betaChart_image hα hs,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun _ hu ↦ betaChart_hasDerivWithinAt hu) (betaChart_injOn hα hs)]
  exact hbeta_int.congr_fun (fun u hu ↦ (betaChart_integrand_eq hα hs a hu).symm) measurableSet_Ioo

/-- Exact Beta/Gamma evaluation of `∫_{s}^{∞} (t^(2α) - s^(2α))^a dt` on the convergence strip
`-1 < Re(a) < -1 / (2α)` (`main.tex:508–512`). -/
theorem integral_Ioi_mShGPotential_cpow {α s : ℝ} (hα : 0 < α) (hs : 0 < s) {a : ℂ}
    (ha1 : -1 < a.re) (ha2 : a.re < -1 / (2 * α)) :
    ∫ t in Set.Ioi s, ((t ^ (2 * α) - s ^ (2 * α) : ℝ) : ℂ) ^ a =
      (s : ℂ) ^ ((2 * α : ℂ) * a + 1) / (2 * α : ℂ) * Complex.Gamma (a + 1) *
        Complex.Gamma (-a - 1 / (2 * α : ℂ)) / Complex.Gamma (1 - 1 / (2 * α : ℂ)) := by
  rw [neg_div] at ha2
  have hu_re : 0 < (-a - 1 / (2 * α : ℂ)).re := by
    simp only [sub_re, neg_re, re_one_div_two_mul]
    linarith
  have hv_re : 0 < (a + 1).re := by simp only [add_re, one_re]; linarith
  have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hu ↦ betaChart_hasDerivWithinAt hu) (betaChart_injOn hα hs)
    (fun t : ℝ ↦ ((t ^ (2 * α) - s ^ (2 * α) : ℝ) : ℂ) ^ a)
  rw [betaChart_image hα hs,
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ betaChart_integrand_eq hα hs a hu),
    MeasureTheory.integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one] at hch
  have hbeta : (∫ u in (0 : ℝ)..1,
      (u : ℂ) ^ (-a - 1 / (2 * α : ℂ) - 1) * (1 - (u : ℂ)) ^ (a + 1 - 1)) =
      Complex.betaIntegral (-a - 1 / (2 * α : ℂ)) (a + 1) := rfl
  rw [hch, hbeta, Complex.betaIntegral_eq_Gamma_mul_div _ _ hu_re hv_re,
    show (-a - 1 / (2 * α : ℂ)) + (a + 1) = 1 - 1 / (2 * α : ℂ) by ring]
  ring

/-- On the strip `-1 < Re(a) < -1 / (2α)`, `analyticRegMR α s a` equals the prefactor times
the convergent branch-cut integral `-2 * ∫_{s}^{∞} (t^(2α) - s^(2α))^a dt`. -/
theorem analyticRegMR_eq_integral_of_strip {α s : ℝ} (hα : 0 < α) (hs : 0 < s) {a : ℂ}
    (ha1 : -1 < a.re) (ha2 : a.re < -1 / (2 * α)) :
    analyticRegMR α s a =
      ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
        (-2 * ∫ t in Set.Ioi s, ((t ^ (2 * α) - s ^ (2 * α) : ℝ) : ℂ) ^ a) := by
  rw [analyticRegMR_def, integral_Ioi_mShGPotential_cpow hα hs ha1 ha2]
  have hα_ne : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
  field_simp [hα_ne]

/-- `analyticRegMR α s` is complex-differentiable away from the Gamma poles `a + 1 = -m` and
`-a - 1 / (2α) = -m`. -/
theorem differentiableAt_analyticRegMR {α s : ℝ} (hs : 0 < s) {a : ℂ}
    (ha1 : ∀ m : ℕ, a + 1 ≠ -(m : ℂ))
    (ha2 : ∀ m : ℕ, -a - 1 / (2 * α : ℂ) ≠ -(m : ℂ)) :
    DifferentiableAt ℂ (analyticRegMR α s) a := by
  have hs_ne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (s : ℂ) ^ ((2 * α : ℂ) * z + 1)) a :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hs_ne)
  have hg1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) a :=
    (Complex.differentiableAt_Gamma (a + 1) ha1).comp a (by fun_prop)
  have hg2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (-z - 1 / (2 * α : ℂ))) a :=
    (Complex.differentiableAt_Gamma (-a - 1 / (2 * α : ℂ)) ha2).comp a (by fun_prop)
  have heq : analyticRegMR α s = fun z : ℂ ↦
      ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
        (-(s : ℂ) ^ ((2 * α : ℂ) * z + 1) / (α : ℂ) * Complex.Gamma (z + 1) *
          Complex.Gamma (-z - 1 / (2 * α : ℂ)) / Complex.Gamma (1 - 1 / (2 * α : ℂ))) := by
    ext z; rfl
  rw [heq]
  exact ((((hpow.neg.div_const (α : ℂ)).mul hg1).mul hg2).div_const _).const_mul _

/-- For `α > 1` and `s > 0`, `analyticRegMR α s` is holomorphic at `a = 1 / 2`. -/
theorem differentiableAt_analyticRegMR_one_half {α s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    DifferentiableAt ℂ (analyticRegMR α s) (1 / 2) := by
  have h12 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  refine differentiableAt_analyticRegMR hs (fun m h ↦ ?_) (fun m h ↦ ?_)
  · have hre := congrArg Complex.re h
    simp only [add_re, h12, one_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hre := congrArg Complex.re h
    have hx_pos : 0 < 1 / (2 * α) := by positivity
    have hx_lt : 1 / (2 * α) < 1 / 2 := by gcongr; linarith
    simp only [sub_re, neg_re, h12, re_one_div_two_mul, natCast_re] at hre
    rcases m with _ | m
    · simp only [Nat.cast_zero, neg_zero] at hre; linarith
    · have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      linarith

/-- Analytic continuation of Eq. `(3.23)` to `a = 1 / 2` reproduces `odeImVolume α s`. -/
theorem analyticRegMR_one_half {α s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    analyticRegMR α s (1 / 2) = (odeImVolume α s : ℂ) := by
  set x : ℝ := 1 / (2 * α)
  have hx0 : 0 < x := by positivity
  have hx_lt : x < 1 / 2 := by simp only [x]; gcongr; linarith
  have hrefl1 := Real.Gamma_mul_Gamma_one_sub (1 / 2 - x)
  have hrefl2 := Real.Gamma_mul_Gamma_one_sub x
  rw [show Real.pi * (1 / 2 - x) = Real.pi / 2 - Real.pi * x by ring, Real.sin_pi_div_two_sub,
    show 1 - (1 / 2 - x) = 1 / 2 + x by ring] at hrefl1
  have hg1 : Real.Gamma (1 / 2 + x) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg3 : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx0).ne'
  have hg4 : Real.Gamma (3 / 2 + x) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hcos_pos : Real.cos (Real.pi * x) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  have hsin_pos : Real.sin (Real.pi * x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])).ne'
  have hG1 : Real.Gamma (1 / 2 - x) =
      Real.pi / (Real.cos (Real.pi * x) * Real.Gamma (1 / 2 + x)) :=
    eq_div_of_mul_eq (mul_ne_zero hcos_pos hg1) (by
      calc Real.Gamma (1 / 2 - x) * (Real.cos (Real.pi * x) * Real.Gamma (1 / 2 + x))
          = (Real.Gamma (1 / 2 - x) * Real.Gamma (1 / 2 + x)) * Real.cos (Real.pi * x) := by ring
        _ = (Real.pi / Real.cos (Real.pi * x)) * Real.cos (Real.pi * x) := by rw [hrefl1]
        _ = Real.pi := div_mul_cancel₀ _ hcos_pos)
  have hG2 : Real.Gamma (1 - x) = Real.pi / (Real.sin (Real.pi * x) * Real.Gamma x) :=
    eq_div_of_mul_eq (mul_ne_zero hsin_pos hg3) (by
      calc Real.Gamma (1 - x) * (Real.sin (Real.pi * x) * Real.Gamma x)
          = (Real.Gamma x * Real.Gamma (1 - x)) * Real.sin (Real.pi * x) := by ring
        _ = (Real.pi / Real.sin (Real.pi * x)) * Real.sin (Real.pi * x) := by rw [hrefl2]
        _ = Real.pi := div_mul_cancel₀ _ hsin_pos)
  have hadd_neg : Real.Gamma (1 / 2 - x) = Real.Gamma (-1 / 2 - x) * (-1 / 2 - x) := by
    rw [show (1 / 2 : ℝ) - x = (-1 / 2 - x) + 1 by ring, Real.Gamma_add_one (by linarith), mul_comm]
  have hadd1 : Real.Gamma (1 + x) = x * Real.Gamma x := by
    rw [add_comm, Real.Gamma_add_one hx0.ne']
  have hadd2 : Real.Gamma (3 / 2 + x) = (1 / 2 + x) * Real.Gamma (1 / 2 + x) := by
    rw [show (3 / 2 : ℝ) + x = (1 / 2 + x) + 1 by ring, Real.Gamma_add_one (by positivity)]
  have hadd3 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hreal : (2 / Real.tan (Real.pi / (2 * α))) *
      (-(s ^ (α + 1)) / α * Real.Gamma (3 / 2) * Real.Gamma (-1 / 2 - x) / Real.Gamma (1 - x)) =
      odeImVolume α s := by
    have hG_neg : Real.Gamma (-1 / 2 - x) = Real.Gamma (1 / 2 - x) / (-1 / 2 - x) :=
      eq_div_of_mul_eq (by linarith) hadd_neg.symm
    have hαx : -1 / 2 - x = -(α + 1) / (2 * α) := by
      simp only [x]; field_simp [show α ≠ 0 by linarith]; ring
    have hαx2 : 1 / 2 + x = (α + 1) * x := by
      simp only [x]; field_simp [show α ≠ 0 by linarith]
    rw [odeImVolume_def, hG_neg, hG1, hG2, hadd3, Real.Gamma_one_half_eq, hadd1, hadd2, hαx, hαx2,
      Real.tan_eq_sin_div_cos, show Real.pi / (2 * α) = Real.pi * x by simp only [x]; ring]
    field_simp [show α ≠ 0 by linarith, show α + 1 ≠ 0 by linarith, hx0.ne', hcos_pos, hsin_pos,
      hg1, hg3, hg4, Real.pi_pos.ne']
  rw [analyticRegMR_def, show (2 * (α : ℂ)) * (1 / 2 : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by
      push_cast; ring,
    ← Complex.ofReal_cpow hs.le (α + 1),
    show (1 / 2 : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    show -(1 / 2 : ℂ) - 1 / (2 * (α : ℂ)) = ((-1 / 2 - x : ℝ) : ℂ) by
      simp only [x]; push_cast; ring,
    show (1 : ℂ) - 1 / (2 * (α : ℂ)) = ((1 - x : ℝ) : ℂ) by
      simp only [x]; push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat] using
    congrArg (fun r : ℝ ↦ (r : ℂ)) hreal

end AnalyticContinuationReg

end Papers.arxiv_2212_13957
