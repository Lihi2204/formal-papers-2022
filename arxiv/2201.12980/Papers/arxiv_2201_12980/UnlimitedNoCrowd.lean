module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahnuma Islam and Akif Ibraguimov
   (Akif Ibragimov), "Einstein's Brownian motion model for chemotactic system and traveling band",
   arXiv:2201.12980, https://arxiv.org/abs/2201.12980. Original paper copyright (c) 2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12980.Operators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Traveling-Band Solutions Without Crowd Effect for Unlimited Substrates

Formalizes the explicit traveling-band solution family, uniqueness classification under asymptotic
boundary conditions, and normalized unimodal peak analysis from Subsection 4.1
(`\label{unlimited_alpha=0}`) of Rahnuma Islam and Akif Ibraguimov, *Einstein's Brownian motion
model for chemotactic system and traveling band* (`arXiv:2201.12980`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12980.Chemotaxis`:

- **Chemotaxis-to-motility ratio**:
  - `chemotaxisRatio`, `chemotaxisRatio_def`,
    `chemotaxisRatio_apply`.
- **General unlimited-substrate no-crowd traveling-band family**:
  - `unlimitedNoCrowdV`, `unlimitedNoCrowdV_def`,
    `unlimitedNoCrowdV_apply`.
  - `unlimitedNoCrowdU`, `unlimitedNoCrowdU_def`,
    `unlimitedNoCrowdU_apply`.
  - Positivity and smoothness: `unlimitedNoCrowdV_pos`,
    `unlimitedNoCrowdU_pos`, `contDiff_unlimitedNoCrowdV`,
    `contDiff_unlimitedNoCrowdU`.
  - Classical PDE solution and asymptotic behavior: `unlimitedNoCrowd_isClassical`,
    `unlimitedNoCrowd_tendsto_u_atTop`, `unlimitedNoCrowd_tendsto_u_atBot`,
    `unlimitedNoCrowd_tendsto_deriv_u_atTop`,
    `unlimitedNoCrowd_tendsto_v_atTop`, `unlimitedNoCrowd_tendsto_v_atBot`.
  - Classification of positive $C^2$ traveling-wave solutions:
    `eq_unlimitedNoCrowd_of_isClassical`.
- **Normalized traveling-band profile and peak analysis**:
  - `prop1C1`, `prop1C1_def`, `prop1C1_apply`,
    `prop1V`, `prop1V_def`, `prop1V_apply`,
    `prop1U`, `prop1U_def`, `prop1U_apply`.
  - Correspondence and translation invariance: `prop1V_eq_unlimitedNoCrowdV`,
    `prop1U_eq_unlimitedNoCrowdU`, `unlimitedNoCrowdV_eq_prop1V_shift`,
    `prop1_isClassical`.
  - Regularity, derivative, peak, and monotonicity properties:
    `prop1V_pos`, `prop1U_pos`, `contDiff_prop1V`,
    `contDiff_prop1U`, `deriv_prop1U_eq`,
    `prop1PeakPoint`, `prop1PeakPoint_def`, `prop1PeakPoint_apply`,
    `prop1UMax`, `prop1UMax_def`, `prop1UMax_apply`,
    `prop1U_at_peak`, `isMaxOn_prop1U_peak`,
    `prop1U_lt_at_peak_of_ne`, `not_monotone_prop1U`,
    `strictMono_prop1V`, `prop1V_tendsto_atBot`,
    `prop1V_tendsto_atTop`.

## Source correspondence

- `chemotaxis.tex` (Subsection 4.1 `\label{unlimited_alpha=0}`,
  lines 291–405):
  - Eq. `\label{mu_res}`: `chemotaxisRatio`.
  - Eqs. `\label{soln s_sys}` and `\label{soln b_sys_old}`: `unlimitedNoCrowdV`,
    `unlimitedNoCrowdU`.
  - Theorem `\label{unlimited-food}` and boundary conditions `\label{bd_cond}`:
    `unlimitedNoCrowd_isClassical`, `unlimitedNoCrowd_tendsto_u_atTop`,
    `unlimitedNoCrowd_tendsto_u_atBot`, `unlimitedNoCrowd_tendsto_deriv_u_atTop`,
    `unlimitedNoCrowd_tendsto_v_atTop`, `unlimitedNoCrowd_tendsto_v_atBot`,
    `eq_unlimitedNoCrowd_of_isClassical`.
  - Normalized profile and unimodal peak analysis (lines 370–404, `\label{cor_s_sys_mod1}`,
    `\label{cor_b_sys_mod1}`): `prop1C1`, `prop1V`, `prop1U`, `prop1V_eq_unlimitedNoCrowdV`,
    `prop1U_eq_unlimitedNoCrowdU`, `unlimitedNoCrowdV_eq_prop1V_shift`, `prop1_isClassical`,
    `deriv_prop1U_eq`, `prop1PeakPoint`, `prop1UMax`, `prop1U_at_peak`, `isMaxOn_prop1U_peak`,
    `prop1U_lt_at_peak_of_ne`, `not_monotone_prop1U`, `strictMono_prop1V`,
    `prop1V_tendsto_atBot`, `prop1V_tendsto_atTop`.
-/

@[expose] public section

namespace Papers.arxiv_2201_12980.Chemotaxis

open Filter
open scoped Topology

/-! ### 1. Chemotaxis Ratio and Unlimited-Substrate Solution Family -/

/-- Dimensionless chemotaxis-to-motility ratio $d = \frac{2\beta}{\mu}$ built from the
chemotactic factor $\beta$ and organism motility coefficient $\mu$. Totalized to `0` when
$\mu = 0$. -/
noncomputable def chemotaxisRatio (β μ : ℝ) : ℝ :=
  2 * β / μ

/-- Definitional unfolding of `Chemotaxis.chemotaxisRatio`. -/
theorem chemotaxisRatio_def (β μ : ℝ) : chemotaxisRatio β μ = 2 * β / μ :=
  rfl

/-- Evaluation formula for `Chemotaxis.chemotaxisRatio`. -/
@[simp, grind =]
theorem chemotaxisRatio_apply (β μ : ℝ) : chemotaxisRatio β μ = 2 * β / μ :=
  rfl

/-- Traveling-band substrate concentration profile $v(\zeta)$ for the unlimited-substrate
no-crowd chemotaxis system:
$\left[\frac{1}{2} C_1 k c^{-2} \tau^{-1} \mu (d - 1) e^{-\frac{2\tau c}{\mu}\zeta} +
v_\infty^{-d + 1}\right]^{-\frac{1}{d - 1}}$ with $d = \frac{2\beta}{\mu}$. -/
noncomputable def unlimitedNoCrowdV (τ β μ k c C₁ vInf ζ : ℝ) : ℝ :=
  ((1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (chemotaxisRatio β μ - 1) *
      Real.exp (-(2 * τ * c / μ) * ζ) +
    vInf ^ (-(chemotaxisRatio β μ) + 1)) ^ (-(1 / (chemotaxisRatio β μ - 1)))

/-- Definitional unfolding of `Chemotaxis.unlimitedNoCrowdV`. -/
theorem unlimitedNoCrowdV_def (τ β μ k c C₁ vInf ζ : ℝ) :
    unlimitedNoCrowdV τ β μ k c C₁ vInf ζ =
      ((1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (chemotaxisRatio β μ - 1) *
          Real.exp (-(2 * τ * c / μ) * ζ) +
        vInf ^ (-(chemotaxisRatio β μ) + 1)) ^ (-(1 / (chemotaxisRatio β μ - 1))) :=
  rfl

/-- Evaluation formula for `Chemotaxis.unlimitedNoCrowdV`. -/
@[simp, grind =]
theorem unlimitedNoCrowdV_apply (τ β μ k c C₁ vInf ζ : ℝ) :
    unlimitedNoCrowdV τ β μ k c C₁ vInf ζ =
      ((1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (chemotaxisRatio β μ - 1) *
          Real.exp (-(2 * τ * c / μ) * ζ) +
        vInf ^ (-(chemotaxisRatio β μ) + 1)) ^ (-(1 / (chemotaxisRatio β μ - 1))) :=
  rfl

/-- Traveling-band organism density profile $u(\zeta)$ for the unlimited-substrate no-crowd
chemotaxis system: $C_1 v(\zeta)^{\frac{2\beta}{\mu}} e^{-\frac{2\tau c}{\mu}\zeta}$. -/
noncomputable def unlimitedNoCrowdU (τ β μ k c C₁ vInf ζ : ℝ) : ℝ :=
  C₁ * (unlimitedNoCrowdV τ β μ k c C₁ vInf ζ) ^ (chemotaxisRatio β μ) *
    Real.exp (-(2 * τ * c / μ) * ζ)

/-- Definitional unfolding of `Chemotaxis.unlimitedNoCrowdU`. -/
theorem unlimitedNoCrowdU_def (τ β μ k c C₁ vInf ζ : ℝ) :
    unlimitedNoCrowdU τ β μ k c C₁ vInf ζ =
      C₁ * (unlimitedNoCrowdV τ β μ k c C₁ vInf ζ) ^ (chemotaxisRatio β μ) *
        Real.exp (-(2 * τ * c / μ) * ζ) :=
  rfl

/-- Evaluation formula for `Chemotaxis.unlimitedNoCrowdU`. -/
@[simp, grind =]
theorem unlimitedNoCrowdU_apply (τ β μ k c C₁ vInf ζ : ℝ) :
    unlimitedNoCrowdU τ β μ k c C₁ vInf ζ =
      C₁ * (unlimitedNoCrowdV τ β μ k c C₁ vInf ζ) ^ (chemotaxisRatio β μ) *
        Real.exp (-(2 * τ * c / μ) * ζ) :=
  rfl

private lemma unlimitedNoCrowd_base_pos {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    0 < (1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (chemotaxisRatio β μ - 1) *
        Real.exp (-(2 * τ * c / μ) * ζ) +
      vInf ^ (-(chemotaxisRatio β μ) + 1) := by
  have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
  have h1 : 0 < (1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (chemotaxisRatio β μ - 1) *
      Real.exp (-(2 * τ * c / μ) * ζ) := by
    positivity
  have h2 : 0 < vInf ^ (-(chemotaxisRatio β μ) + 1) := Real.rpow_pos_of_pos hvInf _
  exact add_pos h1 h2

/-- Strict positivity of the traveling-band substrate profile `Chemotaxis.unlimitedNoCrowdV`
under positive system parameters and $d = \frac{2\beta}{\mu} > 1$. -/
theorem unlimitedNoCrowdV_pos {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    0 < unlimitedNoCrowdV τ β μ k c C₁ vInf ζ := by
  rw [unlimitedNoCrowdV_def]
  exact Real.rpow_pos_of_pos (unlimitedNoCrowd_base_pos hτ hμ hk hc hC₁ hvInf hd ζ) _

/-- Strict positivity of the traveling-band organism density `Chemotaxis.unlimitedNoCrowdU`
under positive system parameters and $d = \frac{2\beta}{\mu} > 1$. -/
theorem unlimitedNoCrowdU_pos {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    0 < unlimitedNoCrowdU τ β μ k c C₁ vInf ζ := by
  rw [unlimitedNoCrowdU_def]
  have hv := unlimitedNoCrowdV_pos hτ hμ hk hc hC₁ hvInf hd ζ
  positivity

private lemma contDiff_unlimitedNoCrowd_base (τ β μ k c C₁ vInf : ℝ) :
    ContDiff ℝ ⊤ (fun ζ ↦
      (1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (chemotaxisRatio β μ - 1) *
          Real.exp (-(2 * τ * c / μ) * ζ) +
        vInf ^ (-(chemotaxisRatio β μ) + 1)) := by
  have hexp : ContDiff ℝ ⊤ (fun ζ ↦ Real.exp (-(2 * τ * c / μ) * ζ)) :=
    (contDiff_const.mul contDiff_id).exp
  exact (contDiff_const.mul hexp).add contDiff_const

/-- Infinite differentiability ($C^\infty$) of `Chemotaxis.unlimitedNoCrowdV` under positive
system parameters and $d = \frac{2\beta}{\mu} > 1$. -/
theorem contDiff_unlimitedNoCrowdV {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) :
    ContDiff ℝ ⊤ (unlimitedNoCrowdV τ β μ k c C₁ vInf) := by
  have hfun : unlimitedNoCrowdV τ β μ k c C₁ vInf = fun ζ ↦
      ((1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (chemotaxisRatio β μ - 1) *
          Real.exp (-(2 * τ * c / μ) * ζ) +
        vInf ^ (-(chemotaxisRatio β μ) + 1)) ^ (-(1 / (chemotaxisRatio β μ - 1))) := by
    ext ζ
    exact unlimitedNoCrowdV_def τ β μ k c C₁ vInf ζ
  rw [hfun]
  exact (contDiff_unlimitedNoCrowd_base τ β μ k c C₁ vInf).rpow_const_of_ne
    fun ζ ↦ (unlimitedNoCrowd_base_pos hτ hμ hk hc hC₁ hvInf hd ζ).ne'

/-- Infinite differentiability ($C^\infty$) of `Chemotaxis.unlimitedNoCrowdU` under positive
system parameters and $d = \frac{2\beta}{\mu} > 1$. -/
theorem contDiff_unlimitedNoCrowdU {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) :
    ContDiff ℝ ⊤ (unlimitedNoCrowdU τ β μ k c C₁ vInf) := by
  have hfun : unlimitedNoCrowdU τ β μ k c C₁ vInf = fun ζ ↦
      C₁ * (unlimitedNoCrowdV τ β μ k c C₁ vInf ζ) ^ (chemotaxisRatio β μ) *
        Real.exp (-(2 * τ * c / μ) * ζ) := by
    ext ζ
    exact unlimitedNoCrowdU_def τ β μ k c C₁ vInf ζ
  rw [hfun]
  have hv_cd := contDiff_unlimitedNoCrowdV hτ hμ hk hc hC₁ hvInf hd
  have hv_pow : ContDiff ℝ ⊤ (fun ζ ↦
      (unlimitedNoCrowdV τ β μ k c C₁ vInf ζ) ^ (chemotaxisRatio β μ)) :=
    hv_cd.rpow_const_of_ne fun ζ ↦
      (unlimitedNoCrowdV_pos hτ hμ hk hc hC₁ hvInf hd ζ).ne'
  have hexp : ContDiff ℝ ⊤ (fun ζ ↦ Real.exp (-(2 * τ * c / μ) * ζ)) :=
    (contDiff_const.mul contDiff_id).exp
  exact (contDiff_const.mul hv_pow).mul hexp

private lemma hasDerivAt_unlimitedNoCrowdV {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    HasDerivAt (unlimitedNoCrowdV τ β μ k c C₁ vInf)
      ((k / c) * unlimitedNoCrowdU τ β μ k c C₁ vInf ζ) ζ := by
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  set A := (1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (d - 1)
  set B := vInf ^ (-d + 1)
  set W : ℝ → ℝ := fun z ↦ A * Real.exp (-κ * z) + B
  have hW_pos : 0 < W ζ := unlimitedNoCrowd_base_pos hτ hμ hk hc hC₁ hvInf hd ζ
  have hexp : HasDerivAt (fun z ↦ Real.exp (-κ * z)) (Real.exp (-κ * ζ) * (-κ)) ζ := by
    have hlin : HasDerivAt (fun z ↦ -κ * z) (-κ) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (-κ)
    exact hlin.exp
  have hW : HasDerivAt W (A * (Real.exp (-κ * ζ) * (-κ))) ζ :=
    (hexp.const_mul A).add_const B
  have hpow := hW.rpow_const (p := -(1 / (d - 1))) (Or.inl hW_pos.ne')
  have hd_sub : d - 1 ≠ 0 := (sub_pos.mpr hd).ne'
  have hfun : (fun z ↦ W z ^ (-(1 / (d - 1)))) = unlimitedNoCrowdV τ β μ k c C₁ vInf := by
    ext z
    exact (unlimitedNoCrowdV_def τ β μ k c C₁ vInf z).symm
  rw [hfun] at hpow
  have hexp_eq : -(1 / (d - 1)) - 1 = -(1 / (d - 1)) * d := by
    field_simp
    ring
  have hV_pow : W ζ ^ (-(1 / (d - 1)) - 1) =
      (unlimitedNoCrowdV τ β μ k c C₁ vInf ζ) ^ d := by
    rw [hexp_eq, Real.rpow_mul hW_pos.le, ← unlimitedNoCrowdV_def]
  have hval : A * (Real.exp (-κ * ζ) * (-κ)) * -(1 / (d - 1)) * W ζ ^ (-(1 / (d - 1)) - 1) =
      (k / c) * unlimitedNoCrowdU τ β μ k c C₁ vInf ζ := by
    rw [hV_pow, unlimitedNoCrowdU_def]
    have hc2 : c ^ (-2 : ℤ) = (c ^ 2)⁻¹ := by norm_num
    dsimp only [A, κ]
    rw [hc2]
    field_simp [hτ.ne', hμ.ne', hc.ne', hd_sub]
    ring
  rwa [hval] at hpow

private lemma deriv_unlimitedNoCrowdV_eq {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    deriv (unlimitedNoCrowdV τ β μ k c C₁ vInf) ζ =
      (k / c) * unlimitedNoCrowdU τ β μ k c C₁ vInf ζ :=
  (hasDerivAt_unlimitedNoCrowdV hτ hμ hk hc hC₁ hvInf hd ζ).deriv

private lemma unlimitedNoCrowd_first_integral {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    τ * c * unlimitedNoCrowdU τ β μ k c C₁ vInf ζ -
        β * (unlimitedNoCrowdU τ β μ k c C₁ vInf ζ *
          (unlimitedNoCrowdV τ β μ k c C₁ vInf ζ)⁻¹ *
          deriv (unlimitedNoCrowdV τ β μ k c C₁ vInf) ζ) +
        (μ / 2) * deriv (unlimitedNoCrowdU τ β μ k c C₁ vInf) ζ = 0 := by
  set u := unlimitedNoCrowdU τ β μ k c C₁ vInf
  set v := unlimitedNoCrowdV τ β μ k c C₁ vInf
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  have hv_pos : 0 < v ζ := unlimitedNoCrowdV_pos hτ hμ hk hc hC₁ hvInf hd ζ
  have hv_deriv : HasDerivAt v (deriv v ζ) ζ :=
    ((contDiff_unlimitedNoCrowdV hτ hμ hk hc hC₁ hvInf hd).differentiable
      (by norm_num) ζ).hasDerivAt
  have hv_pow := hv_deriv.rpow_const (p := d) (Or.inl hv_pos.ne')
  have hexp : HasDerivAt (fun z ↦ Real.exp (-κ * z)) (Real.exp (-κ * ζ) * (-κ)) ζ := by
    have hlin : HasDerivAt (fun z ↦ -κ * z) (-κ) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (-κ)
    exact hlin.exp
  have hu_deriv := (hv_pow.const_mul C₁).mul hexp
  have hfun : ((fun y ↦ C₁ * v y ^ d) * fun z ↦ Real.exp (-κ * z)) = u := by
    ext z
    exact (unlimitedNoCrowdU_def τ β μ k c C₁ vInf z).symm
  rw [hfun] at hu_deriv
  have hu'_eq := hu_deriv.deriv
  have hpow_sub : v ζ ^ (d - 1) = v ζ ^ d * (v ζ)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hv_pos, Real.rpow_neg_one]
  rw [hu'_eq, hpow_sub]
  have hu_def : u ζ = C₁ * v ζ ^ d * Real.exp (-κ * ζ) :=
    unlimitedNoCrowdU_def τ β μ k c C₁ vInf ζ
  rw [hu_def]
  dsimp only [d, κ]
  rw [chemotaxisRatio_def]
  field_simp [hμ.ne', hv_pos.ne']
  ring

/-- Traveling waves generated by `Chemotaxis.unlimitedNoCrowdU` and `Chemotaxis.unlimitedNoCrowdV`
yield a classical solution of the unlimited-substrate no-crowd chemotaxis PDE system when all
parameters are positive and $d = \frac{2\beta}{\mu} > 1$. -/
theorem unlimitedNoCrowd_isClassical {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) :
    IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave (unlimitedNoCrowdU τ β μ k c C₁ vInf) c)
      (travelingWave (unlimitedNoCrowdV τ β μ k c C₁ vInf) c) := by
  set u := unlimitedNoCrowdU τ β μ k c C₁ vInf
  set v := unlimitedNoCrowdV τ β μ k c C₁ vInf
  have hu_cd : ContDiff ℝ 2 u :=
    (contDiff_unlimitedNoCrowdU hτ hμ hk hc hC₁ hvInf hd).of_le (by norm_num)
  have hv_cd : ContDiff ℝ 2 v :=
    (contDiff_unlimitedNoCrowdV hτ hμ hk hc hC₁ hvInf hd).of_le (by norm_num)
  have hu_pos : ∀ ζ, 0 < u ζ := unlimitedNoCrowdU_pos hτ hμ hk hc hC₁ hvInf hd
  have hv_pos : ∀ ζ, 0 < v ζ := unlimitedNoCrowdV_pos hτ hμ hk hc hC₁ hvInf hd
  rw [isClassicalUnlimitedNoCrowd_travelingWave_iff hc hu_cd hv_cd hu_pos hv_pos]
  refine ⟨fun ζ ↦ ?_, fun ζ ↦ ?_⟩
  · have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by norm_num)
    have hv_diff : Differentiable ℝ v := hv_cd.differentiable (by norm_num)
    have hu'_diff : Differentiable ℝ (deriv u) := hu_cd.differentiable_deriv_two
    have hv'_diff : Differentiable ℝ (deriv v) := hv_cd.differentiable_deriv_two
    have hflux_diff : Differentiable ℝ (fun z ↦ u z * (v z)⁻¹ * deriv v z) :=
      (hu_diff.mul (hv_diff.inv fun z ↦ (hv_pos z).ne')).mul hv'_diff
    let F : ℝ → ℝ := fun z ↦
      τ * c * u z - β * (u z * (v z)⁻¹ * deriv v z) + (μ / 2) * deriv u z
    have hF_zero : F = fun _ ↦ (0 : ℝ) := by
      ext z
      exact unlimitedNoCrowd_first_integral hτ hμ hk hc hC₁ hvInf hd z
    have h1 : HasDerivAt (fun z ↦ τ * c * u z) (τ * c * deriv u ζ) ζ :=
      (hu_diff ζ).hasDerivAt.const_mul (τ * c)
    have h2 : HasDerivAt (fun z ↦ β * (u z * (v z)⁻¹ * deriv v z))
        (β * deriv (fun z ↦ u z * (v z)⁻¹ * deriv v z) ζ) ζ :=
      (hflux_diff ζ).hasDerivAt.const_mul β
    have h3 : HasDerivAt (fun z ↦ (μ / 2) * deriv u z) ((μ / 2) * deriv (deriv u) ζ) ζ :=
      (hu'_diff ζ).hasDerivAt.const_mul (μ / 2)
    have hF_deriv : HasDerivAt F
        (τ * c * deriv u ζ - β * deriv (fun z ↦ u z * (v z)⁻¹ * deriv v z) ζ +
          (μ / 2) * deriv (deriv u) ζ) ζ :=
      (h1.sub h2).add h3
    have hderiv_val := hF_deriv.deriv
    rw [hF_zero, deriv_const] at hderiv_val
    exact hderiv_val.symm
  · rw [deriv_unlimitedNoCrowdV_eq hτ hμ hk hc hC₁ hvInf hd ζ]
    field_simp [hc.ne']
    ring

/-! ### 2. Asymptotic Limits and Classification Theorem -/

private lemma tendsto_exp_neg_mul_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun ζ ↦ Real.exp (-κ * ζ)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))

private lemma tendsto_unlimitedNoCrowd_base_atTop (A B : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun ζ ↦ A * Real.exp (-κ * ζ) + B) atTop (𝓝 B) := by
  simpa using ((tendsto_const_nhds (x := A)).mul (tendsto_exp_neg_mul_atTop hκ)).add
    tendsto_const_nhds

private lemma tendsto_unlimitedNoCrowd_base_atBot {A : ℝ} (hA : 0 < A) (B : ℝ)
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun ζ ↦ A * Real.exp (-κ * ζ) + B) atBot atTop :=
  ((Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr hκ))).const_mul_atTop hA).atTop_add
    tendsto_const_nhds

/-- Asymptotic limit of the substrate profile: $\lim_{\zeta \to +\infty} v(\zeta) = v_\infty$. -/
theorem unlimitedNoCrowd_tendsto_v_atTop {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    Tendsto (unlimitedNoCrowdV τ β μ k c C₁ vInf) atTop (𝓝 vInf) := by
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  set A := (1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (d - 1)
  set B := vInf ^ (-d + 1)
  have hB : 0 < B := Real.rpow_pos_of_pos hvInf _
  have hrpow : Tendsto (fun ζ ↦ (A * Real.exp (-κ * ζ) + B) ^ (-(1 / (d - 1)))) atTop
      (𝓝 (B ^ (-(1 / (d - 1))))) :=
    (tendsto_unlimitedNoCrowd_base_atTop A B (by positivity)).rpow_const (Or.inl hB.ne')
  have hd_sub : d - 1 ≠ 0 := (sub_pos.mpr hd).ne'
  have hBlim : B ^ (-(1 / (d - 1))) = vInf := by
    dsimp only [B]
    rw [← Real.rpow_mul hvInf.le]
    have hexp : (-d + 1) * -(1 / (d - 1)) = 1 := by
      field_simp [hd_sub]
      ring
    rw [hexp, Real.rpow_one]
  rw [hBlim] at hrpow
  have hfun : unlimitedNoCrowdV τ β μ k c C₁ vInf =
      fun ζ ↦ (A * Real.exp (-κ * ζ) + B) ^ (-(1 / (d - 1))) := by
    ext ζ
    exact unlimitedNoCrowdV_def τ β μ k c C₁ vInf ζ
  rwa [hfun]

/-- Asymptotic limit of the organism density at $+\infty$:
$\lim_{\zeta \to +\infty} u(\zeta) = 0$. -/
theorem unlimitedNoCrowd_tendsto_u_atTop {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    Tendsto (unlimitedNoCrowdU τ β μ k c C₁ vInf) atTop (𝓝 0) := by
  have hv := unlimitedNoCrowd_tendsto_v_atTop (k := k) (C₁ := C₁) hτ hμ hc hvInf hd
  have hκ : 0 < 2 * τ * c / μ := by positivity
  have hv_pow : Tendsto (fun ζ ↦
      (unlimitedNoCrowdV τ β μ k c C₁ vInf ζ) ^ (chemotaxisRatio β μ)) atTop
      (𝓝 (vInf ^ (chemotaxisRatio β μ))) :=
    hv.rpow_const (Or.inl hvInf.ne')
  have hlim := ((tendsto_const_nhds (x := C₁)).mul hv_pow).mul (tendsto_exp_neg_mul_atTop hκ)
  have hfun : unlimitedNoCrowdU τ β μ k c C₁ vInf = fun ζ ↦
      C₁ * (unlimitedNoCrowdV τ β μ k c C₁ vInf ζ) ^ (chemotaxisRatio β μ) *
        Real.exp (-(2 * τ * c / μ) * ζ) := by
    ext ζ
    exact unlimitedNoCrowdU_def τ β μ k c C₁ vInf ζ
  rw [hfun]
  simpa using hlim

/-- Asymptotic limit of the organism density derivative at $+\infty$:
$\lim_{\zeta \to +\infty} u'(\zeta) = 0$. -/
theorem unlimitedNoCrowd_tendsto_deriv_u_atTop {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) :
    Tendsto (deriv (unlimitedNoCrowdU τ β μ k c C₁ vInf)) atTop (𝓝 0) := by
  set u := unlimitedNoCrowdU τ β μ k c C₁ vInf
  set v := unlimitedNoCrowdV τ β μ k c C₁ vInf
  have hderiv_eq : deriv u = fun ζ ↦
      (2 / μ) * (β * (u ζ * (v ζ)⁻¹ * ((k / c) * u ζ)) - τ * c * u ζ) := by
    ext ζ
    have hfi := unlimitedNoCrowd_first_integral hτ hμ hk hc hC₁ hvInf hd ζ
    rw [deriv_unlimitedNoCrowdV_eq hτ hμ hk hc hC₁ hvInf hd ζ] at hfi
    have hsub : (μ / 2) * deriv u ζ =
        β * (u ζ * (v ζ)⁻¹ * ((k / c) * u ζ)) - τ * c * u ζ := by linarith
    calc
      deriv u ζ = (2 / μ) * ((μ / 2) * deriv u ζ) := by
        field_simp [hμ.ne']
      _ = (2 / μ) * (β * (u ζ * (v ζ)⁻¹ * ((k / c) * u ζ)) - τ * c * u ζ) := by
        rw [hsub]
  rw [hderiv_eq]
  have hu := unlimitedNoCrowd_tendsto_u_atTop (k := k) (C₁ := C₁) hτ hμ hc hvInf hd
  have hv := unlimitedNoCrowd_tendsto_v_atTop (k := k) (C₁ := C₁) hτ hμ hc hvInf hd
  have hflux : Tendsto (fun ζ ↦ u ζ * (v ζ)⁻¹ * ((k / c) * u ζ)) atTop (𝓝 0) := by
    have h := (hu.mul (hv.inv₀ hvInf.ne')).mul ((tendsto_const_nhds (x := k / c)).mul hu)
    simpa [u, v] using h
  have hlim := (tendsto_const_nhds (x := 2 / μ)).mul
    (((tendsto_const_nhds (x := β)).mul hflux).sub ((tendsto_const_nhds (x := τ * c)).mul hu))
  simpa [u, v] using hlim

/-- Asymptotic limit of the substrate profile at $-\infty$:
$\lim_{\zeta \to -\infty} v(\zeta) = 0$. -/
theorem unlimitedNoCrowd_tendsto_v_atBot {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hd : 1 < chemotaxisRatio β μ) :
    Tendsto (unlimitedNoCrowdV τ β μ k c C₁ vInf) atBot (𝓝 0) := by
  have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
  have hA : 0 < (1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (chemotaxisRatio β μ - 1) := by
    positivity
  have hbase_top := tendsto_unlimitedNoCrowd_base_atBot hA
    (vInf ^ (-(chemotaxisRatio β μ) + 1)) (show 0 < 2 * τ * c / μ by positivity)
  have hp : 0 < 1 / (chemotaxisRatio β μ - 1) := one_div_pos.mpr hd_sub
  have hfun : unlimitedNoCrowdV τ β μ k c C₁ vInf = fun ζ ↦
      ((1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (chemotaxisRatio β μ - 1) *
          Real.exp (-(2 * τ * c / μ) * ζ) +
        vInf ^ (-(chemotaxisRatio β μ) + 1)) ^ (-(1 / (chemotaxisRatio β μ - 1))) := by
    ext ζ
    exact unlimitedNoCrowdV_def τ β μ k c C₁ vInf ζ
  rw [hfun]
  exact (tendsto_rpow_neg_atTop hp).comp hbase_top

/-- Asymptotic limit of the organism density at $-\infty$:
$\lim_{\zeta \to -\infty} u(\zeta) = 0$. -/
theorem unlimitedNoCrowd_tendsto_u_atBot {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) :
    Tendsto (unlimitedNoCrowdU τ β μ k c C₁ vInf) atBot (𝓝 0) := by
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  set A := (1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (d - 1)
  set B := vInf ^ (-d + 1)
  have hd_sub_pos : 0 < d - 1 := sub_pos.mpr hd
  have hκ : 0 < κ := by positivity
  have hA : 0 < A := by positivity
  have hB : 0 < B := Real.rpow_pos_of_pos hvInf _
  have hd_sub : d - 1 ≠ 0 := hd_sub_pos.ne'
  have hrew : unlimitedNoCrowdU τ β μ k c C₁ vInf = fun ζ ↦
      C₁ * (A + B * Real.exp (κ * ζ)) ^ (-(d / (d - 1))) *
        Real.exp ((κ / (d - 1)) * ζ) := by
    ext ζ
    rw [unlimitedNoCrowdU_def, unlimitedNoCrowdV_def]
    have hbase_pos : 0 < A * Real.exp (-κ * ζ) + B :=
      unlimitedNoCrowd_base_pos hτ hμ hk hc hC₁ hvInf hd ζ
    have hrpow_mul : ((A * Real.exp (-κ * ζ) + B) ^ (-(1 / (d - 1)))) ^ d =
        (A * Real.exp (-κ * ζ) + B) ^ (-(d / (d - 1))) := by
      rw [← Real.rpow_mul hbase_pos.le]
      congr 1
      field_simp [hd_sub]
    have hexp_cancel : Real.exp (-κ * ζ) * Real.exp (κ * ζ) = 1 := by
      rw [← Real.exp_add, show -κ * ζ + κ * ζ = 0 by ring, Real.exp_zero]
    have hfac : A * Real.exp (-κ * ζ) + B =
        Real.exp (-κ * ζ) * (A + B * Real.exp (κ * ζ)) := by
      calc
        A * Real.exp (-κ * ζ) + B = A * Real.exp (-κ * ζ) + B * 1 := by ring
        _ = A * Real.exp (-κ * ζ) + B * (Real.exp (-κ * ζ) * Real.exp (κ * ζ)) := by
              rw [hexp_cancel]
        _ = Real.exp (-κ * ζ) * (A + B * Real.exp (κ * ζ)) := by ring
    have hAB_pos : 0 < A + B * Real.exp (κ * ζ) := by positivity
    rw [hrpow_mul, hfac, Real.mul_rpow (Real.exp_pos _).le hAB_pos.le]
    have hexp_pow : (Real.exp (-κ * ζ)) ^ (-(d / (d - 1))) * Real.exp (-κ * ζ) =
        Real.exp ((κ / (d - 1)) * ζ) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
      congr 1
      field_simp [hd_sub]
      ring
    calc
      C₁ * ((Real.exp (-κ * ζ)) ^ (-(d / (d - 1))) *
          (A + B * Real.exp (κ * ζ)) ^ (-(d / (d - 1)))) * Real.exp (-κ * ζ)
          = C₁ * (A + B * Real.exp (κ * ζ)) ^ (-(d / (d - 1))) *
              ((Real.exp (-κ * ζ)) ^ (-(d / (d - 1))) * Real.exp (-κ * ζ)) := by ring
      _ = C₁ * (A + B * Real.exp (κ * ζ)) ^ (-(d / (d - 1))) *
            Real.exp ((κ / (d - 1)) * ζ) := by rw [hexp_pow]
  rw [hrew]
  have hexp1 : Tendsto (fun ζ ↦ Real.exp (κ * ζ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)
  have hAB : Tendsto (fun ζ ↦ A + B * Real.exp (κ * ζ)) atBot (𝓝 A) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := B)).mul hexp1)
  have hAB_pow : Tendsto (fun ζ ↦ (A + B * Real.exp (κ * ζ)) ^ (-(d / (d - 1)))) atBot
      (𝓝 (A ^ (-(d / (d - 1))))) :=
    hAB.rpow_const (Or.inl hA.ne')
  have hκd : 0 < κ / (d - 1) := div_pos hκ (sub_pos.mpr hd)
  have hexp2 : Tendsto (fun ζ ↦ Real.exp ((κ / (d - 1)) * ζ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκd)
  simpa using ((tendsto_const_nhds (x := C₁)).mul hAB_pow).mul hexp2

private lemma first_integral_eq_zero_of_isClassical {τ β μ k c vInf : ℝ} {uProf vProf : ℝ → ℝ}
    (hc : 0 < c) (hvInf : 0 < vInf) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hode1 : ∀ ζ, τ * c * deriv uProf ζ -
      β * deriv (fun z ↦ uProf z * (vProf z)⁻¹ * deriv vProf z) ζ +
      (μ / 2) * deriv (deriv uProf) ζ = 0)
    (hode2 : ∀ ζ, c * deriv vProf ζ - k * uProf ζ = 0)
    (hu_top : Tendsto uProf atTop (𝓝 0)) (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) (ζ : ℝ) :
    τ * c * uProf ζ - β * (uProf ζ * (vProf ζ)⁻¹ * deriv vProf ζ) +
      (μ / 2) * deriv uProf ζ = 0 := by
  have hu_diff : Differentiable ℝ uProf := hu.differentiable (by norm_num)
  have hv_diff : Differentiable ℝ vProf := hv.differentiable (by norm_num)
  have hu'_diff : Differentiable ℝ (deriv uProf) := hu.differentiable_deriv_two
  have hv'_diff : Differentiable ℝ (deriv vProf) := hv.differentiable_deriv_two
  have hflux_diff : Differentiable ℝ (fun z ↦ uProf z * (vProf z)⁻¹ * deriv vProf z) :=
    (hu_diff.mul (hv_diff.inv fun z ↦ (hv_pos z).ne')).mul hv'_diff
  have hv'_eq : ∀ z, deriv vProf z = (k / c) * uProf z := by
    intro z
    have h1 : c * deriv vProf z = k * uProf z := by linarith [hode2 z]
    calc
      deriv vProf z = c⁻¹ * (c * deriv vProf z) := by field_simp [hc.ne']
      _ = (k / c) * uProf z := by rw [h1]; field_simp [hc.ne']
  let F : ℝ → ℝ := fun z ↦
    τ * c * uProf z - β * (uProf z * (vProf z)⁻¹ * deriv vProf z) + (μ / 2) * deriv uProf z
  have hF_diff : Differentiable ℝ F :=
    ((hu_diff.const_mul (τ * c)).sub (hflux_diff.const_mul β)).add
      (hu'_diff.const_mul (μ / 2))
  have hF_deriv_zero : ∀ z, deriv F z = 0 := by
    intro z
    have h1 : HasDerivAt (fun w ↦ τ * c * uProf w) (τ * c * deriv uProf z) z :=
      (hu_diff z).hasDerivAt.const_mul (τ * c)
    have h2 : HasDerivAt (fun w ↦ β * (uProf w * (vProf w)⁻¹ * deriv vProf w))
        (β * deriv (fun w ↦ uProf w * (vProf w)⁻¹ * deriv vProf w) z) z :=
      (hflux_diff z).hasDerivAt.const_mul β
    have h3 : HasDerivAt (fun w ↦ (μ / 2) * deriv uProf w)
        ((μ / 2) * deriv (deriv uProf) z) z :=
      (hu'_diff z).hasDerivAt.const_mul (μ / 2)
    have hF_at : HasDerivAt F
        (τ * c * deriv uProf z - β * deriv (fun w ↦ uProf w * (vProf w)⁻¹ * deriv vProf w) z +
          (μ / 2) * deriv (deriv uProf) z) z :=
      (h1.sub h2).add h3
    rw [hF_at.deriv]
    exact hode1 z
  have hF_const : ∀ z, F z = F 0 := fun z ↦ is_const_of_deriv_eq_zero hF_diff hF_deriv_zero z 0
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hflux_eq : (fun z ↦ uProf z * (vProf z)⁻¹ * deriv vProf z) =
        fun z ↦ uProf z * (vProf z)⁻¹ * ((k / c) * uProf z) := by
      ext z
      rw [hv'_eq z]
    have hflux_lim : Tendsto (fun z ↦ uProf z * (vProf z)⁻¹ * deriv vProf z) atTop (𝓝 0) := by
      rw [hflux_eq]
      have h := (hu_top.mul (hv_top.inv₀ hvInf.ne')).mul
        ((tendsto_const_nhds (x := k / c)).mul hu_top)
      simpa using h
    have hlim := (((tendsto_const_nhds (x := τ * c)).mul hu_top).sub
      ((tendsto_const_nhds (x := β)).mul hflux_lim)).add
      ((tendsto_const_nhds (x := μ / 2)).mul hu'_top)
    simpa [F] using hlim
  have hF0 : F 0 = 0 :=
    tendsto_const_nhds_iff.mp (hF_tendsto.congr fun z ↦ hF_const z)
  exact (hF_const ζ).trans hF0

private lemma u_eq_exp_of_first_integral {τ β μ c : ℝ} {uProf vProf : ℝ → ℝ}
    (hμ : 0 < μ) (hu_diff : Differentiable ℝ uProf) (hv_diff : Differentiable ℝ vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hF_zero : ∀ ζ, τ * c * uProf ζ - β * (uProf ζ * (vProf ζ)⁻¹ * deriv vProf ζ) +
      (μ / 2) * deriv uProf ζ = 0) :
    ∃ C₁ > 0, ∀ ζ, uProf ζ =
      C₁ * (vProf ζ) ^ (chemotaxisRatio β μ) * Real.exp (-(2 * τ * c / μ) * ζ) := by
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  let g : ℝ → ℝ := fun z ↦ Real.log (uProf z) + κ * z - d * Real.log (vProf z)
  have hg_diff : Differentiable ℝ g := by
    intro ζ
    have hlu : DifferentiableAt ℝ (fun z ↦ Real.log (uProf z)) ζ :=
      (hu_diff ζ).log (hu_pos ζ).ne'
    have hlv : DifferentiableAt ℝ (fun z ↦ Real.log (vProf z)) ζ :=
      (hv_diff ζ).log (hv_pos ζ).ne'
    exact (hlu.add (differentiableAt_id.const_mul κ)).sub (hlv.const_mul d)
  have hg_deriv_zero : ∀ ζ, deriv g ζ = 0 := by
    intro ζ
    have hlu : HasDerivAt (fun z ↦ Real.log (uProf z)) (deriv uProf ζ / uProf ζ) ζ :=
      (hu_diff ζ).hasDerivAt.log (hu_pos ζ).ne'
    have hlv : HasDerivAt (fun z ↦ Real.log (vProf z)) (deriv vProf ζ / vProf ζ) ζ :=
      (hv_diff ζ).hasDerivAt.log (hv_pos ζ).ne'
    have hlin : HasDerivAt (fun z ↦ κ * z) κ ζ := by
      simpa using (hasDerivAt_id ζ).const_mul κ
    have hg_at : HasDerivAt g (deriv uProf ζ / uProf ζ + κ - d * (deriv vProf ζ / vProf ζ)) ζ :=
      (hlu.add hlin).sub (hlv.const_mul d)
    rw [hg_at.deriv]
    have huζ : uProf ζ ≠ 0 := (hu_pos ζ).ne'
    have hvζ : vProf ζ ≠ 0 := (hv_pos ζ).ne'
    dsimp only [d, κ]
    rw [chemotaxisRatio_def]
    calc
      deriv uProf ζ / uProf ζ + 2 * τ * c / μ - (2 * β / μ) * (deriv vProf ζ / vProf ζ)
          = (2 / (μ * uProf ζ)) * (τ * c * uProf ζ -
              β * (uProf ζ * (vProf ζ)⁻¹ * deriv vProf ζ) + (μ / 2) * deriv uProf ζ) := by
            field_simp [hμ.ne', huζ, hvζ]
            ring
      _ = 0 := by rw [hF_zero ζ, mul_zero]
  have hg_const : ∀ ζ, g ζ = g 0 := fun ζ ↦ is_const_of_deriv_eq_zero hg_diff hg_deriv_zero ζ 0
  refine ⟨Real.exp (g 0), Real.exp_pos (g 0), fun ζ ↦ ?_⟩
  have hexp_g : Real.exp (g ζ) = Real.exp (g 0) := congrArg Real.exp (hg_const ζ)
  have hLHS : Real.exp (g ζ) = uProf ζ * Real.exp (κ * ζ) * (vProf ζ) ^ (-d) := by
    dsimp only [g]
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (hu_pos ζ), mul_comm d (Real.log (vProf ζ)),
      ← Real.rpow_def_of_pos (hv_pos ζ), div_eq_mul_inv, ← Real.rpow_neg (hv_pos ζ).le]
  rw [hLHS] at hexp_g
  have hpow1 : (vProf ζ) ^ (-d) * (vProf ζ) ^ d = 1 := by
    rw [← Real.rpow_add (hv_pos ζ), neg_add_cancel, Real.rpow_zero]
  have hexp1 : Real.exp (κ * ζ) * Real.exp (-κ * ζ) = 1 := by
    rw [← Real.exp_add, show κ * ζ + -κ * ζ = 0 by ring, Real.exp_zero]
  calc
    uProf ζ = uProf ζ * 1 * 1 := by ring
    _ = uProf ζ * (Real.exp (κ * ζ) * Real.exp (-κ * ζ)) *
          ((vProf ζ) ^ (-d) * (vProf ζ) ^ d) := by rw [hexp1, hpow1]
    _ = (uProf ζ * Real.exp (κ * ζ) * (vProf ζ) ^ (-d)) *
          ((vProf ζ) ^ d * Real.exp (-κ * ζ)) := by ring
    _ = Real.exp (g 0) * (vProf ζ) ^ d * Real.exp (-κ * ζ) := by
          rw [hexp_g]
          ring

/-- Classification of traveling-wave solutions to the unlimited-substrate no-crowd chemotaxis
system: any positive $C^2$ traveling-wave profile $(u_{\mathrm{prof}}, v_{\mathrm{prof}})$
satisfying the asymptotic boundary conditions $u_{\mathrm{prof}} \to 0$,
$u_{\mathrm{prof}}' \to 0$, and $v_{\mathrm{prof}} \to v_\infty$ at $+\infty$ belongs to the
exact one-parameter family `(unlimitedNoCrowdU, unlimitedNoCrowdV)` for some $C_1 > 0$. -/
theorem eq_unlimitedNoCrowd_of_isClassical {τ β μ k c vInf : ℝ} {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave uProf c) (travelingWave vProf c))
    (hu_top : Tendsto uProf atTop (𝓝 0)) (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) :
    ∃ C₁ > 0, uProf = unlimitedNoCrowdU τ β μ k c C₁ vInf ∧
      vProf = unlimitedNoCrowdV τ β μ k c C₁ vInf := by
  rw [isClassicalUnlimitedNoCrowd_travelingWave_iff hc hu hv hu_pos hv_pos] at hsol
  rcases hsol with ⟨hode1, hode2⟩
  have hu_diff : Differentiable ℝ uProf := hu.differentiable (by norm_num)
  have hv_diff : Differentiable ℝ vProf := hv.differentiable (by norm_num)
  have hF_zero : ∀ ζ, τ * c * uProf ζ - β * (uProf ζ * (vProf ζ)⁻¹ * deriv vProf ζ) +
      (μ / 2) * deriv uProf ζ = 0 :=
    first_integral_eq_zero_of_isClassical hc hvInf hu hv hv_pos hode1 hode2
      hu_top hu'_top hv_top
  rcases u_eq_exp_of_first_integral hμ hu_diff hv_diff hu_pos hv_pos hF_zero with
    ⟨C₁, hC₁, hu_expr⟩
  have hv'_eq : ∀ ζ, deriv vProf ζ = (k / c) * uProf ζ := by
    intro ζ
    have h1 : c * deriv vProf ζ = k * uProf ζ := by linarith [hode2 ζ]
    calc
      deriv vProf ζ = c⁻¹ * (c * deriv vProf ζ) := by field_simp [hc.ne']
      _ = (k / c) * uProf ζ := by rw [h1]; field_simp [hc.ne']
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  set A := (1 / 2) * C₁ * k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (d - 1)
  let W : ℝ → ℝ := fun z ↦ (vProf z) ^ (-d + 1) - (A * Real.exp (-κ * z) + vInf ^ (-d + 1))
  have hW_diff : Differentiable ℝ W := by
    intro ζ
    have h1 := ((hv_diff ζ).hasDerivAt.rpow_const (p := -d + 1)
      (Or.inl (hv_pos ζ).ne')).differentiableAt
    have hlin : DifferentiableAt ℝ (fun z ↦ -κ * z) ζ := differentiableAt_id.const_mul (-κ)
    have h2 := (hlin.exp.const_mul A).add (differentiableAt_const (vInf ^ (-d + 1)))
    exact h1.sub h2
  have hW_deriv_zero : ∀ ζ, deriv W ζ = 0 := by
    intro ζ
    have h1 := (hv_diff ζ).hasDerivAt.rpow_const (p := -d + 1) (Or.inl (hv_pos ζ).ne')
    have hlin : HasDerivAt (fun z ↦ -κ * z) (-κ) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (-κ)
    have h2 : HasDerivAt (fun z ↦ A * Real.exp (-κ * z) + vInf ^ (-d + 1))
        (A * (Real.exp (-κ * ζ) * (-κ))) ζ :=
      (hlin.exp.const_mul A).add_const _
    have hW_at : HasDerivAt W
        (deriv vProf ζ * (-d + 1) * (vProf ζ) ^ (-d + 1 - 1) -
          A * (Real.exp (-κ * ζ) * (-κ))) ζ :=
      h1.sub h2
    rw [hW_at.deriv]
    have hexp_sub : (-d + 1 - 1 : ℝ) = -d := by ring
    rw [hexp_sub, hv'_eq ζ, hu_expr ζ]
    have hpow1 : (vProf ζ) ^ (-d) * (vProf ζ) ^ d = 1 := by
      rw [← Real.rpow_add (hv_pos ζ), neg_add_cancel, Real.rpow_zero]
    have hc2 : c ^ (-2 : ℤ) = (c ^ 2)⁻¹ := by norm_num
    calc
      (k / c) * (C₁ * (vProf ζ) ^ d * Real.exp (-κ * ζ)) * (-d + 1) * (vProf ζ) ^ (-d) -
          A * (Real.exp (-κ * ζ) * (-κ))
          = (-d + 1) * (k / c) * C₁ * ((vProf ζ) ^ (-d) * (vProf ζ) ^ d) * Real.exp (-κ * ζ) -
              A * (Real.exp (-κ * ζ) * (-κ)) := by ring
      _ = (-d + 1) * (k / c) * C₁ * Real.exp (-κ * ζ) - A * (Real.exp (-κ * ζ) * (-κ)) := by
            rw [hpow1, mul_one]
      _ = 0 := by
            dsimp only [A, κ]
            rw [hc2]
            field_simp [hτ.ne', hμ.ne', hc.ne']
            ring
  have hW_const : ∀ ζ, W ζ = W 0 := fun ζ ↦ is_const_of_deriv_eq_zero hW_diff hW_deriv_zero ζ 0
  have hκ_pos : 0 < κ := by positivity
  have hW_tendsto : Tendsto W atTop (𝓝 0) := by
    have hv_pow := hv_top.rpow_const (p := -d + 1) (Or.inl hvInf.ne')
    have hbase := ((tendsto_const_nhds (x := A)).mul (tendsto_exp_neg_mul_atTop hκ_pos)).add
      (tendsto_const_nhds (x := vInf ^ (-d + 1)))
    simpa [W] using hv_pow.sub hbase
  have hW0 : W 0 = 0 :=
    tendsto_const_nhds_iff.mp (hW_tendsto.congr fun ζ ↦ hW_const ζ)
  have hW_zero : ∀ ζ, (vProf ζ) ^ (-d + 1) = A * Real.exp (-κ * ζ) + vInf ^ (-d + 1) := by
    intro ζ
    exact sub_eq_zero.mp ((hW_const ζ).trans hW0)
  have hd_sub : d - 1 ≠ 0 := (sub_pos.mpr hd).ne'
  have hv_eq : vProf = unlimitedNoCrowdV τ β μ k c C₁ vInf := by
    ext ζ
    rw [unlimitedNoCrowdV_def]
    have hpow_back : vProf ζ = ((vProf ζ) ^ (-d + 1)) ^ (-(1 / (d - 1))) := by
      rw [← Real.rpow_mul (hv_pos ζ).le]
      have hexp : (-d + 1) * -(1 / (d - 1)) = 1 := by
        field_simp [hd_sub]
        ring
      rw [hexp, Real.rpow_one]
    rw [hpow_back, hW_zero ζ]
  refine ⟨C₁, hC₁, ?_, hv_eq⟩
  ext ζ
  rw [hu_expr ζ, hv_eq, unlimitedNoCrowdU_def]

/-! ### 3. Normalized Traveling-Band Solution and Peak Analysis -/

/-- Normalization constant
$C_1 = \frac{2 c^2 \tau}{k \mu (d - 1)} v_\infty^{-d + 1}$ with $d = \frac{2\beta}{\mu}$
satisfying $\frac{1}{2} C_1 k c^{-2} \tau^{-1} \mu (d - 1) = v_\infty^{-d + 1}$. -/
noncomputable def prop1C1 (τ β μ k c vInf : ℝ) : ℝ :=
  2 * c ^ 2 * τ / (k * μ * (chemotaxisRatio β μ - 1)) * vInf ^ (-(chemotaxisRatio β μ) + 1)

/-- Definitional unfolding of `Chemotaxis.prop1C1`. -/
theorem prop1C1_def (τ β μ k c vInf : ℝ) :
    prop1C1 τ β μ k c vInf =
      2 * c ^ 2 * τ / (k * μ * (chemotaxisRatio β μ - 1)) *
        vInf ^ (-(chemotaxisRatio β μ) + 1) :=
  rfl

/-- Evaluation formula for `Chemotaxis.prop1C1`. -/
@[simp, grind =]
theorem prop1C1_apply (τ β μ k c vInf : ℝ) :
    prop1C1 τ β μ k c vInf =
      2 * c ^ 2 * τ / (k * μ * (chemotaxisRatio β μ - 1)) *
        vInf ^ (-(chemotaxisRatio β μ) + 1) :=
  rfl

/-- Normalized traveling-band substrate profile
$v(\zeta) = v_\infty \left(1 + e^{-\frac{2\tau c}{\mu}\zeta}\right)^{-\frac{1}{d - 1}}$
obtained under the normalized integration constant `Chemotaxis.prop1C1`. -/
noncomputable def prop1V (τ β μ c vInf ζ : ℝ) : ℝ :=
  vInf * (1 + Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(1 / (chemotaxisRatio β μ - 1)))

/-- Definitional unfolding of `Chemotaxis.prop1V`. -/
theorem prop1V_def (τ β μ c vInf ζ : ℝ) :
    prop1V τ β μ c vInf ζ =
      vInf * (1 + Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(1 / (chemotaxisRatio β μ - 1))) :=
  rfl

/-- Evaluation formula for `Chemotaxis.prop1V`. -/
@[simp, grind =]
theorem prop1V_apply (τ β μ c vInf ζ : ℝ) :
    prop1V τ β μ c vInf ζ =
      vInf * (1 + Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(1 / (chemotaxisRatio β μ - 1))) :=
  rfl

/-- Normalized traveling-band organism density profile
$u(\zeta) = \frac{2 c^2 \tau k^{-1} \mu^{-1}}{d - 1} v_\infty
\left(e^{-\frac{2\tau c}{\mu}\zeta} + 1\right)^{-\frac{d}{d - 1}} e^{-\frac{2\tau c}{\mu}\zeta}$
obtained under the normalized integration constant `Chemotaxis.prop1C1`. -/
noncomputable def prop1U (τ β μ k c vInf ζ : ℝ) : ℝ :=
  2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ / (chemotaxisRatio β μ - 1) * vInf *
    (Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^
      (-(chemotaxisRatio β μ / (chemotaxisRatio β μ - 1))) *
    Real.exp (-(2 * τ * c / μ) * ζ)

/-- Definitional unfolding of `Chemotaxis.prop1U`. -/
theorem prop1U_def (τ β μ k c vInf ζ : ℝ) :
    prop1U τ β μ k c vInf ζ =
      2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ / (chemotaxisRatio β μ - 1) * vInf *
        (Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^
          (-(chemotaxisRatio β μ / (chemotaxisRatio β μ - 1))) *
        Real.exp (-(2 * τ * c / μ) * ζ) :=
  rfl

/-- Evaluation formula for `Chemotaxis.prop1U`. -/
@[simp, grind =]
theorem prop1U_apply (τ β μ k c vInf ζ : ℝ) :
    prop1U τ β μ k c vInf ζ =
      2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ / (chemotaxisRatio β μ - 1) * vInf *
        (Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^
          (-(chemotaxisRatio β μ / (chemotaxisRatio β μ - 1))) *
        Real.exp (-(2 * τ * c / μ) * ζ) :=
  rfl

private lemma prop1C1_pos {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    0 < prop1C1 τ β μ k c vInf := by
  rw [prop1C1_def]
  have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
  have hvpow : 0 < vInf ^ (-(chemotaxisRatio β μ) + 1) := Real.rpow_pos_of_pos hvInf _
  positivity

/-- Identification of the normalized substrate profile `Chemotaxis.prop1V` with
`Chemotaxis.unlimitedNoCrowdV` at $C_1 = \mathrm{prop1C1}$. -/
theorem prop1V_eq_unlimitedNoCrowdV {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    prop1V τ β μ c vInf ζ =
      unlimitedNoCrowdV τ β μ k c (prop1C1 τ β μ k c vInf) vInf ζ := by
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  rw [prop1V_def, unlimitedNoCrowdV_def, prop1C1_def]
  have hd_sub : d - 1 ≠ 0 := (sub_pos.mpr hd).ne'
  have hc2 : c ^ (-2 : ℤ) = (c ^ 2)⁻¹ := by norm_num
  have hcoeff : (1 / 2) * (2 * c ^ 2 * τ / (k * μ * (d - 1)) * vInf ^ (-d + 1)) *
      k * c ^ (-2 : ℤ) * τ⁻¹ * μ * (d - 1) = vInf ^ (-d + 1) := by
    rw [hc2]
    field_simp [hτ.ne', hμ.ne', hk.ne', hc.ne', hd_sub]
  rw [hcoeff]
  have hadd : vInf ^ (-d + 1) * Real.exp (-κ * ζ) + vInf ^ (-d + 1) =
      vInf ^ (-d + 1) * (1 + Real.exp (-κ * ζ)) := by ring
  rw [hadd, Real.mul_rpow (Real.rpow_pos_of_pos hvInf _).le (add_pos one_pos (Real.exp_pos _)).le,
    ← Real.rpow_mul hvInf.le]
  have hexp : (-d + 1) * -(1 / (d - 1)) = 1 := by
    field_simp [hd_sub]
    ring
  rw [hexp, Real.rpow_one]

/-- Identification of the normalized organism density `Chemotaxis.prop1U` with
`Chemotaxis.unlimitedNoCrowdU` at $C_1 = \mathrm{prop1C1}$. -/
theorem prop1U_eq_unlimitedNoCrowdU {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    prop1U τ β μ k c vInf ζ =
      unlimitedNoCrowdU τ β μ k c (prop1C1 τ β μ k c vInf) vInf ζ := by
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  rw [unlimitedNoCrowdU_def, ← prop1V_eq_unlimitedNoCrowdV hτ hμ hk hc hvInf hd ζ,
    prop1U_def, prop1C1_def, prop1V_def]
  have hE_pos : 0 < 1 + Real.exp (-κ * ζ) := add_pos one_pos (Real.exp_pos _)
  rw [Real.mul_rpow hvInf.le (Real.rpow_pos_of_pos hE_pos _).le, ← Real.rpow_mul hE_pos.le]
  have hv_combine : vInf ^ (-d + 1) * vInf ^ d = vInf := by
    rw [← Real.rpow_add hvInf, show (-d + 1) + d = (1 : ℝ) by ring, Real.rpow_one]
  have hE_pow : -(1 / (d - 1)) * d = -(d / (d - 1)) := by ring
  rw [hE_pow, add_comm 1 (Real.exp (-κ * ζ))]
  calc
    2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ / (d - 1) * vInf *
        (Real.exp (-κ * ζ) + 1) ^ (-(d / (d - 1))) * Real.exp (-κ * ζ)
        = (2 * c ^ 2 * τ / (k * μ * (d - 1))) * vInf *
            (Real.exp (-κ * ζ) + 1) ^ (-(d / (d - 1))) * Real.exp (-κ * ζ) := by
          field_simp [hk.ne', hμ.ne', (sub_pos.mpr hd).ne']
    _ = (2 * c ^ 2 * τ / (k * μ * (d - 1))) * (vInf ^ (-d + 1) * vInf ^ d) *
          (Real.exp (-κ * ζ) + 1) ^ (-(d / (d - 1))) * Real.exp (-κ * ζ) := by
        rw [hv_combine]
    _ = 2 * c ^ 2 * τ / (k * μ * (d - 1)) * vInf ^ (-d + 1) *
          (vInf ^ d * (Real.exp (-κ * ζ) + 1) ^ (-(d / (d - 1)))) * Real.exp (-κ * ζ) := by
        ring

/-- Every general solution `Chemotaxis.unlimitedNoCrowdV` with $C_1 > 0$ is a spatial shift
of the normalized profile `Chemotaxis.prop1V` by
$\zeta_0 = \frac{\mu}{2\tau c} \ln\left(\frac{C_1}{\mathrm{prop1C1}}\right)$. -/
theorem unlimitedNoCrowdV_eq_prop1V_shift {τ β μ k c C₁ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₁ : 0 < C₁) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    unlimitedNoCrowdV τ β μ k c C₁ vInf ζ =
      prop1V τ β μ c vInf
        (ζ - (μ / (2 * τ * c)) * Real.log (C₁ / prop1C1 τ β μ k c vInf)) := by
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  set C₀ := prop1C1 τ β μ k c vInf
  have hC₀ : 0 < C₀ := prop1C1_pos hτ hμ hk hc hvInf hd
  have hratio : 0 < C₁ / C₀ := div_pos hC₁ hC₀
  have hexp_shift : Real.exp (-κ * (ζ - (μ / (2 * τ * c)) * Real.log (C₁ / C₀))) =
      (C₁ / C₀) * Real.exp (-κ * ζ) := by
    have harg : -κ * (ζ - (μ / (2 * τ * c)) * Real.log (C₁ / C₀)) =
        Real.log (C₁ / C₀) + (-κ * ζ) := by
      dsimp only [κ]
      field_simp [hτ.ne', hμ.ne', hc.ne']
      ring
    rw [harg, Real.exp_add, Real.exp_log hratio]
  rw [prop1V_def, unlimitedNoCrowdV_def, hexp_shift]
  have hd_sub : d - 1 ≠ 0 := (sub_pos.mpr hd).ne'
  have hv_pow : vInf = (vInf ^ (-d + 1)) ^ (-(1 / (d - 1))) := by
    rw [← Real.rpow_mul hvInf.le]
    have hexp : (-d + 1) * -(1 / (d - 1)) = 1 := by
      field_simp [hd_sub]
      ring
    rw [hexp, Real.rpow_one]
  conv_rhs => rw [hv_pow]
  have hE_pos : 0 < 1 + (C₁ / C₀) * Real.exp (-κ * ζ) := by positivity
  rw [← Real.mul_rpow (Real.rpow_pos_of_pos hvInf _).le hE_pos.le]
  congr 1
  dsimp only [C₀, d, κ]
  rw [prop1C1_def]
  have hc2 : c ^ (-2 : ℤ) = (c ^ 2)⁻¹ := by norm_num
  rw [hc2]
  field_simp [hτ.ne', hμ.ne', hk.ne', hc.ne', hd_sub, (Real.rpow_pos_of_pos hvInf _).ne']
  ring

/-- The normalized profiles `Chemotaxis.prop1U` and `Chemotaxis.prop1V` form a classical
traveling-band solution of the unlimited-substrate no-crowd chemotaxis system. -/
theorem prop1_isClassical {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave (prop1U τ β μ k c vInf) c)
      (travelingWave (prop1V τ β μ c vInf) c) := by
  have hC₀ := prop1C1_pos hτ hμ hk hc hvInf hd
  have hu_eq : prop1U τ β μ k c vInf =
      unlimitedNoCrowdU τ β μ k c (prop1C1 τ β μ k c vInf) vInf := by
    ext ζ
    exact prop1U_eq_unlimitedNoCrowdU hτ hμ hk hc hvInf hd ζ
  have hv_eq : prop1V τ β μ c vInf =
      unlimitedNoCrowdV τ β μ k c (prop1C1 τ β μ k c vInf) vInf := by
    ext ζ
    exact prop1V_eq_unlimitedNoCrowdV hτ hμ hk hc hvInf hd ζ
  rw [hu_eq, hv_eq]
  exact unlimitedNoCrowd_isClassical hτ hμ hk hc hC₀ hvInf hd

/-- Strict positivity of `Chemotaxis.prop1V` whenever $v_\infty > 0$. -/
theorem prop1V_pos {τ β μ c vInf : ℝ} (hvInf : 0 < vInf) (ζ : ℝ) :
    0 < prop1V τ β μ c vInf ζ := by
  rw [prop1V_def]
  exact mul_pos hvInf (Real.rpow_pos_of_pos (add_pos one_pos (Real.exp_pos _)) _)

/-- Strict positivity of `Chemotaxis.prop1U` under positive system parameters and
$d = \frac{2\beta}{\mu} > 1$. -/
theorem prop1U_pos {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    0 < prop1U τ β μ k c vInf ζ := by
  rw [prop1U_def]
  have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
  have hE1 : 0 < Real.exp (-(2 * τ * c / μ) * ζ) + 1 := add_pos (Real.exp_pos _) one_pos
  have hE1_pow : 0 < (Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^
      (-(chemotaxisRatio β μ / (chemotaxisRatio β μ - 1))) :=
    Real.rpow_pos_of_pos hE1 _
  positivity

/-- Infinite differentiability ($C^\infty$) of `Chemotaxis.prop1V` for all parameters. -/
theorem contDiff_prop1V (τ β μ c vInf : ℝ) :
    ContDiff ℝ ⊤ (prop1V τ β μ c vInf) := by
  have hfun : prop1V τ β μ c vInf = fun ζ ↦
      vInf * (1 + Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(1 / (chemotaxisRatio β μ - 1))) := by
    ext ζ
    exact prop1V_def τ β μ c vInf ζ
  rw [hfun]
  have hexp : ContDiff ℝ ⊤ (fun ζ ↦ 1 + Real.exp (-(2 * τ * c / μ) * ζ)) :=
    contDiff_const.add (contDiff_const.mul contDiff_id).exp
  have hpow : ContDiff ℝ ⊤ (fun ζ ↦
      (1 + Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(1 / (chemotaxisRatio β μ - 1)))) :=
    hexp.rpow_const_of_ne fun ζ ↦ (add_pos one_pos (Real.exp_pos _)).ne'
  exact contDiff_const.mul hpow

/-- Infinite differentiability ($C^\infty$) of `Chemotaxis.prop1U` for all parameters. -/
theorem contDiff_prop1U (τ β μ k c vInf : ℝ) :
    ContDiff ℝ ⊤ (prop1U τ β μ k c vInf) := by
  have hfun : prop1U τ β μ k c vInf = fun ζ ↦
      2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ / (chemotaxisRatio β μ - 1) * vInf *
        (Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^
          (-(chemotaxisRatio β μ / (chemotaxisRatio β μ - 1))) *
        Real.exp (-(2 * τ * c / μ) * ζ) := by
    ext ζ
    exact prop1U_def τ β μ k c vInf ζ
  rw [hfun]
  have hexp : ContDiff ℝ ⊤ (fun ζ ↦ Real.exp (-(2 * τ * c / μ) * ζ)) :=
    (contDiff_const.mul contDiff_id).exp
  have hpow : ContDiff ℝ ⊤ (fun ζ ↦
      (Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^
        (-(chemotaxisRatio β μ / (chemotaxisRatio β μ - 1)))) :=
    (hexp.add contDiff_const).rpow_const_of_ne
      fun ζ ↦ (add_pos (Real.exp_pos _) one_pos).ne'
  exact (contDiff_const.mul hpow).mul hexp

/-- Exact derivative formula for the normalized organism density `Chemotaxis.prop1U`:
$u'(\zeta) = -\frac{2\tau c}{\mu} u(\zeta)
\left(1 - \frac{d}{d - 1}\left(1 + e^{\frac{2\tau c}{\mu}\zeta}\right)^{-1}\right)$. -/
theorem deriv_prop1U_eq (τ β μ k c vInf ζ : ℝ) :
    deriv (prop1U τ β μ k c vInf) ζ =
      -(2 * τ * c / μ) * prop1U τ β μ k c vInf ζ *
        (1 - chemotaxisRatio β μ / (chemotaxisRatio β μ - 1) *
          (1 + Real.exp ((2 * τ * c / μ) * ζ))⁻¹) := by
  set d := chemotaxisRatio β μ
  set κ := 2 * τ * c / μ
  set p := -(d / (d - 1))
  set M := 2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ / (d - 1) * vInf
  set E : ℝ → ℝ := fun z ↦ Real.exp (-κ * z)
  have hE : HasDerivAt E (E ζ * (-κ)) ζ := by
    have hlin : HasDerivAt (fun z ↦ -κ * z) (-κ) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (-κ)
    exact hlin.exp
  have hE1_pos : 0 < E ζ + 1 := add_pos (Real.exp_pos _) one_pos
  have hpow := (hE.add_const 1).rpow_const (p := p) (Or.inl hE1_pos.ne')
  have hprod := (hpow.const_mul M).mul hE
  have hfun : ((fun y ↦ M * (E y + 1) ^ p) * E) = prop1U τ β μ k c vInf := by
    ext z
    exact (prop1U_def τ β μ k c vInf z).symm
  rw [hfun] at hprod
  rw [hprod.deriv, prop1U_def]
  have hpow_sub : (E ζ + 1) ^ (p - 1) = (E ζ + 1) ^ p * (E ζ + 1)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hE1_pos, Real.rpow_neg_one]
  have hE_pos : 0 < E ζ := Real.exp_pos _
  have hexp_inv : Real.exp (κ * ζ) = (E ζ)⁻¹ := by
    dsimp only [E]
    rw [← Real.exp_neg]
    congr 1
    ring
  have hinv_eq : (1 + Real.exp (κ * ζ))⁻¹ = E ζ * (E ζ + 1)⁻¹ := by
    rw [hexp_inv]
    have h1 : 1 + (E ζ)⁻¹ = (E ζ + 1) * (E ζ)⁻¹ := by
      field_simp [hE_pos.ne']
    rw [h1, mul_inv, inv_inv, mul_comm (E ζ + 1)⁻¹ (E ζ)]
  rw [hpow_sub, hinv_eq]
  dsimp only [M, E, p]
  ring

/-- Unique global peak location
$\zeta_{\mathrm{peak}} = \frac{\mu}{2\tau c} \ln\left(\frac{1}{d - 1}\right)$
for the normalized organism density `Chemotaxis.prop1U`. Totalized via `Real.log` when $d \le 1$
or $\tau c = 0$. -/
noncomputable def prop1PeakPoint (τ β μ c : ℝ) : ℝ :=
  μ / (2 * τ * c) * Real.log (1 / (chemotaxisRatio β μ - 1))

/-- Definitional unfolding of `Chemotaxis.prop1PeakPoint`. -/
theorem prop1PeakPoint_def (τ β μ c : ℝ) :
    prop1PeakPoint τ β μ c =
      μ / (2 * τ * c) * Real.log (1 / (chemotaxisRatio β μ - 1)) :=
  rfl

/-- Evaluation formula for `Chemotaxis.prop1PeakPoint`. -/
@[simp, grind =]
theorem prop1PeakPoint_apply (τ β μ c : ℝ) :
    prop1PeakPoint τ β μ c =
      μ / (2 * τ * c) * Real.log (1 / (chemotaxisRatio β μ - 1)) :=
  rfl

/-- Global maximum value
$u_{\max} = 2 c^2 \tau k^{-1} \mu^{-1} v_\infty d^{-\frac{d}{d - 1}}$
of the normalized organism density `Chemotaxis.prop1U`. -/
noncomputable def prop1UMax (τ β μ k c vInf : ℝ) : ℝ :=
  2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ * vInf *
    (chemotaxisRatio β μ) ^ (-(chemotaxisRatio β μ / (chemotaxisRatio β μ - 1)))

/-- Definitional unfolding of `Chemotaxis.prop1UMax`. -/
theorem prop1UMax_def (τ β μ k c vInf : ℝ) :
    prop1UMax τ β μ k c vInf =
      2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ * vInf *
        (chemotaxisRatio β μ) ^ (-(chemotaxisRatio β μ / (chemotaxisRatio β μ - 1))) :=
  rfl

/-- Evaluation formula for `Chemotaxis.prop1UMax`. -/
@[simp, grind =]
theorem prop1UMax_apply (τ β μ k c vInf : ℝ) :
    prop1UMax τ β μ k c vInf =
      2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ * vInf *
        (chemotaxisRatio β μ) ^ (-(chemotaxisRatio β μ / (chemotaxisRatio β μ - 1))) :=
  rfl

/-- Evaluation of the normalized organism density `Chemotaxis.prop1U` at its peak point
`Chemotaxis.prop1PeakPoint` yields `Chemotaxis.prop1UMax`. -/
theorem prop1U_at_peak {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) (hd : 1 < chemotaxisRatio β μ) :
    prop1U τ β μ k c vInf (prop1PeakPoint τ β μ c) = prop1UMax τ β μ k c vInf := by
  set d := chemotaxisRatio β μ
  rw [prop1U_def, prop1PeakPoint_def, prop1UMax_def]
  have hd_sub : 0 < d - 1 := sub_pos.mpr hd
  have harg : -(2 * τ * c / μ) * (μ / (2 * τ * c) * Real.log (1 / (d - 1))) =
      Real.log (d - 1) := by
    rw [one_div, Real.log_inv]
    field_simp [hτ.ne', hμ.ne', hc.ne']
  rw [harg, Real.exp_log hd_sub, sub_add_cancel]
  rw [div_eq_mul_inv]
  calc
    2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ * (d - 1)⁻¹ * vInf * d ^ (-(d / (d - 1))) * (d - 1)
        = 2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ * vInf * d ^ (-(d / (d - 1))) *
            ((d - 1)⁻¹ * (d - 1)) := by ring
    _ = 2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ * vInf * d ^ (-(d / (d - 1))) * 1 := by
          rw [inv_mul_cancel₀ hd_sub.ne']
    _ = 2 * c ^ 2 * τ * k⁻¹ * μ⁻¹ * vInf * d ^ (-(d / (d - 1))) := mul_one _

private lemma deriv_prop1U_sign_factor {τ β μ k c vInf : ℝ}
    (hμ : 0 < μ) (hd : 1 < chemotaxisRatio β μ) (ζ : ℝ) :
    deriv (prop1U τ β μ k c vInf) ζ =
      (2 * τ * c / μ) * prop1U τ β μ k c vInf ζ *
        (1 - (chemotaxisRatio β μ - 1) * Real.exp ((2 * τ * c / μ) * ζ)) /
        ((chemotaxisRatio β μ - 1) * (1 + Real.exp ((2 * τ * c / μ) * ζ))) := by
  rw [deriv_prop1U_eq]
  have hd_sub : (chemotaxisRatio β μ - 1) ≠ 0 := (sub_pos.mpr hd).ne'
  have hE_pos : (1 + Real.exp ((2 * τ * c / μ) * ζ)) ≠ 0 :=
    (add_pos one_pos (Real.exp_pos _)).ne'
  field_simp [hμ.ne', hd_sub, hE_pos]
  ring

private lemma mul_prop1PeakPoint {τ β μ c : ℝ} (hτ : τ ≠ 0) (hμ : μ ≠ 0) (hc : c ≠ 0) :
    (2 * τ * c / μ) * prop1PeakPoint τ β μ c = Real.log (1 / (chemotaxisRatio β μ - 1)) := by
  rw [prop1PeakPoint_def]
  field_simp [hτ, hμ, hc]

private lemma strictMonoOn_prop1U_Iic_peak {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    StrictMonoOn (prop1U τ β μ k c vInf) (Set.Iic (prop1PeakPoint τ β μ c)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact (contDiff_prop1U τ β μ k c vInf).continuous.continuousOn
  · intro ζ hζ
    rw [interior_Iic] at hζ
    rw [deriv_prop1U_sign_factor hμ hd ζ]
    have hκ : 0 < 2 * τ * c / μ := by positivity
    have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
    have harg : (2 * τ * c / μ) * ζ < Real.log (1 / (chemotaxisRatio β μ - 1)) := by
      rw [← mul_prop1PeakPoint hτ.ne' hμ.ne' hc.ne']
      exact mul_lt_mul_of_pos_left hζ hκ
    have hexp_lt : Real.exp ((2 * τ * c / μ) * ζ) < 1 / (chemotaxisRatio β μ - 1) :=
      (Real.exp_lt_exp.mpr harg).trans_eq (Real.exp_log (one_div_pos.mpr hd_sub))
    have hfactor : 0 < 1 - (chemotaxisRatio β μ - 1) * Real.exp ((2 * τ * c / μ) * ζ) := by
      have h1 : (chemotaxisRatio β μ - 1) * Real.exp ((2 * τ * c / μ) * ζ) < 1 := by
        calc
          (chemotaxisRatio β μ - 1) * Real.exp ((2 * τ * c / μ) * ζ)
              < (chemotaxisRatio β μ - 1) * (1 / (chemotaxisRatio β μ - 1)) :=
            mul_lt_mul_of_pos_left hexp_lt hd_sub
          _ = 1 := mul_one_div_cancel hd_sub.ne'
      linarith
    have hu_pos := prop1U_pos hτ hμ hk hc hvInf hd ζ
    have hE_pos : 0 < 1 + Real.exp ((2 * τ * c / μ) * ζ) := add_pos one_pos (Real.exp_pos _)
    positivity

private lemma strictAntiOn_prop1U_Ici_peak {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    StrictAntiOn (prop1U τ β μ k c vInf) (Set.Ici (prop1PeakPoint τ β μ c)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact (contDiff_prop1U τ β μ k c vInf).continuous.continuousOn
  · intro ζ hζ
    rw [interior_Ici] at hζ
    rw [deriv_prop1U_sign_factor hμ hd ζ]
    have hκ : 0 < 2 * τ * c / μ := by positivity
    have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
    have harg : Real.log (1 / (chemotaxisRatio β μ - 1)) < (2 * τ * c / μ) * ζ := by
      rw [← mul_prop1PeakPoint hτ.ne' hμ.ne' hc.ne']
      exact mul_lt_mul_of_pos_left hζ hκ
    have hlt_exp : 1 / (chemotaxisRatio β μ - 1) < Real.exp ((2 * τ * c / μ) * ζ) :=
      (Real.exp_log (one_div_pos.mpr hd_sub)).symm.trans_lt (Real.exp_lt_exp.mpr harg)
    have hfactor : 1 - (chemotaxisRatio β μ - 1) * Real.exp ((2 * τ * c / μ) * ζ) < 0 := by
      have h1 : 1 < (chemotaxisRatio β μ - 1) * Real.exp ((2 * τ * c / μ) * ζ) := by
        calc
          1 = (chemotaxisRatio β μ - 1) * (1 / (chemotaxisRatio β μ - 1)) :=
            (mul_one_div_cancel hd_sub.ne').symm
          _ < (chemotaxisRatio β μ - 1) * Real.exp ((2 * τ * c / μ) * ζ) :=
            mul_lt_mul_of_pos_left hlt_exp hd_sub
      linarith
    have hu_pos := prop1U_pos hτ hμ hk hc hvInf hd ζ
    have hE_pos : 0 < 1 + Real.exp ((2 * τ * c / μ) * ζ) := add_pos one_pos (Real.exp_pos _)
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hκ hu_pos) hfactor)
      (mul_pos hd_sub hE_pos)

/-- Strict unimodality at the peak: for any $\zeta \ne \zeta_{\mathrm{peak}}$,
$u(\zeta) < u(\zeta_{\mathrm{peak}})$. -/
theorem prop1U_lt_at_peak_of_ne {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) {ζ : ℝ} (hζ : ζ ≠ prop1PeakPoint τ β μ c) :
    prop1U τ β μ k c vInf ζ < prop1U τ β μ k c vInf (prop1PeakPoint τ β μ c) := by
  rcases lt_or_gt_of_ne hζ with hlt | hgt
  · exact (strictMonoOn_prop1U_Iic_peak hτ hμ hk hc hvInf hd)
      hlt.le (Set.mem_Iic.mpr le_rfl) hlt
  · exact (strictAntiOn_prop1U_Ici_peak hτ hμ hk hc hvInf hd)
      (Set.mem_Ici.mpr le_rfl) hgt.le hgt

/-- Global maximality of `Chemotaxis.prop1PeakPoint` for the normalized organism density
`Chemotaxis.prop1U` over $\mathbb{R}$. -/
theorem isMaxOn_prop1U_peak {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    IsMaxOn (prop1U τ β μ k c vInf) Set.univ (prop1PeakPoint τ β μ c) := by
  rw [isMaxOn_univ_iff]
  intro ζ
  by_cases hζ : ζ = prop1PeakPoint τ β μ c
  · rw [hζ]
  · exact (prop1U_lt_at_peak_of_ne hτ hμ hk hc hvInf hd hζ).le

/-- Non-monotonicity of the normalized organism density `Chemotaxis.prop1U`: it is neither
monotone increasing nor monotone decreasing on $\mathbb{R}$. -/
theorem not_monotone_prop1U {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    ¬ Monotone (prop1U τ β μ k c vInf) ∧ ¬ Antitone (prop1U τ β μ k c vInf) := by
  set ζ₀ := prop1PeakPoint τ β μ c
  constructor
  · intro hmono
    have hlt := prop1U_lt_at_peak_of_ne hτ hμ hk hc hvInf hd (ζ := ζ₀ + 1) (by linarith)
    have hle := hmono (show ζ₀ ≤ ζ₀ + 1 by linarith)
    linarith
  · intro hanti
    have hlt := prop1U_lt_at_peak_of_ne hτ hμ hk hc hvInf hd (ζ := ζ₀ - 1) (by linarith)
    have hle := hanti (show ζ₀ - 1 ≤ ζ₀ by linarith)
    linarith

/-- Strict monotonicity of the normalized substrate concentration `Chemotaxis.prop1V` on
$\mathbb{R}$ when system parameters are positive and $d = \frac{2\beta}{\mu} > 1$. -/
theorem strictMono_prop1V {τ β μ c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    StrictMono (prop1V τ β μ c vInf) := by
  intro ζ₁ ζ₂ hζ
  rw [prop1V_def, prop1V_def]
  have hκ : 0 < 2 * τ * c / μ := by positivity
  have harg : -(2 * τ * c / μ) * ζ₂ < -(2 * τ * c / μ) * ζ₁ := by
    nlinarith
  have hbase : 1 + Real.exp (-(2 * τ * c / μ) * ζ₂) <
      1 + Real.exp (-(2 * τ * c / μ) * ζ₁) := by
    linarith [Real.exp_lt_exp.mpr harg]
  have hr : -(1 / (chemotaxisRatio β μ - 1)) < 0 :=
    neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hd))
  have hanti := Real.rpow_lt_rpow_of_neg
    (add_pos one_pos (Real.exp_pos _)) hbase hr
  exact mul_lt_mul_of_pos_left hanti hvInf

/-- Left asymptotic limit of the normalized substrate profile:
$\lim_{\zeta \to -\infty} v(\zeta) = 0$. -/
theorem prop1V_tendsto_atBot {τ β μ c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) (hd : 1 < chemotaxisRatio β μ) :
    Tendsto (prop1V τ β μ c vInf) atBot (𝓝 0) := by
  have hκ : 0 < 2 * τ * c / μ := by positivity
  have hexp_top : Tendsto (fun ζ ↦ Real.exp (-(2 * τ * c / μ) * ζ)) atBot atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr hκ))
  have hbase_top : Tendsto (fun ζ ↦ 1 + Real.exp (-(2 * τ * c / μ) * ζ)) atBot atTop :=
    tendsto_const_nhds.add_atTop hexp_top
  have hp : 0 < 1 / (chemotaxisRatio β μ - 1) := one_div_pos.mpr (sub_pos.mpr hd)
  have hrpow : Tendsto (fun ζ ↦
      (1 + Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(1 / (chemotaxisRatio β μ - 1)))) atBot
      (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp hbase_top
  have hfun : prop1V τ β μ c vInf = fun ζ ↦
      vInf * (1 + Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(1 / (chemotaxisRatio β μ - 1))) := by
    ext ζ
    exact prop1V_def τ β μ c vInf ζ
  rw [hfun]
  simpa using (tendsto_const_nhds (x := vInf)).mul hrpow

/-- Right asymptotic limit of the normalized substrate profile:
$\lim_{\zeta \to +\infty} v(\zeta) = v_\infty$. -/
theorem prop1V_tendsto_atTop {τ β μ c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) :
    Tendsto (prop1V τ β μ c vInf) atTop (𝓝 vInf) := by
  have hκ : 0 < 2 * τ * c / μ := by positivity
  have hbase : Tendsto (fun ζ ↦ 1 + Real.exp (-(2 * τ * c / μ) * ζ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_exp_neg_mul_atTop hκ)
  have hrpow : Tendsto (fun ζ ↦
      (1 + Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(1 / (chemotaxisRatio β μ - 1)))) atTop
      (𝓝 ((1 : ℝ) ^ (-(1 / (chemotaxisRatio β μ - 1))))) :=
    hbase.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hrpow
  have hfun : prop1V τ β μ c vInf = fun ζ ↦
      vInf * (1 + Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(1 / (chemotaxisRatio β μ - 1))) := by
    ext ζ
    exact prop1V_def τ β μ c vInf ζ
  rw [hfun]
  simpa using (tendsto_const_nhds (x := vInf)).mul hrpow

end Papers.arxiv_2201_12980.Chemotaxis

end
