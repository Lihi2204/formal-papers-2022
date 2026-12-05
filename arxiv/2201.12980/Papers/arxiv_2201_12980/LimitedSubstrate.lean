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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2201_12980.Operators

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Limited-Substrate Chemotactic Traveling Bands and Discussion

Formalizes Sections 5 (`\label{limited}`) and 6 (`\label{dis}`) of Rahnuma Islam and Akif
Ibraguimov, *Einstein's Brownian motion model for chemotactic system and traveling band*
(`arXiv:2201.12980`), covering exact traveling-band solutions, ODE reduction, uniqueness
classification, asymptotic limits, monotonicity, parameter sensitivity, and asymptotic erratum
verification for limited substrate availability with and without crowd effect.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12980.Chemotaxis`:

- **Limited substrate with crowd effect (Section 5, Theorem 3)**:
  - `limitedC3` (with `_def`, `_apply`), `limitedCrowdU` (with `_def`,
    `_apply`), `limitedCrowdV` (with `_def`, `_apply`).
  - `limitedCrowdU_pos`, `limitedCrowdV_pos`,
    `contDiff_limitedCrowdU`, `contDiff_limitedCrowdV`.
  - `limitedCrowd_isClassical`, `limitedCrowd_isClassical_of_nonneg`,
    `limitedCrowd_isClassical_of_quorum`.
  - `limitedCrowd_tendsto_u_atTop`, `limitedCrowd_tendsto_u_atBot`,
    `limitedCrowd_tendsto_u_atBot_quorum`, `limitedCrowd_tendsto_v_atTop`,
    `limitedCrowd_tendsto_v_atBot`.
  - `strictAnti_limitedCrowdU`, `strictMono_limitedCrowdV`.
  - `limitedCrowd_ode_reduction`, `eq_limitedCrowd_of_isClassical`.
- **Limited substrate without crowd effect (Section 5, Theorem 4)**:
  - `limitedNoCrowdFamilyU` (with `_def`, `_apply`), `limitedNoCrowdU`
    (with `_def`, `_apply`), `limitedNoCrowdV` (with `_def`, `_apply`).
  - `limitedNoCrowdU_eq_family`, `limitedNoCrowdU_eq_limitedCrowdU`,
    `limitedNoCrowdV_eq_limitedCrowdV`.
  - `limitedNoCrowdU_pos`, `limitedNoCrowdV_pos`,
    `contDiff_limitedNoCrowdU`, `contDiff_limitedNoCrowdV`.
  - `limitedNoCrowd_isClassical`, `limitedNoCrowd_isClassical_subcritical`.
  - `limitedNoCrowd_tendsto_u_atTop`, `limitedNoCrowd_tendsto_u_atBot`,
    `limitedNoCrowd_tendsto_u_atBot_eq_div_d`,
    `limitedNoCrowd_tendsto_v_atTop`, `limitedNoCrowd_tendsto_v_atBot`.
  - `strictAnti_limitedNoCrowdU`, `strictMono_limitedNoCrowdV`.
- **Section 6 parameter monotonicity and asymptotic endpoint witness**:
  - `limitedCrowd_atBot_strictAnti_quorum`,
    `limitedNoCrowd_atBot_strictAnti_ratio`.
  - `limitedNoCrowd_u_discrepancy`, `limitedNoCrowd_u_discrepancy_unit`,
    `not_tendsto_limitedNoCrowdU_atBot_zero`.

## Source correspondence

- `chemotaxis.tex` (Sections 5–6, lines 490–720):
  - Eq. `\label{alpha}` ($C_3$): `limitedC3`.
  - Eq. `\label{main-ODE-2-model}`: `limitedCrowd_ode_reduction`.
  - Eq. `\label{lim_neq_u}` and Eq. `\label{lim_neq_v_cond}`: `limitedCrowdU`, `limitedCrowdV`,
    `limitedCrowd_isClassical`, `eq_limitedCrowd_of_isClassical`, and the Section 5 limits
    (lines 570–573).
  - Eq. `\label{ks1_b_soln}`, Eq. `\label{lim_eq_u}`, and Eq. `\label{lim_eq_v}`:
    `limitedNoCrowdFamilyU`, `limitedNoCrowdU`, `limitedNoCrowdV`,
    `limitedNoCrowdU_eq_family`, `limitedNoCrowdU_eq_limitedCrowdU`,
    `limitedNoCrowdV_eq_limitedCrowdV`, `limitedNoCrowd_isClassical`, and the Section 5 limits
    (lines 639–642).
  - Section 6 (`\label{dis}`, lines 692, 707) and Section 5 Remarks (lines 578, 647):
    `limitedCrowd_atBot_strictAnti_quorum`, `limitedNoCrowd_atBot_strictAnti_ratio`,
    `limitedNoCrowd_u_discrepancy`, `limitedNoCrowd_u_discrepancy_unit` (see `README.md`
    Formalization Notes regarding the swapped $\pm\infty$ prose endpoints on line 707).
-/

@[expose] public section

namespace Papers.arxiv_2201_12980.Chemotaxis

open Filter Topology

/-! ### 1. Limited Substrate with Crowd Effect: Profiles and Basic Properties -/

/-- Quadratic coefficient $C_3 = \frac{1}{2}\frac{k}{\tau c^2}(\beta + \gamma \tau)$ in the
reduced traveling-band ODE for limited substrate with crowd effect. -/
noncomputable def limitedC3 (τ β γ k c : ℝ) : ℝ :=
  (1 / 2) * (k / (τ * c ^ 2)) * (β + γ * τ)

/-- Definitional unfolding of `Chemotaxis.limitedC3`. -/
theorem limitedC3_def (τ β γ k c : ℝ) :
    limitedC3 τ β γ k c = (1 / 2) * (k / (τ * c ^ 2)) * (β + γ * τ) :=
  rfl

/-- Evaluation formula for `Chemotaxis.limitedC3`. -/
@[simp, grind =]
theorem limitedC3_apply (τ β γ k c : ℝ) :
    limitedC3 τ β γ k c = (1 / 2) * (k / (τ * c ^ 2)) * (β + γ * τ) :=
  rfl

/-- Traveling-band organism density profile
$u(\zeta) = \frac{2 \tau c^2}{k (\beta + \gamma \tau)}
\left(1 + C_5 e^{\frac{2 \tau c}{\mu}\zeta}\right)^{-1}$ for limited substrate with crowd
effect. -/
noncomputable def limitedCrowdU (τ β μ γ k c C₅ ζ : ℝ) : ℝ :=
  2 * τ * c ^ 2 / (k * (β + γ * τ)) * (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹

/-- Definitional unfolding of `Chemotaxis.limitedCrowdU`. -/
theorem limitedCrowdU_def (τ β μ γ k c C₅ ζ : ℝ) :
    limitedCrowdU τ β μ γ k c C₅ ζ =
      2 * τ * c ^ 2 / (k * (β + γ * τ)) * (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
  rfl

/-- Evaluation formula for `Chemotaxis.limitedCrowdU`. -/
@[simp, grind =]
theorem limitedCrowdU_apply (τ β μ γ k c C₅ ζ : ℝ) :
    limitedCrowdU τ β μ γ k c C₅ ζ =
      2 * τ * c ^ 2 / (k * (β + γ * τ)) * (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
  rfl

/-- Traveling-band substrate concentration profile
$v(\zeta) = v_\infty \left(1 + C_5^{-1} e^{-\frac{2 \tau c}{\mu}\zeta}\right)^{-\frac{\mu}
{\beta + \gamma \tau}}$ for limited substrate with crowd effect. -/
noncomputable def limitedCrowdV (τ β μ γ c C₅ vInf ζ : ℝ) : ℝ :=
  vInf * (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ)))

/-- Definitional unfolding of `Chemotaxis.limitedCrowdV`. -/
theorem limitedCrowdV_def (τ β μ γ c C₅ vInf ζ : ℝ) :
    limitedCrowdV τ β μ γ c C₅ vInf ζ =
      vInf * (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ))) :=
  rfl

/-- Evaluation formula for `Chemotaxis.limitedCrowdV`. -/
@[simp, grind =]
theorem limitedCrowdV_apply (τ β μ γ c C₅ vInf ζ : ℝ) :
    limitedCrowdV τ β μ γ c C₅ vInf ζ =
      vInf * (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ))) :=
  rfl

private lemma limitedC3_pos {τ β γ k c : ℝ} (hτ : 0 < τ) (hk : 0 < k) (hc : 0 < c)
    (hbg : 0 < β + γ * τ) : 0 < limitedC3 τ β γ k c := by
  rw [limitedC3_def]
  positivity

private lemma limitedCrowdU_denom_pos {τ μ c C₅ : ℝ} (hC₅ : 0 < C₅) (ζ : ℝ) :
    0 < 1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ) := by
  positivity

private lemma limitedCrowdV_base_pos {τ μ c C₅ : ℝ} (hC₅ : 0 < C₅) (ζ : ℝ) :
    0 < 1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ) := by
  positivity

private lemma add_crowdCoeff_pos {β γ₀ τ : ℝ} (hβ : 0 < β) (hγ₀ : 0 ≤ γ₀) (hτ : 0 < τ) :
    0 < β + crowdCoeff β γ₀ * τ := by
  rw [crowdCoeff_def]
  have hmul : 0 ≤ β * γ₀ * τ := by positivity
  linarith

private lemma add_crowdCoeff_inv_pos {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    0 < β + crowdCoeff β τ⁻¹ * τ := by
  rw [crowdCoeff_def, mul_assoc, inv_mul_cancel₀ hτ.ne', mul_one]
  linarith

private lemma deriv_eq_mul_of_sub {k c : ℝ} {u v : ℝ → ℝ} (hc : c ≠ 0)
    (h : ∀ ζ, c * deriv v ζ - k * u ζ * v ζ = 0) (ζ : ℝ) :
    deriv v ζ = (k / c) * u ζ * v ζ := by
  have hz : c * deriv v ζ = k * u ζ * v ζ := sub_eq_zero.mp (h ζ)
  field_simp [hc]
  linarith

private lemma const_eq_of_tendsto {f : ℝ → ℝ} {a : ℝ} (hconst : ∀ ζ, f ζ = f 0)
    (htop : Tendsto f atTop (𝓝 a)) : f 0 = a := by
  have hct : Tendsto (fun _ : ℝ ↦ f 0) atTop (𝓝 a) := by
    have hfun : (fun _ : ℝ ↦ f 0) = f := (funext hconst).symm
    rwa [hfun]
  exact tendsto_nhds_unique (tendsto_const_nhds (x := f 0)) hct

/-- Strict positivity of `Chemotaxis.limitedCrowdU` for positive parameters $\tau, k, c, C_5$
and $\beta + \gamma \tau > 0$. -/
theorem limitedCrowdU_pos {τ β μ γ k c C₅ : ℝ}
    (hτ : 0 < τ) (hk : 0 < k) (hc : 0 < c) (hC₅ : 0 < C₅) (hbg : 0 < β + γ * τ) (ζ : ℝ) :
    0 < limitedCrowdU τ β μ γ k c C₅ ζ := by
  rw [limitedCrowdU_def]
  positivity

/-- Strict positivity of `Chemotaxis.limitedCrowdV` for $C_5 > 0$ and $v_\infty > 0$. -/
theorem limitedCrowdV_pos {τ β μ γ c C₅ vInf : ℝ}
    (hC₅ : 0 < C₅) (hvInf : 0 < vInf) (ζ : ℝ) :
    0 < limitedCrowdV τ β μ γ c C₅ vInf ζ := by
  rw [limitedCrowdV_def]
  exact mul_pos hvInf (Real.rpow_pos_of_pos (limitedCrowdV_base_pos hC₅ ζ) _)

/-- Infinite smoothness of `Chemotaxis.limitedCrowdU` when $C_5 > 0$. -/
theorem contDiff_limitedCrowdU {τ β μ γ k c C₅ : ℝ} (hC₅ : 0 < C₅) :
    ContDiff ℝ ⊤ (limitedCrowdU τ β μ γ k c C₅) := by
  have hfn : limitedCrowdU τ β μ γ k c C₅ = fun ζ ↦
      2 * τ * c ^ 2 / (k * (β + γ * τ)) * (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
    funext (limitedCrowdU_def τ β μ γ k c C₅)
  rw [hfn]
  refine contDiff_const.mul (ContDiff.inv ?_ fun ζ ↦ (limitedCrowdU_denom_pos hC₅ ζ).ne')
  exact contDiff_const.add (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))

/-- Infinite smoothness of `Chemotaxis.limitedCrowdV` when $C_5 > 0$. -/
theorem contDiff_limitedCrowdV {τ β μ γ c C₅ vInf : ℝ} (hC₅ : 0 < C₅) :
    ContDiff ℝ ⊤ (limitedCrowdV τ β μ γ c C₅ vInf) := by
  have hfn : limitedCrowdV τ β μ γ c C₅ vInf = fun ζ ↦
      vInf * (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ))) :=
    funext (limitedCrowdV_def τ β μ γ c C₅ vInf)
  rw [hfn]
  refine contDiff_const.mul (ContDiff.rpow_const_of_ne ?_ fun ζ ↦
    (limitedCrowdV_base_pos hC₅ ζ).ne')
  exact contDiff_const.add (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))

/-! ### 2. Limited Substrate with Crowd Effect: Classical Solution, Limits, and Monotonicity -/

private lemma hasDerivAt_limitedCrowdU {τ β μ γ k c C₅ : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hC₅ : 0 < C₅) (ζ : ℝ) :
    HasDerivAt (limitedCrowdU τ β μ γ k c C₅)
      (-(2 * τ * c / μ) * limitedCrowdU τ β μ γ k c C₅ ζ +
        (2 * τ * c / μ) * limitedC3 τ β γ k c * (limitedCrowdU τ β μ γ k c C₅ ζ) ^ 2) ζ := by
  have hexp : HasDerivAt (fun z ↦ 1 + C₅ * Real.exp ((2 * τ * c / μ) * z))
      (C₅ * (Real.exp ((2 * τ * c / μ) * ζ) * (2 * τ * c / μ))) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (2 * τ * c / μ)).exp.const_mul C₅ |>.const_add 1
  have hinv : HasDerivAt (limitedCrowdU τ β μ γ k c C₅)
      (2 * τ * c ^ 2 / (k * (β + γ * τ)) *
        (-(C₅ * (Real.exp ((2 * τ * c / μ) * ζ) * (2 * τ * c / μ))) /
          (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ)) ^ 2)) ζ :=
    (hexp.inv (limitedCrowdU_denom_pos hC₅ ζ).ne').const_mul (2 * τ * c ^ 2 / (k * (β + γ * τ)))
  convert hinv using 1
  rw [limitedCrowdU_def, limitedC3_def]
  have hd : 1 + C₅ * Real.exp (2 * τ * c / μ * ζ) ≠ 0 :=
    (limitedCrowdU_denom_pos hC₅ ζ).ne'
  field_simp [hτ.ne', hμ.ne', hk.ne', hc.ne', hd]
  ring

private lemma hasDerivAt_limitedCrowdV {τ β μ γ c C₅ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) (hC₅ : 0 < C₅) (ζ : ℝ) :
    HasDerivAt (limitedCrowdV τ β μ γ c C₅ vInf)
      ((2 * τ * c / (β + γ * τ)) * (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹ *
        limitedCrowdV τ β μ γ c C₅ vInf ζ) ζ := by
  have hexp : HasDerivAt (fun z ↦ 1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * z))
      (C₅⁻¹ * (Real.exp (-(2 * τ * c / μ) * ζ) * -(2 * τ * c / μ))) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (-(2 * τ * c / μ))).exp.const_mul C₅⁻¹ |>.const_add 1
  have hrpow : HasDerivAt (limitedCrowdV τ β μ γ c C₅ vInf)
      (vInf * (C₅⁻¹ * (Real.exp (-(2 * τ * c / μ) * ζ) * -(2 * τ * c / μ)) *
        (-(μ / (β + γ * τ))) *
        (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ)) - 1))) ζ :=
    (hexp.rpow_const (p := -(μ / (β + γ * τ)))
      (Or.inl (limitedCrowdV_base_pos hC₅ ζ).ne')).const_mul vInf
  convert hrpow using 1
  rw [limitedCrowdV_def]
  have hg : 0 < 1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ) :=
    limitedCrowdV_base_pos hC₅ ζ
  have hpow : (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ)) - 1) =
      (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ))) *
        (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ))⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hg, Real.rpow_neg_one]
  rw [hpow, show -(2 * τ * c / μ) * ζ = -((2 * τ * c / μ) * ζ) by ring, Real.exp_neg]
  have hden1 : 1 + C₅ * Real.exp (2 * τ * c / μ * ζ) ≠ 0 :=
    (limitedCrowdU_denom_pos hC₅ ζ).ne'
  have hden2 : 1 + C₅⁻¹ * (Real.exp (2 * τ * c / μ * ζ))⁻¹ ≠ 0 := by
    simpa [show -(2 * τ * c / μ) * ζ = -((2 * τ * c / μ) * ζ) by ring, Real.exp_neg] using hg.ne'
  have hexp_ne : Real.exp (2 * τ * c / μ * ζ) ≠ 0 := Real.exp_ne_zero _
  field_simp [hτ.ne', hμ.ne', hc.ne', hC₅.ne', hden1, hden2, hexp_ne]
  ring

/-- Classical traveling-band solution verification for the limited-substrate chemotactic system
with crowd effect: `(limitedCrowdU, limitedCrowdV)` solves
`IsClassicalLimitedChemotaxis` for all positive $\tau, \mu, k, c, C_5, v_\infty$ and
$\beta + \gamma \tau > 0$. -/
theorem limitedCrowd_isClassical {τ β μ γ k c C₅ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c)
    (hC₅ : 0 < C₅) (hvInf : 0 < vInf) (hbg : 0 < β + γ * τ) :
    IsClassicalLimitedChemotaxis τ β μ γ k
      (travelingWave (limitedCrowdU τ β μ γ k c C₅) c)
      (travelingWave (limitedCrowdV τ β μ γ c C₅ vInf) c) := by
  let uProf := limitedCrowdU τ β μ γ k c C₅
  let vProf := limitedCrowdV τ β μ γ c C₅ vInf
  have hu_c2 : ContDiff ℝ 2 uProf := (contDiff_limitedCrowdU hC₅).of_le le_top
  have hv_c2 : ContDiff ℝ 2 vProf := (contDiff_limitedCrowdV hC₅).of_le le_top
  have hu_pos : ∀ ζ, 0 < uProf ζ := limitedCrowdU_pos hτ hk hc hC₅ hbg
  have hv_pos : ∀ ζ, 0 < vProf ζ := limitedCrowdV_pos hC₅ hvInf
  rw [isClassicalLimitedChemotaxis_travelingWave_iff hc hu_c2 hv_c2 hu_pos hv_pos]
  have hdu : ∀ ζ, deriv uProf ζ = -(2 * τ * c / μ) * uProf ζ +
      (2 * τ * c / μ) * limitedC3 τ β γ k c * (uProf ζ) ^ 2 :=
    fun ζ ↦ (hasDerivAt_limitedCrowdU hτ hμ hk hc hC₅ ζ).deriv
  have hddu : ∀ ζ, deriv (deriv uProf) ζ = -(2 * τ * c / μ) * deriv uProf ζ +
      (2 * τ * c / μ) * limitedC3 τ β γ k c * (2 * uProf ζ * deriv uProf ζ) := by
    intro ζ
    have hfun : deriv uProf = fun z ↦ -(2 * τ * c / μ) * uProf z +
        (2 * τ * c / μ) * limitedC3 τ β γ k c * (uProf z) ^ 2 := funext hdu
    have hu_d : HasDerivAt uProf (deriv uProf ζ) ζ :=
      (hasDerivAt_limitedCrowdU hτ hμ hk hc hC₅ ζ).differentiableAt.hasDerivAt
    have hpow := (hu_d.pow 2).const_mul ((2 * τ * c / μ) * limitedC3 τ β γ k c)
    have hlin := hu_d.const_mul (-(2 * τ * c / μ))
    have hcomb : HasDerivAt (fun z ↦ -(2 * τ * c / μ) * uProf z +
        (2 * τ * c / μ) * limitedC3 τ β γ k c * (uProf z) ^ 2)
        (-(2 * τ * c / μ) * deriv uProf ζ +
          (2 * τ * c / μ) * limitedC3 τ β γ k c * (↑2 * uProf ζ ^ (2 - 1) * deriv uProf ζ))
        ζ := hlin.add hpow
    have hcomb_eq : deriv (fun z ↦ -(2 * τ * c / μ) * uProf z +
        (2 * τ * c / μ) * limitedC3 τ β γ k c * (uProf z) ^ 2) ζ =
        -(2 * τ * c / μ) * deriv uProf ζ +
        (2 * τ * c / μ) * limitedC3 τ β γ k c * (2 * uProf ζ * deriv uProf ζ) := by
      rw [hcomb.deriv]
      ring
    rw [← hcomb_eq, ← hfun]
  have hdv : ∀ ζ, c * deriv vProf ζ - k * uProf ζ * vProf ζ = 0 := by
    intro ζ
    rw [(hasDerivAt_limitedCrowdV hτ hμ hc hC₅ ζ).deriv]
    change c * ((2 * τ * c / (β + γ * τ)) * (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹ *
        vProf ζ) - k * limitedCrowdU τ β μ γ k c C₅ ζ * vProf ζ = 0
    rw [limitedCrowdU_def]
    field_simp [hk.ne', hbg.ne']
    ring
  have hlog : ∀ ζ, deriv (fun z ↦ Real.log (vProf z)) ζ = (k / c) * uProf ζ := by
    intro ζ
    have hv_d : DifferentiableAt ℝ vProf ζ :=
      (hasDerivAt_limitedCrowdV hτ hμ hc hC₅ ζ).differentiableAt
    rw [deriv.log hv_d (hv_pos ζ).ne', deriv_eq_mul_of_sub hc.ne' hdv ζ]
    field_simp [(hv_pos ζ).ne']
  have hdlog : ∀ ζ, deriv (deriv (fun z ↦ Real.log (vProf z))) ζ = (k / c) * deriv uProf ζ := by
    intro ζ
    have hfun : (deriv fun z ↦ Real.log (vProf z)) = fun z ↦ (k / c) * uProf z := funext hlog
    rw [hfun]
    have hu_d : DifferentiableAt ℝ uProf ζ :=
      (hasDerivAt_limitedCrowdU hτ hμ hk hc hC₅ ζ).differentiableAt
    exact deriv_const_mul (k / c) hu_d
  refine ⟨fun ζ ↦ ?_, hdv⟩
  rw [hlog ζ, hdlog ζ, hddu ζ, limitedC3_def]
  field_simp [hτ.ne', hμ.ne', hk.ne', hc.ne', hbg.ne']
  ring

/-- Specialization of `Chemotaxis.limitedCrowd_isClassical` when $\beta > 0$ and $\gamma \ge 0$. -/
theorem limitedCrowd_isClassical_of_nonneg {τ β μ γ k c C₅ vInf : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hk : 0 < k) (hc : 0 < c)
    (hC₅ : 0 < C₅) (hvInf : 0 < vInf) :
    IsClassicalLimitedChemotaxis τ β μ γ k
      (travelingWave (limitedCrowdU τ β μ γ k c C₅) c)
      (travelingWave (limitedCrowdV τ β μ γ c C₅ vInf) c) :=
  limitedCrowd_isClassical hτ hμ hk hc hC₅ hvInf (by nlinarith)

/-- Specialization of `Chemotaxis.limitedCrowd_isClassical` to the quorum parameterization
$\gamma = \beta \gamma_0$ with $\beta > 0$ and $\gamma_0 \ge 0$. -/
theorem limitedCrowd_isClassical_of_quorum {τ β μ γ γ₀ k c C₅ vInf : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hγ₀ : 0 ≤ γ₀) (hγ : γ = crowdCoeff β γ₀)
    (hk : 0 < k) (hc : 0 < c) (hC₅ : 0 < C₅) (hvInf : 0 < vInf) :
    IsClassicalLimitedChemotaxis τ β μ γ k
      (travelingWave (limitedCrowdU τ β μ γ k c C₅) c)
      (travelingWave (limitedCrowdV τ β μ γ c C₅ vInf) c) :=
  limitedCrowd_isClassical hτ hμ hk hc hC₅ hvInf
    (hγ ▸ add_crowdCoeff_pos hβ hγ₀ hτ)

private lemma tendsto_exp_rate_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ζ ↦ Real.exp (r * ζ)) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id)

private lemma tendsto_exp_rate_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ζ ↦ Real.exp (r * ζ)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hr).mpr tendsto_id)

private lemma tendsto_exp_neg_rate_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ζ ↦ Real.exp (-r * ζ)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hr)).mpr tendsto_id)

private lemma tendsto_exp_neg_rate_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ζ ↦ Real.exp (-r * ζ)) atBot atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_neg (neg_lt_zero.mpr hr)).mpr tendsto_id)

/-- Far-ahead ($\zeta \to +\infty$) limit $\lim_{\zeta \to \infty} u(\zeta) = 0$ for
`Chemotaxis.limitedCrowdU`. -/
theorem limitedCrowd_tendsto_u_atTop {τ β μ γ k c C₅ : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) (hC₅ : 0 < C₅) :
    Tendsto (limitedCrowdU τ β μ γ k c C₅) atTop (𝓝 0) := by
  have hr : 0 < 2 * τ * c / μ := by positivity
  have hden : Tendsto (fun ζ ↦ 1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ)) atTop atTop :=
    tendsto_const_nhds.add_atTop ((tendsto_exp_rate_atTop hr).const_mul_atTop hC₅)
  have hinv : Tendsto (fun ζ ↦ (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hfn : limitedCrowdU τ β μ γ k c C₅ = fun ζ ↦
      2 * τ * c ^ 2 / (k * (β + γ * τ)) * (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
    funext (limitedCrowdU_def τ β μ γ k c C₅)
  rw [hfn]
  simpa using hinv.const_mul (2 * τ * c ^ 2 / (k * (β + γ * τ)))

/-- Far-behind ($\zeta \to -\infty$) limit
$\lim_{\zeta \to -\infty} u(\zeta) = \frac{2 \tau c^2}{k (\beta + \gamma \tau)}$ for
`Chemotaxis.limitedCrowdU`. -/
theorem limitedCrowd_tendsto_u_atBot {τ β μ γ k c C₅ : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) :
    Tendsto (limitedCrowdU τ β μ γ k c C₅) atBot
      (𝓝 (2 * τ * c ^ 2 / (k * (β + γ * τ)))) := by
  have hr : 0 < 2 * τ * c / μ := by positivity
  have hden : Tendsto (fun ζ ↦ 1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ)) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_exp_rate_atBot hr).const_mul C₅)
  have hinv : Tendsto (fun ζ ↦ (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹) atBot (𝓝 1) := by
    simpa using hden.inv₀ one_ne_zero
  have hfn : limitedCrowdU τ β μ γ k c C₅ = fun ζ ↦
      2 * τ * c ^ 2 / (k * (β + γ * τ)) * (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
    funext (limitedCrowdU_def τ β μ γ k c C₅)
  rw [hfn]
  simpa using hinv.const_mul (2 * τ * c ^ 2 / (k * (β + γ * τ)))

/-- Quorum-rate form of the $\zeta \to -\infty$ limit of `Chemotaxis.limitedCrowdU`: when
$\gamma = \beta \gamma_0$, $\lim_{\zeta \to -\infty} u(\zeta) =
\frac{2 \tau c^2 k^{-1} \beta^{-1}}{1 + \gamma_0 \tau}$. -/
theorem limitedCrowd_tendsto_u_atBot_quorum {τ β μ γ γ₀ k c C₅ : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c)
    (hγ₀ : 0 ≤ γ₀) (hγ : γ = crowdCoeff β γ₀) :
    Tendsto (limitedCrowdU τ β μ γ k c C₅) atBot
      (𝓝 (2 * τ * c ^ 2 * k⁻¹ * β⁻¹ / (1 + γ₀ * τ))) := by
  have hlim : Tendsto (limitedCrowdU τ β μ γ k c C₅) atBot
      (𝓝 (2 * τ * c ^ 2 / (k * (β + γ * τ)))) :=
    limitedCrowd_tendsto_u_atBot hτ hμ hc
  have h1γ : 1 + γ₀ * τ ≠ 0 := by nlinarith
  have heq : 2 * τ * c ^ 2 / (k * (β + γ * τ)) = 2 * τ * c ^ 2 * k⁻¹ * β⁻¹ / (1 + γ₀ * τ) := by
    rw [hγ, crowdCoeff_def]
    field_simp [hk.ne', hβ.ne', h1γ]
  rwa [heq] at hlim

/-- Far-ahead ($\zeta \to +\infty$) limit $\lim_{\zeta \to \infty} v(\zeta) = v_\infty$ for
`Chemotaxis.limitedCrowdV`. -/
theorem limitedCrowd_tendsto_v_atTop {τ β μ γ c C₅ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) :
    Tendsto (limitedCrowdV τ β μ γ c C₅ vInf) atTop (𝓝 vInf) := by
  have hr : 0 < 2 * τ * c / μ := by positivity
  have hbase : Tendsto (fun ζ ↦ 1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_exp_neg_rate_atTop hr).const_mul C₅⁻¹)
  have hpow : Tendsto
      (fun ζ ↦ (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ))))
      atTop (𝓝 1) := by
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  have hfn : limitedCrowdV τ β μ γ c C₅ vInf = fun ζ ↦
      vInf * (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ))) :=
    funext (limitedCrowdV_def τ β μ γ c C₅ vInf)
  rw [hfn]
  simpa using hpow.const_mul vInf

/-- Far-behind ($\zeta \to -\infty$) limit $\lim_{\zeta \to -\infty} v(\zeta) = 0$ for
`Chemotaxis.limitedCrowdV`. -/
theorem limitedCrowd_tendsto_v_atBot {τ β μ γ c C₅ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) (hC₅ : 0 < C₅) (hbg : 0 < β + γ * τ) :
    Tendsto (limitedCrowdV τ β μ γ c C₅ vInf) atBot (𝓝 0) := by
  have hr : 0 < 2 * τ * c / μ := by positivity
  have hbase : Tendsto (fun ζ ↦ 1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) atBot atTop :=
    tendsto_const_nhds.add_atTop ((tendsto_exp_neg_rate_atBot hr).const_mul_atTop (inv_pos.mpr hC₅))
  have hpow : Tendsto
      (fun ζ ↦ (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ))))
      atBot (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos hμ hbg)).comp hbase
  have hfn : limitedCrowdV τ β μ γ c C₅ vInf = fun ζ ↦
      vInf * (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ)) ^ (-(μ / (β + γ * τ))) :=
    funext (limitedCrowdV_def τ β μ γ c C₅ vInf)
  rw [hfn]
  simpa using hpow.const_mul vInf

/-- Strict antitonicity of `Chemotaxis.limitedCrowdU` for positive parameters $\tau, \mu, k, c,
C_5$ and $\beta + \gamma \tau > 0$. -/
theorem strictAnti_limitedCrowdU {τ β μ γ k c C₅ : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c)
    (hC₅ : 0 < C₅) (hbg : 0 < β + γ * τ) :
    StrictAnti (limitedCrowdU τ β μ γ k c C₅) := by
  intro ζ₁ ζ₂ hζ
  rw [limitedCrowdU_def, limitedCrowdU_def]
  have hexp : Real.exp ((2 * τ * c / μ) * ζ₁) < Real.exp ((2 * τ * c / μ) * ζ₂) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hζ (by positivity))
  have hden : 1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ₁) <
      1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ₂) := by
    have hmul : C₅ * Real.exp ((2 * τ * c / μ) * ζ₁) <
        C₅ * Real.exp ((2 * τ * c / μ) * ζ₂) := mul_lt_mul_of_pos_left hexp hC₅
    linarith
  have hinv : (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ₂))⁻¹ <
      (1 + C₅ * Real.exp ((2 * τ * c / μ) * ζ₁))⁻¹ :=
    inv_strictAnti₀ (limitedCrowdU_denom_pos hC₅ ζ₁) hden
  exact mul_lt_mul_of_pos_left hinv (by positivity)

/-- Strict monotonicity of `Chemotaxis.limitedCrowdV` for positive parameters $\tau, \mu, c, C_5,
v_\infty$ and $\beta + \gamma \tau > 0$. -/
theorem strictMono_limitedCrowdV {τ β μ γ c C₅ vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hc : 0 < c) (hC₅ : 0 < C₅) (hvInf : 0 < vInf)
    (hbg : 0 < β + γ * τ) :
    StrictMono (limitedCrowdV τ β μ γ c C₅ vInf) := by
  intro ζ₁ ζ₂ hζ
  rw [limitedCrowdV_def, limitedCrowdV_def]
  have hexp : Real.exp (-(2 * τ * c / μ) * ζ₂) < Real.exp (-(2 * τ * c / μ) * ζ₁) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hζ (neg_lt_zero.mpr (by positivity)))
  have hbase : 1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ₂) <
      1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ₁) := by
    have hmul : C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ₂) <
        C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ₁) := mul_lt_mul_of_pos_left hexp (inv_pos.mpr hC₅)
    linarith
  have hpow : (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ₁)) ^ (-(μ / (β + γ * τ))) <
      (1 + C₅⁻¹ * Real.exp (-(2 * τ * c / μ) * ζ₂)) ^ (-(μ / (β + γ * τ))) :=
    Real.rpow_lt_rpow_of_neg (limitedCrowdV_base_pos hC₅ ζ₂) hbase
      (neg_lt_zero.mpr (div_pos hμ hbg))
  exact mul_lt_mul_of_pos_left hpow hvInf

/-! ### 3. Limited Substrate with Crowd Effect: ODE Reduction and Classification -/

/-- Second-order ODE reduction for any positive $C^2$ traveling-band solution of the
limited-substrate chemotactic system with crowd effect. -/
theorem limitedCrowd_ode_reduction {τ β μ γ k c : ℝ} {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalLimitedChemotaxis τ β μ γ k
      (travelingWave uProf c) (travelingWave vProf c)) (ζ : ℝ) :
    deriv uProf ζ - limitedC3 τ β γ k c * deriv (fun s ↦ (uProf s) ^ 2) ζ +
      (μ / (2 * τ * c)) * deriv (deriv uProf) ζ = 0 := by
  rw [isClassicalLimitedChemotaxis_travelingWave_iff hc hu hv hu_pos hv_pos] at hsol
  obtain ⟨hcell, hsub⟩ := hsol
  have hu_diff : Differentiable ℝ uProf := hu.differentiable (by norm_num)
  have hv_diff : Differentiable ℝ vProf := hv.differentiable (by norm_num)
  have hlog : ∀ z, deriv (fun w ↦ Real.log (vProf w)) z = (k / c) * uProf z := by
    intro z
    rw [deriv.log (hv_diff z) (hv_pos z).ne', deriv_eq_mul_of_sub hc.ne' hsub z]
    field_simp [(hv_pos z).ne']
  have hdlog : deriv (deriv (fun w ↦ Real.log (vProf w))) ζ = (k / c) * deriv uProf ζ := by
    have hfun : (deriv fun w ↦ Real.log (vProf w)) = fun z ↦ (k / c) * uProf z := funext hlog
    rw [hfun]
    exact deriv_const_mul (k / c) (hu_diff ζ)
  have hsq : deriv (fun s ↦ (uProf s) ^ 2) ζ = 2 * uProf ζ * deriv uProf ζ := by
    have hp := ((hu_diff ζ).hasDerivAt.pow 2).deriv
    change deriv (fun s ↦ (uProf s) ^ 2) ζ = ↑2 * uProf ζ ^ (2 - 1) * deriv uProf ζ at hp
    simpa [pow_one] using hp
  have hcζ := hcell ζ
  rw [hlog ζ, hdlog] at hcζ
  rw [hsq, limitedC3_def]
  have hscale : (τ * c)⁻¹ * (τ * c * deriv uProf ζ -
      β * ((k / c) * uProf ζ) * deriv uProf ζ + (μ / 2) * deriv (deriv uProf) ζ -
      τ * γ * uProf ζ * ((k / c) * deriv uProf ζ)) = 0 := by
    rw [hcζ, mul_zero]
  rw [← hscale]
  field_simp [hτ.ne', hc.ne']
  ring

/-- Classification theorem for positive $C^2$ traveling-band solutions of the limited-substrate
chemotactic system with crowd effect: every solution satisfying the far-ahead boundary conditions
$u_{\mathrm{prof}}(\zeta) \to 0$, $u_{\mathrm{prof}}'(\zeta) \to 0$, and
$v_{\mathrm{prof}}(\zeta) \to v_\infty$ as $\zeta \to \infty$ coincides with
`(limitedCrowdU τ β μ γ k c C₅, limitedCrowdV τ β μ γ c C₅ vInf)` for some positive
constant $C_5 > 0$. -/
theorem eq_limitedCrowd_of_isClassical {τ β μ γ k c vInf : ℝ} {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c)
    (hvInf : 0 < vInf) (hbg : 0 < β + γ * τ)
    (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalLimitedChemotaxis τ β μ γ k
      (travelingWave uProf c) (travelingWave vProf c))
    (hu_top : Tendsto uProf atTop (𝓝 0))
    (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) :
    ∃ C₅ > 0, uProf = limitedCrowdU τ β μ γ k c C₅ ∧
      vProf = limitedCrowdV τ β μ γ c C₅ vInf := by
  have hu_diff : Differentiable ℝ uProf := hu.differentiable (by norm_num)
  have hu'_diff : Differentiable ℝ (deriv uProf) := hu.differentiable_deriv_two
  have hv_diff : Differentiable ℝ vProf := hv.differentiable (by norm_num)
  let C₃ := limitedC3 τ β γ k c
  have hC₃_pos : 0 < C₃ := limitedC3_pos hτ hk hc hbg
  let I : ℝ → ℝ := fun ζ ↦
    uProf ζ - C₃ * (uProf ζ) ^ 2 + (μ / (2 * τ * c)) * deriv uProf ζ
  have hI_deriv : ∀ ζ, HasDerivAt I (deriv uProf ζ - C₃ * deriv (fun s ↦ (uProf s) ^ 2) ζ +
      (μ / (2 * τ * c)) * deriv (deriv uProf) ζ) ζ := by
    intro ζ
    have hsq := ((hu_diff ζ).hasDerivAt.pow 2).const_mul C₃
    have hsq_eq : C₃ * deriv (fun s ↦ (uProf s) ^ 2) ζ =
        C₃ * (↑2 * uProf ζ ^ (2 - 1) * deriv uProf ζ) := by
      have hp := ((hu_diff ζ).hasDerivAt.pow 2).deriv
      change deriv (fun s ↦ (uProf s) ^ 2) ζ = ↑2 * uProf ζ ^ (2 - 1) * deriv uProf ζ at hp
      rw [hp]
    rw [hsq_eq]
    exact ((hu_diff ζ).hasDerivAt.sub hsq).add ((hu'_diff ζ).hasDerivAt.const_mul _)
  have hI_diff : Differentiable ℝ I :=
    fun ζ ↦ (hI_deriv ζ).differentiableAt
  have hI_zero : ∀ ζ, deriv I ζ = 0 := fun ζ ↦ by
    rw [(hI_deriv ζ).deriv]
    exact limitedCrowd_ode_reduction hτ hc hu hv hu_pos hv_pos hsol ζ
  have hI_const : ∀ ζ, I ζ = I 0 := fun ζ ↦ is_const_of_deriv_eq_zero hI_diff hI_zero ζ 0
  have hI_top : Tendsto I atTop (𝓝 0) := by
    simpa [I] using (hu_top.sub ((hu_top.pow 2).const_mul C₃)).add
      (hu'_top.const_mul (μ / (2 * τ * c)))
  have hI0 : I 0 = 0 := const_eq_of_tendsto hI_const hI_top
  have hfirst : ∀ ζ, deriv uProf ζ =
      -(2 * τ * c / μ) * uProf ζ + (2 * τ * c / μ) * C₃ * (uProf ζ) ^ 2 := by
    intro ζ
    have hz := (hI_const ζ).trans hI0
    dsimp [I] at hz
    field_simp [hτ.ne', hμ.ne', hc.ne'] at hz ⊢
    linarith
  let a := 2 * τ * c / μ
  let y : ℝ → ℝ := fun ζ ↦ Real.exp (-a * ζ) * ((uProf ζ)⁻¹ - C₃)
  have hy_deriv : ∀ ζ, HasDerivAt y 0 ζ := by
    intro ζ
    have hexp : HasDerivAt (fun z ↦ Real.exp (-a * z)) (Real.exp (-a * ζ) * (-a)) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (-a)).exp
    have hinv : HasDerivAt (fun z ↦ (uProf z)⁻¹ - C₃)
        (-(deriv uProf ζ) / (uProf ζ) ^ 2) ζ := by
      simpa using ((hu_diff ζ).hasDerivAt.inv (hu_pos ζ).ne').sub_const C₃
    convert hexp.mul hinv using 1
    rw [hfirst ζ]
    dsimp [a]
    field_simp [(hu_pos ζ).ne', hμ.ne']
    ring
  have hy_diff : Differentiable ℝ y := fun ζ ↦ (hy_deriv ζ).differentiableAt
  have hy_const : ∀ ζ, y ζ = y 0 :=
    fun ζ ↦ is_const_of_deriv_eq_zero hy_diff (fun z ↦ (hy_deriv z).deriv) ζ 0
  have hK_pos : 0 < y 0 := by
    obtain ⟨ζ₀, hζ₀⟩ := (hu_top.eventually (gt_mem_nhds (inv_pos.mpr hC₃_pos))).exists
    have hinv_lt : C₃ < (uProf ζ₀)⁻¹ := by
      simpa [inv_inv] using inv_strictAnti₀ (hu_pos ζ₀) hζ₀
    rw [← hy_const ζ₀]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hinv_lt)
  let C₅ := C₃⁻¹ * y 0
  have hC₅_pos : 0 < C₅ := mul_pos (inv_pos.mpr hC₃_pos) hK_pos
  have hu_eq : uProf = limitedCrowdU τ β μ γ k c C₅ := by
    funext ζ
    have hyζ := hy_const ζ
    dsimp [y] at hyζ
    have hprod : Real.exp (a * ζ) * Real.exp (-a * ζ) = 1 := by
      rw [← Real.exp_add, show a * ζ + -a * ζ = 0 by ring, Real.exp_zero]
    have hinv_eq : (uProf ζ)⁻¹ = C₃ * (1 + C₅ * Real.exp (a * ζ)) := by
      have hsub_eq : (uProf ζ)⁻¹ - C₃ = y 0 * Real.exp (a * ζ) := by
        calc (uProf ζ)⁻¹ - C₃
            = (Real.exp (a * ζ) * Real.exp (-a * ζ)) * ((uProf ζ)⁻¹ - C₃) := by rw [hprod, one_mul]
          _ = Real.exp (a * ζ) * (Real.exp (-a * ζ) * ((uProf ζ)⁻¹ - C₃)) := by ring
          _ = Real.exp (a * ζ) * y 0 := by rw [hyζ]
          _ = y 0 * Real.exp (a * ζ) := by ring
      dsimp [C₅]
      rw [show (uProf ζ)⁻¹ = C₃ + ((uProf ζ)⁻¹ - C₃) by ring, hsub_eq]
      field_simp [hC₃_pos.ne']
    calc uProf ζ = ((uProf ζ)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (C₃ * (1 + C₅ * Real.exp (a * ζ)))⁻¹ := by rw [hinv_eq]
      _ = limitedCrowdU τ β μ γ k c C₅ ζ := by
        rw [limitedCrowdU_def]
        dsimp [C₃, a]
        have hden : 1 + C₅ * Real.exp (2 * τ * c / μ * ζ) ≠ 0 :=
          (limitedCrowdU_denom_pos hC₅_pos ζ).ne'
        field_simp [hτ.ne', hk.ne', hc.ne', hbg.ne', hden]
  let v₀ := limitedCrowdV τ β μ γ c C₅ vInf
  have hv₀_pos : ∀ ζ, 0 < v₀ ζ := limitedCrowdV_pos hC₅_pos hvInf
  have hv₀_c2 : ContDiff ℝ 2 v₀ := (contDiff_limitedCrowdV hC₅_pos).of_le le_top
  have hv₀_diff : Differentiable ℝ v₀ := hv₀_c2.differentiable (by norm_num)
  have hu_c2 : ContDiff ℝ 2 (limitedCrowdU τ β μ γ k c C₅) :=
    (contDiff_limitedCrowdU hC₅_pos).of_le le_top
  have hsol_sub : ∀ ζ, c * deriv vProf ζ - k * uProf ζ * vProf ζ = 0 :=
    ((isClassicalLimitedChemotaxis_travelingWave_iff hc hu hv hu_pos hv_pos).mp hsol).2
  have hsol₀_sub : ∀ ζ, c * deriv v₀ ζ - k * uProf ζ * v₀ ζ = 0 := by
    have hcl := limitedCrowd_isClassical hτ hμ hk hc hC₅_pos hvInf hbg
    rw [isClassicalLimitedChemotaxis_travelingWave_iff hc hu_c2 hv₀_c2
      (limitedCrowdU_pos hτ hk hc hC₅_pos hbg) hv₀_pos] at hcl
    intro ζ
    simpa [hu_eq] using hcl.2 ζ
  let r : ℝ → ℝ := fun ζ ↦ vProf ζ / v₀ ζ
  have hr_deriv : ∀ ζ, HasDerivAt r 0 ζ := by
    intro ζ
    convert (hv_diff ζ).hasDerivAt.div (hv₀_diff ζ).hasDerivAt (hv₀_pos ζ).ne' using 1
    rw [deriv_eq_mul_of_sub hc.ne' hsol_sub ζ, deriv_eq_mul_of_sub hc.ne' hsol₀_sub ζ]
    field_simp [(hv₀_pos ζ).ne']
    ring
  have hr_diff : Differentiable ℝ r := fun ζ ↦ (hr_deriv ζ).differentiableAt
  have hr_const : ∀ ζ, r ζ = r 0 :=
    fun ζ ↦ is_const_of_deriv_eq_zero hr_diff (fun z ↦ (hr_deriv z).deriv) ζ 0
  have hr_top : Tendsto r atTop (𝓝 1) := by
    have hv₀_top : Tendsto v₀ atTop (𝓝 vInf) := limitedCrowd_tendsto_v_atTop hτ hμ hc
    have hdiv : Tendsto (fun ζ ↦ vProf ζ / v₀ ζ) atTop (𝓝 (vInf / vInf)) :=
      hv_top.div hv₀_top hvInf.ne'
    rwa [div_self hvInf.ne'] at hdiv
  have hr0 : r 0 = 1 := const_eq_of_tendsto hr_const hr_top
  have hv_eq : vProf = v₀ := by
    funext ζ
    exact eq_of_div_eq_one ((hr_const ζ).trans hr0)
  exact ⟨C₅, hC₅_pos, hu_eq, hv_eq⟩

/-! ### 4. Limited Substrate without Crowd Effect (Theorem 4) -/

/-- General one-parameter traveling-band family
$u(\zeta) = \left(\frac{\beta k}{\tau c^2} + C_8 e^{\frac{2 \tau c}{\mu}\zeta}\right)^{-1}$
for limited substrate without crowd effect (`\label{ks1_b_soln}`). -/
noncomputable def limitedNoCrowdFamilyU (τ β μ k c C₈ ζ : ℝ) : ℝ :=
  (β * k / (τ * c ^ 2) + C₈ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹

/-- Definitional unfolding of `Chemotaxis.limitedNoCrowdFamilyU`. -/
theorem limitedNoCrowdFamilyU_def (τ β μ k c C₈ ζ : ℝ) :
    limitedNoCrowdFamilyU τ β μ k c C₈ ζ =
      (β * k / (τ * c ^ 2) + C₈ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
  rfl

/-- Evaluation formula for `Chemotaxis.limitedNoCrowdFamilyU`. -/
@[simp, grind =]
theorem limitedNoCrowdFamilyU_apply (τ β μ k c C₈ ζ : ℝ) :
    limitedNoCrowdFamilyU τ β μ k c C₈ ζ =
      (β * k / (τ * c ^ 2) + C₈ * Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
  rfl

/-- Normalized traveling-band organism density profile
$u(\zeta) = 2 \tau c^2 k^{-1} \mu^{-1} \left(\frac{2\beta}{\mu} +
e^{\frac{2\tau c}{\mu}\zeta}\right)^{-1}$ for limited substrate without crowd effect
(`\label{lim_eq_u}`). -/
noncomputable def limitedNoCrowdU (τ β μ k c ζ : ℝ) : ℝ :=
  2 * τ * c ^ 2 * k⁻¹ * μ⁻¹ * (2 * β / μ + Real.exp ((2 * τ * c / μ) * ζ))⁻¹

/-- Definitional unfolding of `Chemotaxis.limitedNoCrowdU`. -/
theorem limitedNoCrowdU_def (τ β μ k c ζ : ℝ) :
    limitedNoCrowdU τ β μ k c ζ =
      2 * τ * c ^ 2 * k⁻¹ * μ⁻¹ * (2 * β / μ + Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
  rfl

/-- Evaluation formula for `Chemotaxis.limitedNoCrowdU`. -/
@[simp, grind =]
theorem limitedNoCrowdU_apply (τ β μ k c ζ : ℝ) :
    limitedNoCrowdU τ β μ k c ζ =
      2 * τ * c ^ 2 * k⁻¹ * μ⁻¹ * (2 * β / μ + Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
  rfl

/-- Normalized traveling-band substrate concentration profile
$v(\zeta) = v_\infty \left(\frac{2\beta}{\mu} e^{-\frac{2\tau c}{\mu}\zeta} + 1\right)^
{-\frac{1}{2\beta/\mu}}$ for limited substrate without crowd effect (`\label{lim_eq_v}`). -/
noncomputable def limitedNoCrowdV (τ β μ c vInf ζ : ℝ) : ℝ :=
  vInf * (2 * β / μ * Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^ (-(1 / (2 * β / μ)))

/-- Definitional unfolding of `Chemotaxis.limitedNoCrowdV`. -/
theorem limitedNoCrowdV_def (τ β μ c vInf ζ : ℝ) :
    limitedNoCrowdV τ β μ c vInf ζ =
      vInf * (2 * β / μ * Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^ (-(1 / (2 * β / μ))) :=
  rfl

/-- Evaluation formula for `Chemotaxis.limitedNoCrowdV`. -/
@[simp, grind =]
theorem limitedNoCrowdV_apply (τ β μ c vInf ζ : ℝ) :
    limitedNoCrowdV τ β μ c vInf ζ =
      vInf * (2 * β / μ * Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^ (-(1 / (2 * β / μ))) :=
  rfl

/-- Specialization of `Chemotaxis.limitedNoCrowdFamilyU` at $C_8 = \frac{\mu k}{2 \tau c^2}$
yields `Chemotaxis.limitedNoCrowdU`. -/
theorem limitedNoCrowdU_eq_family {τ β μ k c : ℝ}
    (hτ : τ ≠ 0) (hμ : μ ≠ 0) (hk : k ≠ 0) (hc : c ≠ 0) (ζ : ℝ) :
    limitedNoCrowdU τ β μ k c ζ =
      limitedNoCrowdFamilyU τ β μ k c (μ * k / (2 * τ * c ^ 2)) ζ := by
  rw [limitedNoCrowdU_def, limitedNoCrowdFamilyU_def]
  have heq : 2 * τ * c ^ 2 * k⁻¹ * μ⁻¹ * (2 * β / μ + Real.exp ((2 * τ * c / μ) * ζ))⁻¹ =
      ((2 * τ * c ^ 2 * k⁻¹ * μ⁻¹)⁻¹ * (2 * β / μ + Real.exp ((2 * τ * c / μ) * ζ)))⁻¹ := by
    rw [mul_inv, inv_inv]
  rw [heq]
  congr 1
  field_simp [hτ, hμ, hk, hc]

/-- Identification of `Chemotaxis.limitedNoCrowdU` as the quorum-balance specialization
$\gamma = \beta \tau^{-1}$, $C_5 = (2 \beta / \mu)^{-1}$ of `Chemotaxis.limitedCrowdU`. -/
theorem limitedNoCrowdU_eq_limitedCrowdU {τ β μ k c : ℝ}
    (hτ : τ ≠ 0) (hβ : β ≠ 0) (hμ : μ ≠ 0) (hk : k ≠ 0) (ζ : ℝ) :
    limitedNoCrowdU τ β μ k c ζ =
      limitedCrowdU τ β μ (crowdCoeff β τ⁻¹) k c ((2 * β / μ)⁻¹) ζ := by
  rw [limitedNoCrowdU_def, limitedCrowdU_def, crowdCoeff_def]
  have hbg : β + β * τ⁻¹ * τ = 2 * β := by
    rw [mul_assoc, inv_mul_cancel₀ hτ, mul_one]
    ring
  rw [hbg]
  field_simp [hβ, hμ, hk]

/-- Identification of `Chemotaxis.limitedNoCrowdV` as the quorum-balance specialization
$\gamma = \beta \tau^{-1}$, $C_5 = (2 \beta / \mu)^{-1}$ of `Chemotaxis.limitedCrowdV`. -/
theorem limitedNoCrowdV_eq_limitedCrowdV {τ β μ c vInf : ℝ}
    (hτ : τ ≠ 0) (hβ : β ≠ 0) (hμ : μ ≠ 0) (ζ : ℝ) :
    limitedNoCrowdV τ β μ c vInf ζ =
      limitedCrowdV τ β μ (crowdCoeff β τ⁻¹) c ((2 * β / μ)⁻¹) vInf ζ := by
  rw [limitedNoCrowdV_def, limitedCrowdV_def, crowdCoeff_def]
  have hbg : β + β * τ⁻¹ * τ = 2 * β := by
    rw [mul_assoc, inv_mul_cancel₀ hτ, mul_one]
    ring
  rw [hbg, inv_inv]
  have hexp : -(1 / (2 * β / μ)) = -(μ / (2 * β)) := by
    field_simp [hβ, hμ]
  rw [hexp, add_comm 1]

private lemma limitedNoCrowdU_denom_pos {τ β μ c : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (ζ : ℝ) :
    0 < 2 * β / μ + Real.exp ((2 * τ * c / μ) * ζ) := by
  positivity

private lemma limitedNoCrowdV_base_pos {τ β μ c : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (ζ : ℝ) :
    0 < 2 * β / μ * Real.exp (-(2 * τ * c / μ) * ζ) + 1 := by
  positivity

/-- Strict positivity of `Chemotaxis.limitedNoCrowdU` for all positive parameters $\tau, \beta,
\mu, k, c$ (for all $d = 2\beta/\mu > 0$). -/
theorem limitedNoCrowdU_pos {τ β μ k c : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (ζ : ℝ) :
    0 < limitedNoCrowdU τ β μ k c ζ := by
  rw [limitedNoCrowdU_def]
  positivity

/-- Strict positivity of `Chemotaxis.limitedNoCrowdV` for positive $\beta, \mu, v_\infty$. -/
theorem limitedNoCrowdV_pos {τ β μ c vInf : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hvInf : 0 < vInf) (ζ : ℝ) :
    0 < limitedNoCrowdV τ β μ c vInf ζ := by
  rw [limitedNoCrowdV_def]
  exact mul_pos hvInf (Real.rpow_pos_of_pos (limitedNoCrowdV_base_pos hβ hμ ζ) _)

/-- Infinite smoothness of `Chemotaxis.limitedNoCrowdU` for $\beta > 0$ and $\mu > 0$. -/
theorem contDiff_limitedNoCrowdU {τ β μ k c : ℝ} (hβ : 0 < β) (hμ : 0 < μ) :
    ContDiff ℝ ⊤ (limitedNoCrowdU τ β μ k c) := by
  have hfn : limitedNoCrowdU τ β μ k c = fun ζ ↦
      2 * τ * c ^ 2 * k⁻¹ * μ⁻¹ * (2 * β / μ + Real.exp ((2 * τ * c / μ) * ζ))⁻¹ :=
    funext (limitedNoCrowdU_def τ β μ k c)
  rw [hfn]
  refine contDiff_const.mul (ContDiff.inv ?_ fun ζ ↦ (limitedNoCrowdU_denom_pos hβ hμ ζ).ne')
  exact contDiff_const.add ((contDiff_const.mul contDiff_id).exp)

/-- Infinite smoothness of `Chemotaxis.limitedNoCrowdV` for $\beta > 0$ and $\mu > 0$. -/
theorem contDiff_limitedNoCrowdV {τ β μ c vInf : ℝ} (hβ : 0 < β) (hμ : 0 < μ) :
    ContDiff ℝ ⊤ (limitedNoCrowdV τ β μ c vInf) := by
  have hfn : limitedNoCrowdV τ β μ c vInf = fun ζ ↦
      vInf * (2 * β / μ * Real.exp (-(2 * τ * c / μ) * ζ) + 1) ^ (-(1 / (2 * β / μ))) :=
    funext (limitedNoCrowdV_def τ β μ c vInf)
  rw [hfn]
  refine contDiff_const.mul (ContDiff.rpow_const_of_ne ?_ fun ζ ↦
    (limitedNoCrowdV_base_pos hβ hμ ζ).ne')
  exact (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).add contDiff_const

private lemma limitedNoCrowdU_eq_fun {τ β μ k c : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) :
    limitedNoCrowdU τ β μ k c =
      limitedCrowdU τ β μ (crowdCoeff β τ⁻¹) k c ((2 * β / μ)⁻¹) :=
  funext (limitedNoCrowdU_eq_limitedCrowdU hτ.ne' hβ.ne' hμ.ne' hk.ne')

private lemma limitedNoCrowdV_eq_fun {τ β μ c vInf : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) :
    limitedNoCrowdV τ β μ c vInf =
      limitedCrowdV τ β μ (crowdCoeff β τ⁻¹) c ((2 * β / μ)⁻¹) vInf :=
  funext (limitedNoCrowdV_eq_limitedCrowdV hτ.ne' hβ.ne' hμ.ne')

/-- Classical traveling-band solution verification for the limited-substrate chemotactic system
without crowd effect, valid for all positive $\tau, \beta, \mu, k, c, v_\infty$ (without requiring
$2\beta/\mu > 1$). -/
theorem limitedNoCrowd_isClassical {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf) :
    IsClassicalLimitedNoCrowd τ β μ k
      (travelingWave (limitedNoCrowdU τ β μ k c) c)
      (travelingWave (limitedNoCrowdV τ β μ c vInf) c) := by
  have hcl := limitedCrowd_isClassical hτ hμ hk hc (by positivity : 0 < (2 * β / μ)⁻¹)
    hvInf (add_crowdCoeff_inv_pos hτ hβ)
  rw [isClassicalLimitedChemotaxis_iff_noCrowd_of_quorum hτ.ne' rfl] at hcl
  rwa [limitedNoCrowdU_eq_fun hτ hβ hμ hk, limitedNoCrowdV_eq_fun hτ hβ hμ]

/-- Non-vacuous witness showing that `Chemotaxis.limitedNoCrowd_isClassical` holds even in the
subcritical ratio regime $d = \frac{2\beta}{\mu} = \frac{1}{2} \le 1$. -/
theorem limitedNoCrowd_isClassical_subcritical :
    IsClassicalLimitedNoCrowd 1 1 4 1
      (travelingWave (limitedNoCrowdU 1 1 4 1 1) 1)
      (travelingWave (limitedNoCrowdV 1 1 4 1 1) 1) :=
  limitedNoCrowd_isClassical one_pos one_pos (by norm_num) one_pos one_pos one_pos

/-- Far-ahead ($\zeta \to +\infty$) limit $\lim_{\zeta \to \infty} u(\zeta) = 0$ for
`Chemotaxis.limitedNoCrowdU`. -/
theorem limitedNoCrowd_tendsto_u_atTop {τ β μ k c : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) :
    Tendsto (limitedNoCrowdU τ β μ k c) atTop (𝓝 0) := by
  rw [limitedNoCrowdU_eq_fun hτ hβ hμ hk]
  exact limitedCrowd_tendsto_u_atTop hτ hμ hc (by positivity)

/-- Far-behind ($\zeta \to -\infty$) limit
$\lim_{\zeta \to -\infty} u(\zeta) = \frac{\tau c^2}{k \beta}$ for
`Chemotaxis.limitedNoCrowdU`. -/
theorem limitedNoCrowd_tendsto_u_atBot {τ β μ k c : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) :
    Tendsto (limitedNoCrowdU τ β μ k c) atBot (𝓝 (τ * c ^ 2 / (k * β))) := by
  rw [limitedNoCrowdU_eq_fun hτ hβ hμ hk]
  have hlim : Tendsto (limitedCrowdU τ β μ (crowdCoeff β τ⁻¹) k c ((2 * β / μ)⁻¹)) atBot
      (𝓝 (2 * τ * c ^ 2 / (k * (β + crowdCoeff β τ⁻¹ * τ)))) :=
    limitedCrowd_tendsto_u_atBot hτ hμ hc
  have heq : 2 * τ * c ^ 2 / (k * (β + crowdCoeff β τ⁻¹ * τ)) = τ * c ^ 2 / (k * β) := by
    rw [crowdCoeff_def]
    field_simp [hτ.ne', hβ.ne', hk.ne']
    ring
  rwa [heq] at hlim

/-- Ratio-form expression $\frac{2 \tau c^2 k^{-1} \mu^{-1}}{2 \beta / \mu}$ for the
$\zeta \to -\infty$ limit of `Chemotaxis.limitedNoCrowdU`. -/
theorem limitedNoCrowd_tendsto_u_atBot_eq_div_d {τ β μ k c : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) :
    Tendsto (limitedNoCrowdU τ β μ k c) atBot
      (𝓝 (2 * τ * c ^ 2 * k⁻¹ * μ⁻¹ / (2 * β / μ))) := by
  have heq : 2 * τ * c ^ 2 * k⁻¹ * μ⁻¹ / (2 * β / μ) = τ * c ^ 2 / (k * β) := by
    field_simp [hβ.ne', hμ.ne', hk.ne']
  rw [heq]
  exact limitedNoCrowd_tendsto_u_atBot hτ hβ hμ hk hc

/-- Far-ahead ($\zeta \to +\infty$) limit $\lim_{\zeta \to \infty} v(\zeta) = v_\infty$ for
`Chemotaxis.limitedNoCrowdV`. -/
theorem limitedNoCrowd_tendsto_v_atTop {τ β μ c vInf : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hc : 0 < c) :
    Tendsto (limitedNoCrowdV τ β μ c vInf) atTop (𝓝 vInf) := by
  rw [limitedNoCrowdV_eq_fun hτ hβ hμ]
  exact limitedCrowd_tendsto_v_atTop hτ hμ hc

/-- Far-behind ($\zeta \to -\infty$) limit $\lim_{\zeta \to -\infty} v(\zeta) = 0$ for
`Chemotaxis.limitedNoCrowdV`. -/
theorem limitedNoCrowd_tendsto_v_atBot {τ β μ c vInf : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hc : 0 < c) :
    Tendsto (limitedNoCrowdV τ β μ c vInf) atBot (𝓝 0) := by
  rw [limitedNoCrowdV_eq_fun hτ hβ hμ]
  exact limitedCrowd_tendsto_v_atBot hτ hμ hc (by positivity) (add_crowdCoeff_inv_pos hτ hβ)

/-- Strict antitonicity of `Chemotaxis.limitedNoCrowdU` for all positive
$\tau, \beta, \mu, k, c$. -/
theorem strictAnti_limitedNoCrowdU {τ β μ k c : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) :
    StrictAnti (limitedNoCrowdU τ β μ k c) := by
  rw [limitedNoCrowdU_eq_fun hτ hβ hμ hk]
  exact strictAnti_limitedCrowdU hτ hμ hk hc (by positivity) (add_crowdCoeff_inv_pos hτ hβ)

/-- Strict monotonicity of `Chemotaxis.limitedNoCrowdV` for all positive
$\tau, \beta, \mu, c, v_\infty$. -/
theorem strictMono_limitedNoCrowdV {τ β μ c vInf : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hc : 0 < c) (hvInf : 0 < vInf) :
    StrictMono (limitedNoCrowdV τ β μ c vInf) := by
  rw [limitedNoCrowdV_eq_fun hτ hβ hμ]
  exact strictMono_limitedCrowdV hτ hμ hc (by positivity) hvInf (add_crowdCoeff_inv_pos hτ hβ)

/-! ### 5. Section 6 Parameter Monotonicity and Asymptotic Erratum Witness -/

/-- Strict antitonicity of the $\zeta \to -\infty$ organism plateau
$\gamma_0 \mapsto \frac{2 \tau c^2 k^{-1} \beta^{-1}}{1 + \gamma_0 \tau}$ on $[0, \infty)$ with
respect to the quorum rate $\gamma_0$. -/
theorem limitedCrowd_atBot_strictAnti_quorum {τ β k c : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hk : 0 < k) (hc : 0 < c) :
    StrictAntiOn (fun γ₀ ↦ 2 * τ * c ^ 2 * k⁻¹ * β⁻¹ / (1 + γ₀ * τ)) (Set.Ici 0) := by
  intro γ₁ hγ₁ γ₂ _ hlt
  have hden1 : 0 < 1 + γ₁ * τ := by
    have : 0 ≤ γ₁ := hγ₁
    nlinarith
  have hdenlt : 1 + γ₁ * τ < 1 + γ₂ * τ := by nlinarith
  exact div_lt_div_of_pos_left (by positivity) hden1 hdenlt

/-- Strict antitonicity of the $\zeta \to -\infty$ organism plateau
$d \mapsto \frac{2 \tau c^2 k^{-1} \mu^{-1}}{d}$ on $(0, \infty)$ with respect to the
chemotaxis-to-motility ratio $d = 2\beta/\mu$. -/
theorem limitedNoCrowd_atBot_strictAnti_ratio {τ μ k c : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) :
    StrictAntiOn (fun d ↦ 2 * τ * c ^ 2 * k⁻¹ * μ⁻¹ / d) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ _ hlt
  exact div_lt_div_of_pos_left (by positivity) hd₁ hlt

/-- Asymptotic endpoint verification for the limited-substrate no-crowd profile
`Chemotaxis.limitedNoCrowdU`: for all positive $\tau, \beta, \mu, k, c$, $u(\zeta)$ converges to
$\frac{\tau c^2}{k \beta} \ne 0$ as $\zeta \to -\infty$ and to $0$ as $\zeta \to \infty$
(counterexample to claiming $u \to 0$ as $\zeta \to -\infty$). -/
theorem limitedNoCrowd_u_discrepancy {τ β μ k c : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) :
    Tendsto (limitedNoCrowdU τ β μ k c) atBot (𝓝 (τ * c ^ 2 / (k * β))) ∧
      τ * c ^ 2 / (k * β) ≠ 0 ∧
      Tendsto (limitedNoCrowdU τ β μ k c) atTop (𝓝 0) :=
  ⟨limitedNoCrowd_tendsto_u_atBot hτ hβ hμ hk hc,
    (by positivity : 0 < τ * c ^ 2 / (k * β)).ne',
    limitedNoCrowd_tendsto_u_atTop hτ hβ hμ hk hc⟩

/-- Concrete unit-parameter witness ($\tau = \beta = \mu = k = c = 1$) of the asymptotic swap for
`Chemotaxis.limitedNoCrowdU`: $\lim_{\zeta \to -\infty} u(\zeta) = 1 \ne 0$ and
$\lim_{\zeta \to \infty} u(\zeta) = 0$. -/
theorem limitedNoCrowd_u_discrepancy_unit :
    Tendsto (limitedNoCrowdU 1 1 1 1 1) atBot (𝓝 1) ∧
      (1 : ℝ) ≠ 0 ∧
      Tendsto (limitedNoCrowdU 1 1 1 1 1) atTop (𝓝 0) := by
  simpa using limitedNoCrowd_u_discrepancy one_pos one_pos one_pos one_pos one_pos

/-- Direct refutation of the $\zeta \to -\infty$ zero-limit claim for
`Chemotaxis.limitedNoCrowdU`: for all positive $\tau, \beta, \mu, k, c$,
`limitedNoCrowdU τ β μ k c` does not converge to $0$ as $\zeta \to -\infty$. -/
theorem not_tendsto_limitedNoCrowdU_atBot_zero {τ β μ k c : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) :
    ¬ Tendsto (limitedNoCrowdU τ β μ k c) atBot (𝓝 0) := by
  intro hzero
  obtain ⟨hbot, hne, _⟩ := limitedNoCrowd_u_discrepancy hτ hβ hμ hk hc
  exact hne (tendsto_nhds_unique hbot hzero)

end Papers.arxiv_2201_12980.Chemotaxis

end
